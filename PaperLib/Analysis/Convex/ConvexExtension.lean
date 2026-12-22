/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Conservative `C¹` Segment Potentials and Luo's Convex Extension Theorem

Global `C¹` line-integral potentials on open convex sets and Luo's `C¹` convex/concave extension
theorem across locally Lipschitz hyperplane graphs and countable constant-gradient pieces:
1. **1D monotonicity**: `MonotoneOn` / `AntitoneOn` across countable constant pieces on `Icc a b`.
2. **Convexity across constant-gradient pieces**: `ConvexOn` / `ConcaveOn` from continuous `g`.
3. **Global `C¹` segment potential**: `segmentPotential`, segment FTC, `HasFDerivAt`, `ContDiffOn`.
4. **Graph gluing & Luo's extension**: `hasFDerivAt_local_of_graph_const`, `luo_convex_extension`,
   `luo_concave_extension`, and combined Lipschitz-graph boundary theorems.
5. **Witnesses**: `piecewiseQuadLin`, 2D graph-gluing witness on `ℝ × ℝ`, and counterexamples.

## Main declarations

* `Convex.monotoneOn_Icc_of_locallyMonotone_of_countable_const`,
  `Convex.antitoneOn_Icc_of_locallyAntitone_of_countable_const`,
  `Convex.convexOn_of_hasFDerivAt_of_locallyConvexOn_of_countable_const`,
  `Convex.concaveOn_of_hasFDerivAt_of_locallyConcaveOn_of_countable_const`
* `Convex.segmentPotential` (`_def`, `_self`, `_zero`, `_neg`, `_smul`, `_const`, `_swap`),
  `Convex.segmentPotential_eq_sub_of_hasFDerivAt`,
  `Convex.segmentPotential_sub_eq_segmentPotential`,
  `Convex.hasFDerivAt_segmentPotential_of_locally_hasFDerivAt`,
  `Convex.contDiffOn_one_segmentPotential_of_locally_hasFDerivAt`,
  `Convex.exists_hasFDerivAt_of_continuousOn_of_locally_hasFDerivAt`
* `Convex.hasFDerivAt_local_of_graph_const`, `Convex.luo_convex_extension`,
  `Convex.luo_concave_extension`,
  `Convex.exists_convexOn_contDiffOn_one_of_locallyConvexOn_graph_const`,
  `Convex.exists_concaveOn_contDiffOn_one_of_locallyConcaveOn_graph_const`
* `Convex.piecewiseQuadLin`, `Convex.piecewiseQuadLin_eq_segmentPotential`,
  `Convex.convexOn_piecewiseQuadLin`, `Convex.contDiff_one_piecewiseQuadLin`,
  `Convex.luo_convex_extension_witness_prod`, `Convex.not_monotoneOn_step_jump`,
  `Convex.not_monotoneOn_neg_id`

## References

* Xu Xu, *Deformation of discrete conformal structures on surfaces*, arXiv:2312.02484 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Topology
open Filter Set MeasureTheory

namespace Convex

/-! ### 1D monotonicity across countable constant pieces -/

section MonotoneCountableConst

/-- If `φ : ℝ → ℝ` is continuous on `Set.Icc a b`, locally nondecreasing around every point of a
subset `U : Set ℝ`, and `Set.Icc a b \ U` is covered by countably many sets `K α` on each of which
`φ` is constant (within `Set.Icc a b`), then `MonotoneOn φ (Set.Icc a b)`. -/
theorem monotoneOn_Icc_of_locallyMonotone_of_countable_const {φ : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn φ (Icc a b)) {U : Set ℝ}
    (hloc : ∀ t ∈ U, ∃ δ > 0, MonotoneOn φ (Ioo (t - δ) (t + δ)))
    {ι : Type*} [Countable ι] {K : ι → Set ℝ} (hcov : Icc a b \ U ⊆ ⋃ α : ι, K α)
    (hconst : ∀ α : ι, ∀ s ∈ Icc a b ∩ K α, ∀ t ∈ Icc a b ∩ K α, φ s = φ t) :
    MonotoneOn φ (Icc a b) := by
  intro x hx y hy hxy; by_contra hlt; push Not at hlt
  have hsub_xy : Icc x y ⊆ Icc a b := Icc_subset_Icc hx.1 hy.2
  have hcont_xy : ContinuousOn φ (Icc x y) := hcont.mono hsub_xy
  let S : Set ℝ := φ '' (Icc x y \ U); have hS_count : S.Countable := (countable_iUnion fun α ↦
    (Set.Subsingleton.countable (s := φ '' (Icc a b ∩ K α)) <| by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩; exact hconst α s hs t ht)).mono <| by
    rintro w ⟨t, ⟨ht_xy, htU⟩, rfl⟩; obtain ⟨α, hα⟩ := mem_iUnion.mp (hcov ⟨hsub_xy ht_xy, htU⟩)
    exact mem_iUnion.mpr ⟨α, t, ⟨hsub_xy ht_xy, hα⟩, rfl⟩
  obtain ⟨v, hv_Ioo, hvS⟩ : (Ioo (φ y) (φ x) \ S).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    have hcnt : (Ioo (φ y) (φ x)).Countable := hS_count.mono fun w hw ↦ by
      by_contra hwS; exact Set.eq_empty_iff_forall_notMem.mp hemp w ⟨hw, hwS⟩
    rw [Cardinal.Real.Ioo_countable_iff] at hcnt; linarith
  let A : Set ℝ := Icc x y ∩ φ ⁻¹' Ici v
  have hA_ne : A.Nonempty := ⟨x, left_mem_Icc.mpr hxy, hv_Ioo.2.le⟩
  have hA_bdd : BddAbove A := ⟨y, fun t ht ↦ ht.1.2⟩; set t₀ : ℝ := sSup A
  have ht₀_mem : t₀ ∈ A :=
    (hcont_xy.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem hA_ne hA_bdd
  have ht₀_lt_y : t₀ < y := lt_of_le_of_ne ht₀_mem.1.2 fun hty ↦ by
    have hv_le : v ≤ φ t₀ := ht₀_mem.2; rw [hty] at hv_le; linarith [hv_Ioo.1]
  have hφt₀ : φ t₀ = v := by
    refine le_antisymm ?_ ht₀_mem.2; by_contra hv_lt; push Not at hv_lt
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hcont_xy t₀ ht₀_mem.1 ((isOpen_lt' v).mem_nhds hv_lt))
    set t₁ : ℝ := min ((t₀ + y) / 2) (t₀ + ε / 2)
    have ht₀_lt_t₁ : t₀ < t₁ := lt_min (by linarith) (by linarith)
    have ht₁_xy : t₁ ∈ Icc x y :=
      ⟨ht₀_mem.1.1.trans ht₀_lt_t₁.le, (min_le_left _ _).trans (by linarith)⟩
    have ht₁_ball : t₁ ∈ Metric.ball t₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht₀_lt_t₁)]
      linarith [min_le_right ((t₀ + y) / 2) (t₀ + ε / 2)]
    linarith [le_csSup hA_bdd ⟨ht₁_xy, (hball ⟨ht₁_ball, ht₁_xy⟩).le⟩]
  obtain ⟨δ, hδ, hmono⟩ := hloc t₀ (by by_contra ht₀_nU; exact hvS ⟨t₀, ⟨ht₀_mem.1, ht₀_nU⟩, hφt₀⟩)
  set t₂ : ℝ := min ((t₀ + y) / 2) (t₀ + δ / 2)
  have ht₀_lt_t₂ : t₀ < t₂ := lt_min (by linarith) (by linarith)
  linarith [le_csSup hA_bdd ⟨⟨ht₀_mem.1.1.trans ht₀_lt_t₂.le,
    (min_le_left _ _).trans (by linarith)⟩, hφt₀ ▸ hmono ⟨by linarith, by linarith⟩
    ⟨by linarith, (min_le_right _ _).trans_lt (by linarith)⟩ ht₀_lt_t₂.le⟩]

/-- Antitone dual of `Convex.monotoneOn_Icc_of_locallyMonotone_of_countable_const`. -/
theorem antitoneOn_Icc_of_locallyAntitone_of_countable_const {φ : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn φ (Icc a b)) {U : Set ℝ}
    (hloc : ∀ t ∈ U, ∃ δ > 0, AntitoneOn φ (Ioo (t - δ) (t + δ)))
    {ι : Type*} [Countable ι] {K : ι → Set ℝ} (hcov : Icc a b \ U ⊆ ⋃ α : ι, K α)
    (hconst : ∀ α : ι, ∀ s ∈ Icc a b ∩ K α, ∀ t ∈ Icc a b ∩ K α, φ s = φ t) :
    AntitoneOn φ (Icc a b) := fun _ hx _ hy hxy ↦ neg_le_neg_iff.mp <|
  monotoneOn_Icc_of_locallyMonotone_of_countable_const hcont.neg
    (fun t ht ↦ let ⟨δ, hδ, ha⟩ := hloc t ht; ⟨δ, hδ, ha.neg⟩) hcov
    (fun α s hs t ht ↦ neg_inj.mpr (hconst α s hs t ht)) hx hy hxy

end MonotoneCountableConst

/-! ### Convexity and concavity from Fréchet derivative across countable constant pieces -/

section ConvexCountableConstGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `F : E → ℝ` has continuous Fréchet derivative `g` on a convex set `X`, is locally convex
around every point of an open subset `A ⊆ X`, and `X \ A` is covered by countably many sets `K α`
on each of which `g` is constant (within `X`), then `ConvexOn ℝ X F`. -/
theorem convexOn_of_hasFDerivAt_of_locallyConvexOn_of_countable_const {X A : Set E}
    (hX_conv : Convex ℝ X) {F : E → ℝ} {g : E → (E →L[ℝ] ℝ)}
    (hg_cont : ContinuousOn g X) (hF_deriv : ∀ x ∈ X, HasFDerivAt F (g x) x) (hA_open : IsOpen A)
    (hA_conv : ∀ x ∈ A, ∃ U ⊆ A, IsOpen U ∧ Convex ℝ U ∧ x ∈ U ∧ ConvexOn ℝ U F)
    {ι : Type*} [Countable ι] {K : ι → Set E} (hcov : X \ A ⊆ ⋃ α : ι, K α)
    (hconst : ∀ α : ι, ∀ x ∈ X ∩ K α, ∀ y ∈ X ∩ K α, g x = g y) : ConvexOn ℝ X F := by
  refine ⟨hX_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩; let v : E := y - x
  let γ : ℝ → E := fun t ↦ x + t • v; have hγ_cont : Continuous γ := by fun_prop
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ X := fun t ht ↦ hX_conv.segment_subset hx hy
    ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by simp [γ, v]; module⟩
  let φ : ℝ → ℝ := fun t ↦ F (γ t); let φ' : ℝ → ℝ := fun t ↦ g (γ t) v
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t := fun t ht ↦
    (hF_deriv (γ t) (hγ_mem t ht)).comp_hasDerivAt t
      (by simpa [γ] using ((hasDerivAt_id t).smul_const v).const_add x)
  have hφ'_cont : ContinuousOn φ' (Icc (0 : ℝ) 1) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn
      (hg_cont.comp hγ_cont.continuousOn hγ_mem)
  let U₁ : Set ℝ := Ioo (0 : ℝ) 1 ∩ γ ⁻¹' A
  have hU₁_loc : ∀ t ∈ U₁, ∃ δ > 0, MonotoneOn φ' (Ioo (t - δ) (t + δ)) := fun t htU₁ ↦ by
    obtain ⟨U, _, hU_open, _, hγtU, hFU⟩ := hA_conv (γ t) htU₁.2
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp
      ((isOpen_Ioo.inter (hA_open.preimage hγ_cont)).inter (hU_open.preimage hγ_cont)) t
      ⟨htU₁, hγtU⟩
    have hJ_sub : Ioo (t - δ) (t + δ) ⊆ U₁ ∩ γ ⁻¹' U := fun s hs ↦ hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    have hφ_convJ : ConvexOn ℝ (Ioo (t - δ) (t + δ)) φ :=
      ⟨convex_Ioo _ _, fun s₁ hs₁ s₂ hs₂ p q hp hq hpq ↦ by
        have hpt : γ (p * s₁ + q * s₂) = p • γ s₁ + q • γ s₂ := by
          simp only [γ]; rw [show p • (x + s₁ • v) + q • (x + s₂ • v) =
            (p + q) • x + (p * s₁ + q * s₂) • v by module, hpq, one_smul]
        simpa only [smul_eq_mul, ← hpt] using hFU.2 (hJ_sub hs₁).2 (hJ_sub hs₂).2 hp hq hpq⟩
    exact ⟨δ, hδ, (hφ_convJ.monotoneOn_deriv fun s hs ↦
      (hφ_deriv s (Ioo_subset_Icc_self (hJ_sub hs).1.1)).differentiableAt).congr
      fun s hs ↦ (hφ_deriv s (Ioo_subset_Icc_self (hJ_sub hs).1.1)).deriv⟩
  let K₁ : Option (Option ι) → Set ℝ := fun
    | none => {0} | some none => {1} | some (some α) => γ ⁻¹' K α
  have hcov₁ : Icc (0 : ℝ) 1 \ U₁ ⊆ ⋃ β : Option (Option ι), K₁ β := fun t ⟨ht_Icc, htU₁⟩ ↦ by
    rcases eq_or_lt_of_le ht_Icc.1 with rfl | ht0; · exact mem_iUnion.mpr ⟨none, rfl⟩
    rcases eq_or_lt_of_le ht_Icc.2 with rfl | ht1; · exact mem_iUnion.mpr ⟨some none, rfl⟩
    obtain ⟨α, hα⟩ := mem_iUnion.mp (hcov ⟨hγ_mem t ht_Icc, fun h ↦ htU₁ ⟨⟨ht0, ht1⟩, h⟩⟩)
    exact mem_iUnion.mpr ⟨some (some α), hα⟩
  have hconst₁ : ∀ β : Option (Option ι),
      ∀ s ∈ Icc (0 : ℝ) 1 ∩ K₁ β, ∀ t ∈ Icc (0 : ℝ) 1 ∩ K₁ β, φ' s = φ' t := by
    rintro (_ | _ | α) s hs t ht
    · rw [show s = 0 from hs.2, show t = 0 from ht.2]
    · rw [show s = 1 from hs.2, show t = 1 from ht.2]
    · exact congrArg (· v) (hconst α (γ s) ⟨hγ_mem s hs.1, hs.2⟩ (γ t) ⟨hγ_mem t ht.1, ht.2⟩)
  have hmono_deriv : MonotoneOn (deriv φ) (interior (Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]; exact ((monotoneOn_Icc_of_locallyMonotone_of_countable_const hφ'_cont
      hU₁_loc hcov₁ hconst₁).mono Ioo_subset_Icc_self).congr fun t ht ↦
      (hφ_deriv t (Ioo_subset_Icc_self ht)).deriv.symm
  have hineq := (hmono_deriv.convexOn_of_deriv (convex_Icc 0 1)
    (fun t ht ↦ (hφ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)).2
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  simpa only [φ, γ, v, smul_eq_mul, mul_zero, add_zero, zero_add, zero_smul, mul_one, one_smul,
    add_sub_cancel, show a • x + b • y = x + b • (y - x) by
      rw [show a = 1 - b by linarith]; module] using hineq

/-- Concave dual of `Convex.convexOn_of_hasFDerivAt_of_locallyConvexOn_of_countable_const`. -/
theorem concaveOn_of_hasFDerivAt_of_locallyConcaveOn_of_countable_const {X A : Set E}
    (hX_conv : Convex ℝ X) {F : E → ℝ} {g : E → (E →L[ℝ] ℝ)}
    (hg_cont : ContinuousOn g X) (hF_deriv : ∀ x ∈ X, HasFDerivAt F (g x) x) (hA_open : IsOpen A)
    (hA_conc : ∀ x ∈ A, ∃ U ⊆ A, IsOpen U ∧ Convex ℝ U ∧ x ∈ U ∧ ConcaveOn ℝ U F)
    {ι : Type*} [Countable ι] {K : ι → Set E} (hcov : X \ A ⊆ ⋃ α : ι, K α)
    (hconst : ∀ α : ι, ∀ x ∈ X ∩ K α, ∀ y ∈ X ∩ K α, g x = g y) : ConcaveOn ℝ X F :=
  neg_convexOn_iff.mp <| convexOn_of_hasFDerivAt_of_locallyConvexOn_of_countable_const hX_conv
    hg_cont.neg (fun x hx ↦ (hF_deriv x hx).neg) hA_open
    (fun x hx ↦ let ⟨U, hUA, hUo, hUc, hxU, hFc⟩ := hA_conc x hx
      ⟨U, hUA, hUo, hUc, hxU, hFc.neg⟩)
    hcov (fun α x hx y hy ↦ neg_inj.mpr (hconst α x hx y hy))

end ConvexCountableConstGradient

/-! ### Global `C¹` segment potential from local primitives -/

section SegmentPotential

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Radial line-integral potential of a `1`-form `g : E → (E →L[ℝ] G)` from `x₀` to `x`:
`∫ t in (0 : ℝ)..1, g (x₀ + t • (x - x₀)) (x - x₀)`. -/
noncomputable def segmentPotential (g : E → (E →L[ℝ] G)) (x₀ x : E) : G :=
  ∫ t in (0 : ℝ)..1, g (x₀ + t • (x - x₀)) (x - x₀)

/-- Definitional unfolding of `Convex.segmentPotential`. -/
theorem segmentPotential_def (g : E → (E →L[ℝ] G)) (x₀ x : E) : segmentPotential g x₀ x =
    ∫ t in (0 : ℝ)..1, g (x₀ + t • (x - x₀)) (x - x₀) := by rw [segmentPotential]

@[simp, grind =]
theorem segmentPotential_self (g : E → (E →L[ℝ] G)) (x₀ : E) :
    segmentPotential g x₀ x₀ = 0 := by simp [segmentPotential]

@[simp, grind =]
theorem segmentPotential_zero (x₀ x : E) :
    segmentPotential (0 : E → (E →L[ℝ] G)) x₀ x = 0 := by simp [segmentPotential]

@[simp]
theorem segmentPotential_neg (g : E → (E →L[ℝ] G)) (x₀ x : E) :
    segmentPotential (-g) x₀ x = -segmentPotential g x₀ x := by
  simp only [segmentPotential_def, Pi.neg_apply, neg_apply, intervalIntegral.integral_neg]

/-- Scalar homogeneity of `Convex.segmentPotential`. -/
theorem segmentPotential_smul (c : ℝ) (g : E → (E →L[ℝ] G)) (x₀ x : E) :
    segmentPotential (c • g) x₀ x = c • segmentPotential g x₀ x := by
  simp only [segmentPotential_def, Pi.smul_apply, smul_apply, intervalIntegral.integral_smul]

@[simp]
theorem segmentPotential_const [CompleteSpace G] (L : E →L[ℝ] G) (x₀ x : E) :
    segmentPotential (fun _ ↦ L) x₀ x =
      L (x - x₀) := by simp [segmentPotential_def, intervalIntegral.integral_const]

private lemma continuousOn_segment_integrand {X : Set E} {g : E → (E →L[ℝ] G)}
    (hg : ContinuousOn g X) (hX : Convex ℝ X) {a b : E} (ha : a ∈ X) (hb : b ∈ X) :
    ContinuousOn (fun t : ℝ ↦ g (a + t • (b - a)) (b - a)) (uIcc (0 : ℝ) 1) := by
  rw [uIcc_of_le zero_le_one]
  exact (ContinuousLinearMap.apply ℝ G (b - a)).continuous.comp_continuousOn
    (hg.comp (by fun_prop : Continuous fun t : ℝ ↦ a + t • (b - a)).continuousOn fun t ht ↦
      hX.segment_subset ha hb ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel 1 t, by module⟩)

private lemma norm_segmentPotential_sub_apply_le [CompleteSpace G] {W : Set E}
    {g : E → (E →L[ℝ] G)} (hg : ContinuousOn g W) {a b : E} (hseg : segment ℝ a b ⊆ W)
    {c : E →L[ℝ] G} {ε : ℝ} (hbnd : ∀ z ∈ segment ℝ a b, ‖g z - c‖ ≤ ε) :
    ‖segmentPotential g a b - c (b - a)‖ ≤ ε * ‖b - a‖ := by
  have hint := (continuousOn_segment_integrand (hg.mono hseg) (convex_segment a b)
    (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)).intervalIntegrable (μ := volume)
  rw [show segmentPotential g a b - c (b - a) =
      ∫ t in (0 : ℝ)..1, (g (a + t • (b - a)) - c) (b - a) by
    rw [segmentPotential_def]; simp only [sub_apply]
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const]; simp]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε * ‖b - a‖)
    fun t ht ↦ ?_).trans_eq (by simp)
  have ht' : t ∈ Icc (0 : ℝ) 1 := uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ uIoc_subset_uIcc ht
  exact ((g (a + t • (b - a)) - c).le_opNorm (b - a)).trans (mul_le_mul_of_nonneg_right
    (hbnd _ ⟨1 - t, t, sub_nonneg.mpr ht'.2, ht'.1, sub_add_cancel 1 t, by module⟩) (norm_nonneg _))

private lemma hasFDerivAt_of_sub_eq_segmentPotential [CompleteSpace G] {Ω : Set E}
    (hΩ_open : IsOpen Ω) {F : E → G} {g : E → (E →L[ℝ] G)} (hg_cont : ContinuousOn g Ω)
    {x : E} (hx : x ∈ Ω) (hsub : ∀ y, segment ℝ x y ⊆ Ω → F y - F x = segmentPotential g x y) :
    HasFDerivAt F (g x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  obtain ⟨r_x, hr_x, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ_open x hx; obtain ⟨δ, hδ, hg_ball⟩ :=
    Metric.continuousAt_iff.mp (hg_cont.continuousAt (hΩ_open.mem_nhds hx)) ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hr_x hδ)] with h hh
  have hseg_ball : segment ℝ x (x + h) ⊆ Metric.ball x (min r_x δ) :=
    (convex_ball x _).segment_subset (Metric.mem_ball_self (lt_min hr_x hδ))
      (by simpa [Metric.mem_ball, dist_eq_norm] using hh)
  have hseg_Ω : segment ℝ x (x + h) ⊆ Ω := fun _ hz ↦
    hball_Ω (Metric.ball_subset_ball (min_le_left _ _) (hseg_ball hz))
  rw [hsub (x + h) hseg_Ω]; simpa [add_sub_cancel_left] using
    norm_segmentPotential_sub_apply_le hg_cont hseg_Ω fun _ hz ↦ by
      rw [← dist_eq_norm]; exact (hg_ball (Metric.ball_subset_ball (min_le_right _ _)
        (hseg_ball hz))).le

/-- Reversing the endpoints of `Convex.segmentPotential` negates the line integral. -/
theorem segmentPotential_swap (g : E → (E →L[ℝ] G)) (a b : E) :
    segmentPotential g b a = -segmentPotential g a b := by
  simp only [segmentPotential_def]
  simp_rw [fun t : ℝ ↦ show g (b + t • (a - b)) (a - b) =
    -(g (a + (1 - t) • (b - a)) (b - a)) by
    rw [show b + t • (a - b) = a + (1 - t) • (b - a) by module,
      show a - b = -(b - a) by abel, map_neg]]
  rw [intervalIntegral.integral_neg, neg_inj]
  simpa using intervalIntegral.integral_comp_sub_left
    (fun s : ℝ ↦ g (a + s • (b - a)) (b - a)) (1 : ℝ) (a := (0 : ℝ)) (b := 1)

/-- On any set `U` where `F_U : E → G` is a primitive of continuous `g`, `segmentPotential g a b`
equals `F_U b - F_U a` whenever `segment ℝ a b ⊆ U`. -/
theorem segmentPotential_eq_sub_of_hasFDerivAt [CompleteSpace G] {U : Set E} {F_U : E → G}
    {g : E → (E →L[ℝ] G)} (hg : ContinuousOn g U)
    (hF : ∀ y ∈ U, HasFDerivAt F_U (g y) y) {a b : E} (hseg : segment ℝ a b ⊆ U) :
    segmentPotential g a b = F_U b - F_U a := by
  rw [segmentPotential_def]; have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ F_U (a + s • (b - a))) (g (a + t • (b - a)) (b - a)) t := fun t ht ↦
    have ht' : t ∈ Icc (0 : ℝ) 1 := uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht
    (hF _ (hseg ⟨1 - t, t, sub_nonneg.mpr ht'.2, ht'.1, sub_add_cancel 1 t, by module⟩)
      ).comp_hasDerivAt t (by simpa using ((hasDerivAt_id t).smul_const (b - a)).const_add a)
  simpa [add_sub_cancel] using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuousOn_segment_integrand (hg.mono hseg) (convex_segment a b)
      (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)).intervalIntegrable (μ := volume))

private lemma segmentPotential_sum_subdivide {X : Set E} (hX : Convex ℝ X)
    {g : E → (E →L[ℝ] G)} (hg : ContinuousOn g X) {a b : E} (ha : a ∈ X) (hb : b ∈ X)
    {N : ℕ} (hN : 0 < N) :
    ∑ k ∈ Finset.range N,
      segmentPotential g (a + ((k : ℝ) / N) • (b - a)) (a + (((k + 1 : ℕ) : ℝ) / N) • (b - a)) =
      segmentPotential g a b := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let h : ℝ → G := fun u ↦ g (a + u • (b - a)) (b - a)
  have hh_cont : ContinuousOn h (Icc (0 : ℝ) 1) := by
    simpa [h, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      continuousOn_segment_integrand hg hX ha hb
  have hterm : ∀ k ∈ Finset.range N,
      segmentPotential g (a + ((k : ℝ) / N) • (b - a)) (a + (((k + 1 : ℕ) : ℝ) / N) • (b - a)) =
        ∫ u in ((k : ℝ) / N)..(((k + 1 : ℕ) : ℝ) / N), h u := fun k _ ↦ by
    rw [segmentPotential_def]
    have hdiff : (a + (((k + 1 : ℕ) : ℝ) / N) • (b - a)) - (a + ((k : ℝ) / N) • (b - a)) =
        (N : ℝ)⁻¹ • (b - a) := by
      push_cast; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; field_simp [hN_ne]; ring
    simp_rw [fun t : ℝ ↦ show (a + ((k : ℝ) / N) • (b - a)) +
        t • ((a + (((k + 1 : ℕ) : ℝ) / N) • (b - a)) - (a + ((k : ℝ) / N) • (b - a))) =
        a + ((N : ℝ)⁻¹ * t + (k : ℝ) / N) • (b - a) by
      rw [hdiff, smul_smul, add_assoc, ← add_smul]; congr 2; ring, hdiff, map_smul]
    rw [intervalIntegral.integral_smul]
    have hmul := intervalIntegral.smul_integral_comp_mul_add h (N : ℝ)⁻¹ ((k : ℝ) / N)
      (a := (0 : ℝ)) (b := 1)
    rwa [show (N : ℝ)⁻¹ * 0 + (k : ℝ) / N = (k : ℝ) / N by ring,
      show (N : ℝ)⁻¹ * 1 + (k : ℝ) / N = ((k + 1 : ℕ) : ℝ) / N by
        push_cast; field_simp [hN_ne]; ring] at hmul
  rw [Finset.sum_congr rfl hterm]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ ↦ (k : ℝ) / N) (f := h) (n := N) fun k hk ↦
      (hh_cont.mono <| by
        rw [uIcc_of_le (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hN_pos.le)]
        exact Icc_subset_Icc (div_nonneg (Nat.cast_nonneg k) hN_pos.le)
          ((div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt hk))
      ).intervalIntegrable (μ := volume)
  rw [Nat.cast_zero, zero_div, div_self hN_ne] at hsum; rw [hsum, segmentPotential_def]

private lemma segmentPotential_quad_of_locally_hasFDerivAt [CompleteSpace G] {Ω : Set E}
    {g : E → (E →L[ℝ] G)} (hg_cont : ContinuousOn g Ω)
    (hloc : ∀ q ∈ Ω, ∃ B, IsOpen B ∧ Convex ℝ B ∧ q ∈ B ∧ B ⊆ Ω ∧
      ∃ F_B : E → G, ∀ y ∈ B, HasFDerivAt F_B (g y) y)
    {p₀₀ p₁₀ p₀₁ p₁₁ : E}
    (hrect : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - t) • ((1 - s) • p₀₀ + s • p₁₀) + t • ((1 - s) • p₀₁ + s • p₁₁) ∈ Ω) :
    segmentPotential g p₀₀ p₁₀ - segmentPotential g p₀₁ p₁₁ =
      segmentPotential g p₀₀ p₀₁ - segmentPotential g p₁₀ p₁₁ := by
  let Φ : ℝ × ℝ → E := fun q ↦
    (1 - q.2) • ((1 - q.1) • p₀₀ + q.1 • p₁₀) + q.2 • ((1 - q.1) • p₀₁ + q.1 • p₁₁)
  choose B_fn hB_open hB_conv hB_mem hB_sub F_fn hF_deriv using
    fun q : Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ↦ hloc (Φ q)
      (hrect q.val.1 q.property.1 q.val.2 q.property.2)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc.prod isCompact_Icc)
    (fun q ↦ (hB_open q).preimage (by fun_prop : Continuous Φ))
    (fun p hp ↦ mem_iUnion.mpr ⟨⟨p, hp⟩, hB_mem ⟨p, hp⟩⟩)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 / δ)
  have hN_pos : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hN_gt; simp at hN_gt; linarith [div_pos two_pos hδ]
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hstep_lt : (1 : ℝ) / N < δ := by rw [div_lt_iff₀ hNr]; linarith [(div_lt_iff₀ hδ).mp hN_gt]
  let P : ℕ → ℕ → E := fun i j ↦ Φ ((i : ℝ) / N, (j : ℝ) / N)
  have hcell : ∀ i < N, ∀ j < N,
      segmentPotential g (P i j) (P (i + 1) j) -
        segmentPotential g (P i (j + 1)) (P (i + 1) (j + 1)) =
      segmentPotential g (P i j) (P i (j + 1)) -
        segmentPotential g (P (i + 1) j) (P (i + 1) (j + 1)) := fun i hi j hj ↦ by
    obtain ⟨q_idx, hsubW⟩ := hleb ((i : ℝ) / N, (j : ℝ) / N)
      ⟨⟨div_nonneg (Nat.cast_nonneg i) hNr.le, (div_le_one hNr).mpr (Nat.cast_le.mpr hi.le)⟩,
        ⟨div_nonneg (Nat.cast_nonneg j) hNr.le, (div_le_one hNr).mpr (Nat.cast_le.mpr hj.le)⟩⟩
    have hd : ∀ m dm : ℕ, dm ≤ 1 → dist (((m + dm : ℕ) : ℝ) / N) ((m : ℝ) / N) < δ :=
      fun m dm hdm ↦ by
        rw [Real.dist_eq, show ((m + dm : ℕ) : ℝ) / N - (m : ℝ) / N = (dm : ℝ) / N by
          push_cast; ring, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hNr.le)]
        exact (div_le_div_of_nonneg_right (by exact_mod_cast hdm) hNr.le).trans_lt hstep_lt
    have hcorner : ∀ di ≤ 1, ∀ dj ≤ 1, P (i + di) (j + dj) ∈ B_fn q_idx := fun di hdi dj hdj ↦
      hsubW (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt (hd i di hdi) (hd j dj hdj))
    have hedge : ∀ {a b : E}, a ∈ B_fn q_idx → b ∈ B_fn q_idx →
        segmentPotential g a b = F_fn q_idx b - F_fn q_idx a := fun ha hb ↦
      segmentPotential_eq_sub_of_hasFDerivAt (hg_cont.mono (hB_sub q_idx)) (hF_deriv q_idx)
        ((hB_conv q_idx).segment_subset ha hb)
    have h00 := hcorner 0 (by omega) 0 (by omega); have h10 := hcorner 1 (by omega) 0 (by omega)
    have h01 := hcorner 0 (by omega) 1 (by omega); have h11 := hcorner 1 (by omega) 1 (by omega)
    simp only [add_zero] at h00 h10 h01
    rw [hedge h00 h10, hedge h01 h11, hedge h00 h01, hedge h10 h11]; abel
  let H : ℕ → G := fun j ↦ ∑ i ∈ Finset.range N, segmentPotential g (P i j) (P (i + 1) j)
  let V : ℕ → G := fun i ↦ ∑ j ∈ Finset.range N, segmentPotential g (P i j) (P i (j + 1))
  have hsum_eq : H 0 - H N = V 0 - V N := by
    rw [show H 0 - H N = ∑ j ∈ Finset.range N, (H j - H (j + 1)) by
        simpa [sub_eq_add_neg, add_comm] using (Finset.sum_range_sub (fun j ↦ -H j) N).symm,
      show V 0 - V N = ∑ i ∈ Finset.range N, (V i - V (i + 1)) by
        simpa [sub_eq_add_neg, add_comm] using (Finset.sum_range_sub (fun i ↦ -V i) N).symm]
    simp only [H, V, ← Finset.sum_sub_distrib]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
      hcell i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  have hseg_edge : ∀ (a b : E) (Q : ℕ → E), (∀ k, Q k = a + ((k : ℝ) / N) • (b - a)) →
      (∀ v ∈ Icc (0 : ℝ) 1, (1 - v) • a + v • b ∈ Ω) →
      ∑ k ∈ Finset.range N, segmentPotential g (Q k) (Q (k + 1)) = segmentPotential g a b :=
    fun a b Q hQ hmem ↦ by
      simp_rw [hQ]; exact segmentPotential_sum_subdivide (convex_segment a b)
        (hg_cont.mono fun _ ⟨u, v, _, hv, huv, h⟩ ↦ h ▸ (show u = 1 - v by linarith) ▸
          hmem v ⟨hv, by linarith⟩) (left_mem_segment ℝ a b) (right_mem_segment ℝ a b) hN_pos
  dsimp only [H, V] at hsum_eq
  rwa [hseg_edge p₀₀ p₁₀ _ (fun i ↦ by simp [P, Φ]; module) (fun s hs ↦ by
      simpa using hrect s hs 0 ⟨le_rfl, zero_le_one⟩), hseg_edge p₀₁ p₁₁ _
      (fun i ↦ by simp [P, Φ, div_self hNr.ne']; module) (fun s hs ↦ by
      simpa using hrect s hs 1 ⟨zero_le_one, le_rfl⟩), hseg_edge p₀₀ p₀₁ _
      (fun j ↦ by simp [P, Φ]; module) (fun t ht ↦ by
      simpa using hrect 0 ⟨le_rfl, zero_le_one⟩ t ht), hseg_edge p₁₀ p₁₁ _
      (fun j ↦ by simp [P, Φ, div_self hNr.ne']; module) (fun t ht ↦ by
      simpa using hrect 1 ⟨zero_le_one, le_rfl⟩ t ht)] at hsum_eq

/-- **Segment fundamental theorem of calculus for locally exact continuous `1`-forms**: if `X` is
open and convex, `g : E → (E →L[ℝ] G)` is continuous on `X`, and every point of `X` has an open
neighborhood on which `g` admits a Fréchet primitive (within `X`), then
`segmentPotential g x₀ b - segmentPotential g x₀ a = segmentPotential g a b` for all
`x₀, a, b ∈ X`. -/
theorem segmentPotential_sub_eq_segmentPotential [CompleteSpace G] {X : Set E}
    (hX_open : IsOpen X) (hX_conv : Convex ℝ X) {g : E → (E →L[ℝ] G)} (hg_cont : ContinuousOn g X)
    (hloc : ∀ p ∈ X, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ F_U : E → G, ∀ y ∈ X ∩ U, HasFDerivAt F_U (g y) y)
    {x₀ a b : E} (hx₀ : x₀ ∈ X) (ha : a ∈ X) (hb : b ∈ X) :
    segmentPotential g x₀ b - segmentPotential g x₀ a = segmentPotential g a b := by
  have hloc_ball : ∀ q ∈ X, ∃ B, IsOpen B ∧ Convex ℝ B ∧ q ∈ B ∧ B ⊆ X ∧
      ∃ F_B : E → G, ∀ y ∈ B, HasFDerivAt F_B (g y) y := fun q hq ↦ by
    obtain ⟨U, hUo, hqU, F_U, hFU⟩ := hloc q hq
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hX_open.inter hUo) q ⟨hq, hqU⟩
    exact ⟨Metric.ball q r, Metric.isOpen_ball, convex_ball q r, Metric.mem_ball_self hr,
      fun y hy ↦ (hball hy).1, F_U, fun y hy ↦ hFU y (hball hy)⟩
  have hquad := segmentPotential_quad_of_locally_hasFDerivAt hg_cont hloc_ball
    (p₀₀ := x₀) (p₁₀ := a) (p₀₁ := x₀) (p₁₁ := b) fun s hs t ht ↦
      hX_conv (hX_conv hx₀ ha (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s))
        (hX_conv hx₀ hb (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s))
        (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rw [segmentPotential_self, zero_sub] at hquad; simpa [neg_sub] using congrArg Neg.neg hquad

/-- **Fréchet differentiability of `segmentPotential`**: if `X` is open and convex, `x₀ ∈ X`,
`g : E → (E →L[ℝ] G)` is continuous on `X`, and every point of `X` admits a local Fréchet
primitive for `g`, then `HasFDerivAt (segmentPotential g x₀) (g x) x` at every `x ∈ X`. -/
theorem hasFDerivAt_segmentPotential_of_locally_hasFDerivAt [CompleteSpace G] {X : Set E}
    (hX_open : IsOpen X) (hX_conv : Convex ℝ X) {x₀ : E} (hx₀ : x₀ ∈ X)
    {g : E → (E →L[ℝ] G)} (hg_cont : ContinuousOn g X)
    (hloc : ∀ p ∈ X, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ F_U : E → G, ∀ y ∈ X ∩ U, HasFDerivAt F_U (g y) y)
    {x : E} (hx : x ∈ X) : HasFDerivAt (segmentPotential g x₀) (g x) x :=
  hasFDerivAt_of_sub_eq_segmentPotential hX_open hg_cont hx fun _ hseg ↦
    segmentPotential_sub_eq_segmentPotential hX_open hX_conv hg_cont hloc hx₀ hx
      (hseg (right_mem_segment ℝ _ _))

/-- `ContDiffOn ℝ 1 (segmentPotential g x₀) X` for a continuous locally exact `1`-form `g` on an
open convex set `X`. -/
theorem contDiffOn_one_segmentPotential_of_locally_hasFDerivAt [CompleteSpace G] {X : Set E}
    (hX_open : IsOpen X) (hX_conv : Convex ℝ X) {x₀ : E} (hx₀ : x₀ ∈ X)
    {g : E → (E →L[ℝ] G)} (hg_cont : ContinuousOn g X)
    (hloc : ∀ p ∈ X, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ F_U : E → G,
      ∀ y ∈ X ∩ U, HasFDerivAt F_U (g y) y) :
    ContDiffOn ℝ 1 (segmentPotential g x₀) X := by
  have hderiv : ∀ x ∈ X, HasFDerivAt (segmentPotential g x₀) (g x) x := fun x hx ↦
    hasFDerivAt_segmentPotential_of_locally_hasFDerivAt hX_open hX_conv hx₀ hg_cont hloc hx
  refine contDiffOn_succ_of_fderivWithin (n := 0)
    (fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt) (by simp) ?_
  rw [contDiffOn_zero]; exact hg_cont.congr fun x hx ↦ by
    rw [fderivWithin_eq_fderiv (hX_open.uniqueDiffWithinAt hx) (hderiv x hx).differentiableAt,
      (hderiv x hx).fderiv]

/-- Existential formulation of the global `C¹` potential theorem on an open convex set `X` from
local primitives. -/
theorem exists_hasFDerivAt_of_continuousOn_of_locally_hasFDerivAt [CompleteSpace G] {X : Set E}
    (hX_open : IsOpen X) (hX_conv : Convex ℝ X) {x₀ : E} (hx₀ : x₀ ∈ X)
    {g : E → (E →L[ℝ] G)} (hg_cont : ContinuousOn g X)
    (hloc : ∀ p ∈ X, ∃ U ⊆ X, IsOpen U ∧ Convex ℝ U ∧ p ∈ U ∧
      ∃ F_U : E → G, ∀ y ∈ U, HasFDerivAt F_U (g y) y) :
    (∀ x ∈ X, HasFDerivAt (segmentPotential g x₀) (g x) x) ∧
      ContDiffOn ℝ 1 (segmentPotential g x₀) X ∧
      ∀ a ∈ X, ∀ b ∈ X, segmentPotential g x₀ b - segmentPotential g x₀ a =
        ∫ t in (0 : ℝ)..1, g (a + t • (b - a)) (b - a) := by
  have hloc' : ∀ p ∈ X, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ F_U : E → G,
      ∀ y ∈ X ∩ U, HasFDerivAt F_U (g y) y := fun p hp ↦
    let ⟨U, _, hUo, _, hpU, F_U, hFU⟩ := hloc p hp; ⟨U, hUo, hpU, F_U, fun y hy ↦ hFU y hy.2⟩
  exact ⟨fun x hx ↦ hasFDerivAt_segmentPotential_of_locally_hasFDerivAt hX_open hX_conv hx₀
      hg_cont hloc' hx, contDiffOn_one_segmentPotential_of_locally_hasFDerivAt hX_open hX_conv hx₀
      hg_cont hloc', fun a ha b hb ↦ segmentPotential_sub_eq_segmentPotential hX_open hX_conv
      hg_cont hloc' hx₀ ha hb⟩

end SegmentPotential

/-! ### Local `C¹` gluing across a Lipschitz graph boundary and Luo's extension theorem -/

section LuoConvexExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section GraphGluingHelpers

variable {W U : Set E} {p v₀ y y₁ y₂ : E} {P : E →L[ℝ] E} {ℓ : E →L[ℝ] ℝ}
  {ψ : E → ℝ} {Lψ : NNReal} {δ ε η r_u : ℝ} {g : E → (E →L[ℝ] ℝ)} {c₀ : E →L[ℝ] ℝ}

private lemma segmentPotential_vertical (g : E → (E →L[ℝ] ℝ)) (x' v₀ : E) (s₁ s₂ : ℝ) :
    segmentPotential g (x' + s₁ • v₀) (x' + s₂ • v₀) = ∫ s in s₁..s₂, g (x' + s • v₀) v₀ := by
  by_cases hs : s₂ = s₁; · subst hs; simp
  rw [segmentPotential_def]
  have hdiff : (x' + s₂ • v₀) - (x' + s₁ • v₀) = (s₂ - s₁) • v₀ := by module
  simp_rw [fun t : ℝ ↦ show (x' + s₁ • v₀) + t • ((x' + s₂ • v₀) - (x' + s₁ • v₀)) =
      x' + ((s₂ - s₁) * t + s₁) • v₀ by rw [hdiff, smul_smul, add_assoc, ← add_smul]; congr 2; ring,
    hdiff, map_smul, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]
  have hmul := intervalIntegral.smul_integral_comp_mul_add
    (fun s : ℝ ↦ g (x' + s • v₀) v₀) (s₂ - s₁) s₁ (a := (0 : ℝ)) (b := 1)
  rw [show (s₂ - s₁) * 0 + s₁ = s₁ by ring, show (s₂ - s₁) * 1 + s₁ = s₂ by ring] at hmul
  simpa [smul_eq_mul] using hmul

private lemma graph_const_on_sublevel (hW_open : IsOpen W) (hPv₀ : P v₀ = 0) (hℓv₀ : ℓ v₀ = 1)
    (hψP : ∀ z : E, ψ (P z) = ψ z) (hg_cont : ContinuousOn g W)
    (hconst_neg : ∀ z ∈ W, ℓ z < ψ z → g z = c₀) (hyW : y ∈ W) (hle : ℓ y ≤ ψ y) : g y = c₀ := by
  by_contra hne
  have hv₀_max : 0 < max 1 ‖v₀‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  obtain ⟨ρ, hρ, hg_ρ⟩ := Metric.continuousAt_iff.mp
    (hg_cont.continuousAt (hW_open.mem_nhds hyW)) (dist (g y) c₀ / 2) (half_pos (dist_pos.mpr hne))
  obtain ⟨r_y, hr_y, hball_W⟩ := Metric.isOpen_iff.mp hW_open y hyW
  set η₀ : ℝ := min ρ r_y / (2 * max 1 ‖v₀‖)
  have hη₀ : 0 < η₀ := div_pos (lt_min hρ hr_y) (mul_pos two_pos hv₀_max)
  let z : E := y - η₀ • v₀
  have hz_norm : ‖z - y‖ < min ρ r_y := by
    rw [show z - y = -(η₀ • v₀) by simp [z], norm_neg, norm_smul, Real.norm_of_nonneg hη₀.le]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 ‖v₀‖) hη₀.le).trans_lt
      (by rw [show η₀ * max 1 ‖v₀‖ = min ρ r_y / 2 by dsimp [η₀]; field_simp [hv₀_max.ne']]
          exact half_lt_self (lt_min hρ hr_y))
  have hz_lt : ℓ z < ψ z := by
    rw [← hψP z, show P z = P y by simp [z, hPv₀], hψP y, show ℓ z = ℓ y - η₀ by simp [z, hℓv₀]]
    linarith
  have hd_lt := hg_ρ (by rw [dist_eq_norm]; exact hz_norm.trans_le (min_le_left _ _))
  have hz_W : z ∈ W := hball_W <| by
    rw [Metric.mem_ball, dist_eq_norm]; exact hz_norm.trans_le (min_le_right _ _)
  rw [hconst_neg z hz_W hz_lt, dist_comm] at hd_lt; linarith [dist_pos.mpr hne]

private lemma lifted_graph_chord_subset (hP_idem : ∀ z : E, P (P z) = P z) (hPv₀ : P v₀ = 0)
    (hℓv₀ : ℓ v₀ = 1) (hℓP : ∀ z : E, ℓ (P z) = 0)
    (hψ_lip_δ : LipschitzOnWith Lψ ψ (Metric.ball (P p) δ)) (hψP : ∀ z : E, ψ (P z) = ψ z)
    (hψ_bound : ∀ z : E, dist (P z) (P p) < δ → ψ p - ε / 2 < ψ z ∧ ψ z < ψ p + ε / 2)
    (hy₁B : dist (P y₁) (P p) < δ) (hy₂B : dist (P y₂) (P p) < δ)
    (hη_pos : 0 < η) (hη_ε : η ≤ ε / 4) (hη_ru : η * ‖v₀‖ < r_u / 2) {M : ℕ} (hM_pos : 0 < M)
    (hM_step : (1 + 2 * (Lψ : ℝ) + 2 * (Lψ : ℝ) * ‖v₀‖) * (‖P y₂ - P y₁‖ / M) <
      min (η / 2) (r_u / 2)) {k : ℕ} (hk : k < M) :
    let x' : ℝ → E := fun s ↦ (1 - s) • P y₁ + s • P y₂
    let q_pt : ℕ → E := fun m ↦ x' ((m : ℝ) / M) + (ψ (x' ((m : ℝ) / M)) + η) • v₀
    (∀ z ∈ segment ℝ (q_pt k) (q_pt (k + 1)),
      ((dist (P z) (P p) < δ ∧ ℓ z ∈ Ioo (ψ p - 2 * ε) (ψ p + 2 * ε)) ∧ ψ z < ℓ z) ∧
        dist z (x' ((k : ℝ) / M) + ψ (x' ((k : ℝ) / M)) • v₀) < r_u) ∧
      ‖q_pt (k + 1) - q_pt k‖ ≤ (1 + (Lψ : ℝ) * ‖v₀‖) * ‖P y₂ - P y₁‖ / M := by
  intro x' q_pt; have hM_r_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  let s₀ : ℝ := (k : ℝ) / M; let s₁ : ℝ := ((k + 1 : ℕ) : ℝ) / M
  have hx'_mem : ∀ s ∈ Icc (0 : ℝ) 1, x' s ∈ Metric.ball (P p) δ := fun s hs ↦
    (convex_ball (P p) δ) hy₁B hy₂B (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hx'_P : ∀ s : ℝ, P (x' s) = x' s := fun s ↦ by simp [x', map_add, map_smul, hP_idem]
  have hk_Icc : s₀ ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg k) hM_r_pos.le, (div_le_one hM_r_pos).mpr (Nat.cast_le.mpr hk.le)⟩
  have hk1_Icc : s₁ ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg _) hM_r_pos.le,
    (div_le_one hM_r_pos).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hk))⟩
  have hx'_diff : ∀ b ∈ Icc (0 : ℝ) 1,
      ‖x' ((1 - b) * s₀ + b * s₁) - x' s₀‖ ≤ ‖P y₂ - P y₁‖ / M := fun b hb ↦ by
    have hsc : (1 - b) * s₀ + b * s₁ - s₀ = b / M := by
      dsimp [s₀, s₁]; push_cast; field_simp [hM_r_pos.ne']; ring
    rw [show x' ((1 - b) * s₀ + b * s₁) - x' s₀ = (b / (M : ℝ)) • (P y₂ - P y₁) by
        dsimp [x']; rw [← hsc]; module,
      norm_smul, Real.norm_of_nonneg (div_nonneg hb.1 hM_r_pos.le), div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hb.2) hM_r_pos.le
  have h1_step : ‖x' s₁ - x' s₀‖ ≤ ‖P y₂ - P y₁‖ / M := by
    simpa using hx'_diff 1 ⟨zero_le_one, le_rfl⟩
  have hlip_end : |ψ (x' s₁) - ψ (x' s₀)| ≤ (Lψ : ℝ) * (‖P y₂ - P y₁‖ / M) := by
    rw [← Real.dist_eq]
    exact (hψ_lip_δ.dist_le_mul _ (hx'_mem _ hk1_Icc) _ (hx'_mem _ hk_Icc)).trans
      (by rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_left h1_step (NNReal.coe_nonneg Lψ))
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩; obtain rfl : a = 1 - b := by linarith
    set s_b : ℝ := (1 - b) * s₀ + b * s₁
    have hs_b_Icc : s_b ∈ Icc (0 : ℝ) 1 := (convex_Icc 0 1) hk_Icc hk1_Icc ha hb (by ring)
    have hcomb : (1 - b) • q_pt k + b • q_pt (k + 1) =
        x' s_b + ((1 - b) * ψ (x' s₀) + b * ψ (x' s₁) + η) • v₀ := by
      dsimp [q_pt, x', s_b, s₀, s₁]; module
    have hP_pt : P ((1 - b) • q_pt k + b • q_pt (k + 1)) = x' s_b := by
      rw [hcomb, map_add, hx'_P, map_smul, hPv₀, smul_zero, add_zero]
    have hℓ_pt : ℓ ((1 - b) • q_pt k + b • q_pt (k + 1)) =
        (1 - b) * ψ (x' s₀) + b * ψ (x' s₁) + η := by
      rw [hcomb, map_add, map_smul, hℓv₀, smul_eq_mul, mul_one, ← hx'_P s_b, hℓP, zero_add]
    have hlip_b : |ψ (x' s_b) - ψ (x' s₀)| ≤ (Lψ : ℝ) * (‖P y₂ - P y₁‖ / M) := by
      rw [← Real.dist_eq]
      exact (hψ_lip_δ.dist_le_mul _ (hx'_mem s_b hs_b_Icc) _ (hx'_mem _ hk_Icc)).trans
        (by rw [dist_eq_norm]
            exact mul_le_mul_of_nonneg_left (hx'_diff b ⟨hb, by linarith⟩) (NNReal.coe_nonneg Lψ))
    have hdiff_ℓ : |((1 - b) * ψ (x' s₀) + b * ψ (x' s₁)) - ψ (x' s₀)| ≤
        (Lψ : ℝ) * (‖P y₂ - P y₁‖ / M) := by
      rw [show (1 - b) * ψ (x' s₀) + b * ψ (x' s₁) - ψ (x' s₀) = b * (ψ (x' s₁) - ψ (x' s₀)) by
        ring, abs_mul, abs_of_nonneg hb]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans hlip_end
    have hnn1 : 0 ≤ (Lψ : ℝ) := NNReal.coe_nonneg Lψ
    have hnn2 : 0 ≤ (Lψ : ℝ) * ‖v₀‖ := by positivity
    have h2L : 2 * ((Lψ : ℝ) * (‖P y₂ - P y₁‖ / M)) < η / 2 :=
      (le_of_eq (mul_assoc _ _ _).symm).trans_lt ((mul_le_mul_of_nonneg_right
        (by linarith : 2 * (Lψ : ℝ) ≤ 1 + 2 * (Lψ : ℝ) + 2 * (Lψ : ℝ) * ‖v₀‖)
        (div_nonneg (norm_nonneg _) hM_r_pos.le)).trans_lt (hM_step.trans_le (min_le_left _ _)))
    have hstep_ru : (1 + (Lψ : ℝ) * ‖v₀‖) * (‖P y₂ - P y₁‖ / M) < r_u / 2 :=
      (mul_le_mul_of_nonneg_right
        (by linarith : 1 + (Lψ : ℝ) * ‖v₀‖ ≤ 1 + 2 * (Lψ : ℝ) + 2 * (Lψ : ℝ) * ‖v₀‖)
        (div_nonneg (norm_nonneg _) hM_r_pos.le)).trans_lt (hM_step.trans_le (min_le_right _ _))
    have hbnd_k := hψ_bound (x' s₀) (by rw [hx'_P]; exact hx'_mem _ hk_Icc)
    refine ⟨⟨⟨hP_pt ▸ hx'_mem s_b hs_b_Icc, hℓ_pt ▸ ⟨by linarith [hbnd_k.1, (abs_le.mp hdiff_ℓ).1],
      by linarith [hbnd_k.2, (abs_le.mp hdiff_ℓ).2, hη_ε]⟩⟩, ?_⟩, ?_⟩
    · rw [← hψP ((1 - b) • q_pt k + b • q_pt (k + 1)), hP_pt, hℓ_pt]
      linarith [(abs_le.mp hlip_b).2, (abs_le.mp hdiff_ℓ).1]
    · rw [dist_eq_norm, show ((1 - b) • q_pt k + b • q_pt (k + 1)) - (x' s₀ + ψ (x' s₀) • v₀) =
          (x' s_b - x' s₀) + (b * (ψ (x' s₁) - ψ (x' s₀)) + η) • v₀ by
        dsimp [q_pt, x', s_b, s₀, s₁]; module]
      have hsm : |b * (ψ (x' s₁) - ψ (x' s₀)) + η| * ‖v₀‖ ≤
          ((Lψ : ℝ) * (‖P y₂ - P y₁‖ / M) + η) * ‖v₀‖ := by
        refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (norm_nonneg v₀)
        rw [abs_of_pos hη_pos, abs_mul, abs_of_nonneg hb]
        linarith [(mul_le_of_le_one_left (abs_nonneg _) (by linarith : b ≤ 1)).trans hlip_end]
      have hna := norm_add_le (x' s_b - x' s₀) ((b * (ψ (x' s₁) - ψ (x' s₀)) + η) • v₀)
      rw [norm_smul, Real.norm_eq_abs] at hna
      linarith [add_le_add (hx'_diff b ⟨hb, by linarith⟩) hsm,
        show ‖P y₂ - P y₁‖ / M + ((Lψ : ℝ) * (‖P y₂ - P y₁‖ / M) + η) * ‖v₀‖ =
          (1 + (Lψ : ℝ) * ‖v₀‖) * (‖P y₂ - P y₁‖ / M) + η * ‖v₀‖ by ring]
  · rw [show q_pt (k + 1) - q_pt k = (x' s₁ - x' s₀) + (ψ (x' s₁) - ψ (x' s₀)) • v₀ by
      dsimp [q_pt, s₀, s₁]; module]
    have hna := norm_add_le (x' s₁ - x' s₀) ((ψ (x' s₁) - ψ (x' s₀)) • v₀)
    rw [norm_smul, Real.norm_eq_abs] at hna
    linarith [add_le_add h1_step (mul_le_mul_of_nonneg_right hlip_end (norm_nonneg v₀)),
      show ‖P y₂ - P y₁‖ / M + ((Lψ : ℝ) * (‖P y₂ - P y₁‖ / M)) * ‖v₀‖ =
        (1 + (Lψ : ℝ) * ‖v₀‖) * ‖P y₂ - P y₁‖ / M by ring]

private lemma graph_trace_diff_eq (hW_open : IsOpen W) (hP_idem : ∀ z : E, P (P z) = P z)
    (hPv₀ : P v₀ = 0) (hℓv₀ : ℓ v₀ = 1) (hℓP : ∀ z : E, ℓ (P z) = 0) (hε : 0 < ε)
    (hψ_lip_δ : LipschitzOnWith Lψ ψ (Metric.ball (P p) δ)) (hψP : ∀ z : E, ψ (P z) = ψ z)
    (hψ_bound : ∀ z : E, dist (P z) (P p) < δ → ψ p - ε / 2 < ψ z ∧ ψ z < ψ p + ε / 2)
    (hU_cyl_sub_W : {z : E | dist (P z) (P p) < δ ∧ ℓ z ∈ Ioo (ψ p - 2 * ε) (ψ p + 2 * ε)} ⊆ W)
    (hg_cont : ContinuousOn g W)
    (hg_y_cont : ∀ z : E, dist (P z) (P p) < δ →
      ContinuousOn (fun s : ℝ ↦ g (P z + s • v₀) v₀) (Icc (ψ p - 3 * ε / 2) (ψ p + 3 * ε / 2)))
    (hg_le_graph : ∀ z : E, dist (P z) (P p) < δ → ℓ z ∈ Ioo (ψ p - 2 * ε) (ψ p + 2 * ε) →
      ℓ z ≤ ψ z → g z = c₀) {F_top : E → ℝ}
    (hFU_sub_pos :
      let b_top := ψ p + ε
      let F_U : E → ℝ := fun z ↦ F_top (P z + b_top • v₀) + ∫ s in b_top..(ℓ z), g (P z + s • v₀) v₀
      let Ω_pos :=
        {z : E | (dist (P z) (P p) < δ ∧ ℓ z ∈ Ioo (ψ p - 2 * ε) (ψ p + 2 * ε)) ∧ ψ z < ℓ z}
      ∀ z₁ ∈ Ω_pos, ∀ z₂ ∈ Ω_pos, segment ℝ z₁ z₂ ⊆ Ω_pos →
        F_U z₂ - F_U z₁ = segmentPotential g z₁ z₂)
    (hy₁B : dist (P y₁) (P p) < δ) (hy₂B : dist (P y₂) (P p) < δ) :
    (F_top (P y₂ + (ψ p + ε) • v₀) + ∫ s in (ψ p + ε)..(ψ y₂), g (P y₂ + s • v₀) v₀) -
      (F_top (P y₁ + (ψ p + ε) • v₀) + ∫ s in (ψ p + ε)..(ψ y₁), g (P y₁ + s • v₀) v₀) =
      c₀ ((P y₂ + ψ y₂ • v₀) - (P y₁ + ψ y₁ • v₀)) := by
  set b_top : ℝ := ψ p + ε
  let F_U : E → ℝ := fun z ↦ F_top (P z + b_top • v₀) + ∫ s in b_top..(ℓ z), g (P z + s • v₀) v₀
  set G₁ : ℝ := F_top (P y₁ + b_top • v₀) + ∫ s in b_top..(ψ y₁), g (P y₁ + s • v₀) v₀
  set G₂ : ℝ := F_top (P y₂ + b_top • v₀) + ∫ s in b_top..(ψ y₂), g (P y₂ + s • v₀) v₀
  set D_target : ℝ := c₀ ((P y₂ + ψ y₂ • v₀) - (P y₁ + ψ y₁ • v₀))
  suffices h_arb : ∀ ε₀ > 0, |(G₂ - G₁) - D_target| ≤ ε₀ from
    eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε₀ hε₀ ↦ by simpa using h_arb ε₀ hε₀)
  intro ε₀ hε₀; let x' : ℝ → E := fun s ↦ (1 - s) • P y₁ + s • P y₂
  have hx'_mem : ∀ s ∈ Icc (0 : ℝ) 1, x' s ∈ Metric.ball (P p) δ := fun s hs ↦
    (convex_ball (P p) δ) hy₁B hy₂B (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
  have hx'_P : ∀ s : ℝ, P (x' s) = x' s := fun s ↦ by simp [x', map_add, map_smul, hP_idem]
  let γ_gr : ℝ → E := fun s ↦ x' s + ψ (x' s) • v₀
  have hγ_gr_cont : ContinuousOn γ_gr (Icc (0 : ℝ) 1) :=
    (by fun_prop : Continuous x').continuousOn.add
      ((hψ_lip_δ.continuousOn.comp (by fun_prop : Continuous x').continuousOn hx'_mem).smul
        continuousOn_const)
  have hγ_gr_cyl : ∀ s ∈ Icc (0 : ℝ) 1,
      dist (P (γ_gr s)) (P p) < δ ∧ ℓ (γ_gr s) ∈ Ioo (ψ p - 2 * ε) (ψ p + 2 * ε) := fun s hs ↦ by
    have hbnd := hψ_bound (x' s) (by rw [hx'_P]; exact hx'_mem s hs)
    exact ⟨by simpa [γ_gr, hx'_P, hPv₀] using hx'_mem s hs, by
      rw [show ℓ (γ_gr s) = ψ (x' s) by simp [γ_gr, x', hℓP, hℓv₀]]
      exact ⟨by linarith [hbnd.1], by linarith [hbnd.2]⟩⟩
  have hg_on_gr : ∀ s ∈ Icc (0 : ℝ) 1, g (γ_gr s) = c₀ := fun s hs ↦
    hg_le_graph (γ_gr s) (hγ_gr_cyl s hs).1 (hγ_gr_cyl s hs).2 (by
      rw [← hψP (γ_gr s), show P (γ_gr s) = x' s by simp [γ_gr, hx'_P, hPv₀]]
      simp [γ_gr, x', hℓP, hℓv₀])
  set C_tot : ℝ := 1 + (1 + (Lψ : ℝ) * ‖v₀‖) * ‖P y₂ - P y₁‖; have hC_tot_pos : 0 < C_tot := by
    positivity
  set ε_u : ℝ := ε₀ / (3 * C_tot); have hε_u : 0 < ε_u := by positivity
  have hex_r : ∀ s : Icc (0 : ℝ) 1, ∃ rg > 0, ∀ z, dist z (γ_gr s) < rg → ‖g z - c₀‖ < ε_u := by
    intro s; obtain ⟨rg, hrg, hbg⟩ := Metric.continuousAt_iff.mp
      (hg_cont.continuousAt (hW_open.mem_nhds (hU_cyl_sub_W (hγ_gr_cyl s s.property)))) ε_u hε_u
    refine ⟨rg, hrg, fun z hz ↦ ?_⟩
    have hd := hbg hz
    rwa [hg_on_gr s s.property, dist_eq_norm] at hd
  choose r_gr hr_gr_pos hr_gr_spec using hex_r
  obtain ⟨r_u, hr_u, hleb_gr⟩ := lebesgue_number_lemma_of_metric
    (isCompact_Icc.image_of_continuousOn hγ_gr_cont)
    (fun s : Icc (0 : ℝ) 1 ↦ Metric.isOpen_ball (x := γ_gr s) (ε := r_gr s))
    (by rintro _ ⟨s, hs, rfl⟩
        exact mem_iUnion.mpr ⟨⟨s, hs⟩, Metric.mem_ball_self (hr_gr_pos ⟨s, hs⟩)⟩)
  have hg_near_gr : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : E, dist z (γ_gr s) < r_u → ‖g z - c₀‖ ≤ ε_u :=
    fun s hs z hz ↦ let ⟨si, hsub⟩ := hleb_gr (γ_gr s) ⟨s, hs, rfl⟩; (hr_gr_spec si z (hsub hz)).le
  let J_int : Set ℝ := Icc (ψ p - 3 * ε / 2) (ψ p + 3 * ε / 2)
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_y_cont y₁ hy₁B)
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_y_cont y₂ hy₂B)
  set B_vert : ℝ := max 1 (max B₁ B₂); have hB_vert_pos : 0 < B_vert :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  have hv₀_max : 0 < max 1 ‖v₀‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  set η₀ : ℝ := min (min (ε / 4) (r_u / (4 * max 1 ‖v₀‖))) (ε₀ / (6 * B_vert))
  have hη_pos : 0 < η₀ := by positivity
  have hη_ε : η₀ ≤ ε / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hη_ru : η₀ * ‖v₀‖ < r_u / 2 := (mul_le_mul ((min_le_left _ _).trans (min_le_right _ _))
    (le_max_right 1 ‖v₀‖) (norm_nonneg v₀) (by positivity)).trans_lt (by
      rw [show r_u / (4 * max 1 ‖v₀‖) * max 1 ‖v₀‖ = r_u / 4 by field_simp [hv₀_max.ne']]; linarith)
  have hη_B : 2 * (η₀ * B_vert) ≤ ε₀ / 3 := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hB_vert_pos.le) two_pos.le).trans_eq
    (by field_simp [hB_vert_pos.ne']; ring)
  set K_lip : ℝ := 1 + 2 * (Lψ : ℝ) + 2 * (Lψ : ℝ) * ‖v₀‖
  have hK_lip_pos : 0 < K_lip := by positivity
  set step_req : ℝ := min (η₀ / 2) (r_u / 2) / K_lip
  have hstep_req_pos : 0 < step_req := by positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (‖P y₂ - P y₁‖ / step_req + 1)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0] at hM_gt; simp at hM_gt
    linarith [div_nonneg (norm_nonneg (P y₂ - P y₁)) hstep_req_pos.le]
  have hM_r_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hstep_lt : ‖P y₂ - P y₁‖ / M < step_req := by
    rw [div_lt_iff₀ hM_r_pos]; linarith [(div_lt_iff₀ hstep_req_pos).mp
      (by linarith : ‖P y₂ - P y₁‖ / step_req < M)]
  have hM_step_mul : K_lip * (‖P y₂ - P y₁‖ / M) < min (η₀ / 2) (r_u / 2) :=
    (mul_lt_mul_of_pos_left hstep_lt hK_lip_pos).trans_eq
      (by dsimp [step_req]; exact mul_div_cancel₀ _ hK_lip_pos.ne')
  let q_pt : ℕ → E := fun k ↦ x' ((k : ℝ) / M) + (ψ (x' ((k : ℝ) / M)) + η₀) • v₀
  have hseg_err : ∀ k < M, |(F_U (q_pt (k + 1)) - F_U (q_pt k)) - c₀ (q_pt (k + 1) - q_pt k)| ≤
      ε_u * ((1 + (Lψ : ℝ) * ‖v₀‖) * ‖P y₂ - P y₁‖ / M) := fun k hk ↦ by
    obtain ⟨hseg_both, hdq_norm⟩ := lifted_graph_chord_subset hP_idem hPv₀ hℓv₀ hℓP
      hψ_lip_δ hψP hψ_bound hy₁B hy₂B hη_pos hη_ε hη_ru hM_pos hM_step_mul hk
    have hk_Icc : (k : ℝ) / M ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (Nat.cast_nonneg k) hM_r_pos.le,
      (div_le_one hM_r_pos).mpr (Nat.cast_le.mpr hk.le)⟩
    have hseg_Ω := fun z hz ↦ (hseg_both z hz).1
    rw [hFU_sub_pos _ (hseg_Ω _ (left_mem_segment ℝ _ _)) _ (hseg_Ω _ (right_mem_segment ℝ _ _))
      hseg_Ω, ← Real.norm_eq_abs]
    exact (norm_segmentPotential_sub_apply_le hg_cont (fun z hz ↦ hU_cyl_sub_W (hseg_Ω z hz).1)
      (fun z hz ↦ hg_near_gr _ hk_Icc z (hseg_both z hz).2)).trans
      (mul_le_mul_of_nonneg_left hdq_norm hε_u.le)
  have hsum_err : |(F_U (q_pt M) - F_U (q_pt 0)) - c₀ (q_pt M - q_pt 0)| ≤ ε₀ / 3 := by
    rw [show (F_U (q_pt M) - F_U (q_pt 0)) - c₀ (q_pt M - q_pt 0) = ∑ k ∈ Finset.range M,
      ((F_U (q_pt (k + 1)) - F_U (q_pt k)) - c₀ (q_pt (k + 1) - q_pt k)) by
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ F_U (q_pt k)) M]
      simp_rw [map_sub]; rw [Finset.sum_range_sub (fun k ↦ c₀ (q_pt k)) M]]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k hk ↦ hseg_err k (Finset.mem_range.mp hk))).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      show (M : ℝ) * (ε_u * ((1 + (Lψ : ℝ) * ‖v₀‖) * ‖P y₂ - P y₁‖ / M)) =
        ε_u * ((1 + (Lψ : ℝ) * ‖v₀‖) * ‖P y₂ - P y₁‖) by field_simp [hM_r_pos.ne']]
    have hC_bnd : (1 + (Lψ : ℝ) * ‖v₀‖) * ‖P y₂ - P y₁‖ ≤ C_tot := by dsimp [C_tot]; linarith
    exact (mul_le_mul_of_nonneg_left hC_bnd hε_u.le).trans_eq
      (by dsimp [ε_u]; field_simp [hC_tot_pos.ne'])
  have hq0 : q_pt 0 = P y₁ + (ψ y₁ + η₀) • v₀ := by simp [q_pt, x', hψP]
  have hqM : q_pt M = P y₂ + (ψ y₂ + η₀) • v₀ := by simp [q_pt, x', div_self hM_r_pos.ne', hψP]
  have hFU_shift : ∀ z : E, dist (P z) (P p) < δ → F_U (P z + (ψ z + η₀) • v₀) =
      (F_top (P z + b_top • v₀) + ∫ s in b_top..(ψ z), g (P z + s • v₀) v₀) +
        ∫ s in (ψ z)..(ψ z + η₀), g (P z + s • v₀) v₀ := fun z hzB ↦ by
    have hb := hψ_bound z hzB; dsimp [F_U]
    have hint_z : ∀ {s₁ s₂}, s₁ ∈ J_int → s₂ ∈ J_int →
        IntervalIntegrable (fun s : ℝ ↦ g (P z + s • v₀) v₀) volume s₁ s₂ :=
      fun hs₁ hs₂ ↦ ((hg_y_cont z hzB).mono (uIcc_subset_Icc hs₁ hs₂)).intervalIntegrable
    rw [show P (P z + (ψ z + η₀) • v₀) = P z by simp [hP_idem, hPv₀],
      show ℓ (P z + (ψ z + η₀) • v₀) = ψ z + η₀ by simp [hℓP, hℓv₀], add_assoc]; congr 1
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint_z ⟨by dsimp [b_top]; linarith, by dsimp [b_top]; linarith⟩
        ⟨by linarith [hb.1], by linarith [hb.2]⟩)
      (hint_z ⟨by linarith [hb.1], by linarith [hb.2]⟩
        ⟨by linarith [hb.1], by linarith [hb.2, hη_ε]⟩)).symm
  have hv_err : ∀ z : E, dist (P z) (P p) < δ → (∀ s ∈ J_int, ‖g (P z + s • v₀) v₀‖ ≤ B_vert) →
      |∫ s in (ψ z)..(ψ z + η₀), g (P z + s • v₀) v₀| ≤ η₀ * B_vert := fun z hzB hBz ↦ by
    rw [← Real.norm_eq_abs]; have hb := hψ_bound z hzB
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B_vert) ?_).trans_eq
      (by rw [abs_of_pos (by linarith)]; ring)
    rw [uIoc_of_le (by linarith)]; exact fun s hs ↦
      hBz s ⟨by linarith [hb.1, hs.1], by linarith [hb.2, hs.2, hη_ε]⟩
  set I₁ : ℝ := ∫ s in (ψ y₁)..(ψ y₁ + η₀), g (P y₁ + s • v₀) v₀
  set I₂ : ℝ := ∫ s in (ψ y₂)..(ψ y₂ + η₀), g (P y₂ + s • v₀) v₀
  rw [show c₀ (q_pt M - q_pt 0) = D_target by rw [hq0, hqM]; dsimp [D_target]; congr 1; module,
    hq0, hqM, hFU_shift y₁ hy₁B, hFU_shift y₂ hy₂B] at hsum_err
  change |(G₂ + I₂) - (G₁ + I₁) - D_target| ≤ ε₀ / 3 at hsum_err
  have h1 := abs_add_le (((G₂ + I₂) - (G₁ + I₁) - D_target) + I₁) (-I₂)
  rw [abs_neg, show ((G₂ + I₂) - (G₁ + I₁) - D_target) + I₁ + -I₂ = (G₂ - G₁) - D_target by
    ring] at h1
  linarith [abs_add_le ((G₂ + I₂) - (G₁ + I₁) - D_target) I₁,
    hv_err y₁ hy₁B fun s hs ↦ (hB₁ s hs).trans ((le_max_left B₁ B₂).trans (le_max_right 1 _)),
    hv_err y₂ hy₂B fun s hs ↦ (hB₂ s hs).trans ((le_max_right B₁ B₂).trans (le_max_right 1 _))]

private lemma hasFDerivAt_on_graph_point (hW_open : IsOpen W) (hU_open : IsOpen U)
    (hU_sub_W : U ⊆ W) (hdecomp : ∀ z : E, P z + ℓ z • v₀ = z)
    (hP_idem : ∀ z : E, P (P z) = P z) (hPv₀ : P v₀ = 0) (hℓv₀ : ℓ v₀ = 1)
    (hℓP : ∀ z : E, ℓ (P z) = 0) (hψ_lip_δ : LipschitzOnWith Lψ ψ (Metric.ball (P p) δ))
    (hψP : ∀ z : E, ψ (P z) = ψ z)
    (hψ_bound : ∀ z : E, dist (P z) (P p) < δ → ψ p - ε / 2 < ψ z ∧ ψ z < ψ p + ε / 2)
    (hU_eq : U = {z : E | dist (P z) (P p) < δ ∧ ℓ z ∈ Ioo (ψ p - ε) (ψ p + ε)})
    (hg_cont : ContinuousOn g W) (hgy : g y = c₀) {F_top : E → ℝ}
    (hvert_int : ∀ z : E, dist (P z) (P p) < δ →
      ∀ s₁ ∈ Icc (ψ p - 3 * ε / 2) (ψ p + 3 * ε / 2),
      ∀ s₂ ∈ Icc (ψ p - 3 * ε / 2) (ψ p + 3 * ε / 2),
      IntervalIntegrable (fun s : ℝ ↦ g (P z + s • v₀) v₀) volume s₁ s₂)
    (hFU_neg_diff :
      let F_U : E → ℝ := fun z ↦
        F_top (P z + (ψ p + ε) • v₀) + ∫ s in (ψ p + ε)..(ℓ z), g (P z + s • v₀) v₀
      ∀ z₁ ∈ U, ℓ z₁ ≤ ψ z₁ → ∀ z₂ ∈ U, ℓ z₂ ≤ ψ z₂ → F_U z₂ - F_U z₁ = c₀ (z₂ - z₁))
    (hy : y ∈ U) (hy_eq : ψ y = ℓ y) :
    HasFDerivAt
      (fun z ↦ F_top (P z + (ψ p + ε) • v₀) + ∫ s in (ψ p + ε)..(ℓ z), g (P z + s • v₀) v₀)
      (g y) y := by
  let F_U : E → ℝ := fun z ↦
    F_top (P z + (ψ p + ε) • v₀) + ∫ s in (ψ p + ε)..(ℓ z), g (P z + s • v₀) v₀
  have hy_pair : dist (P y) (P p) < δ ∧ ℓ y ∈ Ioo (ψ p - ε) (ψ p + ε) := by rwa [hU_eq] at hy
  have hε_pos : 0 < ε := by linarith [hy_pair.2.1, hy_pair.2.2]
  rw [hgy, hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε₁ hε₁
  obtain ⟨r_y, hr_y, hball_y⟩ := Metric.isOpen_iff.mp hU_open y hy
  set C_gr : ℝ := 1 + ‖P‖ + (‖ℓ‖ + (Lψ : ℝ) * ‖P‖) * (1 + ‖v₀‖)
  have hC_gr_pos : 0 < C_gr := by positivity
  obtain ⟨δ_g, hδ_g, hg_b⟩ := Metric.continuousAt_iff.mp
    (hg_cont.continuousAt (hW_open.mem_nhds (hU_sub_W hy))) (ε₁ / C_gr) (div_pos hε₁ hC_gr_pos)
  filter_upwards [Metric.ball_mem_nhds (0 : E) (lt_min hr_y (div_pos hδ_g hC_gr_pos))] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hyh_U : y + h ∈ U := hball_y <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hh.trans_le (min_le_left _ _)
  have hyh_pair : dist (P (y + h)) (P p) < δ ∧ ℓ (y + h) ∈ Ioo (ψ p - ε) (ψ p + ε) := by
    rwa [hU_eq] at hyh_U
  by_cases hside : ℓ (y + h) ≤ ψ (y + h)
  · have hdiff := hFU_neg_diff y hy hy_eq.symm.le (y + h) hyh_U hside
    rw [add_sub_cancel_left] at hdiff; change ‖F_U (y + h) - F_U y - c₀ h‖ ≤ ε₁ * ‖h‖
    rw [hdiff, sub_self, norm_zero]; exact mul_nonneg hε₁.le (norm_nonneg h)
  · push Not at hside; let z_gr : E := P (y + h) + ψ (y + h) • v₀
    have hPz : P z_gr = P (y + h) := by simp [z_gr, hP_idem, hPv₀]
    have hℓz : ℓ z_gr = ψ (y + h) := by simp [z_gr, hℓP, hℓv₀]
    have hb_yh := hψ_bound (y + h) hyh_pair.1
    have hz_U : z_gr ∈ U := by
      rw [hU_eq]; exact ⟨hPz ▸ hyh_pair.1, hℓz ▸ ⟨by linarith [hb_yh.1], by linarith [hb_yh.2]⟩⟩
    have hdiff1 : F_U z_gr - F_U y = c₀ (z_gr - y) :=
      hFU_neg_diff y hy hy_eq.symm.le z_gr hz_U (by rw [hℓz, ← hψP z_gr, hPz, hψP])
    have hint_yh := hvert_int (y + h) hyh_pair.1 (ψ (y + h))
      ⟨by linarith [hb_yh.1], by linarith [hb_yh.2]⟩ (ℓ (y + h))
      ⟨by linarith [hyh_pair.2.1], by linarith [hyh_pair.2.2]⟩
    have hdiff2 : F_U (y + h) - F_U z_gr =
        ∫ s in (ψ (y + h))..(ℓ (y + h)), g (P (y + h) + s • v₀) v₀ := by
      dsimp [F_U]; rw [hPz, hℓz]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hvert_int (y + h) hyh_pair.1 (ψ p + ε) ⟨by linarith, by linarith⟩
          (ψ (y + h)) ⟨by linarith [hb_yh.1], by linarith [hb_yh.2]⟩) hint_yh]
    have hh_eq : h = (z_gr - y) + (ℓ (y + h) - ψ (y + h)) • v₀ := by
      calc h = (P (y + h) + ℓ (y + h) • v₀) - y := by rw [hdecomp (y + h), add_sub_cancel_left]
        _ = (z_gr - y) + (ℓ (y + h) - ψ (y + h)) • v₀ := by dsimp only [z_gr]; module
    have hc₀_split : c₀ h = c₀ (z_gr - y) + (ℓ (y + h) - ψ (y + h)) * c₀ v₀ := by
      conv_lhs => rw [hh_eq]
      rw [map_add, map_smul, smul_eq_mul]
    change ‖F_U (y + h) - F_U y - c₀ h‖ ≤ ε₁ * ‖h‖
    rw [show F_U (y + h) - F_U y - c₀ h = (∫ s in (ψ (y + h))..(ℓ (y + h)),
      g (P (y + h) + s • v₀) v₀) - (ℓ (y + h) - ψ (y + h)) * c₀ v₀ by linarith,
      show (∫ s in (ψ (y + h))..(ℓ (y + h)), g (P (y + h) + s • v₀) v₀) -
        (ℓ (y + h) - ψ (y + h)) * c₀ v₀ =
        ∫ s in (ψ (y + h))..(ℓ (y + h)), (g (P (y + h) + s • v₀) - c₀) v₀ by
        simp only [sub_apply]; rw [intervalIntegral.integral_sub hint_yh intervalIntegrable_const]
        simp [intervalIntegral.integral_const, smul_eq_mul]]
    have hψ_diff : |ψ (y + h) - ψ y| ≤ (Lψ : ℝ) * ‖P‖ * ‖h‖ := by
      rw [← hψP (y + h), ← hψP y, ← Real.dist_eq]
      refine (hψ_lip_δ.dist_le_mul _ hyh_pair.1 _ hy_pair.1).trans ?_
      rw [dist_eq_norm, show P (y + h) - P y = P h by simp, mul_assoc]
      exact mul_le_mul_of_nonneg_left (P.le_opNorm h) (NNReal.coe_nonneg Lψ)
    have hlin_expand : (‖ℓ‖ + (Lψ : ℝ) * ‖P‖) * ‖h‖ = ‖ℓ‖ * ‖h‖ + (Lψ : ℝ) * ‖P‖ * ‖h‖ := by ring
    have hgap_le : ℓ (y + h) - ψ (y + h) ≤ (‖ℓ‖ + (Lψ : ℝ) * ‖P‖) * ‖h‖ := by
      have h1 : ℓ (y + h) - ψ (y + h) = ℓ h - (ψ (y + h) - ψ y) := by rw [map_add, hy_eq]; ring
      linarith [(Real.le_norm_self _).trans (ℓ.le_opNorm h), (abs_le.mp hψ_diff).1, hlin_expand]
    have hhh_δ : C_gr * ‖h‖ < δ_g := by
      linarith [(lt_div_iff₀ hC_gr_pos).mp (lt_of_lt_of_le hh (min_le_right _ _))]
    have hle_C1 : ‖P‖ + (‖ℓ‖ + (Lψ : ℝ) * ‖P‖) * ‖v₀‖ ≤ C_gr := by
      dsimp [C_gr]; nlinarith [norm_nonneg P, norm_nonneg ℓ, norm_nonneg v₀, NNReal.coe_nonneg Lψ]
    have hle_C2 : ‖v₀‖ * (‖ℓ‖ + (Lψ : ℝ) * ‖P‖) ≤ C_gr := by
      dsimp [C_gr]; nlinarith [norm_nonneg P, norm_nonneg ℓ, norm_nonneg v₀, NNReal.coe_nonneg Lψ]
    have hbnd_s : ∀ s ∈ uIoc (ψ (y + h)) (ℓ (y + h)),
        ‖(g (P (y + h) + s • v₀) - c₀) v₀‖ ≤ (ε₁ / C_gr) * ‖v₀‖ := by
      rw [uIoc_of_le hside.le]; intro s hs
      have hs_abs : |s - ℓ y| ≤ (‖ℓ‖ + (Lψ : ℝ) * ‖P‖) * ‖h‖ := by
        have h2 : ℓ (y + h) - ℓ y ≤ ‖ℓ‖ * ‖h‖ := by
          rw [map_add, add_sub_cancel_left]; exact (Real.le_norm_self _).trans (ℓ.le_opNorm h)
        have hnn1 : 0 ≤ ‖ℓ‖ * ‖h‖ := by positivity
        have hnn2 : 0 ≤ (Lψ : ℝ) * ‖P‖ * ‖h‖ := by positivity
        rw [abs_le]; exact ⟨by linarith [(abs_le.mp hψ_diff).1, hs.1, hy_eq, hlin_expand],
          by linarith [hs.2, hlin_expand]⟩
      have hd_y : dist (P (y + h) + s • v₀) y < δ_g := by
        rw [dist_eq_norm, show P (y + h) + s • v₀ - y = P h + (s - ℓ y) • v₀ by
          conv_lhs => enter [2]; rw [← hdecomp y]
          simp only [map_add]; module]
        refine ((norm_add_le _ _).trans ?_).trans_lt hhh_δ
        rw [norm_smul, Real.norm_eq_abs]
        linarith [add_le_add (P.le_opNorm h) (mul_le_mul_of_nonneg_right hs_abs (norm_nonneg v₀)),
          mul_le_mul_of_nonneg_right hle_C1 (norm_nonneg h)]
      exact ((g (P (y + h) + s • v₀) - c₀).le_opNorm v₀).trans
        (mul_le_mul_of_nonneg_right (by rw [← hgy, ← dist_eq_norm]; exact (hg_b hd_y).le)
          (norm_nonneg v₀))
    have hnorm_int := (intervalIntegral.norm_integral_le_of_norm_le_const hbnd_s).trans_eq
      (by rw [abs_of_pos (sub_pos.mpr hside)])
    refine (hnorm_int.trans (show (ε₁ / C_gr) * ‖v₀‖ * (ℓ (y + h) - ψ (y + h)) ≤
      (ε₁ / C_gr) * (C_gr * ‖h‖) by
      linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgap_le (norm_nonneg v₀))
        (div_nonneg hε₁.le hC_gr_pos.le), mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hle_C2 (norm_nonneg h))
        (div_nonneg hε₁.le hC_gr_pos.le)])).trans_eq (by field_simp [hC_gr_pos.ne'])

private lemma gluedPrimitive_sub_on_sublevel (hW_open : IsOpen W)
    (hdecomp : ∀ z : E, P z + ℓ z • v₀ = z) (hP_idem : ∀ z : E, P (P z) = P z)
    (hPv₀ : P v₀ = 0) (hℓv₀ : ℓ v₀ = 1) (hℓP : ∀ z : E, ℓ (P z) = 0) (hε : 0 < ε)
    (hψ_lip_δ : LipschitzOnWith Lψ ψ (Metric.ball (P p) δ)) (hψP : ∀ z : E, ψ (P z) = ψ z)
    (hψ_bound : ∀ z : E, dist (P z) (P p) < δ → ψ p - ε / 2 < ψ z ∧ ψ z < ψ p + ε / 2)
    (hU_cyl_sub_W : {z : E | dist (P z) (P p) < δ ∧ ℓ z ∈ Ioo (ψ p - 2 * ε) (ψ p + 2 * ε)} ⊆ W)
    (hg_cont : ContinuousOn g W)
    (hg_y_cont : ∀ z : E, dist (P z) (P p) < δ →
      ContinuousOn (fun s : ℝ ↦ g (P z + s • v₀) v₀) (Icc (ψ p - 3 * ε / 2) (ψ p + 3 * ε / 2)))
    (hg_le_graph : ∀ z : E, dist (P z) (P p) < δ → ℓ z ∈ Ioo (ψ p - 2 * ε) (ψ p + 2 * ε) →
      ℓ z ≤ ψ z → g z = c₀) {F_top : E → ℝ}
    (hFU_sub_pos :
      let b_top := ψ p + ε
      let F_U : E → ℝ := fun z ↦ F_top (P z + b_top • v₀) + ∫ s in b_top..(ℓ z), g (P z + s • v₀) v₀
      let Ω_pos :=
        {z : E | (dist (P z) (P p) < δ ∧ ℓ z ∈ Ioo (ψ p - 2 * ε) (ψ p + 2 * ε)) ∧ ψ z < ℓ z}
      ∀ z₁ ∈ Ω_pos, ∀ z₂ ∈ Ω_pos, segment ℝ z₁ z₂ ⊆ Ω_pos →
        F_U z₂ - F_U z₁ = segmentPotential g z₁ z₂)
    (hy₁ : dist (P y₁) (P p) < δ ∧ ℓ y₁ ∈ Ioo (ψ p - ε) (ψ p + ε)) (hle₁ : ℓ y₁ ≤ ψ y₁)
    (hy₂ : dist (P y₂) (P p) < δ ∧ ℓ y₂ ∈ Ioo (ψ p - ε) (ψ p + ε)) (hle₂ : ℓ y₂ ≤ ψ y₂) :
    (F_top (P y₂ + (ψ p + ε) • v₀) + ∫ s in (ψ p + ε)..(ℓ y₂), g (P y₂ + s • v₀) v₀) -
      (F_top (P y₁ + (ψ p + ε) • v₀) + ∫ s in (ψ p + ε)..(ℓ y₁), g (P y₁ + s • v₀) v₀) =
      c₀ (y₂ - y₁) := by
  set b_top : ℝ := ψ p + ε
  have hsplit_y : ∀ z : E, dist (P z) (P p) < δ ∧ ℓ z ∈ Ioo (ψ p - ε) (ψ p + ε) → ℓ z ≤ ψ z →
      F_top (P z + b_top • v₀) + ∫ s in b_top..(ℓ z), g (P z + s • v₀) v₀ =
        (F_top (P z + b_top • v₀) + ∫ s in b_top..(ψ z), g (P z + s • v₀) v₀) +
          (ℓ z - ψ z) * c₀ v₀ := fun z hz hle ↦ by
    have hb := hψ_bound z hz.1
    have hint : ∀ s₁ s₂, s₁ ∈ Icc (ψ p - 3 * ε / 2) (ψ p + 3 * ε / 2) →
        s₂ ∈ Icc (ψ p - 3 * ε / 2) (ψ p + 3 * ε / 2) →
        IntervalIntegrable (fun s : ℝ ↦ g (P z + s • v₀) v₀) volume s₁ s₂ :=
      fun s₁ s₂ hs₁ hs₂ ↦ ((hg_y_cont z hz.1).mono (uIcc_subset_Icc hs₁ hs₂)).intervalIntegrable
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint b_top (ψ z) ⟨by dsimp [b_top]; linarith, by dsimp [b_top]; linarith⟩
        ⟨by linarith [hb.1], by linarith [hb.2]⟩)
      (hint (ψ z) (ℓ z) ⟨by linarith [hb.1], by linarith [hb.2]⟩
        ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩), ← add_assoc]; congr 1
    rw [intervalIntegral.integral_congr (g := fun _ ↦ c₀ v₀) fun s hs ↦ by
      rw [uIcc_of_ge hle] at hs
      exact congrArg (· v₀) (hg_le_graph (P z + s • v₀) (by simpa [hP_idem, hPv₀] using hz.1)
        (by rw [show ℓ (P z + s • v₀) = s by simp [hℓP, hℓv₀]]
            exact ⟨by linarith [hz.2.1, hs.1], by linarith [hb.2, hs.2]⟩)
        (by rw [show ℓ (P z + s • v₀) = s by simp [hℓP, hℓv₀], ← hψP (P z + s • v₀),
              show P (P z + s • v₀) = P z by simp [hP_idem, hPv₀], hψP]; exact hs.2))]
    simp [intervalIntegral.integral_const, smul_eq_mul]
  rw [hsplit_y y₂ hy₂ hle₂, hsplit_y y₁ hy₁ hle₁]
  have hgdiff := graph_trace_diff_eq hW_open hP_idem hPv₀ hℓv₀ hℓP hε hψ_lip_δ hψP hψ_bound
    hU_cyl_sub_W hg_cont hg_y_cont hg_le_graph hFU_sub_pos hy₁.1 hy₂.1
  dsimp only [b_top]; linarith [show c₀ ((P y₂ + ψ y₂ • v₀) - (P y₁ + ψ y₁ • v₀)) +
    ((ℓ y₂ - ψ y₂) * c₀ v₀ - (ℓ y₁ - ψ y₁) * c₀ v₀) = c₀ (y₂ - y₁) by
    conv_rhs => rw [← hdecomp y₂, ← hdecomp y₁]
    simp only [map_sub, map_add, map_smul, smul_eq_mul]; ring]

end GraphGluingHelpers

/-- **Local `C¹` primitive across a locally Lipschitz hyperplane graph**: let `P : E →L[ℝ] E` and
`ℓ : E →L[ℝ] ℝ` decompose `E` along `v₀` via `P y + ℓ y • v₀ = y`, `P v₀ = 0`, `ℓ v₀ = 1`,
`ℓ (P y) = 0`, and let `ψ : E → ℝ` satisfy `ψ (P y) = ψ y`, `ℓ p = ψ p`, and
`LipschitzOnWith Lψ ψ (Metric.ball (P p) δ₀)` (`0 < δ₀`). Suppose `W` is an open neighborhood of
`p` on which `g : E → (E →L[ℝ] ℝ)` is continuous, `g` admits local Fréchet primitives on
`{y ∈ W | ψ y < ℓ y}`, and `g y = c₀` on `{y ∈ W | ℓ y < ψ y}`. Then `p` admits an open convex
neighborhood `U ⊆ W` and a local `C¹` primitive `F_U : E → ℝ` with
`∀ y ∈ U, HasFDerivAt F_U (g y) y`. -/
theorem hasFDerivAt_local_of_graph_const {W : Set E} (hW_open : IsOpen W) {p v₀ : E} (hpW : p ∈ W)
    {P : E →L[ℝ] E} {ℓ : E →L[ℝ] ℝ} (hdecomp : ∀ y : E, P y + ℓ y • v₀ = y)
    (hPv₀ : P v₀ = 0) (hℓv₀ : ℓ v₀ = 1) (hℓP : ∀ y : E, ℓ (P y) = 0)
    {ψ : E → ℝ} {Lψ : NNReal} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hψ_lip : LipschitzOnWith Lψ ψ (Metric.ball (P p) δ₀))
    (hψP : ∀ y : E, ψ (P y) = ψ y) (hp_on_graph : ℓ p = ψ p)
    {g : E → (E →L[ℝ] ℝ)} (hg_cont : ContinuousOn g W)
    (hloc_pos : ∀ q ∈ W, ψ q < ℓ q → ∃ V, IsOpen V ∧ q ∈ V ∧ ∃ F_V : E → ℝ,
      ∀ y ∈ W ∩ V, ψ y < ℓ y → HasFDerivAt F_V (g y) y)
    {c₀ : E →L[ℝ] ℝ} (hconst_neg : ∀ y ∈ W, ℓ y < ψ y → g y = c₀) :
    ∃ U ⊆ W, IsOpen U ∧ Convex ℝ U ∧ p ∈ U ∧ ∃ F_U : E → ℝ, ∀ y ∈ U, HasFDerivAt F_U (g y) y := by
  have hPp : P p + ψ p • v₀ = p := hp_on_graph ▸ hdecomp p
  have hP_idem : ∀ y : E, P (P y) = P y := fun y ↦ by
    have h1 := congrArg P (hdecomp y); rwa [map_add, map_smul, hPv₀, smul_zero, add_zero] at h1
  have hℓ_vert : ∀ (y : E) (s : ℝ), ℓ (P y + s • v₀) = s := fun y s ↦ by
    rw [map_add, hℓP, map_smul, hℓv₀, smul_eq_mul, mul_one, zero_add]
  obtain ⟨rW, hrW, hballW⟩ := Metric.isOpen_iff.mp hW_open p hpW
  have hv₀_max : 0 < max 1 ‖v₀‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  set ε : ℝ := rW / (4 * max 1 ‖v₀‖); have hε : 0 < ε := by positivity
  obtain ⟨δ₁, hδ₁, hψ_ball⟩ := Metric.continuousAt_iff.mp
    (hψ_lip.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ₀)))
    (ε / 2) (half_pos hε)
  set δ : ℝ := min (min δ₀ δ₁) (rW / 4); have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (by linarith)
  let B' : Set E := P ⁻¹' Metric.ball (P p) δ
  have hcyl_oc : ∀ a b : ℝ, IsOpen (B' ∩ ℓ ⁻¹' Ioo a b) ∧ Convex ℝ (B' ∩ ℓ ⁻¹' Ioo a b) :=
    fun a b ↦ ⟨(Metric.isOpen_ball.preimage P.continuous).inter (isOpen_Ioo.preimage ℓ.continuous),
      ((convex_ball (P p) δ).linear_preimage P.toLinearMap).inter
        ((convex_Ioo a b).linear_preimage ℓ.toLinearMap)⟩
  let U : Set E := B' ∩ ℓ ⁻¹' Ioo (ψ p - ε) (ψ p + ε)
  let U_cyl : Set E := B' ∩ ℓ ⁻¹' Ioo (ψ p - 2 * ε) (ψ p + 2 * ε)
  have hpU : p ∈ U := ⟨Metric.mem_ball_self hδ, by
    change ℓ p ∈ Ioo (ψ p - ε) (ψ p + ε); rw [hp_on_graph]; exact ⟨by linarith, by linarith⟩⟩
  have hU_cyl_sub_W : U_cyl ⊆ W := by
    rintro y ⟨hyB, hyℓ⟩; refine hballW ?_; rw [Metric.mem_ball, dist_eq_norm]
    have hy_sub : y - p = (P y - P p) + (ℓ y - ψ p) • v₀ := by
      nth_rw 1 [← hdecomp y, ← hPp]; module
    have hPy : ‖P y - P p‖ < rW / 4 :=
      (dist_eq_norm (P y) (P p) ▸ Metric.mem_ball.mp hyB).trans_le (min_le_right _ _)
    have hℓy : |ℓ y - ψ p| < 2 * ε := abs_lt.mpr ⟨by linarith [hyℓ.1], by linarith [hyℓ.2]⟩
    have hv₀_bound : |ℓ y - ψ p| * ‖v₀‖ ≤ rW / 2 :=
      (mul_le_mul hℓy.le (le_max_right 1 ‖v₀‖) (norm_nonneg v₀) (by linarith)).trans_eq
        (by dsimp [ε]; field_simp [hv₀_max.ne']; ring)
    refine (hy_sub ▸ norm_add_le _ _).trans_lt ?_; rw [norm_smul, Real.norm_eq_abs]; linarith
  have hU_sub_W : U ⊆ W := (inter_subset_inter_right B'
    (preimage_mono (Ioo_subset_Ioo (by linarith) (by linarith)))).trans hU_cyl_sub_W
  have hψ_bound : ∀ y : E, dist (P y) (P p) < δ → ψ p - ε / 2 < ψ y ∧ ψ y < ψ p + ε / 2 :=
    fun y hd ↦ by
      have hlt := hψ_ball (lt_of_lt_of_le hd ((min_le_left _ _).trans (min_le_right _ _)))
      rw [hψP y, hψP p, Real.dist_eq, abs_lt] at hlt; exact ⟨by linarith, by linarith⟩
  have hg_le_graph : ∀ y ∈ U_cyl, ℓ y ≤ ψ y → g y = c₀ := fun y hy hle ↦
    graph_const_on_sublevel hW_open hPv₀ hℓv₀ hψP hg_cont hconst_neg (hU_cyl_sub_W hy) hle
  let U_top : Set E := B' ∩ ℓ ⁻¹' Ioo (ψ p + ε / 2) (ψ p + 2 * ε)
  have hU_top_W : U_top ⊆ W := (inter_subset_inter_right B'
    (preimage_mono (Ioo_subset_Ioo (by linarith) le_rfl))).trans hU_cyl_sub_W
  set b_top : ℝ := ψ p + ε; let τ : E → E := fun y ↦ P y + b_top • v₀
  have hτ_mem : ∀ y ∈ B', τ y ∈ U_top := fun y hyB ↦ ⟨by simpa [B', τ, hP_idem, hPv₀] using hyB,
    by rw [mem_preimage, hℓ_vert]; exact ⟨by linarith, by linarith⟩⟩
  let F_top : E → ℝ := segmentPotential g (τ p)
  have hF_top_deriv : ∀ y ∈ U_top, HasFDerivAt F_top (g y) y := fun y hy ↦
    hasFDerivAt_segmentPotential_of_locally_hasFDerivAt (hcyl_oc _ _).1 (hcyl_oc _ _).2
      (hτ_mem p hpU.1) (hg_cont.mono hU_top_W) (fun q hq ↦
        let ⟨V, hVo, hqV, F_V, hFV⟩ := hloc_pos q (hU_top_W hq) ((hψ_bound q hq.1).2.trans hq.2.1)
        ⟨V, hVo, hqV, F_V, fun w ⟨hw_top, hwV⟩ ↦
          hFV w ⟨hU_top_W hw_top, hwV⟩ ((hψ_bound w hw_top.1).2.trans hw_top.2.1)⟩) hy
  let F_U : E → ℝ := fun y ↦ F_top (τ y) + ∫ s in b_top..(ℓ y), g (P y + s • v₀) v₀
  let J_int : Set ℝ := Icc (ψ p - 3 * ε / 2) (ψ p + 3 * ε / 2)
  have hg_y_cont : ∀ y : E, dist (P y) (P p) < δ →
      ContinuousOn (fun s : ℝ ↦ g (P y + s • v₀) v₀) J_int := fun y hyB ↦
    (ContinuousLinearMap.apply ℝ ℝ v₀).continuous.comp_continuousOn
      (hg_cont.comp (by fun_prop : Continuous fun s : ℝ ↦ P y + s • v₀).continuousOn fun s hs ↦
        hU_cyl_sub_W ⟨by simpa [B', hP_idem, hPv₀] using hyB,
          by rw [mem_preimage, hℓ_vert]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩)
  have hvert_int : ∀ y : E, dist (P y) (P p) < δ → ∀ s₁ ∈ J_int, ∀ s₂ ∈ J_int,
      IntervalIntegrable (fun s : ℝ ↦ g (P y + s • v₀) v₀) volume s₁ s₂ :=
    fun y hyB s₁ hs₁ s₂ hs₂ ↦ ((hg_y_cont y hyB).mono (uIcc_subset_Icc hs₁ hs₂)).intervalIntegrable
  have hvert_pot : ∀ y : E,
      segmentPotential g y (τ y) = -∫ s in b_top..(ℓ y), g (P y + s • v₀) v₀ := fun y ↦ by
    nth_rw 1 [← hdecomp y]; rw [segmentPotential_swap, segmentPotential_vertical g (P y) v₀ _ _]
  let Ω_pos : Set E := {y ∈ U_cyl | ψ y < ℓ y}
  have hψ_lip_δ : LipschitzOnWith Lψ ψ (Metric.ball (P p) δ) :=
    hψ_lip.mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
  have hψ_cont_B : ContinuousOn ψ B' :=
    (hψ_lip_δ.continuousOn.comp P.continuous.continuousOn fun _ hy ↦ hy).congr
      fun y _ ↦ (hψP y).symm
  have hΩ_pos_open : IsOpen Ω_pos := by
    rw [isOpen_iff_mem_nhds]; rintro y ⟨hy_cyl, hy_lt⟩
    filter_upwards [(hcyl_oc _ _).1.mem_nhds hy_cyl,
      ((hψ_cont_B.continuousAt ((Metric.isOpen_ball.preimage P.continuous).mem_nhds hy_cyl.1)
        ).prodMk_nhds ℓ.continuous.continuousAt).eventually
        ((isOpen_lt continuous_fst continuous_snd).mem_nhds hy_lt)] with z hz1 hz2 using ⟨hz1, hz2⟩
  have hloc_Ω_pos : ∀ q ∈ Ω_pos, ∃ B, IsOpen B ∧ Convex ℝ B ∧ q ∈ B ∧ B ⊆ Ω_pos ∧
      ∃ F_B : E → ℝ, ∀ y ∈ B, HasFDerivAt F_B (g y) y := fun q ⟨hq_cyl, hq_lt⟩ ↦ by
    obtain ⟨V, hVo, hqV, F_V, hFV⟩ := hloc_pos q (hU_cyl_sub_W hq_cyl) hq_lt
    obtain ⟨r_q, hr_q, hbq⟩ := Metric.isOpen_iff.mp (hΩ_pos_open.inter hVo) q ⟨⟨hq_cyl, hq_lt⟩, hqV⟩
    exact ⟨Metric.ball q r_q, Metric.isOpen_ball, convex_ball q r_q, Metric.mem_ball_self hr_q,
      fun y hy ↦ (hbq hy).1, F_V,
      fun y hy ↦ hFV y ⟨hU_cyl_sub_W (hbq hy).1.1, (hbq hy).2⟩ (hbq hy).1.2⟩
  have hFU_sub_pos : ∀ y₁ ∈ Ω_pos, ∀ y₂ ∈ Ω_pos, segment ℝ y₁ y₂ ⊆ Ω_pos →
      F_U y₂ - F_U y₁ = segmentPotential g y₁ y₂ := fun y₁ hy₁ y₂ hy₂ hseg ↦ by
    have hrect : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        (1 - t) • ((1 - s) • y₁ + s • y₂) + t • ((1 - s) • τ y₁ + s • τ y₂) ∈ Ω_pos := by
      intro s hs t ht; let γs : E := (1 - s) • y₁ + s • y₂
      have hγs_pos : γs ∈ Ω_pos :=
        hseg ⟨1 - s, s, sub_nonneg.mpr hs.2, hs.1, sub_add_cancel 1 s, rfl⟩
      have hτ_comb : (1 - s) • τ y₁ + s • τ y₂ = τ γs := by
        simp only [τ, γs, map_add, map_smul]; rw [show (1 - s) • (P y₁ + b_top • v₀) +
          s • (P y₂ + b_top • v₀) = ((1 - s) • P y₁ + s • P y₂) + b_top • v₀ by
          rw [← one_smul ℝ (b_top • v₀), ← sub_add_cancel 1 s]; module]
      change (1 - t) • γs + t • ((1 - s) • τ y₁ + s • τ y₂) ∈ Ω_pos; rw [hτ_comb]
      let pt : E := (1 - t) • γs + t • τ γs
      have hpt_eq : pt = P γs + ((1 - t) * ℓ γs + t * b_top) • v₀ := by
        dsimp only [pt, τ]; nth_rw 1 [← hdecomp γs]
        rw [show (1 - t) • (P γs + ℓ γs • v₀) + t • (P γs + b_top • v₀) =
          P γs + ((1 - t) * ℓ γs + t * b_top) • v₀ by
          rw [← one_smul ℝ (P γs), ← sub_add_cancel 1 t]; module]
      have hτ_cyl : τ γs ∈ U_cyl := ⟨by simpa [B', τ, hP_idem, hPv₀] using hγs_pos.1.1,
        by rw [mem_preimage, hℓ_vert]; exact ⟨by linarith, by linarith⟩⟩
      refine ⟨(hcyl_oc _ _).2 hγs_pos.1 hτ_cyl (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t), ?_⟩
      change ψ pt < ℓ pt
      rw [← hψP pt, show P pt = P γs by simp [hpt_eq, hP_idem, hPv₀], hψP γs,
        show ℓ pt = (1 - t) * ℓ γs + t * b_top by rw [hpt_eq, hℓ_vert]]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0; · simpa using hγs_pos.2
      have hb_lt : ψ γs < b_top :=
        (hψ_bound γs hγs_pos.1.1).2.trans (by linarith : ψ p + ε / 2 < b_top)
      nlinarith [hγs_pos.2, sub_nonneg.mpr ht.2]
    have hquad := segmentPotential_quad_of_locally_hasFDerivAt (Ω := Ω_pos)
      (hg_cont.mono fun y hy ↦ hU_cyl_sub_W hy.1) hloc_Ω_pos hrect
    rw [segmentPotential_eq_sub_of_hasFDerivAt (hg_cont.mono hU_top_W) hF_top_deriv
      ((hcyl_oc _ _).2.segment_subset (hτ_mem y₁ hy₁.1.1) (hτ_mem y₂ hy₂.1.1)),
      hvert_pot y₁, hvert_pot y₂] at hquad
    dsimp [F_U]; linarith
  have hFU_neg_diff : ∀ y₁ ∈ U, ℓ y₁ ≤ ψ y₁ → ∀ y₂ ∈ U, ℓ y₂ ≤ ψ y₂ →
      F_U y₂ - F_U y₁ = c₀ (y₂ - y₁) := fun y₁ hy₁ hle₁ y₂ hy₂ hle₂ ↦
    gluedPrimitive_sub_on_sublevel hW_open hdecomp hP_idem hPv₀ hℓv₀ hℓP hε hψ_lip_δ hψP hψ_bound
      hU_cyl_sub_W hg_cont hg_y_cont (fun y hy1 hy2 hle ↦ hg_le_graph y ⟨hy1, hy2⟩ hle)
      hFU_sub_pos hy₁ hle₁ hy₂ hle₂
  refine ⟨U, hU_sub_W, (hcyl_oc _ _).1, (hcyl_oc _ _).2, hpU, F_U, fun y hy ↦ ?_⟩
  rcases lt_trichotomy (ψ y) (ℓ y) with hy_pos | hy_eq | hy_neg
  · have hy_Ω : y ∈ Ω_pos := ⟨⟨hy.1, ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩, hy_pos⟩
    exact hasFDerivAt_of_sub_eq_segmentPotential hΩ_pos_open
      (hg_cont.mono fun z hz ↦ hU_cyl_sub_W hz.1) hy_Ω fun z hseg ↦
      hFU_sub_pos y hy_Ω z (hseg (right_mem_segment ℝ _ _)) hseg
  · exact hasFDerivAt_on_graph_point hW_open (hcyl_oc _ _).1 hU_sub_W hdecomp hP_idem hPv₀ hℓv₀ hℓP
      hψ_lip_δ hψP hψ_bound rfl hg_cont
      (hg_le_graph y ⟨hy.1, ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩ hy_eq.symm.le)
      hvert_int hFU_neg_diff hy hy_eq
  · rw [hconst_neg y (hU_sub_W hy) hy_neg]
    have hlin : HasFDerivAt (fun z ↦ F_U y + c₀ (z - y)) c₀ y :=
      ((c₀.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const y)).const_add (F_U y)).congr_fderiv
        (by simp)
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [(hcyl_oc _ _).1.mem_nhds hy, (ℓ.continuous.continuousAt.prodMk_nhds
      (hψ_cont_B.continuousAt ((Metric.isOpen_ball.preimage P.continuous).mem_nhds hy.1))
      ).eventually ((isOpen_lt continuous_fst continuous_snd).mem_nhds hy_neg)] with z hzU hlt
    linarith [hFU_neg_diff y hy hy_neg.le z hzU hlt.le]

/-- **Luo's `C¹` Convex Extension Theorem**: if `X` is open and convex, `x₀ ∈ X`,
`g : E → (E →L[ℝ] ℝ)` is continuous on `X` and locally exact around every point of `X`, `A ⊆ X`
is open such that local primitives of `g` are locally convex on `A`, and `X \ A` is covered by
countably many sets `K α` on each of which `g` is constant (within `X`), then
`segmentPotential g x₀` is `C¹` and convex on `X` with Fréchet derivative `g`. -/
theorem luo_convex_extension {X A : Set E} (hX_open : IsOpen X) (hX_conv : Convex ℝ X)
    {x₀ : E} (hx₀ : x₀ ∈ X) {g : E → (E →L[ℝ] ℝ)} (hg_cont : ContinuousOn g X)
    (hloc : ∀ p ∈ X, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ F_U : E → ℝ, ∀ y ∈ X ∩ U, HasFDerivAt F_U (g y) y)
    (hA_sub : A ⊆ X) (hA_open : IsOpen A)
    (hA_conv : ∀ x ∈ A, ∃ U ⊆ A, IsOpen U ∧ Convex ℝ U ∧ x ∈ U ∧
      ∃ F_U : E → ℝ, (∀ y ∈ U, HasFDerivAt F_U (g y) y) ∧ ConvexOn ℝ U F_U)
    {ι : Type*} [Countable ι] {K : ι → Set E} (hcov : X \ A ⊆ ⋃ α : ι, K α)
    (hconst : ∀ α : ι, ∀ x ∈ X ∩ K α, ∀ y ∈ X ∩ K α, g x = g y) :
    ConvexOn ℝ X (segmentPotential g x₀) ∧ ContDiffOn ℝ 1 (segmentPotential g x₀) X ∧
      ∀ x ∈ X, HasFDerivAt (segmentPotential g x₀) (g x) x := by
  have hderiv : ∀ x ∈ X, HasFDerivAt (segmentPotential g x₀) (g x) x := fun x hx ↦
    hasFDerivAt_segmentPotential_of_locally_hasFDerivAt hX_open hX_conv hx₀ hg_cont hloc hx
  refine ⟨convexOn_of_hasFDerivAt_of_locallyConvexOn_of_countable_const hX_conv hg_cont hderiv
    hA_open (fun x hxA ↦ ?_) hcov hconst,
    contDiffOn_one_segmentPotential_of_locally_hasFDerivAt hX_open hX_conv hx₀ hg_cont hloc, hderiv⟩
  obtain ⟨U, hUA, hUo, hUc, hxU, F_U, hFU_deriv, hFU_conv⟩ := hA_conv x hxA
  refine ⟨U, hUA, hUo, hUc, hxU,
    (hFU_conv.add_const (segmentPotential g x₀ x - F_U x)).congr fun y hyU ↦ ?_⟩
  dsimp only [Pi.add_apply]
  linarith [segmentPotential_sub_eq_segmentPotential hX_open hX_conv hg_cont hloc hx₀
    (hUA.trans hA_sub hxU) (hUA.trans hA_sub hyU),
    segmentPotential_eq_sub_of_hasFDerivAt (hg_cont.mono (hUA.trans hA_sub)) hFU_deriv
      (hUc.segment_subset hxU hyU)]

private lemma concave_extension_of_neg {X : Set E} (hX_open : IsOpen X) (hX_conv : Convex ℝ X)
    {x₀ : E} (hx₀ : x₀ ∈ X) {g : E → (E →L[ℝ] ℝ)} (hg_cont : ContinuousOn g X)
    (hneg : ConvexOn ℝ X (segmentPotential (-g) x₀) ∧ ContDiffOn ℝ 1 (segmentPotential (-g) x₀) X ∧
      ∀ x ∈ X, HasFDerivAt (segmentPotential (-g) x₀) ((-g) x) x) :
    ConcaveOn ℝ X (segmentPotential g x₀) ∧ ContDiffOn ℝ 1 (segmentPotential g x₀) X ∧
      ∀ x ∈ X, HasFDerivAt (segmentPotential g x₀) (g x) x := by
  rw [show segmentPotential (-g) x₀ = -segmentPotential g x₀ from
    funext fun x ↦ segmentPotential_neg g x₀ x] at hneg
  have hderiv : ∀ x ∈ X, HasFDerivAt (segmentPotential g x₀) (g x) x :=
    fun x hx ↦ by simpa using (hneg.2.2 x hx).neg
  exact ⟨neg_convexOn_iff.mp hneg.1, contDiffOn_one_segmentPotential_of_locally_hasFDerivAt
    hX_open hX_conv hx₀ hg_cont (fun p hp ↦ ⟨X, hX_open, hp, _, fun y hy ↦ hderiv y hy.1⟩), hderiv⟩

/-- **Luo's `C¹` Concave Extension Theorem**: dual of `Convex.luo_convex_extension`. -/
theorem luo_concave_extension {X A : Set E} (hX_open : IsOpen X) (hX_conv : Convex ℝ X)
    {x₀ : E} (hx₀ : x₀ ∈ X) {g : E → (E →L[ℝ] ℝ)} (hg_cont : ContinuousOn g X)
    (hloc : ∀ p ∈ X, ∃ U, IsOpen U ∧ p ∈ U ∧ ∃ F_U : E → ℝ, ∀ y ∈ X ∩ U, HasFDerivAt F_U (g y) y)
    (hA_sub : A ⊆ X) (hA_open : IsOpen A)
    (hA_conc : ∀ x ∈ A, ∃ U ⊆ A, IsOpen U ∧ Convex ℝ U ∧ x ∈ U ∧
      ∃ F_U : E → ℝ, (∀ y ∈ U, HasFDerivAt F_U (g y) y) ∧ ConcaveOn ℝ U F_U)
    {ι : Type*} [Countable ι] {K : ι → Set E} (hcov : X \ A ⊆ ⋃ α : ι, K α)
    (hconst : ∀ α : ι, ∀ x ∈ X ∩ K α, ∀ y ∈ X ∩ K α, g x = g y) :
    ConcaveOn ℝ X (segmentPotential g x₀) ∧ ContDiffOn ℝ 1 (segmentPotential g x₀) X ∧
      ∀ x ∈ X, HasFDerivAt (segmentPotential g x₀) (g x) x :=
  concave_extension_of_neg hX_open hX_conv hx₀ hg_cont <| luo_convex_extension hX_open hX_conv hx₀
    hg_cont.neg (fun p hp ↦ let ⟨U, hUo, hpU, F_U, hFU⟩ := hloc p hp
      ⟨U, hUo, hpU, -F_U, fun y hy ↦ (hFU y hy).neg⟩)
    hA_sub hA_open (fun x hx ↦ let ⟨U, hUA, hUo, hUc, hxU, F_U, hFU, hFc⟩ := hA_conc x hx
      ⟨U, hUA, hUo, hUc, hxU, -F_U, fun y hy ↦ (hFU y hy).neg, hFc.neg⟩)
    hcov (fun α x hx y hy ↦ neg_inj.mpr (hconst α x hx y hy))

/-- **Combined Luo Convex Extension across Locally Lipschitz Graph Boundaries**: if `X` is open and
convex, `A ⊆ X` is open, `g : E → (E →L[ℝ] ℝ)` is continuous on `X`, locally exact with locally
convex primitives on `A`, `X \ A` is covered by countably many constant-gradient pieces `K α`, and
every point `p ∈ X \ A` either has an open neighborhood inside `X` where `g` is constant or lies on
a locally Lipschitz hyperplane graph separating `A` from a constant-gradient side, then `X` admits
a global `C¹` convex potential `F = segmentPotential g x₀` with `HasFDerivAt F (g x) x` on `X`. -/
theorem exists_convexOn_contDiffOn_one_of_locallyConvexOn_graph_const {X A : Set E}
    (hX_open : IsOpen X) (hX_conv : Convex ℝ X) {x₀ : E} (hx₀ : x₀ ∈ X)
    {g : E → (E →L[ℝ] ℝ)} (hg_cont : ContinuousOn g X) (hA_sub : A ⊆ X) (hA_open : IsOpen A)
    (hA_conv : ∀ x ∈ A, ∃ U ⊆ A, IsOpen U ∧ Convex ℝ U ∧ x ∈ U ∧
      ∃ F_U : E → ℝ, (∀ y ∈ U, HasFDerivAt F_U (g y) y) ∧ ConvexOn ℝ U F_U)
    {ι : Type*} [Countable ι] {K : ι → Set E} (hcov : X \ A ⊆ ⋃ α : ι, K α)
    (hconst : ∀ α : ι, ∀ x ∈ X ∩ K α, ∀ y ∈ X ∩ K α, g x = g y)
    (hbdry : ∀ p ∈ X \ A,
      (∃ W ⊆ X, IsOpen W ∧ p ∈ W ∧ ∃ c₀ : E →L[ℝ] ℝ, ∀ y ∈ W, g y = c₀) ∨
      (∃ (W : Set E) (v₀ : E) (P : E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ) (ψ : E → ℝ) (Lψ : NNReal)
          (δ₀ : ℝ) (c₀ : E →L[ℝ] ℝ),
        W ⊆ X ∧ IsOpen W ∧ p ∈ W ∧ 0 < δ₀ ∧
        (∀ y : E, P y + ℓ y • v₀ = y) ∧ P v₀ = 0 ∧ ℓ v₀ = 1 ∧ (∀ y : E, ℓ (P y) = 0) ∧
        LipschitzOnWith Lψ ψ (Metric.ball (P p) δ₀) ∧ (∀ y : E, ψ (P y) = ψ y) ∧ ℓ p = ψ p ∧
        (∀ y ∈ W, ψ y < ℓ y → y ∈ A) ∧ (∀ y ∈ W, ℓ y < ψ y → g y = c₀))) :
    ConvexOn ℝ X (segmentPotential g x₀) ∧ ContDiffOn ℝ 1 (segmentPotential g x₀) X ∧
      ∀ x ∈ X, HasFDerivAt (segmentPotential g x₀) (g x) x := by
  refine luo_convex_extension hX_open hX_conv hx₀ hg_cont (fun p hpX ↦ ?_) hA_sub hA_open hA_conv
    hcov hconst
  by_cases hpA : p ∈ A
  · obtain ⟨U, _, hUo, _, hpU, F_U, hFU, _⟩ := hA_conv p hpA
    exact ⟨U, hUo, hpU, F_U, fun y hy ↦ hFU y hy.2⟩
  · rcases hbdry p ⟨hpX, hpA⟩ with ⟨W, _, hWo, hpW, c₀, hc₀⟩ |
      ⟨W, v₀, P, ℓ, ψ, Lψ, δ₀, c₀, hWX, hWo, hpW, hδ₀, hdec, hPv₀, hℓv₀, hℓP, hlip, hψP, hpon,
        hWA, hWneg⟩
    · exact ⟨W, hWo, hpW, c₀, fun y hy ↦ by rw [hc₀ y hy.2]; exact c₀.hasFDerivAt⟩
    · obtain ⟨U, _, hUo, _, hpU, F_U, hFU⟩ := hasFDerivAt_local_of_graph_const hWo hpW hdec
        hPv₀ hℓv₀ hℓP hδ₀ hlip hψP hpon (hg_cont.mono hWX)
        (fun q hqW hq_pos ↦ let ⟨V, _, hVo, _, hqV, F_V, hFV, _⟩ := hA_conv q (hWA q hqW hq_pos)
          ⟨V, hVo, hqV, F_V, fun y hy _ ↦ hFV y hy.2⟩) hWneg
      exact ⟨U, hUo, hpU, F_U, fun y hy ↦ hFU y hy.2⟩

/-- **Combined Luo Concave Extension across Locally Lipschitz Graph Boundaries**: dual of
`Convex.exists_convexOn_contDiffOn_one_of_locallyConvexOn_graph_const`. -/
theorem exists_concaveOn_contDiffOn_one_of_locallyConcaveOn_graph_const {X A : Set E}
    (hX_open : IsOpen X) (hX_conv : Convex ℝ X) {x₀ : E} (hx₀ : x₀ ∈ X)
    {g : E → (E →L[ℝ] ℝ)} (hg_cont : ContinuousOn g X) (hA_sub : A ⊆ X) (hA_open : IsOpen A)
    (hA_conc : ∀ x ∈ A, ∃ U ⊆ A, IsOpen U ∧ Convex ℝ U ∧ x ∈ U ∧
      ∃ F_U : E → ℝ, (∀ y ∈ U, HasFDerivAt F_U (g y) y) ∧ ConcaveOn ℝ U F_U)
    {ι : Type*} [Countable ι] {K : ι → Set E} (hcov : X \ A ⊆ ⋃ α : ι, K α)
    (hconst : ∀ α : ι, ∀ x ∈ X ∩ K α, ∀ y ∈ X ∩ K α, g x = g y)
    (hbdry : ∀ p ∈ X \ A,
      (∃ W ⊆ X, IsOpen W ∧ p ∈ W ∧ ∃ c₀ : E →L[ℝ] ℝ, ∀ y ∈ W, g y = c₀) ∨
      (∃ (W : Set E) (v₀ : E) (P : E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ) (ψ : E → ℝ) (Lψ : NNReal)
          (δ₀ : ℝ) (c₀ : E →L[ℝ] ℝ),
        W ⊆ X ∧ IsOpen W ∧ p ∈ W ∧ 0 < δ₀ ∧
        (∀ y : E, P y + ℓ y • v₀ = y) ∧ P v₀ = 0 ∧ ℓ v₀ = 1 ∧ (∀ y : E, ℓ (P y) = 0) ∧
        LipschitzOnWith Lψ ψ (Metric.ball (P p) δ₀) ∧ (∀ y : E, ψ (P y) = ψ y) ∧ ℓ p = ψ p ∧
        (∀ y ∈ W, ψ y < ℓ y → y ∈ A) ∧ (∀ y ∈ W, ℓ y < ψ y → g y = c₀))) :
    ConcaveOn ℝ X (segmentPotential g x₀) ∧ ContDiffOn ℝ 1 (segmentPotential g x₀) X ∧
      ∀ x ∈ X, HasFDerivAt (segmentPotential g x₀) (g x) x :=
  concave_extension_of_neg hX_open hX_conv hx₀ hg_cont <|
    exists_convexOn_contDiffOn_one_of_locallyConvexOn_graph_const hX_open hX_conv hx₀ hg_cont.neg
      hA_sub hA_open (fun x hx ↦ let ⟨U, hUA, hUo, hUc, hxU, F_U, hFU, hFc⟩ := hA_conc x hx
        ⟨U, hUA, hUo, hUc, hxU, -F_U, fun y hy ↦ (hFU y hy).neg, hFc.neg⟩)
      hcov (fun α x hx y hy ↦ neg_inj.mpr (hconst α x hx y hy)) fun p hp ↦ (hbdry p hp).imp
        (fun ⟨W, hWX, hWo, hpW, c₀, hc₀⟩ ↦ ⟨W, hWX, hWo, hpW, -c₀, fun y hy ↦ by simp [hc₀ y hy]⟩)
        (fun ⟨W, v₀, P, ℓ, ψ, Lψ, δ₀, c₀, hWX, hWo, hpW, hδ₀, hd, hP0, hℓ0, hℓP, hl, hψP, hp0,
            hWA, hWn⟩ ↦
          ⟨W, v₀, P, ℓ, ψ, Lψ, δ₀, -c₀, hWX, hWo, hpW, hδ₀, hd, hP0, hℓ0, hℓP, hl, hψP, hp0, hWA,
            fun y hy hlt ↦ by simp [hWn y hy hlt]⟩)

end LuoConvexExtension

/-! ### Non-vacuity and hypothesis-sharpness witnesses -/

section Witnesses

/-- Piecewise quadratic-linear `C¹` convex witness on `ℝ`: `x ^ 2 / 2` for `0 < x` and `0` for
`x ≤ 0`, modeling Luo's constant-gradient extension across `{0}`. -/
noncomputable def piecewiseQuadLin (x : ℝ) : ℝ := if 0 < x then x ^ 2 / 2 else 0

/-- Definitional unfolding of `Convex.piecewiseQuadLin`. -/
theorem piecewiseQuadLin_def (x : ℝ) :
    piecewiseQuadLin x = if 0 < x then x ^ 2 / 2 else 0 := by rw [piecewiseQuadLin]

@[grind =]
theorem piecewiseQuadLin_zero : piecewiseQuadLin 0 = 0 := by simp [piecewiseQuadLin_def]

@[simp]
theorem piecewiseQuadLin_of_pos {x : ℝ} (hx : 0 < x) :
    piecewiseQuadLin x = x ^ 2 / 2 := by simp [piecewiseQuadLin_def, hx]

@[simp]
theorem piecewiseQuadLin_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    piecewiseQuadLin x = 0 := by simp [piecewiseQuadLin_def, not_lt.mpr hx]

private lemma hasDerivAt_piecewiseQuadLin (x : ℝ) : HasDerivAt piecewiseQuadLin (max x 0) x := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · rw [max_eq_left hx.le]
    exact (((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)).congr_of_eventuallyEq <| by
      filter_upwards [(isOpen_lt' (0 : ℝ)).mem_nhds hx] with y hy using piecewiseQuadLin_of_pos hy
  · rw [max_self, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (mul_pos two_pos hε)] with h hh
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hh
    by_cases hh0 : 0 < h
    · rw [zero_add, piecewiseQuadLin_of_pos hh0, piecewiseQuadLin_zero, sub_zero, smul_zero,
        sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [abs_of_pos hh0] at hh ⊢; nlinarith
    · rw [zero_add, piecewiseQuadLin_of_nonpos (not_lt.mp hh0), piecewiseQuadLin_zero, sub_zero,
        smul_zero, sub_zero, norm_zero]; exact mul_nonneg hε.le (norm_nonneg h)
  · rw [max_eq_right hx.le]; exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq <| by
      filter_upwards [(isOpen_gt' (0 : ℝ)).mem_nhds hx] with y hy
        using piecewiseQuadLin_of_nonpos hy.le

private lemma convexOn_half_sq : ConvexOn ℝ Set.univ (fun y : ℝ ↦ y ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  have hdiff : (a + b) * (a * (x ^ 2 / 2) + b * (y ^ 2 / 2)) - (a * x + b * y) ^ 2 / 2 =
      a * b * (x - y) ^ 2 / 2 := by ring
  rw [hab, one_mul] at hdiff; linarith [show 0 ≤ a * b * (x - y) ^ 2 / 2 by positivity]

private lemma continuousOn_relu_oneForm :
    ContinuousOn (fun y : ℝ ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (max y 0)) Set.univ :=
  ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ 1).continuous.comp
    (continuous_id.max continuous_const)).continuousOn

/-- `piecewiseQuadLin` coincides with the `segmentPotential` of `x ↦ (1 : ℝ →L[ℝ] ℝ).smulRight
(max x 0)` from `0`. -/
theorem piecewiseQuadLin_eq_segmentPotential (x : ℝ) : piecewiseQuadLin x =
    segmentPotential (fun y : ℝ ↦ (1 : ℝ →L[ℝ] ℝ).smulRight (max y 0)) 0 x := by
  have heq := segmentPotential_eq_sub_of_hasFDerivAt continuousOn_relu_oneForm
    (fun y _ ↦ (hasDerivAt_piecewiseQuadLin y).hasFDerivAt) (subset_univ (segment ℝ 0 x))
  rw [piecewiseQuadLin_zero, sub_zero] at heq; exact heq.symm

/-- Non-vacuity witness for Luo's convex extension: `piecewiseQuadLin` is globally convex on `ℝ`. -/
theorem convexOn_piecewiseQuadLin : ConvexOn ℝ Set.univ piecewiseQuadLin :=
  convexOn_of_hasFDerivAt_of_locallyConvexOn_of_countable_const (A := Ioi (0 : ℝ))
    convex_univ continuousOn_relu_oneForm (fun x _ ↦ (hasDerivAt_piecewiseQuadLin x).hasFDerivAt)
    isOpen_Ioi (fun x hx ↦ ⟨Ioi 0, Subset.rfl, isOpen_Ioi, convex_Ioi 0, hx,
      (convexOn_half_sq.subset (subset_univ _) (convex_Ioi 0)).congr
        fun y hy ↦ (piecewiseQuadLin_of_pos (mem_Ioi.mp hy)).symm⟩)
    (ι := Unit) (K := fun _ ↦ Iic 0) (fun y hy ↦ mem_iUnion.mpr ⟨(), not_lt.mp hy.2⟩)
    fun _ y₁ hy₁ y₂ hy₂ ↦ by
      simp [max_eq_right (show y₁ ≤ 0 from hy₁.2), max_eq_right (show y₂ ≤ 0 from hy₂.2)]

/-- `piecewiseQuadLin` is globally `C¹` on `ℝ` (`ContDiff ℝ 1 piecewiseQuadLin`). -/
theorem contDiff_one_piecewiseQuadLin : ContDiff ℝ 1 piecewiseQuadLin :=
  contDiffOn_univ.mp <| (contDiffOn_one_segmentPotential_of_locally_hasFDerivAt isOpen_univ
    convex_univ (mem_univ (0 : ℝ)) continuousOn_relu_oneForm fun p _ ↦
      ⟨Set.univ, isOpen_univ, mem_univ p, piecewiseQuadLin,
        fun y _ ↦ (hasDerivAt_piecewiseQuadLin y).hasFDerivAt⟩).congr
    fun x _ ↦ piecewiseQuadLin_eq_segmentPotential x

/-- Two-dimensional `[Nontrivial]` non-vacuity witness instantiating
`exists_convexOn_contDiffOn_one_of_locallyConvexOn_graph_const` on `ℝ × ℝ` across the hyperplane
graph `{p : ℝ × ℝ | p.2 = 0}`. -/
theorem luo_convex_extension_witness_prod :
    let ℓ : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
    let g : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun x ↦ max x.2 0 • ℓ
    ConvexOn ℝ Set.univ (segmentPotential g 0) ∧ ContDiffOn ℝ 1 (segmentPotential g 0) Set.univ ∧
      ∀ x : ℝ × ℝ, HasFDerivAt (segmentPotential g 0) (g x) x := by
  intro ℓ g; let P : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0
  let A : Set (ℝ × ℝ) := {x | 0 < x.2}
  have hA_open : IsOpen A := isOpen_lt continuous_const continuous_snd
  have hg_cont : ContinuousOn g Set.univ :=
    ((continuous_snd.max continuous_const).smul continuous_const).continuousOn
  have hA_conv : ∀ x ∈ A, ∃ U ⊆ A, IsOpen U ∧ Convex ℝ U ∧ x ∈ U ∧
      ∃ F_U : ℝ × ℝ → ℝ, (∀ y ∈ U, HasFDerivAt F_U (g y) y) ∧ ConvexOn ℝ U F_U := fun x hx ↦
    ⟨A, Subset.rfl, hA_open, (convex_Ioi 0).linear_preimage ℓ.toLinearMap, hx,
      fun y ↦ y.2 ^ 2 / 2, fun y (hy : 0 < y.2) ↦ by
        have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) y.2 y.2 :=
          ((hasDerivAt_pow 2 y.2).div_const 2).congr_deriv (by ring)
        exact (hd.hasFDerivAt.comp y ℓ.hasFDerivAt).congr_fderiv
          (ContinuousLinearMap.ext fun w ↦ by simp [g, ℓ, max_eq_left hy.le]; ring),
      (convexOn_half_sq.comp_linearMap ℓ.toLinearMap).subset (subset_univ _)
        ((convex_Ioi 0).linear_preimage ℓ.toLinearMap)⟩
  have hres := exists_convexOn_contDiffOn_one_of_locallyConvexOn_graph_const (X := Set.univ)
    (A := A) isOpen_univ convex_univ (mem_univ (0 : ℝ × ℝ)) hg_cont (subset_univ A) hA_open
    hA_conv (ι := Unit) (K := fun _ ↦ {x : ℝ × ℝ | x.2 ≤ 0})
    (fun y hy ↦ mem_iUnion.mpr ⟨(), not_lt.mp (show ¬ 0 < y.2 from hy.2)⟩)
    (fun _ y₁ hy₁ y₂ hy₂ ↦ by
      simp [g, max_eq_right (show y₁.2 ≤ 0 from hy₁.2), max_eq_right (show y₂.2 ≤ 0 from hy₂.2)])
    fun p hp ↦ (lt_or_eq_of_le (not_lt.mp (show ¬ 0 < p.2 from hp.2))).elim
      (fun hp_neg ↦ Or.inl ⟨{y : ℝ × ℝ | y.2 < 0}, subset_univ _,
        isOpen_lt continuous_snd continuous_const, hp_neg, 0,
        fun y hy ↦ by have hy_lt : y.2 < 0 := hy; simp [g, max_eq_right hy_lt.le]⟩)
      (fun hp_zero ↦ Or.inr ⟨Set.univ, (0, 1), P, ℓ, fun _ ↦ 0, 0, 1, 0, subset_univ _,
        isOpen_univ, mem_univ p, one_pos, fun y ↦ by ext <;> simp [P, ℓ], rfl, rfl, fun _ ↦ rfl,
        fun _ _ _ _ ↦ by simp, fun _ ↦ rfl, hp_zero, fun y _ hy ↦ hy,
        fun y _ hy ↦ by simp [g, max_eq_right (show y.2 ≤ 0 from hy.le)]⟩)
  exact ⟨hres.1, hres.2.1, fun x ↦ hres.2.2 x (mem_univ x)⟩

/-- Hypothesis-sharpness witness for `monotoneOn_Icc_of_locallyMonotone_of_countable_const`:
dropping continuity on `Icc 0 1` allows a locally monotone function on `Ioo 0 1` to fail
monotonicity on `Icc 0 1`. -/
theorem not_monotoneOn_step_jump :
    ¬ MonotoneOn (fun t : ℝ ↦ if t = 0 then (1 : ℝ) else 0) (Icc 0 1) := fun hmono ↦ by
  have hle := hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  norm_num at hle

/-- Hypothesis-sharpness witness for `monotoneOn_Icc_of_locallyMonotone_of_countable_const`:
dropping the countable-constant covering of `Icc 0 1 \ U` (`U = ∅`) allows the continuous function
`t ↦ -t` to fail monotonicity on `Icc 0 1`. -/
theorem not_monotoneOn_neg_id :
    ContinuousOn (fun t : ℝ ↦ -t) (Icc 0 1) ∧ ¬ MonotoneOn (fun t : ℝ ↦ -t) (Icc 0 1) :=
  ⟨continuous_neg.continuousOn, fun hmono ↦ by
    linarith [hmono (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one]⟩

end Witnesses

end Convex
