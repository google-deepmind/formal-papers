/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Asplund.Defs
public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.Module.LocallyConvex

import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Global Convex Functions, Eyland–Sharp Asymptotic Seminorms, and Convexity Sharpness

This module establishes the global continuous convex function characterizations and the
Eyland–Sharp asymptotic seminorm characterizations of Gâteaux differentiability spaces
($\mathrm{GDS}$), Fréchet differentiability spaces ($\mathrm{FDS}$), weak Asplund spaces
($\mathrm{WASP}$), and Asplund spaces ($\mathrm{ASP}$) in locally convex analysis, together with
the convexity sharpness witnesses on $\mathbb{R}$.

## Main declarations

- **Global continuous convex characterizations**:
  `isGateauxDiffTVS_iff_forall_univ`, `isFrechetDiffTVS_iff_forall_univ`,
  `isWeakAsplundTVS_iff_forall_univ`, `isAsplundTVS_iff_forall_univ`.
- **Eyland–Sharp asymptotic seminorms**:
  `IsPreAsymptoticSeminorm`, `isPreAsymptoticSeminorm_def`, `isPreAsymptoticSeminorm_iff`,
  `IsAsymptoticSeminorm`, `isAsymptoticSeminorm_def`, `isAsymptoticSeminorm_iff`,
  `IsPreAsymptoticSeminorm.exists_continuous_seminorm`,
  `IsAsymptoticSeminorm.exists_continuous_seminorm`, `Seminorm.convexOn_univ`,
  `Seminorm.isAsymptoticSeminorm`, `isGateauxDiffTVS_iff_forall_isAsymptoticSeminorm`,
  `isFrechetDiffTVS_iff_forall_isAsymptoticSeminorm`,
  `isWeakAsplundTVS_iff_forall_isAsymptoticSeminorm`,
  `isAsplundTVS_iff_forall_isAsymptoticSeminorm`.
- **Convexity sharpness witnesses**:
  `isPreAsymptoticSeminorm_abs_add_cos_add_one`, `not_convexOn_abs_add_cos_add_one`,
  `takagi`, `takagiPlusAbs`, `isPreAsymptoticSeminorm_takagiPlusAbs`,
  `not_tvsGateauxDifferentiableAt_takagiPlusAbs`, `not_bornDifferentiableAt_takagiPlusAbs`.

## References

* Jerzy Kakol, Arkady Leiderman, *On the product of Weak Asplund locally convex spaces*,
  arXiv:2412.10221 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Metric ContinuousLinearMap Topology
open scoped Pointwise NNReal
/-! ### Section 1: Gâteaux calculus helpers, dense-$G_\delta$ gluing, and global convex functions -/

section GateauxHelpersAndGluing

private lemma tvsGateauxDifferentiableAt_const_real {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (c : ℝ) (x₀ : E) :
    TVSGateauxDifferentiableAt ℝ (fun _ : E ↦ c) x₀ :=
  ⟨0, hasTVSGateauxDerivAt_real_iff.mpr fun _ ε hε ↦ ⟨1, zero_lt_one, fun _ _ _ ↦ by
    simpa using hε⟩⟩

private lemma TVSGateauxDifferentiableAt.add_real {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f g : E → ℝ} {x₀ : E} (hf : TVSGateauxDifferentiableAt ℝ f x₀)
    (hg : TVSGateauxDifferentiableAt ℝ g x₀) :
    TVSGateauxDifferentiableAt ℝ (fun x ↦ f x + g x) x₀ := by
  rcases hf with ⟨f', hf'⟩; rcases hg with ⟨g', hg'⟩
  refine ⟨f' + g', hasTVSGateauxDerivAt_real_iff.mpr fun v ε hε ↦ ?_⟩
  rcases hasTVSGateauxDerivAt_real_iff.mp hf' v (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, hs₁⟩
  rcases hasTVSGateauxDerivAt_real_iff.mp hg' v (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, hs₂⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht₀ ht ↦ ?_⟩
  have h1 := hs₁ t ht₀ (ht.trans_le (min_le_left _ _))
  have h2 := hs₂ t ht₀ (ht.trans_le (min_le_right _ _))
  have hrew : ((f (x₀ + t • v) + g (x₀ + t • v)) - (f x₀ + g x₀)) / t - (f' + g') v =
      ((f (x₀ + t • v) - f x₀) / t - f' v) + ((g (x₀ + t • v) - g x₀) / t - g' v) := by
    simp only [add_apply]; ring
  rw [hrew]; exact (abs_add_le _ _).trans_lt (by linarith)

private lemma TVSGateauxDifferentiableAt.const_smul_real {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → ℝ} {x₀ : E} (c : ℝ) (hf : TVSGateauxDifferentiableAt ℝ f x₀) :
    TVSGateauxDifferentiableAt ℝ (fun x ↦ c * f x) x₀ := by
  rcases hf with ⟨f', hf'⟩
  refine ⟨c • f', hasTVSGateauxDerivAt_real_iff.mpr fun v ε hε ↦ ?_⟩
  rcases hasTVSGateauxDerivAt_real_iff.mp hf' v (ε / (|c| + 1)) (div_pos hε (by positivity))
    with ⟨δ, hδ, hs⟩
  refine ⟨δ, hδ, fun t ht₀ ht ↦ ?_⟩
  have h1 := hs t ht₀ ht
  have hrew : (c * f (x₀ + t • v) - c * f x₀) / t - (c • f') v =
      c * ((f (x₀ + t • v) - f x₀) / t - f' v) := by
    simp only [smul_apply, smul_eq_mul]; ring
  rw [hrew, abs_mul]
  calc
    |c| * |(f (x₀ + t • v) - f x₀) / t - f' v|
        ≤ (|c| + 1) * |(f (x₀ + t • v) - f x₀) / t - f' v| := by gcongr; linarith
    _ < (|c| + 1) * (ε / (|c| + 1)) := by gcongr
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma TVSGateauxDifferentiableAt.sub_real {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f g : E → ℝ} {x₀ : E} (hf : TVSGateauxDifferentiableAt ℝ f x₀)
    (hg : TVSGateauxDifferentiableAt ℝ g x₀) :
    TVSGateauxDifferentiableAt ℝ (fun x ↦ f x - g x) x₀ := by
  simpa [sub_eq_add_neg] using hf.add_real (hg.const_smul_real (-1))

private lemma TVSGateauxDifferentiableAt.comp_add_right_real {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] {f : E → ℝ} {x₀ : E} (a : E)
    (hf : TVSGateauxDifferentiableAt ℝ f (x₀ + a)) :
    TVSGateauxDifferentiableAt ℝ (fun x ↦ f (x + a)) x₀ := by
  rcases hf with ⟨f', hf'⟩
  refine ⟨f', hasTVSGateauxDerivAt_real_iff.mpr fun v ε hε ↦ ?_⟩
  rcases hasTVSGateauxDerivAt_real_iff.mp hf' v ε hε with ⟨δ, hδ, hs⟩
  exact ⟨δ, hδ, fun t ht₀ ht ↦ by simpa only [add_right_comm x₀ (t • v) a] using hs t ht₀ ht⟩

private lemma dense_of_local_dense {Z : Type*} [TopologicalSpace Z] {Ω : Set Z}
    (h : ∀ z : Z, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧ Dense {x : U | x.val ∈ Ω}) :
    Dense Ω := by
  rw [dense_iff_inter_open]
  intro O hOo ⟨z₀, hz₀O⟩
  rcases h z₀ with ⟨U, hUo, hz₀U, hUd⟩
  rcases hUd.inter_open_nonempty (Subtype.val ⁻¹' O) (hOo.preimage continuous_subtypeVal)
    ⟨⟨z₀, hz₀U⟩, hz₀O⟩ with ⟨x, hxO, hxΩ⟩
  exact ⟨x.val, hxO, hxΩ⟩

/-- Local-to-global dense-$G_\delta$ gluing on an arbitrary topological space via a maximal
pairwise disjoint family of open subsets, without requiring `BaireSpace`. -/
private lemma exists_isGδ_dense_of_local {Z : Type*} [TopologicalSpace Z] {Ω : Set Z}
    (h : ∀ z : Z, ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
      ∃ G : Set U, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, x.val ∈ Ω) :
    ∃ G₀ : Set Z, IsGδ G₀ ∧ Dense G₀ ∧ ∀ z ∈ G₀, z ∈ Ω := by
  classical
  let GoodOpen : Set Z → Prop := fun W ↦ IsOpen W ∧ W.Nonempty ∧
    ∃ V : ℕ → Set Z, (∀ k, IsOpen (V k) ∧ V k ⊆ W) ∧
      (∀ O : Set Z, IsOpen O → O.Nonempty → O ⊆ W → (O ∩ ⋂ k, V k).Nonempty) ∧
      (⋂ k, V k) ⊆ Ω
  let Fam : Set (Set (Set Z)) := {𝒲 | (∀ W ∈ 𝒲, GoodOpen W) ∧ 𝒲.PairwiseDisjoint id}
  obtain ⟨𝒲, h𝒲_max⟩ := zorn_subset Fam fun c hc hchain ↦ by
    refine ⟨⋃₀ c, ⟨fun W ⟨t, htc, hWt⟩ ↦ (hc htc).1 W hWt, ?_⟩,
      fun t htc ↦ subset_sUnion_of_mem htc⟩
    rintro W₁ ⟨t₁, ht₁, hW₁⟩ W₂ ⟨t₂, ht₂, hW₂⟩ hne
    exact (hchain.total ht₁ ht₂).elim (fun hle ↦ (hc ht₂).2 (hle hW₁) hW₂ hne)
      fun hle ↦ (hc ht₁).2 hW₁ (hle hW₂) hne
  have h𝒲_good : ∀ W ∈ 𝒲, GoodOpen W := h𝒲_max.prop.1
  have h𝒲_disj : 𝒲.PairwiseDisjoint id := h𝒲_max.prop.2
  have h𝒲_dense : ∀ O : Set Z, IsOpen O → O.Nonempty → (O ∩ ⋃₀ 𝒲).Nonempty := by
    intro O hOo ⟨z₀, hz₀O⟩
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    rcases h z₀ with ⟨U, hUo, hz₀U, G, hGδ, hGd, hGΩ⟩
    rcases hGδ.eq_iInter_nat with ⟨u, hu_open, hG_eq⟩
    let W₀ : Set Z := O ∩ U
    have hW₀_open : IsOpen W₀ := hOo.inter hUo
    have hW₀_ne : W₀.Nonempty := ⟨z₀, hz₀O, hz₀U⟩
    let V : ℕ → Set Z := fun k ↦ W₀ ∩ Subtype.val '' (u k)
    have hV_open : ∀ k, IsOpen (V k) ∧ V k ⊆ W₀ := fun k ↦
      ⟨hW₀_open.inter (hUo.isOpenMap_subtypeVal (u k) (hu_open k)), inter_subset_left⟩
    have hV_inter : (⋂ k, V k) = W₀ ∩ Subtype.val '' G := by
      ext x
      constructor
      · intro hx
        have hx0 := mem_iInter.mp hx 0
        have hxU : x ∈ U := hx0.1.2
        refine ⟨hx0.1, ⟨x, hxU⟩, hG_eq ▸ mem_iInter.mpr fun k ↦ ?_, rfl⟩
        rcases (mem_iInter.mp hx k).2 with ⟨y, hyu, hyx⟩
        exact (Subtype.ext hyx : y = ⟨x, hxU⟩) ▸ hyu
      · rintro ⟨hxW₀, y, hyG, rfl⟩
        exact mem_iInter.mpr fun k ↦ ⟨hxW₀, y, mem_iInter.mp (hG_eq ▸ hyG) k, rfl⟩
    have hW₀_good : GoodOpen W₀ := by
      refine ⟨hW₀_open, hW₀_ne, V, hV_open, fun O' hO'o ⟨w, hwO'⟩ hO'W₀ ↦ ?_, ?_⟩
      · rcases hGd.inter_open_nonempty (Subtype.val ⁻¹' O') (hO'o.preimage continuous_subtypeVal)
          ⟨⟨w, (hO'W₀ hwO').2⟩, hwO'⟩ with ⟨y, hyO', hyG⟩
        exact ⟨y.val, hyO', hV_inter.symm ▸ ⟨hO'W₀ hyO', y, hyG, rfl⟩⟩
      · rw [hV_inter]
        rintro _ ⟨_, y, hyG, rfl⟩
        exact hGΩ y hyG
    have hW₀_disj : ∀ W' ∈ 𝒲, Disjoint W₀ W' := fun W' hW' ↦
      disjoint_iff_inter_eq_empty.mpr <| eq_empty_of_subset
        (inter_subset_inter inter_subset_left (subset_sUnion_of_mem hW')) h_empty
    have hW₀_notMem : W₀ ∉ 𝒲 := fun hW₀𝒲 ↦
      let ⟨z, hz⟩ := hW₀_ne; disjoint_left.mp (hW₀_disj W₀ hW₀𝒲) hz hz
    have hins : insert W₀ 𝒲 ∈ Fam :=
      ⟨fun W' hW' ↦ (mem_insert_iff.mp hW').elim (fun hEq ↦ hEq ▸ hW₀_good) (h𝒲_good W'),
        pairwiseDisjoint_insert.mpr ⟨h𝒲_disj, fun W' hW' _ ↦ hW₀_disj W' hW'⟩⟩
    exact hW₀_notMem (h𝒲_max.eq_of_subset hins (subset_insert W₀ 𝒲) ▸ mem_insert W₀ 𝒲)
  choose V hV_open hV_dense hV_Ω using fun (W : 𝒲) ↦ (h𝒲_good W.val W.property).2.2
  let U_glob : ℕ → Set Z := fun k ↦ ⋃ W : 𝒲, V W k
  have hU_open : ∀ k, IsOpen (U_glob k) := fun k ↦ isOpen_iUnion fun W ↦ (hV_open W k).1
  have hInter_eq : (⋂ k, U_glob k) = ⋃ W : 𝒲, ⋂ k, V W k := by
    ext x
    constructor
    · intro hx
      rcases mem_iUnion.mp (mem_iInter.mp hx 0) with ⟨W₀, hx0⟩
      refine mem_iUnion.mpr ⟨W₀, mem_iInter.mpr fun k ↦ ?_⟩
      rcases mem_iUnion.mp (mem_iInter.mp hx k) with ⟨Wk, hxk⟩
      have hEq : Wk = W₀ := by
        by_contra hne
        exact disjoint_left.mp (h𝒲_disj Wk.property W₀.property (Subtype.coe_ne_coe.mpr hne))
          ((hV_open Wk k).2 hxk) ((hV_open W₀ 0).2 hx0)
      exact hEq ▸ hxk
    · intro hx
      rcases mem_iUnion.mp hx with ⟨W₀, hxW₀⟩
      exact mem_iInter.mpr fun k ↦ mem_iUnion.mpr ⟨W₀, mem_iInter.mp hxW₀ k⟩
  refine ⟨⋂ k, U_glob k, IsGδ.iInter_of_isOpen hU_open, dense_iff_inter_open.mpr ?_, ?_⟩
  · intro O hOo hOne
    rcases h𝒲_dense O hOo hOne with ⟨z, hzO, hzU⟩
    rcases mem_sUnion.mp hzU with ⟨W, hW𝒲, hzW⟩
    rcases hV_dense ⟨W, hW𝒲⟩ (O ∩ W) (hOo.inter (h𝒲_good W hW𝒲).1) ⟨z, hzO, hzW⟩
      inter_subset_right with ⟨y, hyOW, hyV⟩
    exact ⟨y, hyOW.1, hInter_eq.symm ▸ mem_iUnion.mpr ⟨⟨W, hW𝒲⟩, hyV⟩⟩
  · intro z hz
    rcases mem_iUnion.mp (hInter_eq ▸ hz) with ⟨W, hzW⟩
    exact hV_Ω W hzW

end GateauxHelpersAndGluing

section LocalToGlobalConvex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]

/-- Existence of a continuous Minkowski seminorm whose open unit ball lies in a prescribed
zero-neighborhood. -/
private lemma exists_continuous_seminorm_ball_subset {W : Set E} (hW : W ∈ 𝓝 (0 : E)) :
    ∃ p : Seminorm ℝ E, Continuous p ∧ ∀ u : E, p u < 1 → u ∈ W := by
  rcases (LocallyConvexSpace.convex_open_basis_zero ℝ E).mem_iff.mp
    (Filter.inter_mem hW (neg_mem_nhds_zero E hW)) with ⟨S, ⟨hS0, hSo, hSc⟩, hSW⟩
  let U₀ : Set E := S ∩ -S
  have hU₀_zero : (0 : E) ∈ U₀ := ⟨hS0, by simpa using hS0⟩
  have hU₀_open : IsOpen U₀ := hSo.inter hSo.neg
  have hU₀_conv : Convex ℝ U₀ := hSc.inter hSc.neg
  have hU₀_symm : ∀ {u : E}, u ∈ U₀ → -u ∈ U₀ := fun ⟨h1, h2⟩ ↦
    ⟨by simpa using h2, by simpa using h1⟩
  have hU₀_bal : Balanced ℝ U₀ := by
    intro r hr x hx
    rcases Set.mem_smul_set.mp hx with ⟨u, hu, rfl⟩
    rw [Real.norm_eq_abs] at hr
    rcases le_or_gt 0 r with hr0 | hr0
    · have hr1 : r ≤ 1 := (le_abs_self r).trans hr
      have hmem := hU₀_conv hU₀_zero hu (sub_nonneg.mpr hr1) hr0 (sub_add_cancel 1 r)
      simpa using hmem
    · have hnr0 : 0 ≤ -r := by linarith
      have hnr1 : -r ≤ 1 := (neg_le_abs r).trans hr
      have hmem := hU₀_conv hU₀_zero (hU₀_symm hu) (sub_nonneg.mpr hnr1) hnr0
        (sub_add_cancel 1 (-r))
      simpa [neg_smul, smul_neg] using hmem
  have hU₀_nhds : U₀ ∈ 𝓝 (0 : E) := hU₀_open.mem_nhds hU₀_zero
  have hU₀_abs : Absorbent ℝ U₀ := absorbent_nhds_zero hU₀_nhds
  let p : Seminorm ℝ E := gaugeSeminorm hU₀_bal hU₀_conv hU₀_abs
  have hp_coe : (p : E → ℝ) = gauge U₀ := rfl
  have hp_cont : Continuous p := hp_coe ▸ continuous_gauge hU₀_conv hU₀_nhds
  have hp_lt : {u : E | p u < 1} = U₀ := by
    simpa [hp_coe] using setOfPred_gauge_lt_one_eq_self_of_isOpen hU₀_conv hU₀_zero hU₀_open
  refine ⟨p, hp_cont, fun u hu ↦ ?_⟩
  have huU₀ : u ∈ U₀ := hp_lt ▸ hu
  exact (hSW huU₀.1).1

/-- Infimal-convolution local-to-global extension of a continuous convex function around `x₀ ∈ D`
to a globally defined `5 p`-Lipschitz continuous convex function on `E` agreeing with
`u ↦ f (x₀ + u) - f x₀` on `{u | p u < 1 / 2}`. -/
private lemma exists_global_convex_extension {D : Set E} (hDo : IsOpen D) (_hDc : Convex ℝ D)
    {x₀ : E} (hx₀ : x₀ ∈ D) {f : E → ℝ} (hf_cont : ContinuousOn f D) (hf_conv : ConvexOn ℝ D f) :
    ∃ (p : Seminorm ℝ E) (g : E → ℝ),
      Continuous p ∧ Continuous g ∧ ConvexOn ℝ Set.univ g ∧
      (∀ x y : E, |g x - g y| ≤ 5 * p (x - y)) ∧
      (∀ x : E, 5 * p x - 7 / 2 ≤ g x ∧ g x ≤ 5 * p x) ∧
      (∀ u : E, p u < 1 / 2 → x₀ + u ∈ D ∧ |g u| ≤ 4 * p u ∧ g u = f (x₀ + u) - f x₀) := by
  let f₀ : E → ℝ := fun u ↦ f (x₀ + u) - f x₀
  have hf₀_zero : f₀ 0 = 0 := by simp [f₀]
  have hW_nhds : {u : E | x₀ + u ∈ D ∧ |f₀ u| ≤ 1} ∈ 𝓝 (0 : E) := by
    have h1 : {y : E | y ∈ D ∧ |f y - f x₀| ≤ 1} ∈ 𝓝 x₀ :=
      Filter.inter_mem (hDo.mem_nhds hx₀)
        ((hf_cont.continuousAt (hDo.mem_nhds hx₀)).eventually
          (closedBall_mem_nhds (f x₀) zero_lt_one))
    exact (show ContinuousAt (fun u : E ↦ x₀ + u) 0 by fun_prop).preimage_mem_nhds
      (by simpa [f₀] using h1)
  obtain ⟨p, hp_cont, hp_sub⟩ := exists_continuous_seminorm_ball_subset hW_nhds
  let W₀ : Set E := {u : E | p u < 1 / 2}
  have h0W₀ : (0 : E) ∈ W₀ := by change p 0 < 1 / 2; simp
  have hW₀_conv : Convex ℝ W₀ := fun u₁ hu₁ u₂ hu₂ a b ha hb hab ↦ by
    change p (a • u₁ + b • u₂) < 1 / 2
    have h1 : p u₁ < 1 / 2 := hu₁
    have h2 : p u₂ < 1 / 2 := hu₂
    calc
      p (a • u₁ + b • u₂) ≤ p (a • u₁) + p (b • u₂) := map_add_le_add p _ _
      _ = a * p u₁ + b * p u₂ := by
        rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ < a * (1 / 2) + b * (1 / 2) := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · simp only [zero_mul, zero_add] at hab ⊢; subst hab; simpa using h2
        · have : b * p u₂ ≤ b * (1 / 2) := mul_le_mul_of_nonneg_left h2.le hb
          nlinarith
      _ = 1 / 2 := by nlinarith
  have hf₀_conv : ∀ {u₁ u₂ : E}, p u₁ < 1 → p u₂ < 1 → ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      a + b = 1 → f₀ (a • u₁ + b • u₂) ≤ a * f₀ u₁ + b * f₀ u₂ := by
    intro u₁ u₂ hu₁ hu₂ a b ha hb hab
    have hD1 := (hp_sub u₁ hu₁).1
    have hD2 := (hp_sub u₂ hu₂).1
    have hcomb : x₀ + (a • u₁ + b • u₂) = a • (x₀ + u₁) + b • (x₀ + u₂) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    have hc := hf_conv.2 hD1 hD2 ha hb hab
    rw [← hcomb] at hc; simp only [smul_eq_mul] at hc
    dsimp only [f₀]
    have hfx₀ : a * f x₀ + b * f x₀ = f x₀ := by rw [← add_mul, hab, one_mul]
    linarith
  have hf₀_lip : ∀ {x u : E}, x ∈ W₀ → u ∈ W₀ → f₀ x - f₀ u ≤ 4 * p (x - u) := by
    intro x u hxW₀ huW₀
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let ρ : ℝ := p (x - u) + ε / 4
    have hε4 : 0 < ε / 4 := by positivity
    have hρ_pos : 0 < ρ := add_pos_of_nonneg_of_pos (apply_nonneg p _) hε4
    have h2ρ_pos : 0 < 2 * ρ := by positivity
    have h12ρ_pos : 0 < 1 + 2 * ρ := by positivity
    let z : E := x + (2 * ρ)⁻¹ • (x - u)
    have hpz : p z < 1 := by
      have hpx : p x < 1 / 2 := hxW₀
      have hpxu : p (x - u) < ρ := lt_add_of_pos_right _ hε4
      calc
        p z ≤ p x + p ((2 * ρ)⁻¹ • (x - u)) := map_add_le_add p _ _
        _ = p x + (2 * ρ)⁻¹ * p (x - u) := by
          rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr h2ρ_pos.le)]
        _ < 1 / 2 + (2 * ρ)⁻¹ * ρ := by gcongr
        _ = 1 := by field_simp [hρ_pos.ne']; ring
    have hpu1 : p u < 1 := lt_trans huW₀ (by norm_num)
    have hpx1 : p x < 1 := lt_trans hxW₀ (by norm_num)
    have hcomb : (1 / (1 + 2 * ρ)) • u + (2 * ρ / (1 + 2 * ρ)) • z = x := by
      dsimp only [z]
      rw [smul_add, smul_smul]
      have hmul : (2 * ρ / (1 + 2 * ρ)) * (2 * ρ)⁻¹ = 1 / (1 + 2 * ρ) := by
        field_simp [hρ_pos.ne', h12ρ_pos.ne']
      rw [hmul, smul_sub]
      have hsum : (2 * ρ / (1 + 2 * ρ)) + (1 / (1 + 2 * ρ)) = 1 := by
        field_simp [h12ρ_pos.ne']; ring
      calc
        (1 / (1 + 2 * ρ)) • u + ((2 * ρ / (1 + 2 * ρ)) • x +
            ((1 / (1 + 2 * ρ)) • x - (1 / (1 + 2 * ρ)) • u))
            = ((2 * ρ / (1 + 2 * ρ)) • x + (1 / (1 + 2 * ρ)) • x) +
                ((1 / (1 + 2 * ρ)) • u - (1 / (1 + 2 * ρ)) • u) := by abel
        _ = (2 * ρ / (1 + 2 * ρ) + 1 / (1 + 2 * ρ)) • x + 0 := by rw [← add_smul, sub_self]
        _ = x := by rw [hsum, one_smul, add_zero]
    have hc := hf₀_conv hpu1 hpz (div_nonneg zero_le_one h12ρ_pos.le)
      (div_nonneg h2ρ_pos.le h12ρ_pos.le) (by field_simp [h12ρ_pos.ne'])
    rw [hcomb] at hc
    have hmul := mul_le_mul_of_nonneg_left hc h12ρ_pos.le
    have hsimp : (1 + 2 * ρ) * (1 / (1 + 2 * ρ) * f₀ u + 2 * ρ / (1 + 2 * ρ) * f₀ z) =
        f₀ u + 2 * ρ * f₀ z := by field_simp [h12ρ_pos.ne']
    rw [hsimp] at hmul
    have hfz : f₀ z ≤ 1 := (abs_le.mp (hp_sub z hpz).2).2
    have hfx : -1 ≤ f₀ x := (abs_le.mp (hp_sub x hpx1).2).1
    have h4ρ : 4 * ρ = 4 * p (x - u) + ε := by dsimp only [ρ]; ring
    nlinarith
  let S : E → Set ℝ := fun x ↦ (fun u ↦ f₀ u + 5 * p (x - u)) '' W₀
  have hS_ne : ∀ x : E, (S x).Nonempty := fun x ↦ ⟨_, 0, h0W₀, rfl⟩
  have hS_lb : ∀ (x : E) {u : E}, u ∈ W₀ → 5 * p x - 7 / 2 ≤ f₀ u + 5 * p (x - u) := by
    intro x u huW₀
    have hpu : p u < 1 / 2 := huW₀
    have hfu : -1 ≤ f₀ u := (abs_le.mp (hp_sub u (lt_trans hpu (by norm_num))).2).1
    have htri : p x ≤ p (x - u) + p u := by
      simpa only [sub_add_cancel] using map_add_le_add p (x - u) u
    linarith
  have hS_bdd : ∀ x : E, BddBelow (S x) := fun x ↦
    ⟨5 * p x - 7 / 2, by rintro _ ⟨u, hu, rfl⟩; exact hS_lb x hu⟩
  let g : E → ℝ := fun x ↦ sInf (S x)
  have hg_bounds : ∀ x : E, 5 * p x - 7 / 2 ≤ g x ∧ g x ≤ 5 * p x := fun x ↦ by
    refine ⟨le_csInf (hS_ne x) (by rintro _ ⟨u, hu, rfl⟩; exact hS_lb x hu), ?_⟩
    have hmem : f₀ 0 + 5 * p (x - 0) ∈ S x := ⟨0, h0W₀, rfl⟩
    simpa [hf₀_zero] using csInf_le (hS_bdd x) hmem
  have hg_lip : ∀ x y : E, |g x - g y| ≤ 5 * p (x - y) := by
    have h_one : ∀ x y : E, g x - g y ≤ 5 * p (x - y) := fun x y ↦ by
      suffices g x - 5 * p (x - y) ≤ g y by linarith
      refine le_csInf (hS_ne y) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hle : g x ≤ f₀ u + 5 * p (x - u) := csInf_le (hS_bdd x) ⟨u, hu, rfl⟩
      have htri : p (x - u) ≤ p (x - y) + p (y - u) := by
        simpa [sub_add_sub_cancel] using map_add_le_add p (x - y) (y - u)
      linarith
    intro x y
    refine abs_le.mpr ⟨?_, h_one x y⟩
    have h2 := h_one y x
    have hsym : p (y - x) = p (x - y) := by
      simpa [neg_sub] using map_neg_eq_map p (x - y)
    linarith
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro y
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have h0 : ContinuousAt (fun x : E ↦ 5 * p (x - y)) y := by fun_prop
    have hev := h0.eventually (gt_mem_nhds (by simpa using hε : 5 * p (y - y) < ε))
    filter_upwards [hev] with x hx
    rw [Real.dist_eq]
    exact (hg_lip x y).trans_lt hx
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨u₁, hu₁, rfl⟩, hlt₁⟩ :=
      exists_lt_of_csInf_lt (hS_ne x₁) (lt_add_of_pos_right (g x₁) (half_pos hε))
    obtain ⟨_, ⟨u₂, hu₂, rfl⟩, hlt₂⟩ :=
      exists_lt_of_csInf_lt (hS_ne x₂) (lt_add_of_pos_right (g x₂) (half_pos hε))
    let u : E := a • u₁ + b • u₂
    have huW₀ : u ∈ W₀ := hW₀_conv hu₁ hu₂ ha hb hab
    have hgle : g (a • x₁ + b • x₂) ≤ f₀ u + 5 * p ((a • x₁ + b • x₂) - u) :=
      csInf_le (hS_bdd _) ⟨u, huW₀, rfl⟩
    have hfu : f₀ u ≤ a * f₀ u₁ + b * f₀ u₂ :=
      hf₀_conv (lt_trans hu₁ (by norm_num)) (lt_trans hu₂ (by norm_num)) ha hb hab
    have hsub : (a • x₁ + b • x₂) - u = a • (x₁ - u₁) + b • (x₂ - u₂) := by
      dsimp only [u]; rw [smul_sub, smul_sub]; abel
    have hp_le : p ((a • x₁ + b • x₂) - u) ≤ a * p (x₁ - u₁) + b * p (x₂ - u₂) := by
      rw [hsub]
      refine (map_add_le_add p _ _).trans_eq ?_
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h1 : a * (f₀ u₁ + 5 * p (x₁ - u₁)) ≤ a * (g x₁ + ε / 2) :=
      mul_le_mul_of_nonneg_left hlt₁.le ha
    have h2 : b * (f₀ u₂ + 5 * p (x₂ - u₂)) ≤ b * (g x₂ + ε / 2) :=
      mul_le_mul_of_nonneg_left hlt₂.le hb
    have hsum_ε : a * (ε / 2) + b * (ε / 2) = ε / 2 := by rw [← add_mul, hab, one_mul]
    simp only [smul_eq_mul]; linarith
  have hg_eq : ∀ u : E, p u < 1 / 2 → x₀ + u ∈ D ∧ |g u| ≤ 4 * p u ∧ g u = f₀ u := by
    intro u hu
    have huW₀ : u ∈ W₀ := hu
    have hgu_eq : g u = f₀ u := by
      refine le_antisymm ?_ (le_csInf (hS_ne u) ?_)
      · simpa using csInf_le (hS_bdd u) ⟨u, huW₀, rfl⟩
      · rintro _ ⟨v, hvW₀, rfl⟩
        have h1 := hf₀_lip huW₀ hvW₀
        have h2 : 0 ≤ p (u - v) := apply_nonneg p _
        linarith
    have hlip01 := hf₀_lip huW₀ h0W₀
    have hlip02 := hf₀_lip h0W₀ huW₀
    have hpneg : p (0 - u) = p u := by simp
    rw [sub_zero, hf₀_zero] at hlip01
    rw [hpneg, hf₀_zero, zero_sub] at hlip02
    exact ⟨(hp_sub u (lt_trans hu (by norm_num))).1,
      hgu_eq ▸ abs_le.mpr ⟨by linarith, by linarith⟩, hgu_eq⟩
  exact ⟨p, g, hp_cont, hg_cont, hg_conv, hg_lip, hg_bounds, hg_eq⟩

private lemma dense_of_univ_extension {P : (E → ℝ) → E → Prop}
    (hP_shift : ∀ (g f : E → ℝ) (W : Set E), IsOpen W → ∀ (x₀ z : E), z ∈ W →
      EqOn (fun x ↦ g (x - x₀) + f x₀) f W → P g (z - x₀) → P f z)
    {D : Set E} (hDo : IsOpen D) (hDc : Convex ℝ D) {f : E → ℝ}
    (hf_cont : ContinuousOn f D) (hf_conv : ConvexOn ℝ D f)
    (h_univ : ∀ g : E → ℝ, Continuous g → ConvexOn ℝ Set.univ g → Dense {x : E | P g x}) :
    Dense {z : D | P f z.val} := by
  refine dense_of_local_dense fun x₀ ↦ ?_
  obtain ⟨p, g, hp_cont, hg_cont, hg_conv, -, -, hg_eq⟩ :=
    exists_global_convex_extension hDo hDc x₀.property hf_cont hf_conv
  let W : Set E := {x : E | p (x - x₀.val) < 1 / 2}
  have hWo : IsOpen W := isOpen_lt (hp_cont.comp (by fun_prop)) continuous_const
  have hx₀W : x₀.val ∈ W := by change p (x₀.val - x₀.val) < 1 / 2; simp
  let U : Set D := {x : D | x.val ∈ W}
  have hUo : IsOpen U := hWo.preimage continuous_subtypeVal
  have hgd := h_univ g hg_cont hg_conv
  refine ⟨U, hUo, hx₀W, dense_iff_inter_open.mpr fun O hOo ⟨y₀, hy₀O⟩ ↦ ?_⟩
  have hOU_open : IsOpen ((Subtype.val : D → E) '' ((Subtype.val : U → D) '' O)) :=
    hDo.isOpenMap_subtypeVal _ (hUo.isOpenMap_subtypeVal O hOo)
  let O_shift : Set E := (fun u : E ↦ x₀.val + u) ⁻¹'
    ((Subtype.val : D → E) '' ((Subtype.val : U → D) '' O))
  have hOs_open : IsOpen O_shift := hOU_open.preimage (by fun_prop)
  have hOs_ne : O_shift.Nonempty := ⟨y₀.val.val - x₀.val, y₀.val, ⟨y₀, hy₀O, rfl⟩, by simp⟩
  rcases hgd.inter_open_nonempty O_shift hOs_open hOs_ne with ⟨u, ⟨zD, ⟨z, hzO, rfl⟩, hzeq⟩, hgu⟩
  have hzx : z.val.val - x₀.val = u := sub_eq_of_eq_add' hzeq
  have heqW : EqOn (fun x ↦ g (x - x₀.val) + f x₀.val) f W := fun x hx ↦ by
    have := (hg_eq (x - x₀.val) hx).2.2; simp only [add_sub_cancel] at this; linarith
  exact ⟨z, hzO, hP_shift g f W hWo x₀.val z.val.val z.property heqW (hzx ▸ hgu)⟩

private lemma exists_isGδ_dense_of_univ_extension {P : (E → ℝ) → E → Prop}
    (hP_shift : ∀ (g f : E → ℝ) (W : Set E), IsOpen W → ∀ (x₀ z : E), z ∈ W →
      EqOn (fun x ↦ g (x - x₀) + f x₀) f W → P g (z - x₀) → P f z)
    {D : Set E} (hDo : IsOpen D) (hDc : Convex ℝ D) {f : E → ℝ}
    (hf_cont : ContinuousOn f D) (hf_conv : ConvexOn ℝ D f)
    (h_univ : ∀ g : E → ℝ, Continuous g → ConvexOn ℝ Set.univ g →
      ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, P g x) :
    ∃ G : Set D, IsGδ G ∧ Dense G ∧ ∀ z ∈ G, P f z.val := by
  refine exists_isGδ_dense_of_local (Ω := {z : D | P f z.val}) fun x₀ ↦ ?_
  obtain ⟨p, g, hp_cont, hg_cont, hg_conv, -, -, hg_eq⟩ :=
    exists_global_convex_extension hDo hDc x₀.property hf_cont hf_conv
  let W : Set E := {x : E | p (x - x₀.val) < 1 / 2}
  have hWo : IsOpen W := isOpen_lt (hp_cont.comp (by fun_prop)) continuous_const
  have hx₀W : x₀.val ∈ W := by change p (x₀.val - x₀.val) < 1 / 2; simp
  let U : Set D := {x : D | x.val ∈ W}
  have hUo : IsOpen U := hWo.preimage continuous_subtypeVal
  rcases h_univ g hg_cont hg_conv with ⟨Gg, hGgδ, hGgd, hGg⟩
  let sh : U → E := fun z ↦ z.val.val - x₀.val
  have hsh_emb : Topology.IsOpenEmbedding sh :=
    (Homeomorph.subRight x₀.val).isOpenEmbedding.comp
      (hDo.isOpenEmbedding_subtypeVal.comp hUo.isOpenEmbedding_subtypeVal)
  refine ⟨U, hUo, hx₀W, sh ⁻¹' Gg, hGgδ.preimage hsh_emb.continuous,
    hGgd.preimage hsh_emb.isOpenMap, fun z hz ↦ ?_⟩
  have heqW : EqOn (fun x ↦ g (x - x₀.val) + f x₀.val) f W := fun x hx ↦ by
    have := (hg_eq (x - x₀.val) hx).2.2; simp only [add_sub_cancel] at this; linarith
  exact hP_shift g f W hWo x₀.val z.val.val z.property heqW (hGg _ hz)

/-- In a locally convex real TVS `E`, `IsGateauxDiffTVS E` holds if and only if every globally
defined continuous convex function `f : E → ℝ` has a dense set of Gâteaux differentiability points.
-/
theorem isGateauxDiffTVS_iff_forall_univ :
    IsGateauxDiffTVS E ↔
      ∀ f : E → ℝ, Continuous f → ConvexOn ℝ Set.univ f →
        Dense {x : E | TVSGateauxDifferentiableAt ℝ f x} := by
  refine ⟨fun h f hf_cont hf_conv ↦ ?_, fun h ↦ ⟨fun D hDo _hDne hDc f hf_cont hf_conv ↦ ?_⟩⟩
  · have hd := h.dense_tvsGateauxDifferentiableAt isOpen_univ ⟨0, mem_univ 0⟩ convex_univ
      hf_cont.continuousOn hf_conv
    rw [dense_iff_inter_open]
    intro O hOo ⟨x₀, hx₀O⟩
    rcases hd.inter_open_nonempty (Subtype.val ⁻¹' O) (hOo.preimage continuous_subtypeVal)
      ⟨⟨x₀, mem_univ x₀⟩, hx₀O⟩ with ⟨y, hyO, hyD⟩
    exact ⟨y.val, hyO, hyD⟩
  · refine dense_of_univ_extension (fun g f W hWo x₀ z hz heqW hg ↦ ?_) hDo hDc hf_cont hf_conv h
    have h1 : TVSGateauxDifferentiableAt ℝ (fun x ↦ g (x + -x₀)) z :=
      (by simpa [sub_eq_add_neg] using hg :
        TVSGateauxDifferentiableAt ℝ g (z + -x₀)).comp_add_right_real (-x₀)
    have h2 : TVSGateauxDifferentiableAt ℝ (fun x ↦ g (x - x₀) + f x₀) z := by
      simpa [sub_eq_add_neg] using h1.add_real (tvsGateauxDifferentiableAt_const_real (f x₀) z)
    exact h2.congr_of_isOpen heqW hWo hz

/-- In a locally convex real TVS `E`, `IsFrechetDiffTVS E` holds if and only if every globally
defined continuous convex function `f : E → ℝ` has a dense set of bornological Fréchet
differentiability points. -/
theorem isFrechetDiffTVS_iff_forall_univ :
    IsFrechetDiffTVS E ↔
      ∀ f : E → ℝ, Continuous f → ConvexOn ℝ Set.univ f →
        Dense {x : E | BornDifferentiableAt ℝ f x} := by
  refine ⟨fun h f hf_cont hf_conv ↦ ?_, fun h ↦ ⟨fun D hDo _hDne hDc f hf_cont hf_conv ↦ ?_⟩⟩
  · have hd := h.dense_bornDifferentiableAt isOpen_univ ⟨0, mem_univ 0⟩ convex_univ
      hf_cont.continuousOn hf_conv
    rw [dense_iff_inter_open]
    intro O hOo ⟨x₀, hx₀O⟩
    rcases hd.inter_open_nonempty (Subtype.val ⁻¹' O) (hOo.preimage continuous_subtypeVal)
      ⟨⟨x₀, mem_univ x₀⟩, hx₀O⟩ with ⟨y, hyO, hyD⟩
    exact ⟨y.val, hyO, hyD⟩
  · refine dense_of_univ_extension (fun g f W hWo x₀ z hz heqW hg ↦ ?_) hDo hDc hf_cont hf_conv h
    have h1 : BornDifferentiableAt ℝ (fun x ↦ g (x + -x₀)) z :=
      (by simpa [sub_eq_add_neg] using hg :
        BornDifferentiableAt ℝ g (z + -x₀)).comp_add_right (-x₀)
    have h2 : BornDifferentiableAt ℝ (fun x ↦ g (x - x₀) + f x₀) z := by
      simpa [sub_eq_add_neg] using h1.add (bornDifferentiableAt_const (f x₀) z)
    exact h2.congr_of_isOpen heqW hWo hz

/-- In a locally convex real TVS `E`, `IsWeakAsplundTVS E` holds if and only if every globally
defined continuous convex function `f : E → ℝ` is Gâteaux differentiable on a dense $G_\delta$
subset of `E`. -/
theorem isWeakAsplundTVS_iff_forall_univ :
    IsWeakAsplundTVS E ↔
      ∀ f : E → ℝ, Continuous f → ConvexOn ℝ Set.univ f →
        ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, TVSGateauxDifferentiableAt ℝ f x := by
  refine ⟨fun h f hf_cont hf_conv ↦ ?_, fun h ↦ ⟨fun D hDo _hDne hDc f hf_cont hf_conv ↦ ?_⟩⟩
  · rcases h.exists_dense_isGδ_tvsGateauxDifferentiableAt isOpen_univ ⟨0, mem_univ 0⟩ convex_univ
      hf_cont.continuousOn hf_conv with ⟨G', hG'δ, hG'd, hG'⟩
    let e := Homeomorph.Set.univ E
    refine ⟨e '' G', ?_, e.surjective.denseRange.dense_image e.continuous hG'd, ?_⟩
    · exact (e.image_eq_preimage_symm G') ▸ hG'δ.preimage e.symm.continuous
    · rintro _ ⟨y, hy, rfl⟩; exact hG' y hy
  · refine exists_isGδ_dense_of_univ_extension
      (fun g f W hWo x₀ z hz heqW hg ↦ ?_) hDo hDc hf_cont hf_conv h
    have h1 : TVSGateauxDifferentiableAt ℝ (fun x ↦ g (x + -x₀)) z :=
      (by simpa [sub_eq_add_neg] using hg :
        TVSGateauxDifferentiableAt ℝ g (z + -x₀)).comp_add_right_real (-x₀)
    have h2 : TVSGateauxDifferentiableAt ℝ (fun x ↦ g (x - x₀) + f x₀) z := by
      simpa [sub_eq_add_neg] using h1.add_real (tvsGateauxDifferentiableAt_const_real (f x₀) z)
    exact h2.congr_of_isOpen heqW hWo hz

/-- In a locally convex real TVS `E`, `IsAsplundTVS E` holds if and only if every globally defined
continuous convex function `f : E → ℝ` is bornologically Fréchet differentiable on a dense
$G_\delta$ subset of `E`. -/
theorem isAsplundTVS_iff_forall_univ :
    IsAsplundTVS E ↔
      ∀ f : E → ℝ, Continuous f → ConvexOn ℝ Set.univ f →
        ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, BornDifferentiableAt ℝ f x := by
  refine ⟨fun h f hf_cont hf_conv ↦ ?_, fun h ↦ ⟨fun D hDo _hDne hDc f hf_cont hf_conv ↦ ?_⟩⟩
  · rcases h.exists_dense_isGδ_bornDifferentiableAt isOpen_univ ⟨0, mem_univ 0⟩ convex_univ
      hf_cont.continuousOn hf_conv with ⟨G', hG'δ, hG'd, hG'⟩
    let e := Homeomorph.Set.univ E
    refine ⟨e '' G', ?_, e.surjective.denseRange.dense_image e.continuous hG'd, ?_⟩
    · exact (e.image_eq_preimage_symm G') ▸ hG'δ.preimage e.symm.continuous
    · rintro _ ⟨y, hy, rfl⟩; exact hG' y hy
  · refine exists_isGδ_dense_of_univ_extension
      (fun g f W hWo x₀ z hz heqW hg ↦ ?_) hDo hDc hf_cont hf_conv h
    have h1 : BornDifferentiableAt ℝ (fun x ↦ g (x + -x₀)) z :=
      (by simpa [sub_eq_add_neg] using hg :
        BornDifferentiableAt ℝ g (z + -x₀)).comp_add_right (-x₀)
    have h2 : BornDifferentiableAt ℝ (fun x ↦ g (x - x₀) + f x₀) z := by
      simpa [sub_eq_add_neg] using h1.add (bornDifferentiableAt_const (f x₀) z)
    exact h2.congr_of_isOpen heqW hWo hz

end LocalToGlobalConvex

/-! ### Section 2: Eyland–Sharp asymptotic seminorms and convexity sharpness witnesses -/

section AsymptoticSeminorms

section DefsAndBasic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- `IsPreAsymptoticSeminorm f` records continuity, evenness, seminorm domination, and the joint
asymptotic seminorm limit `(x', λ) → (x, +∞)` **without** assuming global convexity `ConvexOn`. -/
def IsPreAsymptoticSeminorm (f : E → ℝ) : Prop :=
  Continuous f ∧ ∃ g : Seminorm ℝ E,
    (∀ x : E, Tendsto (fun q : E × ℝ ↦ q.2⁻¹ * f (q.2 • q.1)) (𝓝 x ×ˢ atTop) (𝓝 (g x))) ∧
    (∀ x : E, f x = f (-x) ∧ g x ≤ f x)

/-- Definitional unfolding of `IsPreAsymptoticSeminorm`. -/
theorem isPreAsymptoticSeminorm_def (f : E → ℝ) :
    IsPreAsymptoticSeminorm f = (Continuous f ∧ ∃ g : Seminorm ℝ E,
      (∀ x : E, Tendsto (fun q : E × ℝ ↦ q.2⁻¹ * f (q.2 • q.1)) (𝓝 x ×ˢ atTop) (𝓝 (g x))) ∧
      (∀ x : E, f x = f (-x) ∧ g x ≤ f x)) := rfl

/-- Characterization of `IsPreAsymptoticSeminorm`. -/
@[simp, grind =]
theorem isPreAsymptoticSeminorm_iff {f : E → ℝ} :
    IsPreAsymptoticSeminorm f ↔ Continuous f ∧ ∃ g : Seminorm ℝ E,
      (∀ x : E, Tendsto (fun q : E × ℝ ↦ q.2⁻¹ * f (q.2 • q.1)) (𝓝 x ×ˢ atTop) (𝓝 (g x))) ∧
      (∀ x : E, f x = f (-x) ∧ g x ≤ f x) := Iff.rfl

/-- An *asymptotic seminorm* on a real topological vector space `E` (Eyland–Sharp, 1993) is a
continuous, globally convex, even function `f : E → ℝ` dominating a seminorm `g` such that
`λ⁻¹ * f (λ • x') → g x` jointly as `(x', λ) → (x, +∞)`. -/
def IsAsymptoticSeminorm (f : E → ℝ) : Prop :=
  Continuous f ∧ ConvexOn ℝ Set.univ f ∧ ∃ g : Seminorm ℝ E,
    (∀ x : E, Tendsto (fun q : E × ℝ ↦ q.2⁻¹ * f (q.2 • q.1)) (𝓝 x ×ˢ atTop) (𝓝 (g x))) ∧
    (∀ x : E, f x = f (-x) ∧ g x ≤ f x)

/-- Definitional unfolding of `IsAsymptoticSeminorm`. -/
theorem isAsymptoticSeminorm_def (f : E → ℝ) :
    IsAsymptoticSeminorm f = (Continuous f ∧ ConvexOn ℝ Set.univ f ∧ ∃ g : Seminorm ℝ E,
      (∀ x : E, Tendsto (fun q : E × ℝ ↦ q.2⁻¹ * f (q.2 • q.1)) (𝓝 x ×ˢ atTop) (𝓝 (g x))) ∧
      (∀ x : E, f x = f (-x) ∧ g x ≤ f x)) := rfl

/-- Characterization of `IsAsymptoticSeminorm`. -/
@[simp, grind =]
theorem isAsymptoticSeminorm_iff {f : E → ℝ} :
    IsAsymptoticSeminorm f ↔ Continuous f ∧ ConvexOn ℝ Set.univ f ∧ ∃ g : Seminorm ℝ E,
      (∀ x : E, Tendsto (fun q : E × ℝ ↦ q.2⁻¹ * f (q.2 • q.1)) (𝓝 x ×ˢ atTop) (𝓝 (g x))) ∧
      (∀ x : E, f x = f (-x) ∧ g x ≤ f x) := Iff.rfl

/-- Every asymptotic seminorm is continuous. -/
theorem IsAsymptoticSeminorm.continuous {f : E → ℝ} (hf : IsAsymptoticSeminorm f) :
    Continuous f := hf.1

/-- Every asymptotic seminorm is globally convex. -/
theorem IsAsymptoticSeminorm.convexOn {f : E → ℝ} (hf : IsAsymptoticSeminorm f) :
    ConvexOn ℝ Set.univ f := hf.2.1

/-- Every asymptotic seminorm satisfies `IsPreAsymptoticSeminorm`. -/
theorem IsAsymptoticSeminorm.isPreAsymptoticSeminorm {f : E → ℝ} (hf : IsAsymptoticSeminorm f) :
    IsPreAsymptoticSeminorm f := ⟨hf.1, hf.2.2⟩

/-- `IsAsymptoticSeminorm f` is equivalent to `ConvexOn ℝ Set.univ f ∧ IsPreAsymptoticSeminorm f`.
-/
theorem isAsymptoticSeminorm_iff_convexOn_and_isPreAsymptoticSeminorm {f : E → ℝ} :
    IsAsymptoticSeminorm f ↔ ConvexOn ℝ Set.univ f ∧ IsPreAsymptoticSeminorm f :=
  ⟨fun h ↦ ⟨h.2.1, h.1, h.2.2⟩, fun ⟨hc, h1, h2⟩ ↦ ⟨h1, hc, h2⟩⟩

/-- Any seminorm `g` witnessing the joint limit in `IsPreAsymptoticSeminorm` is automatically
continuous. -/
theorem IsPreAsymptoticSeminorm.exists_continuous_seminorm {f : E → ℝ}
    (hf : IsPreAsymptoticSeminorm f) :
    ∃ g : Seminorm ℝ E, Continuous g ∧
      (∀ x : E, Tendsto (fun q : E × ℝ ↦ q.2⁻¹ * f (q.2 • q.1)) (𝓝 x ×ˢ atTop) (𝓝 (g x))) ∧
      (∀ x : E, f x = f (-x) ∧ g x ≤ f x) := by
  rcases hf.2 with ⟨g, hlim, hsym⟩
  refine ⟨g, continuous_iff_continuousAt.mpr fun x₀ ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    hlim, hsym⟩
  rcases Filter.mem_prod_iff.mp ((hlim x₀).eventually (Metric.ball_mem_nhds (g x₀) (half_pos hε)))
    with ⟨U₁, hU₁, S₁, hS₁, hsub₁⟩
  filter_upwards [hU₁] with y hyU₁
  rcases Filter.mem_prod_iff.mp ((hlim y).eventually (Metric.ball_mem_nhds (g y) (half_pos hε)))
    with ⟨U₂, hU₂, S₂, hS₂, hsub₂⟩
  obtain ⟨lam, hlam₁, hlam₂⟩ := Filter.nonempty_of_mem (Filter.inter_mem hS₁ hS₂)
  have hd1 : dist (lam⁻¹ * f (lam • y)) (g x₀) < ε / 2 :=
    Metric.mem_ball.mp (hsub₁ (Set.mk_mem_prod hyU₁ hlam₁))
  have hd2 : dist (lam⁻¹ * f (lam • y)) (g y) < ε / 2 :=
    Metric.mem_ball.mp (hsub₂ (Set.mk_mem_prod (mem_of_mem_nhds hU₂) hlam₂))
  linarith [dist_triangle_left (g y) (g x₀) (lam⁻¹ * f (lam • y))]

/-- Any seminorm `g` witnessing `IsAsymptoticSeminorm f` is automatically continuous. -/
theorem IsAsymptoticSeminorm.exists_continuous_seminorm {f : E → ℝ} (hf : IsAsymptoticSeminorm f) :
    ∃ g : Seminorm ℝ E, Continuous g ∧
      (∀ x : E, Tendsto (fun q : E × ℝ ↦ q.2⁻¹ * f (q.2 • q.1)) (𝓝 x ×ˢ atTop) (𝓝 (g x))) ∧
      (∀ x : E, f x = f (-x) ∧ g x ≤ f x) :=
  hf.isPreAsymptoticSeminorm.exists_continuous_seminorm

section
omit [TopologicalSpace E]

/-- Every seminorm on a real module is globally convex on `Set.univ`. -/
theorem Seminorm.convexOn_univ (p : Seminorm ℝ E) : ConvexOn ℝ Set.univ p :=
  ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
    (map_add_le_add p (a • x) (b • y)).trans_eq <| by
      rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]; rfl⟩

end

/-- Every continuous seminorm `p : Seminorm ℝ E` is an asymptotic seminorm with witness `p`. -/
theorem Seminorm.isAsymptoticSeminorm (p : Seminorm ℝ E) (hp : Continuous p) :
    IsAsymptoticSeminorm p := by
  refine ⟨hp, p.convexOn_univ, p, fun x ↦ ?_, fun x ↦ ⟨(map_neg_eq_map p x).symm, le_rfl⟩⟩
  have hev : ∀ᶠ q : E × ℝ in 𝓝 x ×ˢ atTop, 0 < q.2 :=
    tendsto_snd.eventually (eventually_gt_atTop 0)
  refine ((hp.tendsto x).comp tendsto_fst).congr' (hev.mono fun q (hq : 0 < q.2) ↦ ?_)
  change p q.1 = q.2⁻¹ * p (q.2 • q.1)
  rw [map_smul_eq_mul, Real.norm_of_nonneg hq.le, inv_mul_cancel_left₀ hq.ne']

end DefsAndBasic

section Characterizations

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]

/-- Local embedding of a continuous convex function `f` near `x₀ ∈ D` into a genuine Eyland–Sharp
asymptotic seminorm `F : E → ℝ` on a nontrivial Hausdorff locally convex space `E`. -/
private lemma exists_asymptoticSeminorm_local_representation [Nontrivial E]
    {D : Set E} (hDo : IsOpen D) (hDc : Convex ℝ D) {x₀ : E} (hx₀ : x₀ ∈ D) {f : E → ℝ}
    (hf_cont : ContinuousOn f D) (hf_conv : ConvexOn ℝ D f) :
    ∃ (F : E → ℝ) (ℓ : E →L[ℝ] ℝ) (e : E) (W : Set E),
      IsAsymptoticSeminorm F ∧ IsOpen W ∧ x₀ ∈ W ∧ W ⊆ D ∧
      ∀ x ∈ W, f x = 10 * (F (x + (e - x₀)) - ℓ (x + (e - x₀)) - 1) + f x₀ := by
  obtain ⟨p₀, g₀, hp₀_cont, hg₀_cont, hg₀_conv, -, hg₀_bounds, hg₀_eq⟩ :=
    exists_global_convex_extension hDo hDc hx₀ hf_cont hf_conv
  let ψ : E → ℝ := fun u ↦ (1 / 10 : ℝ) * g₀ u
  have hψ_cont : Continuous ψ := continuous_const.mul hg₀_cont
  have hψ_conv : ConvexOn ℝ Set.univ ψ := hg₀_conv.smul (by positivity : (0 : ℝ) ≤ 1 / 10)
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let c : ℝ := (40 * p₀ v₀ + 5)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (by have := apply_nonneg p₀ v₀; linarith)
  let e : E := c • v₀
  have he_ne : e ≠ 0 := smul_ne_zero hc_pos.ne' hv₀
  have hpe : p₀ e < 1 / 40 := by
    change p₀ (c • v₀) < 1 / 40
    rw [map_smul_eq_mul, Real.norm_of_nonneg hc_pos.le]
    dsimp only [c]
    rw [inv_mul_lt_iff₀ (by have := apply_nonneg p₀ v₀; linarith)]
    linarith [apply_nonneg p₀ v₀]
  obtain ⟨ℓ, hℓe⟩ := SeparatingDual.exists_eq_one (R := ℝ) he_ne
  let g : Seminorm ℝ E :=
    (1 / 2 : ℝ≥0) • p₀ + (5 / 4 : ℝ≥0) • (normSeminorm ℝ ℝ).comp ℓ.toLinearMap
  have hg_apply : ∀ y : E, g y = (1 / 2 : ℝ) * p₀ y + (5 / 4 : ℝ) * |ℓ y| := fun y ↦ by
    change ((1 / 2 : ℝ≥0) • p₀) y + ((5 / 4 : ℝ≥0) • (normSeminorm ℝ ℝ).comp ℓ.toLinearMap) y = _
    simp [smul_apply, NNReal.smul_def, Real.norm_eq_abs]
  have hg_cont : Continuous g := by
    have heq : (g : E → ℝ) = fun y ↦ (1 / 2 : ℝ) * p₀ y + (5 / 4 : ℝ) * |ℓ y| := funext hg_apply
    rw [heq]; fun_prop
  let h_tilde : E → ℝ := fun y ↦ max 0 (ℓ y + 1 + ψ (y - e))
  have hh_cont : Continuous h_tilde :=
    continuous_const.max (((ℓ.continuous.add continuous_const)).add (hψ_cont.comp (by fun_prop)))
  have hh_conv : ConvexOn ℝ Set.univ h_tilde := by
    have haff : ConvexOn ℝ Set.univ (fun y : E ↦ ℓ y + 1) :=
      (ℓ.toLinearMap.convexOn convex_univ).add_const 1
    have hsh : ConvexOn ℝ Set.univ (fun y : E ↦ ψ (y - e)) := by
      refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
      have hcomb : (a • x₁ + b • x₂) - e = a • (x₁ - e) + b • (x₂ - e) := by
        calc
          (a • x₁ + b • x₂) - e = (a • x₁ + b • x₂) - (a + b) • e := by rw [hab, one_smul]
          _ = a • (x₁ - e) + b • (x₂ - e) := by rw [add_smul, smul_sub, smul_sub]; abel
      simpa only [hcomb] using hψ_conv.2 (mem_univ _) (mem_univ _) ha hb hab
    exact (convexOn_const (0 : ℝ) convex_univ).sup (haff.add hsh)
  let F : E → ℝ := fun y ↦ max (max (h_tilde y) (h_tilde (-y))) (g y)
  have hF_cont : Continuous F :=
    (hh_cont.max (hh_cont.comp continuous_neg)).max hg_cont
  have hF_conv : ConvexOn ℝ Set.univ F :=
    (hh_conv.sup (hh_conv.comp_linearMap (-LinearMap.id))).sup g.convexOn_univ
  have hF_even : ∀ y : E, F y = F (-y) := fun y ↦ by
    dsimp only [F]
    rw [neg_neg, max_comm (h_tilde (-y)) (h_tilde y), map_neg_eq_map g y]
  have h_tilde_ub : ∀ w : E, h_tilde w ≤ g w + 2 := fun w ↦ by
    refine max_le (by have := apply_nonneg g w; linarith) ?_
    have hψ_le : ψ (w - e) ≤ (1 / 2 : ℝ) * p₀ (w - e) := by
      dsimp only [ψ]; linarith [(hg₀_bounds (w - e)).2]
    have hp_tri : p₀ (w - e) ≤ p₀ w + p₀ e := by
      simpa [sub_eq_add_neg, map_neg_eq_map p₀ e] using map_add_le_add p₀ w (-e)
    have hℓ_le : ℓ w ≤ (5 / 4 : ℝ) * |ℓ w| := by
      linarith [le_abs_self (ℓ w), abs_nonneg (ℓ w)]
    rw [hg_apply]; linarith
  have hF_squeeze : ∀ y : E, g y ≤ F y ∧ F y ≤ g y + 2 := fun y ↦ by
    refine ⟨le_max_right _ _, max_le (max_le (h_tilde_ub y) ?_) (by linarith)⟩
    simpa only [map_neg_eq_map g y] using h_tilde_ub (-y)
  have hF_asymp : IsAsymptoticSeminorm F := by
    refine ⟨hF_cont, hF_conv, g, fun x ↦ ?_, fun y ↦ ⟨hF_even y, (hF_squeeze y).1⟩⟩
    have hev : ∀ᶠ q : E × ℝ in 𝓝 x ×ˢ atTop, 0 < q.2 :=
      tendsto_snd.eventually (eventually_gt_atTop 0)
    have hlow : Tendsto (fun q : E × ℝ ↦ g q.1) (𝓝 x ×ˢ atTop) (𝓝 (g x)) :=
      (hg_cont.tendsto x).comp tendsto_fst
    have hhigh : Tendsto (fun q : E × ℝ ↦ g q.1 + 2 * q.2⁻¹) (𝓝 x ×ˢ atTop) (𝓝 (g x)) := by
      simpa using hlow.add ((tendsto_inv_atTop_zero.comp tendsto_snd).const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
      (hev.mono fun q (hq : 0 < q.2) ↦ ?_) (hev.mono fun q (hq : 0 < q.2) ↦ ?_)
    · have h1 := mul_le_mul_of_nonneg_left (hF_squeeze (q.2 • q.1)).1 (inv_nonneg.mpr hq.le)
      rwa [map_smul_eq_mul, Real.norm_of_nonneg hq.le, inv_mul_cancel_left₀ hq.ne'] at h1
    · have h1 := mul_le_mul_of_nonneg_left (hF_squeeze (q.2 • q.1)).2 (inv_nonneg.mpr hq.le)
      rwa [mul_add, map_smul_eq_mul, Real.norm_of_nonneg hq.le,
        inv_mul_cancel_left₀ hq.ne', mul_comm q.2⁻¹ 2] at h1
  let W : Set E := {x : E | p₀ (x - x₀) < 1 / 40 ∧ |ℓ (x - x₀)| < 1 / 40}
  have hWo : IsOpen W :=
    (isOpen_lt (hp₀_cont.comp (continuous_id.sub continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp (ℓ.continuous.comp (continuous_id.sub continuous_const)))
        continuous_const)
  have hx₀W : x₀ ∈ W := by
    change p₀ (x₀ - x₀) < 1 / 40 ∧ |ℓ (x₀ - x₀)| < 1 / 40
    simp
  have hWD : W ⊆ D := fun x hx ↦ by
    simpa using (hg₀_eq (x - x₀) (lt_trans hx.1 (by norm_num))).1
  refine ⟨F, ℓ, e, W, hF_asymp, hWo, hx₀W, hWD, fun x hx ↦ ?_⟩
  let u : E := x - x₀
  let y : E := x + (e - x₀)
  have hy_eq : y = e + u := by dsimp only [y, u]; abel
  have hy_sub : y - e = u := by dsimp only [y, u]; abel
  have hpu : p₀ u < 1 / 40 := hx.1
  have hℓu : |ℓ u| < 1 / 40 := hx.2
  have hℓy : |ℓ y - 1| < 1 / 40 := by
    rw [hy_eq, map_add, hℓe, add_sub_cancel_left]; exact hℓu
  have hgu := hg₀_eq u (lt_trans hpu (by norm_num))
  have hψu_abs : |ψ u| < 1 / 100 := by
    have h1 : |g₀ u| < 1 / 10 := hgu.2.1.trans_lt (by linarith)
    dsimp only [ψ]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10)]
    linarith
  have h_pos_val : 393 / 200 < ℓ y + 1 + ψ u := by
    linarith [(abs_lt.mp hℓy).1, (abs_lt.mp hψu_abs).1]
  have hh_y_eq : h_tilde y = ℓ y + 1 + ψ u := by
    dsimp only [h_tilde]; rw [hy_sub, max_eq_right (by linarith)]
  have hh_negy : h_tilde (-y) ≤ 1 / 16 := by
    dsimp only [h_tilde]
    refine max_le (by norm_num) ?_
    have hψ_le : ψ (-y - e) ≤ (1 / 2 : ℝ) * p₀ (-y - e) := by
      dsimp only [ψ]; linarith [(hg₀_bounds (-y - e)).2]
    have hp_ny : p₀ (-y - e) < 3 / 40 := by
      have heq_ny : -y - e = -(u + (e + e)) := by dsimp only [y, u]; abel
      rw [heq_ny, map_neg_eq_map]
      have h1 := map_add_le_add p₀ u (e + e)
      have h2 := map_add_le_add p₀ e e
      linarith
    rw [map_neg]
    linarith [(abs_lt.mp hℓy).1]
  have hgy_lt : g y < 209 / 160 := by
    rw [hg_apply, hy_eq]
    have hpy : p₀ (e + u) < 1 / 20 := (map_add_le_add p₀ e u).trans_lt (by linarith)
    have hℓ_abs : |ℓ (e + u)| < 41 / 40 := by
      rw [map_add, hℓe]
      exact abs_lt.mpr ⟨by linarith [(abs_lt.mp hℓu).1], by linarith [(abs_lt.mp hℓu).2]⟩
    linarith
  have hFy : F y = ℓ y + 1 + ψ u := by
    dsimp only [F]
    have h1 : max (h_tilde y) (h_tilde (-y)) = h_tilde y :=
      max_eq_left (by linarith [hh_y_eq, h_pos_val, hh_negy])
    rw [h1, max_eq_left (by linarith [hh_y_eq, h_pos_val, hgy_lt]), hh_y_eq]
  have hψu_eq : ψ u = (1 / 10 : ℝ) * (f x - f x₀) := by
    dsimp only [ψ, u]
    have := hgu.2.2
    dsimp only [u] at this
    rw [this, add_sub_cancel]
  change f x = 10 * (F y - ℓ y - 1) + f x₀
  rw [hFy, hψu_eq]; ring

/-- In a Hausdorff locally convex real TVS `E`, `IsGateauxDiffTVS E` holds if and only if every
Eyland–Sharp asymptotic seminorm on `E` has a dense set of Gâteaux differentiability points. -/
theorem isGateauxDiffTVS_iff_forall_isAsymptoticSeminorm :
    IsGateauxDiffTVS E ↔
      ∀ f : E → ℝ, IsAsymptoticSeminorm f → Dense {x : E | TVSGateauxDifferentiableAt ℝ f x} := by
  rw [isGateauxDiffTVS_iff_forall_univ]
  refine ⟨fun h f hf ↦ h f hf.continuous hf.convexOn, fun h ↦ ?_⟩
  by_cases hsub : Subsingleton E
  · exact isGateauxDiffTVS_iff_forall_univ.mp inferInstance
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    rw [← isGateauxDiffTVS_iff_forall_univ]
    refine ⟨fun D hDo _hDne hDc f hf_cont hf_conv ↦ dense_of_local_dense fun x₀ ↦ ?_⟩
    obtain ⟨F, ℓ, e, W, hF, hWo, hx₀W, _, hfW⟩ :=
      exists_asymptoticSeminorm_local_representation hDo hDc x₀.property hf_cont hf_conv
    let U : Set D := {x : D | x.val ∈ W}
    have hUo : IsOpen U := hWo.preimage continuous_subtypeVal
    have hFd := h F hF
    refine ⟨U, hUo, hx₀W, dense_iff_inter_open.mpr fun O hOo ⟨y₀, hy₀O⟩ ↦ ?_⟩
    have hOU_open : IsOpen ((Subtype.val : D → E) '' ((Subtype.val : U → D) '' O)) :=
      hDo.isOpenMap_subtypeVal _ (hUo.isOpenMap_subtypeVal O hOo)
    let O_shift : Set E := (fun y : E ↦ y - (e - x₀.val)) ⁻¹'
      ((Subtype.val : D → E) '' ((Subtype.val : U → D) '' O))
    have hOs_open : IsOpen O_shift := hOU_open.preimage (by fun_prop)
    have hOs_ne : O_shift.Nonempty :=
      ⟨y₀.val.val + (e - x₀.val), y₀.val, ⟨y₀, hy₀O, rfl⟩, by simp⟩
    rcases hFd.inter_open_nonempty O_shift hOs_open hOs_ne with ⟨y, ⟨zD, ⟨z, hzO, rfl⟩, hzeq⟩, hFy⟩
    have hzy : z.val.val + (e - x₀.val) = y := by
      have : y - (e - x₀.val) = z.val.val := hzeq.symm
      rw [← this]; abel
    have hF_tr : TVSGateauxDifferentiableAt ℝ
        (fun x ↦ 10 * (F (x + (e - x₀.val)) - ℓ (x + (e - x₀.val)) - 1) + f x₀.val)
        z.val.val := by
      have h1 : TVSGateauxDifferentiableAt ℝ (fun x ↦ F (x + (e - x₀.val))) z.val.val :=
        (by simpa [hzy] using hFy :
          TVSGateauxDifferentiableAt ℝ F (z.val.val + (e - x₀.val))).comp_add_right_real
            (e - x₀.val)
      have h2 : TVSGateauxDifferentiableAt ℝ (fun x ↦ ℓ (x + (e - x₀.val))) z.val.val :=
        ((ℓ.bornDifferentiableAt _).tvsGateauxDifferentiableAt).comp_add_right_real (e - x₀.val)
      have h3 := (h1.sub_real h2).sub_real (tvsGateauxDifferentiableAt_const_real 1 z.val.val)
      exact (h3.const_smul_real 10).add_real
        (tvsGateauxDifferentiableAt_const_real (f x₀.val) z.val.val)
    exact ⟨z, hzO, hF_tr.congr_of_isOpen (fun x hx ↦ (hfW x hx).symm) hWo z.property⟩

/-- In a Hausdorff locally convex real TVS `E`, `IsFrechetDiffTVS E` holds if and only if every
Eyland–Sharp asymptotic seminorm on `E` has a dense set of bornological Fréchet differentiability
points. -/
theorem isFrechetDiffTVS_iff_forall_isAsymptoticSeminorm :
    IsFrechetDiffTVS E ↔
      ∀ f : E → ℝ, IsAsymptoticSeminorm f → Dense {x : E | BornDifferentiableAt ℝ f x} := by
  rw [isFrechetDiffTVS_iff_forall_univ]
  refine ⟨fun h f hf ↦ h f hf.continuous hf.convexOn, fun h ↦ ?_⟩
  by_cases hsub : Subsingleton E
  · exact isFrechetDiffTVS_iff_forall_univ.mp inferInstance
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    rw [← isFrechetDiffTVS_iff_forall_univ]
    refine ⟨fun D hDo _hDne hDc f hf_cont hf_conv ↦ dense_of_local_dense fun x₀ ↦ ?_⟩
    obtain ⟨F, ℓ, e, W, hF, hWo, hx₀W, _, hfW⟩ :=
      exists_asymptoticSeminorm_local_representation hDo hDc x₀.property hf_cont hf_conv
    let U : Set D := {x : D | x.val ∈ W}
    have hUo : IsOpen U := hWo.preimage continuous_subtypeVal
    have hFd := h F hF
    refine ⟨U, hUo, hx₀W, dense_iff_inter_open.mpr fun O hOo ⟨y₀, hy₀O⟩ ↦ ?_⟩
    have hOU_open : IsOpen ((Subtype.val : D → E) '' ((Subtype.val : U → D) '' O)) :=
      hDo.isOpenMap_subtypeVal _ (hUo.isOpenMap_subtypeVal O hOo)
    let O_shift : Set E := (fun y : E ↦ y - (e - x₀.val)) ⁻¹'
      ((Subtype.val : D → E) '' ((Subtype.val : U → D) '' O))
    have hOs_open : IsOpen O_shift := hOU_open.preimage (by fun_prop)
    have hOs_ne : O_shift.Nonempty :=
      ⟨y₀.val.val + (e - x₀.val), y₀.val, ⟨y₀, hy₀O, rfl⟩, by simp⟩
    rcases hFd.inter_open_nonempty O_shift hOs_open hOs_ne with ⟨y, ⟨zD, ⟨z, hzO, rfl⟩, hzeq⟩, hFy⟩
    have hzy : z.val.val + (e - x₀.val) = y := by
      have : y - (e - x₀.val) = z.val.val := hzeq.symm
      rw [← this]; abel
    have hF_tr : BornDifferentiableAt ℝ
        (fun x ↦ 10 * (F (x + (e - x₀.val)) - ℓ (x + (e - x₀.val)) - 1) + f x₀.val)
        z.val.val := by
      have h1 : BornDifferentiableAt ℝ (fun x ↦ F (x + (e - x₀.val))) z.val.val :=
        (by simpa [hzy] using hFy :
          BornDifferentiableAt ℝ F (z.val.val + (e - x₀.val))).comp_add_right (e - x₀.val)
      have h2 : BornDifferentiableAt ℝ (fun x ↦ ℓ (x + (e - x₀.val))) z.val.val :=
        (ℓ.bornDifferentiableAt _).comp_add_right (e - x₀.val)
      have h3 := (h1.sub h2).sub (bornDifferentiableAt_const 1 z.val.val)
      exact (h3.const_smul 10).add (bornDifferentiableAt_const (f x₀.val) z.val.val)
    exact ⟨z, hzO, hF_tr.congr_of_isOpen (fun x hx ↦ (hfW x hx).symm) hWo z.property⟩

/-- In a Hausdorff locally convex real TVS `E`, `IsWeakAsplundTVS E` holds if and only if every
Eyland–Sharp asymptotic seminorm on `E` is Gâteaux differentiable on a dense $G_\delta$ subset of
`E`. -/
theorem isWeakAsplundTVS_iff_forall_isAsymptoticSeminorm :
    IsWeakAsplundTVS E ↔
      ∀ f : E → ℝ, IsAsymptoticSeminorm f →
        ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, TVSGateauxDifferentiableAt ℝ f x := by
  rw [isWeakAsplundTVS_iff_forall_univ]
  refine ⟨fun h f hf ↦ h f hf.continuous hf.convexOn, fun h ↦ ?_⟩
  by_cases hsub : Subsingleton E
  · exact isWeakAsplundTVS_iff_forall_univ.mp inferInstance
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    rw [← isWeakAsplundTVS_iff_forall_univ]
    refine ⟨fun D hDo _hDne hDc f hf_cont hf_conv ↦
      exists_isGδ_dense_of_local (Ω := {z : D | TVSGateauxDifferentiableAt ℝ f z.val})
        fun x₀ ↦ ?_⟩
    obtain ⟨F, ℓ, e, W, hF, hWo, hx₀W, _, hfW⟩ :=
      exists_asymptoticSeminorm_local_representation hDo hDc x₀.property hf_cont hf_conv
    let U : Set D := {x : D | x.val ∈ W}
    have hUo : IsOpen U := hWo.preimage continuous_subtypeVal
    rcases h F hF with ⟨GF, hGFδ, hGFd, hGF⟩
    let sh : U → E := fun z ↦ z.val.val + (e - x₀.val)
    have hsh_emb : Topology.IsOpenEmbedding sh := by
      have hemb1 : Topology.IsOpenEmbedding (fun z : U ↦ z.val.val) :=
        hDo.isOpenEmbedding_subtypeVal.comp hUo.isOpenEmbedding_subtypeVal
      exact (Homeomorph.addRight (e - x₀.val)).isOpenEmbedding.comp hemb1
    refine ⟨U, hUo, hx₀W, sh ⁻¹' GF, hGFδ.preimage hsh_emb.continuous,
      hGFd.preimage hsh_emb.isOpenMap, fun z hz ↦ ?_⟩
    have hFy : TVSGateauxDifferentiableAt ℝ F (z.val.val + (e - x₀.val)) := hGF _ hz
    have hF_tr : TVSGateauxDifferentiableAt ℝ
        (fun x ↦ 10 * (F (x + (e - x₀.val)) - ℓ (x + (e - x₀.val)) - 1) + f x₀.val)
        z.val.val := by
      have h1 : TVSGateauxDifferentiableAt ℝ (fun x ↦ F (x + (e - x₀.val))) z.val.val :=
        hFy.comp_add_right_real (e - x₀.val)
      have h2 : TVSGateauxDifferentiableAt ℝ (fun x ↦ ℓ (x + (e - x₀.val))) z.val.val :=
        ((ℓ.bornDifferentiableAt _).tvsGateauxDifferentiableAt).comp_add_right_real (e - x₀.val)
      have h3 := (h1.sub_real h2).sub_real (tvsGateauxDifferentiableAt_const_real 1 z.val.val)
      exact (h3.const_smul_real 10).add_real
        (tvsGateauxDifferentiableAt_const_real (f x₀.val) z.val.val)
    exact hF_tr.congr_of_isOpen (fun x hx ↦ (hfW x hx).symm) hWo z.property

/-- In a Hausdorff locally convex real TVS `E`, `IsAsplundTVS E` holds if and only if every
Eyland–Sharp asymptotic seminorm on `E` is bornologically Fréchet differentiable on a dense
$G_\delta$ subset of `E`. -/
theorem isAsplundTVS_iff_forall_isAsymptoticSeminorm :
    IsAsplundTVS E ↔
      ∀ f : E → ℝ, IsAsymptoticSeminorm f →
        ∃ G : Set E, IsGδ G ∧ Dense G ∧ ∀ x ∈ G, BornDifferentiableAt ℝ f x := by
  rw [isAsplundTVS_iff_forall_univ]
  refine ⟨fun h f hf ↦ h f hf.continuous hf.convexOn, fun h ↦ ?_⟩
  by_cases hsub : Subsingleton E
  · exact isAsplundTVS_iff_forall_univ.mp inferInstance
  · have : Nontrivial E := not_subsingleton_iff_nontrivial.mp hsub
    rw [← isAsplundTVS_iff_forall_univ]
    refine ⟨fun D hDo _hDne hDc f hf_cont hf_conv ↦
      exists_isGδ_dense_of_local (Ω := {z : D | BornDifferentiableAt ℝ f z.val})
        fun x₀ ↦ ?_⟩
    obtain ⟨F, ℓ, e, W, hF, hWo, hx₀W, _, hfW⟩ :=
      exists_asymptoticSeminorm_local_representation hDo hDc x₀.property hf_cont hf_conv
    let U : Set D := {x : D | x.val ∈ W}
    have hUo : IsOpen U := hWo.preimage continuous_subtypeVal
    rcases h F hF with ⟨GF, hGFδ, hGFd, hGF⟩
    let sh : U → E := fun z ↦ z.val.val + (e - x₀.val)
    have hsh_emb : Topology.IsOpenEmbedding sh := by
      have hemb1 : Topology.IsOpenEmbedding (fun z : U ↦ z.val.val) :=
        hDo.isOpenEmbedding_subtypeVal.comp hUo.isOpenEmbedding_subtypeVal
      exact (Homeomorph.addRight (e - x₀.val)).isOpenEmbedding.comp hemb1
    refine ⟨U, hUo, hx₀W, sh ⁻¹' GF, hGFδ.preimage hsh_emb.continuous,
      hGFd.preimage hsh_emb.isOpenMap, fun z hz ↦ ?_⟩
    have hFy : BornDifferentiableAt ℝ F (z.val.val + (e - x₀.val)) := hGF _ hz
    have hF_tr : BornDifferentiableAt ℝ
        (fun x ↦ 10 * (F (x + (e - x₀.val)) - ℓ (x + (e - x₀.val)) - 1) + f x₀.val)
        z.val.val := by
      have h1 : BornDifferentiableAt ℝ (fun x ↦ F (x + (e - x₀.val))) z.val.val :=
        hFy.comp_add_right (e - x₀.val)
      have h2 : BornDifferentiableAt ℝ (fun x ↦ ℓ (x + (e - x₀.val))) z.val.val :=
        (ℓ.bornDifferentiableAt _).comp_add_right (e - x₀.val)
      have h3 := (h1.sub h2).sub (bornDifferentiableAt_const 1 z.val.val)
      exact (h3.const_smul 10).add (bornDifferentiableAt_const (f x₀.val) z.val.val)
    exact hF_tr.congr_of_isOpen (fun x hx ↦ (hfW x hx).symm) hWo z.property

end Characterizations

section SharpnessWitnesses

/-- Helper proving `IsPreAsymptoticSeminorm` for `x ↦ |x| + h x` when `h : ℝ → ℝ` is continuous,
even, and globally bounded between `0` and `M`. -/
private lemma isPreAsymptoticSeminorm_abs_add_of_bounded {h : ℝ → ℝ} (hh_cont : Continuous h)
    (hh_even : ∀ x : ℝ, h x = h (-x)) (hh_nonneg : ∀ x : ℝ, 0 ≤ h x)
    (M : ℝ) (hh_le : ∀ x : ℝ, h x ≤ M) :
    IsPreAsymptoticSeminorm (fun x : ℝ ↦ |x| + h x) := by
  refine ⟨continuous_abs.add hh_cont, normSeminorm ℝ ℝ, fun x ↦ ?_,
    fun x ↦ ⟨by dsimp only; rw [abs_neg, hh_even x],
      by change |x| ≤ |x| + h x; linarith [hh_nonneg x]⟩⟩
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 x ×ˢ atTop, 0 < q.2 :=
    tendsto_snd.eventually (eventually_gt_atTop 0)
  have hlow : Tendsto (fun q : ℝ × ℝ ↦ |q.1|) (𝓝 x ×ˢ atTop) (𝓝 (normSeminorm ℝ ℝ x)) :=
    (continuous_abs.tendsto x).comp tendsto_fst
  have hhigh : Tendsto (fun q : ℝ × ℝ ↦ |q.1| + M * q.2⁻¹) (𝓝 x ×ˢ atTop)
      (𝓝 (normSeminorm ℝ ℝ x)) := by
    simpa using hlow.add ((tendsto_inv_atTop_zero.comp tendsto_snd).const_mul M)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    (hev.mono fun q (hq : 0 < q.2) ↦ ?_) (hev.mono fun q (hq : 0 < q.2) ↦ ?_)
  · have heq : q.2⁻¹ * (|q.2 • q.1| + h (q.2 • q.1)) = |q.1| + q.2⁻¹ * h (q.2 • q.1) := by
      rw [smul_eq_mul, abs_mul, abs_of_pos hq]; field_simp [hq.ne']
    rw [heq]; have := mul_nonneg (inv_nonneg.mpr hq.le) (hh_nonneg (q.2 • q.1)); linarith
  · have heq : q.2⁻¹ * (|q.2 • q.1| + h (q.2 • q.1)) = |q.1| + q.2⁻¹ * h (q.2 • q.1) := by
      rw [smul_eq_mul, abs_mul, abs_of_pos hq]; field_simp [hq.ne']
    rw [heq]
    have h1 := mul_le_mul_of_nonneg_left (hh_le (q.2 • q.1)) (inv_nonneg.mpr hq.le)
    linarith

/-- Sharpness witness (1) for convexity in `IsAsymptoticSeminorm`: `x ↦ |x| + cos x + 1` satisfies
`IsPreAsymptoticSeminorm` on `ℝ` (witnessed by `normSeminorm ℝ ℝ`). -/
theorem isPreAsymptoticSeminorm_abs_add_cos_add_one :
    IsPreAsymptoticSeminorm (fun x : ℝ ↦ |x| + Real.cos x + 1) := by
  have heq : (fun x : ℝ ↦ |x| + Real.cos x + 1) = (fun x : ℝ ↦ |x| + (Real.cos x + 1)) := by
    ext x; ring
  rw [heq]
  exact isPreAsymptoticSeminorm_abs_add_of_bounded (Real.continuous_cos.add continuous_const)
    (fun x ↦ by simp [Real.cos_neg]) (fun x ↦ by linarith [Real.neg_one_le_cos x])
    2 (fun x ↦ by have := Real.cos_le_one x; linarith)

/-- Sharpness witness (1) for convexity in `IsAsymptoticSeminorm`: `x ↦ |x| + cos x + 1` is not
convex on `ℝ`. -/
theorem not_convexOn_abs_add_cos_add_one :
    ¬ ConvexOn ℝ Set.univ (fun x : ℝ ↦ |x| + Real.cos x + 1) := by
  intro hc
  have hmid := hc.2 (mem_univ Real.pi) (mem_univ (3 * Real.pi))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • Real.pi + (1 / 2 : ℝ) • (3 * Real.pi) = 2 * Real.pi := by
    simp only [smul_eq_mul]; ring
  rw [hcomb] at hmid
  have hpi : Real.pi > 0 := Real.pi_pos
  have h1 : |Real.pi| = Real.pi := abs_of_pos hpi
  have h2 : |2 * Real.pi| = 2 * Real.pi := abs_of_pos (by positivity)
  have h3 : |3 * Real.pi| = 3 * Real.pi := abs_of_pos (by positivity)
  have hc1 : Real.cos Real.pi = -1 := Real.cos_pi
  have hc2 : Real.cos (2 * Real.pi) = 1 := Real.cos_two_pi
  have hc3 : Real.cos (3 * Real.pi) = -1 := by
    rw [show (3 * Real.pi : ℝ) = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi, Real.cos_pi]
  simp only [smul_eq_mul, h1, h2, h3, hc1, hc2, hc3] at hmid
  linarith

/-- Symmetric triangle-wave ("sawtooth") building block for Takagi's function, given by the
distance from `z` to the nearest integer: `min (z - ⌊z⌋) (⌊z⌋ + 1 - z)`. -/
noncomputable def sawtooth (z : ℝ) : ℝ := min (z - (⌊z⌋ : ℝ)) ((⌊z⌋ : ℝ) + 1 - z)

private lemma sawtooth_nonneg (z : ℝ) : 0 ≤ sawtooth z :=
  le_min (sub_nonneg.mpr (Int.floor_le z)) (sub_nonneg.mpr (Int.lt_floor_add_one z).le)

private lemma sawtooth_le_half (z : ℝ) : sawtooth z ≤ 1 / 2 := by
  dsimp only [sawtooth]; linarith [min_le_left (z - (⌊z⌋ : ℝ)) ((⌊z⌋ : ℝ) + 1 - z),
    min_le_right (z - (⌊z⌋ : ℝ)) ((⌊z⌋ : ℝ) + 1 - z)]

private lemma sawtooth_int (n : ℤ) : sawtooth (n : ℝ) = 0 := by
  dsimp only [sawtooth]; simp

private lemma sawtooth_neg (z : ℝ) : sawtooth (-z) = sawtooth z := by
  by_cases hz : ∃ n : ℤ, z = (n : ℝ)
  · rcases hz with ⟨n, rfl⟩; rw [← Int.cast_neg, sawtooth_int, sawtooth_int]
  · have hfl : ⌊-z⌋ = -⌊z⌋ - 1 := Int.floor_eq_iff.mpr ⟨by
      have := Int.lt_floor_add_one z; push_cast; linarith, by
      have hne : z ≠ (⌊z⌋ : ℝ) := fun h ↦ hz ⟨⌊z⌋, h⟩
      have hlt : (⌊z⌋ : ℝ) < z := lt_of_le_of_ne (Int.floor_le z) hne.symm
      push_cast; linarith⟩
    dsimp only [sawtooth]; rw [hfl]; push_cast; rw [min_comm]; congr 1 <;> ring

private lemma sawtooth_eq_dist_half (z : ℝ) : sawtooth z = 1 / 2 - |z - (⌊z⌋ : ℝ) - 1 / 2| := by
  dsimp only [sawtooth]
  rcases le_total (z - (⌊z⌋ : ℝ)) (1 / 2) with h | h
  · rw [min_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [min_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring

private lemma sawtooth_lipschitz (a b : ℝ) : |sawtooth a - sawtooth b| ≤ |a - b| := by
  suffices hmono : ∀ u v : ℝ, u ≤ v → |sawtooth v - sawtooth u| ≤ v - u by
    rcases le_total a b with hab | hba
    · rw [abs_sub_comm a b, abs_sub_comm (sawtooth a) (sawtooth b),
        abs_of_nonneg (sub_nonneg.mpr hab)]
      exact hmono a b hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      exact hmono b a hba
  intro u v huv
  let n : ℤ := ⌊u⌋
  let m : ℤ := ⌊v⌋
  have hnm : n ≤ m := Int.floor_mono huv
  rcases eq_or_lt_of_le hnm with heq | hlt
  · rw [sawtooth_eq_dist_half v, sawtooth_eq_dist_half u]
    change |(1 / 2 - |v - (m : ℝ) - 1 / 2|) - (1 / 2 - |u - (n : ℝ) - 1 / 2|)| ≤ v - u
    rw [← heq]
    have heq1 : (1 / 2 - |v - (n : ℝ) - 1 / 2|) - (1 / 2 - |u - (n : ℝ) - 1 / 2|) =
        |u - (n : ℝ) - 1 / 2| - |v - (n : ℝ) - 1 / 2| := by ring
    rw [heq1]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans_eq <| by
      rw [show (u - (n : ℝ) - 1 / 2) - (v - (n : ℝ) - 1 / 2) = -(v - u) by ring, abs_neg,
        abs_of_nonneg (sub_nonneg.mpr huv)]
  · have h_right_edge : |sawtooth u| ≤ (n : ℝ) + 1 - u := by
      rw [abs_of_nonneg (sawtooth_nonneg u)]; exact min_le_right _ _
    have h_left_edge : |sawtooth v| ≤ v - (m : ℝ) := by
      rw [abs_of_nonneg (sawtooth_nonneg v)]; exact min_le_left _ _
    have hnm1 : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    calc
      |sawtooth v - sawtooth u| ≤ |sawtooth v| + |sawtooth u| := abs_sub _ _
      _ ≤ (v - (m : ℝ)) + ((n : ℝ) + 1 - u) := add_le_add h_left_edge h_right_edge
      _ ≤ v - u := by linarith

private lemma continuous_sawtooth : Continuous sawtooth :=
  Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
    rw [Real.dist_eq] at hy ⊢; exact (sawtooth_lipschitz y x).trans_lt hy⟩

private lemma sawtooth_affine_on_half_interval {n : ℤ} {a b : ℝ}
    (ha₁ : ((n : ℝ) / 2) ≤ a) (ha₂ : a ≤ ((n + 1 : ℤ) : ℝ) / 2)
    (hb₁ : ((n : ℝ) / 2) ≤ b) (hb₂ : b ≤ ((n + 1 : ℤ) : ℝ) / 2) :
    sawtooth b - sawtooth a = (if Even n then (1 : ℝ) else -1) * (b - a) := by
  have eval_pt : ∀ w : ℝ, ((n : ℝ) / 2) ≤ w → w ≤ ((n + 1 : ℤ) : ℝ) / 2 →
      sawtooth w = if Even n then w - ((n : ℝ) / 2) else (((n + 1 : ℤ) : ℝ) / 2) - w := by
    intro w hw1 hw2
    rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have hev : Even (2 * k) := ⟨k, by ring⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hev h]
      push_cast at hw1 hw2 ⊢
      rcases eq_or_lt_of_le (show w ≤ (k : ℝ) + 1 / 2 by linarith) with rfl | hlt
      · have hfl : ⌊(k : ℝ) + 1 / 2⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        dsimp only [sawtooth]; rw [hfl]; norm_num
      · have hfl : ⌊w⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        dsimp only [sawtooth]; rw [hfl, min_eq_left (by linarith)]; ring
    · have hodd : ¬ Even (2 * k + 1) := by intro ⟨m, hm⟩; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hodd]
      push_cast at hw1 hw2 ⊢
      rcases eq_or_lt_of_le (show w ≤ (k : ℝ) + 1 by linarith) with rfl | hlt
      · rw [show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, sawtooth_int]
        push_cast; ring
      · have hfl : ⌊w⌋ = k := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        dsimp only [sawtooth]; rw [hfl, min_eq_right (by linarith)]; ring
  rw [eval_pt b hb₁ hb₂, eval_pt a ha₁ ha₂]
  split_ifs <;> ring

/-- Takagi's continuous nowhere-differentiable Blancmange function
`takagi x = ∑' k : ℕ, (1 / 2 : ℝ) ^ k * sawtooth ((2 : ℝ) ^ k * x)`. -/
noncomputable def takagi (x : ℝ) : ℝ :=
  ∑' k : ℕ, (1 / 2 : ℝ) ^ k * sawtooth ((2 : ℝ) ^ k * x)

/-- Takagi's function plus `|x|`, providing a continuous, even, asymptotically `|x|`-valued
function satisfying `IsPreAsymptoticSeminorm` that is nowhere Gâteaux or bornologically Fréchet
differentiable on `ℝ`. -/
noncomputable def takagiPlusAbs (x : ℝ) : ℝ :=
  |x| + takagi x

private lemma summable_takagi (x : ℝ) :
    Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * sawtooth ((2 : ℝ) ^ k * x) := by
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (by positivity) (sawtooth_nonneg _))
    (fun k ↦ ?_) (summable_geometric_two.mul_left (1 / 2 : ℝ))
  rw [mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (sawtooth_le_half _) (by positivity)

private lemma continuous_takagi : Continuous takagi := by
  refine continuous_tsum
    (fun k ↦ continuous_const.mul (continuous_sawtooth.comp (continuous_const.mul continuous_id)))
    (summable_geometric_two.mul_left (1 / 2 : ℝ)) fun k x ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (sawtooth_nonneg _)),
    mul_comm (1 / 2 : ℝ)]
  exact mul_le_mul_of_nonneg_left (sawtooth_le_half _) (by positivity)

private lemma takagi_nonneg (x : ℝ) : 0 ≤ takagi x :=
  tsum_nonneg fun k ↦ mul_nonneg (by positivity) (sawtooth_nonneg _)

private lemma takagi_le_one (x : ℝ) : takagi x ≤ 1 := by
  calc
    takagi x ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) :=
      (summable_takagi x).tsum_le_tsum
        (fun k ↦ mul_le_mul_of_nonneg_left (sawtooth_le_half _) (by positivity))
        (summable_geometric_two.mul_right (1 / 2 : ℝ))
    _ = (∑' k : ℕ, (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) := tsum_mul_right
    _ = 2 * (1 / 2 : ℝ) := by rw [tsum_geometric_two]
    _ = 1 := by norm_num

private lemma takagi_neg (x : ℝ) : takagi (-x) = takagi x := by
  dsimp only [takagi]; congr 1; ext k; rw [mul_neg, sawtooth_neg]

/-- Sharpness witness (2) for convexity in `IsAsymptoticSeminorm`: `takagiPlusAbs` satisfies
`IsPreAsymptoticSeminorm` on `ℝ` (with `normSeminorm ℝ ℝ`). -/
theorem isPreAsymptoticSeminorm_takagiPlusAbs : IsPreAsymptoticSeminorm takagiPlusAbs := by
  change IsPreAsymptoticSeminorm (fun x : ℝ ↦ |x| + takagi x)
  exact isPreAsymptoticSeminorm_abs_add_of_bounded continuous_takagi
    (fun x ↦ (takagi_neg x).symm) takagi_nonneg 1 takagi_le_one

private lemma takagi_dyadic_slope (x : ℝ) (m : ℕ) :
    let u : ℝ := (⌊(2 : ℝ) ^ m * x⌋ : ℝ) / (2 : ℝ) ^ m
    let v : ℝ := ((⌊(2 : ℝ) ^ m * x⌋ + 1 : ℤ) : ℝ) / (2 : ℝ) ^ m
    u ≤ x ∧ x < v ∧ v - u = (1 / 2 : ℝ) ^ m ∧
    (takagi v - takagi u) / (v - u) =
      ∑ k ∈ Finset.range m, (if Even ⌊(2 : ℝ) ^ (k + 1) * x⌋ then (1 : ℝ) else -1) := by
  intro u v
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hu_le : u ≤ x := (div_le_iff₀' h2m_pos).mpr (Int.floor_le ((2 : ℝ) ^ m * x))
  have hx_lt_v : x < v := (lt_div_iff₀' h2m_pos).mpr <| by
    push_cast; exact Int.lt_floor_add_one ((2 : ℝ) ^ m * x)
  have hvu : v - u = (1 / 2 : ℝ) ^ m := by
    dsimp only [u, v]; push_cast; rw [one_div_pow]; ring
  refine ⟨hu_le, hx_lt_v, hvu, ?_⟩
  have htail_u : ∀ k, m ≤ k → sawtooth ((2 : ℝ) ^ k * u) = 0 := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have heq : (2 : ℝ) ^ (m + d) * u = ((⌊(2 : ℝ) ^ m * x⌋ * (2 ^ d : ℤ) : ℤ) : ℝ) := by
      dsimp only [u]; rw [pow_add]; push_cast; field_simp [h2m_pos.ne']
    rw [heq, sawtooth_int]
  have htail_v : ∀ k, m ≤ k → sawtooth ((2 : ℝ) ^ k * v) = 0 := fun k hk ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have heq : (2 : ℝ) ^ (m + d) * v = (((⌊(2 : ℝ) ^ m * x⌋ + 1) * (2 ^ d : ℤ) : ℤ) : ℝ) := by
      dsimp only [v]; rw [pow_add]; push_cast; field_simp [h2m_pos.ne']
    rw [heq, sawtooth_int]
  have hdiff_eq : takagi v - takagi u =
      ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k *
        (sawtooth ((2 : ℝ) ^ k * v) - sawtooth ((2 : ℝ) ^ k * u)) := by
    dsimp only [takagi]
    rw [← (summable_takagi v).tsum_sub (summable_takagi u)]
    have hfin : (∑' k : ℕ, ((1 / 2 : ℝ) ^ k * sawtooth ((2 : ℝ) ^ k * v) -
        (1 / 2 : ℝ) ^ k * sawtooth ((2 : ℝ) ^ k * u))) =
        ∑ k ∈ Finset.range m, ((1 / 2 : ℝ) ^ k * sawtooth ((2 : ℝ) ^ k * v) -
          (1 / 2 : ℝ) ^ k * sawtooth ((2 : ℝ) ^ k * u)) :=
      tsum_eq_sum fun k hk ↦ by
        have hmk : m ≤ k := Nat.le_of_not_lt (Finset.mem_range.not.mp hk)
        rw [htail_v k hmk, htail_u k hmk, mul_zero, sub_zero]
    rw [hfin]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hdiff_eq, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k < m := Finset.mem_range.mp hk
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkm
  let n : ℤ := ⌊(2 : ℝ) ^ (k + 1) * x⌋
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have ha : (n : ℝ) / 2 ≤ (2 : ℝ) ^ k * u := by
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hmul_pow : (2 : ℝ) ^ m = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ d := by rw [hd, pow_add]
    have h2 : (n : ℝ) * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ m * x := by
      have h1 : (n : ℝ) ≤ (2 : ℝ) ^ (k + 1) * x := Int.floor_le _
      calc (n : ℝ) * (2 : ℝ) ^ d ≤ ((2 : ℝ) ^ (k + 1) * x) * (2 : ℝ) ^ d := by gcongr
        _ = (2 : ℝ) ^ m * x := by rw [hmul_pow]; ring
    have hq_int : (n : ℝ) * (2 : ℝ) ^ d ≤ (⌊(2 : ℝ) ^ m * x⌋ : ℝ) := by
      exact_mod_cast Int.le_floor.mpr (by exact_mod_cast h2)
    have hle : (n : ℝ) / 2 ≤ (⌊(2 : ℝ) ^ m * x⌋ : ℝ) / (2 : ℝ) ^ (d + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity), pow_succ]; nlinarith
    have heq_u : (2 : ℝ) ^ k * u = (⌊(2 : ℝ) ^ m * x⌋ : ℝ) / (2 : ℝ) ^ (d + 1) := by
      dsimp only [u]; rw [hmul_pow, pow_succ (2 : ℝ) k, pow_succ (2 : ℝ) d]
      field_simp [h2k_pos.ne', h2d_pos.ne']
    rwa [heq_u]
  have hb : (2 : ℝ) ^ k * v ≤ ((n + 1 : ℤ) : ℝ) / 2 := by
    have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
    have hmul_pow : (2 : ℝ) ^ m = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ d := by rw [hd, pow_add]
    have hlt_pow : (2 : ℝ) ^ m * x < ((n + 1 : ℤ) : ℝ) * (2 : ℝ) ^ d := by
      have h1 : (2 : ℝ) ^ (k + 1) * x < ((n + 1 : ℤ) : ℝ) := by
        push_cast; exact Int.lt_floor_add_one _
      calc (2 : ℝ) ^ m * x = ((2 : ℝ) ^ (k + 1) * x) * (2 : ℝ) ^ d := by rw [hmul_pow]; ring
        _ < ((n + 1 : ℤ) : ℝ) * (2 : ℝ) ^ d := by gcongr
    have hle_real : ((⌊(2 : ℝ) ^ m * x⌋ + 1 : ℤ) : ℝ) ≤ ((n + 1 : ℤ) : ℝ) * (2 : ℝ) ^ d := by
      exact_mod_cast Int.add_one_le_iff.mpr (Int.floor_lt.mpr (by exact_mod_cast hlt_pow))
    have hle : ((⌊(2 : ℝ) ^ m * x⌋ + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (d + 1) ≤ ((n + 1 : ℤ) : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_succ]; nlinarith
    have heq_v : (2 : ℝ) ^ k * v = ((⌊(2 : ℝ) ^ m * x⌋ + 1 : ℤ) : ℝ) / (2 : ℝ) ^ (d + 1) := by
      dsimp only [v]; rw [hmul_pow, pow_succ (2 : ℝ) k, pow_succ (2 : ℝ) d]
      field_simp [h2k_pos.ne', h2d_pos.ne']
    rwa [heq_v]
  have huv_le : (2 : ℝ) ^ k * u ≤ (2 : ℝ) ^ k * v := by
    have : u ≤ v := by linarith
    exact mul_le_mul_of_nonneg_left this h2k_pos.le
  have hsaw := sawtooth_affine_on_half_interval ha (huv_le.trans hb) (ha.trans huv_le) hb
  rw [hsaw, show (2 : ℝ) ^ k * v - (2 : ℝ) ^ k * u = (2 : ℝ) ^ k * (v - u) by ring]
  have hvu_ne : v - u ≠ 0 := by rw [hvu]; positivity
  have hpow : (1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  calc (1 / 2 : ℝ) ^ k * ((if Even n then (1 : ℝ) else -1) * ((2 : ℝ) ^ k * (v - u))) / (v - u)
      = (if Even n then (1 : ℝ) else -1) * ((1 / 2 : ℝ) ^ k * (2 : ℝ) ^ k) *
          ((v - u) / (v - u)) := by ring
    _ = (if Even n then (1 : ℝ) else -1) := by rw [hpow, div_self hvu_ne, mul_one, mul_one]

private lemma not_differentiableAt_takagi (x : ℝ) : ¬ DifferentiableAt ℝ takagi x := by
  intro hd
  let u : ℕ → ℝ := fun m ↦ (⌊(2 : ℝ) ^ m * x⌋ : ℝ) / (2 : ℝ) ^ m
  let v : ℕ → ℝ := fun m ↦ ((⌊(2 : ℝ) ^ m * x⌋ + 1 : ℤ) : ℝ) / (2 : ℝ) ^ m
  let q : ℕ → ℝ := fun m ↦ (takagi (v m) - takagi (u m)) / (v m - u m)
  let L : ℝ := deriv takagi x
  have hL : HasDerivAt takagi L x := hd.hasDerivAt
  have hq_lim : Tendsto q atTop (𝓝 L) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have hev := (hasDerivAt_iff_isLittleO_nhds_zero.mp hL).def (half_pos hε)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ_pos, hδ_spec⟩
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)) δ hδ_pos
    refine ⟨M, fun m hm ↦ ?_⟩
    obtain ⟨hum, hxm, hvum, _⟩ := takagi_dyadic_slope x m
    have hpow_lt : (1 / 2 : ℝ) ^ m < δ := by
      simpa [Real.dist_eq, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) ^ m)] using hM m hm
    have hv_dist : dist (v m - x) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr hxm.le)]; linarith
    have hu_dist : dist (u m - x) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonpos (sub_nonpos.mpr hum)]; linarith
    have hbv := hδ_spec hv_dist; have hbu := hδ_spec hu_dist
    change |takagi (x + (v m - x)) - takagi x - (v m - x) * L| ≤ ε / 2 * |v m - x| at hbv
    change |takagi (x + (u m - x)) - takagi x - (u m - x) * L| ≤ ε / 2 * |u m - x| at hbu
    rw [add_sub_cancel, abs_of_nonneg (sub_nonneg.mpr hxm.le)] at hbv
    rw [add_sub_cancel, abs_of_nonpos (sub_nonpos.mpr hum)] at hbu
    have hcomb : |takagi (v m) - takagi (u m) - (v m - u m) * L| ≤ (ε / 2) * (v m - u m) := by
      have heq : takagi (v m) - takagi (u m) - (v m - u m) * L =
          (takagi (v m) - takagi x - (v m - x) * L) -
            (takagi (u m) - takagi x - (u m - x) * L) := by ring
      rw [heq]; exact (abs_sub _ _).trans (by linarith)
    have hvu_pos : 0 < v m - u m := by rw [hvum]; positivity
    have hq_rew : q m - L = (takagi (v m) - takagi (u m) - (v m - u m) * L) / (v m - u m) := by
      dsimp only [q]; field_simp [hvu_pos.ne']
    rw [Real.dist_eq, hq_rew, abs_div, abs_of_pos hvu_pos]
    exact ((div_le_iff₀ hvu_pos).mpr hcomb).trans_lt (half_lt_self hε)
  have hdiff : ∀ m : ℕ, |q (m + 1) - q m| = 1 := fun m ↦ by
    have hs1 := (takagi_dyadic_slope x (m + 1)).2.2.2
    have hs0 := (takagi_dyadic_slope x m).2.2.2
    change |(takagi (v (m + 1)) - takagi (u (m + 1))) / (v (m + 1) - u (m + 1)) -
        (takagi (v m) - takagi (u m)) / (v m - u m)| = 1
    rw [hs1, hs0, Finset.sum_range_succ, add_sub_cancel_left]; split_ifs <;> norm_num
  have hlim0 : Tendsto (fun m : ℕ ↦ q (m + 1) - q m) atTop (𝓝 (L - L)) :=
    (hq_lim.comp (tendsto_add_atTop_nat 1)).sub hq_lim
  rw [sub_self] at hlim0
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp hlim0 1 zero_lt_one
  have hm' := hm m le_rfl
  rw [Real.dist_eq, sub_zero, hdiff m] at hm'
  exact lt_irrefl (1 : ℝ) hm'

/-- Sharpness witness (2) for convexity in `IsAsymptoticSeminorm`: `takagiPlusAbs` is nowhere
TVS Gâteaux differentiable on `ℝ`. -/
theorem not_tvsGateauxDifferentiableAt_takagiPlusAbs (x : ℝ) :
    ¬ TVSGateauxDifferentiableAt ℝ takagiPlusAbs x := by
  rw [tvsGateauxDifferentiableAt_real_dom_iff_differentiableAt]
  intro hd
  rcases eq_or_ne x 0 with rfl | hx_ne
  · have hslope : Tendsto (fun m : ℕ ↦
        takagiPlusAbs ((1 / 2 : ℝ) ^ (m + 1)) / (1 / 2 : ℝ) ^ (m + 1)) atTop atTop := by
      have hval : ∀ m : ℕ, takagiPlusAbs ((1 / 2 : ℝ) ^ (m + 1)) / (1 / 2 : ℝ) ^ (m + 1) =
          (m : ℝ) + 2 := fun m ↦ by
        let y : ℝ := (1 / 2 : ℝ) ^ (m + 1)
        have hy_pos : 0 < y := by positivity
        have htail : ∀ k : ℕ, m + 1 ≤ k → sawtooth ((2 : ℝ) ^ k * y) = 0 := fun k hk ↦ by
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
          have heq : (2 : ℝ) ^ (m + 1 + d) * y = ((2 ^ d : ℤ) : ℝ) := by
            dsimp only [y]; rw [pow_add, one_div_pow]; push_cast
            field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ (m + 1)).ne']
          rw [heq, sawtooth_int]
        have hinit : ∀ k < m + 1, (1 / 2 : ℝ) ^ k * sawtooth ((2 : ℝ) ^ k * y) = y := fun k hk ↦ by
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.lt_iff_add_one_le.mp hk)
          have heq : (2 : ℝ) ^ k * y = (1 / 2 : ℝ) ^ (d + 1) := by
            dsimp only [y]; rw [hd, one_div_pow, one_div_pow]
            have hpow : (2 : ℝ) ^ (k + 1 + d) = (2 : ℝ) ^ k * (2 : ℝ) ^ (d + 1) := by
              rw [show k + 1 + d = k + (d + 1) by omega, pow_add]
            rw [hpow]; field_simp [(by positivity : (0 : ℝ) < (2 : ℝ) ^ k).ne']
          have hfl : ⌊(1 / 2 : ℝ) ^ (d + 1)⌋ = 0 := by
            refine Int.floor_eq_zero_iff.mpr ⟨by positivity, ?_⟩
            have hlt : (1 : ℝ) < (2 : ℝ) ^ (d + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero d)
            rw [one_div_pow, div_lt_one (by positivity)]; exact hlt
          have hsaw : sawtooth ((2 : ℝ) ^ k * y) = (1 / 2 : ℝ) ^ (d + 1) := by
            rw [heq]; dsimp only [sawtooth]; rw [hfl, Int.cast_zero, sub_zero, zero_add]
            exact min_eq_left <| by
              have h1 : (1 / 2 : ℝ) ^ (d + 1) ≤ (1 / 2 : ℝ) ^ (1 : ℕ) :=
                pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_add_left 1 d)
              norm_num at h1; linarith
          rw [hsaw, ← pow_add, show k + (d + 1) = m + 1 by omega]
        have hsum : takagi y = ((m + 1 : ℕ) : ℝ) * y := by
          dsimp only [takagi]
          rw [tsum_eq_sum (s := Finset.range (m + 1)) fun k hk ↦ by
            rw [htail k (Nat.le_of_not_lt (Finset.mem_range.not.mp hk)), mul_zero]]
          rw [Finset.sum_congr rfl fun k hk ↦ hinit k (Finset.mem_range.mp hk), Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
        change (|y| + takagi y) / y = (m : ℝ) + 2
        rw [abs_of_pos hy_pos, hsum, ← one_add_mul]
        field_simp [hy_pos.ne']; push_cast; ring
      simp_rw [hval]
      exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h0 : takagiPlusAbs 0 = 0 := by
      have htak0 : takagi 0 = 0 := by
        dsimp only [takagi]; simp [show sawtooth 0 = 0 from by exact_mod_cast sawtooth_int 0]
      simp [takagiPlusAbs, htak0]
    have hlim_deriv : Tendsto (fun m : ℕ ↦
        takagiPlusAbs ((1 / 2 : ℝ) ^ (m + 1)) / (1 / 2 : ℝ) ^ (m + 1))
        atTop (𝓝 (deriv takagiPlusAbs 0)) := by
      have hpow0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat 1))
          (Eventually.of_forall fun m ↦ mem_compl_singleton_iff.mpr (by positivity))
      exact (hd.hasDerivAt.tendsto_slope_zero.comp hpow0).congr fun m ↦ by
        simp [h0, div_eq_inv_mul]
    exact not_tendsto_atTop_of_tendsto_nhds hlim_deriv hslope
  · have habs : DifferentiableAt ℝ (fun y : ℝ ↦ |y|) x := by
      rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
      · exact (differentiableAt_id.neg).congr_of_eventuallyEq
          ((isOpen_Iio.eventually_mem hx_neg).mono fun y hy ↦ abs_of_neg hy)
      · exact differentiableAt_id.congr_of_eventuallyEq
          ((isOpen_Ioi.eventually_mem hx_pos).mono fun y hy ↦ abs_of_pos hy)
    have htak : DifferentiableAt ℝ takagi x := by
      have hsub := hd.sub habs
      have heq : (fun y : ℝ ↦ takagiPlusAbs y - |y|) = takagi := by ext y; simp [takagiPlusAbs]
      exact heq ▸ hsub
    exact not_differentiableAt_takagi x htak

/-- Sharpness witness (2) for convexity in `IsAsymptoticSeminorm`: `takagiPlusAbs` is nowhere
bornologically Fréchet differentiable on `ℝ`. -/
theorem not_bornDifferentiableAt_takagiPlusAbs (x : ℝ) :
    ¬ BornDifferentiableAt ℝ takagiPlusAbs x := fun h ↦
  not_tvsGateauxDifferentiableAt_takagiPlusAbs x h.tvsGateauxDifferentiableAt

end SharpnessWitnesses
end AsymptoticSeminorms

