/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.MeanCurvatureBernstein.HigherRegularity
public import TauCeti.Analysis.PDE.Regularity.Interior.Basic
public import TauCeti.Analysis.PDE.Regularity.Interior.DivMatrixGradient
public import TauCeti.Analysis.PDE.Regularity.Interior.Estimate
public import TauCeti.Analysis.PDE.Regularity.Interior.Families
public import TauCeti.Analysis.PDE.Regularity.Interior.HigherOrderEstimate
public import TauCeti.Analysis.PDE.Regularity.Interior.Localization
public import TauCeti.Analysis.PDE.Regularity.Interior.SobolevCoefficients
public import TauCeti.Analysis.PDE.Regularity.Interior.ThirdOrder
public import TauCeti.Analysis.PDE.Regularity.DifferentiatedEquation
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Assembly
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Classical
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Contraction
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Examples
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Iterated
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv.Seminorm

import PaperLib.Geometry.MeanCurvatureBernstein.HigherLinearized
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative
import TauCeti.MeasureTheory.Function.LocalRepresentative
import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Topology.MetricSpace.Holder

/-!
# Smoothness (`C^∞`) bootstrap for truncated area weak solutions and minimal graphs

Starting from the quantitative `C^{2,α}` regularity proved in
`PaperLib.Geometry.MeanCurvatureBernstein.HigherRegularity`, this module bootstraps any weak
solution `u` of `-div(truncAreaGrad M (∇ u)) = 0` on an open set `Ω ⊆ ℝ⁸` (and hence any classical
`C²` minimal graph on `Ω` or `ℝ⁸`) to full `C^∞` smoothness.

The bootstrap uses a recursive local `C^{m,α}` predicate `IsLocallyC α m f U`, proved to form an
algebra closed under composition with `C^∞` maps, combined with interior `H²` regularity for `C¹`
coefficients (`UniformlyEllipticOn.exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn`) and
divergence-form Schauder regularity (`DivergenceFormSchauder`).

## Main results

* `TauCeti.exists_contDiffOn_infty_of_isTruncAreaWeakSol`: every weak solution of
  `-div(truncAreaGrad M (∇ u)) = 0` on an open set `Ω ⊆ ℝ⁸` agrees a.e. with a `C^∞` function.
* `TauCeti.contDiffOn_infty_of_graphMeanCurvature_eq_zero`: every `C²` minimal graph on an open
  set `Ω ⊆ ℝ⁸` is `C^∞` on `Ω`.
* `TauCeti.contDiff_infty_of_graphMeanCurvature_eq_zero`: every entire `C²` minimal graph on `ℝ⁸`
  is `C^∞`.
-/

public section

noncomputable section

open Filter InnerProductSpace LineDeriv MeasureTheory Metric Set TopologicalSpace
open TauCeti.MeasureTheory
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix NNReal Topology

namespace TauCeti

local notation "E8" => EuclideanSpace ℝ (Fin 8)

/-! ### Part 1: Recursive local `C^{m,α}` algebra -/

section LocallyC

private def IsLocallyHolder (α : ℝ≥0) (f : E8 → ℝ) (U : Set E8) : Prop :=
  ∀ x ∈ U, ∃ r > 0, ball x r ⊆ U ∧ ∃ K : ℝ≥0, HolderOnWith K α f (ball x r)

private def IsLocallyC (α : ℝ≥0) : ℕ → (E8 → ℝ) → Set E8 → Prop
  | 0, f, U => ContinuousOn f U ∧ IsLocallyHolder α f U
  | m + 1, f, U =>
      ContDiffOn ℝ 1 f U ∧
        ∀ k : Fin 8, IsLocallyC α m (fun x ↦ fderiv ℝ f x (EuclideanSpace.basisFun (Fin 8) ℝ k)) U

private theorem isLocallyHolder_mono {α : ℝ≥0} {f : E8 → ℝ} {U V : Set E8}
    (h : IsLocallyHolder α f U) (hVU : V ⊆ U) (hV : IsOpen V) : IsLocallyHolder α f V := by
  intro x hx
  obtain ⟨r₁, hr₁, hr₁U, K, hK⟩ := h x (hVU hx)
  obtain ⟨r₂, hr₂, hr₂V⟩ := Metric.isOpen_iff.1 hV x hx
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (ball_subset_ball (min_le_right _ _)).trans hr₂V, K,
    hK.mono (ball_subset_ball (min_le_left _ _))⟩

private theorem isLocallyHolder_congr {α : ℝ≥0} {f g : E8 → ℝ} {U : Set E8}
    (h : IsLocallyHolder α f U) (hfg : EqOn f g U) : IsLocallyHolder α g U := by
  intro x hx
  obtain ⟨r, hr, hrU, K, hK⟩ := h x hx
  refine ⟨r, hr, hrU, K, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
  rw [← hfg (hrU hy), ← hfg (hrU hz)]
  exact hK.dist_le hy hz

private theorem isLocallyC_mono_open {α : ℝ≥0} :
    ∀ {m : ℕ} {f : E8 → ℝ} {U V : Set E8},
      IsLocallyC α m f U → V ⊆ U → IsOpen V → IsLocallyC α m f V
  | 0, _, _, _, h, hVU, hV => ⟨h.1.mono hVU, isLocallyHolder_mono h.2 hVU hV⟩
  | _ + 1, _, _, _, h, hVU, hV =>
      ⟨h.1.mono hVU, fun k ↦ isLocallyC_mono_open (h.2 k) hVU hV⟩

private theorem isLocallyC_congr {α : ℝ≥0} :
    ∀ {m : ℕ} {f g : E8 → ℝ} {U : Set E8},
      IsLocallyC α m f U → IsOpen U → EqOn f g U → IsLocallyC α m g U
  | 0, _, _, _, h, _, hfg => ⟨h.1.congr hfg.symm, isLocallyHolder_congr h.2 hfg⟩
  | _ + 1, f, g, U, h, hU, hfg => by
      refine ⟨h.1.congr hfg.symm, fun k ↦ isLocallyC_congr (h.2 k) hU fun x hx ↦ ?_⟩
      have hev : f =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hU.mem_nhds hx) hfg
      rw [hev.fderiv_eq]

private theorem isLocallyC_of_locally {α : ℝ≥0} :
    ∀ {m : ℕ} {f : E8 → ℝ} {U : Set E8},
      IsOpen U →
      (∀ x ∈ U, ∃ V : Set E8, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ IsLocallyC α m f V) →
      IsLocallyC α m f U
  | 0, f, U, _, hloc => by
      refine ⟨continuousOn_iff_continuous_domRestrict.2 ?_, fun x hx ↦ ?_⟩
      · refine continuous_iff_continuousAt.2 fun ⟨x, hx⟩ ↦ ?_
        obtain ⟨V, hVo, hxV, _, hfV⟩ := hloc x hx
        have hcontAt : ContinuousAt f x := hfV.1.continuousAt (hVo.mem_nhds hxV)
        exact hcontAt.comp continuous_subtypeVal.continuousAt
      · obtain ⟨V, _, hxV, hVU, hfV⟩ := hloc x hx
        obtain ⟨r, hr, hrV, K, hK⟩ := hfV.2 x hxV
        exact ⟨r, hr, hrV.trans hVU, K, hK⟩
  | _ + 1, f, U, hU, hloc => by
      refine ⟨contDiffOn_of_locally_contDiffOn fun x hx ↦ ?_, fun k ↦ ?_⟩
      · obtain ⟨V, hVo, hxV, _, hfV⟩ := hloc x hx
        exact ⟨V, hVo, hxV, hfV.1.mono inter_subset_right⟩
      · refine isLocallyC_of_locally hU fun x hx ↦ ?_
        obtain ⟨V, hVo, hxV, hVU, hfV⟩ := hloc x hx
        exact ⟨V, hVo, hxV, hVU, hfV.2 k⟩

private theorem isLocallyC_of_contDiffOn_one {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) {f : E8 → ℝ} {U : Set E8}
    (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) : IsLocallyC α 0 f U := by
  refine ⟨hf.continuousOn, fun x hx ↦ ?_⟩
  obtain ⟨K, s, hs, hlip⟩ := (hf.contDiffAt (hU.mem_nhds hx)).exists_lipschitzOnWith
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hs (hU.mem_nhds hx))
  let r₁ := min r (1 / 2)
  have hr₁ : 0 < r₁ := lt_min hr (by norm_num)
  have hr₁_sub : ball x r₁ ⊆ s ∩ U := (ball_subset_ball (min_le_left _ _)).trans hrs
  refine ⟨r₁, hr₁, hr₁_sub.trans inter_subset_right, K, HolderOnWith.of_dist_le
    fun y hy z hz ↦ ?_⟩
  have hd : dist y z ≤ 1 := by
    calc dist y z ≤ dist y x + dist x z := dist_triangle y x z
      _ = dist y x + dist z x := by rw [dist_comm x z]
      _ ≤ r₁ + r₁ := add_le_add (le_of_lt hy) (le_of_lt hz)
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (min_le_right _ _) (min_le_right _ _)
      _ = 1 := by norm_num
  have hpow : dist y z ≤ dist y z ^ (α : ℝ) := by
    by_cases h0 : dist y z = 0
    · rw [h0]
      exact Real.rpow_nonneg le_rfl _
    · have hpos : 0 < dist y z := lt_of_le_of_ne dist_nonneg (Ne.symm h0)
      calc dist y z = dist y z ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ dist y z ^ (α : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hd hα
  calc dist (f y) (f z) ≤ (K : ℝ) * dist y z :=
        hlip.dist_le_mul y (hr₁_sub hy).1 z (hr₁_sub hz).1
    _ ≤ (K : ℝ) * dist y z ^ (α : ℝ) := mul_le_mul_of_nonneg_left hpow K.coe_nonneg

private theorem isLocallyC_mono_order {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) :
    ∀ {m : ℕ} {f : E8 → ℝ} {U : Set E8},
      IsOpen U → IsLocallyC α (m + 1) f U → IsLocallyC α m f U
  | 0, _, _, hU, h => isLocallyC_of_contDiffOn_one hα hU h.1
  | _ + 1, _, _, hU, h => ⟨h.1, fun k ↦ isLocallyC_mono_order hα hU (h.2 k)⟩

private theorem isLocallyC_contDiffOn {α : ℝ≥0} :
    ∀ {m : ℕ} {f : E8 → ℝ} {U : Set E8},
      IsOpen U → IsLocallyC α m f U → ContDiffOn ℝ m f U
  | 0, _, _, _, h => contDiffOn_zero.2 h.1
  | m + 1, f, U, hU, h => by
      let b := EuclideanSpace.basisFun (Fin 8) ℝ
      have hfd_eq : EqOn (fderiv ℝ f)
          (fun x ↦ ∑ k : Fin 8, (fderiv ℝ f x (b k)) • innerSL ℝ (b k)) U := by
        intro x _
        ext v
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
          innerSL_apply_apply, smul_eq_mul]
        calc fderiv ℝ f x v
            = fderiv ℝ f x (∑ k : Fin 8, ⟪b k, v⟫_ℝ • b k) := by rw [b.sum_repr' v]
          _ = ∑ k : Fin 8, ⟪b k, v⟫_ℝ * fderiv ℝ f x (b k) := by
              rw [map_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
          _ = ∑ k : Fin 8, fderiv ℝ f x (b k) * ⟪b k, v⟫_ℝ :=
              Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have hfd_cd : ContDiffOn ℝ m (fderiv ℝ f) U := by
        refine (ContDiffOn.sum fun k _ ↦ ?_).congr hfd_eq
        exact (isLocallyC_contDiffOn hU (h.2 k)).smul contDiffOn_const
      have hdiff : DifferentiableOn ℝ f U := h.1.differentiableOn one_ne_zero
      have hsucc : ContDiffOn ℝ ((m : ℕ∞ω) + 1) f U :=
        (contDiffOn_succ_iff_fderiv_of_isOpen hU).2 ⟨hdiff, fun hne ↦ by simp at hne, hfd_cd⟩
      simpa [Nat.cast_succ] using hsucc

private theorem isLocallyC_const {α : ℝ≥0} :
    ∀ (m : ℕ) (c : ℝ) {U : Set E8}, IsOpen U → IsLocallyC α m (fun _ ↦ c) U
  | 0, c, _, _ => ⟨continuousOn_const, fun x hx ↦ by
      obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 ‹IsOpen _› x hx
      exact ⟨r, hr, hrU, 0, HolderOnWith.of_dist_le fun _ _ _ _ ↦ by simp⟩⟩
  | m + 1, c, U, hU => ⟨contDiffOn_const, fun k ↦ by
      simpa [fderiv_const] using isLocallyC_const m 0 hU⟩

private theorem isLocallyC_add {α : ℝ≥0} :
    ∀ {m : ℕ} {f g : E8 → ℝ} {U : Set E8},
      IsOpen U → IsLocallyC α m f U → IsLocallyC α m g U →
      IsLocallyC α m (fun x ↦ f x + g x) U
  | 0, f, g, _, _, hf, hg => by
      refine ⟨hf.1.add hg.1, fun x hx ↦ ?_⟩
      obtain ⟨r₁, hr₁, hr₁U, K₁, hK₁⟩ := hf.2 x hx
      obtain ⟨r₂, hr₂, hr₂U, K₂, hK₂⟩ := hg.2 x hx
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (ball_subset_ball (min_le_left _ _)).trans hr₁U,
        K₁ + K₂, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
      have h1 := (hK₁.mono (ball_subset_ball (min_le_left _ _))).dist_le hy hz
      have h2 := (hK₂.mono (ball_subset_ball (min_le_right _ _))).dist_le hy hz
      have htri : dist (f y + g y) (f z + g z) ≤ dist (f y) (f z) + dist (g y) (g z) :=
        dist_add_add_le _ _ _ _
      have hcoe : ((K₁ + K₂ : ℝ≥0) : ℝ) * dist y z ^ (α : ℝ) =
          (K₁ : ℝ) * dist y z ^ (α : ℝ) + (K₂ : ℝ) * dist y z ^ (α : ℝ) := by
        push_cast; ring
      linarith
  | m + 1, f, g, U, hU, hf, hg => by
      refine ⟨hf.1.add hg.1, fun k ↦ ?_⟩
      refine isLocallyC_congr (isLocallyC_add hU (hf.2 k) (hg.2 k)) hU fun x hx ↦ ?_
      have hdf : DifferentiableAt ℝ f x :=
        (hf.1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
      have hdg : DifferentiableAt ℝ g x :=
        (hg.1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
      rw [fderiv_fun_add hdf hdg, add_apply]

private theorem isLocallyC_neg {α : ℝ≥0} :
    ∀ {m : ℕ} {f : E8 → ℝ} {U : Set E8},
      IsOpen U → IsLocallyC α m f U → IsLocallyC α m (fun x ↦ -f x) U
  | 0, f, _, _, hf => by
      refine ⟨hf.1.neg, fun x hx ↦ ?_⟩
      obtain ⟨r, hr, hrU, K, hK⟩ := hf.2 x hx
      refine ⟨r, hr, hrU, K, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
      simpa [dist_neg_neg] using hK.dist_le hy hz
  | _ + 1, f, U, hU, hf => by
      refine ⟨hf.1.neg, fun k ↦ ?_⟩
      refine isLocallyC_congr (isLocallyC_neg hU (hf.2 k)) hU fun x _ ↦ ?_
      rw [fderiv_fun_neg, neg_apply]

private theorem isLocallyC_sub {α : ℝ≥0} {m : ℕ} {f g : E8 → ℝ} {U : Set E8}
    (hU : IsOpen U) (hf : IsLocallyC α m f U) (hg : IsLocallyC α m g U) :
    IsLocallyC α m (fun x ↦ f x - g x) U := by
  simpa only [sub_eq_add_neg] using isLocallyC_add hU hf (isLocallyC_neg hU hg)

private theorem isLocallyC_sum {α : ℝ≥0} {ι : Type*} (s : Finset ι) {m : ℕ}
    {f : ι → E8 → ℝ} {U : Set E8} (hU : IsOpen U) (hf : ∀ i ∈ s, IsLocallyC α m (f i) U) :
    IsLocallyC α m (fun x ↦ ∑ i ∈ s, f i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocallyC_const m 0 hU
  | insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa [Finset.sum_insert ha] using isLocallyC_add hU h1 h2

private theorem isLocallyC_mul {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) :
    ∀ {m : ℕ} {f g : E8 → ℝ} {U : Set E8},
      IsOpen U → IsLocallyC α m f U → IsLocallyC α m g U →
      IsLocallyC α m (fun x ↦ f x * g x) U
  | 0, f, g, U, _, hf, hg => by
      refine ⟨hf.1.mul hg.1, fun x hx ↦ ?_⟩
      obtain ⟨r₁, hr₁, hr₁U, K₁, hK₁⟩ := hf.2 x hx
      obtain ⟨r₂, hr₂, hr₂U, K₂, hK₂⟩ := hg.2 x hx
      let r := min r₁ r₂
      have hr : 0 < r := lt_min hr₁ hr₂
      have hcbU : closedBall x (r / 2) ⊆ U :=
        (closedBall_subset_ball (half_lt_self hr)).trans
          ((ball_subset_ball (min_le_left _ _)).trans hr₁U)
      obtain ⟨Mf, hMf⟩ := (isCompact_closedBall x (r / 2)).exists_bound_of_continuousOn
        (hf.1.mono hcbU)
      obtain ⟨Mg, hMg⟩ := (isCompact_closedBall x (r / 2)).exists_bound_of_continuousOn
        (hg.1.mono hcbU)
      have hMf' : ∀ y ∈ ball x (r / 2), |f y| ≤ max Mf 0 := fun y hy ↦
        (hMf y (ball_subset_closedBall hy)).trans (le_max_left _ _)
      have hMg' : ∀ y ∈ ball x (r / 2), |g y| ≤ max Mg 0 := fun y hy ↦
        (hMg y (ball_subset_closedBall hy)).trans (le_max_left _ _)
      refine ⟨r / 2, half_pos hr, ball_subset_closedBall.trans hcbU,
        (max Mf 0).toNNReal * K₂ + (max Mg 0).toNNReal * K₁,
        HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
      have hy1 : y ∈ ball x r₁ := ball_subset_ball (by linarith [min_le_left r₁ r₂]) hy
      have hz1 : z ∈ ball x r₁ := ball_subset_ball (by linarith [min_le_left r₁ r₂]) hz
      have hy2 : y ∈ ball x r₂ := ball_subset_ball (by linarith [min_le_right r₁ r₂]) hy
      have hz2 : z ∈ ball x r₂ := ball_subset_ball (by linarith [min_le_right r₁ r₂]) hz
      have h1 : |f y - f z| ≤ (K₁ : ℝ) * dist y z ^ (α : ℝ) := by
        simpa [Real.dist_eq] using hK₁.dist_le hy1 hz1
      have h2 : |g y - g z| ≤ (K₂ : ℝ) * dist y z ^ (α : ℝ) := by
        simpa [Real.dist_eq] using hK₂.dist_le hy2 hz2
      have hsplit : f y * g y - f z * g z = f y * (g y - g z) + (f y - f z) * g z := by ring
      rw [Real.dist_eq, hsplit]
      have htri : |f y * (g y - g z) + (f y - f z) * g z| ≤
          |f y| * |g y - g z| + |f y - f z| * |g z| := by
        simpa [abs_mul] using abs_add_le (f y * (g y - g z)) ((f y - f z) * g z)
      have hm1 : |f y| * |g y - g z| ≤ max Mf 0 * ((K₂ : ℝ) * dist y z ^ (α : ℝ)) :=
        mul_le_mul (hMf' y hy) h2 (abs_nonneg _) (le_max_right _ _)
      have hm2 : |f y - f z| * |g z| ≤ ((K₁ : ℝ) * dist y z ^ (α : ℝ)) * max Mg 0 :=
        mul_le_mul h1 (hMg' z hz) (abs_nonneg _) (by positivity)
      have hcoe : (((max Mf 0).toNNReal * K₂ + (max Mg 0).toNNReal * K₁ : ℝ≥0) : ℝ) *
          dist y z ^ (α : ℝ) =
          max Mf 0 * ((K₂ : ℝ) * dist y z ^ (α : ℝ)) +
          ((K₁ : ℝ) * dist y z ^ (α : ℝ)) * max Mg 0 := by
        rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
          Real.coe_toNNReal _ (le_max_right _ _), Real.coe_toNNReal _ (le_max_right _ _)]
        ring
      linarith
  | m + 1, f, g, U, hU, hf, hg => by
      refine ⟨hf.1.mul hg.1, fun k ↦ ?_⟩
      have hf' := isLocallyC_mono_order hα hU hf
      have hg' := isLocallyC_mono_order hα hU hg
      have hsum := isLocallyC_add hU (isLocallyC_mul hα hU hf' (hg.2 k))
        (isLocallyC_mul hα hU (hf.2 k) hg')
      refine isLocallyC_congr hsum hU fun x hx ↦ ?_
      have hdf : DifferentiableAt ℝ f x :=
        (hf.1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
      have hdg : DifferentiableAt ℝ g x :=
        (hg.1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx)
      rw [fderiv_fun_mul hdf hdg, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        mul_comm (g x)]

private theorem exists_ball_holderOnWith_fin {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    {α : ℝ≥0} {P : ι → E8 → ℝ} {U : Set E8} (hP : ∀ i ∈ s, IsLocallyHolder α (P i) U)
    {x₀ : E8} (hx₀ : x₀ ∈ U) :
    ∃ r > 0, ball x₀ r ⊆ U ∧ ∃ K : ℝ≥0, ∀ i ∈ s, HolderOnWith K α (P i) (ball x₀ r) := by
  classical
  have hex (i : ι) : ∃ r > 0, (i ∈ s → ball x₀ r ⊆ U ∧ ∃ K : ℝ≥0, HolderOnWith K α (P i)
      (ball x₀ r)) := by
    by_cases hi : i ∈ s
    · obtain ⟨r, hr, hrU, K, hK⟩ := hP i hi x₀ hx₀
      exact ⟨r, hr, fun _ ↦ ⟨hrU, K, hK⟩⟩
    · exact ⟨1, one_pos, fun h ↦ absurd h hi⟩
  choose r hr hprop using hex
  let rmin := s.inf' hs r
  have hrmin_pos : 0 < rmin := (Finset.lt_inf'_iff _).2 fun i _ ↦ hr i
  have hle {i : ι} (hi : i ∈ s) : rmin ≤ r i := Finset.inf'_le r hi
  obtain ⟨i₀, hi₀⟩ := hs
  have hKex (i : ι) : ∃ K : ℝ≥0, i ∈ s → HolderOnWith K α (P i) (ball x₀ (r i)) := by
    by_cases hi : i ∈ s
    · obtain ⟨_, K, hK⟩ := hprop i hi
      exact ⟨K, fun _ ↦ hK⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose K hK using hKex
  let Kmax : ℝ≥0 := ∑ i ∈ s, K i
  refine ⟨rmin, hrmin_pos, (ball_subset_ball (hle hi₀)).trans (hprop i₀ hi₀).1, Kmax,
    fun i hi ↦ ?_⟩
  have hKi : K i ≤ Kmax := Finset.single_le_sum (fun _ _ ↦ zero_le) hi
  exact fun y hy z hz ↦ ((hK i hi).mono (ball_subset_ball (hle hi)) y hy z hz).trans (by gcongr)

private theorem isLocallyC_comp_contDiff {α : ℝ≥0} (hα : (α : ℝ) ≤ 1) :
    ∀ {m : ℕ} {Φ : E8 → ℝ} {V : Fin 8 → E8 → ℝ} {U : Set E8},
      IsOpen U → ContDiff ℝ ∞ Φ → (∀ j, IsLocallyC α m (V j) U) →
      IsLocallyC α m (fun x ↦ Φ (∑ j : Fin 8, V j x • EuclideanSpace.basisFun (Fin 8) ℝ j)) U
  | 0, Φ, V, U, hU, hΦ, hV => by
      let b := EuclideanSpace.basisFun (Fin 8) ℝ
      let vec : E8 → E8 := fun x ↦ ∑ j : Fin 8, V j x • b j
      have hvec_cont : ContinuousOn vec U :=
        continuousOn_finsetSum _ fun j _ ↦ (hV j).1.smul continuousOn_const
      refine ⟨hΦ.continuous.comp_continuousOn hvec_cont, fun x hx ↦ ?_⟩
      obtain ⟨r₁, hr₁, hr₁U, K_V, hK_V⟩ := exists_ball_holderOnWith_fin Finset.univ
        Finset.univ_nonempty (fun j _ ↦ (hV j).2) hx
      obtain ⟨K_Φ, s, hs, hΦlip⟩ :=
        ((hΦ.of_le (by simp)).contDiffAt (x := vec x)).exists_lipschitzOnWith
      have hpre : vec ⁻¹' s ∈ 𝓝 x :=
        (hvec_cont.continuousAt (hU.mem_nhds hx)).preimage_mem_nhds hs
      obtain ⟨r₂, hr₂, hr₂s⟩ := Metric.mem_nhds_iff.1 hpre
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, (ball_subset_ball (min_le_left _ _)).trans hr₁U,
        K_Φ * (8 * K_V), HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
      have hy_s : vec y ∈ s := hr₂s (ball_subset_ball (min_le_right _ _) hy)
      have hz_s : vec z ∈ s := hr₂s (ball_subset_ball (min_le_right _ _) hz)
      have hy1 : y ∈ ball x r₁ := ball_subset_ball (min_le_left _ _) hy
      have hz1 : z ∈ ball x r₁ := ball_subset_ball (min_le_left _ _) hz
      have hvec_dist : dist (vec y) (vec z) ≤ (8 * (K_V : ℝ)) * dist y z ^ (α : ℝ) := by
        rw [dist_eq_norm]
        dsimp only [vec]
        rw [← Finset.sum_sub_distrib]
        calc ‖∑ j : Fin 8, (V j y • b j - V j z • b j)‖
            ≤ ∑ j : Fin 8, ‖V j y • b j - V j z • b j‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin 8, (K_V : ℝ) * dist y z ^ (α : ℝ) := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [← sub_smul, norm_smul, Real.norm_eq_abs, b.orthonormal.1 j, mul_one,
                ← Real.dist_eq]
              exact (hK_V j (Finset.mem_univ j)).dist_le hy1 hz1
          _ = (8 * (K_V : ℝ)) * dist y z ^ (α : ℝ) := by simp [mul_assoc]
      have hcoe : ((K_Φ * (8 * K_V) : ℝ≥0) : ℝ) * dist y z ^ (α : ℝ) =
          (K_Φ : ℝ) * ((8 * (K_V : ℝ)) * dist y z ^ (α : ℝ)) := by push_cast; ring
      rw [hcoe]
      exact (hΦlip.dist_le_mul (vec y) hy_s (vec z) hz_s).trans
        (mul_le_mul_of_nonneg_left hvec_dist K_Φ.coe_nonneg)
  | m + 1, Φ, V, U, hU, hΦ, hV => by
      let b := EuclideanSpace.basisFun (Fin 8) ℝ
      let vec : E8 → E8 := fun x ↦ ∑ j : Fin 8, V j x • b j
      have hvec_cd1 : ContDiffOn ℝ 1 vec U :=
        ContDiffOn.sum fun j _ ↦ (hV j).1.smul contDiffOn_const
      refine ⟨(hΦ.of_le (by simp)).comp_contDiffOn hvec_cd1, fun k ↦ ?_⟩
      have hV' : ∀ j, IsLocallyC α m (V j) U := fun j ↦ isLocallyC_mono_order hα hU (hV j)
      have hterm (j : Fin 8) :
          IsLocallyC α m (fun x ↦ fderiv ℝ Φ (vec x) (b j) * fderiv ℝ (V j) x (b k)) U := by
        have hΦj : ContDiff ℝ ∞ (fun p : E8 ↦ fderiv ℝ Φ p (b j)) :=
          (hΦ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
        exact isLocallyC_mul hα hU (isLocallyC_comp_contDiff hα hU hΦj hV') ((hV j).2 k)
      have hsum := isLocallyC_sum Finset.univ hU fun j _ ↦ hterm j
      refine isLocallyC_congr hsum hU fun x hx ↦ ?_
      have hdV (j : Fin 8) : HasFDerivAt (V j) (fderiv ℝ (V j) x) x :=
        ((hV j).1.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hx) |>.hasFDerivAt
      have hdvec : HasFDerivAt vec
          (∑ j : Fin 8, (fderiv ℝ (V j) x).smulRight (b j)) x :=
        HasFDerivAt.fun_sum fun j _ ↦ (hdV j).smul_const (b j)
      have hdΦ : HasFDerivAt Φ (fderiv ℝ Φ (vec x)) (vec x) :=
        (hΦ.differentiable (by simp) (vec x)).hasFDerivAt
      have hcomp := hdΦ.comp x hdvec
      change (∑ j : Fin 8, fderiv ℝ Φ (vec x) (b j) * fderiv ℝ (V j) x (b k)) =
        fderiv ℝ (Φ ∘ vec) x (b k)
      rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, FunLike.coe_sum,
        Finset.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContinuousLinearMap.smulRight_apply, map_smul, smul_eq_mul, mul_comm]

end LocallyC

/-! ### Part 2: Differentiated equation for `C¹` coefficients and `C¹` divergence RHS -/

section DifferentiatedEquationC1

private def extendTestFun {W Omega : Opens E8} (hWO : W ≤ Omega) (φ : 𝓓(W, ℝ)) : 𝓓(Omega, ℝ) :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans hWO⟩

private theorem energyFormH1_restrictL_ofTestFunctionₗ {W Omega : Opens E8} (hWO : W ≤ Omega)
    (a : E8 → Matrix (Fin 8) (Fin 8) ℝ) (w : W1p volume Omega 2) (φ : 𝓓(W, ℝ)) :
    PDE.energyFormH1 a 0 0 (W1p.restrictL hWO w) (W1p.ofTestFunctionₗ volume W 2 φ) =
      PDE.energyFormH1 a 0 0 w
        (W1p.ofTestFunctionₗ volume Omega 2 (extendTestFun hWO φ)) := by
  rw [PDE.energyFormH1_zero_zero_eq_setIntegral, PDE.energyFormH1_zero_zero_eq_setIntegral]
  symm
  have h1 : (fun x ↦ PDE.matrixBilinearForm (a x)
      (W1p.gradient (W1p.ofTestFunctionₗ volume Omega 2 (extendTestFun hWO φ)) x)
      (W1p.gradient w x)) =ᵐ[volume.restrict (Omega : Set E8)]
      (W : Set E8).indicator (fun x ↦ PDE.matrixBilinearForm (a x)
        (∇ (φ : E8 → ℝ) x) (W1p.gradient w x)) := by
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 (extendTestFun hWO φ)]
      with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx]
    by_cases hxW : x ∈ (W : Set E8)
    · rw [indicator_of_mem hxW]; rfl
    · have hxK : x ∉ tsupport (φ : E8 → ℝ) := fun h ↦ hxW (φ.tsupport_subset h)
      have h0 : ∇ ((extendTestFun hWO φ : 𝓓(Omega, ℝ)) : E8 → ℝ) x = 0 :=
        gradient_of_notMem_tsupport hxK
      rw [indicator_of_notMem hxW, h0, map_zero, zero_apply]
  rw [integral_congr_ae h1, setIntegral_indicator W.isOpen.measurableSet, inter_eq_right.2 hWO]
  refine integral_congr_ae ?_
  filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
    W1p.gradient_restrictL_ae hWO w] with x h1 h2
  rw [W1p.gradient_ofTestFunctionₗ, h1, h2]

private theorem setIntegral_inner_gradient_extendTestFun {W Omega : Opens E8} (hWO : W ≤ Omega)
    (F : E8 → E8) (φ : 𝓓(W, ℝ)) :
    ∫ x in (Omega : Set E8), ⟪F x, ∇ ((extendTestFun hWO φ : 𝓓(Omega, ℝ)) : E8 → ℝ) x⟫_ℝ =
      ∫ x in (W : Set E8), ⟪F x, ∇ (φ : E8 → ℝ) x⟫_ℝ := by
  rw [← inter_eq_right.2 hWO, ← setIntegral_indicator W.isOpen.measurableSet]
  refine setIntegral_congr_fun Omega.isOpen.measurableSet fun x _ ↦ ?_
  by_cases hxW : x ∈ (W : Set E8)
  · rw [indicator_of_mem hxW]; rfl
  · have hxK : x ∉ tsupport (φ : E8 → ℝ) := fun h ↦ hxW (φ.tsupport_subset h)
    have h0 : ∇ ((extendTestFun hWO φ : 𝓓(Omega, ℝ)) : E8 → ℝ) x = 0 :=
      gradient_of_notMem_tsupport hxK
    rw [indicator_of_notMem hxW, h0, inner_zero_right]

private theorem setIntegral_inner_gradient_eq_neg_div {Omega : Opens E8}
    {F : E8 → E8} (hF : ∀ i : Fin 8, ContDiffOn ℝ 1 (fun x ↦ F x i) Omega) (φ : 𝓓(Omega, ℝ)) :
    ∫ x in (Omega : Set E8), ⟪F x, ∇ (φ : E8 → ℝ) x⟫_ℝ =
      ∫ x in (Omega : Set E8),
        (-∑ i : Fin 8, fderiv ℝ (fun y ↦ F y i) x (EuclideanSpace.basisFun (Fin 8) ℝ i)) *
          (φ : E8 → ℝ) x := by
  let b := EuclideanSpace.basisFun (Fin 8) ℝ
  have hweak (i : Fin 8) : HasWeakLineDerivOn volume Omega (fun x ↦ F x i)
      (fun x ↦ fderiv ℝ (fun y ↦ F y i) x (b i)) (b i) :=
    (hasWeakFDerivOn_of_differentiableOn
      (((hF i).continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).locallyIntegrableOn
        Omega.isOpen.measurableSet)
      fun x hx ↦ ((hF i).differentiableOn one_ne_zero).differentiableAt
        (Omega.isOpen.mem_nhds hx)).hasWeakLineDerivOn (b i)
  have hloc_F (i : Fin 8) : LocallyIntegrableOn (fun x ↦ F x i) (Omega : Set E8) volume :=
    (hF i).continuousOn.locallyIntegrableOn Omega.isOpen.measurableSet
  have hloc_dF (i : Fin 8) :
      LocallyIntegrableOn (fun x ↦ fderiv ℝ (fun y ↦ F y i) x (b i)) (Omega : Set E8) volume :=
    (((hF i).continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply
      continuousOn_const).locallyIntegrableOn Omega.isOpen.measurableSet
  have hL : ∫ x in (Omega : Set E8), ⟪F x, ∇ (φ : E8 → ℝ) x⟫_ℝ =
      ∑ i : Fin 8, ∫ x, lineDeriv ℝ (φ : E8 → ℝ) x (b i) • F x i := by
    calc ∫ x in (Omega : Set E8), ⟪F x, ∇ (φ : E8 → ℝ) x⟫_ℝ
        = ∫ x in (Omega : Set E8), ∑ i : Fin 8, lineDeriv ℝ (φ : E8 → ℝ) x (b i) • F x i := by
          refine setIntegral_congr_fun Omega.isOpen.measurableSet fun x _ ↦ ?_
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [RCLike.inner_apply, RCLike.conj_to_real, smul_eq_mul,
            ← inner_basisFun_eq_apply (∇ (φ : E8 → ℝ) x) i, inner_gradient_left,
            (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
      _ = ∑ i : Fin 8, ∫ x in (Omega : Set E8), lineDeriv ℝ (φ : E8 → ℝ) x (b i) • F x i :=
          integral_finsetSum _ fun i _ ↦
            (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc_F i) φ (b i)).restrict
      _ = ∑ i : Fin 8, ∫ x, lineDeriv ℝ (φ : E8 → ℝ) x (b i) • F x i :=
          Finset.sum_congr rfl fun i _ ↦
            setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul φ (b i)
  have hR : ∫ x in (Omega : Set E8),
      (-∑ i : Fin 8, fderiv ℝ (fun y ↦ F y i) x (b i)) * (φ : E8 → ℝ) x =
      ∑ i : Fin 8, -∫ x, (φ : E8 → ℝ) x • fderiv ℝ (fun y ↦ F y i) x (b i) := by
    calc ∫ x in (Omega : Set E8),
            (-∑ i : Fin 8, fderiv ℝ (fun y ↦ F y i) x (b i)) * (φ : E8 → ℝ) x
        = ∫ x in (Omega : Set E8),
            ∑ i : Fin 8, -((φ : E8 → ℝ) x • fderiv ℝ (fun y ↦ F y i) x (b i)) := by
          refine setIntegral_congr_fun Omega.isOpen.measurableSet fun x _ ↦ ?_
          rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]
      _ = ∑ i : Fin 8,
            ∫ x in (Omega : Set E8), -((φ : E8 → ℝ) x • fderiv ℝ (fun y ↦ F y i) x (b i)) :=
          integral_finsetSum _ fun i _ ↦
            (TestFunction.integrable_smul φ (hloc_dF i)).neg.restrict
      _ = ∑ i : Fin 8, -∫ x, (φ : E8 → ℝ) x • fderiv ℝ (fun y ↦ F y i) x (b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [integral_neg, setIntegral_eq_integral_of_forall_compl_eq_zero]
          intro x hx
          have hxK : x ∉ tsupport (φ : E8 → ℝ) := fun h ↦ hx (φ.tsupport_subset h)
          rw [image_eq_zero_of_notMem_tsupport hxK, zero_smul]
  rw [hL, hR]
  exact Finset.sum_congr rfl fun i _ ↦
    (hweak i).integral_lineDeriv_smul_eq_neg_integral_smul φ

private theorem neg_setIntegral_inner_gradient_lineDerivOp_eq {Omega : Opens E8}
    {F : E8 → E8} (hF : ∀ i : Fin 8, ContDiffOn ℝ 1 (fun x ↦ F x i) Omega)
    (e : E8) (φ : 𝓓(Omega, ℝ)) :
    -(∫ x in (Omega : Set E8), ⟪F x, ∇ ((∂_{e} φ : 𝓓(Omega, ℝ)) : E8 → ℝ) x⟫_ℝ) =
      ∫ x in (Omega : Set E8),
        ⟪∑ i : Fin 8, fderiv ℝ (fun y ↦ F y i) x e • EuclideanSpace.basisFun (Fin 8) ℝ i,
          ∇ (φ : E8 → ℝ) x⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin 8) ℝ
  have hweak (i : Fin 8) : HasWeakLineDerivOn volume Omega (fun x ↦ F x i)
      (fun x ↦ fderiv ℝ (fun y ↦ F y i) x e) e :=
    (hasWeakFDerivOn_of_differentiableOn
      (((hF i).continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).locallyIntegrableOn
        Omega.isOpen.measurableSet)
      fun x hx ↦ ((hF i).differentiableOn one_ne_zero).differentiableAt
        (Omega.isOpen.mem_nhds hx)).hasWeakLineDerivOn e
  have hloc_F (i : Fin 8) : LocallyIntegrableOn (fun x ↦ F x i) (Omega : Set E8) volume :=
    (hF i).continuousOn.locallyIntegrableOn Omega.isOpen.measurableSet
  have hloc_dF (i : Fin 8) :
      LocallyIntegrableOn (fun x ↦ fderiv ℝ (fun y ↦ F y i) x e) (Omega : Set E8) volume :=
    (((hF i).continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply
      continuousOn_const).locallyIntegrableOn Omega.isOpen.measurableSet
  have hL : -(∫ x in (Omega : Set E8), ⟪F x, ∇ ((∂_{e} φ : 𝓓(Omega, ℝ)) : E8 → ℝ) x⟫_ℝ) =
      ∑ i : Fin 8, -∫ x, lineDeriv ℝ ((∂_{b i} φ : 𝓓(Omega, ℝ)) : E8 → ℝ) x e • F x i := by
    rw [Finset.sum_neg_distrib]
    congr 1
    calc ∫ x in (Omega : Set E8), ⟪F x, ∇ ((∂_{e} φ : 𝓓(Omega, ℝ)) : E8 → ℝ) x⟫_ℝ
        = ∫ x in (Omega : Set E8),
            ∑ i : Fin 8, lineDeriv ℝ ((∂_{b i} φ : 𝓓(Omega, ℝ)) : E8 → ℝ) x e • F x i := by
          refine setIntegral_congr_fun Omega.isOpen.measurableSet fun x _ ↦ ?_
          rw [PiLp.inner_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [RCLike.inner_apply, RCLike.conj_to_real, smul_eq_mul,
            ← inner_basisFun_eq_apply (∇ ((∂_{e} φ : 𝓓(Omega, ℝ)) : E8 → ℝ) x) i,
            inner_gradient_left,
            ← ((∂_{e} φ : 𝓓(Omega, ℝ)).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv,
            TestFunction.lineDeriv_lineDerivOp_comm φ e (b i)]
      _ = ∑ i : Fin 8, ∫ x in (Omega : Set E8),
            lineDeriv ℝ ((∂_{b i} φ : 𝓓(Omega, ℝ)) : E8 → ℝ) x e • F x i :=
          integral_finsetSum _ fun i _ ↦
            (integrable_lineDeriv_smul_of_locallyIntegrableOn (hloc_F i) (∂_{b i} φ) e).restrict
      _ = ∑ i : Fin 8,
            ∫ x, lineDeriv ℝ ((∂_{b i} φ : 𝓓(Omega, ℝ)) : E8 → ℝ) x e • F x i :=
          Finset.sum_congr rfl fun i _ ↦
            setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (∂_{b i} φ) e
  have hR : ∫ x in (Omega : Set E8),
      ⟪∑ i : Fin 8, fderiv ℝ (fun y ↦ F y i) x e • b i, ∇ (φ : E8 → ℝ) x⟫_ℝ =
      ∑ i : Fin 8, ∫ x, ((∂_{b i} φ : 𝓓(Omega, ℝ)) : E8 → ℝ) x •
        fderiv ℝ (fun y ↦ F y i) x e := by
    calc ∫ x in (Omega : Set E8),
            ⟪∑ i : Fin 8, fderiv ℝ (fun y ↦ F y i) x e • b i, ∇ (φ : E8 → ℝ) x⟫_ℝ
        = ∫ x in (Omega : Set E8),
            ∑ i : Fin 8, ((∂_{b i} φ : 𝓓(Omega, ℝ)) : E8 → ℝ) x •
              fderiv ℝ (fun y ↦ F y i) x e := by
          refine setIntegral_congr_fun Omega.isOpen.measurableSet fun x _ ↦ ?_
          rw [sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_left, real_inner_comm, inner_gradient_left,
            TestFunction.lineDerivOp_apply,
            (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv, smul_eq_mul, mul_comm]
      _ = ∑ i : Fin 8, ∫ x in (Omega : Set E8),
            ((∂_{b i} φ : 𝓓(Omega, ℝ)) : E8 → ℝ) x • fderiv ℝ (fun y ↦ F y i) x e :=
          integral_finsetSum _ fun i _ ↦
            (TestFunction.integrable_smul (∂_{b i} φ) (hloc_dF i)).restrict
      _ = ∑ i : Fin 8,
            ∫ x, ((∂_{b i} φ : 𝓓(Omega, ℝ)) : E8 → ℝ) x • fderiv ℝ (fun y ↦ F y i) x e := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
          intro x hx
          have hxK : x ∉ tsupport ((∂_{b i} φ : 𝓓(Omega, ℝ)) : E8 → ℝ) :=
            fun h ↦ hx ((∂_{b i} φ).tsupport_subset h)
          rw [image_eq_zero_of_notMem_tsupport hxK, zero_smul]
  rw [hL, hR]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := (hweak i).integral_lineDeriv_smul_eq_neg_integral_smul (∂_{b i} φ)
  linarith

end DifferentiatedEquationC1

/-! ### Part 3: Schauder elliptic bootstrap in `IsLocallyC α m` -/

section EllipticBootstrap

private theorem schauder_one_step {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam : ℝ}
    {Omega : Opens E8} {a : E8 → Matrix (Fin 8) (Fin 8) ℝ} {F : E8 → E8}
    (ha_ell : PDE.UniformlyEllipticOn (Omega : Set E8) a lam Lam)
    (ha_loc : ∀ i j, IsLocallyC α 0 (fun x ↦ a x i j) Omega)
    (hF_loc : ∀ i, IsLocallyC α 0 (fun x ↦ F x i) Omega)
    {w : W1p volume Omega 2}
    (hw : ∀ φ : 𝓓(Omega, ℝ),
      PDE.energyFormH1 a 0 0 w (W1p.ofTestFunctionₗ volume Omega 2 φ) =
        ∫ x in (Omega : Set E8), ⟪F x, ∇ (φ : E8 → ℝ) x⟫_ℝ) :
    ∃ g : E8 → ℝ, IsLocallyC α 1 g Omega ∧
      (W1p.value w : E8 → ℝ) =ᵐ[volume.restrict (Omega : Set E8)] g := by
  let b := EuclideanSpace.basisFun (Fin 8) ℝ
  let H : E8 → E8 := preciseRepresentative volume (W1p.gradient w : E8 → E8)
  have hH_ae : (W1p.gradient w : E8 → E8) =ᵐ[volume.restrict (Omega : Set E8)] H := by
    have hloc : LocallyIntegrableOn (W1p.gradient w : E8 → E8) (Omega : Set E8) volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict
        ((Lp.memLp (W1p.gradient w)).locallyIntegrable (by norm_num))
    exact ae_eq_restrict_preciseRepresentative Omega.isOpen hloc
  have hH_holder : ∀ x₀ ∈ (Omega : Set E8),
      ∃ r > 0, ball x₀ r ⊆ (Omega : Set E8) ∧ ∃ K : ℝ≥0, HolderOnWith K α H (ball x₀ r) := by
    intro x₀ hx₀
    obtain ⟨ra, hra, hraO, Ka0, hKa0⟩ := exists_ball_holderOnWith_fin
      (Finset.univ : Finset (Fin 8 × Fin 8)) Finset.univ_nonempty
      (fun p _ ↦ (ha_loc p.1 p.2).2) hx₀
    obtain ⟨rF, hrF, hrFO, KF0, hKF0⟩ := exists_ball_holderOnWith_fin
      (Finset.univ : Finset (Fin 8)) Finset.univ_nonempty (fun i _ ↦ (hF_loc i).2) hx₀
    let r := min ra rF
    have hr : 0 < r := lt_min hra hrF
    have hr_sub_a : ball x₀ r ⊆ ball x₀ ra := ball_subset_ball (min_le_left _ _)
    have hr_sub_F : ball x₀ r ⊆ ball x₀ rF := ball_subset_ball (min_le_right _ _)
    have hrO : ball x₀ r ⊆ (Omega : Set E8) := hr_sub_a.trans hraO
    let S : Set E8 := closedBall x₀ (r / 4)
    let R : ℝ := r / 4
    have hR : 0 < R := by positivity
    have hthick_sub : thickening R S ⊆ ball x₀ r := by
      intro x hx
      obtain ⟨y, hyS, hyd⟩ := Metric.mem_thickening_iff.1 hx
      change dist x x₀ < r
      calc dist x x₀ ≤ dist x y + dist y x₀ := dist_triangle x y x₀
        _ < R + r / 4 := add_lt_add_of_lt_of_le hyd hyS
        _ < r := by dsimp only [R]; linarith
    have ha_bilin : HolderOnWith (64 * Ka0) α
        (fun x ↦ PDE.matrixBilinearForm (a x)) (thickening R S) := by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      rw [dist_eq_norm, ← PDE.matrixBilinearForm_sub]
      refine (PDE.norm_matrixBilinearForm_le_sum_abs _).trans ?_
      calc ∑ i : Fin 8, ∑ j : Fin 8, |(a x - a y) i j|
          ≤ ∑ _i : Fin 8, ∑ _j : Fin 8, (Ka0 : ℝ) * dist x y ^ (α : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [Matrix.sub_apply, ← Real.dist_eq]
            exact (hKa0 (i, j) (Finset.mem_univ _)).dist_le
              (hr_sub_a (hthick_sub hx)) (hr_sub_a (hthick_sub hy))
        _ = ((64 * Ka0 : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by simp [mul_assoc]; ring
    have hF_hold : HolderOnWith (8 * KF0) α F (thickening R S) := by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      have hsplit : F x - F y = ∑ i : Fin 8, (F x i - F y i) • b i := by
        ext j
        rw [PiLp.sub_apply, ← inner_basisFun_eq_apply (∑ i : Fin 8, (F x i - F y i) • b i) j,
          sum_inner, Finset.sum_eq_single j]
        · rw [real_inner_smul_left, inner_basisFun_eq_apply]
          simp [b, EuclideanSpace.basisFun_apply]
        · intro i _ hij
          rw [real_inner_smul_left, inner_basisFun_eq_apply]
          simp [b, EuclideanSpace.basisFun_apply, hij]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [dist_eq_norm, hsplit]
      calc ‖∑ i : Fin 8, (F x i - F y i) • b i‖
          ≤ ∑ i : Fin 8, ‖(F x i - F y i) • b i‖ := norm_sum_le _ _
        _ ≤ ∑ _i : Fin 8, (KF0 : ℝ) * dist x y ^ (α : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs, b.orthonormal.1 i, mul_one, ← Real.dist_eq]
            exact (hKF0 i (Finset.mem_univ _)).dist_le
              (hr_sub_F (hthick_sub hx)) (hr_sub_F (hthick_sub hy))
        _ = ((8 * KF0 : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by simp [mul_assoc]
    obtain ⟨C_Sch, _, hSch⟩ :=
      PDE.exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
        (n := 7) hα hα1 (lam := lam) (Lam := Lam) (M := ((64 * Ka0 : ℝ≥0) : ℝ) * R ^ (α : ℝ))
    have hHS := hSch (ha_ell.mono_set (closedBall_subset_ball (by linarith) |>.trans hrO))
      ha_bilin hF_hold le_rfl hw hR (hthick_sub.trans hrO)
    refine ⟨r / 4, by positivity, (ball_subset_closedBall.trans (closedBall_subset_ball
      (by linarith))).trans hrO, _, hHS.mono ball_subset_closedBall⟩
  have hH_cont : ContinuousOn H (Omega : Set E8) := by
    refine continuousOn_iff_continuous_domRestrict.2
      (continuous_iff_continuousAt.2 fun ⟨x, hx⟩ ↦ ?_)
    obtain ⟨r, hr, _, K, hK⟩ := hH_holder x hx
    exact ((hK.continuousOn hα).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr))).comp
      continuous_subtypeVal.continuousAt
  have hweak : HasWeakFDerivOn volume Omega (W1p.value w) (fun x ↦ innerSL ℝ (H x)) :=
    (W1p.hasWeakFDerivOn w).congr_ae_deriv (hH_ae.fun_comp (innerSL ℝ))
  obtain ⟨g, hg_cd1, hwg, hg_fd⟩ :=
    hweak.exists_contDiffOn_one_ae_eq ((innerSL ℝ (E := E8)).continuous.comp_continuousOn hH_cont)
  refine ⟨g, ⟨hg_cd1, fun k ↦ ?_⟩, hwg⟩
  have hfd_eq : EqOn (fun x ↦ fderiv ℝ g x (b k)) (fun x ↦ ⟪H x, b k⟫_ℝ) Omega := fun x hx ↦ by
    dsimp only
    rw [(hg_fd x hx).fderiv, innerSL_apply_apply]
  refine isLocallyC_congr ⟨?_, ?_⟩ Omega.isOpen hfd_eq.symm
  · exact (innerSL ℝ (b k)).continuous.comp_continuousOn hH_cont |>.congr fun x _ ↦
      real_inner_comm _ _
  · intro x hx
    obtain ⟨r, hr, hrO, K, hK⟩ := hH_holder x hx
    refine ⟨r, hr, hrO, K, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
    rw [Real.dist_eq, ← inner_sub_left]
    calc |⟪H y - H z, b k⟫_ℝ| ≤ ‖H y - H z‖ := by
          simpa [b.orthonormal.1 k] using abs_real_inner_le_norm (H y - H z) (b k)
      _ = dist (H y) (H z) := (dist_eq_norm _ _).symm
      _ ≤ (K : ℝ) * dist y z ^ (α : ℝ) := hK.dist_le hy hz

private theorem elliptic_bootstrap_isLocallyC {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {lam Lam : ℝ} :
    ∀ (m : ℕ) {Omega : Opens E8} {a : E8 → Matrix (Fin 8) (Fin 8) ℝ} {F : E8 → E8}
      (_ha_ell : PDE.UniformlyEllipticOn (Omega : Set E8) a lam Lam)
      (_ha_loc : ∀ i j, IsLocallyC α m (fun x ↦ a x i j) Omega)
      (_hF_loc : ∀ i, IsLocallyC α m (fun x ↦ F x i) Omega)
      {w : W1p volume Omega 2}
      (_hw : ∀ φ : 𝓓(Omega, ℝ),
        PDE.energyFormH1 a 0 0 w (W1p.ofTestFunctionₗ volume Omega 2 φ) =
          ∫ x in (Omega : Set E8), ⟪F x, ∇ (φ : E8 → ℝ) x⟫_ℝ),
      ∃ g : E8 → ℝ, IsLocallyC α (m + 1) g Omega ∧
        (W1p.value w : E8 → ℝ) =ᵐ[volume.restrict (Omega : Set E8)] g
  | 0, _, _, _, ha_ell, ha_loc, hF_loc, _, hw =>
      schauder_one_step hα hα1 ha_ell ha_loc hF_loc hw
  | m + 1, Omega, a, F, ha_ell, ha_loc, hF_loc, w, hw => by
      have hα_le1 : (α : ℝ) ≤ 1 := hα1.le
      let b := EuclideanSpace.basisFun (Fin 8) ℝ
      have ha_m : ∀ i j, IsLocallyC α m (fun x ↦ a x i j) Omega := fun i j ↦
        isLocallyC_mono_order hα_le1 Omega.isOpen (ha_loc i j)
      have hF_m : ∀ i, IsLocallyC α m (fun x ↦ F x i) Omega := fun i ↦
        isLocallyC_mono_order hα_le1 Omega.isOpen (hF_loc i)
      obtain ⟨g, hg_m1, hwg⟩ :=
        elliptic_bootstrap_isLocallyC hα hα1 m ha_ell ha_m hF_m hw
      have ha_cd1 : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ a x i j) Omega := fun i j ↦ (ha_loc i j).1
      have hF_cd1 : ∀ i, ContDiffOn ℝ 1 (fun x ↦ F x i) Omega := fun i ↦ (hF_loc i).1
      have hg_cd1 : ContDiffOn ℝ 1 g Omega := hg_m1.1
      have hgrad_w_ae : (W1p.gradient w : E8 → E8) =ᵐ[volume.restrict (Omega : Set E8)] ∇ g := by
        have hweak_g : HasWeakFDerivOn volume Omega g (fun x ↦ innerSL ℝ (∇ g x)) := by
          have h1 : HasWeakFDerivOn volume Omega g (fderiv ℝ g) :=
            hasWeakFDerivOn_of_differentiableOn
              ((hg_cd1.continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).locallyIntegrableOn
                Omega.isOpen.measurableSet)
              fun x hx ↦ (hg_cd1.differentiableOn one_ne_zero).differentiableAt
                (Omega.isOpen.mem_nhds hx)
          refine h1.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
          ext v; simp [inner_gradient_left]
        have hfd_ae := (W1p.hasWeakFDerivOn w).ae_eq (hweak_g.congr_ae hwg.symm)
        filter_upwards [hfd_ae] with x hx
        ext j
        rw [← inner_basisFun_eq_apply (W1p.gradient w x) j, ← inner_basisFun_eq_apply (∇ g x) j,
          ← innerSL_apply_apply, ← innerSL_apply_apply, hx]
      refine ⟨g, ⟨hg_cd1, fun k ↦ isLocallyC_of_locally Omega.isOpen fun x₀ hx₀ ↦ ?_⟩, hwg⟩
      obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
      let W : Opens E8 := ⟨ball x₀ (3 * r / 4), isOpen_ball⟩
      let V : Opens E8 := ⟨ball x₀ (r / 2), isOpen_ball⟩
      have hWO : W ≤ Omega := (ball_subset_ball (by linarith)).trans hrO
      have hVW : V ≤ W := ball_subset_ball (by linarith)
      have hVO : V ≤ Omega := hVW.trans hWO
      have hWclO : closure (W : Set E8) ⊆ (Omega : Set E8) :=
        closure_ball_subset_closedBall.trans ((closedBall_subset_ball (by linarith)).trans hrO)
      have hWcpt : IsCompact (closure (W : Set E8)) :=
        (isCompact_closedBall x₀ (3 * r / 4)).of_isClosed_subset isClosed_closure
          closure_ball_subset_closedBall
      have hVclW : closure (V : Set E8) ⊆ (W : Set E8) :=
        closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
      have hVcpt : IsCompact (closure (V : Set E8)) :=
        (isCompact_closedBall x₀ (r / 2)).of_isClosed_subset isClosed_closure
          closure_ball_subset_closedBall
      -- Construct `H²` regularity of `w` on `V` via `Interior.lean`.
      let f_div : E8 → ℝ := fun x ↦ -∑ i : Fin 8, fderiv ℝ (fun y ↦ F y i) x (b i)
      have hf_cont : ContinuousOn f_div (closure (W : Set E8)) := by
        refine (continuousOn_finsetSum _ fun i _ ↦ ?_).neg.mono hWclO
        exact ((hF_cd1 i).continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply
          continuousOn_const
      let _ : IsFiniteMeasure (volume.restrict (W : Set E8)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      have hf_mem : MemLp f_div 2 (volume.restrict (W : Set E8)) :=
        (hf_cont.memLp_top_restrict_of_subset_isCompact hWcpt W.isOpen.measurableSet
          subset_closure).mono_exponent (by simp)
      have hwW_test : ∀ φ : 𝓓(W, ℝ),
          PDE.energyFormH1 a 0 0 (W1p.restrictL hWO w) (W1p.ofTestFunctionₗ volume W 2 φ) =
            ∫ x in (W : Set E8), (hf_mem.toLp f_div) x * (φ : E8 → ℝ) x := by
        intro φ
        rw [energyFormH1_restrictL_ofTestFunctionₗ hWO, hw (extendTestFun hWO φ),
          setIntegral_inner_gradient_extendTestFun hWO,
          setIntegral_inner_gradient_eq_neg_div (fun i ↦ (hF_cd1 i).mono hWO) φ]
        refine integral_congr_ae ?_
        filter_upwards [hf_mem.coeFn_toLp] with x hx
        rw [hx]
      have hcoeff_W := PDE.memLp_energyIntegrand_of_continuousOn (mu := volume) (b := 0) (c := 0)
        hWcpt ((continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
          (ha_cd1 i j).continuousOn).mono hWclO) continuousOn_const continuousOn_const
      have hwW : ∀ v : W1p0 volume W 2,
          PDE.energyFormH1 a 0 0 (W1p.restrictL hWO w) (v : W1p volume W 2) =
            ∫ x in (W : Set E8), (hf_mem.toLp f_div) x * W1p.value (v : W1p volume W 2) x :=
        (PDE.forall_energyFormH1_eq_setIntegral_iff_forall_testFunction hcoeff_W
          (hf_mem.toLp f_div) (W1p.restrictL hWO w)).2 hwW_test
      obtain ⟨U, hU_eq⟩ :=
        (ha_ell.mono_set hWO).exists_lowerOrder_eq_restrictL_of_locallyLipschitzOn
          (PDE.locallyLipschitzOn_matrixBilinearForm_of_contDiffOn W.isOpen
            fun i j ↦ (ha_cd1 i j).mono hWO)
          MemLp.zero MemLp.zero hwW hVcpt hVclW
      obtain ⟨dk, hdk_line, _⟩ :=
        Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq U (b k)
      have hU_val : Wkp.value 2 U = W1p.value (W1p.restrictL hVO w) := by
        rw [Wkp.value_succ, Wkp.value_one, hU_eq, W1p.restrictL_restrictL]
      rw [hU_val] at hdk_line
      -- Set up differentiated PDE on `V`: `energyFormH1 a 0 0 dk φ = ∫_V ⟨Gk, ∇ φ⟩`.
      let G1 : E8 → E8 := fun x ↦ ∑ i : Fin 8, fderiv ℝ (fun y ↦ F y i) x (b k) • b i
      let G2 : E8 → E8 := fun x ↦ ∑ i : Fin 8,
        (∑ j : Fin 8, fderiv ℝ (fun y ↦ a y i j) x (b k) * fderiv ℝ g x (b j)) • b i
      let Gk : E8 → E8 := fun x ↦ G1 x - G2 x
      have hdk_pde : ∀ φ : 𝓓(V, ℝ),
          PDE.energyFormH1 a 0 0 dk (W1p.ofTestFunctionₗ volume V 2 φ) =
            ∫ x in (V : Set E8), ⟪Gk x, ∇ (φ : E8 → ℝ) x⟫_ℝ := by
        intro φ
        rw [PDE.energyFormH1_ofTestFunctionₗ_eq_neg_sub_of_hasWeakLineDerivOn
          (fun i j ↦ (ha_cd1 i j).mono hVO) hdk_line φ]
        have hwV_test (ψ : 𝓓(V, ℝ)) :
            PDE.energyFormH1 a 0 0 (W1p.restrictL hVO w) (W1p.ofTestFunctionₗ volume V 2 ψ) =
              ∫ x in (V : Set E8), ⟪F x, ∇ (ψ : E8 → ℝ) x⟫_ℝ := by
          rw [energyFormH1_restrictL_ofTestFunctionₗ hVO, hw (extendTestFun hVO ψ),
            setIntegral_inner_gradient_extendTestFun hVO]
        rw [hwV_test (∂_{b k} φ),
          neg_setIntegral_inner_gradient_lineDerivOp_eq (fun i ↦ (hF_cd1 i).mono hVO) (b k) φ,
          PDE.energyFormH1_zero_zero_eq_setIntegral]
        have h2 : ∫ x in (V : Set E8), PDE.matrixBilinearForm
            (Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ a y i j) x (b k))
            (W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ) x)
            (W1p.gradient (W1p.restrictL hVO w) x) =
            ∫ x in (V : Set E8), ⟪G2 x, ∇ (φ : E8 → ℝ) x⟫_ℝ := by
          refine integral_congr_ae ?_
          filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ,
            W1p.gradient_restrictL_ae hVO w,
            ae_restrict_of_ae_restrict_of_subset hVO hgrad_w_ae] with x h1 h2 h3
          rw [W1p.gradient_ofTestFunctionₗ, h1, h2, h3, PDE.matrixBilinearForm_apply]
          dsimp only [G2]
          rw [sum_inner, dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_left, real_inner_comm,
            show ⟪∇ (φ : E8 → ℝ) x, b i⟫_ℝ = (∇ (φ : E8 → ℝ) x) i from
              inner_basisFun_eq_apply _ _,
            Matrix.mulVec, dotProduct, mul_comm]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.of_apply, ← inner_basisFun_eq_apply (∇ g x) j, inner_gradient_left]
        rw [h2, ← integral_sub]
        · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
          dsimp only [Gk, G1]
          rw [inner_sub_left]
        · have hcont1 : ContinuousOn (fun x ↦ ⟪G1 x, ∇ (φ : E8 → ℝ) x⟫_ℝ)
              (closure (V : Set E8)) := by
            refine ContinuousOn.inner ?_
              (contDiff_gradient_testFunction φ).continuous.continuousOn
            refine continuousOn_finsetSum _ fun i _ ↦ ?_
            exact ((((hF_cd1 i).continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply
              continuousOn_const).mono (hVclW.trans (subset_closure.trans hWclO))).smul
              continuousOn_const
          exact (hcont1.integrableOn_compact hVcpt).mono_set subset_closure
        · have hcont2 : ContinuousOn (fun x ↦ ⟪G2 x, ∇ (φ : E8 → ℝ) x⟫_ℝ)
              (closure (V : Set E8)) := by
            have hG2_cont : ContinuousOn G2 (closure (V : Set E8)) := by
              refine continuousOn_finsetSum _ fun i _ ↦ ?_
              have hsum_c : ContinuousOn
                  (fun x ↦ ∑ j : Fin 8,
                    fderiv ℝ (fun y ↦ a y i j) x (b k) * fderiv ℝ g x (b j))
                  (closure (V : Set E8)) := by
                refine continuousOn_finsetSum _ fun j _ ↦ ?_
                have hda_c : ContinuousOn (fun x ↦ fderiv ℝ (fun y ↦ a y i j) x (b k))
                    (closure (V : Set E8)) :=
                  (((ha_cd1 i j).continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply
                    continuousOn_const).mono (hVclW.trans (subset_closure.trans hWclO))
                have hdg_c : ContinuousOn (fun x ↦ fderiv ℝ g x (b j)) (closure (V : Set E8)) :=
                  ((hg_cd1.continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply
                    continuousOn_const).mono (hVclW.trans (subset_closure.trans hWclO))
                exact hda_c.mul hdg_c
              exact hsum_c.smul continuousOn_const
            exact hG2_cont.inner (contDiff_gradient_testFunction φ).continuous.continuousOn
          exact (hcont2.integrableOn_compact hVcpt).mono_set subset_closure
      -- Show every coordinate of `Gk` is `IsLocallyC α m` on `V`, then invoke IH.
      have hGk_m (i : Fin 8) : IsLocallyC α m (fun x ↦ Gk x i) V := by
        have hcoord : EqOn (fun x ↦ Gk x i)
            (fun x ↦ fderiv ℝ (fun y ↦ F y i) x (b k) -
              ∑ j : Fin 8, fderiv ℝ (fun y ↦ a y i j) x (b k) * fderiv ℝ g x (b j)) V := by
          intro x _
          dsimp only [Gk, G1, G2]
          rw [PiLp.sub_apply]
          congr 1
          · rw [← inner_basisFun_eq_apply (∑ l : Fin 8, fderiv ℝ (fun y ↦ F y l) x (b k) • b l) i,
              sum_inner, Finset.sum_eq_single i]
            · rw [real_inner_smul_left, inner_basisFun_eq_apply]
              simp [b, EuclideanSpace.basisFun_apply]
            · intro l _ hli
              rw [real_inner_smul_left, inner_basisFun_eq_apply]
              simp [b, EuclideanSpace.basisFun_apply, hli]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · rw [← inner_basisFun_eq_apply (∑ l : Fin 8,
                (∑ j : Fin 8, fderiv ℝ (fun y ↦ a y l j) x (b k) * fderiv ℝ g x (b j)) • b l) i,
              sum_inner, Finset.sum_eq_single i]
            · rw [real_inner_smul_left, inner_basisFun_eq_apply]
              simp [b, EuclideanSpace.basisFun_apply]
            · intro l _ hli
              rw [real_inner_smul_left, inner_basisFun_eq_apply]
              simp [b, EuclideanSpace.basisFun_apply, hli]
            · intro hi; exact absurd (Finset.mem_univ i) hi
        have h1 : IsLocallyC α m (fun x ↦ fderiv ℝ (fun y ↦ F y i) x (b k)) V :=
          isLocallyC_mono_open ((hF_loc i).2 k) hVO V.isOpen
        have h2 : IsLocallyC α m
            (fun x ↦ ∑ j : Fin 8, fderiv ℝ (fun y ↦ a y i j) x (b k) * fderiv ℝ g x (b j)) V :=
          isLocallyC_sum Finset.univ V.isOpen fun j _ ↦
            isLocallyC_mul hα_le1 V.isOpen
              (isLocallyC_mono_open ((ha_loc i j).2 k) hVO V.isOpen)
              (isLocallyC_mono_open (hg_m1.2 j) hVO V.isOpen)
        exact isLocallyC_congr (isLocallyC_sub V.isOpen h1 h2) V.isOpen hcoord.symm
      obtain ⟨gdk, hgdk_m1, hdk_ae⟩ :=
        elliptic_bootstrap_isLocallyC hα hα1 m (ha_ell.mono_set hVO)
          (fun i j ↦ isLocallyC_mono_open (ha_m i j) hVO V.isOpen) hGk_m hdk_pde
      -- Identify `gdk` with `fderiv ℝ g · (b k)` everywhere on `V`.
      have heq_ae : gdk =ᵐ[volume.restrict (V : Set E8)] fun x ↦ fderiv ℝ g x (b k) := by
        have hline_g : HasWeakLineDerivOn volume V g (fun x ↦ fderiv ℝ g x (b k)) (b k) :=
          (hasWeakFDerivOn_of_differentiableOn
            (((hg_cd1.continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).mono hVO
              ).locallyIntegrableOn V.isOpen.measurableSet)
            fun x hx ↦ (hg_cd1.differentiableOn one_ne_zero).differentiableAt
              (Omega.isOpen.mem_nhds (hVO hx))).hasWeakLineDerivOn (b k)
        have hval_eq : (W1p.value (W1p.restrictL hVO w) : E8 → ℝ) =ᵐ[volume.restrict (V : Set E8)]
            g := by
          filter_upwards [W1p.value_restrictL_ae hVO w,
            ae_restrict_of_ae_restrict_of_subset hVO hwg] with x h1 h2
          rw [h1, h2]
        have hdk_eq := (hdk_line.congr_ae hval_eq).ae_eq hline_g
        exact hdk_ae.symm.trans hdk_eq
      have heqOn : EqOn gdk (fun x ↦ fderiv ℝ g x (b k)) V :=
        Measure.eqOn_open_of_ae_eq heq_ae V.isOpen hgdk_m1.1.continuousOn
          (((hg_cd1.continuousOn_fderiv_of_isOpen Omega.isOpen le_rfl).clm_apply
            continuousOn_const).mono hVO)
      exact ⟨V, V.isOpen, mem_ball_self (half_pos hr), hVO,
        isLocallyC_congr hgdk_m1 V.isOpen heqOn⟩

end EllipticBootstrap

/-! ### Part 4: Full `C^∞` smoothness for truncated area weak solutions and minimal graphs -/

section MinimalGraphSmooth

private theorem exists_contDiffOn_infty_on_half_ball {M : ℝ} {x₀ : E8} {r : ℝ} (hr : 0 < r)
    {u : W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2} (hu : IsTruncAreaWeakSol M u) :
    ∃ g : E8 → ℝ, ContDiffOn ℝ ∞ g (ball x₀ (r / 2)) ∧
      (W1p.value u : E8 → ℝ) =ᵐ[volume.restrict (ball x₀ (r / 2))] g := by
  let Omega : Opens E8 := ⟨ball x₀ r, isOpen_ball⟩
  let B₁ : Opens E8 := ⟨ball x₀ (3 * r / 4), isOpen_ball⟩
  let B₂ : Opens E8 := ⟨ball x₀ (r / 2), isOpen_ball⟩
  have hB1O : B₁ ≤ Omega := ball_subset_ball (by linarith)
  have hB2B1 : B₂ ≤ B₁ := ball_subset_ball (by linarith)
  have hB2O : B₂ ≤ Omega := hB2B1.trans hB1O
  let b := EuclideanSpace.basisFun (Fin 8) ℝ
  open PaperLib.Geometry.MeanCurvatureBernstein in
  obtain ⟨α, _, K_hess, hα_pos, hα_lt1, _, hball⟩ :=
    exists_contDiffOn_two_holder_on_ball_of_isTruncAreaWeakSol (n := 7) M r ‖W1p.gradient u‖ hr
      (norm_nonneg _)
  obtain ⟨g, hg_cd2, hug_ae, _, hg_holder⟩ := hball x₀ u hu le_rfl
  obtain ⟨_, _, hH2⟩ :=
    PaperLib.Geometry.MeanCurvatureBernstein.exists_partial_w1p_and_linearized_pde_on_ball (n := 8)
  choose w hw_val hw_line _ hw_pde using fun k : Fin 8 ↦
    hH2 M x₀ (by positivity : 0 < 3 * r / 4) (by linarith : 3 * r / 4 < r) u hu k
  -- Verify `∇ u =ᵐ ∇ g` on `B₂`.
  have hgrad_ug : (W1p.gradient u : E8 → E8) =ᵐ[volume.restrict (B₂ : Set E8)] ∇ g := by
    have hweak_g : HasWeakFDerivOn volume B₂ g (fun x ↦ innerSL ℝ (∇ g x)) := by
      have h1 : HasWeakFDerivOn volume B₂ g (fderiv ℝ g) :=
        hasWeakFDerivOn_of_differentiableOn
          ((hg_cd2.continuousOn_fderiv_of_isOpen B₂.isOpen (by norm_num)).locallyIntegrableOn
            B₂.isOpen.measurableSet)
          fun x hx ↦ (hg_cd2.differentiableOn (by norm_num)).differentiableAt
            (B₂.isOpen.mem_nhds hx)
      refine h1.congr_ae_deriv (Eventually.of_forall fun x ↦ ?_)
      ext v; simp [inner_gradient_left]
    have hfd_ae := ((W1p.hasWeakFDerivOn u).mono hB2O).ae_eq (hweak_g.congr_ae hug_ae.symm)
    filter_upwards [hfd_ae] with x hx
    ext j
    rw [← inner_basisFun_eq_apply (W1p.gradient u x) j, ← inner_basisFun_eq_apply (∇ g x) j,
      ← innerSL_apply_apply, ← innerSL_apply_apply, hx]
  -- Base case: `g` is `IsLocallyC α 2` on `B₂`.
  have hg_base : IsLocallyC α 2 g B₂ := by
    have hfd1 (k : Fin 8) : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ g x (b k)) B₂ := by
      have h0 : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ g x (b k)) (B₂ : Set E8) :=
        (hg_cd2.fderiv_of_isOpen B₂.isOpen (m := 1) (by norm_num)).clm_apply contDiffOn_const
      convert h0
    refine ⟨hg_cd2.of_le (by norm_num), fun k ↦ ⟨hfd1 k, fun j ↦ ⟨?_, fun x hx ↦ ?_⟩⟩⟩
    · exact ((hfd1 k).continuousOn_fderiv_of_isOpen B₂.isOpen le_rfl).clm_apply continuousOn_const
    · obtain ⟨ρ, hρ, hρB⟩ := Metric.isOpen_iff.1 B₂.isOpen x hx
      refine ⟨ρ, hρ, hρB, K_hess, HolderOnWith.of_dist_le fun y hy z hz ↦ ?_⟩
      have hfd_apply (p : E8) (hp : p ∈ (B₂ : Set E8)) :
          fderiv ℝ (fun q ↦ fderiv ℝ g q (b k)) p (b j) = fderiv ℝ (fderiv ℝ g) p (b j) (b k) := by
        have hdf : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) p) p :=
          ((hg_cd2.fderiv_of_isOpen B₂.isOpen (m := 1) (by norm_num)).differentiableOn
            one_ne_zero).differentiableAt (B₂.isOpen.mem_nhds hp) |>.hasFDerivAt
        have hcomp : HasFDerivAt (fun q ↦ fderiv ℝ g q (b k))
            ((ContinuousLinearMap.apply ℝ ℝ (b k)).comp (fderiv ℝ (fderiv ℝ g) p)) p :=
          (ContinuousLinearMap.apply ℝ ℝ (b k)).hasFDerivAt.comp p hdf
        rw [hcomp.fderiv]
        rfl
      rw [hfd_apply y (hρB hy), hfd_apply z (hρB hz), Real.dist_eq, ← sub_apply, ← sub_apply]
      have hbk : ‖b k‖ = 1 := b.orthonormal.1 k
      have hbj : ‖b j‖ = 1 := b.orthonormal.1 j
      calc ‖(fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) z) (b j) (b k)‖
          ≤ ‖(fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) z) (b j)‖ * ‖b k‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ g) z‖ * ‖b j‖) * ‖b k‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ = dist (fderiv ℝ (fderiv ℝ g) y) (fderiv ℝ (fderiv ℝ g) z) := by
            rw [hbj, hbk, mul_one, mul_one, dist_eq_norm]
        _ ≤ (K_hess : ℝ) * dist y z ^ (α : ℝ) := by
            convert hg_holder.dist_le (hρB hy) (hρB hz)
  -- Each restricted partial derivative `wk2` solves the linearized PDE with `a(x) = H_M(∇ g x)`.
  let a : E8 → Matrix (Fin 8) (Fin 8) ℝ := fun x ↦ truncAreaHessMatrix M (∇ g x)
  have ha_ell : PDE.UniformlyEllipticOn (B₂ : Set E8) a (truncEllipticityConst M) 1 :=
    truncAreaHessMatrix_uniformlyEllipticOn (B₂ : Set E8) M (∇ g)
  have hwk2_pde (k : Fin 8) (φ : 𝓓(B₂, ℝ)) :
      PDE.energyFormH1 a 0 0 (W1p.restrictL hB2B1 (w k)) (W1p.ofTestFunctionₗ volume B₂ 2 φ) =
        ∫ x in (B₂ : Set E8), ⟪(0 : E8), ∇ (φ : E8 → ℝ) x⟫_ℝ := by
    have h0 := hw_pde k ⟨W1p.ofTestFunctionₗ volume B₁ 2 (extendTestFun hB2B1 φ),
      W1p.ofTestFunctionₗ_mem_w1p0Submodule (extendTestFun hB2B1 φ)⟩
    have hrhs : ∫ x in (B₂ : Set E8), ⟪(0 : E8), ∇ (φ : E8 → ℝ) x⟫_ℝ = 0 := by simp
    have hchange : PDE.energyFormH1 a 0 0 (W1p.restrictL hB2B1 (w k))
        (W1p.ofTestFunctionₗ volume B₂ 2 φ) =
        PDE.energyFormH1 (fun x ↦ truncAreaHessMatrix M (W1p.gradient u x)) 0 0
          (W1p.restrictL hB2B1 (w k)) (W1p.ofTestFunctionₗ volume B₂ 2 φ) := by
      rw [PDE.energyFormH1_zero_zero_eq_setIntegral, PDE.energyFormH1_zero_zero_eq_setIntegral]
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ug] with x hx
      simp only [a, hx]
    rw [hrhs, hchange, energyFormH1_restrictL_ofTestFunctionₗ hB2B1, h0]
  -- Induction on `m : ℕ`: `g` is `IsLocallyC α (m + 2)` on `B₂`.
  have hg_all : ∀ m : ℕ, IsLocallyC α (m + 2) g B₂ := by
    intro m
    induction m with
    | zero => exact hg_base
    | succ m ih =>
        have hgrad_m1 : ∀ j : Fin 8, IsLocallyC α (m + 1) (fun x ↦ fderiv ℝ g x (b j)) B₂ :=
          fun j ↦ ih.2 j
        have ha_m1 : ∀ i j : Fin 8, IsLocallyC α (m + 1) (fun x ↦ a x i j) B₂ := by
          intro i j
          have hcomp := isLocallyC_comp_contDiff hα_lt1.le B₂.isOpen
            (truncAreaHessMatrix_entry_contDiff M i j) hgrad_m1
          refine isLocallyC_congr hcomp B₂.isOpen fun x _ ↦ ?_
          dsimp only [a]
          congr 1
          ext l
          rw [← inner_basisFun_eq_apply (∑ r : Fin 8, fderiv ℝ g x (b r) • b r) l, sum_inner,
            Finset.sum_eq_single l]
          · rw [real_inner_smul_left, inner_basisFun_eq_apply, ← inner_basisFun_eq_apply (∇ g x) l,
              inner_gradient_left]
            simp [b, EuclideanSpace.basisFun_apply]
          · intro r _ hrl
            rw [real_inner_smul_left, inner_basisFun_eq_apply]
            simp [b, EuclideanSpace.basisFun_apply, hrl]
          · intro hl; exact absurd (Finset.mem_univ l) hl
        refine ⟨ih.1, fun k ↦ ?_⟩
        obtain ⟨gk, hgk_m2, hwk_ae⟩ :=
          elliptic_bootstrap_isLocallyC hα_pos hα_lt1 (m + 1) ha_ell ha_m1
            (fun _ ↦ isLocallyC_const (m + 1) 0 B₂.isOpen) (hwk2_pde k)
        have heq_ae : gk =ᵐ[volume.restrict (B₂ : Set E8)] fun x ↦ fderiv ℝ g x (b k) := by
          filter_upwards [hwk_ae, W1p.value_restrictL_ae hB2B1 (w k),
            ae_restrict_of_ae_restrict_of_subset hB2B1 (hw_val k), hgrad_ug]
            with x h1 h2 h3 h4
          rw [← h1, h2, h3, h4, inner_gradient_left]
        have heqOn : EqOn gk (fun x ↦ fderiv ℝ g x (b k)) B₂ :=
          Measure.eqOn_open_of_ae_eq heq_ae B₂.isOpen hgk_m2.1.continuousOn
            ((hg_cd2.continuousOn_fderiv_of_isOpen B₂.isOpen (by norm_num)).clm_apply
              continuousOn_const)
        exact isLocallyC_congr hgk_m2 B₂.isOpen heqOn
  refine ⟨g, contDiffOn_infty.2 fun n ↦ ?_, hug_ae⟩
  exact (isLocallyC_contDiffOn B₂.isOpen (hg_all n)).of_le (by norm_cast; omega)

/-- **Full `C^∞` interior regularity for truncated area weak solutions.**
Every weak solution `u ∈ H¹(Ω)` of `-div(truncAreaGrad M (∇ u)) = 0` on an open set `Ω ⊆ ℝ⁸`
agrees almost everywhere on `Ω` with a `C^∞` function `g`. -/
theorem exists_contDiffOn_infty_of_isTruncAreaWeakSol {M : ℝ} {Omega : Opens E8}
    {u : W1p volume Omega 2} (hu : IsTruncAreaWeakSol M u) :
    ∃ g : E8 → ℝ,
      ContDiffOn ℝ ∞ g Omega ∧
      (W1p.value u : E8 → ℝ) =ᵐ[volume.restrict (Omega : Set E8)] g := by
  refine exists_contDiffOn_ae_eq_of_locally fun x₀ hx₀ ↦ ?_
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  let B : Opens E8 := ⟨ball x₀ r, isOpen_ball⟩
  have hBO : B ≤ Omega := hrO
  obtain ⟨g, hg_inf, hugB⟩ := exists_contDiffOn_infty_on_half_ball hr (hu.restrictL hBO)
  have hB2B : ball x₀ (r / 2) ⊆ (B : Set E8) := ball_subset_ball (by linarith)
  have hug : (W1p.value u : E8 → ℝ) =ᵐ[volume.restrict (ball x₀ (r / 2))] g := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hB2B (W1p.value_restrictL_ae hBO u),
      hugB] with x h1 h2
    rw [← h1, h2]
  exact ⟨ball x₀ (r / 2), ball_mem_nhds x₀ (half_pos hr), g, hg_inf, hug⟩

/-- **Full `C^∞` interior regularity for classical `C²` minimal graphs on open sets.**
Every `C²` solution of `graphMeanCurvature u = 0` on an open set `Ω ⊆ ℝ⁸` is `C^∞` on `Ω`. -/
theorem contDiffOn_infty_of_graphMeanCurvature_eq_zero {Omega : Opens E8} {u : E8 → ℝ}
    (hu : ContDiffOn ℝ 2 u Omega)
    (hH : ∀ x ∈ (Omega : Set E8), graphMeanCurvature u x = 0) :
    ContDiffOn ℝ ∞ u Omega := by
  refine contDiffOn_of_locally_contDiffOn fun x₀ hx₀ ↦ ?_
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 Omega.isOpen x₀ hx₀
  let V : Opens E8 := ⟨ball x₀ (r / 2), isOpen_ball⟩
  have hVcl : closure (V : Set E8) ⊆ (Omega : Set E8) :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball (half_lt_self hr)).trans hrO)
  have hVcpt : IsCompact (closure (V : Set E8)) :=
    (isCompact_closedBall x₀ (r / 2)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  let W : Opens E8 := ⟨ball x₀ (3 * r / 4), isOpen_ball⟩
  have hWcl : closure (W : Set E8) ⊆ (Omega : Set E8) :=
    closure_ball_subset_closedBall.trans ((closedBall_subset_ball (by linarith)).trans hrO)
  have hWcpt : IsCompact (closure (W : Set E8)) :=
    (isCompact_closedBall x₀ (3 * r / 4)).of_isClosed_subset isClosed_closure
      closure_ball_subset_closedBall
  have hgrad_contW : ContinuousOn (∇ u) (closure (W : Set E8)) :=
    ((toDual ℝ E8).symm.continuous.comp_continuousOn
      (hu.continuousOn_fderiv_of_isOpen Omega.isOpen (by norm_num))).mono hWcl
  obtain ⟨MW, hMW⟩ := hWcpt.exists_bound_of_continuousOn hgrad_contW
  have hVclW : closure (V : Set E8) ⊆ (W : Set E8) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hWO : (W : Set E8) ⊆ Omega := subset_closure.trans hWcl
  obtain ⟨uV, huV_val, _, huV_sol⟩ :=
    isTruncAreaWeakSol_of_graphMeanCurvature_eq_zero (M := MW) (Omega := W) (V := V)
      (hu.mono hWO) (fun x hx ↦ hH x (hWO hx))
      (fun x hx ↦ hMW x (subset_closure hx)) hVcpt hVclW
  obtain ⟨g, hg_inf, hgv⟩ := exists_contDiffOn_infty_of_isTruncAreaWeakSol huV_sol
  have hae_ug : u =ᵐ[volume.restrict (V : Set E8)] g := huV_val.symm.trans hgv
  have heqOn : EqOn u g V :=
    Measure.eqOn_open_of_ae_eq hae_ug V.isOpen
      (hu.continuousOn.mono (subset_closure.trans hVcl)) hg_inf.continuousOn
  exact ⟨V, V.isOpen, mem_ball_self (half_pos hr),
    (hg_inf.congr heqOn).mono inter_subset_right⟩

/-- **Full `C^∞` regularity for entire `C²` minimal graphs on `ℝ⁸`.** -/
theorem contDiff_infty_of_graphMeanCurvature_eq_zero {u : E8 → ℝ} (hu : ContDiff ℝ 2 u)
    (hH : ∀ x : E8, graphMeanCurvature u x = 0) :
    ContDiff ℝ ∞ u := by
  rw [← contDiffOn_univ]
  exact contDiffOn_infty_of_graphMeanCurvature_eq_zero (Omega := ⊤) hu.contDiffOn
    fun x _ ↦ hH x

end MinimalGraphSmooth

end TauCeti
