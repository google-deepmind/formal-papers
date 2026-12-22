/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.BoundaryChart
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.EllipticOperator
public import PaperLib.Analysis.ParabolicEllipticSchauder.HolderCalculus
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Chart pullbacks and ambient `C²` extensions for elliptic Schauder estimates

Helper infrastructure shared by the global `C^{2,α}` and higher-order (`C^{3,α}`/`C^{4,α}`)
Schauder theory on uniformly convex `C⁵` domains:

- **Section 1**: Density extension lemmas (`eqOn_closure_inter_of_eqOn_open`,
  `eqOn_halfBall_of_eqOn_pos`), bounded Lipschitz-to-Hölder transfer
  (`holderOnWith_of_lipschitzOnWith_bounded`), the `C²`-only norm `c2Norm`, continuous ambient
  derivative extensions `u1Fun` / `u2Fun`, `C²`-only Lipschitz bounds on `u` and `Du` (independent
  of `[D²u]_α`), and the ambient principal-part Hölder bound `holderOnWith_principal_sum_ambient`.
- **Section 2**: Second-order chain-rule pullback operator `pullbackHess` with explicit Hölder
  constant `pullbackHessHolderConst` (`holderOnWith_pullbackHess`), pulled-back principal matrix
  `pullbackMatrix`, exact isometry ellipticity preservation at `0`, and uniform chart-side
  `C^{0,α}` coefficient bounds (`exists_pullbackMatrix_bounds`).
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace)
open Filter Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti.PDE

/-! ## Section 1: `C²` extensions and ambient principal-part Hölder bounds -/

section AmbientExtensions

/-- Two functions continuous on `W ∩ closure Ω` (with `W` open) that agree on `W ∩ Ω` agree on
all of `W ∩ closure Ω`. -/
theorem eqOn_closure_inter_of_eqOn_open {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {W Ω : Set X} (hW : IsOpen W) {f g : X → Y}
    (hf : ContinuousOn f (W ∩ closure Ω)) (hg : ContinuousOn g (W ∩ closure Ω))
    (heq : EqOn f g (W ∩ Ω)) : EqOn f g (W ∩ closure Ω) := by
  intro x hx
  have hcl : x ∈ closure (W ∩ Ω) := by
    rw [_root_.mem_closure_iff]
    intro U hU hxU
    obtain ⟨y, hyUW, hyΩ⟩ := _root_.mem_closure_iff.1 hx.2 (U ∩ W) (hU.inter hW) ⟨hxU, hx.1⟩
    exact ⟨y, hyUW.1, hyUW.2, hyΩ⟩
  have hf_t : Tendsto f (𝓝[W ∩ Ω] x) (𝓝 (f x)) :=
    (hf x hx).mono_left (nhdsWithin_mono x (inter_subset_inter_right W subset_closure))
  have hg_t : Tendsto g (𝓝[W ∩ Ω] x) (𝓝 (g x)) :=
    (hg x hx).mono_left (nhdsWithin_mono x (inter_subset_inter_right W subset_closure))
  have hg_t' : Tendsto f (𝓝[W ∩ Ω] x) (𝓝 (g x)) :=
    hg_t.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (heq hy).symm)
  exact tendsto_nhds_unique' (mem_closure_iff_nhdsWithin_neBot.1 hcl) hf_t hg_t'

/-- Two functions continuous on the closed upper half-ball `ball 0 R ∩ {z | 0 ≤ z 0}` that agree on
the open upper half-ball `ball 0 R ∩ {z | 0 < z 0}` agree on the whole half-ball. -/
theorem eqOn_halfBall_of_eqOn_pos {m : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {R : ℝ} {f g : EuclideanSpace ℝ (Fin (m + 1)) → Y}
    (hf : ContinuousOn f (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ {z | 0 ≤ z 0}))
    (hg : ContinuousOn g (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ {z | 0 ≤ z 0}))
    (heq : EqOn f g (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ {z | 0 < z 0})) :
    EqOn f g (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ {z | 0 ≤ z 0}) := by
  intro z hz
  have hz0 : 0 ≤ z 0 := hz.2
  rcases hz0.eq_or_lt with h0 | hpos
  · have hgap : 0 < R - ‖z‖ := sub_pos.2 (by simpa [mem_ball, dist_zero_right] using hz.1)
    let e₀ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 (1 : ℝ)
    let seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun n ↦ z + ((R - ‖z‖) / (2 * ((n : ℝ) + 1))) • e₀
    have hseq_pos :
        ∀ n, seq n ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ {w | 0 < w 0} := fun n ↦ by
      have ht_pos : 0 < (R - ‖z‖) / (2 * ((n : ℝ) + 1)) := by positivity
      have ht_lt : (R - ‖z‖) / (2 * ((n : ℝ) + 1)) < R - ‖z‖ := by
        have hden : (1 : ℝ) < 2 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact div_lt_self hgap hden
      refine ⟨?_, ?_⟩
      · rw [mem_ball, dist_zero_right]
        have h1 : ‖seq n‖ ≤ ‖z‖ + ((R - ‖z‖) / (2 * ((n : ℝ) + 1))) * ‖e₀‖ := by
          calc ‖z + ((R - ‖z‖) / (2 * ((n : ℝ) + 1))) • e₀‖
              ≤ ‖z‖ + ‖((R - ‖z‖) / (2 * ((n : ℝ) + 1))) • e₀‖ := norm_add_le _ _
            _ = ‖z‖ + ((R - ‖z‖) / (2 * ((n : ℝ) + 1))) * ‖e₀‖ := by
                rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
        rw [he₀, mul_one] at h1
        linarith
      · change 0 < (z + ((R - ‖z‖) / (2 * ((n : ℝ) + 1))) • e₀) 0
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀, PiLp.single_apply,
          ↓reduceIte, mul_one, ← h0, zero_add]
        exact ht_pos
    have hseq_tendsto : Tendsto seq atTop (𝓝 z) := by
      have ht0 : Tendsto (fun n : ℕ ↦ (R - ‖z‖) / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h2 := h1.const_mul ((R - ‖z‖) / 2)
        rw [mul_zero] at h2
        refine h2.congr fun n ↦ by rw [mul_one_div, div_div]
      have hsm := ht0.smul_const e₀
      rw [zero_smul] at hsm
      simpa only [add_zero] using tendsto_const_nhds.add hsm
    have hseq_within :
        Tendsto seq atTop (𝓝[ball (0 : EuclideanSpace ℝ (Fin (m + 1))) R ∩ {w | 0 ≤ w 0}] z) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tendsto
        (Eventually.of_forall fun n ↦ by
          have h0 : 0 < (seq n) 0 := (hseq_pos n).2
          exact ⟨(hseq_pos n).1, h0.le⟩)
    have hf_t : Tendsto (f ∘ seq) atTop (𝓝 (f z)) := (hf z hz).tendsto.comp hseq_within
    have hg_t : Tendsto (g ∘ seq) atTop (𝓝 (g z)) := (hg z hz).tendsto.comp hseq_within
    have hfg_eq : f ∘ seq = g ∘ seq := funext fun n ↦ heq (hseq_pos n)
    rw [hfg_eq] at hf_t
    exact tendsto_nhds_unique hf_t hg_t
  · exact heq ⟨hz.1, hpos⟩

/-- Every Lipschitz function on a bounded set `s` is `α`-Hölder on `s` for every `α ≤ 1`,
with explicit constant `L * (diam s) ^ (1 - α)`. -/
theorem holderOnWith_of_lipschitzOnWith_bounded {X Y : Type*} [MetricSpace X]
    [NormedAddCommGroup Y] {s : Set X} (hs_bdd : Bornology.IsBounded s) {α : ℝ≥0} (hα1 : α ≤ 1)
    {L : ℝ≥0} {f : X → Y} (hf : LipschitzOnWith L f s) :
    HolderOnWith (L * (Metric.diam s).toNNReal ^ ((1 : ℝ) - α)) α f s := by
  have hdiam : ∀ x ∈ s, ∀ y ∈ s, edist x y ≤ ((Metric.diam s).toNNReal : ℝ≥0∞) := fun x hx y hy ↦ by
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal
      ((Metric.dist_le_diam_of_mem hs_bdd hx hy).trans (Real.le_coe_toNNReal _))
  simpa only [NNReal.coe_one] using hf.holderOnWith.of_le hdiam hα1

/-- Sum of the `C⁰`, `C¹`, and `C²` sup-norms of `u ∈ DomainCkHolderSpace 2 α U ℝ`
(excluding the `C^{2,α}` seminorm). -/
def c2Norm {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u : DomainCkHolderSpace 2 α U ℝ) : ℝ≥0 :=
  ‖u.iteratedFDeriv 0‖₊ + ‖u.iteratedFDeriv 1‖₊ + ‖u.iteratedFDeriv 2‖₊

@[simp]
theorem c2Norm_coe {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u : DomainCkHolderSpace 2 α U ℝ) :
    (c2Norm u : ℝ) =
      ‖u.iteratedFDeriv 0‖ + ‖u.iteratedFDeriv 1‖ + ‖u.iteratedFDeriv 2‖ := by
  simp [c2Norm]

/-- Continuous ambient extension of `Du` on `closure U` (extended by `0` outside `closure U`). -/
def u1Fun {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u : DomainCkHolderSpace 2 α U ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := by
  classical
  exact if hx : x ∈ closure (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) then
    continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ
      (u.iteratedFDeriv 1 ⟨x, hx⟩)
  else 0

/-- Continuous ambient extension of `D²u` on `closure U` (extended by `0` outside `closure U`). -/
def u2Fun {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u : DomainCkHolderSpace 2 α U ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := by
  classical
  exact if hx : x ∈ closure (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) then
    TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ
      (u.iteratedFDeriv 2 ⟨x, hx⟩)
  else 0

theorem u1Fun_of_mem_closure {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u : DomainCkHolderSpace 2 α U ℝ) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    u1Fun u x = continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ
      (u.iteratedFDeriv 1 ⟨x, hx⟩) := by
  classical
  simp [u1Fun, hx]

theorem u2Fun_of_mem_closure {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u : DomainCkHolderSpace 2 α U ℝ) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    u2Fun u x = TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ
      (u.iteratedFDeriv 2 ⟨x, hx⟩) := by
  classical
  simp [u2Fun, hx]

theorem u1Fun_eq_fderiv {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u : DomainCkHolderSpace 2 α U ℝ) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    u1Fun u x = fderiv ℝ u.toAmbientFun x := by
  rw [u1Fun_of_mem_closure u (subset_closure hx)]
  have h1 : u.iteratedFDeriv 1 ⟨x, subset_closure hx⟩ = iteratedFDeriv ℝ 1 u.toAmbientFun x := by
    simpa only [Fin.val_one] using (u.iteratedFDeriv_toAmbientFun_eq (1 : Fin 3) hx).symm
  rw [h1]
  ext v
  simp only [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
  rfl

theorem u2Fun_eq_fderiv_fderiv {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u : DomainCkHolderSpace 2 α U ℝ) {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    u2Fun u x = fderiv ℝ (fderiv ℝ u.toAmbientFun) x := by
  rw [u2Fun_of_mem_closure u (subset_closure hx)]
  have h2 : u.iteratedFDeriv 2 ⟨x, subset_closure hx⟩ = iteratedFDeriv ℝ 2 u.toAmbientFun x := by
    simpa only [Fin.val_two] using (u.iteratedFDeriv_toAmbientFun_eq (2 : Fin 3) hx).symm
  rw [h2, TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two]

theorem continuousOn_u1Fun {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u : DomainCkHolderSpace 2 α U ℝ) :
    ContinuousOn (u1Fun u) (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have hcont : Continuous fun y : closure (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) ↦
      continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ
        (u.iteratedFDeriv 1 y) :=
    (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).continuous.comp
      (u.iteratedFDeriv 1).continuous
  exact hcont.congr fun y ↦ (u1Fun_of_mem_closure u y.property).symm

theorem continuousOn_u2Fun {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u : DomainCkHolderSpace 2 α U ℝ) :
    ContinuousOn (u2Fun u) (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have hcont : Continuous fun y : closure (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) ↦
      TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ
        (u.iteratedFDeriv 2 y) :=
    (TauCeti.continuousMultilinearCurryFin2 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).continuous.comp
      (u.iteratedFDeriv 2).continuous
  exact hcont.congr fun y ↦ (u2Fun_of_mem_closure u y.property).symm

/-- On `closure U`, `u.toAmbientFun x` coincides with `(u.iteratedFDeriv 0 ⟨x, hx⟩).curry0`. -/
theorem toAmbientFun_eq_curry0 {m k : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))} (u : DomainCkHolderSpace k α U ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    u.toAmbientFun x = (u.iteratedFDeriv 0 ⟨x, hx⟩).curry0 := by
  classical
  have heq : EqOn (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦ u.toAmbientFun z)
      (fun z : EuclideanSpace ℝ (Fin (m + 1)) ↦
        if hz : z ∈ closure (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) then
          (u.iteratedFDeriv 0 ⟨z, hz⟩).curry0
        else 0)
      (univ ∩ closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
    refine eqOn_closure_inter_of_eqOn_open isOpen_univ
      (u.continuousOn_closure.mono inter_subset_right) ?_ fun z hz ↦ ?_
    · refine (continuousOn_iff_continuous_domRestrict.2 ?_).mono inter_subset_right
      have hc : Continuous fun w : closure (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) ↦
          (u.iteratedFDeriv 0 w).curry0 :=
        (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).continuous.comp
          (u.iteratedFDeriv 0).continuous
      exact hc.congr fun w ↦ by simp [w.property]
    · simp only [subset_closure hz.2, ↓reduceDIte]
      have h0 : u.iteratedFDeriv 0 ⟨z, subset_closure hz.2⟩ =
          iteratedFDeriv ℝ 0 u.toAmbientFun z := by
        simpa only [Fin.val_zero] using
          (u.iteratedFDeriv_toAmbientFun_eq (0 : Fin (k + 1)) hz.2).symm
      rw [h0]
      simp [ContinuousMultilinearMap.curry0_apply]
  have hx' := heq ⟨mem_univ x, hx⟩
  simpa only [hx, ↓reduceDIte] using hx'

theorem abs_toAmbientFun_le_c2Norm {m : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))} (u : DomainCkHolderSpace 2 α U ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    |u.toAmbientFun x| ≤ (c2Norm u : ℝ) := by
  have h0_eq : ‖u.toAmbientFun x‖ = ‖u.iteratedFDeriv 0 ⟨x, hx⟩‖ := by
    have hcur : (u.iteratedFDeriv 0 ⟨x, hx⟩).curry0 =
        continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ
          (u.iteratedFDeriv 0 ⟨x, hx⟩) := by
      simp [ContinuousMultilinearMap.curry0_apply, continuousMultilinearCurryFin0_apply]
    rw [toAmbientFun_eq_curry0 u hx, hcur, LinearIsometryEquiv.norm_map]
  rw [← Real.norm_eq_abs, h0_eq]
  have hle : ‖u.iteratedFDeriv 0 ⟨x, hx⟩‖ ≤ ‖u.iteratedFDeriv 0‖ :=
    (u.iteratedFDeriv 0).norm_coe_le_norm _
  dsimp only [c2Norm]
  push_cast
  linarith [norm_nonneg (u.iteratedFDeriv 1), norm_nonneg (u.iteratedFDeriv 2)]

theorem norm_u1Fun_le_c2Norm {m : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))} (u : DomainCkHolderSpace 2 α U ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    ‖u1Fun u x‖ ≤ (c2Norm u : ℝ) := by
  rw [u1Fun_of_mem_closure u hx, LinearIsometryEquiv.norm_map]
  have hle : ‖u.iteratedFDeriv 1 ⟨x, hx⟩‖ ≤ ‖u.iteratedFDeriv 1‖ :=
    (u.iteratedFDeriv 1).norm_coe_le_norm _
  dsimp only [c2Norm]
  push_cast
  linarith [norm_nonneg (u.iteratedFDeriv 0), norm_nonneg (u.iteratedFDeriv 2)]

theorem norm_u2Fun_le_c2Norm {m : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))} (u : DomainCkHolderSpace 2 α U ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))}
    (hx : x ∈ closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    ‖u2Fun u x‖ ≤ (c2Norm u : ℝ) := by
  rw [u2Fun_of_mem_closure u hx, LinearIsometryEquiv.norm_map]
  have hle : ‖u.iteratedFDeriv 2 ⟨x, hx⟩‖ ≤ ‖u.iteratedFDeriv 2‖ :=
    (u.iteratedFDeriv 2).norm_coe_le_norm _
  dsimp only [c2Norm]
  push_cast
  linarith [norm_nonneg (u.iteratedFDeriv 0), norm_nonneg (u.iteratedFDeriv 1)]

private theorem lipschitzOnWith_closure_of_open {m : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))} {L : ℝ≥0}
    {f : EuclideanSpace ℝ (Fin (m + 1)) → Y}
    (hf_cont : ContinuousOn f (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hf_lip : LipschitzOnWith L f (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :
    LipschitzOnWith L f (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  obtain ⟨sx, hsx_mem, hsx_lim⟩ := mem_closure_iff_seq_limit.1 hx
  obtain ⟨sy, hsy_mem, hsy_lim⟩ := mem_closure_iff_seq_limit.1 hy
  have hfx : Tendsto (f ∘ sx) atTop (𝓝 (f x)) :=
    (hf_cont x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsx_lim
      (Eventually.of_forall fun n ↦ subset_closure (hsx_mem n)))
  have hfy : Tendsto (f ∘ sy) atTop (𝓝 (f y)) :=
    (hf_cont y hy).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsy_lim
      (Eventually.of_forall fun n ↦ subset_closure (hsy_mem n)))
  have hlim_l : Tendsto (fun n ↦ dist (f (sx n)) (f (sy n))) atTop (𝓝 (dist (f x) (f y))) :=
    hfx.dist hfy
  have hlim_r : Tendsto (fun n ↦ (L : ℝ) * dist (sx n) (sy n)) atTop (𝓝 ((L : ℝ) * dist x y)) :=
    (hsx_lim.dist hsy_lim).const_mul (L : ℝ)
  exact le_of_tendsto_of_tendsto hlim_l hlim_r
    (Eventually.of_forall fun n ↦ hf_lip.dist_le_mul (sx n) (hsx_mem n) (sy n) (hsy_mem n))

/-- On a convex open set `U`, `u.toAmbientFun` is Lipschitz on `closure U` with constant
`c2Norm u` (independent of the `C^{2,α}` seminorm). -/
theorem lipschitzOnWith_toAmbientFun_c2Norm {m : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_conv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (u : DomainCkHolderSpace 2 α U ℝ) :
    LipschitzOnWith (c2Norm u) u.toAmbientFun
      (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
  refine lipschitzOnWith_closure_of_open u.continuousOn_closure ?_
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have h := hU_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := u.toAmbientFun) (f' := fderiv ℝ u.toAmbientFun) (C := (c2Norm u : ℝ))
    (fun z hz ↦ ((u.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero z hz
      |>.differentiableAt (U.isOpen.mem_nhds hz)).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ by
      rw [← u1Fun_eq_fderiv u hz]
      exact norm_u1Fun_le_c2Norm u (subset_closure hz))
    hy hx
  simpa only [dist_eq_norm] using h

/-- On a convex open set `U`, `u1Fun u` is Lipschitz on `closure U` with constant `c2Norm u`
(independent of the `C^{2,α}` seminorm). -/
theorem lipschitzOnWith_u1Fun_c2Norm {m : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_conv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (u : DomainCkHolderSpace 2 α U ℝ) :
    LipschitzOnWith (c2Norm u) (u1Fun u)
      (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
  refine lipschitzOnWith_closure_of_open (continuousOn_u1Fun u) ?_
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [u1Fun_eq_fderiv u hx, u1Fun_eq_fderiv u hy]
  have hf' : ContDiffOn ℝ 1 (fderiv ℝ u.toAmbientFun)
      (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
    u.contDiffOn.fderiv_of_isOpen U.isOpen (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have h := hU_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fderiv ℝ u.toAmbientFun) (f' := fderiv ℝ (fderiv ℝ u.toAmbientFun)) (C := (c2Norm u : ℝ))
    (fun z hz ↦ ((hf'.differentiableOn one_ne_zero z hz).differentiableAt
      (U.isOpen.mem_nhds hz)).hasFDerivAt.hasFDerivWithinAt)
    (fun z hz ↦ by
      rw [← u2Fun_eq_fderiv_fderiv u hz]
      exact norm_u2Fun_le_c2Norm u (subset_closure hz))
    hy hx
  simpa only [dist_eq_norm] using h

theorem holderOnWith_u2Fun {m : ℕ} {α : ℝ≥0} {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (u : DomainCkHolderSpace 2 α U ℝ) :
    HolderOnWith (nnHolderNorm α (u.iteratedFDerivHolder :
      closure (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) → _)) α (u2Fun u)
      (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [u2Fun_of_mem_closure u hx, u2Fun_of_mem_closure u hy, LinearIsometryEquiv.dist_map]
  have hfx : u.iteratedFDeriv 2 ⟨x, hx⟩ = u.iteratedFDerivHolder ⟨x, hx⟩ := by
    change u.iteratedFDeriv (Fin.last 2) _ = _
    rw [← u.toBoundedContinuousFunction_iteratedFDerivHolder,
      HolderSpace.toBoundedContinuousFunction_apply]
  have hfy : u.iteratedFDeriv 2 ⟨y, hy⟩ = u.iteratedFDerivHolder ⟨y, hy⟩ := by
    change u.iteratedFDeriv (Fin.last 2) _ = _
    rw [← u.toBoundedContinuousFunction_iteratedFDerivHolder,
      HolderSpace.toBoundedContinuousFunction_apply]
  rw [hfx, hfy]
  simpa only [Subtype.dist_eq] using
    u.iteratedFDerivHolder.holderWith.dist_le ⟨x, hx⟩ ⟨y, hy⟩

/-- The principal second-order sum `∑ i j, E.a x i j • u2Fun u x e_i e_j` is `α`-Hölder on
`closure U` with constant `K_amb * (‖nonDivOpCLM E u‖₊ + c2Norm u)`, where `K_amb` depends only
on `(U, α, M)` (and NOT on the `C^{2,α}` seminorm of `u`). -/
theorem holderOnWith_principal_sum_ambient {m : ℕ} {α : ℝ≥0}
    {U : Opens (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU_bdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hU_conv : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (hα : 0 < α) (hα1 : α ≤ 1) (M : ℝ≥0) :
    ∃ K_amb : ℝ≥0,
      ∀ (E : EllipticCoeffs m α (U : Set (EuclideanSpace ℝ (Fin (m + 1))))), E.M ≤ M →
        ∀ u : DomainCkHolderSpace 2 α U ℝ,
          HolderOnWith (K_amb * (‖nonDivOpCLM hU_bdd hU_conv hα hα1 E u‖₊ + c2Norm u)) α
            (fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              E.a x i j • u2Fun u x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
            (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
  let D : ℝ≥0 :=
    (Metric.diam (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1)))))).toNNReal ^ ((1 : ℝ) - α)
  let idCLM := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
  let lsmulR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let K_amb : ℝ≥0 := 1 + ‖idCLM‖₊ * (M + M * D) + ‖lsmulR‖₊ * (M * D + M)
  refine ⟨K_amb, fun E hEM u ↦ ?_⟩
  let f := nonDivOpCLM hU_bdd hU_conv hα hα1 E u
  have hf_hol : HolderOnWith ‖f‖₊ α f.toAmbientFun
      (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hcur : ∀ M₀ : ContinuousMultilinearMap ℝ
        (fun _ : Fin 0 ↦ EuclideanSpace ℝ (Fin (m + 1))) ℝ,
        M₀.curry0 = continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ M₀ :=
      fun _ ↦ by
        simp [ContinuousMultilinearMap.curry0_apply, continuousMultilinearCurryFin0_apply]
    rw [toAmbientFun_eq_curry0 f hx, toAmbientFun_eq_curry0 f hy, hcur, hcur, dist_eq_norm,
      ← map_sub, (continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin (m + 1))) ℝ).norm_map,
      ← dist_eq_norm]
    have h0x : f.iteratedFDeriv 0 ⟨x, hx⟩ = f.iteratedFDerivHolder ⟨x, hx⟩ := by
      change f.iteratedFDeriv (Fin.last 0) _ = _
      rw [← f.toBoundedContinuousFunction_iteratedFDerivHolder,
        HolderSpace.toBoundedContinuousFunction_apply]
    have h0y : f.iteratedFDeriv 0 ⟨y, hy⟩ = f.iteratedFDerivHolder ⟨y, hy⟩ := by
      change f.iteratedFDeriv (Fin.last 0) _ = _
      rw [← f.toBoundedContinuousFunction_iteratedFDerivHolder,
        HolderSpace.toBoundedContinuousFunction_apply]
    rw [h0x, h0y]
    have hle := f.iteratedFDerivHolder.holderWith.dist_le ⟨x, hx⟩ ⟨y, hy⟩
    rw [Subtype.dist_eq] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right f.nnHolderNorm_iteratedFDerivHolder_le
      (Real.rpow_nonneg dist_nonneg _))
  have hu0_hol : HolderOnWith (c2Norm u * D) α u.toAmbientFun
      (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    holderOnWith_of_lipschitzOnWith_bounded hU_bdd.closure hα1
      (lipschitzOnWith_toAmbientFun_c2Norm hU_conv u)
  have hu1_hol : HolderOnWith (c2Norm u * D) α (u1Fun u)
      (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
    holderOnWith_of_lipschitzOnWith_bounded hU_bdd.closure hα1
      (lipschitzOnWith_u1Fun_c2Norm hU_conv u)
  have hdrift_hol := idCLM.holderOnWith_comp₂
    hu1_hol (E.b_holder.mono_const hEM)
    (fun x hx ↦ norm_u1Fun_le_c2Norm u hx)
    (fun x hx ↦ (E.b_bound x hx).trans (by exact_mod_cast hEM))
  have hzero_hol := lsmulR.holderOnWith_comp₂
    (E.c_holder.mono_const hEM) hu0_hol
    (fun x hx ↦ by rw [Real.norm_eq_abs]; exact (E.c_bound x hx).trans (by exact_mod_cast hEM))
    (fun x hx ↦ by rw [Real.norm_eq_abs]; exact abs_toAmbientFun_le_c2Norm u hx)
  have hcomb : HolderOnWith
      (‖f‖₊ + ‖idCLM‖₊ * (c2Norm u * M + M * (c2Norm u * D)) +
        ‖lsmulR‖₊ * (M * (c2Norm u * D) + c2Norm u * M)) α
      (fun x ↦ -(f.toAmbientFun x) - u1Fun u x (E.b x) + E.c x * u.toAmbientFun x)
      (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
    have h1 := (holderOnWith_neg hf_hol).sub hdrift_hol
    have h2 := h1.add hzero_hol
    exact holderOnWith_congr h2 fun x _ ↦ by
      simp [idCLM, lsmulR, smul_eq_mul]
  have heq : EqOn
      (fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a x i j • u2Fun u x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (fun x ↦ -(f.toAmbientFun x) - u1Fun u x (E.b x) + E.c x * u.toAmbientFun x)
      (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
    have hLHS_cont : ContinuousOn
        (fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a x i j • u2Fun u x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
      refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
      have hev : ContinuousOn
          (fun x ↦ u2Fun u x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (closure (U : Set (EuclideanSpace ℝ (Fin (m + 1))))) :=
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
          (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
            (EuclideanSpace.single i 1)).continuous).comp_continuousOn (continuousOn_u2Fun u)
      exact (E.continuousOn_a hα i j).smul hev
    have heq' := eqOn_closure_inter_of_eqOn_open isOpen_univ
      (hLHS_cont.mono inter_subset_right)
      ((hcomb.continuousOn hα).mono inter_subset_right)
      fun x hx ↦ by
        have hf_val : f.toAmbientFun x =
            -(∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
                E.a x i j * fderiv ℝ (fderiv ℝ u.toAmbientFun) x
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
              fderiv ℝ u.toAmbientFun x (E.b x) - E.c x * u.toAmbientFun x) := by
          rw [f.toAmbientFun_of_mem (subset_closure hx.2), DomainCkHolderSpace.toFun_eq_coe]
          exact nonDivOpCLM_apply_mem hU_bdd hU_conv hα hα1 E u hx.2
        simp only [hf_val, u1Fun_eq_fderiv u hx.2, u2Fun_eq_fderiv_fderiv u hx.2, smul_eq_mul]
        ring
    intro x hx
    exact heq' ⟨mem_univ x, hx⟩
  refine (holderOnWith_congr hcomb heq).mono_const ?_
  dsimp only [K_amb, f]
  have hdiff :
      (1 + ‖idCLM‖₊ * (M + M * D) + ‖lsmulR‖₊ * (M * D + M)) *
        (‖nonDivOpCLM hU_bdd hU_conv hα hα1 E u‖₊ + c2Norm u) =
      (‖nonDivOpCLM hU_bdd hU_conv hα hα1 E u‖₊ +
        ‖idCLM‖₊ * (c2Norm u * M + M * (c2Norm u * D)) +
        ‖lsmulR‖₊ * (M * (c2Norm u * D) + c2Norm u * M)) +
      (c2Norm u +
        (‖idCLM‖₊ * (M + M * D) + ‖lsmulR‖₊ * (M * D + M)) *
          ‖nonDivOpCLM hU_bdd hU_conv hα hα1 E u‖₊) := by ring
  rw [hdiff]
  exact le_self_add

end AmbientExtensions

/-! ## Section 2: Bilinear Hessian pullback and pulled-back principal matrix -/

section ChartPullback

/-- Second-order chain-rule pullback operator on curried first and second derivatives:
`pullbackHess m g₁ g₂ D₁ D₂ w₁ w₂ = g₁ (D₂ w₁ w₂) + g₂ (D₁ w₁) (D₁ w₂)`. -/
def pullbackHess (m : ℕ)
    (g₁ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (g₂ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (D₁ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (D₂ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ :=
  let E := EuclideanSpace ℝ (Fin (m + 1))
  ((ContinuousLinearMap.compL ℝ E E ℝ) g₁).comp D₂ +
  ((ContinuousLinearMap.compL ℝ E E ℝ).flip D₁).comp (g₂.comp D₁)

@[simp]
theorem pullbackHess_apply {m : ℕ}
    (g₁ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (g₂ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (D₁ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (D₂ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (w₁ w₂ : EuclideanSpace ℝ (Fin (m + 1))) :
    pullbackHess m g₁ g₂ D₁ D₂ w₁ w₂ = g₁ (D₂ w₁ w₂) + g₂ (D₁ w₁) (D₁ w₂) := by
  simp [pullbackHess]

/-- Explicit Hölder multiplier for `pullbackHess` depending only on the chart derivative bounds
`(KD₁, MD₁, KD₂, MD₂)`. -/
def pullbackHessHolderConst (m : ℕ) (KD₁ MD₁ KD₂ MD₂ : ℝ≥0) : ℝ≥0 :=
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let compB := ContinuousLinearMap.compL ℝ E E ℝ
  let compA := ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] ℝ)
  let compH := ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)
  let compC := ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)
  ‖compA‖₊ * (‖compB‖₊ * KD₂ + MD₂ * ‖compB‖₊) +
  ‖compC‖₊ * (‖compB.flip‖₊ * MD₁ * (‖compH‖₊ * (KD₁ + MD₁)) + MD₁ * (‖compB.flip‖₊ * KD₁))

theorem fderiv_fderiv_comp_eq_pullbackHess {m : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU : IsOpen U) (hV : IsOpen V)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {F : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hg : ContDiffOn ℝ 2 g V) (hF : ContDiffOn ℝ 2 F U) (hmaps : MapsTo F U V)
    {z : EuclideanSpace ℝ (Fin (m + 1))} (hz : z ∈ U) :
    fderiv ℝ (fderiv ℝ (g ∘ F)) z =
      pullbackHess m (fderiv ℝ g (F z)) (fderiv ℝ (fderiv ℝ g) (F z))
        (fderiv ℝ F z) (fderiv ℝ (fderiv ℝ F) z) := by
  have hev : fderiv ℝ (g ∘ F) =ᶠ[𝓝 z] fun y ↦ (fderiv ℝ g (F y)).comp (fderiv ℝ F y) := by
    refine Filter.eventually_of_mem (hU.mem_nhds hz) fun y hy ↦ ?_
    have hgd := ((hg.of_le (by norm_num)).differentiableOn one_ne_zero (F y)
      (hmaps hy)).differentiableAt (hV.mem_nhds (hmaps hy))
    have hFd := ((hF.of_le (by norm_num)).differentiableOn one_ne_zero y hy).differentiableAt
      (hU.mem_nhds hy)
    exact (hgd.hasFDerivAt.comp y hFd.hasFDerivAt).fderiv
  have hgd2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (F z)) (F z) :=
    (((hg.fderiv_of_isOpen hV (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
      one_ne_zero (F z) (hmaps hz)).differentiableAt (hV.mem_nhds (hmaps hz))).hasFDerivAt
  have hFd : HasFDerivAt F (fderiv ℝ F z) z :=
    (((hF.of_le (by norm_num)).differentiableOn one_ne_zero z hz).differentiableAt
      (hU.mem_nhds hz)).hasFDerivAt
  have hFd2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) z) z :=
    (((hF.fderiv_of_isOpen hU (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn
      one_ne_zero z hz).differentiableAt (hU.mem_nhds hz)).hasFDerivAt
  rw [hev.fderiv_eq]
  exact ((hgd2.comp z hFd).clm_comp hFd2).fderiv

theorem continuousOn_pullbackHess {m : ℕ} {s : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {g₁ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    {g₂ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    {D₁ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
    {D₂ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
    (hg₁ : ContinuousOn g₁ s) (hg₂ : ContinuousOn g₂ s)
    (hD₁ : ContinuousOn D₁ s) (hD₂ : ContinuousOn D₂ s) :
    ContinuousOn (fun z ↦ pullbackHess m (g₁ z) (g₂ z) (D₁ z) (D₂ z)) s := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let compB := ContinuousLinearMap.compL ℝ E E ℝ
  have h1 : ContinuousOn (fun z ↦ (compB (g₁ z)).comp (D₂ z)) s :=
    (compB.continuous.comp_continuousOn hg₁).clm_comp hD₂
  have h2 : ContinuousOn (fun z ↦ (compB.flip (D₁ z)).comp ((g₂ z).comp (D₁ z))) s :=
    (compB.flip.continuous.comp_continuousOn hD₁).clm_comp (hg₂.clm_comp hD₁)
  exact h1.add h2

theorem norm_pullbackHess_le {m : ℕ}
    (g₁ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (g₂ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)
    (D₁ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (D₂ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    ‖pullbackHess m g₁ g₂ D₁ D₂‖ ≤ ‖g₁‖ * ‖D₂‖ + ‖g₂‖ * ‖D₁‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₁ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w₂ ↦ ?_
  rw [pullbackHess_apply, Real.norm_eq_abs]
  have h1 : |g₁ (D₂ w₁ w₂)| ≤ ‖g₁‖ * ‖D₂‖ * ‖w₁‖ * ‖w₂‖ := by
    calc |g₁ (D₂ w₁ w₂)|
        ≤ ‖g₁‖ * ‖D₂ w₁ w₂‖ := by simpa only [Real.norm_eq_abs] using g₁.le_opNorm _
      _ ≤ ‖g₁‖ * (‖D₂ w₁‖ * ‖w₂‖) :=
          mul_le_mul_of_nonneg_left ((D₂ w₁).le_opNorm w₂) (norm_nonneg _)
      _ ≤ ‖g₁‖ * ((‖D₂‖ * ‖w₁‖) * ‖w₂‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (D₂.le_opNorm w₁) (norm_nonneg _)) (norm_nonneg _)
      _ = ‖g₁‖ * ‖D₂‖ * ‖w₁‖ * ‖w₂‖ := by ring
  have h2 : |g₂ (D₁ w₁) (D₁ w₂)| ≤ ‖g₂‖ * ‖D₁‖ ^ 2 * ‖w₁‖ * ‖w₂‖ := by
    calc |g₂ (D₁ w₁) (D₁ w₂)|
        ≤ ‖g₂ (D₁ w₁)‖ * ‖D₁ w₂‖ := by
          simpa only [Real.norm_eq_abs] using (g₂ (D₁ w₁)).le_opNorm _
      _ ≤ (‖g₂‖ * ‖D₁ w₁‖) * (‖D₁‖ * ‖w₂‖) :=
          mul_le_mul (g₂.le_opNorm _) (D₁.le_opNorm _) (norm_nonneg _) (by positivity)
      _ ≤ (‖g₂‖ * (‖D₁‖ * ‖w₁‖)) * (‖D₁‖ * ‖w₂‖) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (D₁.le_opNorm w₁) (norm_nonneg _)) (by positivity)
      _ = ‖g₂‖ * ‖D₁‖ ^ 2 * ‖w₁‖ * ‖w₂‖ := by ring
  calc |g₁ (D₂ w₁ w₂) + g₂ (D₁ w₁) (D₁ w₂)|
      ≤ |g₁ (D₂ w₁ w₂)| + |g₂ (D₁ w₁) (D₁ w₂)| := abs_add_le _ _
    _ ≤ (‖g₁‖ * ‖D₂‖ + ‖g₂‖ * ‖D₁‖ ^ 2) * ‖w₁‖ * ‖w₂‖ := by linarith

theorem holderOnWith_pullbackHess {m : ℕ} {α : ℝ≥0} {s : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {g₁ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    {g₂ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    {D₁ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
    {D₂ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
        EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
    {Kg₁ Mg₁ Kg₂ Mg₂ KD₁ MD₁ KD₂ MD₂ : ℝ≥0}
    (hg₁ : HolderOnWith Kg₁ α g₁ s) (hMg₁ : ∀ z ∈ s, ‖g₁ z‖ ≤ Mg₁)
    (hg₂ : HolderOnWith Kg₂ α g₂ s) (hMg₂ : ∀ z ∈ s, ‖g₂ z‖ ≤ Mg₂)
    (hD₁ : HolderOnWith KD₁ α D₁ s) (hMD₁ : ∀ z ∈ s, ‖D₁ z‖ ≤ MD₁)
    (hD₂ : HolderOnWith KD₂ α D₂ s) (hMD₂ : ∀ z ∈ s, ‖D₂ z‖ ≤ MD₂) :
    HolderOnWith (pullbackHessHolderConst m KD₁ MD₁ KD₂ MD₂ * (Kg₂ + Kg₁ + Mg₂ + Mg₁)) α
      (fun z ↦ pullbackHess m (g₁ z) (g₂ z) (D₁ z) (D₂ z)) s := by
  let E := EuclideanSpace ℝ (Fin (m + 1))
  let compB := ContinuousLinearMap.compL ℝ E E ℝ
  let compA := ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] ℝ)
  let compH := ContinuousLinearMap.compL ℝ E E (E →L[ℝ] ℝ)
  let compC := ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E →L[ℝ] ℝ)
  have hBg₁_hol : HolderOnWith (‖compB‖₊ * Kg₁) α (fun z ↦ compB (g₁ z)) s := by
    have h := compB.lipschitzWith.holderWith.comp_holderOnWith hg₁
    simpa [Function.comp_def, NNReal.coe_one, one_mul] using h
  have hBg₁_bdd : ∀ z ∈ s, ‖compB (g₁ z)‖ ≤ (‖compB‖₊ * Mg₁ : ℝ≥0) := fun z hz ↦ by
    push_cast
    exact (compB.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hMg₁ z hz) (norm_nonneg _))
  have hTermA := compA.holderOnWith_comp₂ hBg₁_hol hD₂ hBg₁_bdd hMD₂
  have hH_hol := compH.holderOnWith_comp₂ hg₂ hD₁ hMg₂ hMD₁
  have hH_bdd : ∀ z ∈ s, ‖compH (g₂ z) (D₁ z)‖ ≤ (Mg₂ * MD₁ : ℝ≥0) := fun z hz ↦ by
    push_cast
    exact ((g₂ z).opNorm_comp_le (D₁ z)).trans
      (mul_le_mul (hMg₂ z hz) (hMD₁ z hz) (norm_nonneg _) (NNReal.coe_nonneg _))
  have hflip_hol : HolderOnWith (‖compB.flip‖₊ * KD₁) α (fun z ↦ compB.flip (D₁ z)) s := by
    have h := compB.flip.lipschitzWith.holderWith.comp_holderOnWith hD₁
    simpa [Function.comp_def, NNReal.coe_one, one_mul] using h
  have hflip_bdd : ∀ z ∈ s, ‖compB.flip (D₁ z)‖ ≤ (‖compB.flip‖₊ * MD₁ : ℝ≥0) := fun z hz ↦ by
    push_cast
    exact (compB.flip.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hMD₁ z hz) (norm_nonneg _))
  have hTermB := compC.holderOnWith_comp₂ hflip_hol hH_hol hflip_bdd hH_bdd
  have hsum := hTermA.add hTermB
  refine hsum.mono_const ?_
  dsimp only [pullbackHessHolderConst]
  have hA : ‖compA‖₊ * (‖compB‖₊ * Mg₁ * KD₂ + MD₂ * (‖compB‖₊ * Kg₁)) ≤
      ‖compA‖₊ * (‖compB‖₊ * KD₂ + MD₂ * ‖compB‖₊) * (Kg₂ + Kg₁ + Mg₂ + Mg₁) := by
    have heq : ‖compA‖₊ * (‖compB‖₊ * Mg₁ * KD₂ + MD₂ * (‖compB‖₊ * Kg₁)) =
        ‖compA‖₊ * (‖compB‖₊ * KD₂) * Mg₁ + ‖compA‖₊ * (MD₂ * ‖compB‖₊) * Kg₁ := by ring
    rw [heq]
    have h1 : ‖compA‖₊ * (‖compB‖₊ * KD₂) * Mg₁ ≤
        ‖compA‖₊ * (‖compB‖₊ * KD₂) * (Kg₂ + Kg₁ + Mg₂ + Mg₁) :=
      mul_le_mul_of_nonneg_left le_add_self zero_le
    have h2 : ‖compA‖₊ * (MD₂ * ‖compB‖₊) * Kg₁ ≤
        ‖compA‖₊ * (MD₂ * ‖compB‖₊) * (Kg₂ + Kg₁ + Mg₂ + Mg₁) :=
      mul_le_mul_of_nonneg_left (by
        calc Kg₁ ≤ Kg₂ + Kg₁ := le_add_self
          _ ≤ Kg₂ + Kg₁ + Mg₂ + Mg₁ := by simp [add_assoc]) zero_le
    calc ‖compA‖₊ * (‖compB‖₊ * KD₂) * Mg₁ + ‖compA‖₊ * (MD₂ * ‖compB‖₊) * Kg₁
        ≤ ‖compA‖₊ * (‖compB‖₊ * KD₂) * (Kg₂ + Kg₁ + Mg₂ + Mg₁) +
          ‖compA‖₊ * (MD₂ * ‖compB‖₊) * (Kg₂ + Kg₁ + Mg₂ + Mg₁) := add_le_add h1 h2
      _ = ‖compA‖₊ * (‖compB‖₊ * KD₂ + MD₂ * ‖compB‖₊) * (Kg₂ + Kg₁ + Mg₂ + Mg₁) := by ring
  have hB : ‖compC‖₊ * (‖compB.flip‖₊ * MD₁ * (‖compH‖₊ * (Mg₂ * KD₁ + MD₁ * Kg₂)) +
        Mg₂ * MD₁ * (‖compB.flip‖₊ * KD₁)) ≤
      ‖compC‖₊ * (‖compB.flip‖₊ * MD₁ * (‖compH‖₊ * (KD₁ + MD₁)) + MD₁ * (‖compB.flip‖₊ * KD₁)) *
        (Kg₂ + Kg₁ + Mg₂ + Mg₁) := by
    have hm : Mg₂ ≤ Kg₂ + Kg₁ + Mg₂ + Mg₁ := by
      calc Mg₂ ≤ Kg₂ + Kg₁ + Mg₂ := le_add_self
        _ ≤ Kg₂ + Kg₁ + Mg₂ + Mg₁ := le_self_add
    have hk : Kg₂ ≤ Kg₂ + Kg₁ + Mg₂ + Mg₁ := by simp [add_assoc]
    have h1 : Mg₂ * KD₁ + MD₁ * Kg₂ ≤ (KD₁ + MD₁) * (Kg₂ + Kg₁ + Mg₂ + Mg₁) := by
      calc Mg₂ * KD₁ + MD₁ * Kg₂
          ≤ (Kg₂ + Kg₁ + Mg₂ + Mg₁) * KD₁ + MD₁ * (Kg₂ + Kg₁ + Mg₂ + Mg₁) :=
            add_le_add (mul_le_mul_of_nonneg_right hm zero_le)
              (mul_le_mul_of_nonneg_left hk zero_le)
        _ = (KD₁ + MD₁) * (Kg₂ + Kg₁ + Mg₂ + Mg₁) := by ring
    have h2 : Mg₂ * MD₁ * (‖compB.flip‖₊ * KD₁) ≤
        MD₁ * (‖compB.flip‖₊ * KD₁) * (Kg₂ + Kg₁ + Mg₂ + Mg₁) := by
      calc Mg₂ * MD₁ * (‖compB.flip‖₊ * KD₁)
          = MD₁ * (‖compB.flip‖₊ * KD₁) * Mg₂ := by ring
        _ ≤ MD₁ * (‖compB.flip‖₊ * KD₁) * (Kg₂ + Kg₁ + Mg₂ + Mg₁) :=
            mul_le_mul_of_nonneg_left hm zero_le
    calc ‖compC‖₊ * (‖compB.flip‖₊ * MD₁ * (‖compH‖₊ * (Mg₂ * KD₁ + MD₁ * Kg₂)) +
            Mg₂ * MD₁ * (‖compB.flip‖₊ * KD₁))
        ≤ ‖compC‖₊ * (‖compB.flip‖₊ * MD₁ * (‖compH‖₊ * ((KD₁ + MD₁) * (Kg₂ + Kg₁ + Mg₂ + Mg₁))) +
            MD₁ * (‖compB.flip‖₊ * KD₁) * (Kg₂ + Kg₁ + Mg₂ + Mg₁)) := by gcongr
      _ = ‖compC‖₊ * (‖compB.flip‖₊ * MD₁ * (‖compH‖₊ * (KD₁ + MD₁)) +
            MD₁ * (‖compB.flip‖₊ * KD₁)) * (Kg₂ + Kg₁ + Mg₂ + Mg₁) := by ring
  rw [add_mul]
  exact add_le_add hA hB

/-- Pulled-back principal coefficient matrix in flat chart coordinates:
`ã(z)_{p,q} = ∑ᵢⱼ a(Φ z)_{i,j} (DΨ(Φ z) eᵢ)_p (DΨ(Φ z) eⱼ)_q`. -/
def pullbackMatrix {m : ℕ}
    (a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Φ Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (z : EuclideanSpace ℝ (Fin (m + 1))) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun p q ↦
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      a (Φ z) i j * (fderiv ℝ Ψ (Φ z) (EuclideanSpace.single i 1) p) *
        (fderiv ℝ Ψ (Φ z) (EuclideanSpace.single j 1) q)

/-- At `z = 0`, where `DΨ(Φ 0)` is the linear isometry `rot`, the pulled-back quadratic form is
the exact rotation of `(a x₀).toQuadraticForm'`. -/
theorem pullbackMatrix_toQuadraticForm'_at_zero {m : ℕ}
    (a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {Φ Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {rot : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))}
    (hΦ0 : Φ 0 = x₀) (hDΨ : HasFDerivAt Ψ rot.toContinuousLinearMap x₀)
    (ξ : EuclideanSpace ℝ (Fin (m + 1))) :
    (pullbackMatrix a Φ Ψ 0).toQuadraticForm' ξ = (a x₀).toQuadraticForm' (rot.symm ξ) := by
  have hrot : ∀ v, fderiv ℝ Ψ x₀ v = rot v := fun v ↦ by
    rw [hDΨ.fderiv]
    rfl
  rw [Matrix.toQuadraticForm'_apply, Matrix.toQuadraticForm'_apply]
  simp only [dotProduct, Matrix.mulVec, pullbackMatrix, Matrix.of_apply, hΦ0, hrot]
  have hinner : ∀ i : Fin (m + 1),
      ∑ p : Fin (m + 1), (rot (EuclideanSpace.single i 1)) p * ξ p = (rot.symm ξ) i := fun i ↦ by
    have h1 : ∑ p : Fin (m + 1), (rot (EuclideanSpace.single i 1)) p * ξ p =
        ⟪ξ, rot (EuclideanSpace.single i 1)⟫ := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun p _ ↦ by simp [RCLike.inner_apply, mul_comm]
    have h2 : ⟪ξ, rot (EuclideanSpace.single i 1)⟫ =
        ⟪rot.symm ξ, EuclideanSpace.single i (1 : ℝ)⟫ := by
      conv_lhs => rw [← rot.apply_symm_apply ξ]
      exact rot.inner_map_map _ _
    rw [h1, h2, PiLp.inner_apply]
    simp
  calc ∑ p : Fin (m + 1), ξ p * ∑ q : Fin (m + 1),
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            a x₀ i j * (rot (EuclideanSpace.single i 1)) p *
              (rot (EuclideanSpace.single j 1)) q) * ξ q
      = ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a x₀ i j * ((rot (EuclideanSpace.single i 1)) p * ξ p) *
            ((rot (EuclideanSpace.single j 1)) q * ξ q) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a x₀ i j * (∑ p : Fin (m + 1), (rot (EuclideanSpace.single i 1)) p * ξ p) *
            (∑ q : Fin (m + 1), (rot (EuclideanSpace.single j 1)) q * ξ q) := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i : Fin (m + 1), (rot.symm ξ) i * ∑ j : Fin (m + 1), a x₀ i j * (rot.symm ξ) j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hinner i, hinner j]
        ring

theorem sum_pullbackMatrix_mul_eq {m : ℕ}
    (a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (A : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (B : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :
    ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        a i j * (A (EuclideanSpace.single i 1) p) * (A (EuclideanSpace.single j 1) q)) •
        B (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      a i j * B (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single j 1)) := by
  have hexpand : ∀ w : EuclideanSpace ℝ (Fin (m + 1)),
      w = ∑ p : Fin (m + 1), w p • EuclideanSpace.single p (1 : ℝ) := by
    intro w
    ext k
    simp [Pi.single_apply]
  have hB : ∀ i j : Fin (m + 1),
      B (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single j 1)) =
      ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
        (A (EuclideanSpace.single i 1) p) * (A (EuclideanSpace.single j 1) q) *
          B (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := fun i j ↦ by
    conv_lhs =>
      rw [hexpand (A (EuclideanSpace.single i 1)), hexpand (A (EuclideanSpace.single j 1))]
    simp only [map_sum, map_smul, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  calc ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            a i j * (A (EuclideanSpace.single i 1) p) * (A (EuclideanSpace.single j 1) q)) •
            B (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)
      = ∑ p : Fin (m + 1), ∑ q : Fin (m + 1), ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a i j * ((A (EuclideanSpace.single i 1) p) * (A (EuclideanSpace.single j 1) q) *
            B (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [smul_eq_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), a i j *
          ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
            (A (EuclideanSpace.single i 1) p) * (A (EuclideanSpace.single j 1) q) *
              B (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) := by
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a i j * B (A (EuclideanSpace.single i 1)) (A (EuclideanSpace.single j 1)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hB i j]

theorem sum_pullbackMatrix_eq {m : ℕ}
    (a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (Φ Ψ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (z : EuclideanSpace ℝ (Fin (m + 1)))
    (B : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ) :
    ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
      pullbackMatrix a Φ Ψ z p q •
        B (EuclideanSpace.single p 1) (EuclideanSpace.single q 1) =
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      a (Φ z) i j * B (fderiv ℝ Ψ (Φ z) (EuclideanSpace.single i 1))
        (fderiv ℝ Ψ (Φ z) (EuclideanSpace.single j 1)) := by
  simpa only [pullbackMatrix, Matrix.of_apply] using
    sum_pullbackMatrix_mul_eq (a (Φ z)) (fderiv ℝ Ψ (Φ z)) B

/-- Uniform `C⁰` and `α`-Hölder bounds for a `C¹` function on a compact convex ball
`closedBall x₀ r ⊆ W`. -/
theorem exists_bound_and_holder_of_contDiffOn_closedBall {m : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {W : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hW : IsOpen W)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} (_hr : 0 < r) (hsub : closedBall x₀ r ⊆ W)
    {α : ℝ≥0} (hα1 : α ≤ 1) {f : EuclideanSpace ℝ (Fin (m + 1)) → Y} (hf : ContDiffOn ℝ 1 f W) :
    ∃ (B K : ℝ≥0),
      (∀ z ∈ closedBall x₀ r, ‖f z‖ ≤ B) ∧ HolderOnWith K α f (closedBall x₀ r) := by
  have hcpt : IsCompact (closedBall x₀ r) := isCompact_closedBall x₀ r
  obtain ⟨B₀, hB₀⟩ := hcpt.exists_bound_of_continuousOn (hf.continuousOn.mono hsub)
  have hfd_cont : ContinuousOn (fderiv ℝ f) (closedBall x₀ r) :=
    ((hf.fderiv_of_isOpen hW (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousOn).mono hsub
  obtain ⟨L₀, hL₀⟩ := hcpt.exists_bound_of_continuousOn hfd_cont
  have hlip : LipschitzOnWith L₀.toNNReal f (closedBall x₀ r) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have h := (convex_closedBall x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := f) (f' := fderiv ℝ f) (C := (L₀.toNNReal : ℝ))
      (fun z hz ↦ (hf.differentiableOn one_ne_zero z (hsub hz)
        |>.differentiableAt (hW.mem_nhds (hsub hz))).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ (hL₀ z hz).trans (Real.le_coe_toNNReal _)) hy hx
    simpa only [dist_eq_norm] using h
  refine ⟨B₀.toNNReal, L₀.toNNReal * (Metric.diam (closedBall x₀ r)).toNNReal ^ ((1 : ℝ) - α),
    fun z hz ↦ (hB₀ z hz).trans (Real.le_coe_toNNReal _),
    holderOnWith_of_lipschitzOnWith_bounded isBounded_closedBall hα1 hlip⟩

/-- Uniform chart-side `C⁰` and `C^{0,α}` bounds for the pulled-back principal matrix
`pullbackMatrix E.a c.Φ c.Ψ` over all `E : EllipticCoeffs m α Ω` with `E.M ≤ M`. -/
theorem exists_pullbackMatrix_bounds {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m 5 Ω x₀) {α : ℝ≥0} (hα1 : α ≤ 1) (M : ℝ≥0) :
    ∃ (L_t M_t : ℝ≥0),
      ∀ (E : EllipticCoeffs m α Ω), E.M ≤ M →
        (∀ p q : Fin (m + 1),
          HolderOnWith L_t α (fun z ↦ pullbackMatrix E.a c.Φ c.Ψ z p q)
            (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (c.R / 2) ∩ {z | 0 ≤ z 0})) ∧
        (∀ z ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (c.R / 2) ∩ {z | 0 ≤ z 0},
          ∀ p q : Fin (m + 1), |pullbackMatrix E.a c.Φ c.Ψ z p q| ≤ M_t) := by
  let Euc := EuclideanSpace ℝ (Fin (m + 1))
  let R₀ : ℝ := c.R / 2
  have hR₀_pos : 0 < R₀ := half_pos c.R_pos
  have hR₀_lt : R₀ < c.R := half_lt_self c.R_pos
  have hR₀_sub : closedBall (0 : Euc) R₀ ⊆ ball (0 : Euc) c.R := closedBall_subset_ball hR₀_lt
  have hDΨΦ_cd : ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ c.Ψ (c.Φ z)) (ball (0 : Euc) c.R) := by
    have hDΨ_cd : ContDiffOn ℝ 4 (fderiv ℝ c.Ψ) c.V :=
      c.contDiffOn_Ψ.fderiv_of_isOpen c.isOpen_V (by norm_num)
    exact (hDΨ_cd.of_le (by norm_num)).comp (c.contDiffOn_Φ.of_le (by norm_num)) c.mapsTo_Φ
  obtain ⟨BΨ, KΨ, hBΨ, hKΨ⟩ := exists_bound_and_holder_of_contDiffOn_closedBall isOpen_ball
    hR₀_pos hR₀_sub hα1 hDΨΦ_cd
  have hΦ_lip : LipschitzOnWith c.L.toNNReal c.Φ (closedBall (0 : Euc) R₀) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have h := (convex_closedBall (0 : Euc) R₀).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := c.Φ) (f' := fderiv ℝ c.Φ) (C := (c.L.toNNReal : ℝ))
      (fun z hz ↦ ((c.contDiffOn_Φ.of_le (by norm_num)).differentiableOn one_ne_zero z
        (hR₀_sub hz) |>.differentiableAt (isOpen_ball.mem_nhds (hR₀_sub hz))).hasFDerivAt
        |>.hasFDerivWithinAt)
      (fun z hz ↦ (c.norm_fderiv_Φ_le z (hR₀_sub hz)).trans (Real.le_coe_toNNReal _)) hy hx
    simpa only [dist_eq_norm] using h
  let S : Set Euc := closedBall (0 : Euc) R₀ ∩ {z | 0 ≤ z 0}
  have hmaps_cl : MapsTo c.Φ S (closure Ω) := fun z hz ↦
    (c.mem_closure_iff (hR₀_sub hz.1)).2 hz.2
  let M_t : ℝ≥0 := ((m + 1 : ℝ≥0) ^ 2) * (M * BΨ * BΨ)
  let L_aΦ : ℝ≥0 := M * c.L.toNNReal ^ (α : ℝ)
  let lsmulR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let L_entry : ℝ≥0 := ‖lsmulR‖₊ *
    (M * BΨ * KΨ + BΨ * (‖lsmulR‖₊ * (M * KΨ + BΨ * L_aΦ)))
  let L_t : ℝ≥0 := ((m + 1 : ℝ≥0) ^ 2) * L_entry
  refine ⟨L_t, M_t, fun E hEM ↦ ⟨fun p q ↦ ?_, fun z hz p q ↦ ?_⟩⟩
  · have hentry : ∀ i j : Fin (m + 1),
        HolderOnWith L_entry α
          (fun z ↦ E.a (c.Φ z) i j * (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single i 1) p) *
            (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single j 1) q)) S := fun i j ↦ by
      have haΦ_hol : HolderOnWith L_aΦ α (fun z ↦ E.a (c.Φ z) i j) S := by
        have h := ((E.a_holder i j).mono_const hEM).comp
          ((hΦ_lip.mono inter_subset_left).holderOnWith) hmaps_cl
        simpa [Function.comp_def, NNReal.coe_one, mul_one, L_aΦ] using h
      have haΦ_bdd : ∀ z ∈ S, ‖E.a (c.Φ z) i j‖ ≤ M := fun z hz ↦ by
        rw [Real.norm_eq_abs]
        exact (E.a_bound (c.Φ z) (hmaps_cl hz) i j).trans (by exact_mod_cast hEM)
      have hcoord : ∀ (k r : Fin (m + 1)),
          HolderOnWith KΨ α (fun z ↦ fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single k 1) r) S ∧
          ∀ z ∈ S, ‖fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single k 1) r‖ ≤ BΨ := fun k r ↦ by
        let ev : (Euc →L[ℝ] Euc) →L[ℝ] ℝ :=
          (EuclideanSpace.proj r).comp
            (ContinuousLinearMap.apply ℝ Euc (EuclideanSpace.single k 1))
        have hev_norm : ‖ev‖₊ ≤ 1 := by
          rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A ↦ ?_
          rw [one_mul, Real.norm_eq_abs]
          have h1 : |A (EuclideanSpace.single k 1) r| ≤ ‖A (EuclideanSpace.single k 1)‖ := by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (A (EuclideanSpace.single k 1)) r
          have h2 : ‖A (EuclideanSpace.single k 1)‖ ≤ ‖A‖ * ‖EuclideanSpace.single k (1 : ℝ)‖ :=
            A.le_opNorm _
          have h3 : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
          rw [h3, mul_one] at h2
          exact h1.trans h2
        refine ⟨?_, fun z hz ↦ ?_⟩
        · have h := ev.lipschitzWith.holderWith.comp_holderOnWith
            (hKΨ.mono (inter_subset_left : S ⊆ closedBall (0 : Euc) R₀))
          have h' : HolderOnWith (‖ev‖₊ * KΨ) α
              (fun z ↦ fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single k 1) r) S := by
            simpa [Function.comp_def, ev, NNReal.coe_one, one_mul] using h
          exact h'.mono_const (by simpa using mul_le_mul_of_nonneg_right hev_norm zero_le)
        · have h1 := ev.le_opNorm (fderiv ℝ c.Ψ (c.Φ z))
          have h2 : ‖ev‖ ≤ 1 := by exact_mod_cast hev_norm
          calc ‖fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single k 1) r‖
              = ‖ev (fderiv ℝ c.Ψ (c.Φ z))‖ := rfl
            _ ≤ ‖ev‖ * ‖fderiv ℝ c.Ψ (c.Φ z)‖ := h1
            _ ≤ 1 * BΨ := mul_le_mul h2 (hBΨ z hz.1) (norm_nonneg _) zero_le_one
            _ = BΨ := one_mul _
      have h1_hol := lsmulR.holderOnWith_comp₂
        haΦ_hol (hcoord i p).1 haΦ_bdd (hcoord i p).2
      have h1_bdd : ∀ z ∈ S,
          ‖E.a (c.Φ z) i j * (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single i 1) p)‖ ≤
            (M * BΨ : ℝ≥0) := fun z hz ↦ by
        rw [norm_mul]
        push_cast
        exact mul_le_mul (haΦ_bdd z hz) ((hcoord i p).2 z hz) (norm_nonneg _) M.coe_nonneg
      have h2_hol := lsmulR.holderOnWith_comp₂
        h1_hol (hcoord j q).1 h1_bdd (hcoord j q).2
      simpa [lsmulR, ContinuousLinearMap.lsmul_apply, smul_eq_mul, L_entry] using h2_hol
    have hsum : HolderOnWith
        (∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), L_entry) α
        (fun z ↦ pullbackMatrix E.a c.Φ c.Ψ z p q) S := by
      refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
      simp only [pullbackMatrix, Matrix.of_apply, Real.dist_eq, ← Finset.sum_sub_distrib]
      calc |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              (E.a (c.Φ x) i j * (fderiv ℝ c.Ψ (c.Φ x) (EuclideanSpace.single i 1) p) *
                  (fderiv ℝ c.Ψ (c.Φ x) (EuclideanSpace.single j 1) q) -
                E.a (c.Φ y) i j * (fderiv ℝ c.Ψ (c.Φ y) (EuclideanSpace.single i 1) p) *
                  (fderiv ℝ c.Ψ (c.Φ y) (EuclideanSpace.single j 1) q))|
          ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              |E.a (c.Φ x) i j * (fderiv ℝ c.Ψ (c.Φ x) (EuclideanSpace.single i 1) p) *
                  (fderiv ℝ c.Ψ (c.Φ x) (EuclideanSpace.single j 1) q) -
                E.a (c.Φ y) i j * (fderiv ℝ c.Ψ (c.Φ y) (EuclideanSpace.single i 1) p) *
                  (fderiv ℝ c.Ψ (c.Φ y) (EuclideanSpace.single j 1) q)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1),
              (L_entry : ℝ) * dist x y ^ (α : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            simpa only [Real.dist_eq] using (hentry i j).dist_le hx hy
        _ = ((∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), L_entry : ℝ≥0) : ℝ) *
              dist x y ^ (α : ℝ) := by
            simp only [← Finset.sum_mul, NNReal.coe_sum]
    refine hsum.mono_const (le_of_eq ?_)
    simp [L_t, sq]
    ring
  · simp only [pullbackMatrix, Matrix.of_apply]
    calc |∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            E.a (c.Φ z) i j * (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single i 1) p) *
              (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single j 1) q)|
        ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            |E.a (c.Φ z) i j * (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single i 1) p) *
              (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single j 1) q)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), ((M * BΨ * BΨ : ℝ≥0) : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          have h1 : |E.a (c.Φ z) i j| ≤ M :=
            (E.a_bound (c.Φ z) (hmaps_cl hz) i j).trans (by exact_mod_cast hEM)
          have h2 : |fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single i 1) p| ≤ BΨ := by
            have ha : |fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single i 1) p| ≤
                ‖fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single i 1)‖ := by
              simpa only [Real.norm_eq_abs] using
                PiLp.norm_apply_le (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single i 1)) p
            have hb := (fderiv ℝ c.Ψ (c.Φ z)).le_opNorm (EuclideanSpace.single i 1)
            have hc : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
            rw [hc, mul_one] at hb
            exact ha.trans (hb.trans (hBΨ z hz.1))
          have h3 : |fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single j 1) q| ≤ BΨ := by
            have ha : |fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single j 1) q| ≤
                ‖fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single j 1)‖ := by
              simpa only [Real.norm_eq_abs] using
                PiLp.norm_apply_le (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single j 1)) q
            have hb := (fderiv ℝ c.Ψ (c.Φ z)).le_opNorm (EuclideanSpace.single j 1)
            have hc : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
            rw [hc, mul_one] at hb
            exact ha.trans (hb.trans (hBΨ z hz.1))
          push_cast
          exact mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) M.coe_nonneg) h3
            (abs_nonneg _) (mul_nonneg M.coe_nonneg BΨ.coe_nonneg)
      _ = (M_t : ℝ) := by
          simp [M_t, sq]; ring

end ChartPullback

end TauCeti.PDE

end
