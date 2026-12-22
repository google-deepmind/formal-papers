/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.DiffeoShift

import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Difference quotients in `DomainCkHolderSpace 2 α` and `h → 0` compactness

Given a global domain-preserving shift family `S : DomainShiftFamily m Ω` from `DiffeoShift`, this
module lifts shifted pullbacks and difference quotients into `DomainCkHolderSpace 2 α` and proves
sharp compactness passage `h → 0`:

1. `shiftComp` and `shiftDiffQuot`: lift `u ∘ S.Ψ h` and `h⁻¹ • (u ∘ S.Ψ h - u)` into
   `DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ`, preserving `zeroBoundarySubmodule`.
2. `exists_directionalDeriv_in_c2Alpha_of_diffQuot_bound`: a uniform `C^{2,α}` bound `≤ B` on
   `shiftDiffQuot S h u` for `h ∈ (0, S.h0)` implies `x ↦ Du(x)(S.X x)` belongs to
   `DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ` with exact sharp norm bound `≤ B`.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass dense_open_in_closure)
open Filter Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti.PDE

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

section DiffQuotSpace

/-- Pullback `u ∘ S.Ψ h` as an element of `DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ`. -/
def shiftComp {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (S : DomainShiftFamily m Ω) {h : ℝ} (hh : h ∈ Icc (-S.h0) S.h0)
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ) :
    DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := by
  have hΨ_cd5 : ContDiff ℝ 5 (S.Ψ h) := S.contDiff_Ψ (S.mem_Ioo_of_mem_Icc hh)
  have hcomp_cd : ContDiffOn ℝ 2 (u.toAmbientFun ∘ S.Ψ h) Ω :=
    u.contDiffOn.comp (hΨ_cd5.of_le (by norm_num)).contDiffOn (S.mapsTo_Ω h hh)
  have hD : ∀ x ∈ Ω, fderiv ℝ (u.toAmbientFun ∘ S.Ψ h) x =
      (u1Fun u (S.Ψ h x)).comp (fderiv ℝ (S.Ψ h) x) := fun x hx ↦ by
    have hu_d := ((u.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero (S.Ψ h x)
      (S.mapsTo_Ω h hh hx)).differentiableAt (hΩ.isOpen.mem_nhds (S.mapsTo_Ω h hh hx))
    have hΨ_d := (hΨ_cd5.of_le (by norm_num)).differentiable one_ne_zero x
    rw [(hu_d.hasFDerivAt.comp x hΨ_d.hasFDerivAt).fderiv, ← u1Fun_eq_fderiv u (S.mapsTo_Ω h hh hx)]
  have hD2 : ∀ x ∈ Ω, fderiv ℝ (fderiv ℝ (u.toAmbientFun ∘ S.Ψ h)) x =
      pullbackHess m (u1Fun u (S.Ψ h x)) (u2Fun u (S.Ψ h x))
        (fderiv ℝ (S.Ψ h) x) (fderiv ℝ (fderiv ℝ (S.Ψ h)) x) := fun x hx ↦ by
    rw [fderiv_fderiv_comp_eq_pullbackHess hΩ.isOpen hΩ.isOpen u.contDiffOn
      (hΨ_cd5.of_le (by norm_num)).contDiffOn (S.mapsTo_Ω h hh) hx,
      ← u1Fun_eq_fderiv u (S.mapsTo_Ω h hh hx),
      ← u2Fun_eq_fderiv_fderiv u (S.mapsTo_Ω h hh hx)]
  have hbdd : ∀ i ≤ 2, ∃ C, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i (u.toAmbientFun ∘ S.Ψ h) x‖ ≤ C := by
    obtain ⟨_, B_DΨ, _, B_D2Ψ, _, _, _, _, _, _, _, _, _, hbl, _⟩ :=
      S.exists_uniform_bounds hΩ.isBounded hΩ.convex
    intro i hi
    interval_cases i
    · refine ⟨(c2Norm u : ℝ), fun x hx ↦ ?_⟩
      rw [norm_iteratedFDeriv_zero, Function.comp_apply, Real.norm_eq_abs]
      exact abs_toAmbientFun_le_c2Norm u (subset_closure (S.mapsTo_Ω h hh hx))
    · refine ⟨(c2Norm u : ℝ) * (B_DΨ : ℝ), fun x hx ↦ ?_⟩
      rw [norm_iteratedFDeriv_one, hD x hx]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (norm_u1Fun_le_c2Norm u (subset_closure (S.mapsTo_Ω h hh hx)))
          ((hbl h hh).2.1 x (subset_closure hx)) (norm_nonneg _) (NNReal.coe_nonneg _))
    · refine ⟨(c2Norm u : ℝ) * (B_D2Ψ : ℝ) + (c2Norm u : ℝ) * (B_DΨ : ℝ) ^ 2, fun x hx ↦ ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hD2 x hx]
      refine (norm_pullbackHess_le _ _ _ _).trans ?_
      have h1 := norm_u1Fun_le_c2Norm u (subset_closure (S.mapsTo_Ω h hh hx))
      have h2 := norm_u2Fun_le_c2Norm u (subset_closure (S.mapsTo_Ω h hh hx))
      have h3 := (hbl h hh).2.1 x (subset_closure hx)
      have h4 := (hbl h hh).2.2.2.1 x (subset_closure hx)
      gcongr
  have hhol2 : ∃ K : ℝ≥0, HolderOnWith K α (iteratedFDeriv ℝ 2 (u.toAmbientFun ∘ S.Ψ h)) Ω := by
    obtain ⟨L_Ψ, B_DΨ, _, B_D2Ψ, _, _, _, _, _, _, _, _, _, hbl, _⟩ :=
      S.exists_uniform_bounds hΩ.isBounded hΩ.convex
    let D : ℝ≥0 := (Metric.diam (closure Ω)).toNNReal ^ ((1 : ℝ) - (α : ℝ))
    let L_Ψα : ℝ≥0 := L_Ψ ^ (α : ℝ)
    have hu1_hol : HolderOnWith (c2Norm u * D * L_Ψα) α (fun x ↦ u1Fun u (S.Ψ h x)) Ω := by
      have h1 := (holderOnWith_of_lipschitzOnWith_bounded hΩ.isBounded.closure hα1
        (lipschitzOnWith_u1Fun_c2Norm hΩ.convex u)).comp
        (((hbl h hh).1.mono subset_closure).holderOnWith)
        (fun x hx ↦ subset_closure (S.mapsTo_Ω h hh hx))
      simpa [Function.comp_def, NNReal.coe_one, mul_one, D, L_Ψα] using h1
    have hu2_hol : HolderOnWith
        (nnHolderNorm α (u.iteratedFDerivHolder : _) * L_Ψα) α
        (fun x ↦ u2Fun u (S.Ψ h x)) Ω := by
      have h1 := (holderOnWith_u2Fun u).comp
        (((hbl h hh).1.mono subset_closure).holderOnWith)
        (fun x hx ↦ subset_closure (S.mapsTo_Ω h hh hx))
      simpa [Function.comp_def, NNReal.coe_one, mul_one, L_Ψα] using h1
    have hDΨ_hol := (holderOnWith_of_lipschitzOnWith_bounded hΩ.isBounded.closure hα1
      (hbl h hh).2.2.1).mono subset_closure
    have hD2Ψ_hol := (holderOnWith_of_lipschitzOnWith_bounded hΩ.isBounded.closure hα1
      (hbl h hh).2.2.2.2.1).mono subset_closure
    have hpb := holderOnWith_pullbackHess hu1_hol
      (fun x hx ↦ norm_u1Fun_le_c2Norm u (subset_closure (S.mapsTo_Ω h hh hx)))
      hu2_hol
      (fun x hx ↦ norm_u2Fun_le_c2Norm u (subset_closure (S.mapsTo_Ω h hh hx)))
      hDΨ_hol (fun x hx ↦ (hbl h hh).2.1 x (subset_closure hx))
      hD2Ψ_hol (fun x hx ↦ (hbl h hh).2.2.2.1 x (subset_closure hx))
    exact ⟨_, (TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two
      (f := u.toAmbientFun ∘ S.Ψ h) (s := Ω)).1 (holderOnWith_congr hpb hD2)⟩
  exact DomainCkHolderSpace.ofContDiffOn hΩ.convex (u.toAmbientFun ∘ S.Ψ h) hcomp_cd hbdd hα
    hhol2.choose_spec

theorem shiftComp_apply {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (S : DomainShiftFamily m Ω) {h : ℝ} (hh : h ∈ Icc (-S.h0) S.h0)
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ) (y : closure Ω) :
    shiftComp hΩ hα hα1 S hh u y = u.toAmbientFun (S.Ψ h y.val) := by
  unfold shiftComp
  have hcont : ContinuousOn (u.toAmbientFun ∘ S.Ψ h) (closure Ω) :=
    u.continuousOn_closure.comp
      ((S.contDiff_Ψ (S.mem_Ioo_of_mem_Icc hh)).continuous.continuousOn) (S.mapsTo_closure h hh)
  exact DomainCkHolderSpace.ofContDiffOn_apply_closure (U := ⟨Ω, hΩ.isOpen⟩) hΩ.convex _ hcont
    _ _ hα _ y

theorem shiftComp_toAmbientFun_of_mem {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (S : DomainShiftFamily m Ω) {h : ℝ} (hh : h ∈ Icc (-S.h0) S.h0)
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ closure Ω) :
    (shiftComp hΩ hα hα1 S hh u).toAmbientFun x = u.toAmbientFun (S.Ψ h x) := by
  rw [(shiftComp hΩ hα hα1 S hh u).toAmbientFun_of_mem hx, DomainCkHolderSpace.toFun_eq_coe]
  exact shiftComp_apply hΩ hα hα1 S hh u ⟨x, hx⟩

/-- Global difference quotient `h⁻¹ • (u ∘ S.Ψ h - u)` in `DomainCkHolderSpace 2 α`. -/
def shiftDiffQuot {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (S : DomainShiftFamily m Ω) {h : ℝ} (hh : h ∈ Icc (-S.h0) S.h0)
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ) :
    DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ :=
  h⁻¹ • (shiftComp hΩ hα hα1 S hh u - u)

theorem shiftDiffQuot_apply {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (S : DomainShiftFamily m Ω) {h : ℝ} (hh : h ∈ Icc (-S.h0) S.h0)
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ) (y : closure Ω) :
    shiftDiffQuot hΩ hα hα1 S hh u y = h⁻¹ * (u.toAmbientFun (S.Ψ h y.val) - u y) := by
  unfold shiftDiffQuot
  rw [DomainCkHolderSpace.coe_smul, Pi.smul_apply, smul_eq_mul, sub_eq_add_neg,
    ← neg_one_smul ℝ u, DomainCkHolderSpace.coe_add, DomainCkHolderSpace.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, shiftComp_apply]
  ring

theorem shiftDiffQuot_mem_zeroBoundary {m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (S : DomainShiftFamily m Ω) {h : ℝ} (hh : h ∈ Icc (-S.h0) S.h0)
    (u : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ) :
    shiftDiffQuot hΩ hα hα1 S hh u.val ∈
      DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := by
  rw [DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff]
  intro z hz
  rw [shiftDiffQuot_apply]
  have hfr_shift : S.Ψ h z ∈ frontier Ω := S.mapsTo_frontier h hh hz
  have hu1 : u.val.toAmbientFun (S.Ψ h z) = 0 := by
    rw [u.val.toAmbientFun_of_mem (frontier_subset_closure hfr_shift),
      DomainCkHolderSpace.toFun_eq_coe]
    exact (DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff.1 u.property) _ hfr_shift
  have hu2 : u.val ⟨z, frontier_subset_closure hz⟩ = 0 :=
    (DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff.1 u.property) z hz
  rw [hu1, hu2, sub_self, mul_zero]

/-- **Sharp compactness passage `h → 0` for difference quotients in `C^{2,α}(closure Ω)`**:
if `u ∈ DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ` (`0 < α < 1`) and `‖shiftDiffQuot S h u‖ ≤ B`
uniformly for all `h ∈ Ioo 0 S.h0`, then the directional derivative `x ↦ Du(x)(S.X x)` extends to
an element `q ∈ DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ` with exact sharp bound `‖q‖ ≤ B`, and
`q` vanishes on `frontier Ω` whenever `u` does. -/
theorem exists_directionalDeriv_in_c2Alpha_of_diffQuot_bound {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (S : DomainShiftFamily m Ω) (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ) {B : ℝ}
    (hB : 0 ≤ B)
    (hbound : ∀ (h : ℝ) (hh : h ∈ Ioo 0 S.h0),
      ‖shiftDiffQuot hΩ hα hα1.le S ⟨by linarith [hh.1, S.h0_pos], hh.2.le⟩ u‖ ≤ B) :
    ∃ q : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ,
      ‖q‖ ≤ B ∧
      (∀ x (hx : x ∈ Ω), q ⟨x, subset_closure hx⟩ = fderiv ℝ u.toAmbientFun x (S.X x)) ∧
      (u ∈ DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ →
        q ∈ DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ) := by
  let U : Opens (Euc m) := ⟨Ω, hΩ.isOpen⟩
  have hdense_cl : ∀ {t : Set (closure Ω)}, IsClosed t →
      (∀ z : closure Ω, z.val ∈ Ω → z ∈ t) → ∀ z : closure Ω, z ∈ t := fun hcl hsub z ↦
    ((dense_open_in_closure Ω).closure_eq ▸
      closure_minimal (s := {w : closure Ω | w.val ∈ Ω}) hsub hcl) (mem_univ z)
  let hseq : ℕ → ℝ := fun n ↦ S.h0 / ((n : ℝ) + 2)
  have hhseq_oo : ∀ n, hseq n ∈ Ioo 0 S.h0 := fun n ↦ by
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨div_pos S.h0_pos (by linarith), div_lt_self S.h0_pos hden⟩
  have hhseq_cc : ∀ n, hseq n ∈ Icc (-S.h0) S.h0 := fun n ↦
    ⟨by linarith [(hhseq_oo n).1, S.h0_pos], (hhseq_oo n).2.le⟩
  have hhseq_tendsto : Tendsto hseq atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    simpa [hseq, div_eq_mul_inv] using
      (tendsto_const_nhds (x := S.h0)).mul (tendsto_inv_atTop_zero.comp h1)
  let qseq : ℕ → DomainCkHolderSpace 2 α U ℝ :=
    fun n ↦ shiftDiffQuot hΩ hα hα1.le S (hhseq_cc n) u
  have hqseq_bdd : ∀ n, ‖qseq n‖ ≤ B := fun n ↦ hbound (hseq n) (hhseq_oo n)
  let γ : ℝ≥0 := α / 2
  have hγα : γ < α := half_lt_self hα
  have hγ_pos : 0 < γ := half_pos hα
  let ι : DomainCkHolderSpace 2 α U ℝ →L[ℝ] DomainCkHolderSpace 2 γ U ℝ :=
    DomainCkHolderSpace.inclusionExponentL hΩ.isBounded hγα.le
  obtain ⟨K₀, hK₀_cpt, hK₀_nhds⟩ := DomainCkHolderSpace.isCompactOperator_inclusionExponentL
    (k := 2) (U := U) (F := ℝ) hΩ.isBounded hΩ.convex hγα
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.1 hK₀_nhds
  let c_sc : ℝ := 2 * (B + 1) / ε
  have hc_sc_pos : 0 < c_sc := div_pos (by linarith) hε_pos
  have hcpt_img : IsCompact ((fun f : DomainCkHolderSpace 2 γ U ℝ ↦ c_sc • f) '' K₀) :=
    hK₀_cpt.image (continuous_const.smul continuous_id)
  have hmem_img : ∀ n, ι (qseq n) ∈ (fun f : DomainCkHolderSpace 2 γ U ℝ ↦ c_sc • f) '' K₀ :=
    fun n ↦ by
      have hball : c_sc⁻¹ • qseq n ∈ ball (0 : DomainCkHolderSpace 2 α U ℝ) ε := by
        rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc_sc_pos.le)]
        have h1 : c_sc⁻¹ * ‖qseq n‖ ≤ c_sc⁻¹ * B :=
          mul_le_mul_of_nonneg_left (hqseq_bdd n) (inv_nonneg.2 hc_sc_pos.le)
        have h2 : c_sc⁻¹ * B < ε := by
          have heq : c_sc⁻¹ * B = ε * (B / (2 * (B + 1))) := by
            dsimp only [c_sc]; field_simp [hε_pos.ne']
          rw [heq]
          have hfrac : B / (2 * (B + 1)) < 1 := (div_lt_one (by linarith)).2 (by linarith)
          nlinarith
        exact h1.trans_lt h2
      have hKmem : ι (c_sc⁻¹ • qseq n) ∈ K₀ := hε_sub hball
      rw [map_smul] at hKmem
      exact ⟨c_sc⁻¹ • ι (qseq n), hKmem, smul_inv_smul₀ hc_sc_pos.ne' _⟩
  obtain ⟨q_lim, -, φ, hφ_mono, hφ_lim⟩ := hcpt_img.tendsto_subseq hmem_img
  -- Derivative projections of `qseq (φ n)` converge uniformly to those of `q_lim`.
  have hproj_eq : ∀ (f : DomainCkHolderSpace 2 α U ℝ) (j : Fin 3),
      (ι f).iteratedFDeriv j = f.iteratedFDeriv j := fun f j ↦ by
    refine BoundedContinuousFunction.ext fun ⟨x, hx⟩ ↦ ?_
    have hclosed : IsClosed {z : closure Ω |
        (ι f).iteratedFDeriv j z = f.iteratedFDeriv j z} :=
      isClosed_eq ((ι f).iteratedFDeriv j).continuous (f.iteratedFDeriv j).continuous
    refine hdense_cl hclosed (fun z hz ↦ ?_) ⟨x, hx⟩
    have h1 : (ι f).iteratedFDeriv j z = _root_.iteratedFDeriv ℝ j (ι f).toAmbientFun z.val := by
      have hz' : z = ⟨z.val, subset_closure hz⟩ := rfl
      rw [hz']
      exact ((ι f).iteratedFDeriv_toAmbientFun_eq j hz).symm
    have h2 : f.iteratedFDeriv j z = _root_.iteratedFDeriv ℝ j f.toAmbientFun z.val := by
      have hz' : z = ⟨z.val, subset_closure hz⟩ := rfl
      rw [hz']
      exact (f.iteratedFDeriv_toAmbientFun_eq j hz).symm
    have hev : Filter.EventuallyEq (𝓝 z.val) (ι f).toAmbientFun f.toAmbientFun := by
      filter_upwards [hΩ.isOpen.mem_nhds hz] with w hw
      rw [(ι f).toAmbientFun_of_mem (subset_closure hw), f.toAmbientFun_of_mem (subset_closure hw),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe,
        DomainCkHolderSpace.inclusionExponentL_apply]
    exact h1.trans ((hev.iteratedFDeriv ℝ j).eq_of_nhds.trans h2.symm)
  have hD_lim : ∀ j : Fin 3,
      Tendsto (fun n ↦ (qseq (φ n)).iteratedFDeriv j) atTop (𝓝 (q_lim.iteratedFDeriv j)) := by
    intro j
    have h1 := ((DomainCkHolderSpace.iteratedFDerivL (k := 2) (α := γ) (U := U) (F := ℝ)
      j).continuous.tendsto q_lim).comp hφ_lim
    simpa only [Function.comp_def, DomainCkHolderSpace.iteratedFDerivL_apply, hproj_eq] using h1
  let S012 : DomainCkHolderSpace 2 γ U ℝ → ℝ := fun f ↦
    ‖f.iteratedFDeriv 0‖ + ‖f.iteratedFDeriv 1‖ + ‖f.iteratedFDeriv 2‖
  have hS_lim : Tendsto (fun n ↦ ‖(qseq (φ n)).iteratedFDeriv 0‖ +
      ‖(qseq (φ n)).iteratedFDeriv 1‖ + ‖(qseq (φ n)).iteratedFDeriv 2‖)
      atTop (𝓝 (S012 q_lim)) :=
    (((hD_lim 0).norm.add (hD_lim 1).norm).add (hD_lim 2).norm)
  have hS_le_B : S012 q_lim ≤ B := by
    refine le_of_tendsto hS_lim (Eventually.of_forall fun n ↦ ?_)
    have hn := hqseq_bdd (φ n)
    rw [(qseq (φ n)).norm_eq, Fin.sum_univ_three] at hn
    linarith [NNReal.coe_nonneg (nnHolderNorm α ((qseq (φ n)).iteratedFDerivHolder : _))]
  -- Sharp `α`-Hölder bound `B - S012 q_lim` for `D² q_lim` on `Ω`.
  let H_lim : ℝ≥0 := (B - S012 q_lim).toNNReal
  have hH_coe : (H_lim : ℝ) = B - S012 q_lim := Real.coe_toNNReal _ (sub_nonneg.2 hS_le_B)
  have hq_lim_hol : HolderOnWith H_lim α (iteratedFDeriv ℝ 2 q_lim.toAmbientFun) Ω := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hLHS : Tendsto (fun n ↦ dist ((qseq (φ n)).iteratedFDeriv 2 ⟨x, subset_closure hx⟩)
        ((qseq (φ n)).iteratedFDeriv 2 ⟨y, subset_closure hy⟩)) atTop
        (𝓝 (dist (q_lim.iteratedFDeriv 2 ⟨x, subset_closure hx⟩)
          (q_lim.iteratedFDeriv 2 ⟨y, subset_closure hy⟩))) := by
      have hx_t := ((BoundedContinuousFunction.evalCLM ℝ ⟨x, subset_closure hx⟩).continuous.tendsto
        _).comp (hD_lim 2)
      have hy_t := ((BoundedContinuousFunction.evalCLM ℝ ⟨y, subset_closure hy⟩).continuous.tendsto
        _).comp (hD_lim 2)
      exact hx_t.dist hy_t
    have hRHS : Tendsto (fun n ↦ (B - (‖(qseq (φ n)).iteratedFDeriv 0‖ +
        ‖(qseq (φ n)).iteratedFDeriv 1‖ + ‖(qseq (φ n)).iteratedFDeriv 2‖)) *
        dist x y ^ (α : ℝ)) atTop
        (𝓝 ((B - S012 q_lim) * dist x y ^ (α : ℝ))) :=
      (tendsto_const_nhds.sub hS_lim).mul tendsto_const_nhds
    have hle_pt : dist (q_lim.iteratedFDeriv 2 ⟨x, subset_closure hx⟩)
        (q_lim.iteratedFDeriv 2 ⟨y, subset_closure hy⟩) ≤
        (B - S012 q_lim) * dist x y ^ (α : ℝ) := by
      refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun n ↦ ?_)
      dsimp only
      have hn := hqseq_bdd (φ n)
      rw [(qseq (φ n)).norm_eq, Fin.sum_univ_three] at hn
      have hH_le : (nnHolderNorm α ((qseq (φ n)).iteratedFDerivHolder : _) : ℝ) ≤
          B - (‖(qseq (φ n)).iteratedFDeriv 0‖ + ‖(qseq (φ n)).iteratedFDeriv 1‖ +
            ‖(qseq (φ n)).iteratedFDeriv 2‖) := by linarith
      have hd := (qseq (φ n)).iteratedFDerivHolder.holderWith.dist_le
        ⟨x, subset_closure hx⟩ ⟨y, subset_closure hy⟩
      have h2x : (qseq (φ n)).iteratedFDeriv 2 ⟨x, subset_closure hx⟩ =
          (qseq (φ n)).iteratedFDerivHolder ⟨x, subset_closure hx⟩ := by
        change (qseq (φ n)).iteratedFDeriv (Fin.last 2) _ = _
        rw [← (qseq (φ n)).toBoundedContinuousFunction_iteratedFDerivHolder,
          HolderSpace.toBoundedContinuousFunction_apply]
      have h2y : (qseq (φ n)).iteratedFDeriv 2 ⟨y, subset_closure hy⟩ =
          (qseq (φ n)).iteratedFDerivHolder ⟨y, subset_closure hy⟩ := by
        change (qseq (φ n)).iteratedFDeriv (Fin.last 2) _ = _
        rw [← (qseq (φ n)).toBoundedContinuousFunction_iteratedFDerivHolder,
          HolderSpace.toBoundedContinuousFunction_apply]
      rw [h2x, h2y]
      rw [Subtype.dist_eq] at hd
      exact hd.trans (mul_le_mul_of_nonneg_right hH_le (Real.rpow_nonneg dist_nonneg _))
    have h2x := q_lim.iteratedFDeriv_toAmbientFun_eq (2 : Fin 3) hx
    have h2y := q_lim.iteratedFDeriv_toAmbientFun_eq (2 : Fin 3) hy
    simp only [Fin.val_two] at h2x h2y
    rw [h2x, h2y, hH_coe]
    exact hle_pt
  -- Lift `q_lim` into `DomainCkHolderSpace 2 α U ℝ`.
  have hbdd_lim : ∀ i ≤ 2, ∃ C, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ i q_lim.toAmbientFun x‖ ≤ C := by
    intro i hi
    refine ⟨‖q_lim.iteratedFDeriv ⟨i, Nat.lt_succ_of_le hi⟩‖, fun x hx ↦ ?_⟩
    rw [q_lim.iteratedFDeriv_toAmbientFun_eq ⟨i, Nat.lt_succ_of_le hi⟩ hx]
    exact (q_lim.iteratedFDeriv ⟨i, Nat.lt_succ_of_le hi⟩).norm_coe_le_norm ⟨x, subset_closure hx⟩
  let q : DomainCkHolderSpace 2 α U ℝ :=
    DomainCkHolderSpace.ofContDiffOn hΩ.convex q_lim.toAmbientFun q_lim.contDiffOn hbdd_lim hα
      hq_lim_hol
  have hq_val : ∀ z : closure Ω, q z = q_lim z := fun ⟨x, hx⟩ ↦ by
    have h1 := DomainCkHolderSpace.ofContDiffOn_apply_closure (U := U) hΩ.convex q_lim.toAmbientFun
      q_lim.continuousOn_closure q_lim.contDiffOn hbdd_lim hα hq_lim_hol ⟨x, hx⟩
    simpa only [q, q_lim.toAmbientFun_of_mem hx, DomainCkHolderSpace.toFun_eq_coe] using h1
  have hq_D : ∀ j : Fin 3, q.iteratedFDeriv j = q_lim.iteratedFDeriv j := fun j ↦ by
    refine BoundedContinuousFunction.ext fun ⟨x, hx⟩ ↦ ?_
    have hcl : IsClosed {z : closure Ω | q.iteratedFDeriv j z = q_lim.iteratedFDeriv j z} :=
      isClosed_eq (q.iteratedFDeriv j).continuous (q_lim.iteratedFDeriv j).continuous
    refine hdense_cl hcl (fun z hz ↦ ?_) ⟨x, hx⟩
    have h1 : q.iteratedFDeriv j z = _root_.iteratedFDeriv ℝ j q.toAmbientFun z.val := by
      have hz' : z = ⟨z.val, subset_closure hz⟩ := rfl
      rw [hz']
      exact (q.iteratedFDeriv_toAmbientFun_eq j hz).symm
    have h2 : q_lim.iteratedFDeriv j z = _root_.iteratedFDeriv ℝ j q_lim.toAmbientFun z.val := by
      have hz' : z = ⟨z.val, subset_closure hz⟩ := rfl
      rw [hz']
      exact (q_lim.iteratedFDeriv_toAmbientFun_eq j hz).symm
    have hev : Filter.EventuallyEq (𝓝 z.val) q.toAmbientFun q_lim.toAmbientFun := by
      filter_upwards [hΩ.isOpen.mem_nhds hz] with w hw
      rw [q.toAmbientFun_of_mem (subset_closure hw), q_lim.toAmbientFun_of_mem (subset_closure hw),
        DomainCkHolderSpace.toFun_eq_coe, DomainCkHolderSpace.toFun_eq_coe, hq_val]
    exact h1.trans ((hev.iteratedFDeriv ℝ j).eq_of_nhds.trans h2.symm)
  have hq_norm : ‖q‖ ≤ B := by
    rw [q.norm_eq, Fin.sum_univ_three, hq_D 0, hq_D 1, hq_D 2]
    have hholder_cl : HolderWith H_lim α (q.iteratedFDerivHolder : closure Ω → _) := by
      refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
      have hq2_eq : ∀ z : closure Ω,
          (q.iteratedFDerivHolder : closure Ω → _) z = q_lim.iteratedFDeriv 2 z := fun z ↦ by
        rw [← hq_D 2]
        change (q.iteratedFDerivHolder : closure Ω → _) z = q.iteratedFDeriv (Fin.last 2) z
        rw [← q.toBoundedContinuousFunction_iteratedFDerivHolder,
          HolderSpace.toBoundedContinuousFunction_apply]
      rw [hq2_eq x, hq2_eq y]
      have hstep1 : ∀ a : closure Ω, a.val ∈ Ω → ∀ b : closure Ω,
          dist (q_lim.iteratedFDeriv 2 a) (q_lim.iteratedFDeriv 2 b) ≤
            (H_lim : ℝ) * dist a b ^ (α : ℝ) := fun a ha b ↦ by
        have hcl : IsClosed {z : closure Ω |
            dist (q_lim.iteratedFDeriv 2 a) (q_lim.iteratedFDeriv 2 z) ≤
              (H_lim : ℝ) * dist a z ^ (α : ℝ)} :=
          isClosed_le (continuous_const.dist (q_lim.iteratedFDeriv 2).continuous)
            (continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
              fun _ ↦ Or.inr (NNReal.coe_nonneg α)))
        refine hdense_cl hcl (fun z hz ↦ ?_) b
        have ha' : a = ⟨a.val, subset_closure ha⟩ := rfl
        have hz' : z = ⟨z.val, subset_closure hz⟩ := rfl
        have h2a := q_lim.iteratedFDeriv_toAmbientFun_eq (2 : Fin 3) ha
        have h2z := q_lim.iteratedFDeriv_toAmbientFun_eq (2 : Fin 3) hz
        simp only [Fin.val_two] at h2a h2z
        change dist (q_lim.iteratedFDeriv 2 a) (q_lim.iteratedFDeriv 2 z) ≤
          (H_lim : ℝ) * dist a z ^ (α : ℝ)
        rw [ha', hz', ← h2a, ← h2z]
        simpa [Subtype.dist_eq] using hq_lim_hol.dist_le ha hz
      have hcl2 : IsClosed {z : closure Ω |
          dist (q_lim.iteratedFDeriv 2 z) (q_lim.iteratedFDeriv 2 y) ≤
            (H_lim : ℝ) * dist z y ^ (α : ℝ)} :=
        isClosed_le ((q_lim.iteratedFDeriv 2).continuous.dist continuous_const)
          (continuous_const.mul ((continuous_id.dist continuous_const).rpow_const
            fun _ ↦ Or.inr (NNReal.coe_nonneg α)))
      exact hdense_cl hcl2 (fun z hz ↦ hstep1 z hz y) x
    have hnn : (nnHolderNorm α (q.iteratedFDerivHolder : _) : ℝ) ≤ (H_lim : ℝ) := by
      exact_mod_cast hholder_cl.nnholderNorm_le
    rw [hH_coe] at hnn
    dsimp only [S012] at hnn
    linarith
  have hq_pt_lim : ∀ z : closure Ω,
      Tendsto (fun n ↦ qseq (φ n) z) atTop (𝓝 (q z)) := fun z ↦ by
    rw [hq_val z, tendsto_iff_norm_sub_tendsto_zero]
    have hnorm0 : Tendsto (fun n ↦ ‖ι (qseq (φ n)) - q_lim‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 hφ_lim
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hnorm0
    have hsub : qseq (φ n) z - q_lim z = (ι (qseq (φ n)) - q_lim) z := by
      symm
      rw [sub_eq_add_neg, ← neg_one_smul ℝ q_lim, DomainCkHolderSpace.coe_add,
        DomainCkHolderSpace.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        DomainCkHolderSpace.inclusionExponentL_apply]
      ring
    rw [hsub]
    exact (ι (qseq (φ n)) - q_lim).norm_apply_le z
  refine ⟨q, hq_norm, fun x hx ↦ ?_, fun hu0 ↦ ?_⟩
  · have hlim1 := hq_pt_lim ⟨x, subset_closure hx⟩
    have hlim2 : Tendsto (fun n ↦ qseq (φ n) ⟨x, subset_closure hx⟩) atTop
        (𝓝 (fderiv ℝ u.toAmbientFun x (S.X x))) := by
      have hu_d : HasFDerivAt u.toAmbientFun (fderiv ℝ u.toAmbientFun x) (S.Ψ 0 x) := by
        rw [S.Ψ_zero]
        exact (((u.contDiffOn.of_le (by norm_num)).differentiableOn
          one_ne_zero x hx).differentiableAt (hΩ.isOpen.mem_nhds hx)).hasFDerivAt
      have hcomp := hu_d.comp_hasDerivAt 0 (S.hasDerivAt_zero x)
      have hslope := hcomp.tendsto_slope_zero
      have hne_0 : Tendsto (fun n ↦ hseq (φ n)) atTop (𝓝[≠] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        exact ⟨hhseq_tendsto.comp hφ_mono.tendsto_atTop,
          Eventually.of_forall fun n ↦ (hhseq_oo (φ n)).1.ne'⟩
      have hres := hslope.comp hne_0
      refine hres.congr fun n ↦ ?_
      simp only [Function.comp_def, S.Ψ_zero, zero_add, smul_eq_mul, qseq,
        u.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe]
      exact (shiftDiffQuot_apply hΩ hα hα1.le S (hhseq_cc (φ n)) u ⟨x, subset_closure hx⟩).symm
    exact tendsto_nhds_unique hlim1 hlim2
  · rw [DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff]
    intro z hz
    have hlim1 := hq_pt_lim ⟨z, frontier_subset_closure hz⟩
    have hzero : ∀ n, qseq (φ n) ⟨z, frontier_subset_closure hz⟩ = 0 := fun n ↦
      (DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff.1
        (shiftDiffQuot_mem_zeroBoundary hΩ hα hα1.le S (hhseq_cc (φ n)) ⟨u, hu0⟩)) z hz
    exact tendsto_nhds_unique hlim1 (by simp [hzero])

end DiffQuotSpace

end TauCeti.PDE

end
