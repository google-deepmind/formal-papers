/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.GlobalSchauder
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.ShiftQuotient
public import PaperLib.Analysis.PDE.MongeAmpere.Sb.NormalRegularity

/-!
# Higher-Order Global Linear Schauder Regularity (`C^{2,α} → C^{3,α}`)

This module proves global `C^{2,α} → C^{3,α}` Schauder regularity and reusable shift-derivative
patching for uniformly elliptic principal-part linear operators `L_E u = -∑_{i,j} a_{ij} ∂_{ij} u`
on a bounded uniformly convex `C⁵` domain `Ω ⊆ ℝ^{m+1}`:

1. **Section 1**: `C^{0,α}` difference-quotient commutator estimate
   `‖L_E (shiftDiffQuot S h u)‖ ≤ C * (‖u‖ + B_f + K_f)` for principal-part operators with
   `C^{1,α}` coefficients and `C^{1,α}` right-hand side.
2. **Section 2**: Reusable global patching (`exists_domainCkHolder_of_shift_derivs`, for
   `1 ≤ k ≤ 2`) combining finitely many interior and boundary tangential shift families with
   `NormalRegularity`.
3. **Section 3**: Global `C^{2,α} → C^{3,α}` regularity (`exists_c3alpha_of_c2alpha_zero`) for
   zero-boundary solutions of principal-part linear elliptic PDEs.
-/

public section

open TauCeti.PDE
open TauCeti (HolderSpace continuousMultilinearCurryFin2 continuousMultilinearCurryFin2_apply)
namespace PaperLib.PDE

open Metric Set Filter Topology
open PaperLib.Analysis.PDE.MongeAmpere
open scoped NNReal

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Section 1: `C^{0,α}` helpers and difference-quotient commutator bound -/

section Commutator

/-- Construct `LocalCkHolder 0 α B K f W` directly from a pointwise norm bound and an `α`-Hölder
bound on `W`. -/
theorem localCkHolder_zero_of_bound_holder {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α B K : ℝ≥0} (hα : 0 < α) {f : E → F} {W : Set E}
    (hbdd : ∀ x ∈ W, ‖f x‖ ≤ (B : ℝ)) (hhol : HolderOnWith K α f W) :
    LocalCkHolder 0 α B K f W where
  contDiffOn := contDiffOn_zero.2 (hhol.continuousOn hα)
  norm_le := fun r hr x hx ↦ by
    have hr0 : r = 0 := Nat.le_zero.1 hr
    subst hr0
    simpa only [norm_iteratedFDeriv_zero] using hbdd x hx
  holder := HolderOnWith.of_dist_le fun x hx y hy ↦ by
    have hdist : dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 f y) = dist (f x) (f y) := by
      rw [← (continuousMultilinearCurryFin0 ℝ E F).dist_map]
      simp [continuousMultilinearCurryFin0_apply]
    rw [hdist]
    exact hhol.dist_le hx hy

/-- Density transfer of `LocalCkHolder 0 α B K g.toAmbientFun Ω` to a global norm bound
`‖g‖ ≤ B + K` in `DomainCkHolderSpace 0 α ⟨Ω, hΩ_open⟩ ℝ`. -/
theorem norm_domainC0Holder_le_of_localCkHolder {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω) {α B K : ℝ≥0}
    (g : DomainCkHolderSpace 0 α ⟨Ω, hΩ_open⟩ ℝ)
    (hg : LocalCkHolder 0 α B K g.toAmbientFun Ω) :
    ‖g‖ ≤ (B : ℝ) + (K : ℝ) := by
  let U : TopologicalSpace.Opens (Euc m) := ⟨Ω, hΩ_open⟩
  have hdense : Dense {z : closure (U : Set (Euc m)) | z.val ∈ (U : Set (Euc m))} :=
    dense_open_in_closure (U : Set (Euc m))
  have h0_le : ‖g.iteratedFDeriv 0‖ ≤ (B : ℝ) := by
    refine BoundedContinuousFunction.norm_le (NNReal.coe_nonneg B) |>.2 fun z ↦ ?_
    let S₀ : Set (closure (U : Set (Euc m))) := {w | ‖g.iteratedFDeriv 0 w‖ ≤ (B : ℝ)}
    have hcl : IsClosed S₀ :=
      isClosed_le (g.iteratedFDeriv 0).continuous.norm continuous_const
    have hsub : {w : closure (U : Set (Euc m)) | w.val ∈ (U : Set (Euc m))} ⊆ S₀ := by
      intro w hw
      change ‖g.iteratedFDeriv 0 w‖ ≤ (B : ℝ)
      have hw' : w = ⟨w.val, subset_closure hw⟩ := rfl
      rw [hw', ← DomainCkHolderSpace.iteratedFDeriv_toAmbientFun_eq g 0 hw]
      exact hg.norm_le 0 le_rfl w.val hw
    have hmem : z ∈ closure {w : closure (U : Set (Euc m)) | w.val ∈ (U : Set (Euc m))} := by
      rw [hdense.closure_eq]; exact mem_univ z
    exact closure_minimal hsub hcl hmem
  have hhol_cl : HolderWith K α (g.iteratedFDerivHolder : closure (U : Set (Euc m)) → _) := by
    refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
    let S_cl : Set (closure (U : Set (Euc m)) × closure (U : Set (Euc m))) :=
      {p | dist (g.iteratedFDerivHolder p.1) (g.iteratedFDerivHolder p.2) ≤
        (K : ℝ) * dist p.1 p.2 ^ (α : ℝ)}
    have hS_closed : IsClosed S_cl :=
      isClosed_le
        ((g.iteratedFDerivHolder.continuous.comp continuous_fst).dist
          (g.iteratedFDerivHolder.continuous.comp continuous_snd))
        (continuous_const.mul
          ((continuous_fst.dist continuous_snd).rpow_const fun _ ↦ Or.inr α.coe_nonneg))
    have hS_sub :
        ({w : closure (U : Set (Euc m)) | w.val ∈ (U : Set (Euc m))} ×ˢ
          {w : closure (U : Set (Euc m)) | w.val ∈ (U : Set (Euc m))}) ⊆ S_cl := by
      intro ⟨w₁, w₂⟩ ⟨hw₁, hw₂⟩
      change dist (g.iteratedFDerivHolder w₁) (g.iteratedFDerivHolder w₂) ≤
        (K : ℝ) * dist w₁ w₂ ^ (α : ℝ)
      have heq1 : g.iteratedFDerivHolder w₁ = iteratedFDeriv ℝ 0 g.toAmbientFun w₁.val := by
        have h1 : g.iteratedFDerivHolder w₁ = g.iteratedFDeriv (Fin.last 0) w₁ := by
          rw [← g.toBoundedContinuousFunction_iteratedFDerivHolder,
            HolderSpace.toBoundedContinuousFunction_apply]
        have hw1' : w₁ = ⟨w₁.val, subset_closure hw₁⟩ := rfl
        rw [h1, hw1']
        exact (DomainCkHolderSpace.iteratedFDeriv_toAmbientFun_eq g (Fin.last 0) hw₁).symm
      have heq2 : g.iteratedFDerivHolder w₂ = iteratedFDeriv ℝ 0 g.toAmbientFun w₂.val := by
        have h2 : g.iteratedFDerivHolder w₂ = g.iteratedFDeriv (Fin.last 0) w₂ := by
          rw [← g.toBoundedContinuousFunction_iteratedFDerivHolder,
            HolderSpace.toBoundedContinuousFunction_apply]
        have hw2' : w₂ = ⟨w₂.val, subset_closure hw₂⟩ := rfl
        rw [h2, hw2']
        exact (DomainCkHolderSpace.iteratedFDeriv_toAmbientFun_eq g (Fin.last 0) hw₂).symm
      rw [heq1, heq2, Subtype.dist_eq]
      exact hg.holder.dist_le hw₁ hw₂
    have hprod_dense :
        Dense ({w : closure (U : Set (Euc m)) | w.val ∈ (U : Set (Euc m))} ×ˢ
          {w : closure (U : Set (Euc m)) | w.val ∈ (U : Set (Euc m))}) := hdense.prod hdense
    have hmem : (x, y) ∈
        closure ({w : closure (U : Set (Euc m)) | w.val ∈ (U : Set (Euc m))} ×ˢ
          {w : closure (U : Set (Euc m)) | w.val ∈ (U : Set (Euc m))}) := by
      rw [hprod_dense.closure_eq]; exact mem_univ (x, y)
    have hres : (x, y) ∈ S_cl := closure_minimal hS_sub hS_closed hmem
    exact hres
  have hH_le : (nnHolderNorm α (g.iteratedFDerivHolder : closure (U : Set (Euc m)) → _) : ℝ) ≤
      (K : ℝ) := by
    exact_mod_cast hhol_cl.nnholderNorm_le
  rw [g.norm_eq, Fin.sum_univ_one]
  linarith

/-- Uniform `LocalCkHolder 0 α` difference-quotient bound for any function `f` continuous on
`closure Ω` with `LocalCkHolder 1 α B K f Ω`. -/
theorem DomainShiftFamily.exists_diffQuot_holder_of_localC1Alpha {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (S : DomainShiftFamily m Ω) :
    ∃ C_dq : ℝ≥0,
      ∀ {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {B K : ℝ≥0},
        ContinuousOn f (closure Ω) →
        LocalCkHolder 1 α B K f Ω →
        ∀ h ∈ Icc (-S.h0) S.h0, h ≠ 0 →
          LocalCkHolder 0 α (C_dq * B) (C_dq * (B + K))
            (fun x ↦ h⁻¹ * (f (S.Ψ h x) - f x)) Ω := by
  obtain ⟨C_S, hCS⟩ := S.exists_diffQuot_holder_of_c1Alpha hΩ_open hΩ_bdd hΩ_conv hα1
  refine ⟨C_S, fun {f B K} hf_cont hf h hh hne ↦ ?_⟩
  let f_cl : DomainCkHolderSpace 1 α ⟨Ω, hΩ_open⟩ ℝ :=
    DomainCkHolderSpace.ofContDiffOn hΩ_conv f hf.contDiffOn
      (fun r hr ↦ ⟨(B : ℝ), hf.norm_le r hr⟩) hα hf.holder
  let f₁ : Euc m → (Euc m →L[ℝ] ℝ) := by
    classical
    exact fun x ↦ if hx : x ∈ closure Ω then
      continuousMultilinearCurryFin1 ℝ (Euc m) ℝ (f_cl.iteratedFDeriv 1 ⟨x, hx⟩)
    else 0
  have hf1_cont : ContinuousOn f₁ (closure Ω) := by
    have hcont_sub : Continuous (fun z : closure Ω ↦
        continuousMultilinearCurryFin1 ℝ (Euc m) ℝ (f_cl.iteratedFDeriv 1 z)) :=
      (continuousMultilinearCurryFin1 ℝ (Euc m) ℝ).continuous.comp
        (f_cl.iteratedFDeriv 1).continuous
    rw [continuousOn_iff_continuous_domRestrict]
    refine hcont_sub.congr fun z ↦ ?_
    simp [f₁, z.property]
  have hf1_eq : ∀ x ∈ Ω, fderiv ℝ f x = f₁ x := fun x hx ↦ by
    have hev : f_cl.toAmbientFun =ᶠ[𝓝 x] f := by
      filter_upwards [hΩ_open.mem_nhds hx] with y hy
      rw [f_cl.toAmbientFun_of_mem (subset_closure hy), DomainCkHolderSpace.toFun_eq_coe]
      exact DomainCkHolderSpace.ofContDiffOn_apply_of_mem hΩ_conv f hf.contDiffOn _
        hα hf.holder hy
    have hiter : f_cl.iteratedFDeriv 1 ⟨x, subset_closure hx⟩ = iteratedFDeriv ℝ 1 f x := by
      rw [← DomainCkHolderSpace.iteratedFDeriv_toAmbientFun_eq f_cl 1 hx]
      exact (hev.iteratedFDeriv ℝ 1).eq_of_nhds
    have hcl : x ∈ closure Ω := subset_closure hx
    simp only [f₁, hcl, ↓reduceDIte, hiter]
    ext v
    simp
  have hdense : Dense {z : closure Ω | z.val ∈ Ω} := dense_open_in_closure Ω
  have hf1_bdd : ∀ x ∈ closure Ω, ‖f₁ x‖ ≤ (B : ℝ) := fun x hx ↦ by
    let S_cl : Set (closure Ω) := {z | ‖f₁ z.val‖ ≤ (B : ℝ)}
    have hcl : IsClosed S_cl :=
      isClosed_le (continuousOn_iff_continuous_domRestrict.1 hf1_cont).norm continuous_const
    have hsub : {z : closure Ω | z.val ∈ Ω} ⊆ S_cl := fun z hz ↦ by
      change ‖f₁ z.val‖ ≤ (B : ℝ)
      rw [← hf1_eq z.val hz, ← norm_iteratedFDeriv_one]
      exact hf.norm_le 1 le_rfl z.val hz
    have hmem : (⟨x, hx⟩ : closure Ω) ∈ closure {z : closure Ω | z.val ∈ Ω} := by
      rw [hdense.closure_eq]; exact mem_univ _
    exact closure_minimal hsub hcl hmem
  have hf1_hol : HolderOnWith K α f₁ (closure Ω) := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    let S_cl : Set (closure Ω × closure Ω) :=
      {p | dist (f₁ p.1.val) (f₁ p.2.val) ≤ (K : ℝ) * dist p.1 p.2 ^ (α : ℝ)}
    have hf1_c : Continuous (fun z : closure Ω ↦ f₁ z.val) :=
      continuousOn_iff_continuous_domRestrict.1 hf1_cont
    have hS_closed : IsClosed S_cl :=
      isClosed_le ((hf1_c.comp continuous_fst).dist (hf1_c.comp continuous_snd))
        (continuous_const.mul
          ((continuous_fst.dist continuous_snd).rpow_const fun _ ↦ Or.inr α.coe_nonneg))
    have hS_sub : ({w : closure Ω | w.val ∈ Ω} ×ˢ {w : closure Ω | w.val ∈ Ω}) ⊆ S_cl := by
      intro ⟨w₁, w₂⟩ ⟨hw₁, hw₂⟩
      change dist (f₁ w₁.val) (f₁ w₂.val) ≤ (K : ℝ) * dist w₁ w₂ ^ (α : ℝ)
      rw [← hf1_eq w₁.val hw₁, ← hf1_eq w₂.val hw₂, Subtype.dist_eq]
      have hdist : dist (fderiv ℝ f w₁.val) (fderiv ℝ f w₂.val) =
          dist (iteratedFDeriv ℝ 1 f w₁.val) (iteratedFDeriv ℝ 1 f w₂.val) := by
        rw [← (continuousMultilinearCurryFin1 ℝ (Euc m) ℝ).dist_map]
        congr 1 <;> (ext v; simp)
      rw [hdist]
      exact hf.holder.dist_le hw₁ hw₂
    have hprod_dense :
        Dense ({w : closure Ω | w.val ∈ Ω} ×ˢ {w : closure Ω | w.val ∈ Ω}) := hdense.prod hdense
    have hmem_cl : (⟨x, hx⟩, ⟨y, hy⟩) ∈
        closure ({w : closure Ω | w.val ∈ Ω} ×ˢ {w : closure Ω | w.val ∈ Ω}) := by
      rw [hprod_dense.closure_eq]; exact mem_univ _
    have hmem : (⟨x, hx⟩, ⟨y, hy⟩) ∈ S_cl := closure_minimal hS_sub hS_closed hmem_cl
    change dist (f₁ x) (f₁ y) ≤ (K : ℝ) * dist (⟨x, hx⟩ : closure Ω) ⟨y, hy⟩ ^ (α : ℝ) at hmem
    simpa only [Subtype.dist_eq] using hmem
  obtain ⟨hbdd_dq, hhol_dq⟩ := hCS hf_cont hf.contDiffOn hf1_cont hf1_eq hf1_bdd hf1_hol h hh hne
  exact localCkHolder_zero_of_bound_holder hα
    (fun x hx ↦ by simpa only [smul_eq_mul] using hbdd_dq x (subset_closure hx))
    (hhol_dq.mono subset_closure)

/-- Auxiliary `LocalCkHolder 0 α` regularity for `x ↦ fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)`
and `x ↦ fderiv ℝ u.toAmbientFun (S.Ψ h x)` on `Ω`. -/
private lemma localCkHolder_zero_derivs_shift {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_conv : Convex ℝ Ω)
    {α L_Ψ : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {Ψ : Euc m → Euc m} (hmaps : MapsTo Ψ Ω Ω) (hΨ_lip : LipschitzOnWith L_Ψ Ψ Ω)
    (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ_open⟩ ℝ) :
    LocalCkHolder 0 α ‖u‖₊ (‖u‖₊ * L_Ψ ^ (α : ℝ))
      (fun x ↦ fderiv ℝ (fderiv ℝ u.toAmbientFun) (Ψ x)) Ω ∧
    LocalCkHolder 0 α ‖u‖₊
      (‖u‖₊ * L_Ψ * (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α))
      (fun x ↦ fderiv ℝ u.toAmbientFun (Ψ x)) Ω := by
  have hD2_norm : ∀ y ∈ Ω, ‖fderiv ℝ (fderiv ℝ u.toAmbientFun) y‖ ≤ (‖u‖₊ : ℝ) := fun y hy ↦ by
    have heq : ‖fderiv ℝ (fderiv ℝ u.toAmbientFun) y‖ =
        ‖iteratedFDeriv ℝ 2 u.toAmbientFun y‖ := by
      rw [← (continuousMultilinearCurryFin2 ℝ (Euc m) ℝ).norm_map]
      congr 1
      ext v w
      simp [continuousMultilinearCurryFin2_apply, iteratedFDeriv_two_apply]
    rw [heq]
    exact u.norm_iteratedFDeriv_apply_le le_rfl hy
  have hD2_hol : HolderOnWith ‖u‖₊ α (fderiv ℝ (fderiv ℝ u.toAmbientFun)) Ω := by
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have hdist : dist (fderiv ℝ (fderiv ℝ u.toAmbientFun) x)
        (fderiv ℝ (fderiv ℝ u.toAmbientFun) y) =
        dist (iteratedFDeriv ℝ 2 u.toAmbientFun x) (iteratedFDeriv ℝ 2 u.toAmbientFun y) := by
      rw [← (continuousMultilinearCurryFin2 ℝ (Euc m) ℝ).dist_map]
      congr 1 <;> (ext v w; simp [continuousMultilinearCurryFin2_apply,
        iteratedFDeriv_two_apply])
    rw [hdist]
    exact u.holderOnWith_iteratedFDeriv.dist_le hx hy
  have hD2_shift : LocalCkHolder 0 α ‖u‖₊ (‖u‖₊ * L_Ψ ^ (α : ℝ))
      (fun x ↦ fderiv ℝ (fderiv ℝ u.toAmbientFun) (Ψ x)) Ω := by
    refine localCkHolder_zero_of_bound_holder hα (fun x hx ↦ hD2_norm (Ψ x) (hmaps hx)) ?_
    refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
    have h1 := hD2_hol.dist_le (hmaps hx) (hmaps hy)
    have h2 := hΨ_lip.dist_le_mul x hx y hy
    have h3 : dist (Ψ x) (Ψ y) ^ (α : ℝ) ≤ ((L_Ψ : ℝ) * dist x y) ^ (α : ℝ) :=
      Real.rpow_le_rpow dist_nonneg h2 α.coe_nonneg
    rw [Real.mul_rpow (NNReal.coe_nonneg L_Ψ) dist_nonneg] at h3
    calc dist (fderiv ℝ (fderiv ℝ u.toAmbientFun) (Ψ x))
            (fderiv ℝ (fderiv ℝ u.toAmbientFun) (Ψ y))
        ≤ (‖u‖₊ : ℝ) * dist (Ψ x) (Ψ y) ^ (α : ℝ) := h1
      _ ≤ (‖u‖₊ : ℝ) * ((L_Ψ : ℝ) ^ (α : ℝ) * dist x y ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg _)
      _ = ((‖u‖₊ * L_Ψ ^ (α : ℝ) : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          push_cast; ring
  have hD1_norm : ∀ y ∈ Ω, ‖fderiv ℝ u.toAmbientFun y‖ ≤ (‖u‖₊ : ℝ) := fun y hy ↦ by
    rw [← norm_iteratedFDeriv_one]
    exact u.norm_iteratedFDeriv_apply_le (by norm_num) hy
  have hD1_lip : LipschitzOnWith ‖u‖₊ (fderiv ℝ u.toAmbientFun) Ω := by
    refine hΩ_conv.lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
    · exact (((u.contDiffOn.fderiv_of_isOpen hΩ_open
        (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero y hy)
        |>.differentiableAt (hΩ_open.mem_nhds hy))
    · exact_mod_cast hD2_norm y hy
  have hD1_shift_lip : LipschitzOnWith (‖u‖₊ * L_Ψ) (fun x ↦ fderiv ℝ u.toAmbientFun (Ψ x)) Ω :=
    hD1_lip.comp hΨ_lip hmaps
  have hD1_shift : LocalCkHolder 0 α ‖u‖₊
      (‖u‖₊ * L_Ψ * (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α))
      (fun x ↦ fderiv ℝ u.toAmbientFun (Ψ x)) Ω :=
    localCkHolder_zero_of_bound_holder hα (fun x hx ↦ hD1_norm (Ψ x) (hmaps hx))
      (holderOnWith_of_lipschitzOnWith_bounded hΩ_bdd hα1 hD1_shift_lip)
  exact ⟨hD2_shift, hD1_shift⟩

/-- Pointwise evaluation `x ↦ F x (G x)` preserves `LocalCkHolder 0 α` with explicit bilinear
constants. -/
private lemma localCkHolder_zero_clm_apply {E E₁ E₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {α B₁ K₁ B₂ K₂ : ℝ≥0} (hα : 0 < α) {F : E → (E₁ →L[ℝ] E₂)} {G : E → E₁} {W : Set E}
    (hF : LocalCkHolder 0 α B₁ K₁ F W) (hG : LocalCkHolder 0 α B₂ K₂ G W) :
    LocalCkHolder 0 α (B₁ * B₂) (B₁ * K₂ + K₁ * B₂) (fun x ↦ F x (G x)) W := by
  have hFn : ∀ x ∈ W, ‖F x‖ ≤ (B₁ : ℝ) := fun x hx ↦ by
    simpa only [norm_iteratedFDeriv_zero] using hF.norm_le 0 le_rfl x hx
  have hGn : ∀ x ∈ W, ‖G x‖ ≤ (B₂ : ℝ) := fun x hx ↦ by
    simpa only [norm_iteratedFDeriv_zero] using hG.norm_le 0 le_rfl x hx
  have hFh : HolderOnWith K₁ α F W := HolderOnWith.of_dist_le fun x hx y hy ↦ by
    have hd : dist (F x) (F y) = dist (iteratedFDeriv ℝ 0 F x) (iteratedFDeriv ℝ 0 F y) := by
      rw [← (continuousMultilinearCurryFin0 ℝ E (E₁ →L[ℝ] E₂)).dist_map]
      simp [continuousMultilinearCurryFin0_apply]
    rw [hd]; exact hF.holder.dist_le hx hy
  have hGh : HolderOnWith K₂ α G W := HolderOnWith.of_dist_le fun x hx y hy ↦ by
    have hd : dist (G x) (G y) = dist (iteratedFDeriv ℝ 0 G x) (iteratedFDeriv ℝ 0 G y) := by
      rw [← (continuousMultilinearCurryFin0 ℝ E E₁).dist_map]
      simp [continuousMultilinearCurryFin0_apply]
    rw [hd]; exact hG.holder.dist_le hx hy
  refine localCkHolder_zero_of_bound_holder hα (fun x hx ↦ ?_)
    (HolderOnWith.of_dist_le fun x hx y hy ↦ ?_)
  · exact ((F x).le_opNorm (G x)).trans
      (mul_le_mul (hFn x hx) (hGn x hx) (norm_nonneg _) (NNReal.coe_nonneg _))
  · rw [dist_eq_norm]
    have hsp : F x (G x) - F y (G y) = F x (G x - G y) + (F x - F y) (G y) := by
      simp [map_sub]
    rw [hsp]
    have h1 := hGh.dist_le hx hy
    have h2 := hFh.dist_le hx hy
    rw [dist_eq_norm] at h1 h2
    calc ‖F x (G x - G y) + (F x - F y) (G y)‖
        ≤ ‖F x (G x - G y)‖ + ‖(F x - F y) (G y)‖ := norm_add_le _ _
      _ ≤ ‖F x‖ * ‖G x - G y‖ + ‖F x - F y‖ * ‖G y‖ :=
          add_le_add ((F x).le_opNorm _) ((F x - F y).le_opNorm _)
      _ ≤ (B₁ : ℝ) * ((K₂ : ℝ) * dist x y ^ (α : ℝ)) +
            ((K₁ : ℝ) * dist x y ^ (α : ℝ)) * (B₂ : ℝ) := by
          gcongr
          · exact hFn x hx
          · exact hGn y hy
      _ = ((B₁ * K₂ + K₁ * B₂ : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          push_cast; ring

/-- Scalar multiplication `x ↦ f x * g x` preserves `LocalCkHolder 0 α`. -/
private lemma localCkHolder_zero_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α B₁ K₁ B₂ K₂ : ℝ≥0} (hα : 0 < α) {f g : E → ℝ} {W : Set E}
    (hf : LocalCkHolder 0 α B₁ K₁ f W) (hg : LocalCkHolder 0 α B₂ K₂ g W) :
    LocalCkHolder 0 α (B₁ * B₂) (B₁ * K₂ + K₁ * B₂) (fun x ↦ f x * g x) W := by
  have hid : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun t ↦ by simp
  have hf_l : LocalCkHolder 0 α B₁ K₁ (fun x ↦ ContinuousLinearMap.smulRight
      (ContinuousLinearMap.id ℝ ℝ) (f x)) W := by
    refine localCkHolder_zero_of_bound_holder hα (fun x hx ↦ ?_)
      (HolderOnWith.of_dist_le fun x hx y hy ↦ ?_)
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      have hfn : ‖f x‖ ≤ (B₁ : ℝ) := by
        simpa only [norm_iteratedFDeriv_zero] using hf.norm_le 0 le_rfl x hx
      calc ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖f x‖ ≤ 1 * (B₁ : ℝ) :=
            mul_le_mul hid hfn (norm_nonneg _) zero_le_one
        _ = (B₁ : ℝ) := one_mul _
    · rw [dist_eq_norm]
      have hsub : ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (f x) -
          ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (f y) =
          ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (f x - f y) := by
        ext; simp
      rw [hsub, ContinuousLinearMap.norm_smulRight_apply]
      have hdist : dist (f x) (f y) = dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 f y) := by
        rw [← (continuousMultilinearCurryFin0 ℝ E ℝ).dist_map]
        simp [continuousMultilinearCurryFin0_apply]
      have hfh := hf.holder.dist_le hx hy
      rw [← hdist, dist_eq_norm] at hfh
      calc ‖ContinuousLinearMap.id ℝ ℝ‖ * ‖f x - f y‖
          ≤ 1 * ((K₁ : ℝ) * dist x y ^ (α : ℝ)) :=
            mul_le_mul hid hfh (norm_nonneg _) zero_le_one
        _ = (K₁ : ℝ) * dist x y ^ (α : ℝ) := one_mul _
  simpa only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    mul_comm] using localCkHolder_zero_clm_apply hα hf_l hg

/-- **Uniform `C^{0,α}` difference-quotient commutator bound** for principal-part elliptic
operators `L_E u = -∑_{i,j} a_{ij} ∂_{ij} u` with `LocalCkHolder 1 α M_a M_a` coefficients:
`‖L_E (shiftDiffQuot S h u)‖ ≤ C_comm * (‖u‖ + B_f + K_f)` uniformly over `h ∈ [-S.h0, S.h0] \ {0}`
and all `E` with `E.b = 0`, `E.c = 0`, and `a_{ij} ∈ LocalCkHolder 1 α M_a M_a`. -/
theorem exists_norm_nonDivOpCLM_shiftDiffQuot_bound {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    (S : DomainShiftFamily m Ω) (M_a : ℝ≥0) :
    ∃ C_comm : ℝ, 0 < C_comm ∧
      ∀ (E : EllipticCoeffs m α Ω),
        (∀ x ∈ Ω, E.b x = 0) →
        (∀ x ∈ Ω, E.c x = 0) →
        (∀ i j, LocalCkHolder 1 α M_a M_a (fun x ↦ E.a x i j) Ω) →
        ∀ (u : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ) (B_f K_f : ℝ≥0),
          LocalCkHolder 1 α B_f K_f
            (nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1 E u).toAmbientFun Ω →
          ∀ (h : ℝ) (hh : h ∈ Icc (-S.h0) S.h0), h ≠ 0 →
            ‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1 E
                (shiftDiffQuot hΩ hα hα1 S hh u)‖ ≤
              C_comm * (‖u‖ + (B_f : ℝ) + (K_f : ℝ)) := by
  obtain ⟨L_Ψ, B_DΨ, L_DΨ, _, _, _, _, B_qJ, L_qJ, B_qD2Ψ, L_qD2Ψ, _, _, hbl, hqbl⟩ :=
    S.exists_uniform_bounds hΩ.isBounded hΩ.convex
  obtain ⟨C_dq, hCdq⟩ :=
    DomainShiftFamily.exists_diffQuot_holder_of_localC1Alpha
      hΩ.isOpen hΩ.isBounded hΩ.convex hα hα1 S
  let D : ℝ≥0 := (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α)
  let L_Ψα : ℝ≥0 := L_Ψ ^ (α : ℝ)
  let B_Q : ℝ≥0 := B_DΨ * B_qJ
  let L_Q : ℝ≥0 := B_DΨ * L_qJ + L_DΨ * B_qJ
  let K_Q : ℝ≥0 := L_Q * D
  let K_T : ℝ≥0 := L_DΨ * D
  let K_HΨ : ℝ≥0 := L_qD2Ψ * D
  let K_a : ℝ≥0 := M_a * D
  let N_dim : ℝ≥0 := (m + 1 : ℕ)
  -- Linear coefficients for Terms 2, 3, 4, 5 per `(i, j)`
  let c2B : ℝ≥0 := C_dq * M_a
  let c2K : ℝ≥0 := C_dq * M_a * L_Ψα + C_dq * (M_a + M_a)
  let t3_1B : ℝ≥0 := B_Q
  let t3_1K : ℝ≥0 := K_Q + L_Ψα * B_Q
  let t3_2B : ℝ≥0 := t3_1B * B_DΨ
  let t3_2K : ℝ≥0 := t3_1B * K_T + t3_1K * B_DΨ
  let c3B : ℝ≥0 := M_a * t3_2B
  let c3K : ℝ≥0 := M_a * t3_2K + K_a * t3_2B
  let t4_1B : ℝ≥0 := B_Q
  let t4_1K : ℝ≥0 := K_Q + L_Ψα * B_Q
  let c4B : ℝ≥0 := M_a * t4_1B
  let c4K : ℝ≥0 := M_a * t4_1K + K_a * t4_1B
  let t5_1B : ℝ≥0 := B_qD2Ψ
  let t5_1K : ℝ≥0 := K_HΨ + (L_Ψ * D) * B_qD2Ψ
  let c5B : ℝ≥0 := M_a * t5_1B
  let c5K : ℝ≥0 := M_a * t5_1K + K_a * t5_1B
  let cU_B : ℝ≥0 := N_dim * N_dim * (c2B + c3B + c4B + c5B)
  let cU_K : ℝ≥0 := N_dim * N_dim * (c2K + c3K + c4K + c5K)
  let C_comm : ℝ := ((cU_B + cU_K + 2 * C_dq : ℝ≥0) : ℝ) + 1
  refine ⟨C_comm, by positivity, fun E hb0 hc0 ha_reg u B_f K_f hf h hh hne ↦ ?_⟩
  let f := nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1 E u
  let v := shiftComp hΩ hα hα1 S hh u
  let q := shiftDiffQuot hΩ hα hα1 S hh u
  let Lq := nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1 E q
  obtain ⟨hΨ_lip, hDΨ_b, hDΨ_l, _, _, _, _, _, _⟩ := hbl h hh
  obtain ⟨hqJ_b, hqJ_l, hqD2_b, hqD2_l⟩ := hqbl h hh hne
  let T : Euc m → (Euc m →L[ℝ] Euc m) := fun x ↦ fderiv ℝ (S.Ψ h) x
  let Q : Euc m → (Euc m →L[ℝ] Euc m) :=
    fun x ↦ h⁻¹ • (fderiv ℝ (S.Ψ h) x - ContinuousLinearMap.id ℝ (Euc m))
  let HΨ : Euc m → (Euc m →L[ℝ] Euc m →L[ℝ] Euc m) :=
    fun x ↦ h⁻¹ • fderiv ℝ (fderiv ℝ (S.Ψ h)) x
  have hQ_eq : ∀ x, Q x = -(T x).comp (h⁻¹ • (S.J h x - ContinuousLinearMap.id ℝ (Euc m))) := by
    intro x
    ext w
    have h1 := congrArg (fun M : Euc m →L[ℝ] Euc m ↦ M w) (S.fderiv_comp_J h hh x)
    simp only [Q, T, ContinuousLinearMap.comp_apply, _root_.neg_apply, _root_.smul_apply,
      _root_.sub_apply, ContinuousLinearMap.id_apply, map_smul, map_sub] at h1 ⊢
    rw [h1, ← smul_neg, neg_sub]
  have hT_loc : LocalCkHolder 0 α B_DΨ K_T T Ω :=
    localCkHolder_zero_of_bound_holder hα (fun x hx ↦ hDΨ_b x (subset_closure hx))
      (holderOnWith_of_lipschitzOnWith_bounded hΩ.isBounded hα1 (hDΨ_l.mono subset_closure))
  have hQ_loc : LocalCkHolder 0 α B_Q K_Q Q Ω := by
    refine localCkHolder_zero_of_bound_holder hα (fun x hx ↦ ?_)
      (holderOnWith_of_lipschitzOnWith_bounded hΩ.isBounded hα1 ?_)
    · rw [hQ_eq x, norm_neg]
      calc ‖(T x).comp (h⁻¹ • (S.J h x - ContinuousLinearMap.id ℝ (Euc m)))‖
          ≤ ‖T x‖ * ‖h⁻¹ • (S.J h x - ContinuousLinearMap.id ℝ (Euc m))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (B_DΨ : ℝ) * (B_qJ : ℝ) :=
            mul_le_mul (hDΨ_b x (subset_closure hx)) (hqJ_b x (subset_closure hx))
              (norm_nonneg _) (NNReal.coe_nonneg _)
        _ = (B_Q : ℝ) := by push_cast [B_Q]; rfl
    · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [dist_eq_norm, hQ_eq x, hQ_eq y, neg_sub_neg]
      let R : Euc m → (Euc m →L[ℝ] Euc m) :=
        fun z ↦ h⁻¹ • (S.J h z - ContinuousLinearMap.id ℝ (Euc m))
      have hsp : (T y).comp (R y) - (T x).comp (R x) =
          (T y).comp (R y - R x) + (T y - T x).comp (R x) := by
        ext w; simp [ContinuousLinearMap.comp_apply, _root_.sub_apply]
      rw [hsp]
      have h1 := hqJ_l.dist_le_mul y (subset_closure hy) x (subset_closure hx)
      have h2 := hDΨ_l.dist_le_mul y (subset_closure hy) x (subset_closure hx)
      rw [dist_eq_norm, dist_comm] at h1 h2
      calc ‖(T y).comp (R y - R x) + (T y - T x).comp (R x)‖
          ≤ ‖(T y).comp (R y - R x)‖ + ‖(T y - T x).comp (R x)‖ := norm_add_le _ _
        _ ≤ ‖T y‖ * ‖R y - R x‖ + ‖T y - T x‖ * ‖R x‖ :=
            add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
              (ContinuousLinearMap.opNorm_comp_le _ _)
        _ ≤ (B_DΨ : ℝ) * ((L_qJ : ℝ) * dist x y) + ((L_DΨ : ℝ) * dist x y) * (B_qJ : ℝ) := by
            gcongr
            · exact hDΨ_b y (subset_closure hy)
            · exact hqJ_b x (subset_closure hx)
        _ = (L_Q : ℝ) * dist x y := by push_cast [L_Q]; ring
  have hHΨ_loc : LocalCkHolder 0 α B_qD2Ψ K_HΨ HΨ Ω :=
    localCkHolder_zero_of_bound_holder hα (fun x hx ↦ hqD2_b x (subset_closure hx))
      (holderOnWith_of_lipschitzOnWith_bounded hΩ.isBounded hα1 (hqD2_l.mono subset_closure))
  obtain ⟨hD2u_s, hD1u_s⟩ := localCkHolder_zero_derivs_shift hΩ.isOpen hΩ.isBounded hΩ.convex hα hα1
    (S.mapsTo_Ω h hh) (hΨ_lip.mono subset_closure) u
  have he_norm : ∀ i : Fin (m + 1), ‖EuclideanSpace.single i (1 : ℝ)‖₊ = 1 := fun i ↦ by
    rw [← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one]; simp [PiLp.norm_single]
  have he_loc : ∀ i : Fin (m + 1),
      LocalCkHolder 0 α 1 0 (fun _ : Euc m ↦ EuclideanSpace.single i (1 : ℝ)) Ω := fun i ↦ by
    simpa only [he_norm i] using LocalCkHolder.const 0 α (EuclideanSpace.single i (1 : ℝ)) Ω
  -- Term 1: `h⁻¹ * (f (Ψ h x) - f x)`
  have hterm1 : LocalCkHolder 0 α (C_dq * B_f) (C_dq * (B_f + K_f))
      (fun x ↦ h⁻¹ * (f.toAmbientFun (S.Ψ h x) - f.toAmbientFun x)) Ω :=
    hCdq f.continuousOn_closure hf h hh hne
  -- Terms 2, 3, 4, 5 for each `(i, j)`
  have hterm_ij : ∀ i j : Fin (m + 1),
      LocalCkHolder 0 α ((c2B + c3B + c4B + c5B) * ‖u‖₊) ((c2K + c3K + c4K + c5K) * ‖u‖₊)
        (fun x ↦
          (h⁻¹ * (E.a (S.Ψ h x) i j - E.a x i j)) *
            fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          E.a x i j *
            (fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                (Q x (EuclideanSpace.single i 1)) (T x (EuclideanSpace.single j 1)) +
              fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                (EuclideanSpace.single i 1) (Q x (EuclideanSpace.single j 1)) +
              fderiv ℝ u.toAmbientFun (S.Ψ h x)
                (HΨ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) Ω := fun i j ↦ by
    have ha0 : LocalCkHolder 0 α M_a K_a (fun x ↦ E.a x i j) Ω :=
      (ha_reg i j).of_succ hΩ.isOpen hΩ.convex hΩ.isBounded hα1
    have hda : LocalCkHolder 0 α (C_dq * M_a) (C_dq * (M_a + M_a))
        (fun x ↦ h⁻¹ * (E.a (S.Ψ h x) i j - E.a x i j)) Ω :=
      hCdq ((E.a_holder i j).continuousOn hα) (ha_reg i j) h hh hne
    have hD2_ij : LocalCkHolder 0 α ‖u‖₊ (‖u‖₊ * L_Ψα)
        (fun x ↦ fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := by
      have h1 := localCkHolder_zero_clm_apply hα hD2u_s (he_loc i)
      have h2 := localCkHolder_zero_clm_apply hα h1 (he_loc j)
      simpa only [mul_one, mul_zero, zero_add] using h2
    have h2 : LocalCkHolder 0 α (c2B * ‖u‖₊) (c2K * ‖u‖₊)
        (fun x ↦ (h⁻¹ * (E.a (S.Ψ h x) i j - E.a x i j)) *
          fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := by
      have h := localCkHolder_zero_mul hα hda hD2_ij
      refine h.mono Subset.rfl le_rfl
        (le_of_eq (by dsimp only [c2K, L_Ψα]; ring))
    have hQi : LocalCkHolder 0 α B_Q K_Q (fun x ↦ Q x (EuclideanSpace.single i 1)) Ω := by
      simpa only [mul_one, mul_zero, zero_add] using
        localCkHolder_zero_clm_apply hα hQ_loc (he_loc i)
    have hQj : LocalCkHolder 0 α B_Q K_Q (fun x ↦ Q x (EuclideanSpace.single j 1)) Ω := by
      simpa only [mul_one, mul_zero, zero_add] using
        localCkHolder_zero_clm_apply hα hQ_loc (he_loc j)
    have hTj : LocalCkHolder 0 α B_DΨ K_T (fun x ↦ T x (EuclideanSpace.single j 1)) Ω := by
      simpa only [mul_one, mul_zero, zero_add] using
        localCkHolder_zero_clm_apply hα hT_loc (he_loc j)
    have hHΨij : LocalCkHolder 0 α B_qD2Ψ K_HΨ
        (fun x ↦ HΨ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) Ω := by
      have h1 := localCkHolder_zero_clm_apply hα hHΨ_loc (he_loc i)
      have h2' := localCkHolder_zero_clm_apply hα h1 (he_loc j)
      simpa only [mul_one, mul_zero, zero_add] using h2'
    have h3 : LocalCkHolder 0 α (c3B * ‖u‖₊) (c3K * ‖u‖₊)
        (fun x ↦ E.a x i j * (fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
          (Q x (EuclideanSpace.single i 1)) (T x (EuclideanSpace.single j 1)))) Ω := by
      have h3_1 := localCkHolder_zero_clm_apply hα hD2u_s hQi
      have h3_2 := localCkHolder_zero_clm_apply hα h3_1 hTj
      have h3_3 := localCkHolder_zero_mul hα ha0 h3_2
      refine h3_3.mono Subset.rfl
        (le_of_eq (by dsimp only [c3B, t3_2B, t3_1B]; ring))
        (le_of_eq (by dsimp only [c3K, t3_2K, t3_2B, t3_1K, t3_1B, L_Ψα]; ring))
    have h4 : LocalCkHolder 0 α (c4B * ‖u‖₊) (c4K * ‖u‖₊)
        (fun x ↦ E.a x i j * (fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
          (EuclideanSpace.single i 1) (Q x (EuclideanSpace.single j 1)))) Ω := by
      have h4_1 : LocalCkHolder 0 α ‖u‖₊ (‖u‖₊ * L_Ψα)
          (fun x ↦ fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x) (EuclideanSpace.single i 1)) Ω := by
        simpa only [mul_one, mul_zero, zero_add] using
          localCkHolder_zero_clm_apply hα hD2u_s (he_loc i)
      have h4_2 := localCkHolder_zero_clm_apply hα h4_1 hQj
      have h4_3 := localCkHolder_zero_mul hα ha0 h4_2
      refine h4_3.mono Subset.rfl
        (le_of_eq (by dsimp only [c4B, t4_1B]; ring))
        (le_of_eq (by dsimp only [c4K, t4_1K, t4_1B, L_Ψα]; ring))
    have h5 : LocalCkHolder 0 α (c5B * ‖u‖₊) (c5K * ‖u‖₊)
        (fun x ↦ E.a x i j * (fderiv ℝ u.toAmbientFun (S.Ψ h x)
          (HΨ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) Ω := by
      have h5_1 := localCkHolder_zero_clm_apply hα hD1u_s hHΨij
      have h5_2 := localCkHolder_zero_mul hα ha0 h5_1
      refine h5_2.mono Subset.rfl
        (le_of_eq (by dsimp only [c5B, t5_1B]; ring))
        (le_of_eq (by dsimp only [c5K, t5_1K, t5_1B, D]; ring))
    have hcomb := h2.sub hΩ.isOpen ((h3.add hΩ.isOpen h4).add hΩ.isOpen h5)
    refine (hcomb.congr hΩ.isOpen fun x _ ↦ by ring).mono Subset.rfl
      (le_of_eq (by ring)) (le_of_eq (by ring))
  -- Sum over `(i, j)` and add Term 1
  have hsum_loc : LocalCkHolder 0 α (cU_B * ‖u‖₊) (cU_K * ‖u‖₊)
      (fun x ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        ((h⁻¹ * (E.a (S.Ψ h x) i j - E.a x i j)) *
            fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          E.a x i j *
            (fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                (Q x (EuclideanSpace.single i 1)) (T x (EuclideanSpace.single j 1)) +
              fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                (EuclideanSpace.single i 1) (Q x (EuclideanSpace.single j 1)) +
              fderiv ℝ u.toAmbientFun (S.Ψ h x)
                (HΨ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))))) Ω := by
    have h1 := LocalCkHolder.sum Finset.univ hΩ.isOpen fun i _ ↦
      LocalCkHolder.sum Finset.univ hΩ.isOpen fun j _ ↦ hterm_ij i j
    refine h1.mono Subset.rfl ?_ ?_
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        cU_B, N_dim]
      exact le_of_eq (by ring)
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        cU_K, N_dim]
      exact le_of_eq (by ring)
  have htot := hterm1.add hΩ.isOpen hsum_loc
  -- Verify pointwise equality `Lq.toAmbientFun = RHS` on `Ω`
  have hLq_eq : EqOn Lq.toAmbientFun
      (fun x ↦ h⁻¹ * (f.toAmbientFun (S.Ψ h x) - f.toAmbientFun x) +
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          ((h⁻¹ * (E.a (S.Ψ h x) i j - E.a x i j)) *
              fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
            E.a x i j *
              (fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                  (Q x (EuclideanSpace.single i 1)) (T x (EuclideanSpace.single j 1)) +
                fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                  (EuclideanSpace.single i 1) (Q x (EuclideanSpace.single j 1)) +
                fderiv ℝ u.toAmbientFun (S.Ψ h x)
                  (HΨ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))))) Ω := by
    intro x hx
    have hΨx : S.Ψ h x ∈ Ω := S.mapsTo_Ω h hh hx
    have hLq_x : Lq.toAmbientFun x = -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a x i j * fderiv ℝ (fderiv ℝ q.toAmbientFun) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      rw [Lq.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
        nonDivOpCLM_apply_mem hΩ.isBounded hΩ.convex hα hα1 E q hx, hb0 x hx, hc0 x hx]
      simp
    have hf_x : f.toAmbientFun x = -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a x i j * fderiv ℝ (fderiv ℝ u.toAmbientFun) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      rw [f.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe,
        nonDivOpCLM_apply_mem hΩ.isBounded hΩ.convex hα hα1 E u hx, hb0 x hx, hc0 x hx]
      simp
    have hf_Ψx : f.toAmbientFun (S.Ψ h x) = -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a (S.Ψ h x) i j * fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      rw [f.toAmbientFun_of_mem (subset_closure hΨx), DomainCkHolderSpace.toFun_eq_coe,
        nonDivOpCLM_apply_mem hΩ.isBounded hΩ.convex hα hα1 E u hΨx, hb0 _ hΨx, hc0 _ hΨx]
      simp
    have hq_ev : q.toAmbientFun =ᶠ[𝓝 x] fun y ↦ h⁻¹ • (v.toAmbientFun y - u.toAmbientFun y) := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      rw [q.toAmbientFun_of_mem (subset_closure hy), DomainCkHolderSpace.toFun_eq_coe,
        shiftDiffQuot_apply, v.toAmbientFun_of_mem (subset_closure hy),
        DomainCkHolderSpace.toFun_eq_coe, shiftComp_apply,
        u.toAmbientFun_of_mem (subset_closure hy), DomainCkHolderSpace.toFun_eq_coe, smul_eq_mul]
    have hv_ev : v.toAmbientFun =ᶠ[𝓝 x] u.toAmbientFun ∘ S.Ψ h := by
      filter_upwards [hΩ.isOpen.mem_nhds hx] with y hy
      exact shiftComp_toAmbientFun_of_mem hΩ hα hα1 S hh u (subset_closure hy)
    have hD2q : fderiv ℝ (fderiv ℝ q.toAmbientFun) x =
        h⁻¹ • (fderiv ℝ (fderiv ℝ v.toAmbientFun) x - fderiv ℝ (fderiv ℝ u.toAmbientFun) x) := by
      have hfd1 : fderiv ℝ q.toAmbientFun =ᶠ[𝓝 x]
          h⁻¹ • (fderiv ℝ v.toAmbientFun - fderiv ℝ u.toAmbientFun) := by
        filter_upwards [hq_ev.eventuallyEq_nhds, hΩ.isOpen.mem_nhds hx] with y hy_eq hy
        rw [hy_eq.fderiv_eq]
        have hvd : DifferentiableAt ℝ v.toAmbientFun y :=
          ((v.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero y hy).differentiableAt
            (hΩ.isOpen.mem_nhds hy)
        have hud : DifferentiableAt ℝ u.toAmbientFun y :=
          ((u.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero y hy).differentiableAt
            (hΩ.isOpen.mem_nhds hy)
        change fderiv ℝ (h⁻¹ • (v.toAmbientFun - u.toAmbientFun)) y =
          h⁻¹ • (fderiv ℝ v.toAmbientFun y - fderiv ℝ u.toAmbientFun y)
        rw [fderiv_const_smul (hvd.sub hud), fderiv_sub hvd hud]
      have hvd2 : DifferentiableAt ℝ (fderiv ℝ v.toAmbientFun) x :=
        ((v.contDiffOn.fderiv_of_isOpen hΩ.isOpen
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero x
          hx).differentiableAt (hΩ.isOpen.mem_nhds hx)
      have hud2 : DifferentiableAt ℝ (fderiv ℝ u.toAmbientFun) x :=
        ((u.contDiffOn.fderiv_of_isOpen hΩ.isOpen
          (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableOn one_ne_zero x
          hx).differentiableAt (hΩ.isOpen.mem_nhds hx)
      rw [hfd1.fderiv_eq, fderiv_const_smul (hvd2.sub hud2), fderiv_sub hvd2 hud2]
    have hD2v : fderiv ℝ (fderiv ℝ v.toAmbientFun) x =
        pullbackHess m (fderiv ℝ u.toAmbientFun (S.Ψ h x))
          (fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x))
          (fderiv ℝ (S.Ψ h) x) (fderiv ℝ (fderiv ℝ (S.Ψ h)) x) := by
      rw [hv_ev.fderiv.fderiv_eq]
      exact fderiv_fderiv_comp_eq_pullbackHess hΩ.isOpen hΩ.isOpen u.contDiffOn
        ((S.contDiff_Ψ (S.mem_Ioo_of_mem_Icc hh)).contDiffOn.of_le (by norm_num))
        (S.mapsTo_Ω h hh) hx
    dsimp only
    rw [hLq_x, hf_x, hf_Ψx]
    have hstep_ij : ∀ i j : Fin (m + 1),
        -E.a x i j * fderiv ℝ (fderiv ℝ q.toAmbientFun) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        h⁻¹ * (-E.a (S.Ψ h x) i j * fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          -E.a x i j * fderiv ℝ (fderiv ℝ u.toAmbientFun) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        ((h⁻¹ * (E.a (S.Ψ h x) i j - E.a x i j)) *
            fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
          E.a x i j *
            (fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                (Q x (EuclideanSpace.single i 1)) (T x (EuclideanSpace.single j 1)) +
              fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                (EuclideanSpace.single i 1) (Q x (EuclideanSpace.single j 1)) +
              fderiv ℝ u.toAmbientFun (S.Ψ h x)
                (HΨ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) := fun i j ↦ by
      rw [hD2q, hD2v]
      simp only [_root_.smul_apply, _root_.sub_apply, smul_eq_mul, pullbackHess_apply]
      have hQi_eq : Q x (EuclideanSpace.single i 1) =
          h⁻¹ • (T x (EuclideanSpace.single i 1) - EuclideanSpace.single i 1) := by
        simp [Q, T]
      have hQj_eq : Q x (EuclideanSpace.single j 1) =
          h⁻¹ • (T x (EuclideanSpace.single j 1) - EuclideanSpace.single j 1) := by
        simp [Q, T]
      have hHΨ_eq : HΨ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
          h⁻¹ • (fderiv ℝ (fderiv ℝ (S.Ψ h)) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) := by
        simp [HΨ]
      rw [hQi_eq, hQj_eq, hHΨ_eq]
      simp only [map_smul, map_sub, _root_.smul_apply, _root_.sub_apply, smul_eq_mul]
      change _ = _
      dsimp only [T]
      ring
    calc -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            E.a x i j * fderiv ℝ (fderiv ℝ q.toAmbientFun) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
        = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            -E.a x i j * fderiv ℝ (fderiv ℝ q.toAmbientFun) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
          simp only [← Finset.sum_neg_distrib, neg_mul]
      _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            (h⁻¹ * (-E.a (S.Ψ h x) i j * fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
              -E.a x i j * fderiv ℝ (fderiv ℝ u.toAmbientFun) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
            ((h⁻¹ * (E.a (S.Ψ h x) i j - E.a x i j)) *
                fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
              E.a x i j *
                (fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                    (Q x (EuclideanSpace.single i 1)) (T x (EuclideanSpace.single j 1)) +
                  fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                    (EuclideanSpace.single i 1) (Q x (EuclideanSpace.single j 1)) +
                  fderiv ℝ u.toAmbientFun (S.Ψ h x)
                    (HΨ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))))) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hstep_ij i j
      _ = h⁻¹ * (-∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              E.a (S.Ψ h x) i j * fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
            -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
              E.a x i j * fderiv ℝ (fderiv ℝ u.toAmbientFun) x
                (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            ((h⁻¹ * (E.a (S.Ψ h x) i j - E.a x i j)) *
                fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                  (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
              E.a x i j *
                (fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                    (Q x (EuclideanSpace.single i 1)) (T x (EuclideanSpace.single j 1)) +
                  fderiv ℝ (fderiv ℝ u.toAmbientFun) (S.Ψ h x)
                    (EuclideanSpace.single i 1) (Q x (EuclideanSpace.single j 1)) +
                  fderiv ℝ u.toAmbientFun (S.Ψ h x)
                    (HΨ x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
            ← Finset.sum_neg_distrib, neg_mul]
  have hLq_loc := htot.congr hΩ.isOpen hLq_eq
  have hbound := norm_domainC0Holder_le_of_localCkHolder hΩ.isOpen Lq hLq_loc
  refine hbound.trans ?_
  dsimp only [C_comm]
  push_cast
  have h1 : 0 ≤ ‖u‖ := norm_nonneg u
  have h2 : 0 ≤ (B_f : ℝ) := NNReal.coe_nonneg B_f
  have h3 : 0 ≤ (K_f : ℝ) := NNReal.coe_nonneg K_f
  have h4 : 0 ≤ (cU_B : ℝ) := NNReal.coe_nonneg cU_B
  have h5 : 0 ≤ (cU_K : ℝ) := NNReal.coe_nonneg cU_K
  have h6 : 0 ≤ (C_dq : ℝ) := NNReal.coe_nonneg C_dq
  nlinarith

end Commutator

/-! ## Section 2: General `C^{k+1,α} → C^{k+2,α}` patching from finite shift derivatives -/

section ShiftPatching

/-- Linear-in-`(B, K)` wrapper around `LocalCkHolder.comp_succ` via unit scaling. -/
private lemma localCkHolder_comp_succ_linear {m k : ℕ} {α L_Φ B_Φ K_Φ : ℝ≥0}
    {W W' : Set (Euc m)} (hW_open : IsOpen W) (hW_conv : Convex ℝ W)
    (hW_bdd : Bornology.IsBounded W) (hW'_open : IsOpen W') (hα1 : α ≤ 1)
    {Φ : Euc m → Euc m} (hmaps : MapsTo Φ W W') (hΦ_lip : LipschitzOnWith L_Φ Φ W)
    (hΦ_cd : ContDiffOn ℝ (k + 1) Φ W) (hDΦ : LocalCkHolder k α B_Φ K_Φ (fderiv ℝ Φ) W) :
    ∃ C_c : ℝ≥0, ∀ {B K : ℝ≥0} {f : Euc m → ℝ},
      LocalCkHolder (k + 1) α B K f W' →
      LocalCkHolder (k + 1) α (C_c * (B + K)) (C_c * (B + K)) (f ∘ Φ) W := by
  let D : ℝ≥0 := (Metric.diam W).toNNReal ^ ((1 : ℝ) - α)
  let inner := compBound D α L_Φ B_Φ k 1 1
  let prod := bilinBound D 1 k inner.1 inner.2 B_Φ K_Φ
  let C_c : ℝ≥0 := max (max 1 prod.1) prod.2
  refine ⟨C_c, fun {B K f} hf ↦ ?_⟩
  let N : ℝ≥0 := B + K
  rcases eq_or_ne N 0 with hN0 | hN_ne
  · have hB0 : B = 0 := by
      have : B ≤ N := le_self_add
      exact le_antisymm (this.trans_eq hN0) zero_le
    have hf0 : EqOn (f ∘ Φ) (fun _ ↦ (0 : ℝ)) W := fun z hz ↦ by
      have hle := hf.norm_le 0 (Nat.zero_le _) (Φ z) (hmaps hz)
      rw [norm_iteratedFDeriv_zero, hB0, NNReal.coe_zero] at hle
      exact norm_le_zero_iff.1 hle
    have hconst := (LocalCkHolder.const (k + 1) α (0 : ℝ) W).congr hW_open hf0
    change LocalCkHolder (k + 1) α (C_c * N) (C_c * N) (f ∘ Φ) W
    rw [hN0, mul_zero]
    simpa only [nnNorm_zero] using hconst
  · have hN_pos : (0 : ℝ) < (N : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hN_ne)
    let invN : ℝ := (N : ℝ)⁻¹
    have hnn_invN : ‖invN‖₊ = N⁻¹ := by
      rw [← NNReal.coe_inj, coe_nnNorm, Real.norm_of_nonneg (inv_nonneg.2 hN_pos.le),
        NNReal.coe_inv]
    have hle1 : ∀ X : ℝ≥0, X ≤ N → ‖invN‖₊ * X ≤ 1 := fun X hX ↦ by
      rw [hnn_invN]
      exact (mul_le_mul_of_nonneg_left hX zero_le).trans (by rw [inv_mul_cancel₀ hN_ne])
    have hf' : LocalCkHolder (k + 1) α 1 1 (fun x ↦ invN • f x) W' :=
      (hf.const_smul hW'_open invN).mono Subset.rfl (hle1 B le_self_add) (hle1 K le_add_self)
    have hcomp : LocalCkHolder (k + 1) α C_c C_c ((fun x ↦ invN • f x) ∘ Φ) W :=
      (Sb.LocalCkHolder.comp_succ hW_open hW_conv hW_bdd hW'_open hα1
        hmaps hΦ_lip hΦ_cd hDΦ hf').mono Subset.rfl (le_max_left _ _) (le_max_right _ _)
    have hres := hcomp.const_smul hW_open (N : ℝ)
    have hnnN : ‖(N : ℝ)‖₊ = N := by
      rw [← NNReal.coe_inj, coe_nnNorm, Real.norm_of_nonneg N.coe_nonneg]
    rw [hnnN, mul_comm N C_c] at hres
    refine hres.congr hW_open fun z _ ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, invN, mul_inv_cancel_left₀ hN_pos.ne']

/-- Local interior or boundary regularity patch around a single point `x₀ ∈ closure Ω`:
produces `r_x > 0`, `m + 1` shift families, and a constant `C_x` controlling the
`LocalCkHolder (k + 2) α` norm on `ball x₀ r_x ∩ Ω` linearly in `(B_u, K_u, B_d, K_d, B_g, K_g)`. -/
private lemma exists_local_shift_patch {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    {Ω : Set (Euc m)} (hΩ : IsUniformlyConvexDomainOfClass 5 Ω)
    {α : ℝ≥0} (hα1 : α ≤ 1) {lam : ℝ} (hlam : 0 < lam) (M_a : ℝ≥0)
    {x₀ : Euc m} (hx₀ : x₀ ∈ closure Ω) :
    ∃ (r_x : ℝ) (_ : 0 < r_x) (S_x : Fin (m + 1) → DomainShiftFamily m Ω) (C_x : ℝ≥0),
      ∀ {a : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {u g : Euc m → ℝ} {B_u K_u B_d K_d B_g K_g : ℝ≥0},
        (∀ x ∈ Ω, ∀ ξ : Euc m, lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) →
        (∀ i j, LocalCkHolder k α M_a M_a (fun x ↦ a x i j) Ω) →
        LocalCkHolder (k + 1) α B_u K_u u Ω →
        LocalCkHolder k α B_g K_g g Ω →
        (∀ x ∈ Ω, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = g x) →
        (∀ p : Fin (m + 1), LocalCkHolder (k + 1) α B_d K_d
          (fun x ↦ fderiv ℝ u x ((S_x p).X x)) Ω) →
        LocalCkHolder (k + 2) α
          (C_x * (B_u + K_u + B_d + K_d + B_g + K_g))
          (C_x * (B_u + K_u + B_d + K_d + B_g + K_g))
          u (ball x₀ r_x ∩ Ω) := by
  by_cases hxΩ : x₀ ∈ Ω
  · obtain ⟨r_op, hr_op, hball⟩ := Metric.isOpen_iff.1 hΩ.isOpen x₀ hxΩ
    let r_x : ℝ := r_op / 4
    have hr_x : 0 < r_x := by positivity
    have hcb_sub : closedBall x₀ (2 * r_x) ⊆ Ω :=
      (closedBall_subset_ball (by dsimp only [r_x]; linarith)).trans hball
    have hball_eq : ball x₀ r_x ∩ Ω = ball x₀ r_x :=
      inter_eq_left.2 ((ball_subset_closedBall.trans (closedBall_subset_closedBall
        (by linarith))).trans hcb_sub)
    choose S_x hS_x using fun p : Fin (m + 1) ↦
      exists_interior_domainShiftFamily hΩ.isOpen hr_x hcb_sub p
    let C_x : ℝ≥0 := ((m + 1 : ℕ) : ℝ≥0) + 1
    refine ⟨r_x, hr_x, S_x, C_x,
      fun {a u g B_u K_u B_d K_d B_g K_g} _ _ hu _ _ hdir ↦ ?_⟩
    rw [hball_eq]
    have hsub_Ω : ball x₀ r_x ⊆ Ω := hball_eq ▸ inter_subset_right
    have hdiff : DifferentiableOn ℝ u (ball x₀ r_x) :=
      ((hu.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k)).differentiableOn one_ne_zero).mono
        hsub_Ω
    have hB₀ : ∀ x ∈ ball x₀ r_x, ‖u x‖ ≤ (B_u : ℝ) := fun x hx ↦ by
      simpa only [norm_iteratedFDeriv_zero] using hu.norm_le 0 (Nat.zero_le _) x (hsub_Ω hx)
    have hpart : ∀ p : Fin (m + 1), LocalCkHolder (k + 1) α B_d K_d
        (fun x ↦ fderiv ℝ u x (EuclideanSpace.single p 1)) (ball x₀ r_x) := fun p ↦
      ((hdir p).mono hsub_Ω le_rfl le_rfl).congr isOpen_ball fun x hx ↦ by rw [hS_x p x hx]
    have hloc := LocalCkHolder.of_partials isOpen_ball hdiff hB₀ hpart
    refine hloc.mono Subset.rfl ?_ ?_
    · rw [← NNReal.coe_le_coe]; dsimp only [C_x]; push_cast
      have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
      refine max_le ?_ ?_
      · nlinarith [NNReal.coe_nonneg B_u, NNReal.coe_nonneg K_u, NNReal.coe_nonneg B_d,
          NNReal.coe_nonneg K_d, NNReal.coe_nonneg B_g, NNReal.coe_nonneg K_g]
      · nlinarith [NNReal.coe_nonneg B_u, NNReal.coe_nonneg K_u, NNReal.coe_nonneg B_d,
          NNReal.coe_nonneg K_d, NNReal.coe_nonneg B_g, NNReal.coe_nonneg K_g]
    · rw [← NNReal.coe_le_coe]; dsimp only [C_x]; push_cast
      nlinarith [NNReal.coe_nonneg B_u, NNReal.coe_nonneg K_u, NNReal.coe_nonneg B_d,
        NNReal.coe_nonneg K_d, NNReal.coe_nonneg B_g, NNReal.coe_nonneg K_g]
  · have hxfr : x₀ ∈ frontier Ω := ⟨hx₀, by rwa [hΩ.isOpen.interior_eq]⟩
    obtain ⟨c⟩ := exists_graphBoundaryChart hΩ (by norm_num) (by decide) hxfr
    let r₀ : ℝ := c.R / 4
    have hr₀_pos : 0 < r₀ := by positivity [c.R_pos]
    have hr₀_lt : r₀ < c.R := by dsimp only [r₀]; linarith [c.R_pos]
    obtain ⟨r_x, hr_x, C_nrm, _, _, hNrm⟩ :=
      Sb.exists_localCkHolder_of_tangential_and_principal_pde hk1
        (by exact_mod_cast (by omega : k + 3 ≤ 5)) hΩ.isOpen hΩ.convex c hα1 hlam M_a
        hr₀_pos hr₀_lt
    -- Pick a dummy shift family for `p = 0` from `hΩ.nonempty`
    obtain ⟨y₀, hy₀⟩ := hΩ.nonempty
    obtain ⟨r_d, hr_d, hball_d⟩ := Metric.isOpen_iff.1 hΩ.isOpen y₀ hy₀
    obtain ⟨S_dummy, _⟩ := exists_interior_domainShiftFamily hΩ.isOpen (by positivity : 0 < r_d / 4)
      ((closedBall_subset_ball (by linarith)).trans hball_d) 0
    have hex_S : ∀ p : Fin (m + 1), ∃ S : DomainShiftFamily m Ω,
        p ≠ 0 → ∀ z ∈ ball (0 : Euc m) (c.R / 4),
          S.X (c.Φ z) = fderiv ℝ c.Φ z (EuclideanSpace.single p 1) := fun p ↦ by
      by_cases hp : p = 0
      · exact ⟨S_dummy, fun hne ↦ absurd hp hne⟩
      · obtain ⟨S_b, hSb, _⟩ := exists_boundary_domainShiftFamily hΩ c hp
        exact ⟨S_b, fun _ ↦ hSb⟩
    choose S_x hS_x using hex_S
    let W : Set (Euc m) := halfBallOpen m r₀
    let W_amb : Set (Euc m) := c.Φ '' W
    have hW_open : IsOpen W := (halfBallOpen m r₀).isOpen
    have hW_conv : Convex ℝ W := Sb.convex_halfBallOpen
    have hW_bdd : Bornology.IsBounded W := isBounded_ball.subset inter_subset_left
    have hWamb_open : IsOpen W_amb :=
      Sb.GraphBoundaryChart.isOpen_image_halfBallOpen hΩ.isOpen c hr₀_lt.le
    have hWamb_sub_Ω : W_amb ⊆ Ω := by
      rw [show W_amb = c.Φ '' ball 0 r₀ ∩ Ω from
        Sb.GraphBoundaryChart.image_halfBallOpen_eq c hr₀_lt.le]
      exact inter_subset_right
    have hDΦ_cd : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) (fderiv ℝ c.Φ) (ball 0 c.R) :=
      c.contDiffOn_Φ.fderiv_of_isOpen isOpen_ball (by
        have : (k : WithTop ℕ∞) + 1 + 1 ≤ 5 := by exact_mod_cast (by omega : k + 1 + 1 ≤ 5)
        exact this)
    obtain ⟨B_DΦ, K_DΦ, hDΦ_ball⟩ := LocalCkHolder.exists_of_contDiffOn_closedBall (α := α)
      isOpen_ball (closedBall_subset_ball hr₀_lt) hα1 hDΦ_cd
    have hDΦ_W : LocalCkHolder k α B_DΦ K_DΦ (fderiv ℝ c.Φ) W :=
      hDΦ_ball.mono (fun _ hz ↦ hz.1) le_rfl le_rfl
    have hΦ_lip : LipschitzOnWith c.L.toNNReal c.Φ W := by
      refine hW_conv.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le (f' := fderiv ℝ c.Φ)
        (fun z hz ↦ (((c.contDiffOn_Φ.of_le (by norm_num)).differentiableOn one_ne_zero z
          (ball_subset_ball hr₀_lt.le hz.1)).differentiableAt
            (isOpen_ball.mem_nhds (ball_subset_ball hr₀_lt.le hz.1))).hasFDerivAt.hasFDerivWithinAt)
        (fun z hz ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm]
          exact (c.norm_fderiv_Φ_le z (ball_subset_ball hr₀_lt.le hz.1)).trans
            (Real.le_coe_toNNReal _))
    have hΦ_cd : ContDiffOn ℝ (k + 1) c.Φ W :=
      (c.contDiffOn_Φ.of_le (by exact_mod_cast (by omega : k + 1 ≤ 5))).mono
        (fun _ hz ↦ ball_subset_ball hr₀_lt.le hz.1)
    obtain ⟨C_c, hCc⟩ := localCkHolder_comp_succ_linear hW_open hW_conv hW_bdd hWamb_open hα1
      (mapsTo_image c.Φ W) hΦ_lip hΦ_cd hDΦ_W
    let C_x : ℝ≥0 := C_nrm * (2 * C_c + 1)
    refine ⟨r_x, hr_x, S_x, C_x,
      fun {a u g B_u K_u B_d K_d B_g K_g} ha_ell ha_reg hu hg hpde hdir ↦ ?_⟩
    have htang : ∀ p : Fin (m + 1), p ≠ 0 →
        LocalCkHolder (k + 1) α (C_c * (B_d + K_d)) (C_c * (B_d + K_d))
          (fun z ↦ fderiv ℝ (u ∘ c.Φ) z (EuclideanSpace.single p 1)) W := fun p hp ↦ by
      have hcomp := hCc ((hdir p).mono hWamb_sub_Ω le_rfl le_rfl)
      refine hcomp.congr hW_open fun z hz ↦ ?_
      have hΦz : c.Φ z ∈ Ω := hWamb_sub_Ω ⟨z, hz, rfl⟩
      have hud : HasFDerivAt u (fderiv ℝ u (c.Φ z)) (c.Φ z) :=
        (((hu.contDiffOn.of_le (by exact_mod_cast Nat.succ_pos k)).differentiableOn one_ne_zero
          (c.Φ z) hΦz).differentiableAt (hΩ.isOpen.mem_nhds hΦz)).hasFDerivAt
      have hΦd : HasFDerivAt c.Φ (fderiv ℝ c.Φ z) z :=
        (((c.contDiffOn_Φ.of_le (by norm_num)).differentiableOn one_ne_zero z
          (ball_subset_ball hr₀_lt.le hz.1)).differentiableAt
            (isOpen_ball.mem_nhds (ball_subset_ball hr₀_lt.le hz.1))).hasFDerivAt
      rw [(hud.comp z hΦd).fderiv, ContinuousLinearMap.comp_apply, Function.comp_apply,
        hS_x p hp z hz.1]
    have hloc := hNrm (fun x hx ↦ ha_ell x (hWamb_sub_Ω hx))
      (fun i j ↦ (ha_reg i j).mono hWamb_sub_Ω le_rfl le_rfl)
      (hu.mono hWamb_sub_Ω le_rfl le_rfl) htang
      (hg.mono hWamb_sub_Ω le_rfl le_rfl)
      (fun x hx ↦ hpde x (hWamb_sub_Ω hx))
    have hle_b : C_nrm * (B_u + K_u + C_c * (B_d + K_d) + C_c * (B_d + K_d) + B_g + K_g) ≤
        C_x * (B_u + K_u + B_d + K_d + B_g + K_g) := by
      dsimp only [C_x]
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      rw [← NNReal.coe_le_coe]; push_cast
      nlinarith [NNReal.coe_nonneg C_c, NNReal.coe_nonneg B_u, NNReal.coe_nonneg K_u,
        NNReal.coe_nonneg B_d, NNReal.coe_nonneg K_d, NNReal.coe_nonneg B_g,
        NNReal.coe_nonneg K_g]
    exact hloc.mono Subset.rfl hle_b hle_b

/-- **Global patching from finitely many shift-derivative bounds** (`1 ≤ k ≤ 2`):
there exists a finite family `S : ι → DomainShiftFamily m Ω` and constant `C_patch > 0`
(depending only on `(Ω, k, α, lam, M_a)`) such that any `LocalCkHolder (k + 1) α` solution `u`
of `∑ a_{ij} ∂_{ij} u = g` whose directional derivatives `x ↦ Du(x)((S idx).X x)` lie in
`LocalCkHolder (k + 1) α B_d K_d` lifts to `DomainCkHolderSpace (k + 2) α` with a linear bound. -/
theorem exists_domainCkHolder_of_shift_derivs {m k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α ≤ 1)
    {lam : ℝ} (hlam : 0 < lam) (M_a : ℝ≥0) :
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → DomainShiftFamily m Ω) (C_patch : ℝ),
      0 < C_patch ∧
      ∀ {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {B_u K_u B_d K_d B_g K_g : ℝ≥0},
        (∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin (m + 1)),
          lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ) →
        (∀ i j, LocalCkHolder k α M_a M_a (fun x ↦ a x i j) Ω) →
        LocalCkHolder (k + 1) α B_u K_u u Ω →
        LocalCkHolder k α B_g K_g g Ω →
        (∀ x ∈ Ω, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          a x i j * fderiv ℝ (fderiv ℝ u) x
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = g x) →
        (∀ idx : ι, LocalCkHolder (k + 1) α B_d K_d
          (fun x ↦ fderiv ℝ u x ((S idx).X x)) Ω) →
        ∃ v : DomainCkHolderSpace (k + 2) α ⟨Ω, hΩ.isOpen⟩ ℝ,
          (∀ x (hx : x ∈ Ω), v ⟨x, subset_closure hx⟩ = u x) ∧
          ‖v‖ ≤ C_patch *
            ((B_u : ℝ) + (K_u : ℝ) + (B_d : ℝ) + (K_d : ℝ) + (B_g : ℝ) + (K_g : ℝ)) := by
  choose rad hrad_pos S_pt C_pt hC_pt using fun x : closure Ω ↦
    exists_local_shift_patch hk1 hk2 hΩ hα1 hlam M_a x.property
  have hcover : closure Ω ⊆ ⋃ x : closure Ω, ball x.val (rad x) := fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hrad_pos ⟨x, hx⟩)⟩
  obtain ⟨s, hs_cov⟩ := hΩ.isBounded.isCompact_closure.elim_finite_subcover
    (fun x : closure Ω ↦ ball x.val (rad x)) (fun _ ↦ isOpen_ball) hcover
  obtain ⟨C_cov, hC_cov_pos, hpatch⟩ := exists_domainCkHolder_of_local_cover (k := k + 2) hΩ hα s
    (fun x ↦ x.val) rad hs_cov
  let C_loc : ℝ≥0 := s.sup C_pt
  let C_patch : ℝ := C_cov * (2 * (C_loc : ℝ)) + 1
  refine ⟨s × Fin (m + 1), inferInstance, fun idx ↦ S_pt idx.1.val idx.2, C_patch,
    by positivity, fun {a u g B_u K_u B_d K_d B_g K_g} ha_ell ha_reg hu hg hpde hdir ↦ ?_⟩
  let N : ℝ≥0 := B_u + K_u + B_d + K_d + B_g + K_g
  have hloc_all : ∀ x ∈ s, LocalCkHolder (k + 2) α (C_loc * N) (C_loc * N) u
      (ball x.val (rad x) ∩ Ω) := fun x hx ↦ by
    have hx_loc := hC_pt x ha_ell ha_reg hu hg hpde fun p ↦ hdir (⟨x, hx⟩, p)
    have hCle : C_pt x ≤ C_loc := Finset.le_sup (f := C_pt) hx
    exact hx_loc.mono Subset.rfl
      (mul_le_mul_of_nonneg_right hCle zero_le) (mul_le_mul_of_nonneg_right hCle zero_le)
  obtain ⟨v, hv_eq, hv_norm⟩ := hpatch hloc_all
  refine ⟨v, hv_eq, hv_norm.trans ?_⟩
  dsimp only [C_patch, N]
  push_cast
  have hN_nn : 0 ≤ (B_u : ℝ) + (K_u : ℝ) + (B_d : ℝ) + (K_d : ℝ) + (B_g : ℝ) + (K_g : ℝ) := by
    positivity [NNReal.coe_nonneg B_u, NNReal.coe_nonneg K_u, NNReal.coe_nonneg B_d,
      NNReal.coe_nonneg K_d, NNReal.coe_nonneg B_g, NNReal.coe_nonneg K_g]
  nlinarith

end ShiftPatching

/-! ## Section 3: Global `C^{2,α} → C^{3,α}` Schauder regularity -/

section ThirdOrderSchauder

/-- **Global `C^{2,α}` directional-derivative regularity** for zero-boundary solutions of
principal-part elliptic equations `L_E u = f` with `C^{1,α}` coefficients and `C^{1,α}` forcing. -/
theorem exists_directionalDeriv_c2alpha_of_c2alpha_zero {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam : ℝ} (hlam : 0 < lam) (M M_a : ℝ≥0) (S : DomainShiftFamily m Ω) :
    ∃ C_dir : ℝ, 0 < C_dir ∧
      ∀ (E : EllipticCoeffs m α Ω),
        lam ≤ E.lam → E.Lam ≤ Lam → E.M ≤ M →
        (∀ x ∈ Ω, E.b x = 0) →
        (∀ x ∈ Ω, E.c x = 0) →
        (∀ i j, LocalCkHolder 1 α M_a M_a (fun x ↦ E.a x i j) Ω) →
        ∀ (u : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ)
          (B_f K_f : ℝ≥0),
          LocalCkHolder 1 α B_f K_f
            (nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E u).toAmbientFun Ω →
          ∃ q : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ,
            ‖q.val‖ ≤ C_dir * ((B_f : ℝ) + (K_f : ℝ)) ∧
            ∀ x (hx : x ∈ Ω),
              q.val ⟨x, subset_closure hx⟩ = fderiv ℝ u.val.toAmbientFun x (S.X x) := by
  obtain ⟨C₀, hC₀_pos, hSch⟩ := exists_global_schauder_bound_zero hΩ hα hα1 (Lam := Lam) hlam M
  obtain ⟨C_comm, hC_comm_pos, hComm⟩ :=
    exists_norm_nonDivOpCLM_shiftDiffQuot_bound hΩ hα hα1.le S M_a
  let C_dir : ℝ := C₀ * C_comm * (C₀ * (1 + (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α)) + 1)
  refine ⟨C_dir, by positivity, fun E hElam hELam hEM hb0 hc0 ha_reg u B_f K_f hf ↦ ?_⟩
  let f := nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E u
  have hf0 : LocalCkHolder 0 α B_f (B_f * (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α))
      f.toAmbientFun Ω :=
    hf.of_succ hΩ.isOpen hΩ.convex hΩ.isBounded hα1.le
  have hf_norm : ‖f‖ ≤ (1 + (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α)) *
      ((B_f : ℝ) + (K_f : ℝ)) := by
    have h1 := norm_domainC0Holder_le_of_localCkHolder hΩ.isOpen f hf0
    push_cast at h1 ⊢
    nlinarith [NNReal.coe_nonneg B_f, NNReal.coe_nonneg K_f,
      Real.rpow_nonneg (NNReal.coe_nonneg (Metric.diam Ω).toNNReal) ((1 : ℝ) - (α : ℝ))]
  have hu_norm : ‖u.val‖ ≤ C₀ * (1 + (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α)) *
      ((B_f : ℝ) + (K_f : ℝ)) := by
    have h1 := hSch E hElam hELam hEM u
    calc ‖u.val‖ ≤ C₀ * ‖f‖ := h1
      _ ≤ C₀ * ((1 + (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α)) * ((B_f : ℝ) + (K_f : ℝ))) :=
          mul_le_mul_of_nonneg_left hf_norm hC₀_pos.le
      _ = C₀ * (1 + (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α)) * ((B_f : ℝ) + (K_f : ℝ)) := by
          ring
  have hdq_bound : ∀ (h : ℝ) (hh : h ∈ Ioo 0 S.h0),
      ‖shiftDiffQuot hΩ hα hα1.le S ⟨by linarith [hh.1, S.h0_pos], hh.2.le⟩ u.val‖ ≤
        C_dir * ((B_f : ℝ) + (K_f : ℝ)) := fun h hh ↦ by
    let hhcc : h ∈ Icc (-S.h0) S.h0 := ⟨by linarith [hh.1, S.h0_pos], hh.2.le⟩
    let qh : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ :=
      ⟨shiftDiffQuot hΩ hα hα1.le S hhcc u.val, shiftDiffQuot_mem_zeroBoundary hΩ hα hα1.le S hhcc
          u⟩
    have h1 := hSch E hElam hELam hEM qh
    rw [nonDivZeroCLM_apply] at h1
    have hf' : LocalCkHolder 1 α B_f K_f
        (nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E u.val).toAmbientFun Ω := by
      simpa only [nonDivZeroCLM_apply] using hf
    have h2 := hComm E hb0 hc0 ha_reg u.val B_f K_f hf' h hhcc hh.1.ne'
    calc ‖qh.val‖ ≤ C₀ * ‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E qh.val‖ := h1
      _ ≤ C₀ * (C_comm * (‖u.val‖ + (B_f : ℝ) + (K_f : ℝ))) :=
          mul_le_mul_of_nonneg_left h2 hC₀_pos.le
      _ ≤ C_dir * ((B_f : ℝ) + (K_f : ℝ)) := by
          dsimp only [C_dir]
          have hmul : 0 ≤ C₀ * C_comm := mul_nonneg hC₀_pos.le hC_comm_pos.le
          nlinarith [hu_norm]
  obtain ⟨q, hq_norm, hq_eq, hq_zero⟩ := exists_directionalDeriv_in_c2Alpha_of_diffQuot_bound
    hΩ hα hα1 S u.val (by positivity [NNReal.coe_nonneg B_f, NNReal.coe_nonneg K_f]) hdq_bound
  exact ⟨⟨q, hq_zero u.property⟩, hq_norm, hq_eq⟩

/-- **Global `C^{2,α} → C^{3,α}` Schauder regularity (zero boundary values)**:
every zero-boundary `C^{2,α}` solution of `L_E u = f` (`E.b = 0`, `E.c = 0`, `a_{ij} ∈ C^{1,α}`,
`f ∈ C^{1,α}`) belongs to `zeroBoundarySubmodule 3 α` with a uniform linear a priori bound. -/
theorem exists_c3alpha_of_c2alpha_zero {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam : ℝ} (hlam : 0 < lam) (M M_a : ℝ≥0) :
    ∃ C₃ : ℝ, 0 < C₃ ∧
      ∀ (E : EllipticCoeffs m α Ω),
        lam ≤ E.lam → E.Lam ≤ Lam → E.M ≤ M →
        (∀ x ∈ Ω, E.b x = 0) →
        (∀ x ∈ Ω, E.c x = 0) →
        (∀ i j, LocalCkHolder 1 α M_a M_a (fun x ↦ E.a x i j) Ω) →
        ∀ (u : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ)
          (B_f K_f : ℝ≥0),
          LocalCkHolder 1 α B_f K_f
            (nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E u).toAmbientFun Ω →
          ∃ u₃ : DomainCkHolderSpace.zeroBoundarySubmodule 3 α ⟨Ω, hΩ.isOpen⟩ ℝ,
            (∀ x (hx : x ∈ closure Ω), u₃.val ⟨x, hx⟩ = u.val ⟨x, hx⟩) ∧
            ‖u₃.val‖ ≤ C₃ * ((B_f : ℝ) + (K_f : ℝ)) := by
  obtain ⟨ι, hfin, S, C_patch, hC_patch_pos, hpatch⟩ :=
    exists_domainCkHolder_of_shift_derivs (k := 1) le_rfl (by norm_num) hΩ hα hα1.le hlam M_a
  obtain ⟨C₀, hC₀_pos, hSch⟩ := exists_global_schauder_bound_zero hΩ hα hα1 (Lam := Lam) hlam M
  choose C_dir hC_dir_pos hDir using fun idx : ι ↦
    exists_directionalDeriv_c2alpha_of_c2alpha_zero hΩ hα hα1 (Lam := Lam) hlam M M_a (S idx)
  let C_d : ℝ≥0 := Finset.univ.sup (fun idx : ι ↦ (C_dir idx).toNNReal)
  let D_fac : ℝ := 1 + (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α)
  let C_u : ℝ := C₀ * D_fac
  let C₃ : ℝ := C_patch * (2 * C_u + 2 * (C_d : ℝ) + 1) + 1
  refine ⟨C₃, by positivity, fun E hElam hELam hEM hb0 hc0 ha_reg u B_f K_f hf ↦ ?_⟩
  let f := nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E u
  have hf0 : LocalCkHolder 0 α B_f (B_f * (Metric.diam Ω).toNNReal ^ ((1 : ℝ) - α))
      f.toAmbientFun Ω :=
    hf.of_succ hΩ.isOpen hΩ.convex hΩ.isBounded hα1.le
  have hf_norm : ‖f‖ ≤ D_fac * ((B_f : ℝ) + (K_f : ℝ)) := by
    have h1 := norm_domainC0Holder_le_of_localCkHolder hΩ.isOpen f hf0
    dsimp only [D_fac]; push_cast at h1 ⊢
    nlinarith [NNReal.coe_nonneg B_f, NNReal.coe_nonneg K_f,
      Real.rpow_nonneg (NNReal.coe_nonneg (Metric.diam Ω).toNNReal) ((1 : ℝ) - (α : ℝ))]
  have hu_norm : ‖u.val‖ ≤ C_u * ((B_f : ℝ) + (K_f : ℝ)) := by
    calc ‖u.val‖ ≤ C₀ * ‖f‖ := hSch E hElam hELam hEM u
      _ ≤ C₀ * (D_fac * ((B_f : ℝ) + (K_f : ℝ))) := mul_le_mul_of_nonneg_left hf_norm hC₀_pos.le
      _ = C_u * ((B_f : ℝ) + (K_f : ℝ)) := by dsimp only [C_u]; ring
  have hdir : ∀ idx : ι, LocalCkHolder 2 α (C_d * (B_f + K_f)) (C_d * (B_f + K_f))
      (fun x ↦ fderiv ℝ u.val.toAmbientFun x ((S idx).X x)) Ω := fun idx ↦ by
    obtain ⟨q, hq_norm, hq_eq⟩ := hDir idx E hElam hELam hEM hb0 hc0 ha_reg u B_f K_f hf
    have hCle : C_dir idx ≤ (C_d : ℝ) := by
      have hsup : (C_dir idx).toNNReal ≤ C_d :=
        Finset.le_sup (f := fun i ↦ (C_dir i).toNNReal) (Finset.mem_univ idx)
      exact (Real.le_coe_toNNReal _).trans (NNReal.coe_le_coe.2 hsup)
    have hq_nn : ‖q.val‖₊ ≤ C_d * (B_f + K_f) := by
      rw [← NNReal.coe_le_coe, coe_nnNorm]; push_cast
      exact hq_norm.trans (mul_le_mul_of_nonneg_right hCle
        (add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)))
    have hq_loc := (LocalCkHolder.of_domainCkHolder q.val).mono Subset.rfl hq_nn hq_nn
    refine hq_loc.congr hΩ.isOpen fun x hx ↦ ?_
    rw [q.val.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe, hq_eq x hx]
  have hpde : ∀ x ∈ Ω, ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      E.a x i j * fderiv ℝ (fderiv ℝ u.val.toAmbientFun) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = -(f.toAmbientFun x) := by
    intro x hx
    have hf_x : f.toAmbientFun x = -∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        E.a x i j * fderiv ℝ (fderiv ℝ u.val.toAmbientFun) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      rw [f.toAmbientFun_of_mem (subset_closure hx), DomainCkHolderSpace.toFun_eq_coe]
      dsimp only [f]
      rw [nonDivZeroCLM_apply,
        nonDivOpCLM_apply_mem hΩ.isBounded hΩ.convex hα hα1.le E u.val hx,
        hb0 x hx, hc0 x hx]
      simp
    linarith
  obtain ⟨v, hv_eq, hv_norm⟩ := hpatch
    (fun x hx ξ ↦ (mul_le_mul_of_nonneg_right hElam (sq_nonneg _)).trans
      (E.elliptic_lower x (subset_closure hx) ξ))
    ha_reg (LocalCkHolder.of_domainCkHolder u.val) hf.neg hpde hdir
  have hv_cl : ∀ x (hx : x ∈ closure Ω), v ⟨x, hx⟩ = u.val ⟨x, hx⟩ := by
    have hdense : Dense {z : closure Ω | z.val ∈ Ω} := dense_open_in_closure Ω
    have hv_cont : Continuous (fun z : closure Ω ↦ v z) :=
      (continuousOn_iff_continuous_domRestrict.1 v.continuousOn_closure).congr fun z ↦ by
        rw [domRestrict_apply, v.toAmbientFun_of_mem z.property, DomainCkHolderSpace.toFun_eq_coe]
    have hu_cont : Continuous (fun z : closure Ω ↦ u.val z) :=
      (continuousOn_iff_continuous_domRestrict.1 u.val.continuousOn_closure).congr fun z ↦ by
        rw [domRestrict_apply, u.val.toAmbientFun_of_mem z.property,
            DomainCkHolderSpace.toFun_eq_coe]
    have hcl : IsClosed {z : closure Ω | v z = u.val z} := isClosed_eq hv_cont hu_cont
    have hsub : {z : closure Ω | z.val ∈ Ω} ⊆ {z : closure Ω | v z = u.val z} := fun z hz ↦ by
      change v z = u.val z
      have hz' : z = ⟨z.val, subset_closure hz⟩ := rfl
      rw [hz', hv_eq z.val hz, u.val.toAmbientFun_of_mem (subset_closure hz),
        DomainCkHolderSpace.toFun_eq_coe]
    intro x hx
    have hmem : (⟨x, hx⟩ : closure Ω) ∈ closure {z : closure Ω | z.val ∈ Ω} := by
      rw [hdense.closure_eq]; exact mem_univ _
    exact closure_minimal hsub hcl hmem
  have hv_zero : v ∈ DomainCkHolderSpace.zeroBoundarySubmodule 3 α ⟨Ω, hΩ.isOpen⟩ ℝ := by
    rw [DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff]
    intro x hx
    rw [hv_cl x (frontier_subset_closure hx)]
    exact (DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff.1 u.property) x hx
  refine ⟨⟨v, hv_zero⟩, hv_cl, hv_norm.trans ?_⟩
  dsimp only [C₃]
  push_cast
  have h1 : 0 ≤ (B_f : ℝ) + (K_f : ℝ) := add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  nlinarith [hu_norm, hC_patch_pos, NNReal.coe_nonneg C_d]

end ThirdOrderSchauder

end PaperLib.PDE

end
