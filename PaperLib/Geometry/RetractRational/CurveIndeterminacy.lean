/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RetractRational.NonsingularProps
public import PaperLib.Geometry.RetractRational.Rationality
public import Mathlib.Analysis.Analytic.Basic

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# One-Dimensional Real-Analytic Indeterminacy Removal on Nonsingular Curves

This module proves Euclidean openness/density of Zariski-open preimages and unique continuous
extension of compositions `ψ ∘ h` of regular maps `ψ : U → Z` into compact algebraic targets `Z`
with real-analytic maps `h : W → Ybar` on nonsingular real affine curves (`localKrullDim ≤ 1`)
under standard Lean axioms:

1. **Openness and density of the regular locus**
   (`MvPolynomial.isOpen_and_dense_preimage_zariskiOpen_curve`,
   `MvPolynomial.finite_compl_preimage_zariskiOpen_curve`): when `X ⊆ σ → ℝ` is nonsingular with
   `localKrullDim ℝ X x ≤ 1` everywhere and every Euclidean connected component of `X` meets
   `{x : X | h x.1 ∈ U}`, the subset `{x : X | h x.1 ∈ U}` is open and dense in `X` (with finite
   complement when `X` is compact).
2. **Continuous extension across curve indeterminacies**
   (`MvPolynomial.exists_continuous_extension_regular_comp_analytic_curve`,
   `MvPolynomial.existsUnique_continuous_extension_regular_comp_analytic_curve`): under the same
   hypotheses on a compact nonsingular curve `X`, for any regular map `ψ : U → Z` into a compact
   algebraic set `Z ⊆ ρ → ℝ`, `x ↦ ψ ⟨h x.1, hxU⟩` extends uniquely to a global continuous map
   `g : C(X, Z)`.
3. **Domain-authentic witness on the unit circle**
   (`MvPolynomial.existsUnique_continuous_extension_stereo_unitSphereLocus_one`): the rational
   stereographic round-trip map on `S¹ \ {(1, 0)}` extends uniquely across the north-pole
   indeterminacy `(1, 0)` to a continuous map `g : C(S¹, S¹)` fixing `(1, 0)`.

## Main declarations

- `MvPolynomial.isOpen_and_dense_preimage_zariskiOpen_curve`
- `MvPolynomial.finite_compl_preimage_zariskiOpen_curve`
- `MvPolynomial.exists_continuous_extension_regular_comp_analytic_curve`
- `MvPolynomial.existsUnique_continuous_extension_regular_comp_analytic_curve`
- `MvPolynomial.existsUnique_continuous_extension_stereo_unitSphereLocus_one`

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Matrix Set Topology
open scoped ContDiff

namespace MvPolynomial

/-! ### 1. Local real-analytic charts on nonsingular curves (`localKrullDim ≤ 1`) -/

section LocalCurveCharts

private lemma hasFDerivAt_eval_mvPolynomial {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ)
    (y : σ → ℝ) :
    HasFDerivAt (fun x : σ → ℝ ↦ eval x P)
      (∑ j : σ, eval y (pderiv j P) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) y := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h0 : (∑ j : σ, eval y (pderiv j (C c : MvPolynomial σ ℝ)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) = 0 := by simp
    simp_rw [eval_C, h0]
    exact hasFDerivAt_const c y
  | add p q hp hq =>
    have hadd : (∑ j : σ, eval y (pderiv j (p + q)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) =
        (∑ j : σ, eval y (pderiv j p) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) +
          (∑ j : σ, eval y (pderiv j q) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_add, map_add, add_smul]
    have hfun : (fun x : σ → ℝ ↦ eval x (p + q)) = fun x : σ → ℝ ↦ eval x p + eval x q := by
      ext x; exact map_add (eval x) p q
    rw [hfun, hadd]
    exact hp.fun_add hq
  | mul_X p i hp =>
    have hmul := hp.mul ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) i).hasFDerivAt)
    have hfun : (fun x : σ → ℝ ↦ eval x (p * X i)) = fun x : σ → ℝ ↦ eval x p * x i := by
      ext x; simp
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Derivation.leibniz, pderiv_X, map_add, map_mul, eval_X, Pi.single_apply,
      apply_ite (eval y), map_one, map_zero]
    have hv : eval y p * v i = ∑ x : σ, (if i = x then eval y p else 0) * v x := by
      simp [ite_mul]
    rw [hv, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> ring

private lemma hasFDerivAt_eval_pi {σ ι : Type*} [Fintype σ]
    (f : ι → MvPolynomial σ ℝ) (y : σ → ℝ) :
    HasFDerivAt (fun x : σ → ℝ ↦ fun i : ι ↦ eval x (f i))
      ((Matrix.mulVecLin (TauCeti.jacobiMatrixAt f y)).toContinuousLinearMap) y := by
  refine (hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_eval_mvPolynomial (f i) y).congr_fderiv ?_
  ext v i
  simp [Matrix.mulVec, dotProduct]

private lemma analyticAt_pi_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {g : E → ι → ℝ} {x : E}
    (hg : ∀ i : ι, AnalyticAt ℝ (fun z ↦ g z i) x) :
    AnalyticAt ℝ g x := by
  choose p hp using hg
  exact ⟨FormalMultilinearSeries.pi p, HasFPowerSeriesAt.pi hp⟩

private lemma isOpen_singleton_of_localKrullDim_eq_zero {σ : Type*} [Finite σ]
    {X : Set (σ → ℝ)} (hX : IsAlgebraicSet ℝ X) {x : X} (hx_ns : IsNonsingularAt ℝ X x)
    (hdim : localKrullDim ℝ X x = 0) :
    IsOpen ({x} : Set X) := by
  let _ : Fintype σ := Fintype.ofFinite σ
  obtain ⟨k, hk, f, g, hfI, hgx, hJ_surj, hlocX⟩ :
      ∃ (k : ℕ), k = Fintype.card σ ∧ ∃ (f : Fin k → MvPolynomial σ ℝ) (g : MvPolynomial σ ℝ),
        (∀ i, f i ∈ vanishingIdeal ℝ X) ∧ eval x.val g ≠ 0 ∧
        Function.Surjective (TauCeti.jacobiMatrixAt f x.val).mulVec ∧
        (∀ z : σ → ℝ, eval z g ≠ 0 → (z ∈ X ↔ ∀ i, eval z (f i) = 0)) := by
    obtain ⟨f, g, hfI, hgx, hJ_surj, hlocX, -⟩ :=
      IsNonsingularAt.exists_local_defining_eqs hX hx_ns
    exact ⟨_, by simp [hdim], f, g, hfI, hgx, hJ_surj, hlocX⟩
  let eσ : σ ≃ Fin k := (Fintype.equivFin σ).trans (finCongr hk.symm)
  let fσ : σ → MvPolynomial σ ℝ := fun j ↦ f (eσ j)
  let F : (σ → ℝ) → (σ → ℝ) := fun z j ↦ eval z (fσ j)
  have hF_an : AnalyticAt ℝ F x.val :=
    analyticAt_pi_fin fun j ↦ AnalyticOnNhd.eval_mvPolynomial (fσ j) x.val (mem_univ _)
  have hF_cd : ContDiffAt ℝ ω F x.val := hF_an.contDiffAt
  let L : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) := Matrix.mulVecLin (TauCeti.jacobiMatrixAt fσ x.val)
  have hL_surj : Function.Surjective L := by
    intro w
    obtain ⟨v, hv⟩ := hJ_surj (fun i ↦ w (eσ.symm i))
    refine ⟨v, funext fun j ↦ ?_⟩
    have hj := congrFun hv (eσ j)
    simpa [L, fσ, Matrix.mulVec, dotProduct] using hj
  have hL_inj : Function.Injective L := LinearMap.injective_iff_surjective.mpr hL_surj
  let eL : (σ → ℝ) ≃L[ℝ] (σ → ℝ) :=
    (LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩).toContinuousLinearEquiv
  have hF_fderiv : HasFDerivAt F (eL : (σ → ℝ) →L[ℝ] (σ → ℝ)) x.val := by
    refine (hasFDerivAt_eval_pi fσ x.val).congr_fderiv ?_
    ext v j; rfl
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let φ := hF_cd.toOpenPartialHomeomorph F hF_fderiv hn
  have hx_src : x.val ∈ φ.source := hF_cd.mem_toOpenPartialHomeomorph_source hF_fderiv hn
  have hFx : F x.val = 0 := funext fun j ↦ by
    simpa [F, fσ] using mem_vanishingIdeal_iff.mp (hfI (eσ j)) x.val x.property
  let O : Set (σ → ℝ) := φ.source ∩ {z | eval z g ≠ 0}
  have hO_open : IsOpen O := φ.open_source.inter (isOpen_ne.preimage (continuous_eval g))
  have hpre : (Subtype.val : X → (σ → ℝ)) ⁻¹' O = {x} := by
    ext y
    simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun ⟨hy_src, hyg⟩ ↦ Subtype.ext ?_, fun hy ↦ hy ▸ ⟨hx_src, hgx⟩⟩
    have hFy : F y.val = 0 := funext fun j ↦ (hlocX y.val hyg).mp y.property (eσ j)
    exact φ.injOn hy_src hx_src (by change F y.val = F x.val; rw [hFy, hFx])
  rw [← hpre]
  exact hO_open.preimage continuous_subtypeVal

private lemma card_pos_of_localKrullDim_eq_one {σ : Type*} [Fintype σ]
    {X : Set (σ → ℝ)} {x : X} (hdim : localKrullDim ℝ X x = 1) :
    1 ≤ Fintype.card σ := by
  by_contra h0
  have hcard : Fintype.card σ = 0 := by omega
  have : IsEmpty σ := Fintype.card_eq_zero_iff.mp hcard
  rcases x with ⟨x₀, hx₀⟩
  have hXeq : X = {x₀} := by
    ext y
    exact ⟨fun _ ↦ mem_singleton_iff.mpr (Subsingleton.elim y x₀),
      fun hy ↦ (mem_singleton_iff.mp hy).symm ▸ hx₀⟩
  subst hXeq
  have h0' := localKrullDim_singleton (K := ℝ) x₀ ⟨x₀, hx₀⟩
  omega

private lemma exists_analytic_curve_chart_of_localKrullDim_eq_one {σ : Type*} [Fintype σ]
    {X W : Set (σ → ℝ)} (hX : IsAlgebraicSet ℝ X) (hW_open : IsOpen W) (hXW : X ⊆ W)
    {x : X} (hx_ns : IsNonsingularAt ℝ X x) (hdim : localKrullDim ℝ X x = 1) :
    ∃ (r : ℝ) (U_x : Set X) (α : Metric.ball (0 : ℝ) r ≃ₜ U_x) (γ : ℝ → (σ → ℝ))
      (hr : 0 < r),
      IsOpen U_x ∧ x ∈ U_x ∧
      (α ⟨0, Metric.mem_ball_self hr⟩).val = x ∧
      AnalyticOnNhd ℝ γ (Metric.ball (0 : ℝ) r) ∧
      (∀ t : Metric.ball (0 : ℝ) r, γ t.val = (α t).val.val ∧ γ t.val ∈ W) := by
  have hcard : 1 ≤ Fintype.card σ := card_pos_of_localKrullDim_eq_one hdim
  obtain ⟨k, hk, f, g, hfI, hgx, hJ_surj, hlocX⟩ :
      ∃ (k : ℕ), k + 1 = Fintype.card σ ∧
        ∃ (f : Fin k → MvPolynomial σ ℝ) (g : MvPolynomial σ ℝ),
          (∀ i, f i ∈ vanishingIdeal ℝ X) ∧ eval x.val g ≠ 0 ∧
          Function.Surjective (TauCeti.jacobiMatrixAt f x.val).mulVec ∧
          (∀ z : σ → ℝ, eval z g ≠ 0 → (z ∈ X ↔ ∀ i, eval z (f i) = 0)) := by
    obtain ⟨f, g, hfI, hgx, hJ_surj, hlocX, -⟩ :=
      IsNonsingularAt.exists_local_defining_eqs hX hx_ns
    exact ⟨_, by omega, f, g, hfI, hgx, hJ_surj, hlocX⟩
  let J := TauCeti.jacobiMatrixAt f x.val
  let Jlin : (σ → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.mulVecLin J
  have hrange : LinearMap.range Jlin = ⊤ := LinearMap.range_eq_top.mpr hJ_surj
  have hker_dim : Module.finrank ℝ (LinearMap.ker Jlin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Jlin
    rw [hrange, finrank_top, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin] at hrn
    omega
  have hker_nontriv : Nontrivial (LinearMap.ker Jlin) :=
    Module.nontrivial_of_finrank_eq_succ hker_dim
  obtain ⟨⟨v₀, hv₀_ker⟩, hv₀_ne⟩ := exists_ne (0 : LinearMap.ker Jlin)
  have hv₀_ne' : v₀ ≠ 0 := fun h ↦ hv₀_ne (Subtype.ext h)
  have hv₀_dot_ne : v₀ ⬝ᵥ v₀ ≠ 0 := by
    intro h0
    apply hv₀_ne'
    ext j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v₀ i)).mp h0
      j (Finset.mem_univ j)
    exact mul_self_eq_zero.mp hj
  let Ψ : (σ → ℝ) → (Fin k → ℝ) × ℝ :=
    fun z ↦ (fun i ↦ eval z (f i), v₀ ⬝ᵥ (z - x.val))
  have hΨ_x : Ψ x.val = (0, 0) := Prod.ext
    (funext fun i ↦ by simpa using mem_vanishingIdeal_iff.mp (hfI i) x.val x.property)
    (by simp [Ψ])
  have hΨ_an : AnalyticAt ℝ Ψ x.val := by
    have h1 : AnalyticAt ℝ (fun z : σ → ℝ ↦ fun i : Fin k ↦ eval z (f i)) x.val :=
      analyticAt_pi_fin fun i ↦ AnalyticOnNhd.eval_mvPolynomial (f i) x.val (mem_univ _)
    have h2 : AnalyticAt ℝ (fun z : σ → ℝ ↦ v₀ ⬝ᵥ (z - x.val)) x.val := by
      simp only [dotProduct]
      refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ analyticAt_const.mul ?_
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : σ ↦ ℝ) j).analyticAt x.val).sub
        analyticAt_const
    have heq : Ψ = fun z ↦
        ContinuousLinearMap.inl ℝ (Fin k → ℝ) ℝ (fun i ↦ eval z (f i)) +
          ContinuousLinearMap.inr ℝ (Fin k → ℝ) ℝ (v₀ ⬝ᵥ (z - x.val)) := by
      ext z <;> simp [Ψ]
    rw [heq]
    exact (AnalyticAt.comp ((ContinuousLinearMap.inl ℝ (Fin k → ℝ) ℝ).analyticAt _) h1).add
      (AnalyticAt.comp ((ContinuousLinearMap.inr ℝ (Fin k → ℝ) ℝ).analyticAt _) h2)
  let dotLin : (σ → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ v₀ ⬝ᵥ w
      map_add' := fun u w ↦ dotProduct_add v₀ u w
      map_smul' := fun c w ↦ by simp [dotProduct_smul] }
  let L : (σ → ℝ) →ₗ[ℝ] (Fin k → ℝ) × ℝ := Jlin.prod dotLin
  have hL_inj : Function.Injective L := by
    intro w₁ w₂ hw
    have h0 : L (w₁ - w₂) = 0 := by rw [map_sub, hw, sub_self]
    let δ := w₁ - w₂
    have hJδ : δ ∈ LinearMap.ker Jlin := congrArg Prod.fst h0
    have hdotδ : v₀ ⬝ᵥ δ = 0 := congrArg Prod.snd h0
    have hspan : Submodule.span ℝ ({(⟨v₀, hv₀_ker⟩ : LinearMap.ker Jlin)} : Set _) = ⊤ :=
      Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv₀_ne).trans hker_dim.symm)
    have hmem_span : (⟨δ, hJδ⟩ : LinearMap.ker Jlin) ∈
        Submodule.span ℝ ({(⟨v₀, hv₀_ker⟩ : LinearMap.ker Jlin)} : Set _) := by
      rw [hspan]; trivial
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem_span
    have hδ_eq : δ = c • v₀ := (congrArg Subtype.val hc).symm
    rw [hδ_eq, dotProduct_smul, smul_eq_mul, mul_eq_zero] at hdotδ
    have hc0 : c = 0 := hdotδ.resolve_right hv₀_dot_ne
    exact sub_eq_zero.mp (by change δ = 0; rw [hδ_eq, hc0, zero_smul])
  have hfinrank_eq : Module.finrank ℝ (σ → ℝ) = Module.finrank ℝ ((Fin k → ℝ) × ℝ) := by
    rw [Module.finrank_pi, Module.finrank_prod, Module.finrank_pi, Fintype.card_fin,
      Module.finrank_self]
    omega
  have hL_surj : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinrank_eq).mp hL_inj
  let eL : (σ → ℝ) ≃L[ℝ] ((Fin k → ℝ) × ℝ) :=
    (LinearEquiv.ofBijective L ⟨hL_inj, hL_surj⟩).toContinuousLinearEquiv
  have hΨ_fderiv : HasFDerivAt Ψ (eL : (σ → ℝ) →L[ℝ] ((Fin k → ℝ) × ℝ)) x.val := by
    have h1 := hasFDerivAt_eval_pi f x.val
    have h2 : HasFDerivAt (fun z : σ → ℝ ↦ v₀ ⬝ᵥ (z - x.val))
        dotLin.toContinuousLinearMap x.val := by
      have hlin : (fun z : σ → ℝ ↦ v₀ ⬝ᵥ (z - x.val)) =
          fun z ↦ dotLin.toContinuousLinearMap z - v₀ ⬝ᵥ x.val := by
        ext z; exact dotProduct_sub v₀ z x.val
      rw [hlin]
      simpa using (dotLin.toContinuousLinearMap.hasFDerivAt (x := x.val)).sub_const (v₀ ⬝ᵥ x.val)
    refine (h1.prodMk h2).congr_fderiv ?_
    ext w <;> rfl
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  let φ := hΨ_an.contDiffAt.toOpenPartialHomeomorph Ψ hΨ_fderiv hn
  have hφ_coe : (φ : (σ → ℝ) → (Fin k → ℝ) × ℝ) = Ψ := rfl
  have hx_src : x.val ∈ φ.source :=
    hΨ_an.contDiffAt.mem_toOpenPartialHomeomorph_source hΨ_fderiv hn
  have hsymm_cd : ContDiffAt ℝ ω φ.symm (Ψ x.val) :=
    hΨ_an.contDiffAt.to_localInverse hΨ_fderiv hn
  rw [hΨ_x] at hsymm_cd
  obtain ⟨T₁, hT₁_nhds, hφ_an₁⟩ := hsymm_cd.analyticAt.exists_mem_nhds_analyticOnNhd
  have hsymm_0 : φ.symm (0, 0) = x.val := by
    have h := φ.left_inv hx_src
    rwa [hφ_coe, hΨ_x] at h
  let S₀ : Set (σ → ℝ) := φ.source ∩ {z | eval z g ≠ 0} ∩ W
  have hS₀_open : IsOpen S₀ :=
    (φ.open_source.inter (isOpen_ne.preimage (continuous_eval g))).inter hW_open
  have hx_S₀ : x.val ∈ S₀ := ⟨⟨hx_src, hgx⟩, hXW x.property⟩
  let T₀ : Set ((Fin k → ℝ) × ℝ) := φ.target ∩ φ.symm ⁻¹' S₀
  have hT₀_open : IsOpen T₀ := φ.isOpen_inter_preimage_symm hS₀_open
  have h0_T₀ : ((0 : Fin k → ℝ), (0 : ℝ)) ∈ T₀ :=
    ⟨hΨ_x ▸ φ.map_source hx_src, by simpa [hsymm_0] using hx_S₀⟩
  obtain ⟨T₂, hT₂_sub, hT₂_open, h0_T₂⟩ := mem_nhds_iff.mp
    (Filter.inter_mem hT₁_nhds (hT₀_open.mem_nhds h0_T₀))
  obtain ⟨hT₂_T₁, hT₂_T₀⟩ := Set.subset_inter_iff.mp hT₂_sub
  obtain ⟨r, hr_pos, hball_T₂⟩ := Metric.isOpen_iff.mp hT₂_open (0, 0) h0_T₂
  let B : Set ((Fin k → ℝ) × ℝ) :=
    Metric.ball (0 : Fin k → ℝ) r ×ˢ Metric.ball (0 : ℝ) r
  have hB_open : IsOpen B := Metric.isOpen_ball.prod Metric.isOpen_ball
  have hB_T₂ : B ⊆ T₂ := fun p hp ↦ hball_T₂ (by
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt (Metric.mem_ball.mp hp.1) (Metric.mem_ball.mp hp.2))
  let Ω' : Set (σ → ℝ) := S₀ ∩ Ψ ⁻¹' B
  have hΨ_cont : Continuous Ψ :=
    (continuous_pi fun i ↦ continuous_eval (f i)).prodMk
      (Continuous.dotProduct continuous_const (continuous_id.sub continuous_const))
  have hΩ'_open : IsOpen Ω' := hS₀_open.inter (hB_open.preimage hΨ_cont)
  have hx_Ω' : x.val ∈ Ω' :=
    ⟨hx_S₀, by simp [B, hΨ_x, Metric.mem_ball_self hr_pos]⟩
  let U_x : Set X := (Subtype.val : X → (σ → ℝ)) ⁻¹' Ω'
  have hUx_open : IsOpen U_x := hΩ'_open.preimage continuous_subtypeVal
  have hx_Ux : x ∈ U_x := hx_Ω'
  let γ : ℝ → (σ → ℝ) := fun t ↦ φ.symm (0, t)
  have hγ_B : ∀ t ∈ Metric.ball (0 : ℝ) r, ((0 : Fin k → ℝ), t) ∈ B := fun t ht ↦
    ⟨Metric.mem_ball_self hr_pos, ht⟩
  have hγ_an : AnalyticOnNhd ℝ γ (Metric.ball (0 : ℝ) r) := fun t ht ↦ by
    have h0t_T₁ : ((0 : Fin k → ℝ), t) ∈ T₁ := hT₂_T₁ (hB_T₂ (hγ_B t ht))
    exact AnalyticAt.comp (hφ_an₁ (0, t) h0t_T₁)
      ((ContinuousLinearMap.inr ℝ (Fin k → ℝ) ℝ).analyticAt t)
  have hγ_mem : ∀ t : Metric.ball (0 : ℝ) r, γ t.val ∈ X ∧ γ t.val ∈ Ω' := fun t ↦ by
    have h0t_T₀ : ((0 : Fin k → ℝ), t.val) ∈ T₀ := hT₂_T₀ (hB_T₂ (hγ_B t.val t.property))
    have hγ_S₀ : γ t.val ∈ S₀ := h0t_T₀.2
    have hΨ_γ : Ψ (γ t.val) = (0, t.val) := by
      simpa [γ, hφ_coe] using φ.right_inv h0t_T₀.1
    have hγ_X : γ t.val ∈ X := (hlocX (γ t.val) hγ_S₀.1.2).mpr fun i ↦
      congrFun (congrArg Prod.fst hΨ_γ) i
    exact ⟨hγ_X, hγ_S₀, show Ψ (γ t.val) ∈ B by rw [hΨ_γ]; exact hγ_B t.val t.property⟩
  let toUx : Metric.ball (0 : ℝ) r → U_x :=
    fun t ↦ ⟨⟨γ t.val, (hγ_mem t).1⟩, (hγ_mem t).2⟩
  let invUx : U_x → Metric.ball (0 : ℝ) r :=
    fun y ↦ ⟨(Ψ y.val.val).2, y.property.2.2⟩
  have hleft : LeftInverse invUx toUx := fun t ↦ Subtype.ext <| by
    have h0t_T₀ : ((0 : Fin k → ℝ), t.val) ∈ T₀ := hT₂_T₀ (hB_T₂ (hγ_B t.val t.property))
    have hΨ_γ : Ψ (γ t.val) = (0, t.val) := by simpa [γ, hφ_coe] using φ.right_inv h0t_T₀.1
    exact congrArg Prod.snd hΨ_γ
  have hright : RightInverse invUx toUx := fun y ↦ by
    apply Subtype.ext; apply Subtype.ext
    change φ.symm (0, (Ψ y.val.val).2) = y.val.val
    have hΨ1 : (Ψ y.val.val).1 = 0 :=
        funext fun i ↦ (hlocX y.val.val y.property.1.1.2).mp y.val.property i
    have hΨ_eq : ((0 : Fin k → ℝ), (Ψ y.val.val).2) = Ψ y.val.val :=
      Prod.ext hΨ1.symm rfl
    rw [hΨ_eq, ← hφ_coe]
    exact φ.left_inv y.property.1.1.1
  let α : Metric.ball (0 : ℝ) r ≃ₜ U_x :=
    { toFun := toUx
      invFun := invUx
      left_inv := hleft
      right_inv := hright
      continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
        (hγ_an.continuousOn.comp_continuous continuous_subtypeVal fun t ↦ t.property) _) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_snd.comp
          (hΨ_cont.comp (continuous_subtypeVal.comp continuous_subtypeVal))) _ }
  refine ⟨r, U_x, α, γ, hr_pos, hUx_open, hx_Ux, Subtype.ext hsymm_0, hγ_an,
    fun t ↦ ⟨rfl, (hγ_mem t).2.1.2⟩⟩

end LocalCurveCharts

/-! ### 2. Openness, density, and finiteness of the indeterminacy locus -/

section DensityAndFiniteness

private lemma non_eventuallyZero_polynomial_on_curve {σ τ : Type*} [Fintype σ] [Fintype τ]
    {X W : Set (σ → ℝ)} (hX : IsAlgebraicSet ℝ X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hWopen : IsOpen W) (hXW : X ⊆ W)
    {h : (σ → ℝ) → (τ → ℝ)} (hh_an : AnalyticOnNhd ℝ h W)
    (R : MvPolynomial τ ℝ)
    (hmeet : ∀ x : X, ∃ y : X, connectedComponent y = connectedComponent x ∧ eval (h y.val) R ≠ 0) :
    ∀ x : X, ¬ (∀ᶠ x' in 𝓝 x, eval (h x'.val) R = 0) := by
  let A : Set X := {x : X | ¬ (∀ᶠ x' in 𝓝 x, eval (h x'.val) R = 0)}
  have hA_closed : IsClosed A := by
    rw [← isOpen_compl_iff]
    have hcompl : Aᶜ = interior {x' : X | eval (h x'.val) R = 0} := by
      ext x
      simp [A, mem_interior_iff_mem_nhds, Filter.Eventually]
    rw [hcompl]
    exact isOpen_interior
  have hA_open : IsOpen A := by
    rw [isOpen_iff_forall_mem_open]
    intro x hxA
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hXdim x) with hdim0 | hdim1
    · exact ⟨{x}, singleton_subset_iff.mpr hxA,
        isOpen_singleton_of_localKrullDim_eq_zero hX (hXns x) hdim0, mem_singleton x⟩
    · obtain ⟨r, U_x, α, γ, hr_pos, hUx_open, hx_Ux, hα0, hγ_an, hγ_prop⟩ :=
        exists_analytic_curve_chart_of_localKrullDim_eq_one hX hWopen hXW (hXns x) hdim1
      refine ⟨U_x, fun y hyUx ↦ ?_, hUx_open, hx_Ux⟩
      intro hy_ev0
      let b : ℝ → ℝ := fun t ↦ eval (h (γ t)) R
      have hb_an : AnalyticOnNhd ℝ b (Metric.ball (0 : ℝ) r) := fun t ht ↦ by
        have hγt_W : γ t ∈ W := (hγ_prop ⟨t, ht⟩).2
        have h_comp : AnalyticAt ℝ (fun s : ℝ ↦ h (γ s)) t :=
          AnalyticAt.comp (hh_an (γ t) hγt_W) (hγ_an t ht)
        exact AnalyticAt.aeval_mvPolynomial
          (fun j ↦ AnalyticAt.comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : τ ↦ ℝ) j).analyticAt _) h_comp) R
      let t₁ : Metric.ball (0 : ℝ) r := α.symm ⟨y, hyUx⟩
      have hb_ev_t₁ : b =ᶠ[𝓝 t₁.val] 0 := by
        have hy_nhds : ∀ᶠ z : U_x in 𝓝 ⟨y, hyUx⟩, eval (h z.val.val) R = 0 := by
          have hinc : ContinuousAt (Subtype.val : U_x → X) ⟨y, hyUx⟩ :=
            continuous_subtypeVal.continuousAt
          exact hinc.eventually hy_ev0
        have ht_nhds : ∀ᶠ s : Metric.ball (0 : ℝ) r in 𝓝 t₁, eval (h (α s).val.val) R = 0 := by
          have hα_cont : ContinuousAt α t₁ := α.continuous.continuousAt
          rw [← α.apply_symm_apply ⟨y, hyUx⟩] at hy_nhds
          exact hα_cont.eventually hy_nhds
        obtain ⟨V, hV_sub, hV_open, ht₁_V⟩ := mem_nhds_iff.mp ht_nhds
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hV_open t₁ ht₁_V
        have hball_sub : Metric.ball t₁.val (min δ (r - |t₁.val|)) ⊆ Metric.ball (0 : ℝ) r := by
          intro s hs
          rw [Metric.mem_ball, Real.dist_eq, sub_zero]
          have hs1 : |s - t₁.val| < r - |t₁.val| :=
            (Metric.mem_ball.mp hs).trans_le (min_le_right _ _)
          linarith [abs_sub_abs_le_abs_sub s t₁.val]
        have hrad_pos : 0 < min δ (r - |t₁.val|) := by
          have ht₁_lt : |t₁.val| < r := by
            have h := Metric.mem_ball.mp t₁.property
            rwa [Real.dist_eq, sub_zero] at h
          exact lt_min hδ_pos (sub_pos.mpr ht₁_lt)
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds t₁.val hrad_pos) fun s hs ↦ ?_
        have hs_ball : s ∈ Metric.ball (0 : ℝ) r := hball_sub hs
        have hs_V : (⟨s, hs_ball⟩ : Metric.ball (0 : ℝ) r) ∈ V :=
          hδ_sub (Metric.mem_ball.mpr ((Metric.mem_ball.mp hs).trans_le (min_le_left _ _)))
        change eval (h (γ s)) R = 0
        rw [(hγ_prop ⟨s, hs_ball⟩).1]
        exact hV_sub hs_V
      have hb_zero_all : EqOn b 0 (Metric.ball (0 : ℝ) r) :=
        hb_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball (0 : ℝ) r).isPreconnected t₁.property hb_ev_t₁
      apply hxA
      refine Filter.eventually_of_mem (hUx_open.mem_nhds hx_Ux) fun z hzUx ↦ ?_
      let tz := α.symm ⟨z, hzUx⟩
      have htz : (α tz).val.val = z.val :=
        congrArg (Subtype.val ∘ Subtype.val) (α.apply_symm_apply ⟨z, hzUx⟩)
      have hb_tz : eval (h (γ tz.val)) R = 0 := hb_zero_all tz.property
      rwa [(hγ_prop tz).1, htz] at hb_tz
  have hA_clopen : IsClopen A := ⟨hA_closed, hA_open⟩
  intro x
  obtain ⟨y, hcomp, hy_ne⟩ := hmeet x
  have hyA : y ∈ A := fun hev ↦ hy_ne hev.self_of_nhds
  have hx_mem : x ∈ connectedComponent y := hcomp ▸ mem_connectedComponent
  exact hA_clopen.connectedComponent_subset hyA hx_mem

/-- **Openness and density of the Zariski-open preimage on nonsingular curves**: if `X ⊆ σ → ℝ` is
nonsingular with `localKrullDim ℝ X x ≤ 1` everywhere, `U ⊆ Ybar` is Zariski-open in an algebraic
set `Ybar`, `h : W → (τ → ℝ)` is real-analytic on an open neighborhood `W` of `X` mapping `X` into
`Ybar`, and every Euclidean connected component of `X` meets `{x : X | h x.1 ∈ U}`, then
`{x : X | h x.1 ∈ U}` is both open and dense in `X`. -/
theorem isOpen_and_dense_preimage_zariskiOpen_curve {σ τ : Type*} [Fintype σ] [Fintype τ]
    {X : Set (σ → ℝ)} (hX : IsAlgebraicSet ℝ X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    {Ybar U : Set (τ → ℝ)} (hU : IsZariskiOpenIn U Ybar)
    {W : Set (σ → ℝ)} (hWopen : IsOpen W) (hXW : X ⊆ W)
    {h : (σ → ℝ) → (τ → ℝ)} (hh_an : AnalyticOnNhd ℝ h W) (hhY : ∀ x : X, h x.val ∈ Ybar)
    (hmeet : ∀ x : X, ∃ y : X, connectedComponent y = connectedComponent x ∧ h y.val ∈ U) :
    IsOpen {x : X | h x.val ∈ U} ∧ Dense {x : X | h x.val ∈ U} := by
  obtain ⟨Q_U, hU_eq⟩ := isZariskiOpenIn_iff_exists_eval_ne_zero.mp hU
  have hmemU_iff : ∀ x : X, h x.val ∈ U ↔ eval (h x.val) Q_U ≠ 0 := fun x ↦ by
    rw [hU_eq]; simp [hhY x]
  have hcont_eval : Continuous (fun x : X ↦ eval (h x.val) Q_U) :=
    (continuous_eval Q_U).comp
      (hh_an.continuousOn.comp_continuous continuous_subtypeVal fun x ↦ hXW x.property)
  have hopen : IsOpen {x : X | h x.val ∈ U} := by
    simp_rw [hmemU_iff]
    exact isOpen_ne.preimage hcont_eval
  have hno_ev0 := non_eventuallyZero_polynomial_on_curve hX hXns hXdim hWopen hXW hh_an Q_U
    fun x ↦ let ⟨y, hyc, hyU⟩ := hmeet x; ⟨y, hyc, (hmemU_iff y).mp hyU⟩
  refine ⟨hopen, fun x ↦ mem_closure_iff_nhds.mpr fun V hV ↦ ?_⟩
  by_contra hemp
  apply hno_ev0 x
  refine Filter.mem_of_superset hV fun x' hx'V ↦ ?_
  by_contra hne
  exact hemp ⟨x', hx'V, (hmemU_iff x').mpr hne⟩

/-- **Finiteness of the complement of the Zariski-open preimage on compact nonsingular curves**:
under the hypotheses of `MvPolynomial.isOpen_and_dense_preimage_zariskiOpen_curve`, if `X` is
compact, then `{x : X | h x.1 ∉ U}` is finite. -/
theorem finite_compl_preimage_zariskiOpen_curve {σ τ : Type*} [Fintype σ] [Fintype τ]
    {X : Set (σ → ℝ)} (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X)
    (hXns : IsNonsingular ℝ X) (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    {Ybar U : Set (τ → ℝ)} (hU : IsZariskiOpenIn U Ybar)
    {W : Set (σ → ℝ)} (hWopen : IsOpen W) (hXW : X ⊆ W)
    {h : (σ → ℝ) → (τ → ℝ)} (hh_an : AnalyticOnNhd ℝ h W) (hhY : ∀ x : X, h x.val ∈ Ybar)
    (hmeet : ∀ x : X, ∃ y : X, connectedComponent y = connectedComponent x ∧ h y.val ∈ U) :
    Set.Finite {x : X | h x.val ∉ U} := by
  classical
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXcomp
  obtain ⟨Q_U, hU_eq⟩ := isZariskiOpenIn_iff_exists_eval_ne_zero.mp hU
  have hmemU_iff : ∀ x : X, h x.val ∈ U ↔ eval (h x.val) Q_U ≠ 0 := fun x ↦ by
    rw [hU_eq]; simp [hhY x]
  have hno_ev0 := non_eventuallyZero_polynomial_on_curve hX hXns hXdim hWopen hXW hh_an Q_U
    fun x ↦ let ⟨y, hyc, hyU⟩ := hmeet x; ⟨y, hyc, (hmemU_iff y).mp hyU⟩
  have hisol : ∀ x : X, ∃ N_x : Set X, IsOpen N_x ∧ x ∈ N_x ∧
      ∀ y ∈ N_x, y ≠ x → h y.val ∈ U := by
    intro x
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hXdim x) with hdim0 | hdim1
    · exact ⟨{x}, isOpen_singleton_of_localKrullDim_eq_zero hX (hXns x) hdim0,
        mem_singleton x, fun y hy hne ↦ (hne (mem_singleton_iff.mp hy)).elim⟩
    · obtain ⟨r, U_x, α, γ, hr_pos, hUx_open, hx_Ux, hα0, hγ_an, hγ_prop⟩ :=
        exists_analytic_curve_chart_of_localKrullDim_eq_one hX hWopen hXW (hXns x) hdim1
      let b : ℝ → ℝ := fun t ↦ eval (h (γ t)) Q_U
      have hb_an0 : AnalyticAt ℝ b 0 := by
        have h0_ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) r := Metric.mem_ball_self hr_pos
        have hγ0_W : γ 0 ∈ W := (hγ_prop ⟨0, h0_ball⟩).2
        have h_comp : AnalyticAt ℝ (fun s : ℝ ↦ h (γ s)) 0 :=
          AnalyticAt.comp (hh_an (γ 0) hγ0_W) (hγ_an 0 h0_ball)
        exact AnalyticAt.aeval_mvPolynomial
          (fun j ↦ AnalyticAt.comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : τ ↦ ℝ) j).analyticAt _) h_comp) Q_U
      have hb_not_ev0 : ¬ (∀ᶠ t in 𝓝 (0 : ℝ), b t = 0) := by
        intro hev0
        apply hno_ev0 x
        obtain ⟨δ, hδ_pos, hδ_zero⟩ := Metric.eventually_nhds_iff.mp hev0
        let r₁ := min r δ
        have hr₁_pos : 0 < r₁ := lt_min hr_pos hδ_pos
        let Vsub : Set U_x := α '' {t : Metric.ball (0 : ℝ) r | |t.val| < r₁}
        have hVsub_open : IsOpen Vsub := α.isOpenMap _ <|
          isOpen_lt (continuous_abs.comp continuous_subtypeVal) continuous_const
        have hV_open : IsOpen ((Subtype.val : U_x → X) '' Vsub) :=
          hUx_open.isOpenMap_subtypeVal Vsub hVsub_open
        have hx_V : x ∈ (Subtype.val : U_x → X) '' Vsub :=
          ⟨α ⟨0, Metric.mem_ball_self hr_pos⟩,
            ⟨⟨0, Metric.mem_ball_self hr_pos⟩, by simp [hr₁_pos], rfl⟩, hα0⟩
        refine Filter.eventually_of_mem (hV_open.mem_nhds hx_V) ?_
        rintro _ ⟨_, ⟨t, ht_lt, rfl⟩, rfl⟩
        have hb0 : eval (h (γ t.val)) Q_U = 0 := hδ_zero (y := t.val)
          (by simpa [Real.dist_eq] using ht_lt.trans_le (min_le_right r δ))
        rwa [(hγ_prop t).1] at hb0
      have hb_ne_punc : ∀ᶠ t in 𝓝[≠] (0 : ℝ), b t ≠ 0 :=
        hb_an0.eventually_eq_zero_or_eventually_ne_zero.resolve_left hb_not_ev0
      rw [eventually_nhdsWithin_iff] at hb_ne_punc
      obtain ⟨δ, hδ_pos, hδ_ne⟩ := Metric.eventually_nhds_iff.mp hb_ne_punc
      let r₁ := min r δ
      have hr₁_pos : 0 < r₁ := lt_min hr_pos hδ_pos
      let B₁ : Set (Metric.ball (0 : ℝ) r) := {t | |t.val| < r₁}
      have hB₁_open : IsOpen B₁ :=
        isOpen_lt (continuous_abs.comp continuous_subtypeVal) continuous_const
      let N_x : Set X := (Subtype.val : U_x → X) '' (α '' B₁)
      have hNx_open : IsOpen N_x :=
        hUx_open.isOpenMap_subtypeVal _ (α.isOpenMap B₁ hB₁_open)
      have hx_Nx : x ∈ N_x :=
        ⟨α ⟨0, Metric.mem_ball_self hr_pos⟩,
          ⟨⟨0, Metric.mem_ball_self hr_pos⟩, by simp [B₁, hr₁_pos], rfl⟩, hα0⟩
      refine ⟨N_x, hNx_open, hx_Nx, ?_⟩
      rintro _ ⟨_, ⟨t, htB₁, rfl⟩, rfl⟩ hne
      have ht_ne0 : t.val ≠ 0 := by
        intro ht0
        apply hne
        have ht_eq : t = ⟨0, Metric.mem_ball_self hr_pos⟩ := Subtype.ext ht0
        rw [ht_eq, hα0]
      have hbt_ne : eval (h (γ t.val)) Q_U ≠ 0 := hδ_ne (y := t.val)
        (by simpa [Real.dist_eq] using htB₁.trans_le (min_le_right r δ)) ht_ne0
      rw [(hγ_prop t).1] at hbt_ne
      exact (hmemU_iff (α t).val).mpr hbt_ne
  choose N_x hNx_open hx_Nx hNx_punc using hisol
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover N_x hNx_open
    fun x _ ↦ mem_iUnion.mpr ⟨x, hx_Nx x⟩
  refine s.finite_toSet.subset fun y hy_notU ↦ ?_
  obtain ⟨x, hx_s, hy_Nx⟩ := mem_iUnion₂.mp (hs_cov (mem_univ y))
  by_cases hyx : y = x
  · exact hyx ▸ hx_s
  · exact (hy_notU (hNx_punc x y hy_Nx hyx)).elim

end DensityAndFiniteness

/-! ### 3. Continuous extension across curve indeterminacies -/

section ContinuousExtension

private lemma iterate_dslope_zero_of_div_bounded {a b : ℝ → ℝ} {m : ℕ} {r₁ M : ℝ}
    (ha_an : AnalyticAt ℝ a 0) (hb_pow : ∀ t : ℝ, b t = t ^ m * (swap dslope 0)^[m] b t)
    (hu_cont : ContinuousAt ((swap dslope 0)^[m] b) 0)
    (hr₁ : 0 < r₁) (hbnd : ∀ t : ℝ, 0 < t → t < r₁ → |a t| ≤ M * |b t|) :
    ∀ k < m, (swap dslope 0)^[k] a 0 = 0 := by
  obtain ⟨pa, hpa⟩ := ha_an
  intro k hk_lt
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hprev : ∀ l < k, (swap dslope 0)^[l] a 0 = 0 := fun l hl ↦ ih l hl (hl.trans hk_lt)
    let vk : ℝ → ℝ := (swap dslope 0)^[k] a
    have hvk_eq : ∀ t : ℝ, t ^ k * vk t = a t := fun t ↦ by
      simpa [vk, smul_eq_mul] using pow_sub_smul_iterate_dslope_of_zero k hprev t
    have hvk_cont : ContinuousAt vk 0 :=
      (hpa.has_fpower_series_iterate_dslope_fslope k).continuousAt
    let u : ℝ → ℝ := (swap dslope 0)^[m] b
    have hmk_pos : m - k ≠ 0 := by omega
    have hineq : ∀ᶠ t in 𝓝[>] (0 : ℝ), |vk t| ≤ M * t ^ (m - k) * |u t| := by
      have hIoo : Ioo (0 : ℝ) r₁ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hr₁
      filter_upwards [hIoo] with t ⟨ht0, htr₁⟩
      have htk_pos : 0 < t ^ k := pow_pos ht0 k
      have hab : t ^ k * |vk t| ≤ t ^ k * (M * t ^ (m - k) * |u t|) := by
        have h1 : t ^ k * |vk t| = |a t| := by
          rw [← hvk_eq t, abs_mul, abs_of_pos htk_pos]
        have h2 : M * |b t| = t ^ k * (M * t ^ (m - k) * |u t|) := by
          have hpow : t ^ m = t ^ k * t ^ (m - k) := by
            rw [← pow_add, Nat.add_sub_cancel' hk_lt.le]
          change M * |b t| = t ^ k * (M * t ^ (m - k) * |u t|)
          rw [hb_pow t, hpow, abs_mul, abs_mul, abs_of_pos htk_pos,
            abs_of_pos (pow_pos ht0 (m - k))]
          ring
        rw [h1, ← h2]
        exact hbnd t ht0 htr₁
      exact le_of_mul_le_mul_left hab htk_pos
    have htend_lhs : Tendsto (fun t : ℝ ↦ |vk t|) (𝓝[>] 0) (𝓝 |vk 0|) :=
      hvk_cont.abs.tendsto.mono_left nhdsWithin_le_nhds
    have htend_rhs : Tendsto (fun t : ℝ ↦ M * t ^ (m - k) * |u t|) (𝓝[>] 0) (𝓝 0) := by
      have hcont_rhs : ContinuousAt (fun t : ℝ ↦ M * t ^ (m - k) * |u t|) 0 :=
        (continuousAt_const.mul (continuousAt_id.pow (m - k))).mul hu_cont.abs
      have hval0 : M * (0 : ℝ) ^ (m - k) * |u 0| = 0 := by simp [zero_pow hmk_pos]
      exact (hval0 ▸ hcont_rhs.tendsto).mono_left nhdsWithin_le_nhds
    have hle0 : |vk 0| ≤ 0 := le_of_tendsto_of_tendsto htend_lhs htend_rhs hineq
    exact abs_nonpos_iff.mp hle0

private lemma exists_local_continuous_extension_at_point {σ τ ρ : Type*}
    [Fintype σ] [Fintype τ] [Finite ρ]
    {X : Set (σ → ℝ)} (hX : IsAlgebraicSet ℝ X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    {Ybar U : Set (τ → ℝ)} (hYbar : IsAlgebraicSet ℝ Ybar) (hU : IsZariskiOpenIn U Ybar)
    {Z : Set (ρ → ℝ)} (hZ : IsAlgebraicSet ℝ Z) (hZcomp : IsCompact Z)
    {ψ : U → Z} (hψ : IsRegularMap ψ)
    {W : Set (σ → ℝ)} (hWopen : IsOpen W) (hXW : X ⊆ W)
    {h : (σ → ℝ) → (τ → ℝ)} (hh_an : AnalyticOnNhd ℝ h W) (hhY : ∀ x : X, h x.val ∈ Ybar)
    (hmeet : ∀ x : X, ∃ y : X, connectedComponent y = connectedComponent x ∧ h y.val ∈ U)
    (x₀ : X) :
    ∃ (V : Set X) (gV : C(V, Z)),
      IsOpen V ∧ x₀ ∈ V ∧
      ∀ (y : V) (hyU : h y.val.val ∈ U), gV y = ψ ⟨h y.val.val, hyU⟩ := by
  let _ : Fintype ρ := Fintype.ofFinite ρ
  have hComplAlg : IsAlgebraicSet ℝ (Ybar \ U) :=
    (hYbar.isZariskiClosedIn_iff.mp hU.isZariskiClosedIn_sdiff).2
  obtain ⟨Q_U, hCompl_eq⟩ := isAlgebraicSet_iff_exists_eval_eq_zero.mp hComplAlg
  have hmemU_iff : ∀ x : X, h x.val ∈ U ↔ eval (h x.val) Q_U ≠ 0 := fun x ↦ by
    have hnot : h x.val ∉ Ybar \ U ↔ eval (h x.val) Q_U ≠ 0 := by rw [hCompl_eq]; simp
    rw [← hnot, Set.mem_sdiff, not_and, Classical.not_not]
    exact ⟨fun hxU _ ↦ hxU, fun himp ↦ himp (hhY x)⟩
  obtain ⟨P, Q, hQ_ne, hψ_eq⟩ := hψ.exists_common_denominator
  obtain ⟨M₀, hZ_ball⟩ := hZcomp.isBounded.subset_closedBall (0 : ρ → ℝ)
  let M : ℝ := max 0 M₀
  have hZ_bnd : ∀ z ∈ Z, ∀ j : ρ, |z j| ≤ M := by
    intro z hz j
    have hzB := hZ_ball hz
    rw [Metric.mem_closedBall, dist_zero_right] at hzB
    exact (norm_le_pi_norm z j).trans (hzB.trans (le_max_right 0 M₀))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hXdim x₀) with hdim0 | hdim1
  · have hsing_open : IsOpen ({x₀} : Set X) :=
      isOpen_singleton_of_localKrullDim_eq_zero hX (hXns x₀) hdim0
    have hsing_clopen : IsClopen ({x₀} : Set X) := ⟨isClosed_singleton, hsing_open⟩
    obtain ⟨y, hcomp, hyU⟩ := hmeet x₀
    have hy_mem : y ∈ ({x₀} : Set X) :=
      hsing_clopen.connectedComponent_subset (mem_singleton x₀)
        (hcomp.symm ▸ mem_connectedComponent)
    have hx₀U : h x₀.val ∈ U := (mem_singleton_iff.mp hy_mem) ▸ hyU
    refine ⟨{x₀}, ContinuousMap.const _ (ψ ⟨h x₀.val, hx₀U⟩), hsing_open, mem_singleton x₀, ?_⟩
    intro y hyU'
    have hy_val : y.val.val = x₀.val := congrArg Subtype.val (mem_singleton_iff.mp y.property)
    exact congrArg ψ (Subtype.ext (congrArg h hy_val.symm))
  · obtain ⟨r, U_x, α, γ, hr_pos, hUx_open, hx_Ux, hα0, hγ_an, hγ_prop⟩ :=
      exists_analytic_curve_chart_of_localKrullDim_eq_one hX hWopen hXW (hXns x₀) hdim1
    have hno_ev0 := non_eventuallyZero_polynomial_on_curve hX hXns hXdim hWopen hXW hh_an
      (Q_U * Q) fun x ↦ by
        obtain ⟨y, hyc, hyU⟩ := hmeet x
        exact ⟨y, hyc, by
          rw [map_mul]
          exact mul_ne_zero ((hmemU_iff y).mp hyU) (hQ_ne ⟨h y.val, hyU⟩)⟩
    have hγ0_W : γ 0 ∈ W := (hγ_prop ⟨0, Metric.mem_ball_self hr_pos⟩).2
    have hhγ_an0 : AnalyticAt ℝ (fun t : ℝ ↦ h (γ t)) 0 :=
      AnalyticAt.comp (hh_an (γ 0) hγ0_W) (hγ_an 0 (Metric.mem_ball_self hr_pos))
    have hpoly_an0 : ∀ R : MvPolynomial τ ℝ, AnalyticAt ℝ (fun t : ℝ ↦ eval (h (γ t)) R) 0 :=
      fun R ↦ AnalyticAt.aeval_mvPolynomial
        (fun j ↦ AnalyticAt.comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : τ ↦ ℝ) j).analyticAt _) hhγ_an0) R
    let bU : ℝ → ℝ := fun t ↦ eval (h (γ t)) Q_U
    let b : ℝ → ℝ := fun t ↦ eval (h (γ t)) Q
    have hb_prod_not_ev0 : ¬ (∀ᶠ t in 𝓝 (0 : ℝ), eval (h (γ t)) (Q_U * Q) = 0) := by
      intro hev0
      apply hno_ev0 x₀
      obtain ⟨δ, hδ_pos, hδ_zero⟩ := Metric.eventually_nhds_iff.mp hev0
      let r' := min r δ
      have hr'_pos : 0 < r' := lt_min hr_pos hδ_pos
      let B' : Set (Metric.ball (0 : ℝ) r) := {t | |t.val| < r'}
      have hB'_open : IsOpen B' :=
        isOpen_lt (continuous_abs.comp continuous_subtypeVal) continuous_const
      let N' : Set X := (Subtype.val : U_x → X) '' (α '' B')
      have hN'_open : IsOpen N' := hUx_open.isOpenMap_subtypeVal _ (α.isOpenMap B' hB'_open)
      have hx_N' : x₀ ∈ N' :=
        ⟨α ⟨0, Metric.mem_ball_self hr_pos⟩,
          ⟨⟨0, Metric.mem_ball_self hr_pos⟩, by simp [B', hr'_pos], rfl⟩, hα0⟩
      refine Filter.eventually_of_mem (hN'_open.mem_nhds hx_N') ?_
      rintro _ ⟨_, ⟨t, htB', rfl⟩, rfl⟩
      have h0t := hδ_zero (y := t.val)
        (by simpa [Real.dist_eq] using htB'.trans_le (min_le_right r δ))
      rwa [(hγ_prop t).1] at h0t
    have hbU_not_ev0 : ¬ (∀ᶠ t in 𝓝 (0 : ℝ), bU t = 0) := fun hev ↦
      hb_prod_not_ev0 (hev.mono fun t ht ↦ by simp [map_mul, bU, ht])
    have hb_not_ev0 : ¬ (∀ᶠ t in 𝓝 (0 : ℝ), b t = 0) := fun hev ↦
      hb_prod_not_ev0 (hev.mono fun t ht ↦ by simp [map_mul, b, ht])
    have hbU_punc : ∀ᶠ t in 𝓝[≠] (0 : ℝ), bU t ≠ 0 :=
      (hpoly_an0 Q_U).eventually_eq_zero_or_eventually_ne_zero.resolve_left hbU_not_ev0
    obtain ⟨pb, hpb⟩ := hpoly_an0 Q
    have hpb_ne : pb ≠ 0 := fun h0 ↦ hb_not_ev0 (hpb.locally_zero_iff.mpr h0)
    have hb_punc : ∀ᶠ t in 𝓝[≠] (0 : ℝ), b t ≠ 0 := hpb.locally_ne_zero hpb_ne
    have hpunc_both : ∀ᶠ t in 𝓝[≠] (0 : ℝ), bU t ≠ 0 ∧ b t ≠ 0 := hbU_punc.and hb_punc
    rw [eventually_nhdsWithin_iff] at hpunc_both
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ne⟩ := Metric.eventually_nhds_iff.mp hpunc_both
    let r₁ : ℝ := min r δ₁
    have hr₁_pos : 0 < r₁ := lt_min hr_pos hδ₁_pos
    have ht_inU : ∀ (t : ℝ), 0 < |t| → |t| < r₁ →
        ∃ ht_ball : t ∈ Metric.ball (0 : ℝ) r, h (γ t) ∈ U ∧ b t ≠ 0 := by
      intro t ht_pos ht_lt
      have ht_ball : t ∈ Metric.ball (0 : ℝ) r := by
        simpa [Metric.mem_ball, Real.dist_eq] using ht_lt.trans_le (min_le_left r δ₁)
      have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
      have hboth := hδ₁_ne (y := t)
        (by simpa [Real.dist_eq] using ht_lt.trans_le (min_le_right r δ₁)) ht_ne
      have hγt_eq := (hγ_prop ⟨t, ht_ball⟩).1
      have h_inU : h (γ t) ∈ U := by
        rw [hγt_eq]
        exact (hmemU_iff (α ⟨t, ht_ball⟩).val).mpr (by simpa [bU, hγt_eq] using hboth.1)
      exact ⟨ht_ball, h_inU, hboth.2⟩
    let m : ℕ := pb.order
    let u : ℝ → ℝ := (swap dslope 0)^[m] b
    have hb_pow : ∀ t : ℝ, b t = t ^ m * u t := fun t ↦ by
      simpa [m, u, smul_eq_mul] using hpb.eq_pow_order_mul_iterate_dslope t
    have hu_an0 : AnalyticAt ℝ u 0 := ⟨_, hpb.has_fpower_series_iterate_dslope_fslope m⟩
    have hu0_ne : u 0 ≠ 0 := hpb.iterate_dslope_fslope_ne_zero hpb_ne
    let a : ρ → ℝ → ℝ := fun j t ↦ eval (h (γ t)) (P j)
    let aTilde : ρ → ℝ → ℝ := fun j ↦ (swap dslope 0)^[m] (a j)
    have ha_pow : ∀ (j : ρ) (t : ℝ), a j t = t ^ m * aTilde j t := by
      intro j t
      have hk0 : ∀ k < m, (swap dslope 0)^[k] (a j) 0 = 0 :=
        iterate_dslope_zero_of_div_bounded (hpoly_an0 (P j)) hb_pow hu_an0.continuousAt
          hr₁_pos fun s hs0 hsr₁ ↦ by
            obtain ⟨_, hsU, hsb_ne⟩ := ht_inU s (by rw [abs_of_pos hs0]; exact hs0)
              (by rw [abs_of_pos hs0]; exact hsr₁)
            have hψs := hψ_eq ⟨h (γ s), hsU⟩ j
            have hbnd_j := hZ_bnd (ψ ⟨h (γ s), hsU⟩).val (ψ ⟨h (γ s), hsU⟩).property j
            rw [hψs, abs_div] at hbnd_j
            exact (div_le_iff₀ (abs_pos.mpr hsb_ne)).mp hbnd_j
      simpa [aTilde, smul_eq_mul] using (pow_sub_smul_iterate_dslope_of_zero m hk0 t).symm
    have haTilde_an0 : ∀ j : ρ, AnalyticAt ℝ (aTilde j) 0 := fun j ↦ by
      obtain ⟨pj, hpj⟩ := hpoly_an0 (P j)
      exact ⟨_, hpj.has_fpower_series_iterate_dslope_fslope m⟩
    have haTilde_pi_an0 : AnalyticAt ℝ (fun t : ℝ ↦ fun j : ρ ↦ aTilde j t) 0 :=
      analyticAt_pi_fin haTilde_an0
    obtain ⟨δ_a, hδ_a_pos, haTilde_an_ball⟩ := haTilde_pi_an0.exists_ball_analyticOnNhd
    obtain ⟨δ_u, hδ_u_pos, hu_an_ball⟩ := hu_an0.exists_ball_analyticOnNhd
    have hu_ne_nhds : ∀ᶠ t in 𝓝 (0 : ℝ), u t ≠ 0 := hu_an0.continuousAt.eventually_ne hu0_ne
    obtain ⟨δ_ne, hδ_ne_pos, hu_ne_ball⟩ := Metric.eventually_nhds_iff.mp hu_ne_nhds
    let r₂ : ℝ := min (min r₁ δ_a) (min δ_u δ_ne)
    have hr₂_pos : 0 < r₂ := lt_min (lt_min hr₁_pos hδ_a_pos) (lt_min hδ_u_pos hδ_ne_pos)
    have hr₂_le_r₁ : r₂ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
    let G : ℝ → (ρ → ℝ) := fun t j ↦ aTilde j t / u t
    have hG_cont : ContinuousOn G (Metric.ball (0 : ℝ) r₂) := by
      have ha_c : ContinuousOn (fun t : ℝ ↦ fun j : ρ ↦ aTilde j t) (Metric.ball 0 r₂) :=
        haTilde_an_ball.continuousOn.mono
          (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)))
      have hu_c : ContinuousOn u (Metric.ball 0 r₂) :=
        hu_an_ball.continuousOn.mono
          (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))
      have hu_nz : ∀ t ∈ Metric.ball (0 : ℝ) r₂, u t ≠ 0 := fun t ht ↦
        hu_ne_ball (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) ht)
      rw [continuousOn_pi]
      intro j
      exact ((continuous_apply j).comp_continuousOn ha_c).div hu_c hu_nz
    have hG_eq_punc : ∀ t : ℝ, 0 < |t| → |t| < r₂ →
        ∃ htU : h (γ t) ∈ U, G t = (ψ ⟨h (γ t), htU⟩).val := by
      intro t ht_pos ht_lt
      obtain ⟨_, htU, _⟩ := ht_inU t ht_pos (ht_lt.trans_le hr₂_le_r₁)
      refine ⟨htU, funext fun j ↦ ?_⟩
      have ht_ne : t ≠ 0 := abs_pos.mp ht_pos
      have htm_ne : t ^ m ≠ 0 := pow_ne_zero m ht_ne
      rw [hψ_eq ⟨h (γ t), htU⟩ j]
      change aTilde j t / u t = a j t / b t
      rw [ha_pow j t, hb_pow t, mul_div_mul_left _ _ htm_ne]
    have hG_memZ : ∀ t ∈ Metric.ball (0 : ℝ) r₂, G t ∈ Z := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have hseq : ∀ n : ℕ, r₂ / ((n : ℝ) + 2) ∈ Metric.ball (0 : ℝ) r₂ ∧
            0 < |r₂ / ((n : ℝ) + 2)| ∧ |r₂ / ((n : ℝ) + 2)| < r₂ := by
          intro n
          have hden_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          have hpos : 0 < r₂ / ((n : ℝ) + 2) := div_pos hr₂_pos hden_pos
          have hlt : r₂ / ((n : ℝ) + 2) < r₂ :=
            div_lt_self hr₂_pos (by linarith : (1 : ℝ) < (n : ℝ) + 2)
          refine ⟨Metric.mem_ball.mpr (by rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; exact hlt),
            by rwa [abs_of_pos hpos], by rwa [abs_of_pos hpos]⟩
        have htend_seq : Tendsto (fun n : ℕ ↦ r₂ / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          simpa [div_eq_mul_inv] using tendsto_const_nhds.mul h1
        have htend_G : Tendsto (fun n : ℕ ↦ G (r₂ / ((n : ℝ) + 2))) atTop (𝓝 (G 0)) := by
          have hc0 : ContinuousAt G 0 :=
            hG_cont.continuousAt (Metric.ball_mem_nhds 0 hr₂_pos)
          exact hc0.tendsto.comp htend_seq
        refine hZ.isClosed.mem_of_tendsto htend_G (Filter.Eventually.of_forall fun n ↦ ?_)
        obtain ⟨hnU, hGn⟩ := hG_eq_punc _ (hseq n).2.1 (hseq n).2.2
        rw [hGn]
        exact (ψ ⟨h (γ _), hnU⟩).property
      · have habs_lt : |t| < r₂ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        obtain ⟨htU, hGt⟩ := hG_eq_punc t (abs_pos.mpr ht0) habs_lt
        rw [hGt]
        exact (ψ ⟨h (γ t), htU⟩).property
    have hG_agree_U : ∀ t ∈ Metric.ball (0 : ℝ) r₂, ∀ (htU : h (γ t) ∈ U),
        G t = (ψ ⟨h (γ t), htU⟩).val := by
      intro t ht htU
      by_cases ht0 : t = 0
      · subst ht0
        have hb0_ne : b 0 ≠ 0 := hQ_ne ⟨h (γ 0), htU⟩
        have hm0 : m = 0 := by
          by_contra hm_ne
          have hb0_eq := hb_pow 0
          rw [zero_pow hm_ne, zero_mul] at hb0_eq
          exact hb0_ne hb0_eq
        ext j
        have ha0 := ha_pow j 0
        have hb0 := hb_pow 0
        rw [hm0, pow_zero, one_mul] at ha0 hb0
        rw [hψ_eq ⟨h (γ 0), htU⟩ j]
        change aTilde j 0 / u 0 = a j 0 / b 0
        rw [ha0, hb0]
      · have habs_lt : |t| < r₂ := by simpa [Metric.mem_ball, Real.dist_eq] using ht
        obtain ⟨_, hGt⟩ := hG_eq_punc t (abs_pos.mpr ht0) habs_lt
        exact hGt
    let B₂ : Set (Metric.ball (0 : ℝ) r) := {t | t.val ∈ Metric.ball (0 : ℝ) r₂}
    have hB₂_open : IsOpen B₂ := Metric.isOpen_ball.preimage continuous_subtypeVal
    let V_sub : Set U_x := α '' B₂
    have hVsub_open : IsOpen V_sub := α.isOpenMap B₂ hB₂_open
    let V : Set X := (Subtype.val : U_x → X) '' V_sub
    have hV_open : IsOpen V := hUx_open.isOpenMap_subtypeVal V_sub hVsub_open
    have hx₀_V : x₀ ∈ V :=
      ⟨α ⟨0, Metric.mem_ball_self hr_pos⟩,
        ⟨⟨0, Metric.mem_ball_self hr_pos⟩, Metric.mem_ball_self hr₂_pos, rfl⟩, hα0⟩
    have hV_sub_Ux : V ⊆ U_x := by rintro _ ⟨y, _, rfl⟩; exact y.property
    have hα_symm_B₂ : ∀ y : V, (α.symm ⟨y.val, hV_sub_Ux y.property⟩).val ∈ Metric.ball
        (0 : ℝ) r₂ := by
      rintro ⟨_, ⟨z, ⟨t, htB₂, rfl⟩, rfl⟩⟩
      have hsymm : α.symm (α t) = t := α.symm_apply_apply t
      rw [show (⟨(α t).val, _⟩ : U_x) = α t from rfl, hsymm]
      exact htB₂
    let gV_fun : V → Z := fun y ↦
      ⟨G (α.symm ⟨y.val, hV_sub_Ux y.property⟩).val, hG_memZ _ (hα_symm_B₂ y)⟩
    have hgV_cont : Continuous gV_fun := by
      refine Continuous.subtype_mk ?_ _
      refine hG_cont.comp_continuous ?_ hα_symm_B₂
      exact continuous_subtypeVal.comp
        (α.symm.continuous.comp
          (Continuous.subtype_mk continuous_subtypeVal fun y ↦ hV_sub_Ux y.property))
    refine ⟨V, ⟨gV_fun, hgV_cont⟩, hV_open, hx₀_V, fun y hyU ↦ Subtype.ext ?_⟩
    let t := α.symm ⟨y.val, hV_sub_Ux y.property⟩
    have hγt_y : γ t.val = y.val.val := by
      rw [(hγ_prop t).1]
      exact congrArg (Subtype.val ∘ Subtype.val) (α.apply_symm_apply ⟨y.val, hV_sub_Ux y.property⟩)
    have htU : h (γ t.val) ∈ U := hγt_y.symm ▸ hyU
    simpa [gV_fun, t, hγt_y] using hG_agree_U t.val (hα_symm_B₂ y) htU

private lemma tendsto_of_agree_on_open {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {V : Set E} (hV : IsOpen V) (gV : C(V, F)) (f : E → F) {y : E} (hy : y ∈ V)
    (hagree : ∀ (z : E) (hz : z ∈ V), f z = gV ⟨z, hz⟩) :
    Tendsto f (𝓝 y) (𝓝 (gV ⟨y, hy⟩)) := by
  refine Filter.tendsto_def.mpr fun S hS ↦ ?_
  obtain ⟨U₀, hU₀_sub, hU₀_open, hy_U₀⟩ := mem_nhds_iff.mp (gV.continuous.continuousAt hS)
  have himg_open : IsOpen ((Subtype.val : V → E) '' U₀) := hV.isOpenMap_subtypeVal U₀ hU₀_open
  have hy_img : y ∈ (Subtype.val : V → E) '' U₀ := ⟨⟨y, hy⟩, hy_U₀, rfl⟩
  refine Filter.mem_of_superset (himg_open.mem_nhds hy_img) ?_
  rintro _ ⟨⟨z, hz⟩, hzU₀, rfl⟩
  rw [mem_preimage, hagree z hz]
  exact hU₀_sub hzU₀

/-- **One-dimensional real-analytic indeterminacy removal (existence and uniqueness)**: if
`X ⊆ σ → ℝ` is a compact nonsingular real algebraic curve (`localKrullDim ℝ X x ≤ 1` everywhere),
`U ⊆ Ybar` is Zariski-open in an algebraic set `Ybar ⊆ τ → ℝ`, `Z ⊆ ρ → ℝ` is a compact algebraic
set, `ψ : U → Z` is regular, `h : W → (τ → ℝ)` is real-analytic on an open neighborhood `W` of `X`
mapping `X` into `Ybar`, and every Euclidean connected component of `X` meets `{x : X | h x.1 ∈ U}`,
then `{x : X | h x.1 ∈ U}` is open and dense in `X` and `x ↦ ψ ⟨h x.1, hxU⟩` extends uniquely to a
continuous map `g : C(X, Z)`. -/
theorem existsUnique_continuous_extension_regular_comp_analytic_curve {σ τ ρ : Type*}
    [Fintype σ] [Fintype τ] [Finite ρ]
    {X : Set (σ → ℝ)} (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X)
    (hXns : IsNonsingular ℝ X) (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    {Ybar U : Set (τ → ℝ)} (hYbar : IsAlgebraicSet ℝ Ybar) (hU : IsZariskiOpenIn U Ybar)
    {Z : Set (ρ → ℝ)} (hZ : IsAlgebraicSet ℝ Z) (hZcomp : IsCompact Z)
    {ψ : U → Z} (hψ : IsRegularMap ψ)
    {W : Set (σ → ℝ)} (hWopen : IsOpen W) (hXW : X ⊆ W)
    {h : (σ → ℝ) → (τ → ℝ)} (hh_an : AnalyticOnNhd ℝ h W) (hhY : ∀ x : X, h x.val ∈ Ybar)
    (hmeet : ∀ x : X, ∃ y : X, connectedComponent y = connectedComponent x ∧ h y.val ∈ U) :
    Dense {x : X | h x.val ∈ U} ∧ IsOpen {x : X | h x.val ∈ U} ∧
      ∃! g : C(X, Z), ∀ (x : X) (hxU : h x.val ∈ U), g x = ψ ⟨h x.val, hxU⟩ := by
  classical
  have : CompactSpace X := isCompact_iff_compactSpace.mp hXcomp
  obtain ⟨hU_open, hU_dense⟩ :=
    isOpen_and_dense_preimage_zariskiOpen_curve hX hXns hXdim hU hWopen hXW hh_an hhY hmeet
  choose V gV hV_open hx_V hgV_eq using fun x : X ↦
    exists_local_continuous_extension_at_point hX hXns hXdim hYbar hU hZ hZcomp hψ hWopen hXW
      hh_an hhY hmeet x
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover V hV_open
    fun x _ ↦ mem_iUnion.mpr ⟨x, hx_V x⟩
  have hagree : ∀ (x₁ x₂ y : X) (hy₁ : y ∈ V x₁) (hy₂ : y ∈ V x₂),
      gV x₁ ⟨y, hy₁⟩ = gV x₂ ⟨y, hy₂⟩ := by
    intro x₁ x₂ y hy₁ hy₂
    let UX : Set X := {x : X | h x.val ∈ U}
    have : (𝓝[UX] y).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hU_dense y)
    let f₁ : X → Z := fun z ↦ if hz₁ : z ∈ V x₁ then gV x₁ ⟨z, hz₁⟩ else gV x₁ ⟨y, hy₁⟩
    let f₂ : X → Z := fun z ↦ if hz₂ : z ∈ V x₂ then gV x₂ ⟨z, hz₂⟩ else gV x₂ ⟨y, hy₂⟩
    have hev_eq : f₁ =ᶠ[𝓝[UX] y] f₂ := by
      have hmem : UX ∩ (V x₁ ∩ V x₂) ∈ 𝓝[UX] y :=
        inter_mem_nhdsWithin UX ((hV_open x₁ |>.inter (hV_open x₂)).mem_nhds ⟨hy₁, hy₂⟩)
      filter_upwards [hmem] with z ⟨hzU, hz₁, hz₂⟩
      simp only [f₁, f₂, hz₁, hz₂, ↓reduceDIte]
      exact (hgV_eq x₁ ⟨z, hz₁⟩ hzU).trans (hgV_eq x₂ ⟨z, hz₂⟩ hzU).symm
    have htend₁ : Tendsto f₁ (𝓝[UX] y) (𝓝 (gV x₁ ⟨y, hy₁⟩)) :=
      (tendsto_of_agree_on_open (hV_open x₁) (gV x₁) f₁ hy₁
        fun z hz ↦ by simp only [f₁, hz, ↓reduceDIte]).mono_left nhdsWithin_le_nhds
    have htend₂ : Tendsto f₂ (𝓝[UX] y) (𝓝 (gV x₂ ⟨y, hy₂⟩)) :=
      (tendsto_of_agree_on_open (hV_open x₂) (gV x₂) f₂ hy₂
        fun z hz ↦ by simp only [f₂, hz, ↓reduceDIte]).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique (htend₁.congr' hev_eq) htend₂
  have hs_mem : ∀ x : X, ∃ i : X, i ∈ s ∧ x ∈ V i := fun x ↦
    let ⟨i, hi_s, hx_Vi⟩ := mem_iUnion₂.mp (hs_cov (mem_univ x))
    ⟨i, hi_s, hx_Vi⟩
  let g_fun : X → Z := fun x ↦
    gV (Classical.choose (hs_mem x)) ⟨x, (Classical.choose_spec (hs_mem x)).2⟩
  have hg_eq_V : ∀ (i x : X) (hx : x ∈ V i), g_fun x = gV i ⟨x, hx⟩ := fun i x hx ↦
    hagree (Classical.choose (hs_mem x)) i x (Classical.choose_spec (hs_mem x)).2 hx
  have hg_cont : Continuous g_fun := by
    rw [continuous_iff_continuousAt]
    intro x₀
    let i₀ : X := Classical.choose (hs_mem x₀)
    have hx₀_i₀ : x₀ ∈ V i₀ := (Classical.choose_spec (hs_mem x₀)).2
    rw [ContinuousAt, hg_eq_V i₀ x₀ hx₀_i₀]
    exact tendsto_of_agree_on_open (hV_open i₀) (gV i₀) g_fun hx₀_i₀ (hg_eq_V i₀)
  let g : C(X, Z) := ⟨g_fun, hg_cont⟩
  have hg_ext : ∀ (x : X) (hxU : h x.val ∈ U), g x = ψ ⟨h x.val, hxU⟩ := fun x hxU ↦
    (hg_eq_V x x (hx_V x)).trans (hgV_eq x ⟨x, hx_V x⟩ hxU)
  refine ⟨hU_dense, hU_open, g, hg_ext, fun g' hg' ↦ ?_⟩
  refine ContinuousMap.ext fun x ↦ ?_
  have hcl : Set.EqOn g' g (closure {y : X | h y.val ∈ U}) :=
    Set.EqOn.closure (fun y hyU ↦ (hg' y hyU).trans (hg_ext y hyU).symm)
      g'.continuous g.continuous
  exact hcl (hU_dense x)

/-- **One-dimensional real-analytic indeterminacy removal**: existence form of
`MvPolynomial.existsUnique_continuous_extension_regular_comp_analytic_curve`. -/
theorem exists_continuous_extension_regular_comp_analytic_curve {σ τ ρ : Type*}
    [Fintype σ] [Fintype τ] [Finite ρ]
    {X : Set (σ → ℝ)} (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X)
    (hXns : IsNonsingular ℝ X) (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    {Ybar U : Set (τ → ℝ)} (hYbar : IsAlgebraicSet ℝ Ybar) (hU : IsZariskiOpenIn U Ybar)
    {Z : Set (ρ → ℝ)} (hZ : IsAlgebraicSet ℝ Z) (hZcomp : IsCompact Z)
    {ψ : U → Z} (hψ : IsRegularMap ψ)
    {W : Set (σ → ℝ)} (hWopen : IsOpen W) (hXW : X ⊆ W)
    {h : (σ → ℝ) → (τ → ℝ)} (hh_an : AnalyticOnNhd ℝ h W) (hhY : ∀ x : X, h x.val ∈ Ybar)
    (hmeet : ∀ x : X, ∃ y : X, connectedComponent y = connectedComponent x ∧ h y.val ∈ U) :
    (Dense {x : X | h x.val ∈ U} ∧ IsOpen {x : X | h x.val ∈ U}) ∧
      ∃ g : C(X, Z), ∀ (x : X) (hxU : h x.val ∈ U), g x = ψ ⟨h x.val, hxU⟩ := by
  obtain ⟨hdense, hopen, g, hg, -⟩ :=
    existsUnique_continuous_extension_regular_comp_analytic_curve
      hX hXcomp hXns hXdim hYbar hU hZ hZcomp hψ hWopen hXW hh_an hhY hmeet
  exact ⟨⟨hdense, hopen⟩, g, hg⟩

end ContinuousExtension

/-! ### 4. Stereographic north-pole extension witness on the unit circle -/

section CircleWitness

private lemma isCompact_unitSphereLocus_one : IsCompact (TauCeti.unitSphereLocus 1) := by
  have hclosed : IsClosed (TauCeti.unitSphereLocus 1) :=
    (isUniformlyRetractRational_unitSphereLocus 1).isAlgebraicSet.isClosed
  refine (ProperSpace.isCompact_closedBall (0 : Fin 2 → ℝ) 1).of_isClosed_subset hclosed ?_
  intro u hu
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  intro j
  have hsum : ∑ i : Fin 2, u i ^ 2 = 1 := TauCeti.mem_unitSphereLocus_iff.mp hu
  have hj : u j ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow, ← hsum]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i)) (Finset.mem_univ j)
  simpa [Real.dist_eq] using abs_le.mpr (abs_le_of_sq_le_sq' hj zero_le_one)

/-- **Non-vacuity witness on the unit circle `S¹ = TauCeti.unitSphereLocus 1`**: the regular
stereographic round-trip map `ψ : S¹ \ {(1, 0)} → S¹` (`u ↦ stereoNorthInv (stereoNorthFwd u)`)
extends uniquely across the north-pole indeterminacy `TauCeti.northPoleVec 1 = (1, 0)` to a
continuous map `g : C(S¹, S¹)`, and `g` fixes the north pole. -/
theorem existsUnique_continuous_extension_stereo_unitSphereLocus_one :
    let U : Set (Fin 2 → ℝ) := TauCeti.unitSphereLocus 1 \ {TauCeti.northPoleVec 1}
    let ψ : U → TauCeti.unitSphereLocus 1 := fun u ↦
      ⟨TauCeti.stereoNorthInv 1 (TauCeti.stereoNorthFwd 1 u.val),
        TauCeti.stereoNorthInv_mem_unitSphereLocus 1 _⟩
    IsRegularMap ψ ∧
    ∃! g : C(TauCeti.unitSphereLocus 1, TauCeti.unitSphereLocus 1),
      (∀ (x : TauCeti.unitSphereLocus 1) (hxU : x.val ∈ U), g x = ψ ⟨x.val, hxU⟩) ∧
      g ⟨TauCeti.northPoleVec 1, TauCeti.northPoleVec_mem_unitSphereLocus 1⟩ =
        ⟨TauCeti.northPoleVec 1, TauCeti.northPoleVec_mem_unitSphereLocus 1⟩ := by
  intro U ψ
  have hψ_eq_inc : ∀ u : U, ψ u = ⟨u.val, u.property.1⟩ := fun u ↦
    Subtype.ext (TauCeti.stereoNorthInv_stereoNorthFwd u.property.1 fun h ↦
      u.property.2 (mem_singleton_iff.mpr h))
  have hψ_reg : IsRegularMap ψ :=
    IsRegularMap.congr (fun j ↦ IsRegularFunction.coord j) fun u ↦ (hψ_eq_inc u).symm
  have hmeet : ∀ x : TauCeti.unitSphereLocus 1,
      ∃ y : TauCeti.unitSphereLocus 1, connectedComponent y = connectedComponent x ∧ y.val ∈ U := by
    intro x
    by_cases hxN : x.val = TauCeti.northPoleVec 1
    · let chart : (Fin 1 → ℝ) → TauCeti.unitSphereLocus 1 := fun w ↦
        ⟨TauCeti.stereoSouthInv 1 w, TauCeti.stereoSouthInv_mem_unitSphereLocus 1 w⟩
      have hchart_cont : Continuous chart :=
        (TauCeti.isOpenEmbedding_stereoSouthInv_unitSphereLocus 1).continuous
      have hchart_conn : IsConnected (Set.range chart) := isConnected_range hchart_cont
      let y : TauCeti.unitSphereLocus 1 := chart 1
      have hyU : y.val ∈ U := ⟨y.property, fun h ↦ by
        have h10 : (1 : Fin 1 → ℝ) = 0 := TauCeti.stereoSouthInv_injective 1
          ((mem_singleton_iff.mp h).trans (TauCeti.stereoSouthInv_zero_vec 1).symm)
        exact one_ne_zero (congrFun h10 0)⟩
      have hy_range : y ∈ Set.range chart := ⟨1, rfl⟩
      have hx_range : x ∈ Set.range chart :=
        ⟨0, Subtype.ext ((TauCeti.stereoSouthInv_zero_vec 1).trans hxN.symm)⟩
      have hsub := hchart_conn.isPreconnected.subset_connectedComponent hy_range
      exact ⟨y, connectedComponent_eq (hsub hx_range), hyU⟩
    · exact ⟨x, rfl, ⟨x.property, fun h ↦ hxN (mem_singleton_iff.mp h)⟩⟩
  obtain ⟨_, _, g, hg_ext, hg_uniq⟩ :=
    existsUnique_continuous_extension_regular_comp_analytic_curve
      (isUniformlyRetractRational_unitSphereLocus 1).isAlgebraicSet
      isCompact_unitSphereLocus_one
      (isNonsingular_unitSphereLocus 1)
      (fun x ↦ (localKrullDim_unitSphereLocus 1 x).le)
      (isUniformlyRetractRational_unitSphereLocus 1).isAlgebraicSet
      (isZariskiOpenIn_unitSphereLocus_sdiff_northPoleVec 1)
      (isUniformlyRetractRational_unitSphereLocus 1).isAlgebraicSet
      isCompact_unitSphereLocus_one
      hψ_reg isOpen_univ (subset_univ _) analyticOnNhd_id (fun x ↦ x.property) hmeet
  have hid_ext : ∀ (x : TauCeti.unitSphereLocus 1) (hxU : x.val ∈ U),
      ContinuousMap.id _ x = ψ ⟨x.val, hxU⟩ := fun x hxU ↦ (hψ_eq_inc ⟨x.val, hxU⟩).symm
  have hg_id : g = ContinuousMap.id _ := (hg_uniq _ hid_ext).symm
  refine ⟨hψ_reg, g, ⟨hg_ext, by rw [hg_id]; rfl⟩, fun g' ⟨hg'_ext, _⟩ ↦ hg_uniq g' hg'_ext⟩

end CircleWitness

end MvPolynomial
