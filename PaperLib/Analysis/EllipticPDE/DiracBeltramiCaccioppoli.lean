/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.DiracBeltrami

import PaperLib.Analysis.EllipticPDE.HodgeDiracEnergy
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Dirac--Beltrami Solution Closure, Caccioppoli Inequalities, and Interior `H¹` Estimates

Domain monotonicity and vector-space closure properties for global Dirac--Beltrami solutions,
the unconditional interior Caccioppoli inequality for global and local Dirac--Beltrami solutions
with uniformly elliptic measurable coefficients `‖M‖_{L^∞(Ω)} ≤ M₀ < 1`, and interior `H¹(U)`
estimates controlled by `‖F‖_{L²}` under standard Lean axioms.

## Main declarations

* `EllipticPDE.IsUniformlyEllipticBeltramiCoeff.mono`,
  `EllipticPDE.IsDiracBeltramiSol.restrictL`, `EllipticPDE.IsDiracBeltramiSol.zero`,
  `EllipticPDE.IsDiracBeltramiSol.smul`, `EllipticPDE.IsDiracBeltramiSol.neg`,
  `EllipticPDE.IsDiracBeltramiSol.add`, `EllipticPDE.IsDiracBeltramiSol.sub`:
  domain monotonicity and vector-space closure for global Dirac--Beltrami solutions.
* `EllipticPDE.caccioppoli_cutoff_of_isDiracBeltramiSol`,
  `EllipticPDE.caccioppoli_cutoff_of_isDiracBeltramiSolLoc`,
  `EllipticPDE.norm_exteriorFormH1_le_of_isDiracBeltramiSol`,
  `EllipticPDE.norm_exteriorFormH1_le_of_isDiracBeltramiSolLoc`:
  interior Caccioppoli cutoff inequalities and interior `H¹(U)` control by `‖F‖_{L²(Ω)}` for
  global and local Dirac--Beltrami solutions.

## References

* Erik Duse, *A generalized Montel theorem for a class of first order elliptic equations with
  measurable coefficients*, arXiv:2011.12185 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace EllipticPDE

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Topology

/-! ### Section 1: Private `PiLp 2` Helpers -/

section Helpers

variable {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}

private def piLpSingleFormL_aux (s : Finset (Fin n)) : ℝ →L[ℝ] ExteriorFormFiber n :=
  LinearMap.mkContinuous
    { toFun := fun r ↦ WithLp.toLp 2 (fun t : Finset (Fin n) ↦ if t = s then r else 0)
      map_add' := fun a b ↦ PiLp.ext fun t ↦ by
        simp only [PiLp.add_apply]; split_ifs <;> simp
      map_smul' := fun c a ↦ PiLp.ext fun t ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
    1 fun r ↦ by
      rw [one_mul]; refine le_of_sq_le_sq ?_ (norm_nonneg r)
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs, sq_abs]

private lemma piLpSingleFormL_apply (s t : Finset (Fin n)) (r : ℝ) :
    piLpSingleFormL_aux s r t = if t = s then r else 0 := by
  rw [piLpSingleFormL_aux, LinearMap.mkContinuous_apply]; rfl

private lemma norm_exteriorFormL2_sq (G : ExteriorFormL2 Ω) :
    ‖G‖ ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖exteriorFormL2ToFun G x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [← Lp.integral_norm_sq_eq_norm_sq (G _)]
  rw [← integral_finsetSum _ fun s _ ↦ (Lp.memLp (G s)).norm.integrable_sq]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [PiLp.norm_sq_eq_of_L2]; simp_rw [exteriorFormL2ToFun_apply]

end Helpers

/-! ### Section 2: Closure, Caccioppoli Inequality, and Interior `H¹` Estimates -/

section CaccioppoliAndInteriorH1

variable {n : ℕ}

/-- Restricting to a smaller open domain preserves uniform ellipticity of a Beltrami coefficient
field `M`. -/
theorem IsUniformlyEllipticBeltramiCoeff.mono {U Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)}
    {M₀ : ℝ} (hM : IsUniformlyEllipticBeltramiCoeff Ω M M₀) (hU : U ≤ Ω) :
    IsUniformlyEllipticBeltramiCoeff U M M₀ := by
  rw [isUniformlyEllipticBeltramiCoeff_iff] at hM ⊢
  refine ⟨hM.1, hM.2.1, hM.2.2.filter_mono ?_⟩
  exact ae_mono (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hU))

private lemma w1pPartialDerivL_restrictL_ae' {U Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hU : U ≤ Ω) (i : Fin n) (u : TauCeti.W1p volume Ω 2) :
    (TauCeti.PDE.w1pPartialDerivL (Ω := U) i (TauCeti.W1p.restrictL hU u) :
        EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑U]
      (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i u : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hm := ae_mono (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hU))
  filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae (Ω := U) i (TauCeti.W1p.restrictL hU u),
    (TauCeti.PDE.w1pPartialDerivL_apply_ae (Ω := Ω) i u).filter_mono hm,
    TauCeti.W1p.gradient_restrictL_ae hU u] with x hx1 hx2 hg
  rw [hx1, hx2, hg]

private lemma sum_smul_w1pPartialDerivL_restrict_ae' {U Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hU : U ≤ Ω) (idx : Finset (Fin n)) (c : Fin n → ℝ) (u : Fin n → TauCeti.W1p volume Ω 2) :
    ((∑ i ∈ idx, c i • TauCeti.PDE.w1pPartialDerivL (Ω := U) i
        (TauCeti.W1p.restrictL hU (u i)) :
        Lp ℝ 2 (volume.restrict ↑U)) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑U]
      ((∑ i ∈ idx, c i • TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (u i) :
        Lp ℝ 2 (volume.restrict ↑Ω)) : EuclideanSpace ℝ (Fin n) → ℝ) := by
  have hm := ae_mono (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hU))
  filter_upwards [Lp.coeFn_fun_finsetSum idx fun i ↦ c i • TauCeti.PDE.w1pPartialDerivL
      (Ω := U) i (TauCeti.W1p.restrictL hU (u i)), (Lp.coeFn_fun_finsetSum idx fun i ↦ c i •
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (u i)).filter_mono hm, Filter.eventually_all.mpr
      fun i ↦ Lp.coeFn_smul (c i) (TauCeti.PDE.w1pPartialDerivL (Ω := U) i
      (TauCeti.W1p.restrictL hU (u i))), Filter.eventually_all.mpr fun i ↦ (Lp.coeFn_smul (c i)
      (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (u i))).filter_mono hm,
    Filter.eventually_all.mpr fun i ↦ w1pPartialDerivL_restrictL_ae' hU i (u i)] with
    x hs1 hs2 hm1 hm2 hp
  rw [hs1, hs2]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hm1 i, hm2 i, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hp i]

private lemma lp_add_sub_ae_eq' {E : Type*} [MeasurableSpace E] {μ₁ μ₂ : Measure E}
    (hμ : μ₁ ≤ μ₂) (a₁ b₁ : Lp ℝ 2 μ₁) (a₂ b₂ : Lp ℝ 2 μ₂)
    (ha : (a₁ : E → ℝ) =ᵐ[μ₁] (a₂ : E → ℝ)) (hb : (b₁ : E → ℝ) =ᵐ[μ₁] (b₂ : E → ℝ)) :
    ∀ᵐ x ∂μ₁, ((a₁ + b₁ : Lp ℝ 2 μ₁) : E → ℝ) x = ((a₂ + b₂ : Lp ℝ 2 μ₂) : E → ℝ) x ∧
      ((a₁ - b₁ : Lp ℝ 2 μ₁) : E → ℝ) x = ((a₂ - b₂ : Lp ℝ 2 μ₂) : E → ℝ) x := by
  filter_upwards [Lp.coeFn_add a₁ b₁, (Lp.coeFn_add a₂ b₂).filter_mono (ae_mono hμ),
    Lp.coeFn_sub a₁ b₁, (Lp.coeFn_sub a₂ b₂).filter_mono (ae_mono hμ), ha, hb] with
    x hp1 hp2 hm1 hm2 ha' hb'
  exact ⟨by rw [hp1, hp2, Pi.add_apply, Pi.add_apply, ha', hb'],
    by rw [hm1, hm2, Pi.sub_apply, Pi.sub_apply, ha', hb']⟩

private lemma hodgeDiracPlusL_comp_apply_fun {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (F : ExteriorFormH1 Ω) (s : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (hodgeDiracPlusL F s : EuclideanSpace ℝ (Fin n) → ℝ) x =
      ((exteriorDerivFormL F s + codifferentialFormL F s :
        Lp ℝ 2 (volume.restrict ↑Ω)) : EuclideanSpace ℝ (Fin n) → ℝ) x :=
  congrArg (fun p : Lp ℝ 2 (volume.restrict ↑Ω) ↦ (p : EuclideanSpace ℝ (Fin n) → ℝ) x)
    (by rw [hodgeDiracPlusL_apply]; rfl)

private lemma hodgeDiracMinusL_comp_apply_fun {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (F : ExteriorFormH1 Ω) (s : Finset (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    (hodgeDiracMinusL F s : EuclideanSpace ℝ (Fin n) → ℝ) x =
      ((exteriorDerivFormL F s - codifferentialFormL F s :
        Lp ℝ 2 (volume.restrict ↑Ω)) : EuclideanSpace ℝ (Fin n) → ℝ) x :=
  congrArg (fun p : Lp ℝ 2 (volume.restrict ↑Ω) ↦ (p : EuclideanSpace ℝ (Fin n) → ℝ) x)
    (by rw [hodgeDiracMinusL_apply]; rfl)

private lemma hodgeDirac_restrictL_ae' {U Ω : Opens (EuclideanSpace ℝ (Fin n))} (hU : U ≤ Ω)
    (F : ExteriorFormH1 Ω) :
    ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
      exteriorFormL2ToFun (hodgeDiracPlusL (restrictExteriorFormH1L hU F)) x =
        exteriorFormL2ToFun (hodgeDiracPlusL F) x ∧
      exteriorFormL2ToFun (hodgeDiracMinusL (restrictExteriorFormH1L hU F)) x =
        exteriorFormL2ToFun (hodgeDiracMinusL F) x := by
  have hm := Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hU)
  have hcomp (s : Finset (Fin n)) : ∀ᵐ x ∂volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))),
      (hodgeDiracPlusL (restrictExteriorFormH1L hU F) s : EuclideanSpace ℝ (Fin n) → ℝ) x =
        (hodgeDiracPlusL F s : EuclideanSpace ℝ (Fin n) → ℝ) x ∧
      (hodgeDiracMinusL (restrictExteriorFormH1L hU F) s : EuclideanSpace ℝ (Fin n) → ℝ) x =
        (hodgeDiracMinusL F s : EuclideanSpace ℝ (Fin n) → ℝ) x := by
    have hd : (exteriorDerivFormL (restrictExteriorFormH1L hU F) s : EuclideanSpace ℝ (Fin n) →
        ℝ) =ᵐ[volume.restrict ↑U] (exteriorDerivFormL F s : EuclideanSpace ℝ (Fin n) → ℝ) := by
      simp_rw [exteriorDerivFormL_apply, restrictExteriorFormH1L_apply]
      exact sum_smul_w1pPartialDerivL_restrict_ae' hU s _ (fun i ↦ F (s.erase i))
    have hdel : (codifferentialFormL (restrictExteriorFormH1L hU F) s : EuclideanSpace ℝ (Fin n) →
        ℝ) =ᵐ[volume.restrict ↑U] (codifferentialFormL F s : EuclideanSpace ℝ (Fin n) → ℝ) := by
      simp_rw [codifferentialFormL_apply, restrictExteriorFormH1L_apply]
      exact sum_smul_w1pPartialDerivL_restrict_ae' hU _ _ (fun i ↦ F (insert i s))
    have hres := lp_add_sub_ae_eq' hm
      (exteriorDerivFormL (restrictExteriorFormH1L hU F) s)
      (codifferentialFormL (restrictExteriorFormH1L hU F) s)
      (exteriorDerivFormL F s) (codifferentialFormL F s) hd hdel
    have hpl1 := hodgeDiracPlusL_comp_apply_fun (restrictExteriorFormH1L hU F) s
    have hpl2 := hodgeDiracPlusL_comp_apply_fun F s
    have hmi1 := hodgeDiracMinusL_comp_apply_fun (restrictExteriorFormH1L hU F) s
    have hmi2 := hodgeDiracMinusL_comp_apply_fun F s
    filter_upwards [hres] with x hx
    exact ⟨(hpl1 x).trans (hx.1.trans (hpl2 x).symm),
      (hmi1 x).trans (hx.2.trans (hmi2 x).symm)⟩
  filter_upwards [Filter.eventually_all.mpr hcomp] with x hx
  exact ⟨PiLp.ext fun s ↦ by rw [exteriorFormL2ToFun_apply, exteriorFormL2ToFun_apply, (hx s).1],
    PiLp.ext fun s ↦ by rw [exteriorFormL2ToFun_apply, exteriorFormL2ToFun_apply, (hx s).2]⟩

/-- Restricting a global Dirac--Beltrami solution to a smaller open domain preserves the
Dirac--Beltrami equation. -/
theorem IsDiracBeltramiSol.restrictL {U Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)}
    {F : ExteriorFormH1 Ω} (hF : IsDiracBeltramiSol Ω M F) (hU : U ≤ Ω) :
    IsDiracBeltramiSol U M (restrictExteriorFormH1L hU F) := by
  rw [isDiracBeltramiSol_iff] at hF ⊢
  have hm := ae_mono (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hU))
  filter_upwards [hF.filter_mono hm, hodgeDirac_restrictL_ae' hU F] with x hx ⟨hpl, hmi⟩
  rw [hmi, hpl, hx]

private lemma exteriorFormL2ToFun_zero_ae {Ω : Opens (EuclideanSpace ℝ (Fin n))} :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      exteriorFormL2ToFun (0 : ExteriorFormL2 Ω) x = 0 := by
  have h1 (s : Finset (Fin n)) :
      ((0 : ExteriorFormL2 Ω) s : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑Ω] 0 :=
    Lp.coeFn_zero _ _ _
  filter_upwards [Filter.eventually_all.mpr h1] with x hx
  ext s; rw [exteriorFormL2ToFun_apply, hx s, Pi.zero_apply, PiLp.zero_apply]

private lemma exteriorFormL2ToFun_add_ae {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (F G : ExteriorFormL2 Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      exteriorFormL2ToFun (F + G) x = exteriorFormL2ToFun F x + exteriorFormL2ToFun G x := by
  have h1 (s : Finset (Fin n)) := Lp.coeFn_add (F s) (G s)
  filter_upwards [Filter.eventually_all.mpr h1] with x hx
  ext s
  rw [exteriorFormL2ToFun_apply, PiLp.add_apply, PiLp.add_apply, exteriorFormL2ToFun_apply,
    exteriorFormL2ToFun_apply]
  exact hx s

private lemma exteriorFormL2ToFun_smul_ae {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (c : ℝ) (F : ExteriorFormL2 Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
      exteriorFormL2ToFun (c • F) x = c • exteriorFormL2ToFun F x := by
  have h1 (s : Finset (Fin n)) := Lp.coeFn_smul c (F s)
  filter_upwards [Filter.eventually_all.mpr h1] with x hx
  ext s
  rw [exteriorFormL2ToFun_apply, PiLp.smul_apply, PiLp.smul_apply, exteriorFormL2ToFun_apply]
  exact hx s

/-- The zero exterior `H¹` form is a Dirac--Beltrami solution. -/
theorem IsDiracBeltramiSol.zero {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)} :
    IsDiracBeltramiSol Ω M 0 := by
  rw [isDiracBeltramiSol_iff, map_zero, map_zero]
  filter_upwards [exteriorFormL2ToFun_zero_ae] with x hx
  rw [hx, map_zero]

/-- Scalar multiples of Dirac--Beltrami solutions are Dirac--Beltrami solutions. -/
theorem IsDiracBeltramiSol.smul {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)}
    {F : ExteriorFormH1 Ω} (hF : IsDiracBeltramiSol Ω M F) (c : ℝ) :
    IsDiracBeltramiSol Ω M (c • F) := by
  rw [isDiracBeltramiSol_iff] at hF ⊢
  rw [map_smul, map_smul]
  filter_upwards [hF, exteriorFormL2ToFun_smul_ae c (hodgeDiracMinusL F),
    exteriorFormL2ToFun_smul_ae c (hodgeDiracPlusL F)] with x hx hm hp
  rw [hm, hp, map_smul, hx]

/-- Negations of Dirac--Beltrami solutions are Dirac--Beltrami solutions. -/
theorem IsDiracBeltramiSol.neg {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)}
    {F : ExteriorFormH1 Ω} (hF : IsDiracBeltramiSol Ω M F) :
    IsDiracBeltramiSol Ω M (-F) := by
  rw [← neg_one_smul ℝ F]
  exact hF.smul (-1)

/-- Sums of Dirac--Beltrami solutions are Dirac--Beltrami solutions. -/
theorem IsDiracBeltramiSol.add {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)}
    {F G : ExteriorFormH1 Ω} (hF : IsDiracBeltramiSol Ω M F) (hG : IsDiracBeltramiSol Ω M G) :
    IsDiracBeltramiSol Ω M (F + G) := by
  rw [isDiracBeltramiSol_iff] at hF hG ⊢
  rw [map_add, map_add]
  filter_upwards [hF, hG, exteriorFormL2ToFun_add_ae (hodgeDiracMinusL F) (hodgeDiracMinusL G),
    exteriorFormL2ToFun_add_ae (hodgeDiracPlusL F) (hodgeDiracPlusL G)] with x hxF hxG hm hp
  rw [hm, hp, map_add, hxF, hxG]

/-- Differences of Dirac--Beltrami solutions are Dirac--Beltrami solutions. -/
theorem IsDiracBeltramiSol.sub {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)}
    {F G : ExteriorFormH1 Ω} (hF : IsDiracBeltramiSol Ω M F) (hG : IsDiracBeltramiSol Ω M G) :
    IsDiracBeltramiSol Ω M (F - G) := by
  rw [sub_eq_add_neg]
  exact hF.add hG.neg

private lemma memLp_exteriorFormL2ToFun {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (H : ExteriorFormL2 Ω) :
    MemLp (exteriorFormL2ToFun H) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  classical
  have heq : exteriorFormL2ToFun H =
      fun x ↦ ∑ s : Finset (Fin n),
        piLpSingleFormL_aux s ((H s : EuclideanSpace ℝ (Fin n) → ℝ) x) := by
    ext x t
    rw [exteriorFormL2ToFun_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [piLpSingleFormL_apply]
    rw [Finset.sum_eq_single t (fun s _ hst ↦ ite_eq_right_iff.mpr fun h ↦ (hst h.symm).elim)
      (by simp), ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  rw [heq]
  have hf (s : Finset (Fin n)) :
      MemLp (fun x ↦ piLpSingleFormL_aux s ((H s : EuclideanSpace ℝ (Fin n) → ℝ) x)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (piLpSingleFormL_aux s).comp_memLp (H s)
  have hsum : ∀ idx : Finset (Finset (Fin n)),
      MemLp (fun x ↦ ∑ s ∈ idx, piLpSingleFormL_aux s ((H s : EuclideanSpace ℝ (Fin n) → ℝ) x))
        2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := fun idx ↦ by
    induction idx using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq' : (fun x ↦ ∑ b ∈ insert a s,
            piLpSingleFormL_aux b ((H b : EuclideanSpace ℝ (Fin n) → ℝ) x)) =
          (fun x ↦ piLpSingleFormL_aux a ((H a : EuclideanSpace ℝ (Fin n) → ℝ) x)) +
            (fun x ↦ ∑ b ∈ s,
              piLpSingleFormL_aux b ((H b : EuclideanSpace ℝ (Fin n) → ℝ) x)) := by
        funext x; exact Finset.sum_insert ha
      rw [heq']
      exact (hf a).add ih
  exact hsum Finset.univ

private lemma memLp_exteriorFormH1ToFun {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (F : ExteriorFormH1 Ω) :
    MemLp (exteriorFormH1ToFun F) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  have heq : exteriorFormH1ToFun F = exteriorFormL2ToFun (exteriorFormH1ValueL F) := by
    ext x s; rw [exteriorFormH1ToFun_apply, exteriorFormL2ToFun_apply, exteriorFormH1ValueL_apply]
  rw [heq]
  exact memLp_exteriorFormL2ToFun (exteriorFormH1ValueL F)

private lemma memLp_indicator_smul_exteriorFormL2ToFun {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : Continuous ψ)
    {K : ℝ} (hψK : ∀ x, |ψ x| ≤ K) (H : ExteriorFormL2 Ω) :
    MemLp ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
      (fun y ↦ ψ y • exteriorFormL2ToFun H y)) 2 volume := by
  rw [memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet]
  have hH := memLp_exteriorFormL2ToFun H
  refine hH.of_le_mul (c := K) (hψ.aestronglyMeasurable.smul hH.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hψK x) (norm_nonneg _)

private lemma memLp_indicator_diracSymbol {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {K : ℝ} (hgK : ∀ x, ‖∇ ψ x‖ ≤ K)
    (S : EuclideanSpace ℝ (Fin n) →L[ℝ] (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n))
    (F : ExteriorFormH1 Ω) :
    MemLp ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
      (fun y ↦ S (∇ ψ y) (exteriorFormH1ToFun F y))) 2 volume := by
  rw [memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet]
  have hF := memLp_exteriorFormH1ToFun F
  have hgrad : Continuous (fun y ↦ S (∇ ψ y)) :=
    S.continuous.comp (hψ.gradient_right (m := 1) (by simp)).continuous
  have haes : AEStronglyMeasurable (fun y ↦ S (∇ ψ y) (exteriorFormH1ToFun F y))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hgrad.aestronglyMeasurable.prodMk hF.aestronglyMeasurable)
  refine hF.of_le_mul (c := ‖S‖ * K) haes (Filter.Eventually.of_forall fun x ↦ ?_)
  calc ‖S (∇ ψ x) (exteriorFormH1ToFun F x)‖
      ≤ ‖S (∇ ψ x)‖ * ‖exteriorFormH1ToFun F x‖ := (S (∇ ψ x)).le_opNorm _
    _ ≤ (‖S‖ * ‖∇ ψ x‖) * ‖exteriorFormH1ToFun F x‖ :=
        mul_le_mul_of_nonneg_right (S.le_opNorm _) (norm_nonneg _)
    _ ≤ (‖S‖ * K) * ‖exteriorFormH1ToFun F x‖ := by
        gcongr; exact hgK x

private lemma memLp_indicator_smul_gradient {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : Continuous ψ)
    {K : ℝ} (hψK : ∀ x, |ψ x| ≤ K) (u : TauCeti.W1p volume Ω 2) :
    MemLp ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
      (fun y ↦ ψ y • TauCeti.W1p.gradient u y)) 2 volume := by
  rw [memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet]
  have hu := Lp.memLp (TauCeti.W1p.gradient u)
  refine hu.of_le_mul (c := K) (hψ.aestronglyMeasurable.smul hu.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hψK x) (norm_nonneg _)

private lemma memLp_indicator_value_smul_gradient {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {K : ℝ} (hgK : ∀ x, ‖∇ ψ x‖ ≤ K) (u : TauCeti.W1p volume Ω 2) :
    MemLp ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
      (fun y ↦ TauCeti.W1p.value u y • ∇ ψ y)) 2 volume := by
  rw [memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet]
  have hu := Lp.memLp (TauCeti.W1p.value u)
  have hgrad : AEStronglyMeasurable (fun y ↦ ∇ ψ y)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (hψ.gradient_right (m := 1) (by simp)).continuous.aestronglyMeasurable
  refine hu.of_le_mul (c := K) (hu.aestronglyMeasurable.smul hgrad)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right (hgK x) (abs_nonneg _)

private lemma norm_toLp_indicator_sq {V : Type*} [NormedAddCommGroup V]
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → V}
    (hf : MemLp ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator f) 2
      (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))))) :
    ‖hf.toLp ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator f)‖ ^ 2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖f x‖ ^ 2 := by
  rw [MeasureTheory.MemLp.norm_toLp_sq hf]
  simp only [Opens.coe_top, Measure.restrict_univ]
  rw [← integral_indicator Ω.isOpen.measurableSet]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) <;> simp [hx]

private lemma norm_toLp_exteriorFormL2ToFun
    (H : ExteriorFormL2 (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
    (hH : MemLp (exteriorFormL2ToFun H) 2 volume) :
    ‖hH.toLp (exteriorFormL2ToFun H)‖ = ‖H‖ := by
  refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;>
    rw [MeasureTheory.MemLp.norm_toLp_sq hH, norm_exteriorFormL2_sq] <;>
    simp only [Opens.coe_top, Measure.restrict_univ, le_rfl]

private lemma lp_eq_add_of_ae {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    {μ : Measure α} (a b c : Lp V 2 μ)
    (h : ∀ᵐ x ∂μ, (a : α → V) x = (b : α → V) x + (c : α → V) x) :
    a = b + c :=
  Lp.ext <| by
    filter_upwards [h, Lp.coeFn_add b c] with x hx ha
    rw [hx, ha, Pi.add_apply]

private lemma hodgeDirac_localize_pd_ae {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {K : ℝ} (hK : 0 ≤ K) (hψK : ∀ x, |ψ x| ≤ K) (hgK : ∀ x, ‖∇ ψ x‖ ≤ K)
    (hts : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (F : ExteriorFormH1 Ω) (G : ExteriorFormH1 (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
    (hG : ∀ s : Finset (Fin n), G s = TauCeti.W1p.localizeL (le_top : Ω ≤ ⊤) ψ hψ hK
      (fun x _ ↦ hψK x) (fun x _ ↦ hgK x) (by simpa using hts) (F s))
    (i : Fin n) (s : Finset (Fin n)) :
    ∀ᵐ x ∂volume,
      (TauCeti.PDE.w1pPartialDerivL (Ω := ⊤) i (G s) : EuclideanSpace ℝ (Fin n) → ℝ) x =
        (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (fun y ↦
          ψ y * (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (F s) :
              EuclideanSpace ℝ (Fin n) → ℝ) y +
            (∇ ψ y) i * exteriorFormH1ToFun F y s) x := by
  have htop := TauCeti.PDE.w1pPartialDerivL_apply_ae (Ω := ⊤) i (G s)
  have hgloc := TauCeti.W1p.gradient_localizeL_ae (le_top : Ω ≤ ⊤) hψ hK
    (fun x _ ↦ hψK x) (fun x _ ↦ hgK x) (by simpa using hts) (F s)
  simp only [Opens.coe_top, Measure.restrict_univ] at htop hgloc
  have hOm := (ae_restrict_iff' Ω.isOpen.measurableSet).mp
    (TauCeti.PDE.w1pPartialDerivL_apply_ae (Ω := Ω) i (F s))
  filter_upwards [htop, hgloc, hOm] with x hx1 hx2 hx3
  rw [hx1, hG s, hx2]
  by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · rw [Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxΩ, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, ← hx3 hxΩ, exteriorFormH1ToFun_apply,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_comm (TauCeti.W1p.value _ x)]
  · rw [Set.indicator_of_notMem hxΩ, Set.indicator_of_notMem hxΩ, inner_zero_left]

private lemma hodgeDirac_localize_deriv_ae {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {K : ℝ} (hK : 0 ≤ K) (hψK : ∀ x, |ψ x| ≤ K) (hgK : ∀ x, ‖∇ ψ x‖ ≤ K)
    (hts : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (F : ExteriorFormH1 Ω) (G : ExteriorFormH1 (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
    (hG : ∀ s : Finset (Fin n), G s = TauCeti.W1p.localizeL (le_top : Ω ≤ ⊤) ψ hψ hK
      (fun x _ ↦ hψK x) (fun x _ ↦ hgK x) (by simpa using hts) (F s))
    (t : Finset (Fin n)) :
    ∀ᵐ x ∂volume,
      (exteriorDerivFormL G t : EuclideanSpace ℝ (Fin n) → ℝ) x =
        (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (fun y ↦
          ψ y * (exteriorDerivFormL F t : EuclideanSpace ℝ (Fin n) → ℝ) y +
            ∑ i : Fin n, (∇ ψ y) i * wedgeBasisCLM i (exteriorFormH1ToFun F y) t) x := by
  have hsG := Lp.coeFn_fun_finsetSum t fun i ↦
    (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ) •
      TauCeti.PDE.w1pPartialDerivL (Ω := ⊤) i (G (t.erase i))
  have hmG (i : Fin n) := Lp.coeFn_smul (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ)
    (TauCeti.PDE.w1pPartialDerivL (Ω := ⊤) i (G (t.erase i)))
  simp only [Opens.coe_top, Measure.restrict_univ] at hsG hmG
  have hsF := (ae_restrict_iff' Ω.isOpen.measurableSet).mp (Lp.coeFn_fun_finsetSum t fun i ↦
    (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ) •
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (F (t.erase i)))
  have hmF (i : Fin n) := (ae_restrict_iff' Ω.isOpen.measurableSet).mp
    (Lp.coeFn_smul (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ)
      (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (F (t.erase i))))
  filter_upwards [hsG, Filter.eventually_all.mpr hmG, hsF, Filter.eventually_all.mpr hmF,
    Filter.eventually_all.mpr fun i ↦
      hodgeDirac_localize_pd_ae hψ hK hψK hgK hts F G hG i (t.erase i)] with
    x h1 h2 h3 h4 h5
  rw [exteriorDerivFormL_apply, h1]
  by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · rw [Set.indicator_of_mem hxΩ, exteriorDerivFormL_apply, h3 hxΩ, Finset.mul_sum]
    have hsym : (∑ i : Fin n, (∇ ψ x) i * wedgeBasisCLM i (exteriorFormH1ToFun F x) t) =
        ∑ i ∈ t, (TauCeti.ExteriorAlgebra.basisEraseSign i t : ℝ) *
          ((∇ ψ x) i * exteriorFormH1ToFun F x (t.erase i)) := by
      simp_rw [wedgeBasisCLM_apply, mul_ite, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_congr (by ext i; simp) fun i _ ↦ by ring
    rw [hsym, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h2 i, h4 i hxΩ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h5 i,
      Set.indicator_of_mem hxΩ]
    ring
  · rw [Set.indicator_of_notMem hxΩ]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [h2 i, Pi.smul_apply, smul_eq_mul, h5 i, Set.indicator_of_notMem hxΩ, mul_zero]

private lemma hodgeDirac_localize_codiff_ae {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {K : ℝ} (hK : 0 ≤ K) (hψK : ∀ x, |ψ x| ≤ K) (hgK : ∀ x, ‖∇ ψ x‖ ≤ K)
    (hts : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (F : ExteriorFormH1 Ω) (G : ExteriorFormH1 (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
    (hG : ∀ s : Finset (Fin n), G s = TauCeti.W1p.localizeL (le_top : Ω ≤ ⊤) ψ hψ hK
      (fun x _ ↦ hψK x) (fun x _ ↦ hgK x) (by simpa using hts) (F s))
    (s : Finset (Fin n)) :
    ∀ᵐ x ∂volume,
      (codifferentialFormL G s : EuclideanSpace ℝ (Fin n) → ℝ) x =
        (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (fun y ↦
          ψ y * (codifferentialFormL F s : EuclideanSpace ℝ (Fin n) → ℝ) y +
            ∑ i : Fin n, (∇ ψ y) i * contractBasisCLM i (exteriorFormH1ToFun F y) s) x := by
  let idx := Finset.univ.filter (fun i : Fin n ↦ i ∉ s)
  have hsG := Lp.coeFn_fun_finsetSum idx fun i ↦
    (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ) •
      TauCeti.PDE.w1pPartialDerivL (Ω := ⊤) i (G (insert i s))
  have hmG (i : Fin n) := Lp.coeFn_smul (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ)
    (TauCeti.PDE.w1pPartialDerivL (Ω := ⊤) i (G (insert i s)))
  simp only [Opens.coe_top, Measure.restrict_univ] at hsG hmG
  have hsF := (ae_restrict_iff' Ω.isOpen.measurableSet).mp (Lp.coeFn_fun_finsetSum idx fun i ↦
    (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ) •
      TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (F (insert i s)))
  have hmF (i : Fin n) := (ae_restrict_iff' Ω.isOpen.measurableSet).mp
    (Lp.coeFn_smul (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ)
      (TauCeti.PDE.w1pPartialDerivL (Ω := Ω) i (F (insert i s))))
  filter_upwards [hsG, Filter.eventually_all.mpr hmG, hsF, Filter.eventually_all.mpr hmF,
    Filter.eventually_all.mpr fun i ↦
      hodgeDirac_localize_pd_ae hψ hK hψK hgK hts F G hG i (insert i s)] with
    x h1 h2 h3 h4 h5
  rw [codifferentialFormL_apply, h1]
  by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · rw [Set.indicator_of_mem hxΩ, codifferentialFormL_apply, h3 hxΩ, Finset.mul_sum]
    have hsym : (∑ i : Fin n, (∇ ψ x) i * contractBasisCLM i (exteriorFormH1ToFun F x) s) =
        ∑ i ∈ idx, (TauCeti.ExteriorAlgebra.basisEraseSign i s : ℝ) *
          ((∇ ψ x) i * exteriorFormH1ToFun F x (insert i s)) := by
      simp_rw [contractBasisCLM_apply, mul_ite, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsym, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h2 i, h4 i hxΩ, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, h5 i,
      Set.indicator_of_mem hxΩ]
    ring
  · rw [Set.indicator_of_notMem hxΩ]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [h2 i, Pi.smul_apply, smul_eq_mul, h5 i, Set.indicator_of_notMem hxΩ, mul_zero]

private lemma diracPlusSymbol_apply_comp {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n))
    (α : ExteriorFormFiber n) (s : Finset (Fin n)) :
    diracPlusSymbol n ξ α s =
      ∑ i : Fin n, ξ i * (wedgeBasisCLM i α s + contractBasisCLM i α s) := by
  rw [diracPlusSymbol_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]

private lemma diracMinusSymbol_apply_comp {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n))
    (α : ExteriorFormFiber n) (s : Finset (Fin n)) :
    diracMinusSymbol n ξ α s =
      ∑ i : Fin n, ξ i * (wedgeBasisCLM i α s - contractBasisCLM i α s) := by
  rw [diracMinusSymbol_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]

private lemma hodgeDirac_localize_plus_comp_ae {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {K : ℝ} (hK : 0 ≤ K) (hψK : ∀ x, |ψ x| ≤ K) (hgK : ∀ x, ‖∇ ψ x‖ ≤ K)
    (hts : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (F : ExteriorFormH1 Ω) (G : ExteriorFormH1 (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
    (hG : ∀ s : Finset (Fin n), G s = TauCeti.W1p.localizeL (le_top : Ω ≤ ⊤) ψ hψ hK
      (fun x _ ↦ hψK x) (fun x _ ↦ hgK x) (by simpa using hts) (F s))
    (s : Finset (Fin n)) :
    ∀ᵐ x ∂volume,
      (hodgeDiracPlusL G s : EuclideanSpace ℝ (Fin n) → ℝ) x =
        (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (fun y ↦
          ψ y * (hodgeDiracPlusL F s : EuclideanSpace ℝ (Fin n) → ℝ) y +
            diracPlusSymbol n (∇ ψ y) (exteriorFormH1ToFun F y) s) x := by
  have hpG := Lp.coeFn_add (exteriorDerivFormL G s) (codifferentialFormL G s)
  simp only [Opens.coe_top, Measure.restrict_univ] at hpG
  have hpF := (ae_restrict_iff' Ω.isOpen.measurableSet).mp
    (Lp.coeFn_add (exteriorDerivFormL F s) (codifferentialFormL F s))
  have hplG := hodgeDiracPlusL_comp_apply_fun G s
  have hplF := hodgeDiracPlusL_comp_apply_fun F s
  filter_upwards [hpG, hpF,
    hodgeDirac_localize_deriv_ae hψ hK hψK hgK hts F G hG s,
    hodgeDirac_localize_codiff_ae hψ hK hψK hgK hts F G hG s] with
    x h1 h3 hdx hdelx
  have hL1 : (hodgeDiracPlusL G s : EuclideanSpace ℝ (Fin n) → ℝ) x =
      (exteriorDerivFormL G s : EuclideanSpace ℝ (Fin n) → ℝ) x +
        (codifferentialFormL G s : EuclideanSpace ℝ (Fin n) → ℝ) x := by
    have h0 := hplG x
    simp only [Opens.coe_top] at h0
    exact h0.trans (by simpa only [Pi.add_apply] using h1)
  rw [hL1, hdx, hdelx]
  by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · have hR1 : (hodgeDiracPlusL F s : EuclideanSpace ℝ (Fin n) → ℝ) x =
        (exteriorDerivFormL F s : EuclideanSpace ℝ (Fin n) → ℝ) x +
          (codifferentialFormL F s : EuclideanSpace ℝ (Fin n) → ℝ) x :=
      (hplF x).trans (by simpa only [Pi.add_apply] using h3 hxΩ)
    simp only [Set.indicator_of_mem hxΩ]
    conv_rhs =>
      rw [hR1, diracPlusSymbol_apply_comp (∇ ψ x) (exteriorFormH1ToFun F x) s]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  · simp only [Set.indicator_of_notMem hxΩ, add_zero]

private lemma hodgeDirac_localize_minus_comp_ae {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {K : ℝ} (hK : 0 ≤ K) (hψK : ∀ x, |ψ x| ≤ K) (hgK : ∀ x, ‖∇ ψ x‖ ≤ K)
    (hts : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (F : ExteriorFormH1 Ω) (G : ExteriorFormH1 (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
    (hG : ∀ s : Finset (Fin n), G s = TauCeti.W1p.localizeL (le_top : Ω ≤ ⊤) ψ hψ hK
      (fun x _ ↦ hψK x) (fun x _ ↦ hgK x) (by simpa using hts) (F s))
    (s : Finset (Fin n)) :
    ∀ᵐ x ∂volume,
      (hodgeDiracMinusL G s : EuclideanSpace ℝ (Fin n) → ℝ) x =
        (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator (fun y ↦
          ψ y * (hodgeDiracMinusL F s : EuclideanSpace ℝ (Fin n) → ℝ) y +
            diracMinusSymbol n (∇ ψ y) (exteriorFormH1ToFun F y) s) x := by
  have hmG := Lp.coeFn_sub (exteriorDerivFormL G s) (codifferentialFormL G s)
  simp only [Opens.coe_top, Measure.restrict_univ] at hmG
  have hmF := (ae_restrict_iff' Ω.isOpen.measurableSet).mp
    (Lp.coeFn_sub (exteriorDerivFormL F s) (codifferentialFormL F s))
  have hmiG := hodgeDiracMinusL_comp_apply_fun G s
  have hmiF := hodgeDiracMinusL_comp_apply_fun F s
  filter_upwards [hmG, hmF,
    hodgeDirac_localize_deriv_ae hψ hK hψK hgK hts F G hG s,
    hodgeDirac_localize_codiff_ae hψ hK hψK hgK hts F G hG s] with
    x h2 h4 hdx hdelx
  have hL2 : (hodgeDiracMinusL G s : EuclideanSpace ℝ (Fin n) → ℝ) x =
      (exteriorDerivFormL G s : EuclideanSpace ℝ (Fin n) → ℝ) x -
        (codifferentialFormL G s : EuclideanSpace ℝ (Fin n) → ℝ) x := by
    have h0 := hmiG x
    simp only [Opens.coe_top] at h0
    exact h0.trans (by simpa only [Pi.sub_apply] using h2)
  rw [hL2, hdx, hdelx]
  by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
  · have hR2 : (hodgeDiracMinusL F s : EuclideanSpace ℝ (Fin n) → ℝ) x =
        (exteriorDerivFormL F s : EuclideanSpace ℝ (Fin n) → ℝ) x -
          (codifferentialFormL F s : EuclideanSpace ℝ (Fin n) → ℝ) x :=
      (hmiF x).trans (by simpa only [Pi.sub_apply] using h4 hxΩ)
    simp only [Set.indicator_of_mem hxΩ]
    conv_rhs =>
      rw [hR2, diracMinusSymbol_apply_comp (∇ ψ x) (exteriorFormH1ToFun F x) s]
    simp only [mul_sub, Finset.sum_sub_distrib]
    ring
  · simp only [Set.indicator_of_notMem hxΩ, sub_zero]

private lemma hodgeDirac_localize_ae {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {K : ℝ} (hK : 0 ≤ K) (hψK : ∀ x, |ψ x| ≤ K) (hgK : ∀ x, ‖∇ ψ x‖ ≤ K)
    (hts : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (F : ExteriorFormH1 Ω) (G : ExteriorFormH1 (⊤ : Opens (EuclideanSpace ℝ (Fin n))))
    (hG : ∀ s : Finset (Fin n), G s = TauCeti.W1p.localizeL (le_top : Ω ≤ ⊤) ψ hψ hK
      (fun x _ ↦ hψK x) (fun x _ ↦ hgK x) (by simpa using hts) (F s)) :
    ∀ᵐ x ∂volume,
      exteriorFormL2ToFun (hodgeDiracPlusL G) x = (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun y ↦ ψ y • exteriorFormL2ToFun (hodgeDiracPlusL F) y +
          diracPlusSymbol n (∇ ψ y) (exteriorFormH1ToFun F y)) x ∧
      exteriorFormL2ToFun (hodgeDiracMinusL G) x = (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun y ↦ ψ y • exteriorFormL2ToFun (hodgeDiracMinusL F) y +
          diracMinusSymbol n (∇ ψ y) (exteriorFormH1ToFun F y)) x := by
  have hp := Filter.eventually_all.mpr
    (hodgeDirac_localize_plus_comp_ae hψ hK hψK hgK hts F G hG)
  have hm := Filter.eventually_all.mpr
    (hodgeDirac_localize_minus_comp_ae hψ hK hψK hgK hts F G hG)
  filter_upwards [hp, hm] with x hxp hxm
  constructor <;> ext s <;> rw [exteriorFormL2ToFun_apply]
  · rw [hxp s]
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [Set.indicator_of_mem hxΩ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        exteriorFormL2ToFun_apply]
    · simp only [Set.indicator_of_notMem hxΩ, PiLp.zero_apply]
  · rw [hxm s]
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [Set.indicator_of_mem hxΩ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        exteriorFormL2ToFun_apply]
    · simp only [Set.indicator_of_notMem hxΩ, PiLp.zero_apply]

private lemma caccioppoli_gMinus_le_aux {n : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)}
    {M₀ : ℝ} (hM0 : 0 ≤ M₀)
    (hMae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖M x‖ ≤ M₀)
    {F : ExteriorFormH1 Ω} (hF : IsDiracBeltramiSol Ω M F) {ψ : EuclideanSpace ℝ (Fin n) → ℝ}
    (gPlus gMinus : Lp (ExteriorFormFiber n) 2 volume)
    (hgPlus : (gPlus : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) =ᵐ[volume]
      (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun y ↦ ψ y • exteriorFormL2ToFun (hodgeDiracPlusL F) y))
    (hgMinus : (gMinus : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n) =ᵐ[volume]
      (Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun y ↦ ψ y • exteriorFormL2ToFun (hodgeDiracMinusL F) y)) :
    ‖gMinus‖ ≤ M₀ * ‖gPlus‖ := by
  have hM_ae := (ae_restrict_iff' Ω.isOpen.measurableSet).mp hMae
  have hF_ae := (ae_restrict_iff' Ω.isOpen.measurableSet).mp (isDiracBeltramiSol_iff.mp hF)
  have hle : ‖gMinus‖ ≤ ‖M₀ • gPlus‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [hgMinus, hgPlus, Lp.coeFn_smul M₀ gPlus, hM_ae, hF_ae] with
      x h1 h2 hs hxM hxF
    rw [h1, hs, Pi.smul_apply, h2, norm_smul, Real.norm_of_nonneg hM0]
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · rw [Set.indicator_of_mem hxΩ, Set.indicator_of_mem hxΩ, hxF hxΩ, norm_smul, norm_smul]
      calc |ψ x| * ‖M x (exteriorFormL2ToFun (hodgeDiracPlusL F) x)‖
          ≤ |ψ x| * (‖M x‖ * ‖exteriorFormL2ToFun (hodgeDiracPlusL F) x‖) :=
            mul_le_mul_of_nonneg_left ((M x).le_opNorm _) (abs_nonneg _)
        _ ≤ |ψ x| * (M₀ * ‖exteriorFormL2ToFun (hodgeDiracPlusL F) x‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hxM hxΩ) (norm_nonneg _)) (abs_nonneg _)
        _ = M₀ * (|ψ x| * ‖exteriorFormL2ToFun (hodgeDiracPlusL F) x‖) := by ring
    · simp only [Set.indicator_of_notMem hxΩ, norm_zero, mul_zero, le_rfl]
  simpa only [norm_smul, Real.norm_of_nonneg hM0] using hle

private lemma caccioppoli_norm_algebra_aux {M₀ ndPlusG ngPlus nsPlus ngradG npsiGradF ngradPsiF : ℝ}
    (hM0 : 0 ≤ M₀) (hM1 : M₀ < 1)
    (hs0 : 0 ≤ nsPlus) (hnn : 0 ≤ npsiGradF)
    (h1 : ngPlus ≤ 2 / (1 - M₀) * nsPlus)
    (h2 : ndPlusG ≤ ngPlus + nsPlus)
    (h3 : npsiGradF ≤ ngradG + ngradPsiF)
    (h4 : ngradG = ndPlusG)
    (h5 : ngradPsiF = nsPlus) :
    npsiGradF ^ 2 ≤ (4 / (1 - M₀)) ^ 2 * nsPlus ^ 2 := by
  have h1M : 0 < 1 - M₀ := sub_pos.mpr hM1
  have h2le : (2 : ℝ) ≤ 2 / (1 - M₀) := by rw [le_div_iff₀ h1M]; nlinarith
  have hstep : npsiGradF ≤ (4 / (1 - M₀)) * nsPlus := calc
    npsiGradF ≤ ngradG + ngradPsiF := h3
    _ = ndPlusG + nsPlus := by rw [h4, h5]
    _ ≤ ngPlus + 2 * nsPlus := by linarith
    _ ≤ 2 / (1 - M₀) * nsPlus + 2 / (1 - M₀) * nsPlus :=
        add_le_add h1 (mul_le_mul_of_nonneg_right h2le hs0)
    _ = (4 / (1 - M₀)) * nsPlus := by ring
  calc npsiGradF ^ 2 ≤ ((4 / (1 - M₀)) * nsPlus) ^ 2 := pow_le_pow_left₀ hnn hstep 2
    _ = (4 / (1 - M₀)) ^ 2 * nsPlus ^ 2 := by ring

/-- **Unconditional interior Caccioppoli inequality for global Dirac--Beltrami solutions**:
if `F ∈ H¹(Ω; ⋀(ℝⁿ))` solves `𝓓⁻ F = M 𝓓⁺ F` with `‖M‖_{L^∞(Ω)} ≤ M₀ < 1`, then for every
smooth compactly supported cutoff `ψ ∈ C_c^∞(Ω)`,
`∑ s, ∫_Ω ψ² ‖∇ F_s‖² ≤ (4 / (1 - M₀))² ∫_Ω ‖∇ψ‖² ‖F‖²`. -/
theorem caccioppoli_cutoff_of_isDiracBeltramiSol
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)}
    {M₀ : ℝ} (hM : IsUniformlyEllipticBeltramiCoeff Ω M M₀)
    {F : ExteriorFormH1 Ω} (hF : IsDiracBeltramiSol Ω M F)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ)
    (hts : tsupport ψ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∑ s : Finset (Fin n), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ψ x ^ 2 * ‖TauCeti.W1p.gradient (F s) x‖ ^ 2 ≤
      (4 / (1 - M₀)) ^ 2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ ψ x‖ ^ 2 * ‖exteriorFormH1ToFun F x‖ ^ 2 := by
  obtain ⟨K, hK, hψK, hgK⟩ := ContDiff.exists_abs_le_and_norm_gradient_le (hψ.of_le (by simp)) hcpt
  let G : ExteriorFormH1 (⊤ : Opens (EuclideanSpace ℝ (Fin n))) :=
    WithLp.toLp 2 (fun s ↦ TauCeti.W1p.localizeL (le_top : Ω ≤ ⊤) ψ hψ hK
      (fun x _ ↦ hψK x) (fun x _ ↦ hgK x) (by simpa using hts) (F s))
  have hG : ∀ s : Finset (Fin n), G s = TauCeti.W1p.localizeL (le_top : Ω ≤ ⊤) ψ hψ hK
      (fun x _ ↦ hψK x) (fun x _ ↦ hgK x) (by simpa using hts) (F s) := fun _ ↦ rfl
  have hloc := hodgeDirac_localize_ae hψ hK hψK hgK hts F G hG
  have hdPlus_mem : MemLp (exteriorFormL2ToFun (hodgeDiracPlusL G)) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      memLp_exteriorFormL2ToFun (hodgeDiracPlusL G)
  have hdMinus_mem : MemLp (exteriorFormL2ToFun (hodgeDiracMinusL G)) 2 volume := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      memLp_exteriorFormL2ToFun (hodgeDiracMinusL G)
  have hgPlus_mem := memLp_indicator_smul_exteriorFormL2ToFun hψ.continuous hψK (hodgeDiracPlusL F)
  have hgMinus_mem :=
    memLp_indicator_smul_exteriorFormL2ToFun hψ.continuous hψK (hodgeDiracMinusL F)
  have hsPlus_mem := memLp_indicator_diracSymbol hψ hgK (diracPlusSymbol n) F
  have hsMinus_mem := memLp_indicator_diracSymbol hψ hgK (diracMinusSymbol n) F
  let dPlusG := hdPlus_mem.toLp (exteriorFormL2ToFun (hodgeDiracPlusL G))
  let dMinusG := hdMinus_mem.toLp (exteriorFormL2ToFun (hodgeDiracMinusL G))
  let gPlus := hgPlus_mem.toLp _
  let gMinus := hgMinus_mem.toLp _
  let sPlus := hsPlus_mem.toLp _
  let sMinus := hsMinus_mem.toLp _
  have hdPlusG_eq : dPlusG = gPlus + sPlus := by
    refine lp_eq_add_of_ae dPlusG gPlus sPlus ?_
    filter_upwards [hdPlus_mem.coeFn_toLp, hgPlus_mem.coeFn_toLp, hsPlus_mem.coeFn_toLp,
      hloc] with x h1 h2 h3 hl
    rw [h1, h2, h3, hl.1]
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [Set.indicator_of_mem hxΩ]
    · simp only [Set.indicator_of_notMem hxΩ, add_zero]
  have hdMinusG_eq : dMinusG = gMinus + sMinus := by
    refine lp_eq_add_of_ae dMinusG gMinus sMinus ?_
    filter_upwards [hdMinus_mem.coeFn_toLp, hgMinus_mem.coeFn_toLp, hsMinus_mem.coeFn_toLp,
      hloc] with x h1 h2 h3 hl
    rw [h1, h2, h3, hl.2]
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [Set.indicator_of_mem hxΩ]
    · simp only [Set.indicator_of_notMem hxΩ, add_zero]
  have hdPlus_norm : ‖dPlusG‖ = ‖hodgeDiracPlusL G‖ :=
    norm_toLp_exteriorFormL2ToFun (hodgeDiracPlusL G) hdPlus_mem
  have hdMinus_norm : ‖dMinusG‖ = ‖hodgeDiracMinusL G‖ :=
    norm_toLp_exteriorFormL2ToFun (hodgeDiracMinusL G) hdMinus_mem
  have hd_eq : ‖dPlusG‖ = ‖dMinusG‖ := by
    refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;>
      rw [hdPlus_norm, hdMinus_norm, norm_hodgeDiracPlusL_top_sq, norm_hodgeDiracMinusL_top_sq]
  have hsPlus_sq : ‖sPlus‖ ^ 2 = ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
      ‖∇ ψ x‖ ^ 2 * ‖exteriorFormH1ToFun F x‖ ^ 2 := by
    rw [MeasureTheory.MemLp.norm_toLp_sq hsPlus_mem, ← integral_indicator Ω.isOpen.measurableSet]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [Set.indicator_of_mem hxΩ, norm_diracPlusSymbol, mul_pow]
    · simp only [Set.indicator_of_notMem hxΩ, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
  have hsMinus_norm : ‖sMinus‖ = ‖sPlus‖ := by
    have hsMinus_sq : ‖sMinus‖ ^ 2 = ‖sPlus‖ ^ 2 := by
      rw [hsPlus_sq, MeasureTheory.MemLp.norm_toLp_sq hsMinus_mem,
        ← integral_indicator Ω.isOpen.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
      · simp only [Set.indicator_of_mem hxΩ, norm_diracMinusSymbol, mul_pow]
      · simp only [Set.indicator_of_notMem hxΩ, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
    exact le_antisymm (le_of_sq_le_sq hsMinus_sq.le (norm_nonneg _))
      (le_of_sq_le_sq hsMinus_sq.ge (norm_nonneg _))
  rw [isUniformlyEllipticBeltramiCoeff_iff] at hM
  have hgMinus_le : ‖gMinus‖ ≤ M₀ * ‖gPlus‖ :=
    caccioppoli_gMinus_le_aux hM.1 hM.2.2 hF gPlus gMinus
      hgPlus_mem.coeFn_toLp hgMinus_mem.coeFn_toLp
  have hgPlus_le : ‖gPlus‖ ≤ 2 / (1 - M₀) * ‖sPlus‖ := by
    have htri1 : ‖gPlus‖ ≤ ‖dPlusG‖ + ‖sPlus‖ := by
      rw [show gPlus = dPlusG - sPlus from eq_sub_of_add_eq hdPlusG_eq.symm]
      exact norm_sub_le _ _
    have htri2 : ‖dMinusG‖ ≤ ‖gMinus‖ + ‖sMinus‖ := by
      rw [hdMinusG_eq]; exact norm_add_le _ _
    have h1M : 0 < 1 - M₀ := sub_pos.mpr hM.2.1
    have hmul : (1 - M₀) * ‖gPlus‖ ≤ 2 * ‖sPlus‖ := by
      linarith [htri1, htri2, hd_eq, hsMinus_norm, hgMinus_le]
    calc ‖gPlus‖ = ((1 - M₀) * ‖gPlus‖) / (1 - M₀) := by field_simp [h1M.ne']
      _ ≤ (2 * ‖sPlus‖) / (1 - M₀) := div_le_div_of_nonneg_right hmul h1M.le
      _ = 2 / (1 - M₀) * ‖sPlus‖ := by ring
  have hmem1 (s : Finset (Fin n)) :
      MemLp ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun y ↦ ψ y • TauCeti.W1p.gradient (F s) y)) 2
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n)))) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      memLp_indicator_smul_gradient hψ.continuous hψK (F s)
  have hmem2 (s : Finset (Fin n)) :
      MemLp ((Ω : Set (EuclideanSpace ℝ (Fin n))).indicator
        (fun y ↦ TauCeti.W1p.value (F s) y • ∇ ψ y)) 2
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n)))) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      memLp_indicator_value_smul_gradient hψ hgK (F s)
  let gradG : PiLp 2 (fun _ : Finset (Fin n) ↦
      Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))))) :=
    WithLp.toLp 2 (fun s ↦ TauCeti.W1p.gradient (G s))
  let psiGradF : PiLp 2 (fun _ : Finset (Fin n) ↦
      Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))))) :=
    WithLp.toLp 2 (fun s ↦ (hmem1 s).toLp _)
  let gradPsiF : PiLp 2 (fun _ : Finset (Fin n) ↦
      Lp (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))))) :=
    WithLp.toLp 2 (fun s ↦ (hmem2 s).toLp _)
  have hgradG_eq : gradG = psiGradF + gradPsiF := PiLp.ext fun s ↦ by
    refine lp_eq_add_of_ae (gradG s) (psiGradF s) (gradPsiF s) ?_
    have hloc_s := TauCeti.W1p.gradient_localizeL_ae (le_top : Ω ≤ ⊤) hψ hK
      (fun x _ ↦ hψK x) (fun x _ ↦ hgK x) (by simpa using hts) (F s)
    filter_upwards [hloc_s, (hmem1 s).coeFn_toLp, (hmem2 s).coeFn_toLp] with x hx h1 h2
    change (TauCeti.W1p.gradient (G s) : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n)) x = _
    rw [hG s, hx, h1, h2]
    by_cases hxΩ : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))
    · simp only [Set.indicator_of_mem hxΩ]
    · simp only [Set.indicator_of_notMem hxΩ, add_zero]
  have hgradG_norm : ‖gradG‖ = ‖dPlusG‖ := by
    refine le_antisymm ?_ ?_ <;> refine le_of_sq_le_sq ?_ (norm_nonneg _) <;>
      rw [PiLp.norm_sq_eq_of_L2, hdPlus_norm, norm_hodgeDiracPlusL_top_sq]
  have hgradPsiF_norm : ‖gradPsiF‖ = ‖sPlus‖ := by
    have hsq : ‖gradPsiF‖ ^ 2 = ‖sPlus‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hterm (s : Finset (Fin n)) : ‖gradPsiF s‖ ^ 2 =
          ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖∇ ψ x‖ ^ 2 * TauCeti.W1p.value (F s) x ^ 2 := by
        change ‖(hmem2 s).toLp _‖ ^ 2 = _
        rw [norm_toLp_indicator_sq (hmem2 s)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
      have hint (s : Finset (Fin n)) :
          Integrable (fun x ↦ ‖∇ ψ x‖ ^ 2 * TauCeti.W1p.value (F s) x ^ 2)
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
        have hv : Integrable (fun x ↦ TauCeti.W1p.value (F s) x ^ 2)
            (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
          simpa only [Real.norm_eq_abs, sq_abs] using
            (Lp.memLp (TauCeti.W1p.value (F s))).norm.integrable_sq
        refine (hv.const_mul (K ^ 2)).mono' ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
        · have hcont : Continuous (fun y ↦ ‖∇ ψ y‖ ^ 2) :=
            ((hψ.gradient_right (m := 1) (by simp)).continuous.norm).pow 2
          exact hcont.aestronglyMeasurable.mul hv.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hgK x) 2)
            (sq_nonneg _)
      simp_rw [hterm]
      rw [← integral_finsetSum Finset.univ fun s _ ↦ hint s, hsPlus_sq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← Finset.mul_sum]
      rw [PiLp.norm_sq_eq_of_L2 (x := exteriorFormH1ToFun F x)]
      congr 1
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [exteriorFormH1ToFun_apply, Real.norm_eq_abs, sq_abs]
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  have hpsiGradF_sq : ‖psiGradF‖ ^ 2 = ∑ s : Finset (Fin n),
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        ψ x ^ 2 * ‖TauCeti.W1p.gradient (F s) x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    change ‖(hmem1 s).toLp _‖ ^ 2 = _
    rw [norm_toLp_indicator_sq (hmem1 s)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have htri_grad : ‖psiGradF‖ ≤ ‖gradG‖ + ‖gradPsiF‖ := by
    rw [show psiGradF = gradG - gradPsiF from eq_sub_of_add_eq hgradG_eq.symm]
    exact norm_sub_le _ _
  have h2_dPlus : ‖dPlusG‖ ≤ ‖gPlus‖ + ‖sPlus‖ := by
    rw [hdPlusG_eq]; exact norm_add_le _ _
  rw [← hpsiGradF_sq, ← hsPlus_sq]
  exact caccioppoli_norm_algebra_aux hM.1 hM.2.1 (norm_nonneg _) (norm_nonneg _)
    hgPlus_le h2_dPlus htri_grad hgradG_norm hgradPsiF_norm

/-- **Unconditional interior Caccioppoli inequality for local Dirac--Beltrami solutions**:
if `F ∈ H¹_loc(Ω; ⋀(ℝⁿ))` solves `𝓓⁻ F = M 𝓓⁺ F` locally on `Ω` with `‖M‖_{L^∞(Ω)} ≤ M₀ < 1`,
and `F_V ∈ H¹(V; ⋀(ℝⁿ))` represents `F` on a relatively compact open subset `V ⋐ Ω`, then for
every smooth compactly supported cutoff `ψ ∈ C_c^∞(V)`,
`∑ s, ∫_V ψ² ‖∇ (F_V)_s‖² ≤ (4 / (1 - M₀))² ∫_V ‖∇ψ‖² ‖F‖²`. -/
theorem caccioppoli_cutoff_of_isDiracBeltramiSolLoc
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)}
    {M₀ : ℝ} (hM : IsUniformlyEllipticBeltramiCoeff Ω M M₀)
    {F : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n}
    (hF : IsDiracBeltramiSolLoc Ω M F)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcpt : HasCompactSupport ψ)
    {V : Opens (EuclideanSpace ℝ (Fin n))}
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hψV : tsupport ψ ⊆ (V : Set (EuclideanSpace ℝ (Fin n))))
    (F_V : ExteriorFormH1 V)
    (hFV : ∀ s : Finset (Fin n),
      (TauCeti.W1p.value (F_V s) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑V]
        fun x ↦ F x s) :
    ∑ s : Finset (Fin n), ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
        ψ x ^ 2 * ‖TauCeti.W1p.gradient (F_V s) x‖ ^ 2 ≤
      (4 / (1 - M₀)) ^ 2 * ∫ x in (V : Set (EuclideanSpace ℝ (Fin n))),
        ‖∇ ψ x‖ ^ 2 * ‖F x‖ ^ 2 := by
  have hVle : V ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)
  have hFV_sol : IsDiracBeltramiSol V M F_V :=
    (isDiracBeltramiSolLoc_iff.mp hF).2 V hVΩ hVc F_V hFV
  have hc := caccioppoli_cutoff_of_isDiracBeltramiSol (hM.mono hVle) hFV_sol hψ hcpt hψV
  have hae : (fun x ↦ ‖∇ ψ x‖ ^ 2 * ‖exteriorFormH1ToFun F_V x‖ ^ 2) =ᵐ[volume.restrict ↑V]
      fun x ↦ ‖∇ ψ x‖ ^ 2 * ‖F x‖ ^ 2 := by
    filter_upwards [Filter.eventually_all.mpr hFV] with x hx
    have hFx : exteriorFormH1ToFun F_V x = F x := by
      ext s; rw [exteriorFormH1ToFun_apply, hx s]
    rw [hFx]
  exact hc.trans_eq (congrArg _ (integral_congr_ae hae))

/-- **Interior `H¹` estimate in terms of the `L²` norm for global Dirac--Beltrami solutions**:
for every relatively compact open subset `U ⋐ Ω`, there exists `C > 0` (independent of `F`) such
that every global `H¹(Ω; ⋀(ℝⁿ))` Dirac--Beltrami solution `F` satisfies
`‖F|_U‖_{H¹(U)} ≤ C ‖F‖_{L²(Ω)}`. -/
theorem norm_exteriorFormH1_le_of_isDiracBeltramiSol
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)}
    {M₀ : ℝ} (hM : IsUniformlyEllipticBeltramiCoeff Ω M M₀)
    {U : Opens (EuclideanSpace ℝ (Fin n))}
    (hUc : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))))
    (hUΩ : closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C > 0, ∀ F : ExteriorFormH1 Ω, IsDiracBeltramiSol Ω M F →
      ‖restrictExteriorFormH1L (subset_closure.trans hUΩ) F‖ ≤
        C * ‖exteriorFormH1ValueL F‖ := by
  obtain ⟨ψ, K, hψ, _, hψ_one, hcpt, hts, hK0, hψK, hgradK⟩ :=
    hUc.exists_contDiff_cutoff_with_bounds Ω.isOpen hUΩ
  refine ⟨Real.sqrt (1 + ((4 / (1 - M₀)) * K) ^ 2),
    Real.sqrt_pos.mpr (by positivity), fun F hF ↦ ?_⟩
  let hUle : U ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hUΩ)
  let FU := restrictExteriorFormH1L hUle F
  have hval_le (s : Finset (Fin n)) :
      ‖TauCeti.W1p.value (FU s)‖ ^ 2 ≤ ‖TauCeti.W1p.value (F s)‖ ^ 2 := by
    have hval_int : Integrable (fun x ↦ TauCeti.W1p.value (F s) x ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
      (Lp.memLp (TauCeti.W1p.value (F s))).integrable_sq
    rw [← TauCeti.W1p.integral_value_sq_eq_norm_value_sq (FU s),
      ← TauCeti.W1p.integral_value_sq_eq_norm_value_sq (F s)]
    have hcongr : ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value (FU s) x ^ 2 =
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))), TauCeti.W1p.value (F s) x ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [TauCeti.W1p.value_restrictL_ae hUle (F s)] with x hx
      rw [restrictExteriorFormH1L_apply, hx]
    rw [hcongr]
    exact setIntegral_mono_set hval_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall (subset_closure.trans hUΩ))
  have hgrad_le (s : Finset (Fin n)) :
      ‖TauCeti.W1p.gradient (FU s)‖ ^ 2 ≤
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ψ x ^ 2 * ‖TauCeti.W1p.gradient (F s) x‖ ^ 2 := by
    have hgrad_int_U : ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
          ‖TauCeti.W1p.gradient (FU s) x‖ ^ 2 =
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
          ψ x ^ 2 * ‖TauCeti.W1p.gradient (F s) x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem U.isOpen.measurableSet,
        TauCeti.W1p.gradient_restrictL_ae hUle (F s)] with x hxU hgx
      have hx1 : ψ x = 1 := interior_subset (hψ_one (subset_closure hxU))
      rw [restrictExteriorFormH1L_apply, hgx, hx1, one_pow, one_mul]
    have hψgrad_int : Integrable (fun x ↦ ψ x ^ 2 * ‖TauCeti.W1p.gradient (F s) x‖ ^ 2)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
      have hng := (Lp.memLp (TauCeti.W1p.gradient (F s))).norm.integrable_sq
      refine (hng.const_mul (K ^ 2)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · exact (hψ.continuous.pow 2).aestronglyMeasurable.mul hng.aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hsq : ψ x ^ 2 ≤ K ^ 2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hψK x) 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq (FU s), hgrad_int_U]
    exact setIntegral_mono_set hψgrad_int (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall (subset_closure.trans hUΩ))
  have hval_sum : ∑ s : Finset (Fin n), ‖TauCeti.W1p.value (FU s)‖ ^ 2 ≤
      ‖exteriorFormH1ValueL F‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun s _ ↦ by
      rw [exteriorFormH1ValueL_apply]; exact hval_le s
  have hF_int : Integrable (fun x ↦ ‖exteriorFormH1ToFun F x‖ ^ 2)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
    (memLp_exteriorFormH1ToFun F).norm.integrable_sq
  have hF_norm_sq : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖exteriorFormH1ToFun F x‖ ^ 2 =
      ‖exteriorFormH1ValueL F‖ ^ 2 := by
    rw [norm_exteriorFormL2_sq]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    have hfx : exteriorFormH1ToFun F x = exteriorFormL2ToFun (exteriorFormH1ValueL F) x := by
      ext s; rw [exteriorFormH1ToFun_apply, exteriorFormL2ToFun_apply, exteriorFormH1ValueL_apply]
    dsimp only; rw [hfx]
  have hgrad_sum : ∑ s : Finset (Fin n), ‖TauCeti.W1p.gradient (FU s)‖ ^ 2 ≤
      ((4 / (1 - M₀)) * K) ^ 2 * ‖exteriorFormH1ValueL F‖ ^ 2 := by
    calc ∑ s : Finset (Fin n), ‖TauCeti.W1p.gradient (FU s)‖ ^ 2
        ≤ ∑ s : Finset (Fin n), ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ψ x ^ 2 * ‖TauCeti.W1p.gradient (F s) x‖ ^ 2 :=
          Finset.sum_le_sum fun s _ ↦ hgrad_le s
      _ ≤ (4 / (1 - M₀)) ^ 2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ‖∇ ψ x‖ ^ 2 * ‖exteriorFormH1ToFun F x‖ ^ 2 :=
          caccioppoli_cutoff_of_isDiracBeltramiSol hM hF hψ hcpt hts
      _ ≤ (4 / (1 - M₀)) ^ 2 * ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            K ^ 2 * ‖exteriorFormH1ToFun F x‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono ?_ (hF_int.const_mul (K ^ 2)) fun x ↦ ?_) (sq_nonneg _)
          · refine (hF_int.const_mul (K ^ 2)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
            · have hcont : Continuous (fun y ↦ ‖∇ ψ y‖ ^ 2) :=
                ((hψ.gradient_right (m := 1) (by simp)).continuous.norm).pow 2
              exact hcont.aestronglyMeasurable.mul hF_int.aestronglyMeasurable
            · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) (hgradK x) 2) (sq_nonneg _)
          · exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hgradK x) 2) (sq_nonneg _)
      _ = ((4 / (1 - M₀)) * K) ^ 2 * ‖exteriorFormH1ValueL F‖ ^ 2 := by
          rw [integral_const_mul, hF_norm_sq]; ring
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq]
  rw [Finset.sum_add_distrib, mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith

/-- **Interior `H¹` estimate in terms of the `L²` norm for local Dirac--Beltrami solutions**:
given nested relatively compact open sets `U ⋐ V ⋐ Ω`, there exists `C > 0` (independent of `F`)
such that any `H¹(U; ⋀(ℝⁿ))` and `H¹(V; ⋀(ℝⁿ))` representatives `F_U`, `F_V` of a local
Dirac--Beltrami solution `F` satisfy `‖F_U‖_{H¹(U)} ≤ C ‖F_V‖_{L²(V)}`. -/
theorem norm_exteriorFormH1_le_of_isDiracBeltramiSolLoc
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {M : EuclideanSpace ℝ (Fin n) → (ExteriorFormFiber n →L[ℝ] ExteriorFormFiber n)}
    {M₀ : ℝ} (hM : IsUniformlyEllipticBeltramiCoeff Ω M M₀)
    {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (hUV : closure (U : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (V : Set (EuclideanSpace ℝ (Fin n))))
    (hVc : IsCompact (closure (V : Set (EuclideanSpace ℝ (Fin n)))))
    (hVΩ : closure (V : Set (EuclideanSpace ℝ (Fin n))) ⊆
      (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ C > 0, ∀ {F : EuclideanSpace ℝ (Fin n) → ExteriorFormFiber n},
      IsDiracBeltramiSolLoc Ω M F →
      ∀ F_U : ExteriorFormH1 U,
        (∀ s : Finset (Fin n),
          (TauCeti.W1p.value (F_U s) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑U]
            fun x ↦ F x s) →
      ∀ F_V : ExteriorFormH1 V,
        (∀ s : Finset (Fin n),
          (TauCeti.W1p.value (F_V s) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict ↑V]
            fun x ↦ F x s) →
        ‖F_U‖ ≤ C * ‖exteriorFormH1ValueL F_V‖ := by
  have hUc : IsCompact (closure (U : Set (EuclideanSpace ℝ (Fin n)))) :=
    hVc.of_isClosed_subset isClosed_closure (hUV.trans subset_closure)
  have hVle : V ≤ Ω := SetLike.coe_subset_coe.mp (subset_closure.trans hVΩ)
  have hUle : U ≤ V := SetLike.coe_subset_coe.mp (subset_closure.trans hUV)
  obtain ⟨C, hCpos, hC⟩ := norm_exteriorFormH1_le_of_isDiracBeltramiSol (hM.mono hVle) hUc hUV
  refine ⟨C, hCpos, fun {F} hF F_U hFU F_V hFV ↦ ?_⟩
  have hFV_sol : IsDiracBeltramiSol V M F_V :=
    (isDiracBeltramiSolLoc_iff.mp hF).2 V hVΩ hVc F_V hFV
  have hFU_eq : F_U = restrictExteriorFormH1L hUle F_V := by
    refine PiLp.ext fun s ↦ TauCeti.W1p.ext_value (Lp.ext ?_)
    have hm := ae_mono (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hUle))
    refine (hFU s).trans (((hFV s).filter_mono hm).symm.trans ?_)
    rw [restrictExteriorFormH1L_apply]
    exact (TauCeti.W1p.value_restrictL_ae hUle (F_V s)).symm
  rw [hFU_eq]
  exact hC F_V hFV_sol

end CaccioppoliAndInteriorH1

end EllipticPDE
end
