/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.EllipticOperator

import PaperLib.Analysis.PDE.MongeAmpere.Sb.BoundaryChart
import PaperLib.Analysis.PDE.MongeAmpere.Sb.ChartPullback
import PaperLib.Analysis.PDE.MongeAmpere.Sb.Continuation
import PaperLib.Analysis.PDE.MongeAmpere.Sb.HalfSpaceSchauder
import PaperLib.Analysis.PDE.MongeAmpere.Sb.PoissonBoundary
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Interior
import TauCeti.Topology.MetricSpace.Holder

/-!
# Global `C^{2,α}` Schauder theory and Dirichlet solvability for linear elliptic operators

On a bounded uniformly convex `C⁵` domain `Ω ⊆ ℝ^{m+1}` and for `0 < α < 1`, we prove:

1. **Global `C^{2,α}` Schauder a priori estimate** (`exists_global_schauder_bound_zero`,
   `exists_global_schauder_bound`): for any uniform ellipticity and `C^{0,α}` coefficient bounds
   `(lam, Lam, M)`, there is `C > 0` depending only on `(Ω, α, lam, Lam, M)` such that every
   `E : EllipticCoeffs m α Ω` with `lam ≤ E.lam`, `E.Lam ≤ Lam`, `E.M ≤ M` and every
   `u ∈ DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ` satisfy
   `‖u.1‖ ≤ C * ‖nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E u‖`.
2. **Global `C^{2,α}` Dirichlet solvability** (`bijective_nonDivZeroCLM`,
   `existsUnique_nonDivOpCLM_dirichlet`): via Banach's method of continuity from
   `negLaplacianZeroCLM` (`PoissonBoundary.exists_negLaplacianZeroCLM_eq`), every uniformly
   elliptic operator `nonDivZeroCLM E` is bijective, and the inhomogeneous Dirichlet problem
   `L_E u = f` in `Ω`, `u = φ` on `frontier Ω` has a unique solution in `C^{2,α}(closure Ω)`
   obeying continuous-dependence bounds (`norm_sub_le_of_nonDivOpCLM_dirichlet`).

## Architecture

- **Section 1**: Local interior Schauder estimate (`exists_local_interior_schauder`, wrapping
  `Interior.exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv`) and
  local boundary Schauder estimate (`exists_local_boundary_schauder`, wrapping
  `HalfSpaceSchauder.exists_holderOnWith_halfBall` in a `C⁵` `GraphBoundaryChart`).
- **Section 2**: Finite subcover + Lebesgue-number patching (`HolderOnWith.of_dist_lt_of_dist_le`)
  + global interpolation (`exists_c2alpha_interpolation`) + maximum principle
  (`norm_iteratedFDeriv_zero_le_of_nonDivZeroCLM`) → global a priori estimate, method of
  continuity, inhomogeneous Dirichlet existence/uniqueness, and stability.
-/

public section

noncomputable section

open PaperLib.PDE (DomainCkHolderSpace IsUniformlyConvexDomainOfClass
  exists_negLaplacianZeroCLM_eq negLaplacianZeroCLM)
open Filter Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff NNReal RealInnerProductSpace Topology

namespace TauCeti.PDE

private abbrev Euc (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

/-! ## Section 1: Local interior and boundary Schauder estimates -/

section LocalSchauder

/-- Local interior Schauder estimate around any interior point `x₀ ∈ Ω`, uniform over all
`E : EllipticCoeffs m α Ω` with `lam ≤ E.lam`, `E.Lam ≤ Lam`, `E.M ≤ M`. -/
private theorem exists_local_interior_schauder {m : ℕ} {Ω : Set (Euc m)}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam : ℝ} (hlam : 0 < lam) (M : ℝ≥0) {x₀ : Euc m} (hx₀ : x₀ ∈ Ω) :
    ∃ r > 0, ∃ C : ℝ≥0,
      ∀ (E : EllipticCoeffs m α Ω), lam ≤ E.lam → E.Lam ≤ Lam → E.M ≤ M →
        ∀ u : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ,
          HolderOnWith
            (C * (‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E u‖₊ + c2Norm u)) α
            (u2Fun u) (ball x₀ r ∩ closure Ω) := by
  obtain ⟨r_open, hr_open, hball_sub⟩ := Metric.isOpen_iff.1 hΩ.isOpen x₀ hx₀
  obtain ⟨C₀, hC₀, hInt⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_of_sum_smul_fderiv_fderiv
      (n := m) hα hα1
  let Lam' : ℝ := max Lam lam
  have hLam'_pos : 0 < Lam' := lt_of_lt_of_le hlam (le_max_right _ _)
  let A : ℝ := 2 * (C₀ * (Lam' / lam) ^ (1 + ((m : ℝ) + 1) / 4 + (α : ℝ) / 2)) *
    ((m : ℝ) + 1) ^ 2 * ((1 + (2 : ℝ) ^ (α : ℝ)) * M)
  have hA_nn : 0 ≤ A := by positivity
  have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.2 hα
  let R : ℝ := min (r_open / 2) ((lam / (A + 1)) ^ (1 / (α : ℝ)))
  have hR_pos : 0 < R := lt_min (half_pos hr_open) (Real.rpow_pos_of_pos (by positivity) _)
  have hR_lt : R < r_open := (min_le_left _ _).trans_lt (half_lt_self hr_open)
  have hR_sub : closedBall x₀ R ⊆ Ω := (closedBall_subset_ball hR_lt).trans hball_sub
  have hsmall : 2 * (C₀ * (Lam' / lam) ^ (1 + ((m : ℝ) + 1) / 4 + (α : ℝ) / 2)) *
      ((m : ℝ) + 1) ^ 2 * ((1 + (2 : ℝ) ^ (α : ℝ)) * M * R ^ (α : ℝ)) ≤ lam := by
    have hRα : R ^ (α : ℝ) ≤ lam / (A + 1) := by
      have hle : R ≤ (lam / (A + 1)) ^ (1 / (α : ℝ)) := min_le_right _ _
      calc R ^ (α : ℝ)
          ≤ ((lam / (A + 1)) ^ (1 / (α : ℝ))) ^ (α : ℝ) :=
            Real.rpow_le_rpow hR_pos.le hle hα_pos.le
        _ = (lam / (A + 1)) ^ ((1 / (α : ℝ)) * (α : ℝ)) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = lam / (A + 1) := by rw [one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    have hrew : 2 * (C₀ * (Lam' / lam) ^ (1 + ((m : ℝ) + 1) / 4 + (α : ℝ) / 2)) *
        ((m : ℝ) + 1) ^ 2 * ((1 + (2 : ℝ) ^ (α : ℝ)) * M * R ^ (α : ℝ)) =
        A * R ^ (α : ℝ) := by
      dsimp only [A]; ring
    rw [hrew]
    calc A * R ^ (α : ℝ)
        ≤ A * (lam / (A + 1)) := mul_le_mul_of_nonneg_left hRα hA_nn
      _ = (A / (A + 1)) * lam := by ring
      _ ≤ 1 * lam := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).2 (by linarith)) hlam.le
      _ = lam := one_mul lam
  obtain ⟨C_int, hC_int⟩ := hInt (lam := lam) (Lam := Lam') (L := M) (M := M) (R := R)
    hlam hsmall (ρ := R / 2) (half_lt_self hR_pos)
  obtain ⟨K_amb, hK_amb⟩ := holderOnWith_principal_sum_ambient (U := ⟨Ω, hΩ.isOpen⟩)
    hΩ.isBounded hΩ.convex hα hα1.le M
  refine ⟨R / 2, half_pos hR_pos, C_int * (K_amb + 1), fun E hElam hELam hEM u ↦ ?_⟩
  have hballR_sub : ball x₀ R ⊆ Ω := ball_subset_closedBall.trans hR_sub
  have hballR_cl : ball x₀ R ⊆ closure Ω := hballR_sub.trans subset_closure
  have hEll : ∀ ξ : Euc m, lam * ‖ξ‖ ^ 2 ≤ (E.a x₀).toQuadraticForm' ξ := fun ξ ↦
    (mul_le_mul_of_nonneg_right hElam (sq_nonneg _)).trans
      (E.elliptic_lower x₀ (subset_closure hx₀) ξ)
  have hEll' : ∀ ξ : Euc m, (E.a x₀).toQuadraticForm' ξ ≤ Lam' * ‖ξ‖ ^ 2 := fun ξ ↦
    (E.elliptic_upper x₀ (subset_closure hx₀) ξ).trans
      (mul_le_mul_of_nonneg_right (hELam.trans (le_max_left _ _)) (sq_nonneg _))
  have haL : ∀ i j, HolderOnWith M α (fun x ↦ E.a x i j) (closedBall x₀ R) := fun i j ↦
    ((E.a_holder i j).mono (hR_sub.trans subset_closure)).mono_const hEM
  have haM : ∀ x ∈ closedBall x₀ R, ∀ i j, |E.a x i j| ≤ M := fun x hx i j ↦
    (E.a_bound x (subset_closure (hR_sub hx)) i j).trans (by exact_mod_cast hEM)
  have hV : HolderOnWith (nnHolderNorm α (u.iteratedFDerivHolder : closure Ω → _)) α
      (iteratedFDeriv ℝ 2 u.toAmbientFun) (ball x₀ R) := by
    rw [← TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two]
    exact holderOnWith_congr ((holderOnWith_u2Fun u).mono hballR_cl) fun x hx ↦
      (u2Fun_eq_fderiv_fderiv u (hballR_sub hx)).symm
  have hK : HolderOnWith
      (K_amb * (‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E u‖₊ + c2Norm u)) α
      (fun x ↦ ∑ i, ∑ j, E.a x i j • fderiv ℝ (fderiv ℝ u.toAmbientFun) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) (ball x₀ R) := by
    refine holderOnWith_congr ((hK_amb E hEM u).mono hballR_cl) fun x hx ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← u2Fun_eq_fderiv_fderiv u (hballR_sub hx)]
  have hres := hC_int hEll hEll' haL haM
    (u.contDiffOn.mono hballR_sub)
    (fun x hx ↦ abs_toAmbientFun_le_c2Norm u (hballR_cl hx))
    (fun x hx ↦ by
      rw [← u1Fun_eq_fderiv u (hballR_sub hx)]
      exact norm_u1Fun_le_c2Norm u (hballR_cl hx))
    (fun x hx ↦ by
      rw [← (TauCeti.continuousMultilinearCurryFin2 ℝ (Euc m) ℝ).norm_map,
        TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two,
        ← u2Fun_eq_fderiv_fderiv u (hballR_sub hx)]
      exact norm_u2Fun_le_c2Norm u (hballR_cl hx))
    hV hK
  rw [← TauCeti.holderOnWith_fderiv_fderiv_iff_iteratedFDeriv_two] at hres
  have hsub_ρ : ball x₀ (R / 2) ∩ closure Ω ⊆ closedBall x₀ (R / 2) :=
    inter_subset_left.trans ball_subset_closedBall
  have hsub_Ω : ball x₀ (R / 2) ∩ closure Ω ⊆ Ω :=
    inter_subset_left.trans ((ball_subset_ball (half_le_self hR_pos.le)).trans hballR_sub)
  refine (holderOnWith_congr (hres.mono hsub_ρ)
    fun x hx ↦ u2Fun_eq_fderiv_fderiv u (hsub_Ω hx)).mono_const ?_
  let F_u : ℝ≥0 := ‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E u‖₊ + c2Norm u
  calc C_int * (K_amb * F_u + c2Norm u)
      ≤ C_int * (K_amb * F_u + 1 * F_u) := by
        gcongr
        rw [one_mul]
        exact le_add_self
    _ = C_int * (K_amb + 1) * F_u := by ring

/-- Hölder bound for the lower-order chart-pullback sum
`∑ᵢⱼ aΦᵢⱼ(z) v₁(z)(D2(z)(eᵢ, eⱼ))` on `S`. -/
private lemma holderOnWith_lower_order_pullback {m : ℕ} {α : ℝ≥0} {S : Set (Euc m)}
    {aΦ : Euc m → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {v₁ : Euc m → Euc m →L[ℝ] ℝ}
    {D2 : Euc m → Euc m →L[ℝ] Euc m →L[ℝ] Euc m}
    {M Ma Kv1 Mv1 KD2 BD2 : ℝ≥0}
    (ha_hol : ∀ i j, HolderOnWith Ma α (fun z ↦ aΦ z i j) S)
    (ha_bdd : ∀ z ∈ S, ∀ i j, ‖aΦ z i j‖ ≤ M)
    (hv1_hol : HolderOnWith Kv1 α v₁ S)
    (hv1_bdd : ∀ z ∈ S, ‖v₁ z‖ ≤ Mv1)
    (hD2_hol : HolderOnWith KD2 α D2 S)
    (hD2_bdd : ∀ z ∈ S, ‖D2 z‖ ≤ BD2) :
    HolderOnWith
      (((m : ℝ≥0) + 1) ^ 2 *
        (‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖₊ *
          (M * (‖ContinuousLinearMap.id ℝ (Euc m →L[ℝ] ℝ)‖₊ * (Mv1 * KD2 + BD2 * Kv1)) +
            Mv1 * BD2 * Ma))) α
      (fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        aΦ z i j * v₁ z (D2 z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) S := by
  let idCLM := ContinuousLinearMap.id ℝ (Euc m →L[ℝ] ℝ)
  let lsmulR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let C_e : ℝ≥0 :=
    ‖lsmulR‖₊ * (M * (‖idCLM‖₊ * (Mv1 * KD2 + BD2 * Kv1)) + Mv1 * BD2 * Ma)
  have hentry : ∀ i j : Fin (m + 1),
      HolderOnWith C_e α
        (fun z ↦ aΦ z i j * v₁ z (D2 z (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1))) S := fun i j ↦ by
    let ev2 : (Euc m →L[ℝ] Euc m →L[ℝ] Euc m) →L[ℝ] Euc m :=
      (ContinuousLinearMap.apply ℝ (Euc m) (EuclideanSpace.single j 1)).comp
        (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] Euc m) (EuclideanSpace.single i 1))
    have hev2_norm : ‖ev2‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T ↦ ?_
      rw [one_mul]
      have h1 := (T (EuclideanSpace.single i 1)).le_opNorm (EuclideanSpace.single j 1)
      have h2 := T.le_opNorm (EuclideanSpace.single i 1)
      have hi : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
      have hj : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
      rw [hi, mul_one] at h2
      rw [hj, mul_one] at h1
      exact h1.trans h2
    have hD2_ij_hol : HolderOnWith KD2 α
        (fun z ↦ D2 z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) S := by
      have h := ev2.lipschitzWith.holderWith.comp_holderOnWith hD2_hol
      have h' : HolderOnWith (‖ev2‖₊ * KD2) α
          (fun z ↦ D2 z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) S := by
        simpa [Function.comp_def, ev2, NNReal.coe_one, one_mul] using h
      exact h'.mono_const (by simpa using mul_le_mul_of_nonneg_right hev2_norm zero_le)
    have hD2_ij_bdd : ∀ z ∈ S,
        ‖D2 z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤ BD2 := fun z hz ↦ by
      have h1 := ev2.le_opNorm (D2 z)
      have h2 : ‖ev2‖ ≤ 1 := by exact_mod_cast hev2_norm
      calc ‖D2 z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
          = ‖ev2 (D2 z)‖ := rfl
        _ ≤ ‖ev2‖ * ‖D2 z‖ := h1
        _ ≤ 1 * BD2 := mul_le_mul h2 (hD2_bdd z hz) (norm_nonneg _) zero_le_one
        _ = BD2 := one_mul _
    have hv1D2_hol := idCLM.holderOnWith_comp₂ hv1_hol hD2_ij_hol hv1_bdd hD2_ij_bdd
    have hv1D2_bdd : ∀ z ∈ S,
        ‖v₁ z (D2 z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))‖ ≤
          (Mv1 * BD2 : ℝ≥0) := fun z hz ↦ by
      calc ‖v₁ z (D2 z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))‖
          ≤ ‖v₁ z‖ * ‖D2 z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ :=
            (v₁ z).le_opNorm _
        _ ≤ (Mv1 : ℝ) * (BD2 : ℝ) :=
            mul_le_mul (hv1_bdd z hz) (hD2_ij_bdd z hz) (norm_nonneg _) (NNReal.coe_nonneg _)
        _ = ((Mv1 * BD2 : ℝ≥0) : ℝ) := by push_cast; rfl
    have hmul := lsmulR.holderOnWith_comp₂ (ha_hol i j) hv1D2_hol (fun z hz ↦ ha_bdd z hz i j)
      hv1D2_bdd
    exact holderOnWith_congr hmul fun z _ ↦ by simp [idCLM, lsmulR, smul_eq_mul]
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin (m + 1), (∑ j : Fin (m + 1),
          aΦ x i j * v₁ x (D2 x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        ∑ j : Fin (m + 1),
          aΦ y i j * v₁ y (D2 y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))|
      ≤ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          |aΦ x i j * v₁ x (D2 x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
            aΦ y i j * v₁ y (D2 y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (m + 1), ∑ _j : Fin (m + 1), (C_e : ℝ) * dist x y ^ (α : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        simpa only [Real.dist_eq] using (hentry i j).dist_le hx hy
    _ = (((((m : ℝ≥0) + 1) ^ 2 * C_e : ℝ≥0) : ℝ)) * dist x y ^ (α : ℝ) := by
        simp [sq]; ring

/-- Local boundary Schauder estimate around any boundary point `x₀ ∈ frontier Ω`, uniform over all
`E : EllipticCoeffs m α Ω` with `lam ≤ E.lam`, `E.Lam ≤ Lam`, `E.M ≤ M`, for functions vanishing on
`frontier Ω`. -/
private theorem exists_local_boundary_schauder {m : ℕ} {Ω : Set (Euc m)}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam : ℝ} (hlam : 0 < lam) (M : ℝ≥0) {x₀ : Euc m} (hx₀ : x₀ ∈ frontier Ω) :
    ∃ r > 0, ∃ C : ℝ≥0,
      ∀ (E : EllipticCoeffs m α Ω), lam ≤ E.lam → E.Lam ≤ Lam → E.M ≤ M →
        ∀ u : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ,
          HolderOnWith
            (C * (‖nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E u‖₊ + c2Norm u.val)) α
            (u2Fun u.val) (ball x₀ r ∩ closure Ω) := by
  obtain ⟨c⟩ := exists_graphBoundaryChart hΩ (by norm_num) (by simp) hx₀
  let R₀ : ℝ := c.R / 2
  have hR₀_pos : 0 < R₀ := half_pos c.R_pos
  have hR₀_lt : R₀ < c.R := half_lt_self c.R_pos
  have hR₀_sub : closedBall (0 : Euc m) R₀ ⊆ ball (0 : Euc m) c.R :=
    closedBall_subset_ball hR₀_lt
  obtain ⟨L_t, M_t, hMat⟩ := exists_pullbackMatrix_bounds c hα1.le M
  obtain ⟨C₀, hC₀, hHB⟩ := exists_holderOnWith_halfBall (m := m) hα hα1
  let Lam' : ℝ := max Lam lam
  have hLam'_pos : 0 < Lam' := lt_of_lt_of_le hlam (le_max_right _ _)
  let A : ℝ := 2 * (C₀ * (Lam' / lam)) * ((m : ℝ) + 1) ^ 2 * ((1 + (4 : ℝ) ^ (α : ℝ)) * L_t)
  have hA_nn : 0 ≤ A := by positivity
  have hα_pos : (0 : ℝ) < (α : ℝ) := NNReal.coe_pos.2 hα
  let R₁ : ℝ := min R₀ ((lam / (A + 1)) ^ (1 / (α : ℝ)))
  have hR₁_pos : 0 < R₁ := lt_min hR₀_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hR₁_le : R₁ ≤ R₀ := min_le_left _ _
  have hR₁_sub : closedBall (0 : Euc m) R₁ ⊆ ball (0 : Euc m) c.R :=
    (closedBall_subset_closedBall hR₁_le).trans hR₀_sub
  have hsmall : 2 * (C₀ * (Lam' / lam)) * ((m : ℝ) + 1) ^ 2 *
      ((1 + (4 : ℝ) ^ (α : ℝ)) * L_t * R₁ ^ (α : ℝ)) ≤ lam := by
    have hRα : R₁ ^ (α : ℝ) ≤ lam / (A + 1) := by
      have hle : R₁ ≤ (lam / (A + 1)) ^ (1 / (α : ℝ)) := min_le_right _ _
      calc R₁ ^ (α : ℝ)
          ≤ ((lam / (A + 1)) ^ (1 / (α : ℝ))) ^ (α : ℝ) :=
            Real.rpow_le_rpow hR₁_pos.le hle hα_pos.le
        _ = (lam / (A + 1)) ^ ((1 / (α : ℝ)) * (α : ℝ)) :=
            (Real.rpow_mul (by positivity) _ _).symm
        _ = lam / (A + 1) := by rw [one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    have hrew : 2 * (C₀ * (Lam' / lam)) * ((m : ℝ) + 1) ^ 2 *
        ((1 + (4 : ℝ) ^ (α : ℝ)) * L_t * R₁ ^ (α : ℝ)) = A * R₁ ^ (α : ℝ) := by
      dsimp only [A]; ring
    rw [hrew]
    calc A * R₁ ^ (α : ℝ)
        ≤ A * (lam / (A + 1)) := mul_le_mul_of_nonneg_left hRα hA_nn
      _ = (A / (A + 1)) * lam := by ring
      _ ≤ 1 * lam := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).2 (by linarith)) hlam.le
      _ = lam := one_mul lam
  let ρ₁ : ℝ := R₁ / 2
  have hρ₁_pos : 0 < ρ₁ := half_pos hR₁_pos
  have hρ₁_lt : ρ₁ < R₁ := half_lt_self hR₁_pos
  obtain ⟨C_hb, hC_hb⟩ := hHB (lam := lam) (Lam := Lam') (L := L_t) (M := M_t) (R := R₁)
    hlam hsmall (ρ := ρ₁) hρ₁_lt
  -- Extract open ambient ball `ball x₀ r_amb ⊆ c.Φ '' ball 0 ρ₁`.
  have hW_open : IsOpen (c.Φ '' ball (0 : Euc m) ρ₁) :=
    c.isOpen_image_ball (hρ₁_lt.le.trans (hR₁_le.trans hR₀_lt.le))
  have hx₀_W : x₀ ∈ c.Φ '' ball (0 : Euc m) ρ₁ := ⟨0, mem_ball_self hρ₁_pos, c.Φ_zero⟩
  obtain ⟨r_amb, hr_amb_pos, hr_amb_sub⟩ := Metric.isOpen_iff.1 hW_open x₀ hx₀_W
  let r : ℝ := r_amb / 2
  have hr_pos : 0 < r := half_pos hr_amb_pos
  have hcl_r_sub : closedBall x₀ r ⊆ c.Φ '' ball (0 : Euc m) ρ₁ :=
    (closedBall_subset_ball (half_lt_self hr_amb_pos)).trans hr_amb_sub
  have hcl_r_V : closedBall x₀ r ⊆ c.V :=
    hcl_r_sub.trans (c.mapsTo_Φ.mono_left (ball_subset_ball (hρ₁_lt.le.trans
      (hR₁_le.trans hR₀_lt.le)))).image_subset
  -- Chart derivative bounds on `closedBall 0 R₁` and `closedBall x₀ r`.
  have hDΦ_cd : ContDiffOn ℝ 1 (fderiv ℝ c.Φ) (ball (0 : Euc m) c.R) :=
    (c.contDiffOn_Φ.fderiv_of_isOpen isOpen_ball
      (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)).of_le (by norm_num)
  have hD2Φ_cd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ c.Φ)) (ball (0 : Euc m) c.R) :=
    ((c.contDiffOn_Φ.fderiv_of_isOpen isOpen_ball
      (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)).fderiv_of_isOpen isOpen_ball
      (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)).of_le (by norm_num)
  have hD2Ψ_cd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ c.Ψ)) c.V :=
    ((c.contDiffOn_Ψ.fderiv_of_isOpen c.isOpen_V
      (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)).fderiv_of_isOpen c.isOpen_V
      (by norm_num : (3 : WithTop ℕ∞) + 1 ≤ 4)).of_le (by norm_num)
  have hD2ΨΦ_cd :
      ContDiffOn ℝ 1 (fun z ↦ fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z)) (ball (0 : Euc m) c.R) :=
    hD2Ψ_cd.comp (c.contDiffOn_Φ.of_le (by norm_num)) c.mapsTo_Φ
  have hDΨ_cd : ContDiffOn ℝ 1 (fderiv ℝ c.Ψ) c.V :=
    (c.contDiffOn_Ψ.fderiv_of_isOpen c.isOpen_V
      (by norm_num : (4 : WithTop ℕ∞) + 1 ≤ 5)).of_le (by norm_num)
  obtain ⟨BDΦ, KDΦ, hBDΦ, hKDΦ⟩ := exists_bound_and_holder_of_contDiffOn_closedBall isOpen_ball
    hR₁_pos hR₁_sub hα1.le hDΦ_cd
  obtain ⟨BD2Φ, KD2Φ, hBD2Φ, hKD2Φ⟩ := exists_bound_and_holder_of_contDiffOn_closedBall isOpen_ball
    hR₁_pos hR₁_sub hα1.le hD2Φ_cd
  obtain ⟨BD2ΨΦ, KD2ΨΦ, hBD2ΨΦ, hKD2ΨΦ⟩ := exists_bound_and_holder_of_contDiffOn_closedBall
    isOpen_ball hR₁_pos hR₁_sub hα1.le hD2ΨΦ_cd
  obtain ⟨BDΨ, KDΨ, hBDΨ, hKDΨ⟩ := exists_bound_and_holder_of_contDiffOn_closedBall c.isOpen_V
    hr_pos hcl_r_V hα1.le hDΨ_cd
  obtain ⟨BD2Ψ, KD2Ψ, hBD2Ψ, hKD2Ψ⟩ := exists_bound_and_holder_of_contDiffOn_closedBall c.isOpen_V
    hr_pos hcl_r_V hα1.le hD2Ψ_cd
  have hΦ_lip : LipschitzOnWith c.L.toNNReal c.Φ (closedBall (0 : Euc m) R₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have h := (convex_closedBall (0 : Euc m) R₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := c.Φ) (f' := fderiv ℝ c.Φ) (C := (c.L.toNNReal : ℝ))
      (fun z hz ↦ ((c.contDiffOn_Φ.of_le (by norm_num)).differentiableOn one_ne_zero z
        (hR₁_sub hz) |>.differentiableAt (isOpen_ball.mem_nhds (hR₁_sub hz))).hasFDerivAt
        |>.hasFDerivWithinAt)
      (fun z hz ↦ (c.norm_fderiv_Φ_le z (hR₁_sub hz)).trans (Real.le_coe_toNNReal _)) hy hx
    simpa only [dist_eq_norm] using h
  have hΨ_lip : LipschitzOnWith c.L'.toNNReal c.Ψ (closedBall x₀ r) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    have h := (convex_closedBall x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := c.Ψ) (f' := fderiv ℝ c.Ψ) (C := (c.L'.toNNReal : ℝ))
      (fun z hz ↦ ((c.contDiffOn_Ψ.of_le (by norm_num)).differentiableOn one_ne_zero z
        (hcl_r_V hz) |>.differentiableAt (c.isOpen_V.mem_nhds (hcl_r_V hz))).hasFDerivAt
        |>.hasFDerivWithinAt)
      (fun z hz ↦ (c.norm_fderiv_Ψ_le z (hcl_r_V hz)).trans (Real.le_coe_toNNReal _)) hy hx
    simpa only [dist_eq_norm] using h
  obtain ⟨K_amb, hK_amb⟩ := holderOnWith_principal_sum_ambient (U := ⟨Ω, hΩ.isOpen⟩)
    hΩ.isBounded hΩ.convex hα hα1.le M
  let compB := ContinuousLinearMap.compL ℝ (Euc m) (Euc m) ℝ
  let idCLM := ContinuousLinearMap.id ℝ (Euc m →L[ℝ] ℝ)
  let lsmulR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let D_Ω : ℝ≥0 := (Metric.diam (closure Ω)).toNNReal ^ ((1 : ℝ) - α)
  let L_Φα : ℝ≥0 := c.L.toNNReal ^ (α : ℝ)
  let L_Ψα : ℝ≥0 := c.L'.toNNReal ^ (α : ℝ)
  let C_v1_M : ℝ≥0 := BDΦ
  let C_v1_K : ℝ≥0 := ‖compB‖₊ * (KDΦ + BDΦ * (D_Ω * L_Φα))
  let C_N : ℝ≥0 := 1 + BDΦ + BD2Φ + BDΦ ^ 2
  let C_low_entry : ℝ≥0 := ‖lsmulR‖₊ *
    (M * (‖idCLM‖₊ * (C_v1_M * KD2ΨΦ + BD2ΨΦ * C_v1_K)) + (C_v1_M * BD2ΨΦ) * (M * L_Φα))
  let C_low : ℝ≥0 := ((m + 1 : ℝ≥0) ^ 2) * C_low_entry
  let C_K : ℝ≥0 := K_amb * L_Φα + C_low
  let C_v2_K : ℝ≥0 := C_hb * (C_K + C_N)
  let C_pb : ℝ≥0 := pullbackHessHolderConst m KDΨ BDΨ KD2Ψ BD2Ψ
  refine ⟨r, hr_pos, C_pb * (C_v2_K * L_Ψα + C_v1_K * L_Ψα + C_N + C_v1_M),
    fun E hElam hELam hEM u ↦ ?_⟩
  let S₁ : Set (Euc m) := ball (0 : Euc m) R₁ ∩ {z | 0 ≤ z 0}
  let S₁_cl : Set (Euc m) := closedBall (0 : Euc m) R₁ ∩ {z | 0 ≤ z 0}
  let S₁_pos : Set (Euc m) := ball (0 : Euc m) R₁ ∩ {z | 0 < z 0}
  let Sρ : Set (Euc m) := closedBall (0 : Euc m) ρ₁ ∩ {z | 0 ≤ z 0}
  have hS₁_sub_R : ∀ z ∈ S₁_cl, z ∈ ball (0 : Euc m) c.R := fun z hz ↦ hR₁_sub hz.1
  have hmaps_S₁ : MapsTo c.Φ S₁_cl (closure Ω) := fun z hz ↦
    (c.mem_closure_iff (hS₁_sub_R z hz)).2 hz.2
  have hmaps_pos : MapsTo c.Φ S₁_pos Ω := fun z hz ↦
    (c.mem_Ω_iff z (hR₁_sub (ball_subset_closedBall hz.1))).2 hz.2
  -- Define flat-coordinate functions `v, v₁, v₂`.
  let v : Euc m → ℝ := fun z ↦ u.val.toAmbientFun (c.Φ z)
  let v₁ : Euc m → Euc m →L[ℝ] ℝ := fun z ↦ (u1Fun u.val (c.Φ z)).comp (fderiv ℝ c.Φ z)
  let v₂ : Euc m → Euc m →L[ℝ] Euc m →L[ℝ] ℝ := fun z ↦
    pullbackHess m (u1Fun u.val (c.Φ z)) (u2Fun u.val (c.Φ z))
      (fderiv ℝ c.Φ z) (fderiv ℝ (fderiv ℝ c.Φ) z)
  -- Regularity, boundary vanishing, and derivative identities of `v, v₁, v₂`.
  have hv_c2 : ContDiffOn ℝ 2 v S₁_pos :=
    u.val.contDiffOn.comp ((c.contDiffOn_Φ.of_le (by norm_num)).mono
      (inter_subset_left.trans (ball_subset_closedBall.trans hR₁_sub))) hmaps_pos
  have hΦ_cont_S₁ : ContinuousOn c.Φ S₁ :=
    c.contDiffOn_Φ.continuousOn.mono
      (inter_subset_left.trans (ball_subset_closedBall.trans hR₁_sub))
  have hmaps_S₁_open : MapsTo c.Φ S₁ (closure Ω) :=
    hmaps_S₁.mono_left (inter_subset_inter_left _ ball_subset_closedBall)
  have hv_cont : ContinuousOn v S₁ := u.val.continuousOn_closure.comp hΦ_cont_S₁ hmaps_S₁_open
  have hu1Φ_cont : ContinuousOn (fun z ↦ u1Fun u.val (c.Φ z)) S₁ :=
    (continuousOn_u1Fun u.val).comp hΦ_cont_S₁ hmaps_S₁_open
  have hu2Φ_cont : ContinuousOn (fun z ↦ u2Fun u.val (c.Φ z)) S₁ :=
    (continuousOn_u2Fun u.val).comp hΦ_cont_S₁ hmaps_S₁_open
  have hDΦ_cont_S₁ : ContinuousOn (fderiv ℝ c.Φ) S₁ :=
    hDΦ_cd.continuousOn.mono (inter_subset_left.trans (ball_subset_closedBall.trans hR₁_sub))
  have hD2Φ_cont_S₁ : ContinuousOn (fderiv ℝ (fderiv ℝ c.Φ)) S₁ :=
    hD2Φ_cd.continuousOn.mono (inter_subset_left.trans (ball_subset_closedBall.trans hR₁_sub))
  have hv₁_cont : ContinuousOn v₁ S₁ := hu1Φ_cont.clm_comp hDΦ_cont_S₁
  have hv₂_cont : ContinuousOn v₂ S₁ :=
    continuousOn_pullbackHess hu1Φ_cont hu2Φ_cont hDΦ_cont_S₁ hD2Φ_cont_S₁
  have hS₁_pos_open : IsOpen S₁_pos :=
    isOpen_ball.inter
      (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (m + 1))).continuous)
  have hv₁_eq : ∀ z ∈ ball (0 : Euc m) R₁, 0 < z 0 → fderiv ℝ v z = v₁ z := fun z hz hpos ↦ by
    have hz_pos : z ∈ S₁_pos := ⟨hz, hpos⟩
    have hgd := ((u.val.contDiffOn.of_le (by norm_num)).differentiableOn one_ne_zero (c.Φ z)
      (hmaps_pos hz_pos)).differentiableAt (hΩ.isOpen.mem_nhds (hmaps_pos hz_pos))
    have hFd := ((c.contDiffOn_Φ.of_le (by norm_num)).differentiableOn one_ne_zero z
      (hR₁_sub (ball_subset_closedBall hz))).differentiableAt
      (isOpen_ball.mem_nhds (hR₁_sub (ball_subset_closedBall hz)))
    change fderiv ℝ (u.val.toAmbientFun ∘ c.Φ) z = v₁ z
    rw [(hgd.hasFDerivAt.comp z hFd.hasFDerivAt).fderiv, ← u1Fun_eq_fderiv u.val (hmaps_pos hz_pos)]
  have hv₂_eq : ∀ z ∈ ball (0 : Euc m) R₁, 0 < z 0 → fderiv ℝ (fderiv ℝ v) z = v₂ z :=
    fun z hz hpos ↦ by
      have hz_pos : z ∈ S₁_pos := ⟨hz, hpos⟩
      have h := fderiv_fderiv_comp_eq_pullbackHess hS₁_pos_open hΩ.isOpen u.val.contDiffOn
        ((c.contDiffOn_Φ.of_le (by norm_num)).mono
          (inter_subset_left.trans (ball_subset_closedBall.trans hR₁_sub)))
        hmaps_pos hz_pos
      change fderiv ℝ (fderiv ℝ (u.val.toAmbientFun ∘ c.Φ)) z = v₂ z
      rw [h, ← u1Fun_eq_fderiv u.val (hmaps_pos hz_pos),
        ← u2Fun_eq_fderiv_fderiv u.val (hmaps_pos hz_pos)]
  have hv_zero : ∀ z ∈ ball (0 : Euc m) R₁, z 0 = 0 → v z = 0 := fun z hz h0 ↦ by
    have hzR : z ∈ ball (0 : Euc m) c.R := hR₁_sub (ball_subset_closedBall hz)
    have hcl : c.Φ z ∈ closure Ω := (c.mem_closure_iff hzR).2 h0.ge
    have hnot : c.Φ z ∉ Ω := by
      intro hmem
      exact h0.symm.not_lt ((c.mem_Ω_iff z hzR).1 hmem)
    have hfr : c.Φ z ∈ frontier Ω := ⟨hcl, by rwa [hΩ.isOpen.interior_eq]⟩
    have hu0 := (DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff.1 u.property) (c.Φ z) hfr
    dsimp only [v]
    rw [u.val.toAmbientFun_of_mem hcl, DomainCkHolderSpace.toFun_eq_coe, hu0]
  -- `C²` bounds for `v, v₁, v₂` on `S₁` (using `C_N * c2Norm u.1`).
  have hv_bdd : ∀ z ∈ S₁, |v z| ≤ (C_N * c2Norm u.val : ℝ≥0) := fun z hz ↦ by
    have h := abs_toAmbientFun_le_c2Norm u.val (hmaps_S₁ ⟨ball_subset_closedBall hz.1, hz.2⟩)
    have h1 : (1 : ℝ≥0) ≤ C_N := by simp [C_N, add_assoc]
    exact h.trans (by
      simpa using mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 h1) (c2Norm u.val).coe_nonneg)
  have hv₁_bdd_sharp : ∀ z ∈ S₁_cl, ‖v₁ z‖ ≤ (C_v1_M * c2Norm u.val : ℝ≥0) := fun z hz ↦ by
    have h := (u1Fun u.val (c.Φ z)).opNorm_comp_le (fderiv ℝ c.Φ z)
    have h1 := norm_u1Fun_le_c2Norm u.val (hmaps_S₁ hz)
    have h2 := hBDΦ z hz.1
    push_cast [C_v1_M]
    calc ‖(u1Fun u.val (c.Φ z)).comp (fderiv ℝ c.Φ z)‖
        ≤ ‖u1Fun u.val (c.Φ z)‖ * ‖fderiv ℝ c.Φ z‖ := h
      _ ≤ (c2Norm u.val : ℝ) * (BDΦ : ℝ) :=
          mul_le_mul h1 h2 (norm_nonneg _) (c2Norm u.val).coe_nonneg
      _ = (BDΦ : ℝ) * (c2Norm u.val : ℝ) := mul_comm _ _
  have hv₁_bdd : ∀ z ∈ S₁, ‖v₁ z‖ ≤ (C_N * c2Norm u.val : ℝ≥0) := fun z hz ↦ by
    have h := hv₁_bdd_sharp z ⟨ball_subset_closedBall hz.1, hz.2⟩
    have hle : C_v1_M ≤ C_N := by
      dsimp only [C_v1_M, C_N]
      calc BDΦ ≤ 1 + BDΦ := le_add_self
        _ ≤ 1 + BDΦ + BD2Φ + BDΦ ^ 2 := by simp [add_assoc]
    exact h.trans (by exact_mod_cast mul_le_mul_of_nonneg_right hle zero_le)
  have hv₂_bdd_cl : ∀ z ∈ S₁_cl, ‖v₂ z‖ ≤ (C_N * c2Norm u.val : ℝ≥0) := fun z hz ↦ by
    have h := norm_pullbackHess_le (u1Fun u.val (c.Φ z)) (u2Fun u.val (c.Φ z))
      (fderiv ℝ c.Φ z) (fderiv ℝ (fderiv ℝ c.Φ) z)
    have h1 := norm_u1Fun_le_c2Norm u.val (hmaps_S₁ hz)
    have h2 := norm_u2Fun_le_c2Norm u.val (hmaps_S₁ hz)
    have h3 := hBDΦ z hz.1
    have h4 := hBD2Φ z hz.1
    have hsq : ‖fderiv ℝ c.Φ z‖ ^ 2 ≤ (BDΦ : ℝ) ^ 2 := by
      nlinarith [norm_nonneg (fderiv ℝ c.Φ z)]
    have hmul1 : ‖u1Fun u.val (c.Φ z)‖ * ‖fderiv ℝ (fderiv ℝ c.Φ) z‖ ≤ (c2Norm u.val : ℝ) * BD2Φ :=
      mul_le_mul h1 h4 (norm_nonneg _) (c2Norm u.val).coe_nonneg
    have hmul2 : ‖u2Fun u.val (c.Φ z)‖ * ‖fderiv ℝ c.Φ z‖ ^ 2 ≤
        (c2Norm u.val : ℝ) * (BDΦ : ℝ) ^ 2 :=
      mul_le_mul h2 hsq (sq_nonneg _) (c2Norm u.val).coe_nonneg
    push_cast [C_N]
    nlinarith [(c2Norm u.val).coe_nonneg, BDΦ.coe_nonneg]
  have hv₂_bdd : ∀ z ∈ S₁, ‖v₂ z‖ ≤ (C_N * c2Norm u.val : ℝ≥0) := fun z hz ↦
    hv₂_bdd_cl z ⟨ball_subset_closedBall hz.1, hz.2⟩
  -- `HolderOnWith` for `v₁` on `S₁_cl` and a priori qualitative `HolderOnWith` for `v₂`.
  have hu1Φ_hol : HolderOnWith (c2Norm u.val * D_Ω * L_Φα) α (fun z ↦ u1Fun u.val
      (c.Φ z)) S₁_cl := by
    have hu1_hol := holderOnWith_of_lipschitzOnWith_bounded hΩ.isBounded.closure hα1.le
      (lipschitzOnWith_u1Fun_c2Norm hΩ.convex u.val)
    have h := hu1_hol.comp ((hΦ_lip.mono inter_subset_left).holderOnWith) hmaps_S₁
    simpa [Function.comp_def, NNReal.coe_one, mul_one, D_Ω, L_Φα] using h
  have hv₁_hol_cl : HolderOnWith (C_v1_K * c2Norm u.val) α v₁ S₁_cl := by
    have h := compB.holderOnWith_comp₂ hu1Φ_hol (hKDΦ.mono inter_subset_left)
      (fun z hz ↦ norm_u1Fun_le_c2Norm u.val (hmaps_S₁ hz))
      (fun z hz ↦ hBDΦ z hz.1)
    refine h.mono_const (le_of_eq ?_)
    dsimp only [C_v1_K, compB]
    ring
  have hu2Φ_hol : HolderOnWith
      (nnHolderNorm α (u.val.iteratedFDerivHolder : closure Ω → _) * L_Φα) α
      (fun z ↦ u2Fun u.val (c.Φ z)) S₁_cl := by
    have h := (holderOnWith_u2Fun u.val).comp
      ((hΦ_lip.mono inter_subset_left).holderOnWith) hmaps_S₁
    simpa [Function.comp_def, NNReal.coe_one, mul_one, L_Φα] using h
  have hv₂_hol_V := holderOnWith_pullbackHess hu1Φ_hol
    (fun z hz ↦ norm_u1Fun_le_c2Norm u.val (hmaps_S₁ hz))
    hu2Φ_hol (fun z hz ↦ norm_u2Fun_le_c2Norm u.val (hmaps_S₁ hz))
    (hKDΦ.mono inter_subset_left) (fun z hz ↦ hBDΦ z hz.1)
    (hKD2Φ.mono inter_subset_left) (fun z hz ↦ hBD2Φ z hz.1)
  -- Pullback PDE identity on `S₁` via chain rule on `S₁_pos` + density extension.
  have hPDE_eq : EqOn
      (fun z ↦ ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
        pullbackMatrix E.a c.Φ c.Ψ z p q •
          v₂ z (EuclideanSpace.single p 1) (EuclideanSpace.single q 1))
      (fun z ↦
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a (c.Φ z) i j • u2Fun u.val (c.Φ z)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a (c.Φ z) i j * v₁ z (fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) S₁ := by
    have hLHS_cont : ContinuousOn
        (fun z ↦ ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
          pullbackMatrix E.a c.Φ c.Ψ z p q •
            v₂ z (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) S₁ := by
      refine continuousOn_finsetSum _ fun p _ ↦ continuousOn_finsetSum _ fun q _ ↦ ?_
      have hmat_c : ContinuousOn (fun z ↦ pullbackMatrix E.a c.Φ c.Ψ z p q) S₁ :=
        (((hMat E hEM).1 p q).continuousOn hα).mono
          (inter_subset_inter_left _
            (ball_subset_closedBall.trans (closedBall_subset_closedBall hR₁_le)))
      have hv₂_pq : ContinuousOn
          (fun z ↦ v₂ z (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) S₁ :=
        ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q 1)).continuous.comp
          (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] ℝ)
            (EuclideanSpace.single p 1)).continuous).comp_continuousOn hv₂_cont
      exact hmat_c.smul hv₂_pq
    have hRHS_cont : ContinuousOn
        (fun z ↦
          (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            E.a (c.Φ z) i j • u2Fun u.val (c.Φ z)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) -
          ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            E.a (c.Φ z) i j * v₁ z (fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) S₁ := by
      have h1 : ContinuousOn (fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a (c.Φ z) i j • u2Fun u.val (c.Φ z)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) S₁ := by
        refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
        have ha_c : ContinuousOn (fun z ↦ E.a (c.Φ z) i j) S₁ :=
          (E.continuousOn_a hα i j).comp hΦ_cont_S₁ hmaps_S₁_open
        have hu2_ij : ContinuousOn
            (fun z ↦ u2Fun u.val (c.Φ z)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) S₁ :=
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
            (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] ℝ)
              (EuclideanSpace.single i 1)).continuous).comp_continuousOn hu2Φ_cont
        exact ha_c.smul hu2_ij
      have h2 : ContinuousOn (fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a (c.Φ z) i j * v₁ z (fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) S₁ := by
        refine continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
        have ha_c : ContinuousOn (fun z ↦ E.a (c.Φ z) i j) S₁ :=
          (E.continuousOn_a hα i j).comp hΦ_cont_S₁ hmaps_S₁_open
        have hD2_ij : ContinuousOn
            (fun z ↦ fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) S₁ :=
          ((ContinuousLinearMap.apply ℝ (Euc m) (EuclideanSpace.single j 1)).continuous.comp
            (ContinuousLinearMap.apply ℝ (Euc m →L[ℝ] Euc m)
              (EuclideanSpace.single i 1)).continuous).comp_continuousOn
            (hD2ΨΦ_cd.continuousOn.mono
              (inter_subset_left.trans (ball_subset_closedBall.trans hR₁_sub)))
        have hev_c : ContinuousOn (fun z ↦ v₁ z (fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) S₁ :=
          (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc m) (F := ℝ)).continuous.comp_continuousOn
            (hv₁_cont.prodMk hD2_ij)
        exact ha_c.mul hev_c
      exact h1.sub h2
    refine eqOn_halfBall_of_eqOn_pos hLHS_cont hRHS_cont fun z hz ↦ ?_
    have hz_ball : z ∈ ball (0 : Euc m) R₁ := hz.1
    have hz_R : z ∈ ball (0 : Euc m) c.R := hR₁_sub (ball_subset_closedBall hz_ball)
    have hV₁_open : IsOpen (c.Φ '' ball (0 : Euc m) R₁ ∩ Ω) :=
      (c.isOpen_image_ball (hR₁_le.trans hR₀_lt.le)).inter hΩ.isOpen
    have hx_mem : c.Φ z ∈ c.Φ '' ball (0 : Euc m) R₁ ∩ Ω :=
      ⟨⟨z, hz_ball, rfl⟩, hmaps_pos hz⟩
    have hΨ_maps : MapsTo c.Ψ (c.Φ '' ball (0 : Euc m) R₁ ∩ Ω) S₁_pos := by
      rintro x ⟨⟨w, hw, rfl⟩, hxΩ⟩
      have hwR : w ∈ ball (0 : Euc m) c.R := hR₁_sub (ball_subset_closedBall hw)
      rw [c.leftInvOn hwR]
      exact ⟨hw, (c.mem_Ω_iff w hwR).1 hxΩ⟩
    have huvΨ : EqOn u.val.toAmbientFun (v ∘ c.Ψ) (c.Φ '' ball (0 : Euc m) R₁ ∩ Ω) := by
      rintro x ⟨⟨w, hw, rfl⟩, -⟩
      have hwR : w ∈ ball (0 : Euc m) c.R := hR₁_sub (ball_subset_closedBall hw)
      simp only [Function.comp_def, v, c.leftInvOn hwR]
    have hchain := fderiv_fderiv_comp_eq_pullbackHess hV₁_open hS₁_pos_open hv_c2
      ((c.contDiffOn_Ψ.of_le (by norm_num)).mono (by
        rintro x ⟨⟨w, hw, rfl⟩, -⟩
        exact c.mapsTo_Φ (hR₁_sub (ball_subset_closedBall hw))))
      hΨ_maps hx_mem
    have hev_u : Filter.EventuallyEq (𝓝 (c.Φ z)) u.val.toAmbientFun (v ∘ c.Ψ) :=
      Filter.eventually_of_mem (hV₁_open.mem_nhds hx_mem) huvΨ
    have hu2_eq : u2Fun u.val (c.Φ z) =
        pullbackHess m (v₁ z) (v₂ z) (fderiv ℝ c.Ψ (c.Φ z)) (fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z)) := by
      rw [u2Fun_eq_fderiv_fderiv u.val (hmaps_pos hz), hev_u.fderiv.fderiv_eq, hchain,
        c.leftInvOn hz_R, hv₁_eq z hz_ball hz.2, hv₂_eq z hz_ball hz.2]
    rw [sum_pullbackMatrix_eq E.a c.Φ c.Ψ z (v₂ z)]
    have hsplit :
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a (c.Φ z) i j • u2Fun u.val (c.Φ z)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a (c.Φ z) i j * v₁ z (fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a (c.Φ z) i j * v₂ z (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single i 1))
            (fderiv ℝ c.Ψ (c.Φ z) (EuclideanSpace.single j 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hu2_eq, pullbackHess_apply, smul_eq_mul, mul_add]
    rw [hsplit]
    ring
  -- `HolderOnWith` bound for the flat-coordinate RHS on `S₁`.
  let F_u : ℝ≥0 := ‖nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E u‖₊ + c2Norm u.val
  have hRHS_hol : HolderOnWith (C_K * F_u) α
      (fun z ↦ ∑ p : Fin (m + 1), ∑ q : Fin (m + 1),
        pullbackMatrix E.a c.Φ c.Ψ z p q •
          v₂ z (EuclideanSpace.single p 1) (EuclideanSpace.single q 1)) S₁ := by
    have hP_hol : HolderOnWith (K_amb * L_Φα * F_u) α
        (fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a (c.Φ z) i j • u2Fun u.val (c.Φ z)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) S₁ := by
      have h := (hK_amb E hEM u.val).comp
        ((hΦ_lip.mono (inter_subset_left.trans ball_subset_closedBall)).holderOnWith)
        hmaps_S₁_open
      have h' : HolderOnWith (K_amb * F_u * L_Φα) α
          (fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            E.a (c.Φ z) i j • u2Fun u.val (c.Φ z)
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) S₁ := by
        simpa [Function.comp_def, NNReal.coe_one, mul_one, L_Φα, F_u, nonDivZeroCLM_apply] using h
      exact h'.mono_const (le_of_eq (by ring))
    have hlow_sum : HolderOnWith (C_low * c2Norm u.val) α
        (fun z ↦ ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          E.a (c.Φ z) i j * v₁ z (fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z)
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))) S₁ := by
      have h := holderOnWith_lower_order_pullback
        (aΦ := fun z ↦ E.a (c.Φ z)) (v₁ := v₁)
        (D2 := fun z ↦ fderiv ℝ (fderiv ℝ c.Ψ) (c.Φ z))
        (M := M) (Ma := M * L_Φα) (Kv1 := C_v1_K * c2Norm u.val) (Mv1 := C_v1_M * c2Norm u.val)
        (KD2 := KD2ΨΦ) (BD2 := BD2ΨΦ)
        (fun i j ↦ by
          have h1 := ((E.a_holder i j).mono_const hEM).comp
            ((hΦ_lip.mono (inter_subset_left.trans ball_subset_closedBall)).holderOnWith)
            hmaps_S₁_open
          simpa [Function.comp_def, NNReal.coe_one, mul_one, L_Φα] using h1)
        (fun z hz i j ↦ by
          rw [Real.norm_eq_abs]
          exact (E.a_bound (c.Φ z) (hmaps_S₁ ⟨ball_subset_closedBall hz.1, hz.2⟩) i j).trans
            (by exact_mod_cast hEM))
        (hv₁_hol_cl.mono (inter_subset_inter_left _ ball_subset_closedBall))
        (fun z hz ↦ hv₁_bdd_sharp z ⟨ball_subset_closedBall hz.1, hz.2⟩)
        (hKD2ΨΦ.mono (inter_subset_left.trans ball_subset_closedBall :
          S₁ ⊆ closedBall (0 : Euc m) R₁))
        (fun z hz ↦ hBD2ΨΦ z (ball_subset_closedBall hz.1))
      refine h.mono_const (le_of_eq ?_)
      dsimp only [C_low, C_low_entry, idCLM, lsmulR]
      ring
    refine (holderOnWith_congr (hP_hol.sub hlow_sum) hPDE_eq).mono_const ?_
    dsimp only [C_K]
    calc K_amb * L_Φα * F_u + C_low * c2Norm u.val
        ≤ K_amb * L_Φα * F_u + C_low * F_u := by gcongr; exact le_add_self
      _ = (K_amb * L_Φα + C_low) * F_u := by ring
  -- Apply `HalfSpaceSchauder.exists_holderOnWith_halfBall`!
  have hEll0 : ∀ ξ : Euc m, lam * ‖ξ‖ ^ 2 ≤ (pullbackMatrix E.a c.Φ c.Ψ 0).toQuadraticForm' ξ := by
    intro ξ
    rw [pullbackMatrix_toQuadraticForm'_at_zero E.a c.Φ_zero c.hasFDerivAt_Ψ_center ξ]
    have hnorm : ‖c.rot.symm ξ‖ = ‖ξ‖ := c.rot.symm.norm_map ξ
    rw [← hnorm]
    exact (mul_le_mul_of_nonneg_right hElam (sq_nonneg _)).trans
      (E.elliptic_lower x₀ (frontier_subset_closure hx₀) (c.rot.symm ξ))
  have hEll0' :
      ∀ ξ : Euc m, (pullbackMatrix E.a c.Φ c.Ψ 0).toQuadraticForm' ξ ≤ Lam' * ‖ξ‖ ^ 2 := by
    intro ξ
    rw [pullbackMatrix_toQuadraticForm'_at_zero E.a c.Φ_zero c.hasFDerivAt_Ψ_center ξ]
    have hnorm : ‖c.rot.symm ξ‖ = ‖ξ‖ := c.rot.symm.norm_map ξ
    rw [← hnorm]
    exact (E.elliptic_upper x₀ (frontier_subset_closure hx₀) (c.rot.symm ξ)).trans
      (mul_le_mul_of_nonneg_right (hELam.trans (le_max_left _ _)) (sq_nonneg _))
  have hv₂_halfBall : HolderOnWith (C_v2_K * F_u) α v₂ Sρ := by
    have hres := hC_hb (a := pullbackMatrix E.a c.Φ c.Ψ) (x₀ := 0) (by simp)
      hEll0 hEll0'
      (fun p q ↦ ((hMat E hEM).1 p q).mono
        (inter_subset_inter_left _ (closedBall_subset_closedBall hR₁_le)))
      (fun z hz p q ↦ (hMat E hEM).2 z ⟨closedBall_subset_closedBall hR₁_le hz.1, hz.2⟩ p q)
      hv_c2 hv_cont hv₁_cont hv₂_cont hv₁_eq hv₂_eq hv_zero hv_bdd hv₁_bdd hv₂_bdd
      (hv₂_hol_V.mono (inter_subset_inter_left _ ball_subset_closedBall))
      hRHS_hol
    refine hres.mono_const ?_
    dsimp only [C_v2_K]
    calc C_hb * (C_K * F_u + C_N * c2Norm u.val)
        ≤ C_hb * (C_K * F_u + C_N * F_u) := by gcongr; exact le_add_self
      _ = C_hb * (C_K + C_N) * F_u := by ring
  -- Push the `v₂` Hölder bound back to `u2Fun u.1` on `T := ball x₀ r ∩ closure Ω`.
  let T : Set (Euc m) := ball x₀ r ∩ closure Ω
  have hΨ_maps_Sρ : MapsTo c.Ψ T Sρ := by
    intro x hx
    have hxW : x ∈ c.Φ '' ball (0 : Euc m) ρ₁ := hcl_r_sub (ball_subset_closedBall hx.1)
    obtain ⟨z, hzρ, rfl⟩ := hxW
    have hzR : z ∈ ball (0 : Euc m) c.R :=
      hR₁_sub (ball_subset_closedBall (ball_subset_ball hρ₁_lt.le hzρ))
    rw [c.leftInvOn hzR]
    exact ⟨ball_subset_closedBall hzρ, (c.mem_closure_iff hzR).1 hx.2⟩
  have hv₁Ψ_hol : HolderOnWith (C_v1_K * c2Norm u.val * L_Ψα) α (fun x ↦ v₁ (c.Ψ x)) T := by
    have hSρ_sub_S₁ : Sρ ⊆ S₁_cl :=
      inter_subset_inter_left _ (closedBall_subset_closedBall hρ₁_lt.le)
    have h := (hv₁_hol_cl.mono hSρ_sub_S₁).comp
      ((hΨ_lip.mono (inter_subset_left.trans ball_subset_closedBall)).holderOnWith) hΨ_maps_Sρ
    simpa [Function.comp_def, NNReal.coe_one, mul_one, L_Ψα] using h
  have hv₁Ψ_bdd : ∀ x ∈ T, ‖v₁ (c.Ψ x)‖ ≤ (C_v1_M * c2Norm u.val : ℝ≥0) := fun x hx ↦
    hv₁_bdd_sharp (c.Ψ x)
      ⟨closedBall_subset_closedBall hρ₁_lt.le (hΨ_maps_Sρ hx).1, (hΨ_maps_Sρ hx).2⟩
  have hv₂Ψ_hol : HolderOnWith (C_v2_K * F_u * L_Ψα) α (fun x ↦ v₂ (c.Ψ x)) T := by
    have h := hv₂_halfBall.comp
      ((hΨ_lip.mono (inter_subset_left.trans ball_subset_closedBall)).holderOnWith) hΨ_maps_Sρ
    simpa [Function.comp_def, NNReal.coe_one, mul_one, L_Ψα] using h
  have hv₂Ψ_bdd : ∀ x ∈ T, ‖v₂ (c.Ψ x)‖ ≤ (C_N * c2Norm u.val : ℝ≥0) := fun x hx ↦
    hv₂_bdd_cl (c.Ψ x)
      ⟨closedBall_subset_closedBall hρ₁_lt.le (hΨ_maps_Sρ hx).1, (hΨ_maps_Sρ hx).2⟩
  have hu2_eq_pb : EqOn (u2Fun u.val)
      (fun x ↦ pullbackHess m (v₁ (c.Ψ x)) (v₂ (c.Ψ x))
        (fderiv ℝ c.Ψ x) (fderiv ℝ (fderiv ℝ c.Ψ) x)) T := by
    have hΨ_cont_T : ContinuousOn c.Ψ T :=
      c.contDiffOn_Ψ.continuousOn.mono
        (inter_subset_left.trans (ball_subset_closedBall.trans hcl_r_V))
    have hmaps_S₁_T : MapsTo c.Ψ T S₁ := fun x hx ↦
      ⟨closedBall_subset_ball hρ₁_lt (hΨ_maps_Sρ hx).1, (hΨ_maps_Sρ hx).2⟩
    refine eqOn_closure_inter_of_eqOn_open isOpen_ball
      ((continuousOn_u2Fun u.val).mono inter_subset_right)
      (continuousOn_pullbackHess (hv₁_cont.comp hΨ_cont_T hmaps_S₁_T)
        (hv₂_cont.comp hΨ_cont_T hmaps_S₁_T)
        (hDΨ_cd.continuousOn.mono
          (inter_subset_left.trans (ball_subset_closedBall.trans hcl_r_V)))
        (hD2Ψ_cd.continuousOn.mono
          (inter_subset_left.trans (ball_subset_closedBall.trans hcl_r_V))))
      fun x hx ↦ ?_
    have hW_r_open : IsOpen (ball x₀ r ∩ Ω) := isOpen_ball.inter hΩ.isOpen
    have hmaps_pos_r : MapsTo c.Ψ (ball x₀ r ∩ Ω) S₁_pos := fun y hy ↦ by
      have hyS₁ := hmaps_S₁_T ⟨hy.1, subset_closure hy.2⟩
      have hyR : c.Ψ y ∈ ball (0 : Euc m) c.R := hR₁_sub (ball_subset_closedBall hyS₁.1)
      have hyV : y ∈ c.V := hcl_r_V (ball_subset_closedBall hy.1)
      exact ⟨hyS₁.1, (c.mem_Ω_iff (c.Ψ y) hyR).1 (by rw [c.rightInvOn hyV]; exact hy.2)⟩
    have huvΨ : EqOn u.val.toAmbientFun (v ∘ c.Ψ) (ball x₀ r ∩ Ω) := fun y hy ↦ by
      simp only [Function.comp_def, v, c.rightInvOn (hcl_r_V (ball_subset_closedBall hy.1))]
    have hchain := fderiv_fderiv_comp_eq_pullbackHess hW_r_open hS₁_pos_open hv_c2
      ((c.contDiffOn_Ψ.of_le (by norm_num)).mono
        (inter_subset_left.trans (ball_subset_closedBall.trans hcl_r_V)))
      hmaps_pos_r hx
    have hev : Filter.EventuallyEq (𝓝 x) u.val.toAmbientFun (v ∘ c.Ψ) :=
      Filter.eventually_of_mem (hW_r_open.mem_nhds hx) huvΨ
    have hΨx := hmaps_pos_r hx
    rw [u2Fun_eq_fderiv_fderiv u.val hx.2, hev.fderiv.fderiv_eq, hchain,
      hv₁_eq (c.Ψ x) hΨx.1 hΨx.2, hv₂_eq (c.Ψ x) hΨx.1 hΨx.2]
  have hv₁Ψ_hol' : HolderOnWith (C_v1_K * L_Ψα * F_u) α (fun x ↦ v₁ (c.Ψ x)) T :=
    hv₁Ψ_hol.mono_const (by
      calc C_v1_K * c2Norm u.val * L_Ψα = C_v1_K * L_Ψα * c2Norm u.val := by ring
        _ ≤ C_v1_K * L_Ψα * F_u := mul_le_mul_of_nonneg_left le_add_self zero_le)
  have hv₁Ψ_bdd' : ∀ x ∈ T, ‖v₁ (c.Ψ x)‖ ≤ (C_v1_M * F_u : ℝ≥0) := fun x hx ↦
    (hv₁Ψ_bdd x hx).trans (by
      exact_mod_cast mul_le_mul_of_nonneg_left (le_add_self (a := c2Norm u.val)) zero_le)
  have hv₂Ψ_hol' : HolderOnWith (C_v2_K * L_Ψα * F_u) α (fun x ↦ v₂ (c.Ψ x)) T :=
    hv₂Ψ_hol.mono_const (le_of_eq (by ring))
  have hv₂Ψ_bdd' : ∀ x ∈ T, ‖v₂ (c.Ψ x)‖ ≤ (C_N * F_u : ℝ≥0) := fun x hx ↦
    (hv₂Ψ_bdd x hx).trans (by
      exact_mod_cast mul_le_mul_of_nonneg_left (le_add_self (a := c2Norm u.val)) zero_le)
  have hpb := holderOnWith_pullbackHess hv₁Ψ_hol' hv₁Ψ_bdd' hv₂Ψ_hol' hv₂Ψ_bdd'
    (hKDΨ.mono (inter_subset_left.trans ball_subset_closedBall))
    (fun x hx ↦ hBDΨ x (ball_subset_closedBall hx.1))
    (hKD2Ψ.mono (inter_subset_left.trans ball_subset_closedBall))
    (fun x hx ↦ hBD2Ψ x (ball_subset_closedBall hx.1))
  refine (holderOnWith_congr hpb hu2_eq_pb).mono_const (le_of_eq ?_)
  dsimp only [C_pb, F_u]
  ring

end LocalSchauder

/-! ## Section 2: Global `C^{2,α}` Schauder estimate, continuity method, and Dirichlet problem -/

section GlobalSchauder

/-- **Global `C^{2,α}` Schauder a priori estimate (zero boundary values)**:
on a bounded uniformly convex `C⁵` domain `Ω ⊆ ℝ^{m+1}` with `0 < α < 1`, for every uniform
ellipticity and `C^{0,α}` coefficient bound `(lam, Lam, M)` with `0 < lam`, there exists `C > 0`
depending only on `(Ω, α, lam, Lam, M)` such that every `E : EllipticCoeffs m α Ω` with
`lam ≤ E.lam`, `E.Lam ≤ Lam`, `E.M ≤ M` and every `u ∈ zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ`
satisfy `‖u.1‖ ≤ C * ‖nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E u‖`. -/
theorem exists_global_schauder_bound_zero {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam : ℝ} (hlam : 0 < lam) (M : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : EllipticCoeffs m α Ω),
        lam ≤ E.lam → E.Lam ≤ Lam → E.M ≤ M →
        ∀ u : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ,
          ‖u.val‖ ≤ C * ‖nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E u‖ := by
  -- Step 1: Local Schauder estimate around every `x ∈ closure Ω = Ω ∪ frontier Ω`.
  have hloc : ∀ x ∈ closure Ω, ∃ r > 0, ∃ C_x : ℝ≥0,
      ∀ (E : EllipticCoeffs m α Ω), lam ≤ E.lam → E.Lam ≤ Lam → E.M ≤ M →
        ∀ u : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ,
          HolderOnWith
            (C_x * (‖nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E u‖₊ + c2Norm u.val)) α
            (u2Fun u.val) (ball x r ∩ closure Ω) := by
    intro x hx
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨r, hr, C_x, hCx⟩ := exists_local_interior_schauder hΩ hα hα1 hlam M hxΩ
      refine ⟨r, hr, C_x, fun E h1 h2 h3 u ↦ ?_⟩
      simpa only [nonDivZeroCLM_apply] using hCx E h1 h2 h3 u.val
    · have hxfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.isOpen.interior_eq]⟩
      exact exists_local_boundary_schauder hΩ hα hα1 hlam M hxfr
  -- Step 2: Finite subcover of compact `closure Ω` + Lebesgue number patching.
  choose rad hrad_pos C_pt hC_pt using fun x : closure Ω ↦ hloc x.val x.property
  have hcover : closure Ω ⊆ ⋃ x : closure Ω, ball x.val (rad x) := fun x hx ↦
    mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hrad_pos ⟨x, hx⟩)⟩
  obtain ⟨S, hS_cov⟩ := hΩ.isBounded.isCompact_closure.elim_finite_subcover
    (fun x : closure Ω ↦ ball x.val (rad x)) (fun _ ↦ isOpen_ball) hcover
  have hS_cov' : closure Ω ⊆ ⋃ x : S, ball x.val.val (rad x.val) := by
    intro y hy
    obtain ⟨x, hxS, hyx⟩ := mem_iUnion₂.1 (hS_cov hy)
    exact mem_iUnion.2 ⟨⟨x, hxS⟩, hyx⟩
  obtain ⟨δ, hδ_pos, hδ_leb⟩ := lebesgue_number_lemma_of_metric
    hΩ.isBounded.isCompact_closure (fun _ : S ↦ isOpen_ball) hS_cov'
  let C_loc : ℝ≥0 := S.sup C_pt
  let δnn : ℝ≥0 := ⟨δ, hδ_pos.le⟩
  have hδnn_pos : 0 < δnn := NNReal.coe_pos.1 hδ_pos
  let C₁ : ℝ := (C_loc : ℝ) + 2 * (δnn : ℝ) ^ (-(α : ℝ))
  have hC₁_nn : 0 ≤ C₁ := by positivity
  -- Step 3: Absorb `‖D¹u‖ + ‖D²u‖` via global interpolation, then `‖D⁰u‖` via maximum principle.
  let η : ℝ := 1 / (2 * C₁ + 1)
  have hη_pos : 0 < η := div_pos one_pos (by positivity)
  obtain ⟨C_η, hC_η_pos, hinterp⟩ := exists_c2alpha_interpolation (U := ⟨Ω, hΩ.isOpen⟩)
    hΩ.nonempty hΩ.isBounded hΩ.convex hα hη_pos
  let C_mp : ℝ := (Real.exp (((M : ℝ) / lam + 1) * Metric.diam (closure Ω)) - 1) / lam
  have hC_mp_nn : 0 ≤ C_mp := by
    have h1 : 0 ≤ ((M : ℝ) / lam + 1) * Metric.diam (closure Ω) :=
      mul_nonneg (add_nonneg (div_nonneg M.coe_nonneg hlam.le) zero_le_one) Metric.diam_nonneg
    exact div_nonneg (sub_nonneg.2 (Real.one_le_exp h1)) hlam.le
  let K_H : ℝ := 2 * C₁
  let K_H0 : ℝ := 2 * C₁ * (C_η + 1)
  let C_tot : ℝ := (1 + η) * (K_H + K_H0 * C_mp) + (C_η + 1) * C_mp + 1
  refine ⟨C_tot, by positivity, fun E hElam hELam hEM u ↦ ?_⟩
  let F : ℝ := ‖nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E u‖
  let Fnn : ℝ≥0 := ‖nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E u‖₊
  have hF_nn : 0 ≤ F := norm_nonneg _
  -- Patch the local `u2Fun` Hölder bounds into a global `nnHolderNorm α` bound on `closure Ω`.
  have hH_glob : HolderOnWith
      (C_loc * (Fnn + c2Norm u.val) + (2 * c2Norm u.val) * δnn ^ (-(α : ℝ))) α
      (u2Fun u.val) (closure Ω) := by
    refine HolderOnWith.of_dist_lt_of_dist_le hδnn_pos (fun x hx y hy hxy ↦ ?_)
      fun x hx y hy ↦ ?_
    · obtain ⟨⟨z, hzS⟩, hball_sub⟩ := hδ_leb x hx
      have hx_in : x ∈ ball z.val (rad z) ∩ closure Ω :=
        ⟨hball_sub (mem_ball_self hδ_pos), hx⟩
      have hy_in : y ∈ ball z.val (rad z) ∩ closure Ω :=
        ⟨hball_sub (mem_ball'.2 hxy), hy⟩
      have hdist := (hC_pt z E hElam hELam hEM u).dist_le hx_in hy_in
      have hCz_le : C_pt z ≤ C_loc := Finset.le_sup (f := C_pt) hzS
      exact hdist.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast mul_le_mul_of_nonneg_right hCz_le zero_le)
        (Real.rpow_nonneg dist_nonneg _))
    · have h1 := norm_u2Fun_le_c2Norm u.val hx
      have h2 := norm_u2Fun_le_c2Norm u.val hy
      have h3 := dist_le_norm_add_norm (u2Fun u.val x) (u2Fun u.val y)
      push_cast
      linarith
  let H : ℝ := (nnHolderNorm α (u.val.iteratedFDerivHolder : closure Ω → _) : ℝ)
  have hH_nn : 0 ≤ H := NNReal.coe_nonneg _
  have hH_le_C₁ : H ≤ C₁ * F + C₁ * (‖u.val.iteratedFDeriv 1‖ + ‖u.val.iteratedFDeriv 2‖) +
      C₁ * ‖u.val.iteratedFDeriv 0‖ := by
    have hH_holder : HolderWith
        (C_loc * (Fnn + c2Norm u.val) + (2 * c2Norm u.val) * δnn ^ (-(α : ℝ))) α
        (u.val.iteratedFDerivHolder : closure Ω → _) := by
      refine holderOnWith_univ.1 (HolderOnWith.of_dist_le fun x _ y _ ↦ ?_)
      have hfx : u.val.iteratedFDerivHolder x = u.val.iteratedFDeriv 2 x := by
        change _ = u.val.iteratedFDeriv (Fin.last 2) x
        rw [← u.val.toBoundedContinuousFunction_iteratedFDerivHolder,
          HolderSpace.toBoundedContinuousFunction_apply]
      have hfy : u.val.iteratedFDerivHolder y = u.val.iteratedFDeriv 2 y := by
        change _ = u.val.iteratedFDeriv (Fin.last 2) y
        rw [← u.val.toBoundedContinuousFunction_iteratedFDerivHolder,
          HolderSpace.toBoundedContinuousFunction_apply]
      rw [hfx, hfy, ← (TauCeti.continuousMultilinearCurryFin2 ℝ (Euc m) ℝ).dist_map,
        ← u2Fun_of_mem_closure u.val x.property, ← u2Fun_of_mem_closure u.val y.property,
            Subtype.dist_eq]
      exact hH_glob.dist_le x.property y.property
    have h1 : H ≤
        ((C_loc * (Fnn + c2Norm u.val) + (2 * c2Norm u.val) * δnn ^ (-(α : ℝ)) : ℝ≥0) : ℝ) := by
      exact_mod_cast hH_holder.nnholderNorm_le
    have h2 : ((C_loc * (Fnn + c2Norm u.val) + (2 * c2Norm u.val) * δnn ^ (-(α : ℝ)) : ℝ≥0) : ℝ) ≤
        C₁ * F + C₁ * (c2Norm u.val : ℝ) := by
      push_cast [C₁, Fnn, F]
      have hδ_pow_nn : 0 ≤ (δnn : ℝ) ^ (-(α : ℝ)) := Real.rpow_nonneg hδnn_pos.le _
      nlinarith
    rw [c2Norm_coe] at h2
    linarith
  -- Substitute interpolation into `hH_le_C₁` and absorb `(C₁ * η) * H ≤ (1 / 2) * H`.
  have hint := hinterp u.val
  have hC₁η : C₁ * η ≤ 1 / 2 := by
    dsimp only [η]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have hH_abs : H ≤ K_H * F + K_H0 * ‖u.val.iteratedFDeriv 0‖ := by
    have hmul : C₁ * (‖u.val.iteratedFDeriv 1‖ + ‖u.val.iteratedFDeriv 2‖) ≤
        (C₁ * η) * H + (C₁ * C_η) * ‖u.val.iteratedFDeriv 0‖ := by
      have h := mul_le_mul_of_nonneg_left hint hC₁_nn
      linarith
    have hhalf : (C₁ * η) * H ≤ (1 / 2) * H := mul_le_mul_of_nonneg_right hC₁η hH_nn
    dsimp only [K_H, K_H0]
    linarith
  -- Apply the maximum-principle `C⁰` bound (`E.lam ≥ lam`, `E.M ≤ M`).
  have hD0_le : ‖u.val.iteratedFDeriv 0‖ ≤ C_mp * F := by
    have hmp := norm_iteratedFDeriv_zero_le_of_nonDivZeroCLM (U := ⟨Ω, hΩ.isOpen⟩)
      hΩ.nonempty hΩ.isBounded hΩ.convex hα hα1.le E u
    have hcoeff :
        (Real.exp (((E.M : ℝ) / E.lam + 1) * Metric.diam (closure Ω)) - 1) / E.lam ≤ C_mp := by
      have hfrac : (E.M : ℝ) / E.lam ≤ (M : ℝ) / lam := by
        calc (E.M : ℝ) / E.lam ≤ (M : ℝ) / E.lam :=
              div_le_div_of_nonneg_right (by exact_mod_cast hEM) E.lam_pos.le
          _ ≤ (M : ℝ) / lam := div_le_div_of_nonneg_left M.coe_nonneg hlam hElam
      have hexp : Real.exp (((E.M : ℝ) / E.lam + 1) * Metric.diam (closure Ω)) ≤
          Real.exp (((M : ℝ) / lam + 1) * Metric.diam (closure Ω)) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) Metric.diam_nonneg)
      have hnum_nn :
          0 ≤ Real.exp (((E.M : ℝ) / E.lam + 1) * Metric.diam (closure Ω)) - 1 := by
        refine sub_nonneg.2 (Real.one_le_exp ?_)
        exact mul_nonneg (add_nonneg (div_nonneg E.M.coe_nonneg E.lam_pos.le) zero_le_one)
          Metric.diam_nonneg
      dsimp only [C_mp]
      calc (Real.exp (((E.M : ℝ) / E.lam + 1) * Metric.diam (closure Ω)) - 1) / E.lam
          ≤ (Real.exp (((M : ℝ) / lam + 1) * Metric.diam (closure Ω)) - 1) / E.lam :=
            div_le_div_of_nonneg_right (by linarith) E.lam_pos.le
        _ ≤ (Real.exp (((M : ℝ) / lam + 1) * Metric.diam (closure Ω)) - 1) / lam :=
            div_le_div_of_nonneg_left (by linarith) hlam hElam
    exact hmp.trans (mul_le_mul_of_nonneg_right hcoeff hF_nn)
  -- Assemble `‖u.1‖ = ‖D⁰u‖ + ‖D¹u‖ + ‖D²u‖ + H ≤ C_tot * F`.
  have hH_F : H ≤ (K_H + K_H0 * C_mp) * F := by
    have hK_H0_nn : 0 ≤ K_H0 := by positivity
    have h1 := mul_le_mul_of_nonneg_left hD0_le hK_H0_nn
    linarith
  have hnorm_eq : ‖u.val‖ =
      ‖u.val.iteratedFDeriv 0‖ + ‖u.val.iteratedFDeriv 1‖ + ‖u.val.iteratedFDeriv 2‖ + H := by
    rw [u.val.norm_eq, Fin.sum_univ_three]
  rw [hnorm_eq]
  have hηH : η * H ≤ η * ((K_H + K_H0 * C_mp) * F) :=
    mul_le_mul_of_nonneg_left hH_F hη_pos.le
  have hCη0 : C_η * ‖u.val.iteratedFDeriv 0‖ ≤ C_η * (C_mp * F) :=
    mul_le_mul_of_nonneg_left hD0_le hC_η_pos.le
  dsimp only [C_tot]
  linarith

/-- Pointwise evaluation of a difference in `DomainCkHolderSpace`. -/
private lemma domainCk_sub_apply {m k : ℕ} {α : ℝ≥0} {U : Opens (Euc m)}
    (u φ : DomainCkHolderSpace k α U ℝ) (p : closure (U : Set (Euc m))) :
    (u - φ) p = u p - φ p := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ φ, DomainCkHolderSpace.coe_add,
    DomainCkHolderSpace.coe_smul]
  simp [sub_eq_add_neg]

/-- **Global `C^{2,α}` Schauder a priori estimate (inhomogeneous boundary values)**:
for any `u, φ ∈ DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ` agreeing on `frontier Ω`, `‖u‖` is
controlled uniformly in `(Ω, α, lam, Lam, M)` by `‖nonDivOpCLM E u‖ + ‖φ‖`. -/
theorem exists_global_schauder_bound {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam : ℝ} (hlam : 0 < lam) (M : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E : EllipticCoeffs m α Ω),
        lam ≤ E.lam → E.Lam ≤ Lam → E.M ≤ M →
        ∀ u φ : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ,
          (∀ x (hx : x ∈ frontier Ω),
            u ⟨x, frontier_subset_closure hx⟩ = φ ⟨x, frontier_subset_closure hx⟩) →
          ‖u‖ ≤ C * (‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E u‖ + ‖φ‖) := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_global_schauder_bound_zero hΩ hα hα1 hlam M
  let D : ℝ := ((Metric.diam (closure Ω)).toNNReal ^ ((1 : ℝ) - α) : ℝ)
  let B_op : ℝ := ((((m + 1 : ℕ) : ℝ) ^ 2 + 2) * (M : ℝ)) +
    ((2 * ((m + 1 : ℕ) : ℝ) ^ 2 + 2 + 2 * D) * (M : ℝ))
  have hB_op_nn : 0 ≤ B_op := by positivity
  let C : ℝ := C₀ * (B_op + 1) + 1
  refine ⟨C, by positivity, fun E hElam hELam hEM u φ hbdry ↦ ?_⟩
  have hmem : u - φ ∈ DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := by
    rw [DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff]
    intro x hx
    rw [domainCk_sub_apply, hbdry x hx, sub_self]
  let w : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := ⟨u - φ, hmem⟩
  have hw := hbound E hElam hELam hEM w
  have hLw : ‖nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E w‖ ≤
      ‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E u‖ +
      ‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E φ‖ := by
    rw [nonDivZeroCLM_apply]
    change ‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E (u - φ)‖ ≤ _
    rw [map_sub]
    exact norm_sub_le _ _
  have hLφ : ‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E φ‖ ≤ B_op * ‖φ‖ := by
    have hE_le : ‖nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hα hα1.le E‖ ≤ B_op := by
      refine (norm_nonDivOpCLM_le (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hα hα1.le E).trans ?_
      have hEM' : (E.M : ℝ) ≤ (M : ℝ) := by exact_mod_cast hEM
      dsimp only [B_op, D]
      gcongr
      · exact sub_nonneg.2 (by exact_mod_cast hα1.le)
      · exact le_rfl
    exact ((nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hα hα1.le E).le_opNorm φ).trans
      (mul_le_mul_of_nonneg_right hE_le (norm_nonneg _))
  have htri : ‖u‖ ≤ ‖w.val‖ + ‖φ‖ := by
    have h := norm_add_le (u - φ) φ
    simpa only [sub_add_cancel] using h
  have hLu_nn : 0 ≤ ‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E u‖ := norm_nonneg _
  have hφ_nn : 0 ≤ ‖φ‖ := norm_nonneg _
  calc ‖u‖
      ≤ ‖w.val‖ + ‖φ‖ := htri
    _ ≤ C₀ * ‖nonDivZeroCLM hΩ.isBounded hΩ.convex hα hα1.le E w‖ + ‖φ‖ := by linarith [hw]
    _ ≤ C₀ * (‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E u‖ + B_op * ‖φ‖) + ‖φ‖ := by
        nlinarith [hLw, hLφ]
    _ ≤ (C₀ * (B_op + 1) + 1) * (‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E u‖ + ‖φ‖) := by
        nlinarith [mul_nonneg hC₀.le hB_op_nn]

/-- **Global `C^{2,α}` Dirichlet bijectivity via Banach's method of continuity**:
for every uniformly elliptic `E : EllipticCoeffs m α Ω` on a bounded uniformly convex `C⁵` domain
`Ω ⊆ ℝ^{m+1}` (`0 < α < 1`), the zero-boundary operator `nonDivZeroCLM E` is bijective. -/
theorem bijective_nonDivZeroCLM {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (E : EllipticCoeffs m α Ω) :
    Function.Bijective
      (nonDivZeroCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hα hα1.le E) := by
  let lam : ℝ := min 1 E.lam
  let Lam : ℝ := max 1 E.Lam
  let M : ℝ≥0 := max 1 E.M
  have hlam_pos : 0 < lam := lt_min one_pos E.lam_pos
  obtain ⟨C, hC, hbound⟩ :=
    exists_global_schauder_bound_zero hΩ hα hα1 (Lam := Lam) hlam_pos M
  refine bijective_of_method_of_continuity
    (negLaplacianZeroCLM (U := ⟨Ω, hΩ.isOpen⟩))
    (nonDivZeroCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hα hα1.le E)
    hC (exists_negLaplacianZeroCLM_eq hα hα1 (hΩ.isC2AlphaDomain (by norm_num) hα1.le))
    fun t ht u ↦ ?_
  rw [← nonDivZeroCLM_homotopy (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hα hα1.le E ht]
  exact hbound (E.homotopy ht) (E.homotopy_lam ht).ge (E.homotopy_Lam ht).le
    (E.homotopy_M ht).le u

/-- **Global `C^{2,α}` inhomogeneous Dirichlet existence and uniqueness**:
on a bounded uniformly convex `C⁵` domain `Ω ⊆ ℝ^{m+1}` (`0 < α < 1`), for every uniformly
elliptic `E : EllipticCoeffs m α Ω`, forcing `f ∈ C^{0,α}(closure Ω)`, and boundary datum
`φ ∈ C^{2,α}(closure Ω)`, there exists a unique `u ∈ C^{2,α}(closure Ω)` solving
`nonDivOpCLM E u = f` and agreeing with `φ` on `frontier Ω`. -/
theorem existsUnique_nonDivOpCLM_dirichlet {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    (E : EllipticCoeffs m α Ω)
    (f : DomainCkHolderSpace 0 α ⟨Ω, hΩ.isOpen⟩ ℝ)
    (φ : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ) :
    ∃! u : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ,
      nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E u = f ∧
      ∀ x (hx : x ∈ frontier Ω),
        u ⟨x, frontier_subset_closure hx⟩ = φ ⟨x, frontier_subset_closure hx⟩ := by
  have hbij := bijective_nonDivZeroCLM hΩ hα hα1 E
  obtain ⟨w, hw⟩ := hbij.2 (f - nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E φ)
  refine ⟨w.val + φ, ⟨?_, ?_⟩, fun u ⟨hu_eq, hu_bdry⟩ ↦ ?_⟩
  · rw [map_add, ← nonDivZeroCLM_apply, hw, sub_add_cancel]
  · intro x hx
    have hw0 := (DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff.1 w.property) x hx
    simp only [DomainCkHolderSpace.coe_add, Pi.add_apply, hw0, zero_add]
  · have hmem : u - φ ∈ DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ := by
      rw [DomainCkHolderSpace.mem_zeroBoundarySubmodule_iff]
      intro x hx
      rw [domainCk_sub_apply, hu_bdry x hx, sub_self]
    have heq_w :
        (⟨u - φ, hmem⟩ : DomainCkHolderSpace.zeroBoundarySubmodule 2 α ⟨Ω, hΩ.isOpen⟩ ℝ) = w := by
      apply hbij.1
      rw [hw, nonDivZeroCLM_apply, map_sub, hu_eq]
    have hsub : u - φ = w.val := congrArg Subtype.val heq_w
    exact eq_add_of_sub_eq hsub

/-- **Continuous dependence / stability for inhomogeneous `C^{2,α}` Dirichlet solutions**:
if `u₁, u₂ ∈ C^{2,α}(closure Ω)` solve `L_{E₁} u₁ = f₁`, `L_{E₂} u₂ = f₂` with boundary values
`φ₁, φ₂`, and `E₁` obeys `(lam, Lam, M)`, then `‖u₁ - u₂‖` is bounded uniformly in terms of
`‖f₁ - f₂‖`, `‖(L_{E₂} - L_{E₁}) u₂‖`, and `‖φ₁ - φ₂‖`. -/
theorem norm_sub_le_of_nonDivOpCLM_dirichlet {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hΩ : IsUniformlyConvexDomainOfClass 5 Ω) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam : ℝ} (hlam : 0 < lam) (M : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (E₁ E₂ : EllipticCoeffs m α Ω),
        lam ≤ E₁.lam → E₁.Lam ≤ Lam → E₁.M ≤ M →
        ∀ (u₁ u₂ φ₁ φ₂ : DomainCkHolderSpace 2 α ⟨Ω, hΩ.isOpen⟩ ℝ),
          (∀ x (hx : x ∈ frontier Ω),
            u₁ ⟨x, frontier_subset_closure hx⟩ = φ₁ ⟨x, frontier_subset_closure hx⟩) →
          (∀ x (hx : x ∈ frontier Ω),
            u₂ ⟨x, frontier_subset_closure hx⟩ = φ₂ ⟨x, frontier_subset_closure hx⟩) →
          ‖u₁ - u₂‖ ≤ C *
            (‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E₁ u₁ -
                nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E₂ u₂‖ +
              ‖(nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hα hα1.le E₂ -
                nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hα hα1.le E₁) u₂‖ +
              ‖φ₁ - φ₂‖) := by
  obtain ⟨C, hC, hbound⟩ := exists_global_schauder_bound hΩ hα hα1 (Lam := Lam) hlam M
  refine ⟨C, hC, fun E₁ E₂ h1 h2 h3 u₁ u₂ φ₁ φ₂ hbdry₁ hbdry₂ ↦ ?_⟩
  have hsub := hbound E₁ h1 h2 h3 (u₁ - u₂) (φ₁ - φ₂) fun x hx ↦ by
    rw [domainCk_sub_apply, domainCk_sub_apply, hbdry₁ x hx, hbdry₂ x hx]
  have hL : ‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E₁ (u₁ - u₂)‖ ≤
      ‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E₁ u₁ -
          nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E₂ u₂‖ +
      ‖(nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hα hα1.le E₂ -
          nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hα hα1.le E₁) u₂‖ := by
    have heq : nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E₁ (u₁ - u₂) =
        (nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E₁ u₁ -
          nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E₂ u₂) +
        (nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hα hα1.le E₂ -
          nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hα hα1.le E₁) u₂ := by
      simp only [map_sub, _root_.sub_apply]
      abel
    rw [heq]
    exact norm_add_le _ _
  calc ‖u₁ - u₂‖
      ≤ C * (‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E₁ (u₁ - u₂)‖ + ‖φ₁ - φ₂‖) := hsub
    _ ≤ C * ((‖nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E₁ u₁ -
            nonDivOpCLM hΩ.isBounded hΩ.convex hα hα1.le E₂ u₂‖ +
          ‖(nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hα hα1.le E₂ -
            nonDivOpCLM (U := ⟨Ω, hΩ.isOpen⟩) hΩ.isBounded hΩ.convex hα hα1.le E₁) u₂‖) +
          ‖φ₁ - φ₂‖) := by
        gcongr
    _ = _ := by ring

end GlobalSchauder

end TauCeti.PDE

end
