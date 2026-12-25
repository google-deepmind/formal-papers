/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RetractRational.PreprintHypotheses
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.LocallyPathConnected

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Nakayama
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Analytic Submanifold Charts, Euclidean Density, and Rational Connectedness

This module develops the local real-analytic geometry and global connectedness properties of
nonsingular and retract rational real affine varieties under standard Lean axioms:

1. **Local real-analytic submanifold charts, retractions, and local path-connectedness**
   (`MvPolynomial.IsNonsingularAt.exists_analytic_submanifold_chart`,
   `MvPolynomial.IsNonsingularAt.exists_nhds_homeomorph_ball`,
   `MvPolynomial.IsNonsingularAt.exists_nhds_homeomorph_euclidean_ball`,
   `MvPolynomial.IsNonsingular.locallyPathConnectedSpace`,
   `MvPolynomial.IsNonsingular.locallyConnectedSpace`,
   `MvPolynomial.IsNonsingular.pathConnectedSpace_iff_connectedSpace`): at every nonsingular point
   `x` of a real algebraic set `Y ⊆ σ → ℝ` of local Krull dimension `d` and codimension
   `k = |σ| - d`, Kunz's local defining equations and the real-analytic inverse function theorem
   produce a local `C^ω` diffeomorphism `Φ : Ω ≃ B_1 × B_2` straightening `Y ∩ Ω` to `B_1 × {0}`,
   a local `C^ω` retraction `ρ : Ω → Y ∩ Ω`, open ball neighborhoods around `x` in `Y`, and
   `LocallyPathConnectedSpace Y` whenever `Y` is nonsingular.
2. **Euclidean density of nonempty Zariski-open subsets**
   (`MvPolynomial.IsNonsingular.dense_of_isZariskiOpenIn`,
   `MvPolynomial.not_dense_zariskiOpenIn_nodalIsolatedCubic`): every nonempty Zariski-open subset
   `U` of a nonsingular Zariski-irreducible real affine variety `Y` is dense in `Y` for the
   Euclidean subspace topology (proved via Nakayama's lemma, Taylor-degree vanishing along local
   analytic charts, and Krull's intersection theorem), whereas dropping `IsNonsingular ℝ Y` fails
   on the punctured nodal-isolated cubic.
3. **Rational connectedness and path-connectedness of compact retract rational varieties**
   (`MvPolynomial.IsRetractRational.isRationallyConnected_of_isCompact`,
   `MvPolynomial.IsRetractRational.pathConnectedSpace_of_isCompact`,
   `MvPolynomial.IsRetractRational.connectedSpace_of_isCompact`,
   `MvPolynomial.IsRetractRational.isPathConnected_of_isCompact`, and
   `kucharz_curveApprox_retractRational_of_isCompact_of_conjecture` in
   `PaperLib.Geometry.RetractRational`): univariate pole cancellation along affine lines shows
   that every compact retract rational real affine variety is rationally connected, and every
   nonempty compact nonsingular retract rational variety is Euclidean path-connected (hence
   connected) and satisfies uniform curve approximation conditionally on
   `PaperLib.Geometry.RetractRational.KucharzCurveApproximationConjecture`.

## Main declarations

- `MvPolynomial.IsNonsingularAt.exists_analytic_submanifold_chart`
- `MvPolynomial.IsNonsingularAt.exists_nhds_homeomorph_ball`
- `MvPolynomial.IsNonsingularAt.exists_nhds_homeomorph_euclidean_ball`
- `MvPolynomial.IsNonsingular.locallyPathConnectedSpace`
- `MvPolynomial.IsNonsingular.locallyConnectedSpace`
- `MvPolynomial.IsNonsingular.pathConnectedSpace_iff_connectedSpace`
- `MvPolynomial.IsNonsingular.dense_of_isZariskiOpenIn`
- `MvPolynomial.not_dense_zariskiOpenIn_nodalIsolatedCubic`
- `MvPolynomial.IsRetractRational.isRationallyConnected_of_isCompact`
- `MvPolynomial.IsRetractRational.pathConnectedSpace_of_isCompact`
- `MvPolynomial.IsRetractRational.connectedSpace_of_isCompact`
- `MvPolynomial.IsRetractRational.isPathConnected_of_isCompact`
- `PaperLib.Geometry.RetractRational.kucharz_curveApprox_retractRational_of_isCompact_of_conjecture`
- `PaperLib.Geometry.RetractRational` compact-open closure corollary
  (`kucharz_mem_closure_regularMap_retractRational_of_isCompact_of_conjecture`)

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open PaperLib.Geometry.RetractRational

namespace MvPolynomial

/-! ### Internal polynomial calculus and Taylor helpers -/

section PolynomialCalculusAndTaylor

open scoped Pointwise

private noncomputable def polyGradCLM {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ)
    (x : σ → ℝ) : (σ → ℝ) →L[ℝ] ℝ :=
  ∑ j : σ, eval x (pderiv j P) • ContinuousLinearMap.proj j

private lemma polyGradCLM_apply {σ : Type*} [Fintype σ] (P : MvPolynomial σ ℝ)
    (x v : σ → ℝ) : polyGradCLM P x v = ∑ j : σ, eval x (pderiv j P) * v j := by
  simp [polyGradCLM, smul_eq_mul]

private lemma hasFDerivAt_eval_mvPolynomial {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (x : σ → ℝ) :
    HasFDerivAt (fun z : σ → ℝ ↦ eval z P) (polyGradCLM P x) x := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h0 : polyGradCLM (C c : MvPolynomial σ ℝ) x = 0 := by
      ext v; simp [polyGradCLM_apply]
    rw [h0]
    simpa using hasFDerivAt_const c x
  | add p q hp hq =>
    have hadd : polyGradCLM (p + q) x = polyGradCLM p x + polyGradCLM q x := by
      ext v; simp [polyGradCLM_apply, add_mul, Finset.sum_add_distrib]
    rw [hadd]
    simp_rw [map_add]
    exact hp.fun_add hq
  | mul_X p i hp =>
    simp_rw [map_mul, eval_X]
    refine (hp.fun_mul ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt (x := x))).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      polyGradCLM_apply, Derivation.leibniz, pderiv_X, Pi.single_apply, map_add, map_mul, eval_X]
    have hsum : ∑ j : σ,
        (eval x p * eval x (if i = j then (1 : MvPolynomial σ ℝ) else 0) +
          x i * eval x (pderiv j p)) * v j =
        (∑ j : σ, eval x p * eval x (if i = j then (1 : MvPolynomial σ ℝ) else 0) * v j) +
          x i * ∑ j : σ, eval x (pderiv j p) * v j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    have hsingle :
        ∑ j : σ, eval x p * eval x (if i = j then (1 : MvPolynomial σ ℝ) else 0) * v j =
          eval x p * v i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsingle]

private lemma pointVanishingIdeal_eq_span_sub_C {σ : Type*} (x : σ → ℝ) :
    pointVanishingIdeal x = Ideal.span (Set.range fun s : σ ↦ X s - C (x s)) := by
  let I : Ideal (MvPolynomial σ ℝ) := Ideal.span (Set.range fun s : σ ↦ X s - C (x s))
  refine le_antisymm (fun P hP ↦ ?_) (Ideal.span_le.mpr ?_)
  · have hsub : ∀ Q : MvPolynomial σ ℝ, Q - C (eval x Q) ∈ I := fun Q ↦ by
      induction Q using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq =>
        convert Ideal.add_mem I hp hq using 1
        simp only [map_add]; ring
      | mul_X p s hp =>
        have hs : X s - C (x s) ∈ I := Ideal.subset_span ⟨s, rfl⟩
        convert Ideal.add_mem I (Ideal.mul_mem_left I p hs)
          (Ideal.mul_mem_right (C (x s)) I hp) using 1
        simp only [map_mul, eval_X]; ring
    have hx0 : eval x P = 0 := hP
    simpa [hx0] using hsub P
  · rintro _ ⟨s, rfl⟩
    change eval x (X s - C (x s)) = 0
    simp

private lemma mem_pointVanishingIdeal_sq_taylor {σ : Type*} [Fintype σ]
    (x : σ → ℝ) (P : MvPolynomial σ ℝ) :
    P - C (eval x P) - ∑ s : σ, C (eval x (pderiv s P)) * (X s - C (x s)) ∈
      pointVanishingIdeal x ^ 2 := by
  classical
  let M := pointVanishingIdeal x
  have hlin_mem (Q : MvPolynomial σ ℝ) :
      ∑ s : σ, C (eval x (pderiv s Q)) * (X s - C (x s)) ∈ M :=
    Ideal.sum_mem M fun s _ ↦ Ideal.mul_mem_left M _ (by change eval x (X s - C (x s)) = 0; simp)
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    convert Ideal.add_mem (M ^ 2) hp hq using 1
    simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
  | mul_X p i hp =>
    let Lp : MvPolynomial σ ℝ := ∑ s : σ, C (eval x (pderiv s p)) * (X s - C (x s))
    let Rp : MvPolynomial σ ℝ := p - C (eval x p) - Lp
    have hXi_mem : X i - C (x i) ∈ M := by change eval x (X i - C (x i)) = 0; simp
    have hLpXi : Lp * (X i - C (x i)) ∈ M ^ 2 := by
      rw [sq]; exact Ideal.mul_mem_mul (hlin_mem p) hXi_mem
    have hRpX : Rp * X i ∈ M ^ 2 := Ideal.mul_mem_right (X i) (M ^ 2) hp
    have hleib : ∑ s : σ, C (eval x (pderiv s (p * X i))) * (X s - C (x s)) =
        C (eval x p) * (X i - C (x i)) + C (x i) * Lp := by
      simp only [Derivation.leibniz, smul_eq_mul, pderiv_X, Pi.single_apply, map_add, map_mul,
        eval_X]
      have hsplit : ∑ s : σ,
          (C (eval x p) * C (eval x (if i = s then (1 : MvPolynomial σ ℝ) else 0)) +
            C (x i) * C (eval x (pderiv s p))) * (X s - C (x s)) =
          (∑ s : σ, C (eval x p) *
            C (eval x (if i = s then (1 : MvPolynomial σ ℝ) else 0)) * (X s - C (x s))) +
            C (x i) * Lp := by
        simp only [Lp, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hsplit]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hleib]
    have hgoal : p * X i - C (eval x (p * X i)) -
        (C (eval x p) * (X i - C (x i)) + C (x i) * Lp) =
        Lp * (X i - C (x i)) + Rp * X i := by
      simp only [Rp, map_mul, eval_X]; ring
    rw [hgoal]
    exact Ideal.add_mem (M ^ 2) hLpXi hRpX

private lemma eval_le_norm_pow_of_mem_range_pow {σ : Type*} [Fintype σ] (x z : σ → ℝ) :
    ∀ (m : ℕ) {g : MvPolynomial σ ℝ},
      g ∈ (Set.range fun s : σ ↦ X s - C (x s)) ^ m → |eval z g| ≤ ‖z - x‖ ^ m
  | 0, _, hg => by
    rcases Set.mem_one.mp (by simpa using hg) with rfl
    simp
  | m + 1, _, hg => by
    rw [pow_succ'] at hg
    rcases Set.mem_mul.mp hg with ⟨a, ⟨s, rfl⟩, b, hb, rfl⟩
    have hcoord : |z s - x s| ≤ ‖z - x‖ := norm_le_pi_norm (z - x) s
    calc |eval z ((X s - C (x s)) * b)|
        = |z s - x s| * |eval z b| := by simp [abs_mul]
      _ ≤ ‖z - x‖ * ‖z - x‖ ^ m :=
        mul_le_mul hcoord (eval_le_norm_pow_of_mem_range_pow x z m hb)
          (abs_nonneg _) (norm_nonneg _)
      _ = ‖z - x‖ ^ (m + 1) := by rw [pow_succ']

private lemma exists_bound_eval_of_mem_pow_pointVanishingIdeal {σ : Type*} [Fintype σ]
    (x : σ → ℝ) (m : ℕ) {r : MvPolynomial σ ℝ} (hr : r ∈ pointVanishingIdeal x ^ m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : σ → ℝ, ‖z - x‖ ≤ 1 → |eval z r| ≤ C * ‖z - x‖ ^ m := by
  rw [pointVanishingIdeal_eq_span_sub_C x] at hr
  have hr' : r ∈ Submodule.span (MvPolynomial σ ℝ)
      ((Set.range fun s : σ ↦ X s - C (x s)) ^ m) := by
    rwa [← Submodule.span_pow]
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hr'
  · intro g hg
    exact ⟨1, zero_le_one, fun z _ ↦ by simpa using eval_le_norm_pow_of_mem_range_pow x z m hg⟩
  · exact ⟨0, le_rfl, fun z _ ↦ by simp⟩
  · rintro p q _ _ ⟨Cp, hCp0, hCp⟩ ⟨Cq, hCq0, hCq⟩
    refine ⟨Cp + Cq, add_nonneg hCp0 hCq0, fun z hz ↦ ?_⟩
    calc |eval z (p + q)|
        ≤ |eval z p| + |eval z q| := by simpa using abs_add_le (eval z p) (eval z q)
      _ ≤ Cp * ‖z - x‖ ^ m + Cq * ‖z - x‖ ^ m := add_le_add (hCp z hz) (hCq z hz)
      _ = (Cp + Cq) * ‖z - x‖ ^ m := by ring
  · rintro a p _ ⟨Cp, hCp0, hCp⟩
    obtain ⟨Ca, hCa⟩ :=
      (isCompact_closedBall x 1).exists_bound_of_continuousOn (continuous_eval a).continuousOn
    let B := max Ca 0
    refine ⟨B * Cp, mul_nonneg (le_max_right _ _) hCp0, fun z hz ↦ ?_⟩
    have hzB : z ∈ Metric.closedBall x 1 := by rwa [Metric.mem_closedBall, dist_eq_norm]
    have ha : |eval z a| ≤ B := (hCa z hzB).trans (le_max_left Ca 0)
    calc |eval z (a • p)|
        = |eval z a| * |eval z p| := by simp [smul_eq_mul, abs_mul]
      _ ≤ B * (Cp * ‖z - x‖ ^ m) :=
        mul_le_mul ha (hCp z hz) (abs_nonneg _) (le_max_right _ _)
      _ = (B * Cp) * ‖z - x‖ ^ m := by ring

end PolynomialCalculusAndTaylor

/-! ### 1. Local real-analytic submanifold charts and local path-connectedness -/

section LocalAnalyticCharts

private lemma exists_complement_linearEquiv {σ : Type*} [Fintype σ] {d k : ℕ}
    (hdk : d + k = Fintype.card σ) {Lf : (σ → ℝ) →ₗ[ℝ] (Fin k → ℝ)}
    (hsurj : Function.Surjective Lf) :
    ∃ (L₁ : (σ → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      (Λ : (σ → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) × (Fin k → ℝ)),
      ∀ v : σ → ℝ, Λ v = (L₁ v, Lf v) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker Lf
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi,
    Module.finrank_pi, Fintype.card_fin] at hrk
  have hker_dim : Module.finrank ℝ (LinearMap.ker Lf) = Module.finrank ℝ (Fin d → ℝ) := by
    rw [Module.finrank_pi, Fintype.card_fin]; omega
  let eKer : ↥(LinearMap.ker Lf) ≃ₗ[ℝ] (Fin d → ℝ) := LinearEquiv.ofFinrankEq _ _ hker_dim
  obtain ⟨projKer, hproj⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.ker Lf).subtype
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let L₁ : (σ → ℝ) →ₗ[ℝ] (Fin d → ℝ) := eKer.toLinearMap.comp projKer
  let Λ₀ : (σ → ℝ) →ₗ[ℝ] (Fin d → ℝ) × (Fin k → ℝ) := L₁.prod Lf
  have hinj : Function.Injective Λ₀ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro v hv
    have hv0 : L₁ v = 0 ∧ Lf v = 0 := Prod.ext_iff.mp hv
    have hvker : v ∈ LinearMap.ker Lf := hv0.2
    have hpv : projKer v = ⟨v, hvker⟩ :=
      LinearMap.congr_fun hproj ⟨v, hvker⟩
    have he0 : eKer ⟨v, hvker⟩ = 0 := by simpa [L₁, hpv] using hv0.1
    exact congrArg Subtype.val (eKer.injective (he0.trans eKer.map_zero.symm))
  have hfin_eq : Module.finrank ℝ (σ → ℝ) = Module.finrank ℝ ((Fin d → ℝ) × (Fin k → ℝ)) := by
    rw [Module.finrank_pi, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin, hdk]
  have hbij : Function.Bijective Λ₀ :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hinj⟩
  exact ⟨L₁, LinearEquiv.ofBijective Λ₀ hbij, fun _ ↦ rfl⟩

private lemma exists_master_analytic_chart {σ : Type*} [Fintype σ] {Y : Set (σ → ℝ)}
    (hY : IsAlgebraicSet ℝ Y) {x : Y} (hx : IsNonsingularAt ℝ Y x)
    {U_amb : Set (σ → ℝ)} (hU_amb : IsOpen U_amb) (hx_amb : x.val ∈ U_amb) :
    let d := localKrullDim ℝ Y x
    let k := Fintype.card σ - d
    ∃ (Ω : Set (σ → ℝ)) (r : ℝ)
      (L₁ : (σ → ℝ) →ₗ[ℝ] (Fin d → ℝ))
      (f : Fin k → MvPolynomial σ ℝ)
      (Λ : (σ → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) × (Fin k → ℝ))
      (Φ : (σ → ℝ) → (Fin d → ℝ) × (Fin k → ℝ))
      (Ψ : (Fin d → ℝ) × (Fin k → ℝ) → (σ → ℝ))
      (ρ : (σ → ℝ) → (σ → ℝ)),
      IsOpen Ω ∧ x.val ∈ Ω ∧ Ω ⊆ U_amb ∧ 0 < r ∧
      (∀ i, f i ∈ vanishingIdeal ℝ Y) ∧
      (vanishingIdeal ℝ Y).map
          (algebraMap (MvPolynomial σ ℝ) (Localization.AtPrime (pointVanishingIdeal x.val))) =
        (Ideal.span (Set.range f)).map
          (algebraMap (MvPolynomial σ ℝ) (Localization.AtPrime (pointVanishingIdeal x.val))) ∧
      (∀ v : σ → ℝ, Λ v = (L₁ v, (TauCeti.jacobiMatrixAt f x.val).mulVec v)) ∧
      (∀ z : σ → ℝ, Φ z = (L₁ (z - x.val), fun i ↦ eval z (f i))) ∧
      AnalyticOnNhd ℝ Φ Ω ∧
      AnalyticOnNhd ℝ Ψ (Metric.ball 0 r ×ˢ Metric.ball 0 r) ∧
      Φ x.val = (0, 0) ∧ Ψ (0, 0) = x.val ∧
      Set.BijOn Φ Ω (Metric.ball 0 r ×ˢ Metric.ball 0 r) ∧
      (∀ z ∈ Ω, Ψ (Φ z) = z) ∧
      (∀ p ∈ Metric.ball 0 r ×ˢ Metric.ball 0 r, Φ (Ψ p) = p) ∧
      (∀ z ∈ Ω, z ∈ Y ↔ (Φ z).2 = 0) ∧
      AnalyticOnNhd ℝ ρ Ω ∧
      (∀ z ∈ Ω, ρ z ∈ Y ∩ Ω) ∧
      (∀ z ∈ Y ∩ Ω, ρ z = z) := by
  intro d k
  have hdk : d + k = Fintype.card σ := by
    have hle := localKrullDim_le_card Y x; omega
  obtain ⟨f, g, hfJ, hg_ne, hJ_surj, hcut, hgen_eq⟩ := hx.exists_local_defining_eqs hY
  let Lf : (σ → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.mulVecLin (TauCeti.jacobiMatrixAt f x.val)
  have hLf_surj : Function.Surjective Lf := hJ_surj
  obtain ⟨L₁, Λ, hΛ_apply⟩ := exists_complement_linearEquiv hdk hLf_surj
  let L₁_clm : (σ → ℝ) →L[ℝ] (Fin d → ℝ) := L₁.toContinuousLinearMap
  let Λ_cle : (σ → ℝ) ≃L[ℝ] (Fin d → ℝ) × (Fin k → ℝ) := Λ.toContinuousLinearEquiv
  let Φ : (σ → ℝ) → (Fin d → ℝ) × (Fin k → ℝ) :=
    fun z ↦ (L₁ (z - x.val), fun i ↦ eval z (f i))
  have hΦ_x : Φ x.val = (0, 0) := by
    refine Prod.ext (by simp [Φ]) ?_
    ext i
    simpa [Φ, aeval_eq_eval] using mem_vanishingIdeal_iff.mp (hfJ i) x.val x.property
  have hΦ_cd : ContDiff ℝ ⊤ Φ :=
    (L₁_clm.contDiff.comp (contDiff_id.sub contDiff_const)).prodMk
      (contDiff_pi.mpr fun i ↦
        contDiff_omega_iff_analyticOnNhd.mpr (AnalyticOnNhd.eval_mvPolynomial (f i)))
  have hΦ_an : AnalyticOnNhd ℝ Φ Set.univ := contDiff_omega_iff_analyticOnNhd.mp hΦ_cd
  have hΦ_cdAt : ContDiffAt ℝ ⊤ Φ x.val := hΦ_cd.contDiffAt
  have hΦ_deriv : HasFDerivAt Φ (Λ_cle : (σ → ℝ) →L[ℝ] (Fin d → ℝ) × (Fin k → ℝ)) x.val := by
    have h1 : HasFDerivAt (fun z : σ → ℝ ↦ L₁_clm (z - x.val)) L₁_clm x.val := by
      simp_rw [map_sub]
      simpa using (L₁_clm.hasFDerivAt (x := x.val)).sub_const (L₁_clm x.val)
    have h2 : HasFDerivAt (fun z : σ → ℝ ↦ fun i : Fin k ↦ eval z (f i))
        (ContinuousLinearMap.pi fun i ↦ polyGradCLM (f i) x.val) x.val :=
      hasFDerivAt_pi.mpr fun i ↦ hasFDerivAt_eval_mvPolynomial (f i) x.val
    refine (h1.prodMk h2).congr_fderiv ?_
    ext v j
    · change L₁ v j = (Λ v).1 j
      rw [hΛ_apply]
    · change polyGradCLM (f j) x.val v = (Λ v).2 j
      rw [hΛ_apply, polyGradCLM_apply]
      simp [Lf, Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply]
  have htop : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  let φ := hΦ_cdAt.toOpenPartialHomeomorph Φ hΦ_deriv htop
  let Ψ : (Fin d → ℝ) × (Fin k → ℝ) → (σ → ℝ) := φ.symm
  have hΨ_zero : Ψ (0, 0) = x.val := by
    have h := hΦ_cdAt.localInverse_apply_image hΦ_deriv htop
    rwa [hΦ_x] at h
  have hΨ_an0 : AnalyticAt ℝ Ψ (0, 0) := by
    have hcd := hΦ_cdAt.to_localInverse hΦ_deriv htop
    rw [hΦ_x] at hcd
    exact hcd.analyticAt
  have hsrc_good : IsOpen (φ.source ∩ U_amb ∩ {z : σ → ℝ | eval z g ≠ 0}) :=
    (φ.open_source.inter hU_amb).inter (isOpen_ne.preimage (continuous_eval g))
  have hx_good : x.val ∈ φ.source ∩ U_amb ∩ {z : σ → ℝ | eval z g ≠ 0} :=
    ⟨⟨hΦ_cdAt.mem_toOpenPartialHomeomorph_source hΦ_deriv htop, hx_amb⟩, hg_ne⟩
  have h0_tgt : ((0, 0) : (Fin d → ℝ) × (Fin k → ℝ)) ∈ φ.target := by
    rw [← hΦ_x]
    exact hΦ_cdAt.image_mem_toOpenPartialHomeomorph_target hΦ_deriv htop
  have hnhds : φ.target ∩ φ.symm ⁻¹' (φ.source ∩ U_amb ∩ {z : σ → ℝ | eval z g ≠ 0}) ∩
      {p | AnalyticAt ℝ Ψ p} ∈ 𝓝 ((0, 0) : (Fin d → ℝ) × (Fin k → ℝ)) := by
    refine Filter.inter_mem ?_ hΨ_an0.eventually_analyticAt
    refine IsOpen.mem_nhds ?_ ⟨h0_tgt, by
      rw [Set.mem_preimage, show φ.symm (0, 0) = x.val from hΨ_zero]
      exact hx_good⟩
    exact φ.continuousOn_invFun.isOpen_inter_preimage φ.open_target hsrc_good
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let B₁ : Set (Fin d → ℝ) := Metric.ball 0 r
  let B₂ : Set (Fin k → ℝ) := Metric.ball 0 r
  have hprod_ball : B₁ ×ˢ B₂ = Metric.ball ((0, 0) : (Fin d → ℝ) × (Fin k → ℝ)) r :=
    ball_prod_same (0 : Fin d → ℝ) (0 : Fin k → ℝ) r
  have hB_sub : B₁ ×ˢ B₂ ⊆
      φ.target ∩ φ.symm ⁻¹' (φ.source ∩ U_amb ∩ {z : σ → ℝ | eval z g ≠ 0}) ∩
        {p | AnalyticAt ℝ Ψ p} := hprod_ball.symm ▸ hr_sub
  let Ω : Set (σ → ℝ) := φ.source ∩ Φ ⁻¹' (B₁ ×ˢ B₂)
  have hΩ_open : IsOpen Ω :=
    φ.open_source.inter ((Metric.isOpen_ball.prod Metric.isOpen_ball).preimage hΦ_cd.continuous)
  have hx_Ω : x.val ∈ Ω :=
    ⟨hx_good.1.1, by
      rw [Set.mem_preimage, hΦ_x]
      exact ⟨Metric.mem_ball_self hr_pos, Metric.mem_ball_self hr_pos⟩⟩
  have hleft_Ω : ∀ z ∈ Ω, Ψ (Φ z) = z := fun z hz ↦ φ.left_inv hz.1
  have hright_B : ∀ p ∈ B₁ ×ˢ B₂, Φ (Ψ p) = p := fun p hp ↦ φ.right_inv (hB_sub hp).1.1
  have hΨ_maps : MapsTo Ψ (B₁ ×ˢ B₂) Ω := fun p hp ↦
    ⟨(hB_sub hp).1.2.1.1, by rw [Set.mem_preimage, hright_B p hp]; exact hp⟩
  have hΩ_sub_good : Ω ⊆ U_amb ∩ {z : σ → ℝ | eval z g ≠ 0} := fun z hz ↦ by
    have hp := (hB_sub hz.2).1.2
    rw [Set.mem_preimage, show φ.symm (Φ z) = z from hleft_Ω z hz] at hp
    exact ⟨hp.1.2, hp.2⟩
  have hBij : Set.BijOn Φ Ω (B₁ ×ˢ B₂) :=
    ⟨fun _ hz ↦ hz.2,
      fun z₁ hz₁ z₂ hz₂ heq ↦ by rw [← hleft_Ω z₁ hz₁, ← hleft_Ω z₂ hz₂, heq],
      fun p hp ↦ ⟨Ψ p, hΨ_maps hp, hright_B p hp⟩⟩
  have hY_iff : ∀ z ∈ Ω, z ∈ Y ↔ (Φ z).2 = 0 := fun z hz ↦ by
    rw [hcut z (hΩ_sub_good hz).2]
    exact ⟨fun h ↦ by ext i; exact h i, fun h i ↦ congrFun h i⟩
  let ρ : (σ → ℝ) → (σ → ℝ) := fun z ↦ Ψ ((Φ z).1, 0)
  have h0_B₂ : (0 : Fin k → ℝ) ∈ B₂ := Metric.mem_ball_self hr_pos
  have hproj_cd : ContDiff ℝ ⊤ (fun w : σ → ℝ ↦ ((Φ w).1, (0 : Fin k → ℝ))) :=
    ((ContinuousLinearMap.fst ℝ (Fin d → ℝ) (Fin k → ℝ)).contDiff.comp hΦ_cd).prodMk contDiff_const
  have hρ_an : AnalyticOnNhd ℝ ρ Ω := fun z hz ↦ by
    have hpB : ((Φ z).1, (0 : Fin k → ℝ)) ∈ B₁ ×ˢ B₂ := ⟨hz.2.1, h0_B₂⟩
    have hΨ_cdAt : ContDiffAt ℝ ⊤ Ψ ((Φ z).1, 0) := (hB_sub hpB).2.contDiffAt
    exact (hΨ_cdAt.comp z hproj_cd.contDiffAt).analyticAt
  have hρ_mem : ∀ z ∈ Ω, ρ z ∈ Y ∩ Ω := fun z hz ↦ by
    have hpB : ((Φ z).1, (0 : Fin k → ℝ)) ∈ B₁ ×ˢ B₂ := ⟨hz.2.1, h0_B₂⟩
    have hρΩ : ρ z ∈ Ω := hΨ_maps hpB
    exact ⟨(hY_iff (ρ z) hρΩ).mpr (by simp [ρ, hright_B _ hpB]), hρΩ⟩
  have hρ_id : ∀ z ∈ Y ∩ Ω, ρ z = z := fun z ⟨hzY, hzΩ⟩ ↦ by
    have h2 : (Φ z).2 = 0 := (hY_iff z hzΩ).mp hzY
    calc ρ z = Ψ ((Φ z).1, (Φ z).2) := by simp [ρ, h2]
      _ = Ψ (Φ z) := rfl
      _ = z := hleft_Ω z hzΩ
  exact ⟨Ω, r, L₁, f, Λ, Φ, Ψ, ρ, hΩ_open, hx_Ω, fun z hz ↦ (hΩ_sub_good hz).1, hr_pos,
    hfJ, hgen_eq, hΛ_apply, fun _ ↦ rfl, hΦ_an.mono (subset_univ _),
    fun p hp ↦ (hB_sub hp).2, hΦ_x, hΨ_zero, hBij, hleft_Ω, hright_B, hY_iff,
    hρ_an, hρ_mem, hρ_id⟩

/-- **Local real-analytic submanifold chart and local real-analytic retraction**: at any
nonsingular point `x` of a real algebraic set `Y ⊆ σ → ℝ` (`[Fintype σ]`) of local Krull dimension
`d = localKrullDim ℝ Y x` and codimension `k = Fintype.card σ - d`, and inside any ambient open
neighborhood `U_amb` of `x.1`, there exist an open neighborhood `Ω ⊆ U_amb` of `x.1`, `r > 0`,
mutually inverse real-analytic maps `Φ : Ω → B₁ ×ˢ B₂` and `Ψ : B₁ ×ˢ B₂ → Ω` (`B₁, B₂` open balls
of radius `r` around `0`) with `Φ x.1 = (0, 0)` straightening `Y ∩ Ω` to `{z ∈ Ω | (Φ z).2 = 0}`,
and a real-analytic retraction `ρ : Ω → Y ∩ Ω` fixing `Y ∩ Ω` pointwise. -/
theorem IsNonsingularAt.exists_analytic_submanifold_chart
    {σ : Type*} [Fintype σ] {Y : Set (σ → ℝ)} (hY : IsAlgebraicSet ℝ Y)
    {x : Y} (hx : IsNonsingularAt ℝ Y x)
    {U_amb : Set (σ → ℝ)} (hU_amb : IsOpen U_amb) (hx_amb : x.val ∈ U_amb) :
    let d := localKrullDim ℝ Y x
    let k := Fintype.card σ - d
    ∃ (Ω : Set (σ → ℝ)) (r : ℝ)
      (Φ : (σ → ℝ) → (Fin d → ℝ) × (Fin k → ℝ))
      (Ψ : (Fin d → ℝ) × (Fin k → ℝ) → (σ → ℝ))
      (ρ : (σ → ℝ) → (σ → ℝ)),
      IsOpen Ω ∧ x.val ∈ Ω ∧ Ω ⊆ U_amb ∧ 0 < r ∧
      AnalyticOnNhd ℝ Φ Ω ∧
      AnalyticOnNhd ℝ Ψ (Metric.ball 0 r ×ˢ Metric.ball 0 r) ∧
      Φ x.val = (0, 0) ∧ Ψ (0, 0) = x.val ∧
      Set.BijOn Φ Ω (Metric.ball 0 r ×ˢ Metric.ball 0 r) ∧
      (∀ z ∈ Ω, Ψ (Φ z) = z) ∧
      (∀ p ∈ Metric.ball 0 r ×ˢ Metric.ball 0 r, Φ (Ψ p) = p) ∧
      (∀ z ∈ Ω, z ∈ Y ↔ (Φ z).2 = 0) ∧
      AnalyticOnNhd ℝ ρ Ω ∧
      (∀ z ∈ Ω, ρ z ∈ Y ∩ Ω) ∧
      (∀ z ∈ Y ∩ Ω, ρ z = z) := by
  obtain ⟨Ω, r, _, _, _, Φ, Ψ, ρ, hΩ, hxΩ, hsub, hr, _, _, _, _, hΦan, hΨan, hΦ0, hΨ0,
    hBij, hL, hR, hYiff, hρan, hρmem, hρid⟩ :=
    exists_master_analytic_chart hY hx hU_amb hx_amb
  exact ⟨Ω, r, Φ, Ψ, ρ, hΩ, hxΩ, hsub, hr, hΦan, hΨan, hΦ0, hΨ0, hBij, hL, hR, hYiff,
    hρan, hρmem, hρid⟩

private noncomputable def scaleBallHomeomorph {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {r : ℝ} (hr : 0 < r) : Metric.ball (0 : E) r ≃ₜ Metric.ball (0 : E) 1 where
  toFun u := ⟨r⁻¹ • u.val, by
    have hu : ‖u.val‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using u.property
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_lt_iff₀ hr, mul_one]
    exact hu⟩
  invFun v := ⟨r • v.val, by
    have hv : ‖v.val‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using v.property
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    linarith [mul_lt_mul_of_pos_left hv hr]⟩
  left_inv u := Subtype.ext (smul_inv_smul₀ hr.ne' u.val)
  right_inv v := Subtype.ext (inv_smul_smul₀ hr.ne' v.val)
  continuous_toFun := (continuous_const.smul continuous_subtypeVal).subtype_mk _
  continuous_invFun := (continuous_const.smul continuous_subtypeVal).subtype_mk _

private lemma exists_open_nhds_homeomorph_ball_in {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)}
    (hY : IsAlgebraicSet ℝ Y) {x : Y} (hx : IsNonsingularAt ℝ Y x)
    {U_amb : Set (σ → ℝ)} (hU_amb : IsOpen U_amb) (hx_amb : x.val ∈ U_amb) :
    ∃ (W : Set Y) (hxW : x ∈ W) (e : W ≃ₜ Metric.ball (0 : Fin (localKrullDim ℝ Y x) → ℝ) 1),
      IsOpen W ∧ W ⊆ Subtype.val ⁻¹' U_amb ∧ (e ⟨x, hxW⟩).val = 0 := by
  cases nonempty_fintype σ
  obtain ⟨Ω, r, Φ, Ψ, _, hΩ, hxΩ, hsub, hr, hΦan, hΨan, hΦ0, _, hBij, hL, hR, hYiff, _, _, _⟩ :=
    hx.exists_analytic_submanifold_chart hY hU_amb hx_amb
  let d := localKrullDim ℝ Y x
  let B₁ : Set (Fin d → ℝ) := Metric.ball 0 r
  let B₂ : Set (Fin (Fintype.card σ - d) → ℝ) := Metric.ball 0 r
  have h0B₂ : (0 : Fin (Fintype.card σ - d) → ℝ) ∈ B₂ := Metric.mem_ball_self hr
  let W : Set Y := Subtype.val ⁻¹' Ω
  have hWopen : IsOpen W := hΩ.preimage continuous_subtypeVal
  have toB₁ : ∀ y : W, (Φ y.val.val).1 ∈ B₁ := fun y ↦ (hBij.mapsTo y.property).1
  have fromB₁_memΩ : ∀ u : B₁, Ψ (u.val, 0) ∈ Ω := fun u ↦ by
    have hp : (u.val, (0 : Fin (Fintype.card σ - d) → ℝ)) ∈ B₁ ×ˢ B₂ := ⟨u.property, h0B₂⟩
    obtain ⟨z, hzΩ, hΦz⟩ := hBij.surjOn hp
    rwa [← hΦz, hL z hzΩ]
  have fromB₁_memY : ∀ u : B₁, Ψ (u.val, 0) ∈ Y := fun u ↦ by
    have hp : (u.val, (0 : Fin (Fintype.card σ - d) → ℝ)) ∈ B₁ ×ˢ B₂ := ⟨u.property, h0B₂⟩
    exact (hYiff _ (fromB₁_memΩ u)).mpr (congrArg Prod.snd (hR _ hp))
  let eW : W ≃ₜ B₁ :=
    { toFun := fun y ↦ ⟨(Φ y.val.val).1, toB₁ y⟩
      invFun := fun u ↦ ⟨⟨Ψ (u.val, 0), fromB₁_memY u⟩, fromB₁_memΩ u⟩
      left_inv := fun y ↦ Subtype.ext <| Subtype.ext <| by
        have h2 : (Φ y.val.val).2 = 0 := (hYiff y.val.val y.property).mp y.val.property
        calc Ψ ((Φ y.val.val).1, 0) = Ψ ((Φ y.val.val).1, (Φ y.val.val).2) := by rw [h2]
          _ = Ψ (Φ y.val.val) := rfl
          _ = y.val.val := hL y.val.val y.property
      right_inv := fun u ↦ Subtype.ext (congrArg Prod.fst
        (hR (u.val, (0 : Fin (Fintype.card σ - d) → ℝ)) ⟨u.property, h0B₂⟩))
      continuous_toFun := by
        refine (continuous_fst.comp ?_).subtype_mk _
        exact hΦan.continuousOn.comp_continuous (continuous_subtypeVal.comp continuous_subtypeVal)
          fun y ↦ y.property
      continuous_invFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
        exact hΨan.continuousOn.comp_continuous (continuous_subtypeVal.prodMk continuous_const)
          fun u ↦ ⟨u.property, h0B₂⟩ }
  refine ⟨W, hxΩ, eW.trans (scaleBallHomeomorph hr), hWopen, fun _ hy ↦ hsub hy, ?_⟩
  change r⁻¹ • (Φ x.val).1 = 0
  rw [hΦ0]; simp

/-- Every nonsingular point `x` of a real algebraic set `Y ⊆ σ → ℝ` (`[Finite σ]`) admits an open
neighborhood in `Y` homeomorphic to `Metric.ball (0 : Fin (localKrullDim ℝ Y x) → ℝ) 1`. -/
theorem IsNonsingularAt.exists_nhds_homeomorph_ball
    {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)} (hY : IsAlgebraicSet ℝ Y)
    {x : Y} (hx : IsNonsingularAt ℝ Y x) :
    ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧
      Nonempty (W ≃ₜ Metric.ball (0 : Fin (localKrullDim ℝ Y x) → ℝ) 1) := by
  obtain ⟨W, hxW, e, hW, _, _⟩ := exists_open_nhds_homeomorph_ball_in hY hx isOpen_univ (mem_univ _)
  exact ⟨W, hW, hxW, ⟨e⟩⟩

/-- Euclidean `L²`-ball form of `IsNonsingularAt.exists_nhds_homeomorph_ball`: every nonsingular
point `x : Y` (`[Finite σ]`) admits an open neighborhood in `Y` homeomorphic to
`Metric.ball (0 : EuclideanSpace ℝ (Fin (localKrullDim ℝ Y x))) 1`. -/
theorem IsNonsingularAt.exists_nhds_homeomorph_euclidean_ball
    {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)} (hY : IsAlgebraicSet ℝ Y)
    {x : Y} (hx : IsNonsingularAt ℝ Y x) :
    ∃ W : Set Y, IsOpen W ∧ x ∈ W ∧
      Nonempty (W ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (localKrullDim ℝ Y x))) 1) := by
  let d := localKrullDim ℝ Y x
  obtain ⟨W₀, hxW₀, e₀, hW₀, _, he₀_zero⟩ :=
    exists_open_nhds_homeomorph_ball_in hY hx isOpen_univ (mem_univ _)
  let eEuc : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let U_euc : Set (EuclideanSpace ℝ (Fin d)) := eEuc ⁻¹' Metric.ball 0 1
  have hU_open : IsOpen U_euc := Metric.isOpen_ball.preimage eEuc.continuous
  have h0_U : (0 : EuclideanSpace ℝ (Fin d)) ∈ U_euc := by
    simp [U_euc, Metric.mem_ball]
  obtain ⟨r, hr, hr_sub⟩ := Metric.isOpen_iff.mp hU_open 0 h0_U
  let S₀ : Set W₀ := {y : W₀ | eEuc.symm (e₀ y).val ∈ Metric.ball 0 r}
  have hS₀_open : IsOpen S₀ :=
    Metric.isOpen_ball.preimage (eEuc.symm.continuous.comp
      (continuous_subtypeVal.comp e₀.continuous))
  have hx_S₀ : (⟨x, hxW₀⟩ : W₀) ∈ S₀ := by
    change eEuc.symm (e₀ ⟨x, hxW₀⟩).val ∈ Metric.ball 0 r
    rw [he₀_zero, map_zero]
    exact Metric.mem_ball_self hr
  let W : Set Y := Subtype.val '' S₀
  have hW_open : IsOpen W := hW₀.isOpenMap_subtypeVal S₀ hS₀_open
  have hxW : x ∈ W := ⟨⟨x, hxW₀⟩, hx_S₀, rfl⟩
  have hW_sub : W ⊆ W₀ := by rintro _ ⟨y, _, rfl⟩; exact y.property
  have toBall : ∀ y : W,
      eEuc.symm (e₀ ⟨y.val, hW_sub y.property⟩).val ∈ Metric.ball 0 r := fun y ↦ by
    obtain ⟨y', hy', heq⟩ := y.property
    exact (Subtype.ext heq : y' = ⟨y.val, hW_sub y.property⟩) ▸ hy'
  have fromBall_memB1 : ∀ u : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      eEuc u.val ∈ Metric.ball (0 : Fin d → ℝ) 1 := fun u ↦ hr_sub u.property
  have fromBall_memW : ∀ u : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r,
      (e₀.symm ⟨eEuc u.val, fromBall_memB1 u⟩).val ∈ W := fun u ↦
    ⟨e₀.symm ⟨eEuc u.val, fromBall_memB1 u⟩, by
      change eEuc.symm (e₀ (e₀.symm ⟨eEuc u.val, fromBall_memB1 u⟩)).val ∈ Metric.ball 0 r
      simp [u.property], rfl⟩
  let eW : W ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r :=
    { toFun := fun y ↦ ⟨eEuc.symm (e₀ ⟨y.val, hW_sub y.property⟩).val, toBall y⟩
      invFun := fun u ↦ ⟨(e₀.symm ⟨eEuc u.val, fromBall_memB1 u⟩).val, fromBall_memW u⟩
      left_inv := fun y ↦ Subtype.ext <| by
        let u₀ : Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r :=
          ⟨eEuc.symm (e₀ ⟨y.val, hW_sub y.property⟩).val, toBall y⟩
        change (e₀.symm ⟨eEuc u₀.val, fromBall_memB1 u₀⟩).val = y.val
        have h1 : (⟨eEuc u₀.val, fromBall_memB1 u₀⟩ : Metric.ball (0 : Fin d → ℝ) 1) =
            e₀ ⟨y.val, hW_sub y.property⟩ := Subtype.ext (eEuc.apply_symm_apply _)
        rw [h1, e₀.symm_apply_apply]
      right_inv := fun u ↦ Subtype.ext <| by
        change eEuc.symm (e₀ (e₀.symm ⟨eEuc u.val, fromBall_memB1 u⟩)).val = u.val
        simp
      continuous_toFun :=
        (eEuc.symm.continuous.comp (continuous_subtypeVal.comp
          (e₀.continuous.comp (continuous_inclusion hW_sub)))).subtype_mk _
      continuous_invFun :=
        (continuous_subtypeVal.comp (e₀.symm.continuous.comp
          ((eEuc.continuous.comp continuous_subtypeVal).subtype_mk _))).subtype_mk _ }
  exact ⟨W, hW_open, hxW, ⟨eW.trans (scaleBallHomeomorph hr)⟩⟩

/-- Every nonsingular real algebraic set `Y ⊆ σ → ℝ` (`[Finite σ]`) is locally path-connected. -/
theorem IsNonsingular.locallyPathConnectedSpace
    {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)}
    (hY : IsAlgebraicSet ℝ Y) (hYns : IsNonsingular ℝ Y) :
    LocallyPathConnectedSpace Y := by
  refine LocallyPathConnectedSpace.mk fun x ↦ ?_
  refine Filter.HasBasis.mk fun N ↦
    ⟨fun hN ↦ ?_, fun ⟨W, ⟨hWnhds, _⟩, hWN⟩ ↦ mem_of_superset hWnhds hWN⟩
  obtain ⟨U_amb, hU_amb, hx_amb, hU_sub⟩ :
      ∃ U_amb : Set (σ → ℝ), IsOpen U_amb ∧ x.val ∈ U_amb ∧ Subtype.val ⁻¹' U_amb ⊆ N := by
    obtain ⟨V, hVN, hVopen, hxV⟩ := mem_nhds_iff.mp hN
    obtain ⟨U_amb, hU_amb, rfl⟩ := isOpen_induced_iff.mp hVopen
    exact ⟨U_amb, hU_amb, hxV, hVN⟩
  obtain ⟨W, hxW, e, hWopen, hWU, _⟩ :=
    exists_open_nhds_homeomorph_ball_in hY (hYns x) hU_amb hx_amb
  have hball_pc : IsPathConnected (Metric.ball (0 : Fin (localKrullDim ℝ Y x) → ℝ) 1) :=
    (convex_ball (0 : Fin (localKrullDim ℝ Y x) → ℝ) 1).isPathConnected
      ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hW_pc : IsPathConnected W := by
    rw [isPathConnected_iff_pathConnectedSpace]
    have : PathConnectedSpace (Metric.ball (0 : Fin (localKrullDim ℝ Y x) → ℝ) 1) :=
      isPathConnected_iff_pathConnectedSpace.mp hball_pc
    exact e.symm.surjective.pathConnectedSpace e.symm.continuous
  exact ⟨W, ⟨hWopen.mem_nhds hxW, hW_pc⟩, hWU.trans hU_sub⟩

/-- Every nonsingular real algebraic set `Y ⊆ σ → ℝ` (`[Finite σ]`) is locally connected. -/
theorem IsNonsingular.locallyConnectedSpace
    {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)}
    (hY : IsAlgebraicSet ℝ Y) (hYns : IsNonsingular ℝ Y) :
    LocallyConnectedSpace Y := by
  have := hYns.locallyPathConnectedSpace hY
  infer_instance

private lemma pathConnectedSpace_iff_connectedSpace_of_loc {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] : PathConnectedSpace X ↔ ConnectedSpace X :=
  pathConnectedSpace_iff_connectedSpace

/-- On a nonsingular real algebraic set `Y ⊆ σ → ℝ` (`[Finite σ]`), path-connectedness coincides
with connectedness. -/
theorem IsNonsingular.pathConnectedSpace_iff_connectedSpace
    {σ : Type*} [Finite σ] {Y : Set (σ → ℝ)}
    (hY : IsAlgebraicSet ℝ Y) (hYns : IsNonsingular ℝ Y) :
    PathConnectedSpace Y ↔ ConnectedSpace Y := by
  have := hYns.locallyPathConnectedSpace hY
  exact pathConnectedSpace_iff_connectedSpace_of_loc

end LocalAnalyticCharts

/-! ### 2. Euclidean density of nonempty Zariski-open subsets -/

section ZariskiOpenEuclideanDensity

open scoped Pointwise

private lemma mem_closed_of_finite_compl {α : Type*} [TopologicalSpace α] {Y : Set α}
    (hY : IsClosed Y) {γ : ℝ → α} (hγ : Continuous γ) {S : Set ℝ} (hS : S.Finite)
    (hmem : ∀ t ∉ S, γ t ∈ Y) : ∀ t : ℝ, γ t ∈ Y := by
  intro t₀
  by_contra ht₀
  have hopen : IsOpen ((γ ⁻¹' Y)ᶜ) := (hY.preimage hγ).isOpen_compl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t₀ ht₀
  have hIoo_sub : Set.Ioo t₀ (t₀ + ε) ⊆ S := fun t ht ↦ by
    have ht_ball : t ∈ Metric.ball t₀ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      linarith [ht.2]
    by_contra htS
    exact hball ht_ball (hmem t htS)
  exact (Set.Ioo_infinite (lt_add_of_pos_right t₀ hε)) (hS.subset hIoo_sub)

private lemma polynomial_eq_zero_of_bound_pow :
    ∀ (m : ℕ) {p : Polynomial ℝ},
      (∀ k : ℕ, m ≤ k → p.coeff k = 0) →
      (∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ t : ℝ, |t| < δ → |p.eval t| ≤ B * |t| ^ m) →
      p = 0
  | 0, p, hdeg, _ => by ext k; simpa using hdeg k (Nat.zero_le k)
  | m + 1, p, hdeg, ⟨δ, B, hδ, hB, hbnd⟩ => by
    have hp0_le : |p.eval 0| ≤ 0 := by
      simpa [zero_pow (Nat.succ_ne_zero m)] using hbnd 0 (by simpa using hδ)
    have hp0 : p.IsRoot 0 := abs_nonpos_iff.mp hp0_le
    have hdvd : Polynomial.X ∣ p := by
      simpa using Polynomial.dvd_iff_isRoot.mpr hp0
    obtain ⟨q, rfl⟩ := hdvd
    have hq_deg : ∀ k : ℕ, m ≤ k → q.coeff k = 0 := fun k hk ↦ by
      rw [← Polynomial.coeff_X_mul q k]
      exact hdeg (k + 1) (Nat.add_le_add_right hk 1)
    have hq_away : ∀ t : ℝ, t ≠ 0 → |t| < δ → |q.eval t| ≤ B * |t| ^ m := fun t ht0 htδ ↦ by
      have ht_pos : 0 < |t| := abs_pos.mpr ht0
      have hmul : |t| * |q.eval t| ≤ |t| * (B * |t| ^ m) := by
        calc |t| * |q.eval t|
            = |(Polynomial.X * q).eval t| := by simp [abs_mul]
          _ ≤ B * |t| ^ (m + 1) := hbnd t htδ
          _ = |t| * (B * |t| ^ m) := by rw [pow_succ']; ring
      exact le_of_mul_le_mul_left hmul ht_pos
    have hq0 : |q.eval 0| ≤ B * |(0 : ℝ)| ^ m := by
      have hclosed : IsClosed {t : ℝ | |q.eval t| ≤ B * |t| ^ m} :=
        isClosed_le q.continuous.abs (continuous_const.mul (continuous_abs.pow m))
      have hopen_ball : Metric.ball (0 : ℝ) δ ∩ ({(0 : ℝ)}ᶜ) ⊆
          {t : ℝ | |q.eval t| ≤ B * |t| ^ m} := fun t ⟨htB, ht0⟩ ↦
        hq_away t ht0 (by simpa [Metric.mem_ball, Real.dist_eq] using htB)
      have h0_cl : (0 : ℝ) ∈ closure (Metric.ball (0 : ℝ) δ ∩ ({(0 : ℝ)}ᶜ)) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        let t₁ := min (δ / 2) (ε / 2)
        have ht₁_pos : 0 < t₁ := lt_min (half_pos hδ) (half_pos hε)
        refine ⟨t₁, ⟨?_, ne_of_gt ht₁_pos⟩, ?_⟩
        · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
        · rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos ht₁_pos]
          exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
      exact hclosed.closure_subset_iff.mpr hopen_ball h0_cl
    have hq_all : ∀ t : ℝ, |t| < δ → |q.eval t| ≤ B * |t| ^ m := fun t htδ ↦ by
      by_cases ht0 : t = 0
      · subst ht0; exact hq0
      · exact hq_away t ht0 htδ
    rw [polynomial_eq_zero_of_bound_pow m hq_deg ⟨δ, B, hδ, hB, hq_all⟩, mul_zero]

private lemma mvPolynomial_eq_zero_of_bound_pow {d m : ℕ} {T : MvPolynomial (Fin d) ℝ}
    (hdeg : ∀ β ∈ T.support, (∑ j : Fin d, β j) < m)
    (hbnd : ∃ δ B : ℝ, 0 < δ ∧ 0 ≤ B ∧ ∀ w : Fin d → ℝ, ‖w‖ < δ → |eval w T| ≤ B * ‖w‖ ^ m) :
    T = 0 := by
  obtain ⟨δ, B, hδ, hB, hT⟩ := hbnd
  refine MvPolynomial.funext fun v ↦ ?_
  let g : Fin d → Polynomial ℝ := fun j ↦ Polynomial.C (v j) * Polynomial.X
  let p : Polynomial ℝ := aeval g T
  have hp_eval_gen : ∀ (t : ℝ) (Q_poly : MvPolynomial (Fin d) ℝ),
      (aeval g Q_poly).eval t = eval (t • v) Q_poly := fun t Q_poly ↦ by
    induction Q_poly using MvPolynomial.induction_on with
    | C c => simp
    | add q₁ q₂ h₁ h₂ => rw [map_add, Polynomial.eval_add, map_add, h₁, h₂]
    | mul_X q j hq =>
      rw [map_mul, Polynomial.eval_mul, map_mul, hq]
      simp only [g, aeval_X, eval_X, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Pi.smul_apply, smul_eq_mul]
      ring
  have hp_deg : ∀ k : ℕ, m ≤ k → p.coeff k = 0 := fun k hk ↦ by
    have hT_sum : p = ∑ β ∈ T.support, aeval g (monomial β (T.coeff β)) := by
      conv_lhs => rw [show p = aeval g T from rfl, T.as_sum, map_sum]
    rw [hT_sum, ← Polynomial.lcoeff_apply k, map_sum]
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    rw [Polynomial.lcoeff_apply]
    have hmono : aeval g (monomial β (T.coeff β)) =
        Polynomial.C (T.coeff β * ∏ j : Fin d, v j ^ β j) *
          Polynomial.X ^ (∑ j : Fin d, β j) := by
      rw [aeval_monomial, Polynomial.algebraMap_eq,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      have hprod : ∏ j : Fin d, (Polynomial.C (v j) * Polynomial.X) ^ β j =
          Polynomial.C (∏ j : Fin d, v j ^ β j) * Polynomial.X ^ (∑ j : Fin d, β j) := by
        simp_rw [mul_pow, ← Polynomial.C.map_pow]
        rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
      rw [hprod, ← mul_assoc, ← Polynomial.C_mul]
    rw [hmono, Polynomial.coeff_C_mul_X_pow]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt (lt_of_lt_of_le (hdeg β hβ) hk))
  let δ' : ℝ := δ / (‖v‖ + 1)
  have hδ'_pos : 0 < δ' := div_pos hδ (by positivity)
  have hp_bnd : ∀ t : ℝ, |t| < δ' → |p.eval t| ≤ (B * ‖v‖ ^ m) * |t| ^ m := fun t ht ↦ by
    have htv_lt : ‖t • v‖ < δ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |t| * ‖v‖ ≤ |t| * (‖v‖ + 1) := by gcongr; linarith
        _ < δ' * (‖v‖ + 1) := mul_lt_mul_of_pos_right ht (by positivity)
        _ = δ := div_mul_cancel₀ δ (by positivity)
    rw [show p.eval t = eval (t • v) T from hp_eval_gen t T]
    calc |eval (t • v) T| ≤ B * ‖t • v‖ ^ m := hT (t • v) htv_lt
      _ = (B * ‖v‖ ^ m) * |t| ^ m := by rw [norm_smul, Real.norm_eq_abs, mul_pow]; ring
  have hp0 : p = 0 :=
    polynomial_eq_zero_of_bound_pow m hp_deg ⟨δ', B * ‖v‖ ^ m, hδ'_pos, by positivity, hp_bnd⟩
  have h1 : p.eval 1 = eval ((1 : ℝ) • v) T := hp_eval_gen 1 T
  rw [one_smul, hp0, Polynomial.eval_zero] at h1
  simpa using h1.symm

private lemma range_pow_exists_monomial {R : Type*} [CommSemiring R] {d : ℕ}
    {σ : Type*} (φ : MvPolynomial σ ℝ →+* R) (u : Fin d → MvPolynomial σ ℝ) :
    ∀ (m : ℕ) {g : R}, g ∈ (Set.range fun j : Fin d ↦ φ (u j)) ^ m →
      ∃ β : Fin d →₀ ℕ, (∑ j : Fin d, β j) = m ∧ g = φ (aeval u (monomial β (1 : ℝ)))
  | 0, _, hg => by
    rcases Set.mem_one.mp (by simpa using hg) with rfl
    exact ⟨0, by simp, by simp⟩
  | m + 1, _, hg => by
    rw [pow_succ'] at hg
    rcases Set.mem_mul.mp hg with ⟨_, ⟨j₀, rfl⟩, b, hb, rfl⟩
    obtain ⟨β', hβ'_sum, rfl⟩ := range_pow_exists_monomial φ u m hb
    refine ⟨Finsupp.single j₀ 1 + β', ?_, ?_⟩
    · simp [add_apply, Finset.sum_add_distrib, hβ'_sum, Nat.add_comm]
    · dsimp only
      calc φ (u j₀) * φ (aeval u (monomial β' (1 : ℝ)))
          = φ (aeval u (X j₀ : MvPolynomial (Fin d) ℝ) * aeval u (monomial β' (1 : ℝ))) := by
            rw [aeval_X, map_mul]
        _ = φ (aeval u ((X j₀ : MvPolynomial (Fin d) ℝ) * monomial β' (1 : ℝ))) := by
            rw [← map_mul]
        _ = φ (aeval u (monomial (Finsupp.single j₀ 1 + β') (1 : ℝ))) := by
          rw [X, monomial_mul_monomial, one_mul]

private lemma mem_vanishingIdeal_of_eqOn_zero_nhds {σ : Type*} [Finite σ]
    {Y : Set (σ → ℝ)} (hY : IsAlgebraicSet ℝ Y) (hYirr : IsZariskiIrreducible Y)
    {x : Y} (hx : IsNonsingularAt ℝ Y x) {U_amb : Set (σ → ℝ)}
    (hU_amb : IsOpen U_amb) (hx_amb : x.val ∈ U_amb) {P : MvPolynomial σ ℝ}
    (hP_zero : ∀ z ∈ Y ∩ U_amb, eval z P = 0) :
    P ∈ vanishingIdeal ℝ Y := by
  classical
  cases nonempty_fintype σ
  let d := localKrullDim ℝ Y x
  let k := Fintype.card σ - d
  obtain ⟨Ω, r, L₁, f, Λ, Φ, Ψ, _, _, _, hΩ_sub, hr_pos, hfJ, hgen_eq, hΛ_apply,
    hΦ_def, _, hΨ_an, _, hΨ_zero, hBij, hleft_Ω, hright_B, hY_iff, _, _, _⟩ :=
    exists_master_analytic_chart hY hx hU_amb hx_amb
  let M : Ideal (MvPolynomial σ ℝ) := pointVanishingIdeal x.val
  let A := Localization.AtPrime M
  let α : MvPolynomial σ ℝ →+* A := algebraMap (MvPolynomial σ ℝ) A
  let JA : Ideal A := (vanishingIdeal ℝ Y).map α
  let Q := A ⧸ JA
  let π : A →+* Q := Ideal.Quotient.mk JA
  let u : Fin d → MvPolynomial σ ℝ :=
    fun j ↦ ∑ t : σ, C (L₁ (Pi.single t 1) j) * (X t - C (x.val t))
  have hu_eval : ∀ (z : σ → ℝ) (j : Fin d), eval z (u j) = L₁ (z - x.val) j := fun z j ↦ by
    have hz_decomp : z - x.val = ∑ t : σ, (z t - x.val t) • Pi.single t (1 : ℝ) := by
      ext t₀; simp [Finset.sum_apply, Pi.single_apply]
    calc eval z (u j) = ∑ t : σ, L₁ (Pi.single t 1) j * (z t - x.val t) := by simp [u]
      _ = (∑ t : σ, (z t - x.val t) • L₁ (Pi.single t 1)) j := by simp [Finset.sum_apply, mul_comm]
      _ = L₁ (z - x.val) j := by rw [hz_decomp, map_sum]; simp_rw [map_smul]
  have hu_mem : ∀ j : Fin d, u j ∈ M := fun j ↦ by
    change eval x.val (u j) = 0; rw [hu_eval]; simp
  have hM_sub : M ≤ Ideal.span (Set.range u) ⊔ Ideal.span (Set.range f) ⊔ M ^ 2 := by
    change pointVanishingIdeal x.val ≤ _
    rw [pointVanishingIdeal_eq_span_sub_C x.val, Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    let c : Fin d → ℝ := fun j ↦ Λ.symm (Pi.single j 1, 0) s
    let b : Fin k → ℝ := fun i ↦ Λ.symm (0, Pi.single i 1) s
    let Lf_poly : Fin k → MvPolynomial σ ℝ :=
      fun i ↦ ∑ t : σ, C (eval x.val (pderiv t (f i))) * (X t - C (x.val t))
    have hf_taylor : ∀ i : Fin k, f i - Lf_poly i ∈ M ^ 2 := fun i ↦ by
      have hfx0 : eval x.val (f i) = 0 := by
        simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp (hfJ i) x.val x.property
      simpa [Lf_poly, hfx0] using mem_pointVanishingIdeal_sq_taylor x.val (f i)
    have hcoeff : ∀ t : σ,
        (∑ j : Fin d, c j * L₁ (Pi.single t 1) j) +
          (∑ i : Fin k, b i * eval x.val (pderiv t (f i))) =
        (Pi.single t (1 : ℝ) : σ → ℝ) s := fun t ↦ by
      let v : σ → ℝ := Pi.single t 1
      let w := Λ v
      have hw1 : w.1 = L₁ v := congrArg Prod.fst (hΛ_apply v)
      have hw2 : ∀ i : Fin k, w.2 i = eval x.val (pderiv t (f i)) := fun i ↦ by
        have h := congrFun (congrArg Prod.snd (hΛ_apply v)) i
        simpa [v, Matrix.mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Pi.single_apply] using h
      have hw_decomp : w =
          (∑ j : Fin d, w.1 j • (Pi.single j (1 : ℝ), (0 : Fin k → ℝ))) +
            (∑ i : Fin k, w.2 i • ((0 : Fin d → ℝ), Pi.single i (1 : ℝ))) := by
        ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      have hsymm := congrFun (congrArg Λ.symm hw_decomp) s
      rw [Λ.symm_apply_apply v] at hsymm
      simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hsymm
      change _ = v s
      rw [hsymm]
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ by rw [hw1]; ring
      · exact Finset.sum_congr rfl fun i _ ↦ by rw [hw2 i]; ring
    have hlin_id : X s - C (x.val s) =
        (∑ j : Fin d, C (c j) * u j) + (∑ i : Fin k, C (b i) * Lf_poly i) := by
      have h1 : ∑ j : Fin d, C (c j) * u j =
          ∑ t : σ, (∑ j : Fin d, C (c j * L₁ (Pi.single t 1) j)) * (X t - C (x.val t)) := by
        simp only [u, Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]; exact Finset.sum_comm
      have h2 : ∑ i : Fin k, C (b i) * Lf_poly i =
          ∑ t : σ, (∑ i : Fin k, C (b i * eval x.val (pderiv t (f i)))) * (X t - C (x.val t)) := by
        simp only [Lf_poly, Finset.mul_sum, Finset.sum_mul, map_mul, mul_assoc]
        exact Finset.sum_comm
      rw [h1, h2, ← Finset.sum_add_distrib]
      simp_rw [← add_mul]
      have h3 : ∑ t : σ,
          ((∑ j : Fin d, C (c j * L₁ (Pi.single t 1) j)) +
            (∑ i : Fin k, C (b i * eval x.val (pderiv t (f i))))) * (X t - C (x.val t)) =
          ∑ t : σ, C ((Pi.single t (1 : ℝ) : σ → ℝ) s) * (X t - C (x.val t)) :=
        Finset.sum_congr rfl fun t _ ↦ by rw [← map_sum, ← map_sum, ← map_add, hcoeff t]
      rw [h3, Finset.sum_eq_single s]
      · simp
      · intro t _ hts; simp [Pi.single_eq_of_ne (Ne.symm hts)]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    have hdecomp : X s - C (x.val s) =
        (∑ j : Fin d, C (c j) * u j) + (∑ i : Fin k, C (b i) * f i) -
          ∑ i : Fin k, C (b i) * (f i - Lf_poly i) := by
      rw [hlin_id]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
    dsimp only
    rw [hdecomp]
    have hu_part : (∑ j : Fin d, C (c j) * u j) ∈ Ideal.span (Set.range u) :=
      Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    have hf_part : (∑ i : Fin k, C (b i) * f i) ∈ Ideal.span (Set.range f) :=
      Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
    have hr_part : (∑ i : Fin k, C (b i) * (f i - Lf_poly i)) ∈ M ^ 2 :=
      Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (hf_taylor i)
    exact Submodule.sub_mem _
      (Submodule.mem_sup_left (Submodule.add_mem_sup hu_part hf_part))
      (Submodule.mem_sup_right hr_part)
  let mA : Ideal A := IsLocalRing.maximalIdeal A
  have hmA_eq : M.map α = mA := Localization.AtPrime.map_eq_maximalIdeal
  let UA : Ideal A := (Ideal.span (Set.range u)).map α
  have hmA_jac : mA ≤ Ring.jacobson A := fun a ha ↦
    Ring.mem_jacobson_iff.mpr fun y ↦ by
      by_contra hnu
      have hmem : a * y + 1 ∈ mA := (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hnu)
      have h1 : (1 : A) ∈ mA := by
        simpa using Ideal.sub_mem mA hmem (Ideal.mul_mem_right y mA ha)
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
        (Ideal.eq_top_of_isUnit_mem mA h1 isUnit_one)
  have hmA_le_nak : mA ≤ UA ⊔ JA := by
    refine Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian mA) hmA_jac ?_
    have hmap := Ideal.map_mono (f := α) hM_sub
    rw [Ideal.map_sup, Ideal.map_sup, Ideal.map_pow, hmA_eq, ← hgen_eq, sq, ← smul_eq_mul] at hmap
    exact hmap
  have hJA_le_mA : JA ≤ mA := by
    rw [← hmA_eq]
    refine Ideal.map_mono fun q hq ↦ ?_
    change eval x.val q = 0
    simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hq x.val x.property
  have hUA_le_mA : UA ≤ mA := by
    rw [← hmA_eq]
    exact Ideal.map_mono (Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hu_mem j))
  have hmA_eq_sup : mA = UA ⊔ JA := le_antisymm hmA_le_nak (sup_le hUA_le_mA hJA_le_mA)
  let mQ : Ideal Q := mA.map π
  have hmQ_span : mQ = Ideal.span (Set.range fun j : Fin d ↦ π (α (u j))) := by
    have h1 : mQ = (UA ⊔ JA).map π := by rw [← hmA_eq_sup]
    rw [h1, Ideal.map_sup, Ideal.map_quotient_self, sup_bot_eq, Ideal.map_map, Ideal.map_span]
    congr 1; ext q; simp [Set.mem_image, Set.mem_range]
  have hJA_ne_top : JA ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hJA_le_mA (IsLocalRing.maximalIdeal.isMaximal A).lt_top)
  have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hJA_ne_top
  have : IsLocalRing Q := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  have hmQ_ne_top : mQ ≠ ⊤ := by
    intro htop
    have h1 : (1 : Q) ∈ mQ := htop.symm ▸ Submodule.mem_top
    rw [Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective] at h1
    obtain ⟨a, ha_mA, ha1⟩ := h1
    have h1_mA : (1 : A) ∈ mA := by
      simpa using Ideal.add_mem mA (hJA_le_mA (Ideal.Quotient.eq.mp ha1.symm)) ha_mA
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
      (Ideal.eq_top_of_isUnit_mem mA h1_mA isUnit_one)
  have hres_field : ∀ c : Q, ∃ r₀ : ℝ, c - π (α (C r₀)) ∈ mQ := fun c ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
    obtain ⟨⟨R, s⟩, hz⟩ := IsLocalization.surj M.primeCompl z
    have hs_ne : eval x.val s.val ≠ 0 := s.property
    let r₀ : ℝ := eval x.val R / eval x.val s.val
    refine ⟨r₀, ?_⟩
    have hdiff_M : R - C r₀ * s.val ∈ M := by
      change eval x.val (R - C r₀ * s.val) = 0; simp [r₀, div_mul_cancel₀ _ hs_ne]
    let us : Aˣ := (IsLocalization.map_units A s).unit
    have hz_eq : z - α (C r₀) = α (R - C r₀ * s.val) * ↑us⁻¹ := by
      refine (IsLocalization.map_units A s).mul_right_inj.mp ?_
      have hunit : (↑us⁻¹ : A) * α s.val = 1 := us.inv_mul
      calc α s.val * (z - α (C r₀))
          = z * α s.val - α (C r₀ * s.val) := by rw [map_mul]; ring
        _ = α (R - C r₀ * s.val) := by rw [hz, map_sub]
        _ = α (R - C r₀ * s.val) * ((↑us⁻¹ : A) * α s.val) := by rw [hunit, mul_one]
        _ = α s.val * (α (R - C r₀ * s.val) * ↑us⁻¹) := by ring
    have hz_mA : z - α (C r₀) ∈ mA := by
      rw [← hmA_eq, hz_eq]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem α hdiff_M)
    rw [← map_sub]; exact Ideal.mem_map_of_mem π hz_mA
  have hhomog_step : ∀ (m : ℕ) {r_q : Q}, r_q ∈ mQ ^ m →
      ∃ H : MvPolynomial (Fin d) ℝ,
        (∀ β ∈ H.support, (∑ j : Fin d, β j) = m) ∧
        r_q - π (α (aeval u H)) ∈ mQ ^ (m + 1) := fun m r_q hr_q ↦ by
    rw [hmQ_span] at hr_q
    have hr_span : r_q ∈ Submodule.span Q ((Set.range fun j : Fin d ↦ π (α (u j))) ^ m) := by
      rwa [← Submodule.span_pow]
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr_span
    · intro g hg
      obtain ⟨β, hβ_sum, rfl⟩ := range_pow_exists_monomial (π.comp α) u m hg
      refine ⟨monomial β (1 : ℝ), fun β' hβ' ↦ ?_, ?_⟩
      · rwa [Finset.mem_singleton.mp (support_monomial_subset hβ')]
      · simp [RingHom.comp_apply, sub_self]
    · exact ⟨0, by simp, by simp⟩
    · rintro q₁ q₂ _ _ ⟨H₁, hH₁_deg, hH₁⟩ ⟨H₂, hH₂_deg, hH₂⟩
      refine ⟨H₁ + H₂, fun β hβ ↦ ?_, ?_⟩
      · rcases Finset.mem_union.mp (support_add hβ) with h1 | h2
        · exact hH₁_deg β h1
        · exact hH₂_deg β h2
      · convert Ideal.add_mem (mQ ^ (m + 1)) hH₁ hH₂ using 1; simp only [map_add]; ring
    · rintro c q₁ hq₁_span ⟨H₁, hH₁_deg, hH₁⟩
      obtain ⟨c₀, hc₀⟩ := hres_field c
      refine ⟨C c₀ * H₁, fun β hβ ↦ ?_, ?_⟩
      · rw [mem_support_iff, coeff_C_mul] at hβ
        exact hH₁_deg β (mem_support_iff.mpr (right_ne_zero_of_mul hβ))
      · have hq₁_m : q₁ ∈ mQ ^ m := by rwa [hmQ_span, Submodule.span_pow]
        have hH₁_m : π (α (aeval u H₁)) ∈ mQ ^ m := by
          simpa using Ideal.sub_mem (mQ ^ m) hq₁_m (Ideal.pow_le_pow_right (Nat.le_succ m) hH₁)
        have h1 : c * (q₁ - π (α (aeval u H₁))) ∈ mQ ^ (m + 1) := Ideal.mul_mem_left _ c hH₁
        have h2 : (c - π (α (C c₀))) * π (α (aeval u H₁)) ∈ mQ ^ (m + 1) := by
          rw [pow_succ']; exact Ideal.mul_mem_mul hc₀ hH₁_m
        convert Ideal.add_mem (mQ ^ (m + 1)) h1 h2 using 1
        simp only [smul_eq_mul, map_mul, aeval_C, algebraMap_eq]; ring
  have hjet_zero : ∀ m : ℕ, π (α P) ∈ mQ ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      obtain ⟨T, hT_deg_eq, hT_rem⟩ := hhomog_step m ihm
      have hT_deg : ∀ β ∈ T.support, (∑ j : Fin d, β j) < m + 1 := fun β hβ ↦ by
        linarith [hT_deg_eq β hβ]
      have hdiff_mQ : π (α (P - aeval u T)) ∈ mQ ^ (m + 1) := by simpa [map_sub] using hT_rem
      have hmap_eq : mQ ^ (m + 1) = ((M ^ (m + 1)).map α).map π := by
        rw [show mQ = mA.map π from rfl, ← Ideal.map_pow, ← hmA_eq, ← Ideal.map_pow]
      rw [hmap_eq, Ideal.mem_map_iff_of_surjective π Ideal.Quotient.mk_surjective] at hdiff_mQ
      obtain ⟨a_m, ha_m, ha_eq⟩ := hdiff_mQ
      have hsub_JA : α (P - aeval u T) - a_m ∈ JA := Ideal.Quotient.eq.mp ha_eq.symm
      have hmem_supA : α (P - aeval u T) ∈ (vanishingIdeal ℝ Y ⊔ M ^ (m + 1)).map α := by
        rw [Ideal.map_sup]; simpa using Submodule.add_mem_sup hsub_JA ha_m
      obtain ⟨⟨p', s₁⟩, hs₁_eq⟩ :=
        (IsLocalization.mem_map_algebraMap_iff M.primeCompl A).mp hmem_supA
      rw [← map_mul] at hs₁_eq
      obtain ⟨s₂, hs₂_eq⟩ := (IsLocalization.eq_iff_exists M.primeCompl A).mp hs₁_eq
      let s₀ : MvPolynomial σ ℝ := s₂.val * s₁.val
      have hs₀_ne : eval x.val s₀ ≠ 0 := M.primeCompl.mul_mem s₂.property s₁.property
      have hs₀_mem : s₀ * (P - aeval u T) ∈ vanishingIdeal ℝ Y ⊔ M ^ (m + 1) := by
        have hmul : s₀ * (P - aeval u T) = s₂.val * p'.val := by
          calc s₂.val * s₁.val * (P - aeval u T) = s₂.val * ((P - aeval u T) * s₁.val) := by ring
            _ = s₂.val * p'.val := hs₂_eq
        rw [hmul]; exact Ideal.mul_mem_left _ s₂.val p'.property
      rcases Submodule.mem_sup.mp hs₀_mem with ⟨pY, hpY, rm, hrm, hp_split⟩
      obtain ⟨C_rm, hC_rm0, hrm_bnd⟩ :=
        exists_bound_eval_of_mem_pow_pointVanishingIdeal x.val (m + 1) hrm
      let ψ : (Fin d → ℝ) → (σ → ℝ) := fun w ↦ Ψ (w, 0)
      have hψ_an0 : AnalyticAt ℝ ψ 0 := by
        have hΨ0 : AnalyticAt ℝ Ψ (0, 0) :=
          hΨ_an (0, 0) ⟨Metric.mem_ball_self hr_pos, Metric.mem_ball_self hr_pos⟩
        have hinl_cd : ContDiff ℝ ⊤ (fun w : Fin d → ℝ ↦ (w, (0 : Fin k → ℝ))) :=
          contDiff_id.prodMk contDiff_const
        exact (ContDiffAt.comp (f := fun w : Fin d → ℝ ↦ (w, (0 : Fin k → ℝ))) 0
          hΨ0.contDiffAt hinl_cd.contDiffAt).analyticAt
      obtain ⟨K₀, hK₀_ev⟩ := Asymptotics.isBigO_iff.mp hψ_an0.differentiableAt.isBigO_sub
      let K : ℝ := max K₀ 1
      have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1)
      have hs₀_pos : 0 < |eval x.val s₀| / 2 := half_pos (abs_pos.mpr hs₀_ne)
      have hs₀_ev : ∀ᶠ w : Fin d → ℝ in 𝓝 0, |eval x.val s₀| / 2 < |eval (ψ w) s₀| := by
        have hcont : ContinuousAt (fun w : Fin d → ℝ ↦ |eval (ψ w) s₀|) 0 :=
          (((continuous_eval s₀).continuousAt (x := ψ 0)).comp hψ_an0.continuousAt).abs
        have hopen_gt : {y : ℝ | |eval x.val s₀| / 2 < y} ∈ 𝓝 (|eval (ψ 0) s₀|) := by
          rw [show ψ 0 = x.val from hΨ_zero]
          exact (isOpen_lt continuous_const continuous_id).mem_nhds
            (half_lt_self (abs_pos.mpr hs₀_ne))
        exact hcont hopen_gt
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff_ball.mp (hK₀_ev.and hs₀_ev)
      let δ : ℝ := min r (min δ₁ (1 / K))
      have hδ_pos : 0 < δ := lt_min hr_pos (lt_min hδ₁_pos (div_pos zero_lt_one hK_pos))
      have hu_aeval : ∀ w : Fin d → ℝ, ‖w‖ < r → eval (ψ w) (aeval u T) = eval w T :=
        fun w hw ↦ by
          have hpB : (w, (0 : Fin k → ℝ)) ∈ Metric.ball 0 r ×ˢ Metric.ball 0 r :=
            ⟨by simpa [Metric.mem_ball, dist_zero_right] using hw, Metric.mem_ball_self hr_pos⟩
          have hL1_ψ : ∀ j : Fin d, eval (ψ w) (u j) = w j := fun j ↦ by
            rw [hu_eval]; have h1 := congrArg Prod.fst (hright_B (w, 0) hpB)
            rw [hΦ_def] at h1; exact congrFun h1 j
          have hind : ∀ Q_poly : MvPolynomial (Fin d) ℝ,
              eval (ψ w) (aeval u Q_poly) =
                eval (fun j ↦ eval (ψ w) (u j)) Q_poly := fun Q_poly ↦ by
            induction Q_poly using MvPolynomial.induction_on with
            | C c => simp
            | add q₁ q₂ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
            | mul_X q j hq => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, hq]
          have hfun : (fun j ↦ eval (ψ w) (u j)) = w := by ext j; exact hL1_ψ j
          rw [hind T, hfun]
      let B : ℝ := C_rm * K ^ (m + 1) / (|eval x.val s₀| / 2)
      have hT_bnd : ∀ w : Fin d → ℝ, ‖w‖ < δ → |eval w T| ≤ B * ‖w‖ ^ (m + 1) := fun w hw ↦ by
        have hw_r : ‖w‖ < r := lt_of_lt_of_le hw (min_le_left _ _)
        have hw_δ₁ : w ∈ Metric.ball (0 : Fin d → ℝ) δ₁ := by
          rw [Metric.mem_ball, dist_zero_right]
          exact lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_left _ _))
        have hw_K : ‖w‖ < 1 / K :=
          lt_of_lt_of_le hw ((min_le_right _ _).trans (min_le_right _ _))
        obtain ⟨hlip₀, hs₀_lb⟩ := hδ₁ w hw_δ₁
        have hlip : ‖ψ w - x.val‖ ≤ K * ‖w‖ := by
          have h0 : ‖ψ w - x.val‖ ≤ K₀ * ‖w‖ := by simpa [ψ, hΨ_zero] using hlip₀
          exact h0.trans (mul_le_mul_of_nonneg_right (le_max_left K₀ 1) (norm_nonneg w))
        have hnorm_le1 : ‖ψ w - x.val‖ ≤ 1 :=
          hlip.trans ((mul_lt_mul_of_pos_left hw_K hK_pos).le.trans
            (by rw [mul_one_div_cancel hK_pos.ne']))
        have hpB : (w, (0 : Fin k → ℝ)) ∈ Metric.ball 0 r ×ˢ Metric.ball 0 r :=
          ⟨by simpa [Metric.mem_ball, dist_zero_right] using hw_r, Metric.mem_ball_self hr_pos⟩
        have hψ_Ω : ψ w ∈ Ω := by
          obtain ⟨z, hzΩ, hΦz⟩ := hBij.surjOn hpB
          rwa [show ψ w = Ψ (w, 0) from rfl, ← hΦz, hleft_Ω z hzΩ]
        have hψ_Y : ψ w ∈ Y :=
          (hY_iff (ψ w) hψ_Ω).mpr (congrArg Prod.snd (hright_B (w, 0) hpB))
        have hP_ψ : eval (ψ w) P = 0 := hP_zero (ψ w) ⟨hψ_Y, hΩ_sub hψ_Ω⟩
        have hpY_ψ : eval (ψ w) pY = 0 := by
          simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hpY (ψ w) hψ_Y
        have heval_split := congrArg (eval (ψ w)) hp_split
        simp only [map_add, map_mul, map_sub, hpY_ψ, hP_ψ, hu_aeval w hw_r, zero_add,
          zero_sub, mul_neg] at heval_split
        have habs_eq : |eval (ψ w) s₀| * |eval w T| = |eval (ψ w) rm| := by
          rw [← abs_mul, ← abs_neg, ← heval_split]
        have hmul_le : (|eval x.val s₀| / 2) * |eval w T| ≤
            (C_rm * K ^ (m + 1)) * ‖w‖ ^ (m + 1) := by
          calc (|eval x.val s₀| / 2) * |eval w T|
              ≤ |eval (ψ w) s₀| * |eval w T| :=
                mul_le_mul_of_nonneg_right hs₀_lb.le (abs_nonneg _)
            _ = |eval (ψ w) rm| := habs_eq
            _ ≤ C_rm * ‖ψ w - x.val‖ ^ (m + 1) := hrm_bnd (ψ w) hnorm_le1
            _ ≤ C_rm * (K * ‖w‖) ^ (m + 1) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hlip _) hC_rm0
            _ = (C_rm * K ^ (m + 1)) * ‖w‖ ^ (m + 1) := by rw [mul_pow]; ring
        rw [show B * ‖w‖ ^ (m + 1) = (C_rm * K ^ (m + 1) * ‖w‖ ^ (m + 1)) /
            (|eval x.val s₀| / 2) by simp [B, div_mul_eq_mul_div]]
        exact (le_div_iff₀' hs₀_pos).mpr hmul_le
      have hT_zero : T = 0 :=
        mvPolynomial_eq_zero_of_bound_pow hT_deg ⟨δ, B, hδ_pos, by positivity, hT_bnd⟩
      simpa [hT_zero] using hT_rem
  have hkrull : ⨅ m : ℕ, mQ ^ m = ⊥ := Ideal.iInf_pow_eq_bot_of_isLocalRing mQ hmQ_ne_top
  have hπP_zero : π (α P) = 0 := by
    have hmem : π (α P) ∈ (⊥ : Ideal Q) := hkrull ▸ Ideal.mem_iInf.mpr hjet_zero
    exact (Submodule.mem_bot Q).mp hmem
  have hαP_JA : α P ∈ JA := Ideal.Quotient.eq_zero_iff_mem.mp hπP_zero
  obtain ⟨⟨qY, s₁⟩, hs₁_eq⟩ := (IsLocalization.mem_map_algebraMap_iff M.primeCompl A).mp hαP_JA
  rw [← map_mul] at hs₁_eq
  obtain ⟨s₂, hs₂_eq⟩ := (IsLocalization.eq_iff_exists M.primeCompl A).mp hs₁_eq
  let t₀ : MvPolynomial σ ℝ := s₂.val * s₁.val
  have ht₀_ne : eval x.val t₀ ≠ 0 := M.primeCompl.mul_mem s₂.property s₁.property
  have ht₀P_mem : t₀ * P ∈ vanishingIdeal ℝ Y := by
    have hmul : t₀ * P = s₂.val * qY.val := by
      calc s₂.val * s₁.val * P = s₂.val * (P * s₁.val) := by ring
        _ = s₂.val * qY.val := hs₂_eq
    rw [hmul]; exact Ideal.mul_mem_left _ s₂.val qY.property
  have hprime : (vanishingIdeal ℝ Y).IsPrime :=
    isZariskiIrreducible_iff_vanishingIdeal_isPrime.mp hYirr
  rcases hprime.mem_or_mem ht₀P_mem with ht₀_mem | hP_mem
  · exact absurd
      (by simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp ht₀_mem x.val x.property)
      ht₀_ne
  · exact hP_mem

/-- **Euclidean density of nonempty Zariski-open subsets**: every nonempty Zariski-open subset `U`
of a nonsingular Zariski-irreducible real affine variety `Y ⊆ σ → ℝ` (`[Finite σ]`) is dense in `Y`
with respect to the Euclidean subspace topology. -/
theorem IsNonsingular.dense_of_isZariskiOpenIn
    {σ : Type*} [Finite σ] {U Y : Set (σ → ℝ)}
    (hY : IsAlgebraicSet ℝ Y) (hYirr : IsZariskiIrreducible Y)
    (hYns : IsNonsingular ℝ Y) (hU : IsZariskiOpenIn U Y) (hUne : U.Nonempty) :
    Dense (Subtype.val ⁻¹' U : Set Y) := by
  obtain ⟨P, rfl⟩ := isZariskiOpenIn_iff_exists_eval_ne_zero.mp hU
  rw [dense_iff_inter_open]
  intro W hW ⟨x, hxW⟩
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  obtain ⟨U_amb, hU_amb, rfl⟩ := isOpen_induced_iff.mp hW
  have hP_zero : ∀ z ∈ Y ∩ U_amb, eval z P = 0 := fun z ⟨hzY, hzU⟩ ↦ by
    by_contra hzP
    have hmem : (⟨z, hzY⟩ : Y) ∈ Subtype.val ⁻¹' U_amb ∩
        Subtype.val ⁻¹' {y ∈ Y | eval y P ≠ 0} := ⟨hzU, ⟨hzY, hzP⟩⟩
    rw [hdisj] at hmem
    exact hmem
  have hP_van : P ∈ vanishingIdeal ℝ Y :=
    mem_vanishingIdeal_of_eqOn_zero_nhds hY hYirr (hYns x) hU_amb hxW hP_zero
  obtain ⟨u₀, hu₀Y, hu₀P⟩ := hUne
  exact hu₀P (by simpa [aeval_eq_eval] using mem_vanishingIdeal_iff.mp hP_van u₀ hu₀Y)

/-- **Sharpness of `IsNonsingular`**: on the singular Zariski-irreducible nodal-isolated cubic
curve `nodalIsolatedCubic`, the punctured subset `nodalIsolatedCubic \ {0}` is Zariski-open and
nonempty yet not Euclidean-dense in `nodalIsolatedCubic`. -/
theorem not_dense_zariskiOpenIn_nodalIsolatedCubic :
    let U : Set (Fin 2 → ℝ) := nodalIsolatedCubic \ {0}
    IsAlgebraicSet ℝ nodalIsolatedCubic ∧
      IsZariskiIrreducible nodalIsolatedCubic ∧
      IsZariskiOpenIn U nodalIsolatedCubic ∧
      U.Nonempty ∧
      ¬ Dense (Subtype.val ⁻¹' U : Set nodalIsolatedCubic) := by
  refine ⟨isAlgebraicSet_nodalIsolatedCubic, isZariskiIrreducible_nodalIsolatedCubic,
    isZariskiOpenIn_iff.mpr ⟨{0}, isAlgebraicSet_singleton 0, rfl⟩,
    ⟨![1, 0], one_zero_mem_nodalIsolatedCubic, fun h ↦ one_ne_zero (congrFun h 0)⟩, ?_⟩
  intro hdense
  let W : Set nodalIsolatedCubic := {x | x.val 0 < 1 / 2}
  have hW_open : IsOpen W :=
    isOpen_lt ((continuous_apply 0).comp continuous_subtypeVal) continuous_const
  have h0_W : (⟨0, zero_mem_nodalIsolatedCubic⟩ : nodalIsolatedCubic) ∈ W := by
    change (0 : ℝ) < 1 / 2; norm_num
  obtain ⟨y, hyW, hyU⟩ := dense_iff_inter_open.mp hdense W hW_open ⟨_, h0_W⟩
  rcases eq_zero_or_one_le_of_mem_nodalIsolatedCubic y.property with hy0 | hy1
  · exact hyU.2 hy0
  · have hlt : y.val 0 < 1 / 2 := hyW
    linarith

end ZariskiOpenEuclideanDensity

/-! ### 3. Rational connectedness and path-connectedness of compact retract rational varieties -/

section CompactRetractRationalConnectedness

private noncomputable def linePoly {n : ℕ} (v₀ v₁ : Fin n → ℝ)
    (P : MvPolynomial (Fin n) ℝ) : Polynomial ℝ :=
  aeval (fun i : Fin n ↦
    Polynomial.C (v₀ i) * (1 - Polynomial.X) + Polynomial.C (v₁ i) * Polynomial.X) P

private lemma linePoly_eval {n : ℕ} (v₀ v₁ : Fin n → ℝ)
    (P : MvPolynomial (Fin n) ℝ) (t : ℝ) :
    (linePoly v₀ v₁ P).eval t = eval (fun i : Fin n ↦ (1 - t) * v₀ i + t * v₁ i) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [linePoly]
  | add p q hp hq =>
    simp only [linePoly, map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [linePoly, map_mul, Polynomial.eval_mul] at hp ⊢
    rw [hp, aeval_X, eval_X]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X]
    ring

private lemma exists_no_real_roots_div_eq :
    ∀ (d : ℕ) (a q : Polynomial ℝ), q ≠ 0 → q.natDegree ≤ d →
      (∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |a.eval t| ≤ M * |q.eval t|) →
      ∃ a' b' : Polynomial ℝ, (∀ t : ℝ, b'.eval t ≠ 0) ∧
        ∀ t : ℝ, q.eval t ≠ 0 → a'.eval t / b'.eval t = a.eval t / q.eval t
  | 0, a, q, hq, hdeg, _ => by
    have hqC : q = Polynomial.C (q.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg)
    have hc0 : q.coeff 0 ≠ 0 := fun h0 ↦ hq (hqC.trans (by simp [h0]))
    exact ⟨a, q, fun t ↦ by rw [hqC, Polynomial.eval_C]; exact hc0, fun _ _ ↦ rfl⟩
  | d + 1, a, q, hq, hdeg, hM => by
    by_cases hnoroot : ∀ t : ℝ, q.eval t ≠ 0
    · exact ⟨a, q, hnoroot, fun _ _ ↦ rfl⟩
    · push Not at hnoroot
      obtain ⟨t₀, ht₀⟩ := hnoroot
      obtain ⟨M, hM0, hbnd⟩ := hM
      have ha_t₀ : a.IsRoot t₀ := abs_nonpos_iff.mp (by simpa [ht₀] using hbnd t₀)
      obtain ⟨q₁, hq_eq⟩ := Polynomial.dvd_iff_isRoot.mpr ht₀
      obtain ⟨a₁, ha_eq⟩ := Polynomial.dvd_iff_isRoot.mpr ha_t₀
      have hq₁_ne : q₁ ≠ 0 := by rintro rfl; rw [mul_zero] at hq_eq; exact hq hq_eq
      have hq₁_deg : q₁.natDegree ≤ d := by
        rw [hq_eq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero t₀) hq₁_ne,
          Polynomial.natDegree_X_sub_C] at hdeg
        omega
      have hbnd₁_away : ∀ t ∉ ({t₀} : Set ℝ), |a₁.eval t| ≤ M * |q₁.eval t| := fun t ht ↦ by
        have hsub_pos : 0 < |t - t₀| := abs_pos.mpr (sub_ne_zero.mpr ht)
        have hmul : |t - t₀| * |a₁.eval t| ≤ |t - t₀| * (M * |q₁.eval t|) := by
          calc |t - t₀| * |a₁.eval t| = |a.eval t| := by rw [ha_eq]; simp [abs_mul]
            _ ≤ M * |q.eval t| := hbnd t
            _ = |t - t₀| * (M * |q₁.eval t|) := by rw [hq_eq]; simp [abs_mul]; ring
        exact le_of_mul_le_mul_left hmul hsub_pos
      have hbnd₁ : ∀ t : ℝ, |a₁.eval t| ≤ M * |q₁.eval t| :=
        mem_closed_of_finite_compl (Y := {t : ℝ | |a₁.eval t| ≤ M * |q₁.eval t|})
          (isClosed_le a₁.continuous.abs (continuous_const.mul q₁.continuous.abs))
          continuous_id (Set.finite_singleton t₀) hbnd₁_away
      obtain ⟨a', b', hb'_ne, hdiv₁⟩ :=
        exists_no_real_roots_div_eq d a₁ q₁ hq₁_ne hq₁_deg ⟨M, hM0, hbnd₁⟩
      refine ⟨a', b', hb'_ne, fun t hqt ↦ ?_⟩
      rw [hq_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] at hqt
      rw [hdiv₁ t (right_ne_zero_of_mul hqt), ha_eq, hq_eq]
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact (mul_div_mul_left (a₁.eval t) (q₁.eval t) (left_ne_zero_of_mul hqt)).symm

private noncomputable def toMvFin1 (p : Polynomial ℝ) : MvPolynomial (Fin 1) ℝ :=
  Polynomial.aeval (X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ) p

private lemma eval_toMvFin1 (p : Polynomial ℝ) (z : Fin 1 → ℝ) :
    eval z (toMvFin1 p) = p.eval (z 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [toMvFin1, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
  | monomial n c => simp [toMvFin1]

private lemma exists_zariskiOpen_dense_regular_curve_of_isRetractRational_of_isCompact
    {τ : Type*} [Finite τ] {Y : Set (τ → ℝ)}
    (hY : IsRetractRational Y) (hYcomp : IsCompact Y) :
    ∃ U : Set (τ → ℝ), ∃ hU : IsZariskiOpenIn U Y, IsZariskiDenseIn U Y ∧
      ∀ (y₀ y₁ : U), ∃ γ : ↥(Set.univ : Set (Fin 1 → ℝ)) → Y,
        IsRegularMap γ ∧
        γ ⟨0, Set.mem_univ _⟩ = ⟨y₀.val, hU.subset y₀.property⟩ ∧
        γ ⟨fun _ ↦ 1, Set.mem_univ _⟩ = ⟨y₁.val, hU.subset y₁.property⟩ := by
  classical
  rcases isRetractRational_iff.mp hY with ⟨_, n, U, V, i_map, r_map, hU_open, hU_dense,
    hV_open, _, hr_reg, hri⟩
  obtain ⟨P_V, hPV_eq⟩ := isZariskiOpenIn_iff_exists_eval_ne_zero.mp hV_open
  obtain ⟨P, Q, hQ_ne, hr_eq⟩ := hr_reg.exists_common_denominator
  refine ⟨U, hU_open, hU_dense, fun y₀ y₁ ↦ ?_⟩
  let v₀ : V := i_map y₀
  let v₁ : V := i_map y₁
  let ℓ : ℝ → (Fin n → ℝ) := fun t k ↦ (1 - t) * v₀.val k + t * v₁.val k
  have hℓ0 : (fun i : Fin n ↦ (1 - (0 : ℝ)) * v₀.val i + 0 * v₁.val i) = v₀.val := by ext k; simp
  have hℓ1 : (fun i : Fin n ↦ (1 - (1 : ℝ)) * v₀.val i + 1 * v₁.val i) = v₁.val := by ext k; simp
  let qV : Polynomial ℝ := linePoly v₀.val v₁.val P_V
  let q : Polynomial ℝ := linePoly v₀.val v₁.val Q
  have hqV_0 : qV.eval 0 ≠ 0 := by
    rw [linePoly_eval, hℓ0]
    have hv₀ : v₀.val ∈ {w ∈ (Set.univ : Set (Fin n → ℝ)) | eval w P_V ≠ 0} := hPV_eq ▸ v₀.property
    exact hv₀.2
  have hqV_ne : qV ≠ 0 := fun h0 ↦ hqV_0 (by simp [h0])
  have hq_0 : q.eval 0 ≠ 0 := by rw [linePoly_eval, hℓ0]; exact hQ_ne v₀
  have hq_1 : q.eval 1 ≠ 0 := by rw [linePoly_eval, hℓ1]; exact hQ_ne v₁
  have hq_ne : q ≠ 0 := fun h0 ↦ hq_0 (by simp [h0])
  let S : Set ℝ := {t : ℝ | (q * qV).IsRoot t}
  have hS_fin : S.Finite := Polynomial.finite_setOfPred_isRoot (mul_ne_zero hq_ne hqV_ne)
  have hℓ_memV : ∀ t ∉ S, ℓ t ∈ V := fun t htS ↦ by
    have hprod_ne : q.eval t * qV.eval t ≠ 0 := by simpa [S, Polynomial.IsRoot] using htS
    rw [hPV_eq]
    exact ⟨Set.mem_univ _, by rw [← linePoly_eval]; exact right_ne_zero_of_mul hprod_ne⟩
  have hcoord_cancel : ∀ j : τ, ∃ a' b' : Polynomial ℝ, (∀ t : ℝ, b'.eval t ≠ 0) ∧
      ∀ t : ℝ, q.eval t ≠ 0 → a'.eval t / b'.eval t =
        (linePoly v₀.val v₁.val (P j)).eval t / q.eval t := fun j ↦ by
    obtain ⟨Cj, hCj⟩ := hYcomp.exists_bound_of_continuousOn (continuous_apply j).continuousOn
    let Mj : ℝ := max Cj 0
    have hMj0 : 0 ≤ Mj := le_max_right _ _
    have hbnd_away : ∀ t ∉ S, |(linePoly v₀.val v₁.val (P j)).eval t| ≤ Mj * |q.eval t| :=
      fun t htS ↦ by
        have hprod_ne : q.eval t * qV.eval t ≠ 0 := by simpa [S, Polynomial.IsRoot] using htS
        have hqt_ne : q.eval t ≠ 0 := left_ne_zero_of_mul hprod_ne
        let vt : V := ⟨ℓ t, hℓ_memV t htS⟩
        have hr_memY : (r_map vt).val ∈ Y := hU_open.subset (r_map vt).property
        have hval : (r_map vt).val j = (linePoly v₀.val v₁.val (P j)).eval t / q.eval t := by
          rw [hr_eq vt j, linePoly_eval, show q.eval t = eval (ℓ t) Q from linePoly_eval _ _ Q t]
        have hr_le : |(r_map vt).val j| ≤ Cj := by
          simpa [Real.norm_eq_abs] using hCj (r_map vt).val hr_memY
        have habs_div : |(linePoly v₀.val v₁.val (P j)).eval t / q.eval t| ≤ Mj := by
          rw [← hval]; exact hr_le.trans (le_max_left Cj 0)
        rwa [abs_div, div_le_iff₀ (abs_pos.mpr hqt_ne)] at habs_div
    have hbnd_all : ∀ t : ℝ, |(linePoly v₀.val v₁.val (P j)).eval t| ≤ Mj * |q.eval t| :=
      mem_closed_of_finite_compl
        (Y := {t : ℝ | |(linePoly v₀.val v₁.val (P j)).eval t| ≤ Mj * |q.eval t|})
        (isClosed_le (linePoly v₀.val v₁.val (P j)).continuous.abs
          (continuous_const.mul q.continuous.abs))
        continuous_id hS_fin hbnd_away
    exact exists_no_real_roots_div_eq q.natDegree (linePoly v₀.val v₁.val (P j)) q hq_ne le_rfl
      ⟨Mj, hMj0, hbnd_all⟩
  choose a_poly b_poly hb_ne hdiv_eq using hcoord_cancel
  let γ₀ : ℝ → (τ → ℝ) := fun t j ↦ (a_poly j).eval t / (b_poly j).eval t
  have hγ₀_cont : Continuous γ₀ :=
    continuous_pi fun j ↦ (a_poly j).continuous.div (b_poly j).continuous (hb_ne j)
  have hγ₀_away : ∀ t ∉ S, γ₀ t ∈ Y := fun t htS ↦ by
    have hprod_ne : q.eval t * qV.eval t ≠ 0 := by simpa [S, Polynomial.IsRoot] using htS
    have hqt_ne : q.eval t ≠ 0 := left_ne_zero_of_mul hprod_ne
    let vt : V := ⟨ℓ t, hℓ_memV t htS⟩
    have h_eq : γ₀ t = (r_map vt).val := by
      ext j
      change (a_poly j).eval t / (b_poly j).eval t = (r_map vt).val j
      rw [hdiv_eq j t hqt_ne, hr_eq vt j, linePoly_eval,
        show q.eval t = eval (ℓ t) Q from linePoly_eval _ _ Q t]
    rw [h_eq]; exact hU_open.subset (r_map vt).property
  have hγ₀_memY : ∀ t : ℝ, γ₀ t ∈ Y :=
    mem_closed_of_finite_compl hYcomp.isClosed hγ₀_cont hS_fin hγ₀_away
  let γ : ↥(Set.univ : Set (Fin 1 → ℝ)) → Y := fun z ↦ ⟨γ₀ (z.val 0), hγ₀_memY (z.val 0)⟩
  refine ⟨γ, isRegularMap_iff.mpr fun j ↦ ?_, Subtype.ext ?_, Subtype.ext ?_⟩
  · have hfn : (fun z : ↥(Set.univ : Set (Fin 1 → ℝ)) ↦ (γ z).val j) =
        fun z ↦ eval z.val (toMvFin1 (a_poly j)) / eval z.val (toMvFin1 (b_poly j)) := by
      ext z; simp [γ, γ₀, eval_toMvFin1]
    rw [hfn]
    exact IsRegularFunction.div_mvPolynomial fun z ↦ by rw [eval_toMvFin1]; exact hb_ne j (z.val 0)
  · ext j
    change (a_poly j).eval 0 / (b_poly j).eval 0 = y₀.val j
    have hry₀ : r_map v₀ = y₀ := congrFun hri y₀
    have hq0_eq : q.eval 0 = eval v₀.val Q := by rw [linePoly_eval, hℓ0]
    rw [hdiv_eq j 0 hq_0, linePoly_eval, hℓ0, hq0_eq, ← hr_eq v₀ j, hry₀]
  · ext j
    change (a_poly j).eval 1 / (b_poly j).eval 1 = y₁.val j
    have hry₁ : r_map v₁ = y₁ := congrFun hri y₁
    have hq1_eq : q.eval 1 = eval v₁.val Q := by rw [linePoly_eval, hℓ1]
    rw [hdiv_eq j 1 hq_1, linePoly_eval, hℓ1, hq1_eq, ← hr_eq v₁ j, hry₁]

/-- **Compact retract rational varieties are rationally connected**: every compact retract rational
real affine variety `Y ⊆ τ → ℝ` (`[Finite τ]`) satisfies `IsRationallyConnected Y`. -/
theorem IsRetractRational.isRationallyConnected_of_isCompact
    {τ : Type*} [Finite τ] {Y : Set (τ → ℝ)}
    (hY : IsRetractRational Y) (hYcomp : IsCompact Y) :
    IsRationallyConnected Y := by
  obtain ⟨U, hU, hU_dense, hcurve⟩ :=
    exists_zariskiOpen_dense_regular_curve_of_isRetractRational_of_isCompact hY hYcomp
  exact ⟨hY.isAlgebraicSet, U, hU, hU_dense, fun y₀ y₁ _ ↦ hcurve y₀ y₁⟩

/-- **Compact nonsingular retract rational varieties are path-connected**: every nonempty compact
nonsingular retract rational real affine variety `Y ⊆ τ → ℝ` (`[Finite τ]`) is path-connected in
the Euclidean subspace topology. -/
theorem IsRetractRational.pathConnectedSpace_of_isCompact
    {τ : Type*} [Finite τ] {Y : Set (τ → ℝ)}
    (hY : IsRetractRational Y) (hYne : Y.Nonempty)
    (hYcomp : IsCompact Y) (hYns : IsNonsingular ℝ Y) :
    PathConnectedSpace Y := by
  obtain ⟨U, hU, hU_dense, hcurve⟩ :=
    exists_zariskiOpen_dense_regular_curve_of_isRetractRational_of_isCompact hY hYcomp
  have hUne : U.Nonempty := hU_dense.nonempty_iff.mpr hYne
  obtain ⟨u₀, hu₀U⟩ := hUne
  let base : Y := ⟨u₀, hU.subset hu₀U⟩
  have hjoined_U : ∀ u : U, Joined base ⟨u.val, hU.subset u.property⟩ := fun u ↦ by
    obtain ⟨γ, hγ_reg, hγ0, hγ1⟩ := hcurve ⟨u₀, hu₀U⟩ u
    let c : C(ℝ, Y) := ⟨fun t ↦ γ ⟨fun _ ↦ t, Set.mem_univ _⟩,
      hγ_reg.continuous.comp ((continuous_pi fun _ ↦ continuous_id).subtype_mk _)⟩
    have hc0 : c 0 = base := by
      have h0_eq : (⟨fun _ : Fin 1 ↦ (0 : ℝ), Set.mem_univ _⟩ :
          ↥(Set.univ : Set (Fin 1 → ℝ))) = ⟨0, Set.mem_univ _⟩ :=
        Subtype.ext (by ext; rfl)
      change γ ⟨fun _ ↦ 0, Set.mem_univ _⟩ = base
      rw [h0_eq, hγ0]
    exact ⟨{
      toFun := fun t : unitInterval ↦ c t.val
      continuous_toFun := c.continuous.comp continuous_subtypeVal
      source' := hc0
      target' := hγ1 }⟩
  have hdense : Dense (Subtype.val ⁻¹' U : Set Y) :=
    hYns.dense_of_isZariskiOpenIn hY.isAlgebraicSet (hY.isZariskiIrreducible hYne) hU ⟨u₀, hu₀U⟩
  have hjoined_all : ∀ y : Y, Joined base y := fun y ↦ by
    obtain ⟨W, hyW, e, hW_open, _, _⟩ :=
      exists_open_nhds_homeomorph_ball_in hY.isAlgebraicSet (hYns y) isOpen_univ (Set.mem_univ _)
    have hball_pc : PathConnectedSpace (Metric.ball (0 : Fin (localKrullDim ℝ Y y) → ℝ) 1) :=
      isPathConnected_iff_pathConnectedSpace.mp
        ((convex_ball (0 : Fin (localKrullDim ℝ Y y) → ℝ) 1).isPathConnected
          ⟨0, Metric.mem_ball_self zero_lt_one⟩)
    have hW_pc : PathConnectedSpace W := e.symm.surjective.pathConnectedSpace e.symm.continuous
    obtain ⟨z, hzW, hzU⟩ := dense_iff_inter_open.mp hdense W hW_open ⟨y, hyW⟩
    have hj_zy : Joined z y := by
      obtain ⟨p⟩ := PathConnectedSpace.joined (⟨z, hzW⟩ : W) ⟨y, hyW⟩
      exact ⟨p.map continuous_subtypeVal⟩
    exact (hjoined_U ⟨z.val, hzU⟩).trans hj_zy
  exact { nonempty := ⟨base⟩, joined := fun y₁ y₂ ↦ (hjoined_all y₁).symm.trans (hjoined_all y₂) }

/-- Every nonempty compact nonsingular retract rational real affine variety is Euclidean
connected. -/
theorem IsRetractRational.connectedSpace_of_isCompact
    {τ : Type*} [Finite τ] {Y : Set (τ → ℝ)}
    (hY : IsRetractRational Y) (hYne : Y.Nonempty)
    (hYcomp : IsCompact Y) (hYns : IsNonsingular ℝ Y) :
    ConnectedSpace Y := by
  have := hY.pathConnectedSpace_of_isCompact hYne hYcomp hYns
  infer_instance

/-- Set-level form of `IsRetractRational.pathConnectedSpace_of_isCompact`: every nonempty compact
nonsingular retract rational real affine variety `Y ⊆ τ → ℝ` (`[Finite τ]`) satisfies
`IsPathConnected Y`. -/
theorem IsRetractRational.isPathConnected_of_isCompact
    {τ : Type*} [Finite τ] {Y : Set (τ → ℝ)}
    (hY : IsRetractRational Y) (hYne : Y.Nonempty)
    (hYcomp : IsCompact Y) (hYns : IsNonsingular ℝ Y) :
    IsPathConnected Y := by
  have := hY.pathConnectedSpace_of_isCompact hYne hYcomp hYns
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

end CompactRetractRationalConnectedness

end MvPolynomial

end

namespace PaperLib.Geometry.RetractRational

open Filter Set Topology
open _root_.MvPolynomial

/-- **Conditional curve approximation into compact nonsingular retract rational targets**
(compact-open closure form): assuming `KucharzCurveApproximationConjecture`, every continuous map
from a compact nonsingular real affine curve `X` of local Krull dimension `≤ 1` into a compact
nonsingular retract rational variety `Y` lies in the closure of regular maps `X → Y`. -/
public theorem kucharz_mem_closure_regularMap_retractRational_of_isCompact_of_conjecture
    {σ τ : Type*} [Finite σ] [Finite τ] {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hKuch : KucharzCurveApproximationConjecture)
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hY : IsRetractRational Y) (hYcomp : IsCompact Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y)) :
    f ∈ closure {f' : C(X, Y) | IsRegularMap f'} := by
  rcases Y.eq_empty_or_nonempty with rfl | hYne
  · refine subset_closure ?_
    exact isRegularMap_iff.mpr fun j ↦
      isRegularFunction_iff_exists_eval_div.mpr
        ⟨0, 1, fun x ↦ False.elim (f x).property, fun x ↦ False.elim (f x).property⟩
  · exact kucharz_mem_closure_regularMap_of_conjecture hKuch hX hXcomp hXns hXdim
      (hY.isRationallyConnected_of_isCompact hYcomp) (hY.isZariskiIrreducible hYne) hYns f

/-- **Conditional uniform curve approximation into compact nonsingular retract rational targets**:
assuming `KucharzCurveApproximationConjecture`, every continuous map `f : C(X, Y)` from a compact
nonsingular real affine curve `X` (`localKrullDim ℝ X x ≤ 1`) into a compact nonsingular retract
rational variety `Y ⊆ τ → ℝ` (`[Fintype τ]`) is uniformly `ε`-approximable by regular maps. -/
public theorem kucharz_curveApprox_retractRational_of_isCompact_of_conjecture
    {σ τ : Type*} [Finite σ] [Fintype τ] {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)}
    (hKuch : KucharzCurveApproximationConjecture)
    (hX : IsAlgebraicSet ℝ X) (hXcomp : IsCompact X) (hXns : IsNonsingular ℝ X)
    (hXdim : ∀ x : X, localKrullDim ℝ X x ≤ 1)
    (hY : IsRetractRational Y) (hYcomp : IsCompact Y) (hYns : IsNonsingular ℝ Y)
    (f : C(X, Y)) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : X → Y, IsRegularMap g ∧ ∀ x : X, dist (g x) (f x) < ε :=
  (mem_closure_regularMap_iff_of_isCompact hXcomp).mp
    (kucharz_mem_closure_regularMap_retractRational_of_isCompact_of_conjecture
      hKuch hX hXcomp hXns hXdim hY hYcomp hYns f) ε hε

end PaperLib.Geometry.RetractRational
