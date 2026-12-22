/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticBoundarySystems.KornInequalityProof
public import PaperLib.Analysis.Sobolev.GeometricRigidity
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Normed.Operator.Compact.Estimate
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p
import TauCeti.Analysis.Sobolev.W1p.ContDiff
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Korn's Inequality and Killing's Lemma on Euclidean Balls

This module establishes the vector-valued $W^{1,2}$ to `TauCeti.PDE.SobolevH1Vec` bridge,
Killing's rigidity lemma on open Euclidean balls, and Korn's inequality without the $L^2$
lower-order term for zero-mean-skew vector fields on balls, all under standard Lean axioms.

## Main declarations

* `PaperLib.GeometricRigidity.ballOpens`, `PaperLib.GeometricRigidity.ballOpens_def`,
  `PaperLib.GeometricRigidity.coe_ballOpens`, `PaperLib.GeometricRigidity.mem_ballOpens`,
  `PaperLib.GeometricRigidity.isBoundedLipschitzDomain_ball`.
* `PaperLib.GeometricRigidity.exists_sobolevH1Vec_of_memVectorW12`,
  `PaperLib.GeometricRigidity.norm_sobolevGradL_sq_eq_integral`,
  `PaperLib.GeometricRigidity.norm_sobolevSymmStrainL_sq_eq_integral`.
* `PaperLib.GeometricRigidity.exists_skew_const_of_sobolevSymmStrainL_eq_zero_ball`.
* `PaperLib.GeometricRigidity.exists_korn_ball_of_integral_skew_eq_zero`.
-/

public section

open Bornology Filter LineDeriv MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
  Topology
open scoped Distributions ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal
  TestFunction

open GeometricRigidity

namespace PaperLib.GeometricRigidity

/-! ### 1. Open Euclidean Balls as Bounded Lipschitz Domains -/

section BallOpens

/-- Open Euclidean ball `Metric.ball x₀ r` packaged as a `TopologicalSpace.Opens`. -/
noncomputable def ballOpens {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩

/-- Definitional unfolding of `PaperLib.GeometricRigidity.ballOpens`. -/
theorem ballOpens_def {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ballOpens x₀ r = ⟨Metric.ball x₀ r, Metric.isOpen_ball⟩ := by rfl

@[simp, grind =]
theorem coe_ballOpens {n : ℕ} (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    (ballOpens x₀ r : Set (EuclideanSpace ℝ (Fin n))) = Metric.ball x₀ r := by rfl

@[simp, grind =]
theorem mem_ballOpens {n : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ballOpens x₀ r ↔ x ∈ Metric.ball x₀ r := by rfl

private theorem isBoundedLipschitzDomain_ball_one (x₀ : EuclideanSpace ℝ (Fin 1))
    {r : ℝ} (hr : 0 < r) : IsBoundedLipschitzDomain (Metric.ball x₀ r) := by
  rw [isBoundedLipschitzDomain_iff]
  refine ⟨Metric.isBounded_ball, r / 4, 1, ?_⟩
  rw [hasLipschitzBoundary_iff]
  refine ⟨by omega, by linarith, zero_lt_one, Metric.isOpen_ball, fun z hz ↦ ?_⟩
  have hfront : frontier (Metric.ball x₀ r) = Metric.sphere x₀ r := frontier_ball x₀ hr.ne'
  have hdist1 (w : EuclideanSpace ℝ (Fin 1)) : dist w x₀ = |w 0 - x₀ 0| := by
    rw [dist_eq_norm, PiLp.norm_eq_of_L2]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  have hvert1 (y : EuclideanSpace ℝ (Fin 1)) : verticalCoord y = y 0 :=
    verticalCoord_apply_of_pos zero_lt_one y
  have hz_abs : |z 0 - x₀ 0| = r := by rwa [hfront, Metric.mem_sphere, hdist1] at hz
  have hcyl_iff (y : EuclideanSpace ℝ (Fin 1)) :
      y ∈ boundaryCylinder 1 (r / 4) 1 ↔ |y 0| < r := by
    rw [mem_boundaryCylinder, hvert1,
      show ‖tangentialCoord y‖ = 0 by simp [EuclideanSpace.norm_eq]]
    exact ⟨fun ⟨_, h2⟩ ↦ by linarith, fun h2 ↦ ⟨by linarith, by linarith⟩⟩
  have hmk (s : ℝ) (hs : s = 1 ∨ s = -1) (hzs : z 0 - x₀ 0 = -(s * r)) :
      ∃ C : BoundaryGraphChart 1,
        C.center = z ∧ C.profile 0 = 0 ∧
        (∀ a b : EuclideanSpace ℝ (Fin (1 - 1)), |C.profile a - C.profile b| ≤ 1 * ‖a - b‖) ∧
        C.MatchesCylinder (r / 4) 1 (Metric.ball x₀ r) := by
    let Q : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
      if s = 1 then LinearIsometryEquiv.refl ℝ _ else LinearIsometryEquiv.neg ℝ
    have hQ_symm (y : EuclideanSpace ℝ (Fin 1)) : (Q.symm y) 0 = s * y 0 := by
      rcases hs with rfl | rfl
      · simp only [Q, ↓reduceIte, one_mul]; rfl
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [Q, hne]
    have hs1 : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    have hshift (y : EuclideanSpace ℝ (Fin 1)) : |z 0 + s * y 0 - x₀ 0| = |y 0 - r| := by
      rw [show z 0 + s * y 0 - x₀ 0 = s * (y 0 - r) by linarith, abs_mul, hs1, one_mul]
    refine ⟨⟨z, Q, fun _ ↦ 0⟩, rfl, rfl, fun _ _ ↦ by simp, ?_⟩
    rw [BoundaryGraphChart.matchesCylinder_iff]
    refine ⟨?_, ?_⟩
    · ext y
      simp only [mem_inter_iff, BoundaryGraphChart.mem_image_toCoord,
        BoundaryGraphChart.fromCoord_apply, mem_ball, hdist1, PiLp.add_apply, hQ_symm,
        mem_ofPred_eq, hcyl_iff, hvert1, hshift]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith [(abs_lt.mp h1).1]⟩, fun ⟨h2, h1⟩ ↦ ⟨?_, h2⟩⟩
      rw [abs_lt]; exact ⟨by linarith, by linarith [(abs_lt.mp h2).2]⟩
    · ext y
      simp only [mem_inter_iff, BoundaryGraphChart.mem_image_toCoord,
        BoundaryGraphChart.fromCoord_apply, hfront, mem_sphere, hdist1, PiLp.add_apply, hQ_symm,
        mem_ofPred_eq, hcyl_iff, hvert1, hshift]
      refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, ?_⟩, fun ⟨h2, h1⟩ ↦ ⟨?_, h2⟩⟩
      · rw [abs_of_neg (by linarith [(abs_lt.mp h2).2])] at h1; linarith
      · rw [h1, zero_sub, abs_neg, abs_of_pos hr]
  rcases eq_or_eq_neg_of_abs_eq hz_abs with hpos | hneg
  · exact hmk (-1) (Or.inr rfl) (by linarith)
  · exact hmk 1 (Or.inl rfl) (by linarith)

/-- Every open Euclidean ball of positive radius in `ℝⁿ` (`0 < n`) is a bounded Lipschitz
domain. -/
theorem isBoundedLipschitzDomain_ball {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    MeasureTheory.IsBoundedLipschitzDomain (Metric.ball x₀ r) := by
  by_cases h2 : 2 ≤ n
  · exact (isBoundedCkHolderDomain_ball h2 le_rfl le_rfl zero_le_one hr
      x₀).isBoundedLipschitzDomain
  · obtain rfl : n = 1 := by omega
    exact isBoundedLipschitzDomain_ball_one x₀ hr

end BallOpens

/-! ### 2. Bridge Between `MemVectorW12` and `TauCeti.PDE.SobolevH1Vec` -/

section SobolevBridge

private theorem frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

private theorem lp2_norm_sq_eq_setIntegral {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {s : Set E} (f : Lp ℝ 2 (μ.restrict s)) : ‖f‖ ^ 2 = ∫ x in s, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp only [RCLike.inner_apply, conj_trivial, sq])

private theorem integral_finset_sum_and_integrable {E ι : Type*} [MeasurableSpace E]
    {μ : Measure E} (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have h1 := hf a (Finset.mem_insert_self a t)
    obtain ⟨h2, h3⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hadd : Integrable (fun x ↦ f a x + ∑ i ∈ t, f i x) μ := h1.add h2
    refine ⟨by simpa only [Finset.sum_insert ha] using hadd, ?_⟩
    simp only [Finset.sum_insert ha]; rw [integral_add h1 h2, h3]

private theorem sum_sum_lp2_norm_sq_eq_integral {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    (f : Fin n → Fin n → Lp ℝ 2 (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n))))) :
    ∑ i : Fin n, ∑ j : Fin n, ‖f i j‖ ^ 2 =
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
        ∑ i : Fin n, ∑ j : Fin n, (f i j x) ^ 2 := by
  have hint (i j : Fin n) : Integrable (fun x ↦ (f i j x) ^ 2) (volume.restrict (U : Set _)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using (Lp.memLp (f i j)).integrable_sq
  have hinner (i : Fin n) := integral_finset_sum_and_integrable Finset.univ fun j _ ↦ hint i j
  calc ∑ i : Fin n, ∑ j : Fin n, ‖f i j‖ ^ 2
      = ∑ i : Fin n, ∑ j : Fin n, ∫ x in (U : Set _), (f i j x) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          lp2_norm_sq_eq_setIntegral (f i j)
    _ = ∑ i : Fin n, ∫ x in (U : Set _), ∑ j : Fin n, (f i j x) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ (hinner i).2.symm
    _ = ∫ x in (U : Set _), ∑ i : Fin n, ∑ j : Fin n, (f i j x) ^ 2 :=
        (integral_finset_sum_and_integrable Finset.univ fun i _ ↦ (hinner i).1).2.symm

/-- Every vector field `(v, Dv)` satisfying `MemVectorW12 U v Dv` admits a representative
`u : TauCeti.PDE.SobolevH1Vec U` whose component values and weak partial derivatives agree a.e.
with `v` and `fderivMatrix (Dv ·)`. -/
theorem exists_sobolevH1Vec_of_memVectorW12 {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Dv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hv : MemVectorW12 U v Dv) :
    ∃ u : TauCeti.PDE.SobolevH1Vec U,
      (∀ i, TauCeti.W1p.value (u i) =ᵐ[volume.restrict (U : Set _)] fun x ↦ v x i) ∧
      (∀ i j, TauCeti.PDE.w1pPartialDerivL j (u i) =ᵐ[volume.restrict (U : Set _)]
        fun x ↦ fderivMatrix (Dv x) i j) := by
  have hDv_mem : MemLp Dv 2 (volume.restrict (U : Set _)) := by
    let invL : Matrix (Fin n) (Fin n) ℝ →L[ℝ]
        (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
      fderivMatrixCLE.symm.toLinearMap.toContinuousLinearMap
    exact (invL.comp_memLp' hv.memLp_fderivMatrix).ae_eq (Filter.Eventually.of_forall fun x ↦ by
      change fderivMatrixCLE.symm (fderivMatrix (Dv x)) = Dv x
      rw [← fderivMatrixCLE_apply, fderivMatrixCLE.symm_apply_apply])
  have hcomp (i : Fin n) :
      ∃ ui : W1p volume U 2,
        W1p.value ui =ᵐ[volume.restrict (U : Set _)] (fun x ↦ v x i) ∧
        ∀ j, w1pPartialDerivL j ui =ᵐ[volume.restrict (U : Set _)]
          fun x ↦ fderivMatrix (Dv x) i j := by
    let proj_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hvi : MemLp (fun x ↦ v x i) 2 (volume.restrict (U : Set _)) :=
      proj_i.comp_memLp' hv.memLp_value
    have hDvi : MemLp (fun x ↦ proj_i.comp (Dv x)) 2 (volume.restrict (U : Set _)) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) ℝ
        proj_i).comp_memLp' hDv_mem
    obtain ⟨ui, hval, hgrad⟩ := W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hvi hDvi
      (hv.hasWeakFDerivOn.clm_comp proj_i)
    refine ⟨ui, hval, fun j ↦ ?_⟩
    filter_upwards [w1pPartialDerivL_apply_ae j ui, hgrad] with x hx1 hx2
    rw [hx1, hx2, InnerProductSpace.toDual_symm_apply]
    simp [proj_i, fderivMatrix_apply]
  choose u_fn hu_val hu_der using hcomp
  exact ⟨WithLp.toLp 2 u_fn, hu_val, hu_der⟩

/-- The squared Hilbert norm of `TauCeti.PDE.sobolevGradL u` equals the integral of the squared
Frobenius norm of `fderivMatrix (Dv x)` whenever the weak partial derivatives of `u` match `Dv`
a.e. on `U`. -/
theorem norm_sobolevGradL_sq_eq_integral {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    {u : TauCeti.PDE.SobolevH1Vec U}
    {Dv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hD : ∀ i j, TauCeti.PDE.w1pPartialDerivL j (u i) =ᵐ[volume.restrict (U : Set _)]
      fun x ↦ fderivMatrix (Dv x) i j) :
    ‖TauCeti.PDE.sobolevGradL u‖ ^ 2 =
      ∫ x in (U : Set _), ‖fderivMatrix (Dv x)‖ ^ 2 := by
  calc ‖sobolevGradL u‖ ^ 2
      = ∑ i : Fin n, ‖W1p.gradient (u i)‖ ^ 2 := norm_sobolevGradL_sq_eq u
    _ = ∑ i : Fin n, ∑ j : Fin n, ‖w1pPartialDerivL j (u i)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ (sum_norm_sq_w1pPartialDerivL_eq _).symm
    _ = ∫ x in (U : Set _), ∑ i : Fin n, ∑ j : Fin n, (w1pPartialDerivL j (u i) x) ^ 2 :=
        sum_sum_lp2_norm_sq_eq_integral fun i j ↦ w1pPartialDerivL j (u i)
    _ = ∫ x in (U : Set _), ‖fderivMatrix (Dv x)‖ ^ 2 := by
        refine integral_congr_ae ?_
        have hall : ∀ᵐ x ∂volume.restrict (U : Set _), ∀ i j : Fin n,
            w1pPartialDerivL j (u i) x = fderivMatrix (Dv x) i j := by
          rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact hD i
        filter_upwards [hall] with x hx
        rw [frobenius_norm_sq_eq_sum_sq]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hx i j]

/-- The squared Hilbert norm of `TauCeti.PDE.sobolevSymmStrainL u` equals the integral of the
squared Frobenius norm of the symmetric part `(1 / 2) • (Dv + Dvᵀ)` whenever the weak partial
derivatives of `u` match `Dv` a.e. on `U`. -/
theorem norm_sobolevSymmStrainL_sq_eq_integral {n : ℕ} {U : Opens (EuclideanSpace ℝ (Fin n))}
    {u : TauCeti.PDE.SobolevH1Vec U}
    {Dv : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hD : ∀ i j, TauCeti.PDE.w1pPartialDerivL j (u i) =ᵐ[volume.restrict (U : Set _)]
      fun x ↦ fderivMatrix (Dv x) i j) :
    ‖TauCeti.PDE.sobolevSymmStrainL u‖ ^ 2 =
      ∫ x in (U : Set _),
        ‖(1 / 2 : ℝ) • (fderivMatrix (Dv x) + (fderivMatrix (Dv x))ᵀ)‖ ^ 2 := by
  have hstrain_ae (i j : Fin n) :
      (sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (U : Set _)]
        fun x ↦ ((1 / 2 : ℝ) • (fderivMatrix (Dv x) + (fderivMatrix (Dv x))ᵀ)) i j := by
    have h1 : (sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (U : Set _)]
        fun x ↦ (1 / 2 : ℝ) * (w1pPartialDerivL j (u i) x + w1pPartialDerivL i (u j) x) := by
      rw [sobolevSymmStrainL_apply]
      filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ)
        (w1pPartialDerivL j (u i) + w1pPartialDerivL i (u j)),
        Lp.coeFn_add (w1pPartialDerivL j (u i)) (w1pPartialDerivL i (u j))] with x hx1 hx2
      simp only [hx1, Pi.smul_apply, smul_eq_mul, hx2, Pi.add_apply]
    filter_upwards [h1, hD i j, hD j i] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]; simp [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply]
  calc ‖sobolevSymmStrainL u‖ ^ 2
      = ∑ i : Fin n, ‖sobolevSymmStrainL u i‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
    _ = ∑ i : Fin n, ∑ j : Fin n, ‖sobolevSymmStrainL u i j‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.norm_sq_eq_of_L2]
    _ = ∫ x in (U : Set _), ∑ i : Fin n, ∑ j : Fin n, (sobolevSymmStrainL u i j x) ^ 2 :=
        sum_sum_lp2_norm_sq_eq_integral fun i j ↦ sobolevSymmStrainL u i j
    _ = ∫ x in (U : Set _),
          ‖(1 / 2 : ℝ) • (fderivMatrix (Dv x) + (fderivMatrix (Dv x))ᵀ)‖ ^ 2 := by
        refine integral_congr_ae ?_
        have hall : ∀ᵐ x ∂volume.restrict (U : Set _), ∀ i j : Fin n,
            sobolevSymmStrainL u i j x =
              ((1 / 2 : ℝ) • (fderivMatrix (Dv x) + (fderivMatrix (Dv x))ᵀ)) i j := by
          rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact hstrain_ae i
        filter_upwards [hall] with x hx
        rw [frobenius_norm_sq_eq_sum_sq]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hx i j]

end SobolevBridge

/-! ### 3. Killing's Lemma on Open Euclidean Balls -/

section KillingLemma

/-- **Killing's lemma on open Euclidean balls**: every
`u : TauCeti.PDE.SobolevH1Vec (ballOpens x₀ r)` whose symmetric strain vanishes is a.e. an
infinitesimal rigid motion `x ↦ A x + b` with skew-symmetric matrix `Aᵀ = -A`, and its weak
partial derivatives agree a.e. with the constant entries `A i j`. -/
theorem exists_skew_const_of_sobolevSymmStrainL_eq_zero_ball {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r)
    {u : TauCeti.PDE.SobolevH1Vec (ballOpens x₀ r)}
    (hsymm : TauCeti.PDE.sobolevSymmStrainL u = 0) :
    ∃ (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)),
      Aᵀ = -A ∧
      (∀ i, TauCeti.W1p.value (u i) =ᵐ[volume.restrict (Metric.ball x₀ r)]
        fun x ↦ (Matrix.toEuclideanLin A x + b) i) ∧
      (∀ i j, TauCeti.PDE.w1pPartialDerivL j (u i) =ᵐ[volume.restrict (Metric.ball x₀ r)]
        fun _ ↦ A i j) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ballOpens x₀ r
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun m ↦ EuclideanSpace.single m (1 : ℝ)
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (isBoundedLipschitzDomain_iff.mp (isBoundedLipschitzDomain_ball hn x₀ hr)).1
  have hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
    (convex_ball x₀ r).isConnected (Metric.nonempty_ball.mpr hr)
  have : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hΩ_bdd.measure_lt_top⟩
  have hskew_lp (i j : Fin n) : w1pPartialDerivL j (u i) = -w1pPartialDerivL i (u j) := by
    have h0 : sobolevSymmStrainL u i j = 0 := by
      simpa only [PiLp.zero_apply] using congrArg (fun M ↦ M i j) hsymm
    rw [sobolevSymmStrainL_apply, smul_eq_zero] at h0
    exact eq_neg_of_add_eq_zero_left (h0.resolve_left (by norm_num))
  have hwd (i j : Fin n) :
      HasWeakLineDerivOn volume Ω (W1p.value (u i)) (w1pPartialDerivL j (u i)) (e j) := by
    refine ((W1p.hasWeakFDerivOn (u i)).hasWeakLineDerivOn (e j)).congr_ae_deriv ?_
    filter_upwards [w1pPartialDerivL_apply_ae j (u i)] with x hx; rw [innerSL_apply_apply, hx]
  have hsecond (φ : 𝓓(Ω, ℝ)) (i j k : Fin n) :
      ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (e k) •
        (w1pPartialDerivL j (u i) : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
    let I : Fin n → Fin n → Fin n → ℝ := fun a b c ↦
      ∫ x, lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (e c) •
        (w1pPartialDerivL b (u a) : EuclideanSpace ℝ (Fin n) → ℝ) x
    have hanti (a b c : Fin n) : I a b c = -I b a c := by
      have hae : (w1pPartialDerivL b (u a) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
          volume.restrict (Ω : Set _)]
          fun x ↦ -(w1pPartialDerivL a (u b) : EuclideanSpace ℝ (Fin n) → ℝ) x := by
        rw [hskew_lp a b]; exact Lp.coeFn_neg (w1pPartialDerivL a (u b))
      dsimp only [I]
      rw [← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) φ (e c),
        ← setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul (μ := volume) φ (e c),
        ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx; rw [hx, smul_neg]
    have hsym (a b c : Fin n) : I a b c = I a c b := by
      have hrep (p q : Fin n) : I a p q =
          -∫ x, lineDeriv ℝ (∂_{e q} φ : 𝓓(Ω, ℝ)) x (e p) • W1p.value (u a) x := by
        have h1 := (hwd a p).integral_lineDeriv_smul_eq_neg_integral_smul (∂_{e q} φ)
        have h2 : (∫ x, (∂_{e q} φ) x •
            (w1pPartialDerivL p (u a) : EuclideanSpace ℝ (Fin n) → ℝ) x) = I a p q := by
          dsimp only [I]
          exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
            dsimp only; rw [TestFunction.lineDerivOp_apply])
        linarith
      rw [hrep b c, hrep c b]; congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [TestFunction.lineDeriv_lineDerivOp_comm φ (e c) (e b) x])
    have hbraid : I i j k = -I i j k := calc
      I i j k = -I j i k := hanti i j k
      _ = -I j k i := by rw [hsym j i k]
      _ = I k j i := by rw [hanti j k i, neg_neg]
      _ = I k i j := hsym k j i
      _ = -I i k j := hanti k i j
      _ = -I i j k := by rw [hsym i k j]
    change I i j k = 0; linarith
  have hconst_exists (i j : Fin n) :
      ∃ c : ℝ, (w1pPartialDerivL j (u i) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] fun _ ↦ c := by
    have hloc : LocallyIntegrableOn (w1pPartialDerivL j (u i) : EuclideanSpace ℝ (Fin n) → ℝ)
        (Ω : Set (EuclideanSpace ℝ (Fin n))) volume :=
      IntegrableOn.locallyIntegrableOn ((Lp.memLp (w1pPartialDerivL j (u i))).integrable one_le_two)
    have hwf0 : HasWeakFDerivOn volume Ω (w1pPartialDerivL j (u i))
        (fun _ ↦ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) := by
      refine (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.hasWeakFDerivOn_of_forall hloc fun k ↦ ?_
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
        hasWeakLineDerivOn_iff_testFunction]
      refine ⟨inferInstance, hloc, locallyIntegrableOn_zero, fun φ ↦ ?_⟩
      simpa only [zero_apply, smul_zero, integral_zero, neg_zero] using hsecond φ i j k
    have hwf : HasWeakFDerivOn volume Ω (w1pPartialDerivL j (u i))
        (fun x ↦ innerSL ℝ ((0 : Lp (EuclideanSpace ℝ (Fin n)) 2
          (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) x)) := by
      refine hwf0.congr_ae_deriv ?_
      filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
      rw [hx, Pi.zero_apply, map_zero]
    let w : W1p volume Ω 2 := W1p.mk (w1pPartialDerivL j (u i)) 0 hwf
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn.isPreconnected
      (W1p.gradient_mk _ _ hwf)
    rw [show W1p.value w = w1pPartialDerivL j (u i) from W1p.value_mk _ _ hwf] at hc
    exact ⟨c, hc⟩
  choose a_mat ha_mat using hconst_exists
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of a_mat
  have hA_ae_Ω (i j : Fin n) :
      (w1pPartialDerivL j (u i) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] fun _ ↦ A i j := ha_mat i j
  have : (ae (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).NeBot := ae_neBot.mpr (by
    rw [ne_eq, Measure.restrict_eq_zero]; exact Ω.isOpen.measure_ne_zero volume hconn.nonempty)
  have hA_skew : Aᵀ = -A := by
    ext i j
    have hae_neg : (w1pPartialDerivL i (u j) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[
        volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ -(w1pPartialDerivL j (u i) : EuclideanSpace ℝ (Fin n) → ℝ) x := by
      rw [hskew_lp j i]; exact Lp.coeFn_neg (w1pPartialDerivL j (u i))
    have hpt : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), A j i = -A i j := by
      filter_upwards [hA_ae_Ω j i, hA_ae_Ω i j, hae_neg] with x h1 h2 h3; rw [← h1, h3, h2]
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using hpt.exists.choose_spec
  have hdiff_const (i : Fin n) :
      ∃ c : ℝ, W1p.value (u i) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))]
        fun x ↦ (Matrix.toEuclideanLin A x) i + c := by
    let g_i : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ A i j)
    let f_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := innerSL ℝ g_i
    have hf_eq (x : EuclideanSpace ℝ (Fin n)) : f_i x = (Matrix.toEuclideanLin A x) i := by
      simp only [f_i, innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, g_i]
      change ∑ j : Fin n, x j * A i j = (A *ᵥ x.ofLp) i
      simp [Matrix.mulVec, dotProduct, mul_comm]
    obtain ⟨v_i, hv_val, hv_grad⟩ :=
      W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (Omega := Ω)
        (p := 2) hΩ_bdd f_i
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f_i = g_i := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
      ext y; simp [f_i, innerSL_apply_apply, real_inner_comm]
    have hgrad_eq : W1p.gradient (u i - v_i) = 0 := by
      rw [map_sub, sub_eq_zero]
      refine Lp.ext ?_
      have hcoord : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ∀ j : Fin n, W1p.gradient (u i) x j = g_i j := by
        rw [ae_all_iff]; intro j
        filter_upwards [w1pPartialDerivL_apply_ae j (u i), hA_ae_Ω i j] with x hx1 hx2
        have hx1' : W1p.gradient (u i) x j = w1pPartialDerivL j (u i) x := by
          rw [hx1, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
        exact hx1'.trans hx2
      filter_upwards [hcoord, hv_grad] with x hx1 hx2
      rw [hx2, hdual]; exact PiLp.ext fun j ↦ hx1 j
    obtain ⟨c, hc⟩ := W1p.exists_value_ae_eq_const_of_gradient_eq_zero hconn.isPreconnected hgrad_eq
    refine ⟨c, ?_⟩
    filter_upwards [hc, W1p.value_sub_ae (u i) v_i, hv_val] with x h1 h2 h3
    rw [Pi.sub_apply] at h2
    have hsub : W1p.value (u i) x - f_i x = c := by rw [← h3, ← h2]; exact h1
    rw [← hf_eq x]; linarith
  choose b_coord hb_coord using hdiff_const
  refine ⟨A, WithLp.toLp 2 b_coord, hA_skew, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [← coe_ballOpens x₀ r]
    filter_upwards [hb_coord i] with x hx; simpa only [PiLp.add_apply] using hx
  · rw [← coe_ballOpens x₀ r]; exact hA_ae_Ω i j

end KillingLemma

/-! ### 4. Korn's Inequality on Open Balls for Zero-Mean-Skew Fields -/

section BallKorn

private theorem isCompactOperator_sobolevH1VecValueL {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (sobolevH1VecValueL (Ω := Ω)) := by
  have heq : (sobolevH1VecValueL (Ω := Ω) : SobolevH1Vec Ω → _) =
      (sobolevHkVecCastLEL (Ω := Ω) (Nat.zero_le 1) : SobolevHkVec Ω 1 → SobolevHkVec Ω 0) := by
    funext u; refine PiLp.ext fun i ↦ ?_
    have h1 := sobolevHkVecCastLEL_apply (Ω := Ω) (Nat.zero_le 1) (u : SobolevHkVec Ω 1) i
    rw [wkpCastLEL_succ (le_refl 0), wkpCastLEL_refl, ContinuousLinearMap.id_comp,
      Wkp.lowerOrderL_apply, Wkp.lowerOrder_zero] at h1
    rw [sobolevH1VecValueL_apply]; exact h1.symm
  rw [heq]
  obtain ⟨L, hLip, _⟩ := IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  exact isCompactOperator_sobolevHkVecCastLEL_of_isLipschitzDomainWith
    (euclideanSplitEquiv hd).toAffineIsometryEquiv hLip
    (isBoundedLipschitzDomain_iff.mp hΩ).1 zero_lt_one

private theorem inner_lpConst_one_eq_setIntegral {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {s : Set E} [Fact (μ s < ⊤)] (f : Lp ℝ 2 (μ.restrict s)) :
    ⟪Lp.const 2 (μ.restrict s) (1 : ℝ), f⟫_ℝ = ∫ x in s, f x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const 2 (μ.restrict s) (1 : ℝ)] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial, Function.const_apply, mul_one]

private theorem norm_le_of_korn_second_sq {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hKorn₂ : ∀ u : SobolevH1Vec Ω,
      C₁ * ‖u‖ ^ 2 ≤ ‖sobolevSymmStrainL u‖ ^ 2 + ‖sobolevH1VecValueL u‖ ^ 2)
    (u : SobolevH1Vec Ω) :
    ‖u‖ ≤ (Real.sqrt C₁)⁻¹ * ‖sobolevSymmStrainL u‖ +
      ‖((Real.sqrt C₁)⁻¹ • sobolevH1VecValueL (Ω := Ω)) u‖ := by
  have hC₂ : 0 < (Real.sqrt C₁)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hC₁)
  have h1 : ‖u‖ ^ 2 ≤ C₁⁻¹ * (‖sobolevSymmStrainL u‖ ^ 2 + ‖sobolevH1VecValueL u‖ ^ 2) := by
    rw [inv_mul_eq_div, le_div_iff₀' hC₁]; exact hKorn₂ u
  have h2 : ((Real.sqrt C₁)⁻¹) ^ 2 = C₁⁻¹ := by rw [inv_pow, Real.sq_sqrt hC₁.le]
  have h3 : 0 ≤ 2 * ‖sobolevSymmStrainL u‖ * ‖sobolevH1VecValueL u‖ := by positivity
  have hsq : ‖u‖ ^ 2 ≤ ((Real.sqrt C₁)⁻¹ * ‖sobolevSymmStrainL u‖ +
      (Real.sqrt C₁)⁻¹ * ‖sobolevH1VecValueL u‖) ^ 2 := calc
    ‖u‖ ^ 2 ≤ ((Real.sqrt C₁)⁻¹) ^ 2 * (‖sobolevSymmStrainL u‖ ^ 2 +
        ‖sobolevH1VecValueL u‖ ^ 2) := h2 ▸ h1
    _ ≤ ((Real.sqrt C₁)⁻¹) ^ 2 * (‖sobolevSymmStrainL u‖ + ‖sobolevH1VecValueL u‖) ^ 2 := by
        gcongr; nlinarith
    _ = ((Real.sqrt C₁)⁻¹ * ‖sobolevSymmStrainL u‖ +
        (Real.sqrt C₁)⁻¹ * ‖sobolevH1VecValueL u‖) ^ 2 := by ring
  have hlin := (sq_le_sq₀ (norm_nonneg u) (by positivity)).mp hsq
  simpa only [smul_apply, norm_smul, Real.norm_of_nonneg hC₂.le] using hlin

private theorem exists_zeroMeanSkew_submodule {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∃ M : Submodule ℝ (SobolevH1Vec (ballOpens x₀ r)),
      IsClosed (M : Set (SobolevH1Vec (ballOpens x₀ r))) ∧
      Disjoint (sobolevSymmStrainL (Ω := ballOpens x₀ r)).ker M ∧
      ∀ u : SobolevH1Vec (ballOpens x₀ r),
        u ∈ M ↔
          (∀ i : Fin n, ∫ x in (ballOpens x₀ r : Set _), W1p.value (u i) x = 0) ∧
          (∀ i j : Fin n, ∫ x in (ballOpens x₀ r : Set _),
            (w1pPartialDerivL j (u i) x - w1pPartialDerivL i (u j) x) = 0) := by
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ballOpens x₀ r
  let S : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hS : S = Metric.ball x₀ r := coe_ballOpens x₀ r
  have hfin : volume S < ⊤ := by rw [hS]; exact measure_ball_lt_top
  have : Fact (volume S < ⊤) := ⟨hfin⟩
  have hvol_pos : 0 < (volume S).toReal :=
    ENNReal.toReal_pos (by rw [hS]; exact (Metric.measure_ball_pos volume x₀ hr).ne') hfin.ne
  let intCLM : Lp ℝ 2 (volume.restrict S) →L[ℝ] ℝ :=
    innerSL ℝ (Lp.const 2 (volume.restrict S) (1 : ℝ))
  let L_val (i : Fin n) : SobolevH1Vec Ω →L[ℝ] ℝ :=
    intCLM.comp ((PiLp.proj 2 (fun _ : Fin n ↦ Lp ℝ 2 (volume.restrict S)) i).comp
      (sobolevH1VecValueL (Ω := Ω)))
  let L_skew (i j : Fin n) : SobolevH1Vec Ω →L[ℝ] ℝ :=
    intCLM.comp ((w1pPartialDerivL (Ω := Ω) j).comp
      (PiLp.proj 2 (fun _ : Fin n ↦ W1p volume Ω 2) i) -
      (w1pPartialDerivL (Ω := Ω) i).comp (PiLp.proj 2 (fun _ : Fin n ↦ W1p volume Ω 2) j))
  let M : Submodule ℝ (SobolevH1Vec Ω) :=
    (⨅ i : Fin n, (L_val i).ker) ⊓ (⨅ i : Fin n, ⨅ j : Fin n, (L_skew i j).ker)
  have hM_mem (u : SobolevH1Vec Ω) :
      u ∈ M ↔ (∀ i : Fin n, ∫ x in S, W1p.value (u i) x = 0) ∧
        (∀ i j : Fin n, ∫ x in S, (w1pPartialDerivL j (u i) x - w1pPartialDerivL i (u j) x) =
          0) := by
    have hval_eq (i : Fin n) : L_val i u = ∫ x in S, W1p.value (u i) x := by
      simp only [L_val, ContinuousLinearMap.comp_apply, PiLp.proj_apply, sobolevH1VecValueL_apply,
        intCLM, innerSL_apply_apply]
      exact inner_lpConst_one_eq_setIntegral (W1p.value (u i))
    have hskew_eq (i j : Fin n) : L_skew i j u =
        ∫ x in S, (w1pPartialDerivL j (u i) x - w1pPartialDerivL i (u j) x) := by
      simp only [L_skew, ContinuousLinearMap.comp_apply, sub_apply, PiLp.proj_apply, intCLM,
        innerSL_apply_apply]
      rw [inner_lpConst_one_eq_setIntegral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (w1pPartialDerivL j (u i)) (w1pPartialDerivL i (u j))] with x hx
      simpa only [Pi.sub_apply] using hx
    simp only [M, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, hval_eq, hskew_eq]
  have hM_closed : IsClosed (M : Set (SobolevH1Vec Ω)) := by
    let M₁ : Submodule ℝ (SobolevH1Vec Ω) := ⨅ i : Fin n, (L_val i).ker
    let M₂ : Submodule ℝ (SobolevH1Vec Ω) := ⨅ i : Fin n, ⨅ j : Fin n, (L_skew i j).ker
    have h1 : IsClosed (M₁ : Set (SobolevH1Vec Ω)) := by
      dsimp only [M₁]; rw [Submodule.coe_iInf]; exact isClosed_iInter fun i ↦ (L_val i).isClosed_ker
    have h2 : IsClosed (M₂ : Set (SobolevH1Vec Ω)) := by
      dsimp only [M₂]; rw [Submodule.coe_iInf]
      refine isClosed_iInter fun i ↦ ?_
      rw [Submodule.coe_iInf]; exact isClosed_iInter fun j ↦ (L_skew i j).isClosed_ker
    simpa only [M, Submodule.coe_inf] using h1.inter h2
  have hdisj : Disjoint (sobolevSymmStrainL (Ω := Ω)).ker M := by
    rw [Submodule.disjoint_def]
    intro u hu_ker hu_M
    obtain ⟨hval_int, hskew_int⟩ := (hM_mem u).mp hu_M
    obtain ⟨A, b, hA_skew, hu_val, hu_der⟩ :=
      exists_skew_const_of_sobolevSymmStrainL_eq_zero_ball hn x₀ hr (LinearMap.mem_ker.mp hu_ker)
    have hA_zero : A = 0 := by
      ext i j
      have h2 : (∫ x in S, (w1pPartialDerivL j (u i) x - w1pPartialDerivL i (u j) x)) =
          (volume S).toReal * (A i j - A j i) := by
        rw [show (volume S).toReal * (A i j - A j i) = ∫ _x in S, (A i j - A j i) by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]]
        refine integral_congr_ae ?_
        have h1' : (w1pPartialDerivL j (u i) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict S]
            fun _ ↦ A i j := hS.symm ▸ hu_der i j
        have h2' : (w1pPartialDerivL i (u j) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict S]
            fun _ ↦ A j i := hS.symm ▸ hu_der j i
        filter_upwards [h1', h2'] with x hx1 hx2; rw [hx1, hx2]
      have hji : A j i = -A i j := by
        simpa only [Matrix.transpose_apply, Matrix.neg_apply] using
          congrArg (fun N : Matrix (Fin n) (Fin n) ℝ ↦ N i j) hA_skew
      have hmul : (volume S).toReal * (2 * A i j) = 0 := by
        rw [hji, sub_neg_eq_add, ← two_mul] at h2; linarith [hskew_int i j]
      have h2A : 2 * A i j = 0 := (mul_eq_zero.mp hmul).resolve_left hvol_pos.ne'
      simp only [Matrix.zero_apply]; linarith
    have hb_zero : b = 0 := by
      refine PiLp.ext fun i ↦ ?_
      have h2 : (∫ x in S, W1p.value (u i) x) = (volume S).toReal * b i := by
        rw [show (volume S).toReal * b i = ∫ _x in S, b i by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def]]
        refine integral_congr_ae ?_
        have hv' : (W1p.value (u i) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict S]
            fun x ↦ (Matrix.toEuclideanLin A x + b) i := hS.symm ▸ hu_val i
        filter_upwards [hv'] with x hx
        rw [hx, hA_zero, map_zero, LinearMap.zero_apply, zero_add]
      have hmul : (volume S).toReal * b i = 0 := by linarith [hval_int i]
      exact (mul_eq_zero.mp hmul).resolve_left hvol_pos.ne'
    refine PiLp.ext fun i ↦ W1p.ext_value ?_
    rw [show W1p.value ((0 : SobolevH1Vec Ω) i) = 0 by rw [PiLp.zero_apply, map_zero]]
    refine Lp.eq_zero_iff_ae_eq_zero.mpr ?_
    have hv' : (W1p.value (u i) : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict S]
        fun x ↦ (Matrix.toEuclideanLin A x + b) i := hS.symm ▸ hu_val i
    filter_upwards [hv'] with x hx; rw [hx, hA_zero, hb_zero]; simp
  exact ⟨M, hM_closed, hdisj, hM_mem⟩

private theorem korn_grad_sq_le_of_coercive_on_zeroMean {n : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    (hvol_pos : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin n)))).toReal)
    {c : ℝ} (hc : 0 < c)
    (hcoerc : ∀ u' : SobolevH1Vec Ω,
      (∀ i : Fin n, ∫ x in (Ω : Set _), W1p.value (u' i) x = 0) →
      (∀ i j : Fin n, ∫ x in (Ω : Set _),
        (w1pPartialDerivL j (u' i) x - w1pPartialDerivL i (u' j) x) = 0) →
      c * ‖u'‖ ≤ ‖sobolevSymmStrainL u'‖)
    (u : SobolevH1Vec Ω)
    (hskew_u : ∀ i j : Fin n, ∫ x in (Ω : Set _),
      (w1pPartialDerivL j (u i) x - w1pPartialDerivL i (u j) x) = 0) :
    ‖sobolevGradL u‖ ^ 2 ≤ (c⁻¹) ^ 2 * ‖sobolevSymmStrainL u‖ ^ 2 := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  let m : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i ↦ (volume S).toReal⁻¹ * ∫ x in S, W1p.value (u i) x
  let u' : SobolevH1Vec Ω := u - constW1pVec hfin m
  have hcomp (i : Fin n) : u' i = u i - constW1p hfin (m i) := by simp [u', constW1pVec_apply]
  have hmean : ∀ i : Fin n, ∫ x in S, W1p.value (u' i) x = 0 := fun i ↦ by
    have hae : W1p.value (u' i) =ᵐ[volume.restrict S] fun x ↦ W1p.value (u i) x - m i := by
      rw [hcomp i]
      filter_upwards [W1p.value_sub_ae (u i) (constW1p hfin (m i)),
        value_constW1p_ae hfin (m i)] with x hx1 hx2
      simpa only [Pi.sub_apply, hx2] using hx1
    have hint_u : Integrable (fun x ↦ W1p.value (u i) x) (volume.restrict S) :=
      (Lp.memLp (W1p.value (u i))).integrable one_le_two
    rw [integral_congr_ae hae, integral_sub hint_u (integrable_const (m i)), setIntegral_const,
      smul_eq_mul, Measure.real_def]
    have hm_i : m i = (volume S).toReal⁻¹ * ∫ x in S, W1p.value (u i) x := rfl
    rw [hm_i, ← mul_assoc, mul_inv_cancel₀ hvol_pos.ne', one_mul, sub_self]
  have hd (i j : Fin n) : w1pPartialDerivL j (u' i) = w1pPartialDerivL j (u i) := by
    rw [hcomp i, map_sub, w1pPartialDerivL_constW1p, sub_zero]
  have hskew' : ∀ i j : Fin n, ∫ x in S,
      (w1pPartialDerivL j (u' i) x - w1pPartialDerivL i (u' j) x) = 0 := fun i j ↦ by
    rw [hd i j, hd j i]; exact hskew_u i j
  have hgrad_eq : sobolevGradL u' = sobolevGradL u :=
    PiLp.ext fun i ↦ PiLp.ext fun j ↦ by simp only [sobolevGradL_apply, hd]
  have hstrain_eq : sobolevSymmStrainL u' = sobolevSymmStrainL u :=
    PiLp.ext fun i ↦ PiLp.ext fun j ↦ by simp only [sobolevSymmStrainL_apply, hd]
  have h1 : ‖sobolevGradL u'‖ ^ 2 ≤ ‖u'‖ ^ 2 := by
    have hdecomp := norm_sobolevH1Vec_sq_eq u'
    have hnn : 0 ≤ ‖sobolevH1VecValueL u'‖ ^ 2 := sq_nonneg _
    linarith
  have h2 : ‖u'‖ ≤ c⁻¹ * ‖sobolevSymmStrainL u'‖ := by
    rw [inv_mul_eq_div, le_div_iff₀' hc]; exact hcoerc u' hmean hskew'
  have h3 : ‖u'‖ ^ 2 ≤ (c⁻¹) ^ 2 * ‖sobolevSymmStrainL u'‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg u') h2 2
  rw [← hgrad_eq, ← hstrain_eq]; exact h1.trans h3

/-- **Korn's inequality on open Euclidean balls without the $L^2$ term**: on any open ball
`Metric.ball x₀ r` (`0 < n`, `0 < r`), there exists `C > 0` such that every `W^{1,2}` vector field
`(v, Dv)` whose Jacobian has vanishing mean skew-symmetric part satisfies
`∫_B ‖Dv‖² ≤ C² ∫_B ‖sym(Dv)‖²`. -/
theorem exists_korn_ball_of_integral_skew_eq_zero {n : ℕ} (hn : 0 < n)
    (x₀ : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (Dv : EuclideanSpace ℝ (Fin n) →
          (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))),
        MemVectorW12 (ballOpens x₀ r) v Dv →
        (∀ i j : Fin n,
          ∫ x in Metric.ball x₀ r,
            (fderivMatrix (Dv x) i j - fderivMatrix (Dv x) j i) = 0) →
        ∫ x in Metric.ball x₀ r, ‖fderivMatrix (Dv x)‖ ^ 2 ≤
          C ^ 2 * ∫ x in Metric.ball x₀ r,
            ‖(1 / 2 : ℝ) • (fderivMatrix (Dv x) + (fderivMatrix (Dv x))ᵀ)‖ ^ 2 := by
  let Ω : Opens (EuclideanSpace ℝ (Fin n)) := ballOpens x₀ r
  have hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
    dsimp only [Ω]; rw [coe_ballOpens]; exact isBoundedLipschitzDomain_ball hn x₀ hr
  have hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤ := by
    dsimp only [Ω]; rw [coe_ballOpens]; exact measure_ball_lt_top
  have hvol_pos : 0 < (volume (Ω : Set (EuclideanSpace ℝ (Fin n)))).toReal :=
    ENNReal.toReal_pos
      (by dsimp only [Ω]; rw [coe_ballOpens]; exact (Metric.measure_ball_pos volume x₀ hr).ne')
      hfin.ne
  obtain ⟨C₁, hC₁, hKorn₂⟩ := korn_second_inequality_proof hn hΩ
  have hK : IsCompactOperator ((Real.sqrt C₁)⁻¹ • sobolevH1VecValueL (Ω := Ω)) :=
    (isCompactOperator_sobolevH1VecValueL hn hΩ).smul (Real.sqrt C₁)⁻¹
  obtain ⟨M, hM_closed, hdisj, hM_mem⟩ := exists_zeroMeanSkew_submodule hn x₀ hr
  obtain ⟨c, hc, hlin⟩ := ContinuousLinearMap.exists_pos_mul_norm_le_of_compact_estimate
    (sobolevSymmStrainL (Ω := Ω)) hK (norm_le_of_korn_second_sq hC₁ hKorn₂) hM_closed hdisj
  refine ⟨c⁻¹, inv_pos.mpr hc, fun v Dv hv hskew ↦ ?_⟩
  obtain ⟨u, _, hu_der⟩ := exists_sobolevH1Vec_of_memVectorW12 hv
  have hskew_u (i j : Fin n) : ∫ x in (Ω : Set _),
      (w1pPartialDerivL j (u i) x - w1pPartialDerivL i (u j) x) = 0 := by
    have hae : (fun x ↦ w1pPartialDerivL j (u i) x - w1pPartialDerivL i (u j) x) =ᵐ[
        volume.restrict (Ω : Set _)] fun x ↦ fderivMatrix (Dv x) i j - fderivMatrix (Dv x) j i := by
      filter_upwards [hu_der i j, hu_der j i] with x hx1 hx2; rw [hx1, hx2]
    rw [integral_congr_ae hae]; dsimp only [Ω]; rw [coe_ballOpens]; exact hskew i j
  rw [← coe_ballOpens x₀ r, ← norm_sobolevGradL_sq_eq_integral hu_der,
    ← norm_sobolevSymmStrainL_sq_eq_integral hu_der]
  exact korn_grad_sq_le_of_coercive_on_zeroMean hfin hvol_pos hc
    (fun u' h1 h2 ↦ hlin u' ((hM_mem u').mpr ⟨h1, h2⟩)) u hskew_u

end BallKorn

end PaperLib.GeometricRigidity
