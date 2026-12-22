/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.NeumannSpectrum.Basic
public import PaperLib.Analysis.Spectral.NeumannSpectrum.WeightedForm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Sobolev.W1p.ChangeOfVariables

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Sobolev.W1p.Zero
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# `C¹`-Diffeomorphism Pullback of the Variational Neumann Spectrum

Pulls back the Neumann Dirichlet and `L²` bilinear forms on `W^{1,2}(Ω)` along a `C¹`
diffeomorphism `Φ : Ω ≃ Ω'` with inverse `Ψ : Ω' ≃ Ω` and uniform first-derivative and Jacobian
bounds, obtaining a uniformly elliptic matrix-weighted Dirichlet form `a_{A, Ω'}` and a uniformly
bounded positive weighted `L²_{1/f}(Ω')` form `b_{f, Ω'}` on `W^{1,2}(Ω')`
(`PaperLib.Analysis.Spectral.NeumannSpectrum.WeightedForm`) whose Courant–Fischer min-max
eigenvalues coincide with `TauCeti.PDE.neumannEigenvalue Ω k` for every `k : ℕ`.

## Main declarations

* `NeumannSpectrum.pullbackMatrix`, `NeumannSpectrum.pullbackWeight`,
  `NeumannSpectrum.isUniformlyEllipticMatrix_pullbackMatrix`,
  `NeumannSpectrum.isUniformlyBoundedPosWeight_pullbackWeight`: metric pullback matrix
  `A(y) = |det DΦ(Ψ y)|⁻¹ DΦ(Ψ y) DΦ(Ψ y)ᵀ` and Jacobian weight `f(y) = |det DΦ(Ψ y)|` and their
  uniform ellipticity and boundedness.
* `NeumannSpectrum.neumannDirichletBilin_compL_eq`, `NeumannSpectrum.neumannL2Bilin_compL_eq`,
  `NeumannSpectrum.neumannEigenvalue_eq_weightedEigenvalue`: exact pullback identities for the
  Dirichlet form, `L²` form, and `0`-indexed variational Neumann eigenvalues.
* `NeumannSpectrum.weightedEigenvalue_one_le_rayleigh`,
  `NeumannSpectrum.neumannEigenvalue_one_le_pullback_rayleigh`,
  `NeumannSpectrum.weightedEigenvalue_one_two_le_of_ortho_pair`,
  `NeumannSpectrum.neumannEigenvalue_one_two_le_of_pullback_ortho_pair`,
  `NeumannSpectrum.mem_weightedGenEigenspace_of_rayleigh_eq_one`,
  `NeumannSpectrum.mem_weightedGenEigenspace_of_rayleigh_eq_two`: Rayleigh upper bounds and
  generalized eigenspace equality characterizations for the first and second positive Neumann
  eigenvalues.

## References

* Corentin Léna, Jonathan Rohleder, *Estimates for the lowest Neumann eigenvalues of
  parallelograms and domains of constant width*, arXiv:2305.11799 (2023) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

namespace NeumannSpectrum

open Filter _root_.MeasureTheory Module Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Matrix NNReal Topology

/-! ### Section 1: `C¹`-Diffeomorphism Pullback and Eigenvalue Invariance -/

section DiffeomorphismPullback

variable {n : ℕ}

/-- Action of a real `n × n` matrix `M` on `EuclideanSpace ℝ (Fin n)`. -/
private def matVecEuclid (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (M *ᵥ v.ofLp)

private theorem continuousOn_finset_sum_fn {α ι M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {t : Set α} {f : ι → α → M} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem inner_matVecEuclid_transpose (M : Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪matVecEuclid M u, v⟫_ℝ = ⟪u, matVecEuclid Mᵀ v⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, matVecEuclid,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- The metric pullback matrix `A(y) = |det DΦ(Ψ y)|⁻¹ M(y) M(y)ᵀ` on `Ω'`, where `M(y)` is the
matrix of `DΦ(Ψ y)` in the standard basis. -/
@[expose] def pullbackMatrix (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let M := LinearMap.toMatrix' (e.conj (fderiv ℝ Φ (Ψ y)).toLinearMap)
  |(fderiv ℝ Φ (Ψ y)).det|⁻¹ • (M * Mᵀ)

/-- Definitional unfolding of `pullbackMatrix`. -/
theorem pullbackMatrix_def (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    pullbackMatrix Φ Ψ y =
      let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
      let M := LinearMap.toMatrix' (e.conj (fderiv ℝ Φ (Ψ y)).toLinearMap)
      |(fderiv ℝ Φ (Ψ y)).det|⁻¹ • (M * Mᵀ) := rfl

@[simp, grind =]
theorem pullbackMatrix_apply (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    pullbackMatrix Φ Ψ y =
      let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
      let M := LinearMap.toMatrix' (e.conj (fderiv ℝ Φ (Ψ y)).toLinearMap)
      |(fderiv ℝ Φ (Ψ y)).det|⁻¹ • (M * Mᵀ) := rfl

/-- The Jacobian pullback weight `f(y) = |det DΦ(Ψ y)|` on `Ω'`. -/
@[expose] def pullbackWeight (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  |(fderiv ℝ Φ (Ψ y)).det|

/-- Definitional unfolding of `pullbackWeight`. -/
theorem pullbackWeight_def (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    pullbackWeight Φ Ψ y = |(fderiv ℝ Φ (Ψ y)).det| := rfl

@[simp, grind =]
theorem pullbackWeight_apply (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) :
    pullbackWeight Φ Ψ y = |(fderiv ℝ Φ (Ψ y)).det| := rfl

private theorem matVecEuclid_toMatrix'_conj
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    matVecEuclid
      (LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).conj T.toLinearMap)) v =
      T v := by
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  have hM : LinearMap.toMatrix' (e.conj T.toLinearMap) *ᵥ v.ofLp = (T v).ofLp := by
    change (LinearMap.toMatrix' (e.conj T.toLinearMap)).mulVecLin v.ofLp =
      (e.conj T.toLinearMap) v.ofLp
    rw [LinearMap.mulVecLin_toMatrix']
  ext i; exact congrFun hM i

private theorem matVecEuclid_transpose_toMatrix'_conj
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    matVecEuclid
      (LinearMap.toMatrix' ((WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).conj T.toLinearMap))ᵀ v =
      T.adjoint v := by
  refine ext_inner_right ℝ fun z ↦ ?_
  rw [real_inner_comm, ← inner_matVecEuclid_transpose, matVecEuclid_toMatrix'_conj,
    real_inner_comm, ← ContinuousLinearMap.adjoint_inner_left]

private theorem matVecEuclid_pullbackMatrix
    (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y v : EuclideanSpace ℝ (Fin n)) :
    matVecEuclid (pullbackMatrix Φ Ψ y) v =
      |(fderiv ℝ Φ (Ψ y)).det|⁻¹ • (fderiv ℝ Φ (Ψ y)) ((fderiv ℝ Φ (Ψ y)).adjoint v) := by
  have h1 := congrArg WithLp.ofLp (matVecEuclid_transpose_toMatrix'_conj (fderiv ℝ Φ (Ψ y)) v)
  have h2 := congrArg WithLp.ofLp
    (matVecEuclid_toMatrix'_conj (fderiv ℝ Φ (Ψ y)) ((fderiv ℝ Φ (Ψ y)).adjoint v))
  dsimp only [matVecEuclid] at h1 h2; ext i
  simp only [pullbackMatrix_apply, matVecEuclid, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  rw [h1, h2]

private theorem inner_matVecEuclid_pullbackMatrix
    (Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (y u v : EuclideanSpace ℝ (Fin n)) :
    ⟪matVecEuclid (pullbackMatrix Φ Ψ y) u, v⟫_ℝ =
      |(fderiv ℝ Φ (Ψ y)).det|⁻¹ *
        ⟪(fderiv ℝ Φ (Ψ y)).adjoint u, (fderiv ℝ Φ (Ψ y)).adjoint v⟫_ℝ := by
  rw [matVecEuclid_pullbackMatrix, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_right]

private theorem abs_det_le_factorial_mul_pow
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {L : ℝ} (hL : 0 ≤ L) (hT : ‖T‖ ≤ L) : |T.det| ≤ (n.factorial : ℝ) * L ^ n := by
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let M := LinearMap.toMatrix' (e.conj T.toLinearMap)
  have hdet_eq : T.det = M.det := by
    have h1 : (e.conj T.toLinearMap).det = T.det := LinearMap.det_conj T.toLinearMap e
    have h2 : M.mulVecLin.det = M.det := Matrix.det_mulVecLin M
    rw [LinearMap.mulVecLin_toMatrix'] at h2; exact h1.symm.trans h2
  have hentry : ∀ i j : Fin n, |M i j| ≤ L := fun i j ↦ by
    let ej : Fin n → ℝ := Pi.single j 1
    have hMij : M i j = (T (WithLp.toLp 2 ej)).ofLp i := by
      have h := congrFun (Matrix.mulVecLin_apply M ej) i
      rw [LinearMap.mulVecLin_toMatrix'] at h
      have hmv : (M *ᵥ ej) i = M i j := by simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
      exact hmv.symm.trans h.symm
    have hnorm1 : ‖WithLp.toLp 2 ej‖ ≤ 1 := by
      rw [PiLp.norm_eq_of_L2]
      have hsum : (∑ k : Fin n, ‖ej k‖ ^ 2) = 1 := by simp [ej, Pi.single_apply]
      rw [hsum, Real.sqrt_one]
    calc |M i j| = |(T (WithLp.toLp 2 ej)).ofLp i| := by rw [hMij]
      _ ≤ ‖T (WithLp.toLp 2 ej)‖ := PiLp.norm_apply_le (T (WithLp.toLp 2 ej)) i
      _ ≤ ‖T‖ * ‖WithLp.toLp 2 ej‖ := T.le_opNorm _
      _ ≤ L * 1 := mul_le_mul hT hnorm1 (norm_nonneg _) hL
      _ = L := mul_one L
  rw [hdet_eq, Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i : Fin n, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, |M (σ i) i| := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;>
          simp [Units.smul_def, h, Finset.abs_prod]
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), L ^ n := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        have hprod : ∀ s : Finset (Fin n), (∏ i ∈ s, |M (σ i) i|) ≤ L ^ s.card := by
          intro s; induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
            exact mul_le_mul (hentry (σ a) a) ih (Finset.prod_nonneg fun i _ ↦ abs_nonneg _) hL
        exact (hprod Finset.univ).trans_eq (by simp)
    _ = (n.factorial : ℝ) * L ^ n := by simp [Fintype.card_perm, Fintype.card_fin]

private theorem fderiv_inv_comp_eq_id {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hleft : LeftInvOn Ψ Φ Ω)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set _)) :
    (fderiv ℝ Ψ (Φ x)).comp (fderiv ℝ Φ x) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
  have hΦx := (hΦ.differentiableOn one_ne_zero x hx).differentiableAt (Ω.isOpen.mem_nhds hx)
  have hΨΦx := (hΨ.differentiableOn one_ne_zero (Φ x) (hmapsΦ hx)).differentiableAt
    (Ω'.isOpen.mem_nhds (hmapsΦ hx))
  have hev : (Ψ ∘ Φ) =ᶠ[𝓝 x] id :=
    Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) fun z hz ↦ hleft hz
  rw [← fderiv_comp x hΨΦx hΦx, hev.fderiv_eq, fderiv_id]

private theorem fderiv_comp_inv_eq_id {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΨ : MapsTo Ψ Ω' Ω) (hright : RightInvOn Ψ Φ Ω')
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ (Ω' : Set _)) :
    (fderiv ℝ Φ (Ψ y)).comp (fderiv ℝ Ψ y) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
  fderiv_inv_comp_eq_id hΨ hΦ hmapsΨ hright hy

private theorem fderiv_inv_det_lower_bound {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hleft : LeftInvOn Ψ Φ Ω)
    {L₁ : ℝ} (hL₁ : ∀ x ∈ (Ω : Set _), ‖fderiv ℝ Φ x‖ ≤ L₁) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ y ∈ (Ω' : Set _),
      ∀ x ∈ (Ω : Set _), Φ x = y → c' ≤ |(fderiv ℝ Ψ y).det| := by
  let M₁ : ℝ := max 1 L₁; have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 L₁)
  let B₁ : ℝ := (n.factorial : ℝ) * M₁ ^ n
  have hB₁ : 0 < B₁ := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos hM₁ n)
  refine ⟨B₁⁻¹, inv_pos.mpr hB₁, fun y _ x hx hΦxy ↦ ?_⟩
  have hdet_mul : |(fderiv ℝ Ψ y).det| * |(fderiv ℝ Φ x).det| = 1 := by
    have h := congrArg ContinuousLinearMap.det (fderiv_inv_comp_eq_id hΦ hΨ hmapsΦ hleft hx)
    change LinearMap.det ((fderiv ℝ Ψ (Φ x)).toLinearMap.comp (fderiv ℝ Φ x).toLinearMap) =
      LinearMap.det (LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ (Fin n))) at h
    rw [LinearMap.det_comp, LinearMap.det_id, hΦxy] at h; simpa [abs_mul] using congrArg abs h
  have hΦ_le : |(fderiv ℝ Φ x).det| ≤ B₁ :=
    abs_det_le_factorial_mul_pow (fderiv ℝ Φ x) hM₁.le ((hL₁ x hx).trans (le_max_right 1 L₁))
  have hΦ_pos : 0 < |(fderiv ℝ Φ x).det| := by
    by_contra h0
    have heq0 : |(fderiv ℝ Φ x).det| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
    rw [heq0, mul_zero] at hdet_mul; norm_num at hdet_mul
  rw [eq_inv_of_mul_eq_one_left hdet_mul]; exact inv_anti₀ hΦ_pos hΦ_le

private theorem aestronglyMeasurable_pullbackMatrix {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΨ : MapsTo Ψ Ω' Ω) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hdet : ∀ x ∈ (Ω : Set _), c₀ ≤ |(fderiv ℝ Φ x).det|) :
    AEStronglyMeasurable (pullbackMatrix Φ Ψ) (volume.restrict (Ω' : Set _)) := by
  have hcont_fderiv : ContinuousOn (fun y ↦ fderiv ℝ Φ (Ψ y)) (Ω' : Set _) :=
    (hΦ.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).comp hΨ.continuousOn hmapsΨ
  have hcont_inv : ContinuousOn (fun y ↦ |(fderiv ℝ Φ (Ψ y)).det|⁻¹) (Ω' : Set _) :=
    ((ContinuousLinearMap.continuous_det.comp_continuousOn hcont_fderiv).abs).inv₀ fun y hy ↦
      ne_of_gt (lt_of_lt_of_le hc₀ (hdet (Ψ y) (hmapsΨ hy)))
  let e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  let M : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
    fun y ↦ LinearMap.toMatrix' (e.conj (fderiv ℝ Φ (Ψ y)).toLinearMap)
  have hentry : ∀ i j : Fin n, ContinuousOn (fun y ↦ M y i j) (Ω' : Set _) := fun i j ↦ by
    let ej : Fin n → ℝ := Pi.single j 1
    have heval : ∀ y, M y i j = ⟪EuclideanSpace.single i (1 : ℝ),
        (fderiv ℝ Φ (Ψ y)) (WithLp.toLp 2 ej)⟫_ℝ := fun y ↦ by
      have h := congrFun (Matrix.mulVecLin_apply (M y) ej) i
      rw [LinearMap.mulVecLin_toMatrix'] at h
      have hmv : (M y *ᵥ ej) i = M y i j := by simp [ej, Matrix.mulVec, dotProduct, Pi.single_apply]
      have hinner : ⟪EuclideanSpace.single i (1 : ℝ), (fderiv ℝ Φ (Ψ y)) (WithLp.toLp 2 ej)⟫_ℝ =
          ((fderiv ℝ Φ (Ψ y)) (WithLp.toLp 2 ej)).ofLp i := by
        simp [EuclideanSpace.single, PiLp.inner_apply]
      exact (hmv.symm.trans h.symm).trans hinner.symm
    simp_rw [heval]; exact continuousOn_const.inner (hcont_fderiv.clm_apply continuousOn_const)
  have hcont_pi : ContinuousOn (fun y (i j : Fin n) ↦ pullbackMatrix Φ Ψ y i j) (Ω' : Set _) :=
    continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ by
      simp only [pullbackMatrix_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.transpose_apply, smul_eq_mul]
      refine hcont_inv.mul (continuousOn_finset_sum_fn (Finset.univ : Finset (Fin n)) fun k _ ↦ ?_)
      exact (hentry i k).mul (hentry j k)
  exact hcont_pi.aestronglyMeasurable Ω'.isOpen.measurableSet

/-- Under a `C¹` diffeomorphism `Φ : Ω ≃ Ω'` with inverse `Ψ : Ω' ≃ Ω` and uniform first-derivative
and Jacobian bounds, `pullbackMatrix Φ Ψ` is uniformly elliptic on `Ω'`. -/
theorem isUniformlyEllipticMatrix_pullbackMatrix {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΨ : MapsTo Ψ Ω' Ω) (hright : RightInvOn Ψ Φ Ω') {L₁ L₂ c₀ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Ψ y‖ ≤ L₂) (hc₀ : 0 < c₀)
    (hdet : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), c₀ ≤ |(fderiv ℝ Φ x).det|) :
    IsUniformlyEllipticMatrix Ω' (pullbackMatrix Φ Ψ) := by
  refine ⟨aestronglyMeasurable_pullbackMatrix hΦ hΨ hmapsΨ hc₀ hdet, fun y _ ↦ ?_, ?_⟩
  · simp only [pullbackMatrix_apply, Matrix.transpose_smul, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · let M₁ : ℝ := max 1 L₁; let M₂ : ℝ := max 1 L₂
    have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 L₁)
    have hM₂ : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left 1 L₂)
    let B₁ : ℝ := (n.factorial : ℝ) * M₁ ^ n
    have hB₁ : 0 < B₁ := mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) (pow_pos hM₁ n)
    let α_min : ℝ := B₁⁻¹ * (M₂ ^ 2)⁻¹
    have hαmin : 0 < α_min := mul_pos (inv_pos.mpr hB₁) (inv_pos.mpr (pow_pos hM₂ 2))
    let α_max : ℝ := max α_min (c₀⁻¹ * M₁ ^ 2)
    refine ⟨α_min, α_max, hαmin, le_max_left _ _, fun y hy v ↦ ⟨?_, ?_⟩⟩
    · have hΨy : Ψ y ∈ (Ω : Set _) := hmapsΨ hy
      have hdet_pos : 0 < |(fderiv ℝ Φ (Ψ y)).det| := lt_of_lt_of_le hc₀ (hdet (Ψ y) hΨy)
      have hinv_ge : B₁⁻¹ ≤ |(fderiv ℝ Φ (Ψ y)).det|⁻¹ := inv_anti₀ hdet_pos
        (abs_det_le_factorial_mul_pow (fderiv ℝ Φ (Ψ y)) hM₁.le
          ((hL₁ (Ψ y) hΨy).trans (le_max_right 1 L₁)))
      have hadj_comp : (fderiv ℝ Ψ y).adjoint.comp (fderiv ℝ Φ (Ψ y)).adjoint =
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
        rw [← ContinuousLinearMap.adjoint_comp, fderiv_comp_inv_eq_id hΦ hΨ hmapsΨ hright hy,
          ContinuousLinearMap.adjoint_id]
      have hv_le : ‖v‖ ≤ M₂ * ‖(fderiv ℝ Φ (Ψ y)).adjoint v‖ := by
        calc ‖v‖ = ‖((fderiv ℝ Ψ y).adjoint.comp (fderiv ℝ Φ (Ψ y)).adjoint) v‖ := by
              rw [hadj_comp, ContinuousLinearMap.id_apply]
          _ ≤ ‖(fderiv ℝ Ψ y).adjoint‖ * ‖(fderiv ℝ Φ (Ψ y)).adjoint v‖ :=
              (fderiv ℝ Ψ y).adjoint.le_opNorm _
          _ ≤ M₂ * ‖(fderiv ℝ Φ (Ψ y)).adjoint v‖ := by
              rw [LinearIsometryEquiv.norm_map]
              exact mul_le_mul_of_nonneg_right
                ((hL₂ y hy).trans (le_max_right 1 L₂)) (norm_nonneg _)
      have hsq_le : (M₂ ^ 2)⁻¹ * ‖v‖ ^ 2 ≤ ‖(fderiv ℝ Φ (Ψ y)).adjoint v‖ ^ 2 := by
        rw [inv_mul_le_iff₀ (pow_pos hM₂ 2)]
        nlinarith [norm_nonneg v, norm_nonneg ((fderiv ℝ Φ (Ψ y)).adjoint v)]
      change α_min * ‖v‖ ^ 2 ≤ ⟪matVecEuclid (pullbackMatrix Φ Ψ y) v, v⟫_ℝ
      rw [inner_matVecEuclid_pullbackMatrix, real_inner_self_eq_norm_sq, mul_assoc]
      exact mul_le_mul hinv_ge hsq_le
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg hM₂.le 2)) (sq_nonneg _))
        (inv_nonneg.mpr hdet_pos.le)
    · have hΨy : Ψ y ∈ (Ω : Set _) := hmapsΨ hy
      have hdet_pos : 0 < |(fderiv ℝ Φ (Ψ y)).det| := lt_of_lt_of_le hc₀ (hdet (Ψ y) hΨy)
      have hinv_le : |(fderiv ℝ Φ (Ψ y)).det|⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀ (hdet (Ψ y) hΨy)
      have hT : ‖fderiv ℝ Φ (Ψ y)‖ ≤ M₁ := (hL₁ (Ψ y) hΨy).trans (le_max_right 1 L₁)
      change ‖matVecEuclid (pullbackMatrix Φ Ψ y) v‖ ≤ α_max * ‖v‖
      rw [matVecEuclid_pullbackMatrix, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hdet_pos)]
      calc |(fderiv ℝ Φ (Ψ y)).det|⁻¹ * ‖(fderiv ℝ Φ (Ψ y)) ((fderiv ℝ Φ (Ψ y)).adjoint v)‖
          ≤ c₀⁻¹ * (‖fderiv ℝ Φ (Ψ y)‖ * (‖(fderiv ℝ Φ (Ψ y)).adjoint‖ * ‖v‖)) :=
            mul_le_mul hinv_le (((fderiv ℝ Φ (Ψ y)).le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((fderiv ℝ Φ (Ψ y)).adjoint.le_opNorm v) (norm_nonneg _)))
              (norm_nonneg _) (inv_nonneg.mpr hc₀.le)
        _ ≤ c₀⁻¹ * (M₁ * (M₁ * ‖v‖)) := by
            rw [LinearIsometryEquiv.norm_map]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hT
              (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hM₁.le) (inv_nonneg.mpr hc₀.le)
        _ = (c₀⁻¹ * M₁ ^ 2) * ‖v‖ := by ring
        _ ≤ α_max * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)

/-- Under a `C¹` diffeomorphism `Φ : Ω ≃ Ω'` with inverse `Ψ : Ω' ≃ Ω` and uniform first-derivative
and Jacobian bounds, `pullbackWeight Φ Ψ` is uniformly bounded and positive on `Ω'`. -/
theorem isUniformlyBoundedPosWeight_pullbackWeight {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΨ : MapsTo Ψ Ω' Ω) {L₁ c₀ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Φ x‖ ≤ L₁) (hc₀ : 0 < c₀)
    (hdet : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), c₀ ≤ |(fderiv ℝ Φ x).det|) :
    IsUniformlyBoundedPosWeight Ω' (pullbackWeight Φ Ψ) := by
  have hcont_fderiv : ContinuousOn (fun y ↦ fderiv ℝ Φ (Ψ y)) (Ω' : Set _) :=
    (hΦ.continuousOn_fderiv_of_isOpen Ω.isOpen le_rfl).comp hΨ.continuousOn hmapsΨ
  have hcont : ContinuousOn (pullbackWeight Φ Ψ) (Ω' : Set _) :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn hcont_fderiv).abs
  let M₁ : ℝ := max 1 L₁; have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 L₁)
  let B₁ : ℝ := (n.factorial : ℝ) * M₁ ^ n
  refine ⟨hcont.aestronglyMeasurable Ω'.isOpen.measurableSet, c₀, max c₀ B₁, hc₀,
    le_max_left _ _, ?_⟩
  filter_upwards [ae_restrict_mem Ω'.isOpen.measurableSet] with y hy
  have hΨy : Ψ y ∈ (Ω : Set _) := hmapsΨ hy
  exact ⟨hdet (Ψ y) hΨy, (abs_det_le_factorial_mul_pow (fderiv ℝ Φ (Ψ y)) hM₁.le
    ((hL₁ (Ψ y) hΨy).trans (le_max_right 1 L₁))).trans (le_max_right _ _)⟩

private theorem integral_comp_diffeo {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω')
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    (∫ y in (Ω' : Set _), g y) = ∫ x in (Ω : Set _), |(fderiv ℝ Φ x).det| * g (Φ x) := by
  have himg : Φ '' (Ω : Set _) = (Ω' : Set _) :=
    Set.Subset.antisymm hmapsΦ.image_subset fun y hy ↦ ⟨Ψ y, hmapsΨ hy, hright hy⟩
  rw [← himg]
  exact integral_image_eq_integral_abs_det_fderiv_smul volume Ω.isOpen.measurableSet
    (fun x hx ↦ ((hΦ.differentiableOn one_ne_zero x hx).differentiableAt
      (Ω.isOpen.mem_nhds hx)).hasFDerivAt.hasFDerivWithinAt) hleft.injOn g

/-- Exact pullback identity for the Neumann Dirichlet bilinear form under `W1p.compL Φ`. -/
theorem neumannDirichletBilin_compL_eq {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω') {L₁ L₂ c₀ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Ψ y‖ ≤ L₂) (hc₀ : 0 < c₀)
    (hdet : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), c₀ ≤ |(fderiv ℝ Φ x).det|)
    (u v : W1p volume Ω' 2) :
    TauCeti.PDE.neumannDirichletBilin Ω
        (W1p.compL (mu := volume) Φ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          (hΦ.differentiableOn one_ne_zero) hleft.injOn hmapsΦ hL₁ hc₀ hdet u)
        (W1p.compL (mu := volume) Φ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          (hΦ.differentiableOn one_ne_zero) hleft.injOn hmapsΦ hL₁ hc₀ hdet v) =
      weightedDirichletBilin Ω' (pullbackMatrix Φ Ψ) (isUniformlyEllipticMatrix_pullbackMatrix
        hΦ hΨ hmapsΨ hright hL₁ hL₂ hc₀ hdet) u v := by
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hd := hΦ.differentiableOn one_ne_zero
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    ⟪matVecEuclid (pullbackMatrix Φ Ψ y) (W1p.gradient u y), W1p.gradient v y⟫_ℝ
  rw [TauCeti.PDE.neumannDirichletBilin_apply, L2.inner_def, weightedDirichletBilin_apply]
  change (∫ x in (Ω : Set _),
      ⟪W1p.gradient (W1p.compL (mu := volume) Φ hp hd hleft.injOn hmapsΦ hL₁ hc₀ hdet u) x,
       W1p.gradient (W1p.compL (mu := volume) Φ hp hd hleft.injOn hmapsΦ hL₁ hc₀ hdet v) x⟫_ℝ) =
    ∫ y in (Ω' : Set _), g y
  rw [integral_comp_diffeo hΦ hmapsΦ hmapsΨ hleft hright g]; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    W1p.gradient_compL_ae (mu := volume) Φ hp hd hleft.injOn hmapsΦ hL₁ hc₀ hdet u,
    W1p.gradient_compL_ae (mu := volume) Φ hp hd hleft.injOn hmapsΦ hL₁ hc₀ hdet v] with
    x hx hgu hgv
  have hdet_ne : |(fderiv ℝ Φ x).det| ≠ 0 := ne_of_gt (lt_of_lt_of_le hc₀ (hdet x hx))
  dsimp only [g]
  rw [hgu, hgv, inner_matVecEuclid_pullbackMatrix, hleft hx, ← mul_assoc,
    mul_inv_cancel₀ hdet_ne, one_mul]

/-- Exact pullback identity for the Neumann `L²` bilinear form under `W1p.compL Φ`. -/
theorem neumannL2Bilin_compL_eq {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω') {L₁ c₀ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Φ x‖ ≤ L₁) (hc₀ : 0 < c₀)
    (hdet : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), c₀ ≤ |(fderiv ℝ Φ x).det|)
    (u v : W1p volume Ω' 2) :
    TauCeti.PDE.neumannL2Bilin Ω
        (W1p.compL (mu := volume) Φ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          (hΦ.differentiableOn one_ne_zero) hleft.injOn hmapsΦ hL₁ hc₀ hdet u)
        (W1p.compL (mu := volume) Φ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
          (hΦ.differentiableOn one_ne_zero) hleft.injOn hmapsΦ hL₁ hc₀ hdet v) =
      weightedL2Bilin Ω' (pullbackWeight Φ Ψ)
        (isUniformlyBoundedPosWeight_pullbackWeight hΦ hΨ hmapsΨ hL₁ hc₀ hdet) u v := by
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hd := hΦ.differentiableOn one_ne_zero
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (pullbackWeight Φ Ψ y)⁻¹ * (W1p.value u y * W1p.value v y)
  rw [TauCeti.PDE.neumannL2Bilin_apply, W1p.inner_value_eq_setIntegral, weightedL2Bilin_apply]
  change (∫ x in (Ω : Set _),
      W1p.value (W1p.compL (mu := volume) Φ hp hd hleft.injOn hmapsΦ hL₁ hc₀ hdet u) x *
      W1p.value (W1p.compL (mu := volume) Φ hp hd hleft.injOn hmapsΦ hL₁ hc₀ hdet v) x) =
    ∫ y in (Ω' : Set _), g y
  rw [integral_comp_diffeo hΦ hmapsΦ hmapsΨ hleft hright g]; refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet,
    W1p.value_compL_ae (mu := volume) Φ hp hd hleft.injOn hmapsΦ hL₁ hc₀ hdet u,
    W1p.value_compL_ae (mu := volume) Φ hp hd hleft.injOn hmapsΦ hL₁ hc₀ hdet v] with x hx hvu hvv
  have hdet_ne : |(fderiv ℝ Φ x).det| ≠ 0 := ne_of_gt (lt_of_lt_of_le hc₀ (hdet x hx))
  dsimp only [g]
  rw [hvu, hvv, pullbackWeight_apply, hleft hx, ← mul_assoc, mul_inv_cancel₀ hdet_ne, one_mul]

private theorem courantFischer_eq_of_linearEquiv
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (aX bX : LinearMap.BilinForm ℝ X) (aY bY : LinearMap.BilinForm ℝ Y)
    (T : X ≃ₗ[ℝ] Y) (ha : ∀ u : X, aY (T u) (T u) = aX u u)
    (hb : ∀ u : X, bY (T u) (T u) = bX u u) (k : ℕ) :
    aX.courantFischer bX ⊤ k = aY.courantFischer bY ⊤ k := by
  have hR : ∀ u : X, aX.rayleighQuotient bX u = aY.rayleighQuotient bY (T u) := fun u ↦ by
    simp only [LinearMap.BilinForm.rayleighQuotient_def, ha u, hb u]
  have hset_W (W : Submodule ℝ X) :
      aX.subspaceRayleighSet bX W = aY.subspaceRayleighSet bY (W.map T.toLinearMap) := by
    ext r; simp only [LinearMap.BilinForm.mem_subspaceRayleighSet_iff, Submodule.mem_map]
    exact ⟨fun ⟨u, huW, hune, h⟩ ↦ ⟨T u, ⟨u, huW, rfl⟩,
        fun h0 ↦ hune (T.injective (h0.trans (map_zero T).symm)), h ▸ (hR u).symm⟩,
      fun ⟨_, ⟨u, huW, rfl⟩, hyne, h⟩ ↦ ⟨u, huW, fun h0 ↦ hyne (h0 ▸ map_zero T.toLinearMap),
        h ▸ hR u⟩⟩
  have hsup_W (W : Submodule ℝ X) :
      aX.subspaceRayleighSup bX W = aY.subspaceRayleighSup bY (W.map T.toLinearMap) := by
    rw [LinearMap.BilinForm.subspaceRayleighSup_def, LinearMap.BilinForm.subspaceRayleighSup_def,
      hset_W]
  have hcf_set : aX.courantFischerSet bX ⊤ k = aY.courantFischerSet bY ⊤ k := by
    ext r; simp only [LinearMap.BilinForm.mem_courantFischerSet_iff]
    refine ⟨fun ⟨W, _, _, hDim, hsup⟩ ↦ ⟨W.map T.toLinearMap, le_top, inferInstance,
        ((T.submoduleMap W).symm.finrank_eq).trans hDim, (hsup_W W).symm.trans hsup⟩,
      fun ⟨W', _, _, hDim', hsup'⟩ ↦ ⟨W'.map T.symm.toLinearMap, le_top, inferInstance,
        ((T.symm.submoduleMap W').symm.finrank_eq).trans hDim', ?_⟩⟩
    rw [hsup_W, ← hsup']; congr 1; ext y; simp only [Submodule.mem_map]
    exact ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw,
      fun hy ↦ ⟨T.symm y, ⟨y, hy, rfl⟩, T.apply_symm_apply y⟩⟩
  rw [LinearMap.BilinForm.courantFischer_def, LinearMap.BilinForm.courantFischer_def, hcf_set]

/-- Variational Neumann eigenvalues are invariant under `C¹` diffeomorphism pullback:
`μ_k(Ω)` equals the `k`-th Courant–Fischer eigenvalue of `(a_{pullbackMatrix Φ Ψ, Ω'},
b_{pullbackWeight Φ Ψ, Ω'})` on `W^{1,2}(Ω')` for every `k : ℕ`. -/
theorem neumannEigenvalue_eq_weightedEigenvalue {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω') {L₁ L₂ c₀ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Ψ y‖ ≤ L₂) (hc₀ : 0 < c₀)
    (hdet : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), c₀ ≤ |(fderiv ℝ Φ x).det|)
    (k : ℕ) :
    TauCeti.PDE.neumannEigenvalue Ω k =
      weightedEigenvalue Ω' (pullbackMatrix Φ Ψ) (pullbackWeight Φ Ψ)
        (isUniformlyEllipticMatrix_pullbackMatrix hΦ hΨ hmapsΨ hright hL₁ hL₂ hc₀ hdet)
        (isUniformlyBoundedPosWeight_pullbackWeight hΦ hΨ hmapsΨ hL₁ hc₀ hdet) k := by
  obtain ⟨c', hc', hΨdet⟩ := fderiv_inv_det_lower_bound hΦ hΨ hmapsΦ hleft hL₁
  have hΨdet' : ∀ y ∈ (Ω' : Set _), c' ≤ |(fderiv ℝ Ψ y).det| :=
    fun y hy ↦ hΨdet y hy (Ψ y) (hmapsΨ hy) (hright hy)
  have hp : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hdΦ := hΦ.differentiableOn one_ne_zero; have hdΨ := hΨ.differentiableOn one_ne_zero
  let T : W1p volume Ω' 2 ≃ₗ[ℝ] W1p volume Ω 2 :=
    LinearEquiv.ofLinearMap
      (W1p.compL (mu := volume) Φ hp hdΦ hleft.injOn hmapsΦ hL₁ hc₀ hdet).toLinearMap
      (W1p.compL (mu := volume) Ψ hp hdΨ hright.injOn hmapsΨ hL₂ hc' hΨdet').toLinearMap
      (LinearMap.ext fun u ↦ W1p.compL_compL_of_leftInvOn (mu := volume) Φ hp hdΦ
        hleft.injOn hmapsΦ hL₁ hc₀ hdet hdΨ hright.injOn hmapsΨ hL₂ hc' hΨdet' hleft u)
      (LinearMap.ext fun u ↦ W1p.compL_compL_of_leftInvOn (mu := volume) Ψ hp hdΨ
        hright.injOn hmapsΨ hL₂ hc' hΨdet' hdΦ hleft.injOn hmapsΦ hL₁ hc₀ hdet hright u)
  rw [TauCeti.PDE.neumannEigenvalue_def, weightedEigenvalue_def]
  exact (courantFischer_eq_of_linearEquiv
    (weightedDirichletBilin Ω' (pullbackMatrix Φ Ψ)
      (isUniformlyEllipticMatrix_pullbackMatrix hΦ hΨ hmapsΨ hright hL₁ hL₂ hc₀ hdet))
    (weightedL2Bilin Ω' (pullbackWeight Φ Ψ)
      (isUniformlyBoundedPosWeight_pullbackWeight hΦ hΨ hmapsΨ hL₁ hc₀ hdet))
    (TauCeti.PDE.neumannDirichletBilin Ω) (TauCeti.PDE.neumannL2Bilin Ω) T
    (fun u ↦ neumannDirichletBilin_compL_eq hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂ hc₀ hdet u u)
    (fun u ↦ neumannL2Bilin_compL_eq hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hc₀ hdet u u) k).symm

end DiffeomorphismPullback

/-! ### Section 2: Rayleigh Upper Bounds and Equality Characterizations -/

section RayleighBoundsAndEquality

section AbstractRayleigh

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

private theorem linearIndependent_of_b_ortho {ι : Type*} [Finite ι]
    {b : LinearMap.BilinForm ℝ X} (hb : b.IsPosDefOn ⊤)
    {v : ι → X} (hne : ∀ i, v i ≠ 0) (horth : ∀ i j, i ≠ j → b (v i) (v j) = 0) :
    LinearIndependent ℝ v := by
  cases nonempty_fintype ι; classical
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h := congrArg (fun x ↦ b x (v i)) hc
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    map_zero, LinearMap.zero_apply] at h
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by rw [horth j i hji, mul_zero]) (by simp)] at h
  exact (mul_eq_zero.mp h).resolve_right (hb (v i) trivial (hne i)).ne'

private theorem eq_zero_of_forall_two_mul_add_sq_nonneg (B C : ℝ)
    (h : ∀ t : ℝ, 0 ≤ 2 * B * t + C * t ^ 2) : B = 0 := by
  have hD : 0 < |C| + 1 := by positivity
  have h1 := h (-B / (|C| + 1))
  have h2 : 2 * B * (-B / (|C| + 1)) + C * (-B / (|C| + 1)) ^ 2 =
      -(B ^ 2 * (2 * (|C| + 1) - C)) / (|C| + 1) ^ 2 := by field_simp [hD.ne']; ring
  rw [h2, div_nonneg_iff] at h1
  have hden_pos : 0 < (|C| + 1) ^ 2 := sq_pos_of_pos hD
  have hnum : 0 ≤ -(B ^ 2 * (2 * (|C| + 1) - C)) := by rcases h1 with ⟨hn, _⟩ | ⟨_, hd⟩ <;> linarith
  have hcoef : 1 ≤ 2 * (|C| + 1) - C := by linarith [le_abs_self C]
  exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith [sq_nonneg B]) (sq_nonneg B))

private theorem bilinform_apply_eq_mul_of_rayleigh_min
    (a b : LinearMap.BilinForm ℝ X) (ha : a.IsSymm) (hb : b.IsSymm)
    (hb_pos : ∀ x : X, x ≠ 0 → 0 < b x x)
    {u w : X} (hune : u ≠ 0) {μ : ℝ} (hau : a u u = μ * b u u)
    (hmin : ∀ t : ℝ, u + t • w ≠ 0 →
      μ ≤ a (u + t • w) (u + t • w) / b (u + t • w) (u + t • w)) :
    a u w = μ * b u w := by
  by_cases hdep : ∃ t₀ : ℝ, u + t₀ • w = 0
  · obtain ⟨t₀, ht₀⟩ := hdep
    have ht₀_ne : t₀ ≠ 0 := by rintro rfl; rw [zero_smul, add_zero] at ht₀; exact hune ht₀
    have hw_eq : w = (-t₀⁻¹) • u := by
      calc w = t₀⁻¹ • (t₀ • w) := (inv_smul_smul₀ ht₀_ne w).symm
        _ = (-t₀⁻¹) • u := by rw [eq_neg_of_add_eq_zero_right ht₀, smul_neg, neg_smul]
    rw [hw_eq, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hau]; ring
  · push Not at hdep
    refine sub_eq_zero.mp (eq_zero_of_forall_two_mul_add_sq_nonneg
      (a u w - μ * b u w) (a w w - μ * b w w) fun t ↦ ?_)
    have hle : μ * b (u + t • w) (u + t • w) ≤ a (u + t • w) (u + t • w) :=
      (le_div_iff₀ (hb_pos _ (hdep t))).mp (hmin t (hdep t))
    have ha_exp : a (u + t • w) (u + t • w) = a u u + 2 * a u w * t + a w w * t ^ 2 := by
      simp [ha.eq w u]; ring
    have hb_exp : b (u + t • w) (u + t • w) = b u u + 2 * b u w * t + b w w * t ^ 2 := by
      simp [hb.eq w u]; ring
    rw [ha_exp, hb_exp, hau] at hle; linarith

private theorem bddBelow_courantFischerSet_of_nonneg
    {a b : LinearMap.BilinForm ℝ X} (ha_nn : ∀ x : X, 0 ≤ a x x) (hb : b.IsPosDefOn ⊤) (k : ℕ) :
    BddBelow (a.courantFischerSet b ⊤ k) := by
  refine ⟨0, ?_⟩; rintro r ⟨W, _, _, _, rfl⟩
  rw [LinearMap.BilinForm.subspaceRayleighSup_def]; refine Real.sSup_nonneg ?_
  rintro q ⟨u, _, rfl⟩; rw [LinearMap.BilinForm.rayleighQuotient_def]
  exact div_nonneg (ha_nn u) (hb.isNonnegOn u trivial)

private theorem courantFischer_le_of_finrank
    {a b : LinearMap.BilinForm ℝ X} (ha_nn : ∀ x : X, 0 ≤ a x x) (hb : b.IsPosDefOn ⊤)
    {W : Submodule ℝ X} [Module.Finite ℝ W] {k : ℕ} (hdim : Module.finrank ℝ W = k + 1)
    {C : ℝ} (hW : ∀ u ∈ W, u ≠ 0 → a u u ≤ C * b u u) :
    a.courantFischer b ⊤ k ≤ C := by
  rw [LinearMap.BilinForm.courantFischer_def]
  refine (csInf_le (bddBelow_courantFischerSet_of_nonneg ha_nn hb k)
    ⟨W, ⟨le_top, inferInstance, hdim⟩, rfl⟩).trans ?_
  obtain ⟨u₀, hu₀W, hu₀ne⟩ :=
    LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  rw [LinearMap.BilinForm.subspaceRayleighSup_def]
  refine csSup_le ⟨_, u₀, ⟨hu₀W, hu₀ne⟩, rfl⟩ ?_
  rintro r ⟨u, ⟨huW, hune⟩, rfl⟩
  rw [LinearMap.BilinForm.rayleighQuotient_le_iff (hb u trivial hune)]; exact hW u huW hune

private theorem courantFischer_one_le_of_orth_null
    {a b : LinearMap.BilinForm ℝ X} (ha_nn : ∀ x : X, 0 ≤ a x x) (hb : b.IsPosDefOn ⊤)
    {c₁ u : X} (hc₁ : c₁ ≠ 0) (hu : u ≠ 0) (ha_c₁l : ∀ v, a c₁ v = 0)
    (ha_c₁r : ∀ v, a v c₁ = 0) (hb_c₁u : b c₁ u = 0) (hb_uc₁ : b u c₁ = 0) :
    a.courantFischer b ⊤ 1 ≤ a u u / b u u := by
  have hli : LinearIndependent ℝ ![c₁, u] := linearIndependent_of_b_ortho hb
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
  let W : Submodule ℝ X := Submodule.span ℝ (Set.range ![c₁, u])
  have hdim : Module.finrank ℝ W = 1 + 1 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have : Module.Finite ℝ W := FiniteDimensional.of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  have hbu : 0 < b u u := hb u trivial hu
  refine courantFischer_le_of_finrank ha_nn hb (W := W) hdim fun w hw _ ↦ ?_
  obtain ⟨coeff, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have ha_w : a (coeff 0 • c₁ + coeff 1 • u) (coeff 0 • c₁ + coeff 1 • u) =
      (coeff 1) ^ 2 * a u u := by simp [ha_c₁l, ha_c₁r]; ring
  have hb_w : b (coeff 0 • c₁ + coeff 1 • u) (coeff 0 • c₁ + coeff 1 • u) =
      (coeff 0) ^ 2 * b c₁ c₁ + (coeff 1) ^ 2 * b u u := by simp [hb_c₁u, hb_uc₁]; ring
  rw [ha_w, hb_w, mul_add]
  have h1 : 0 ≤ (a u u / b u u) * ((coeff 0) ^ 2 * b c₁ c₁) :=
    mul_nonneg (div_nonneg (ha_nn u) hbu.le) (mul_nonneg (sq_nonneg _) (hb.isNonnegOn c₁ trivial))
  have h2 : (coeff 1) ^ 2 * a u u = (a u u / b u u) * ((coeff 1) ^ 2 * b u u) := by
    field_simp [hbu.ne']
  linarith

private theorem courantFischer_one_two_le_of_orth_null
    {a b : LinearMap.BilinForm ℝ X} (ha_nn : ∀ x : X, 0 ≤ a x x) (hb : b.IsPosDefOn ⊤)
    {c₁ u₁ u₂ : X} (hc₁ : c₁ ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (ha_c₁l : ∀ v, a c₁ v = 0) (ha_c₁r : ∀ v, a v c₁ = 0)
    (hb_c₁u₁ : b c₁ u₁ = 0) (hb_u₁c₁ : b u₁ c₁ = 0)
    (hb_c₁u₂ : b c₁ u₂ = 0) (hb_u₂c₁ : b u₂ c₁ = 0)
    (ha_12 : a u₁ u₂ = 0) (ha_21 : a u₂ u₁ = 0)
    (hb_12 : b u₁ u₂ = 0) (hb_21 : b u₂ u₁ = 0)
    (hr_le : a u₁ u₁ / b u₁ u₁ ≤ a u₂ u₂ / b u₂ u₂) :
    a.courantFischer b ⊤ 1 ≤ a u₁ u₁ / b u₁ u₁ ∧
      a.courantFischer b ⊤ 2 ≤ a u₂ u₂ / b u₂ u₂ := by
  refine ⟨courantFischer_one_le_of_orth_null ha_nn hb hc₁ hu₁ ha_c₁l ha_c₁r hb_c₁u₁ hb_u₁c₁, ?_⟩
  have hli : LinearIndependent ℝ ![c₁, u₁, u₂] := linearIndependent_of_b_ortho hb
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
  let W : Submodule ℝ X := Submodule.span ℝ (Set.range ![c₁, u₁, u₂])
  have hdim : Module.finrank ℝ W = 2 + 1 := by rw [finrank_span_eq_card hli, Fintype.card_fin]
  have : Module.Finite ℝ W := FiniteDimensional.of_finrank_pos (by omega : 0 < Module.finrank ℝ W)
  have hbu₁ : 0 < b u₁ u₁ := hb u₁ trivial hu₁; have hbu₂ : 0 < b u₂ u₂ := hb u₂ trivial hu₂
  refine courantFischer_le_of_finrank ha_nn hb (W := W) hdim fun w hw _ ↦ ?_
  obtain ⟨coeff, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  let r₁ : ℝ := a u₁ u₁ / b u₁ u₁; let r₂ : ℝ := a u₂ u₂ / b u₂ u₂
  have hr₂_nn : 0 ≤ r₂ := div_nonneg (ha_nn u₂) hbu₂.le
  have ha_w : a (coeff 0 • c₁ + coeff 1 • u₁ + coeff 2 • u₂)
      (coeff 0 • c₁ + coeff 1 • u₁ + coeff 2 • u₂) =
      (coeff 1) ^ 2 * a u₁ u₁ + (coeff 2) ^ 2 * a u₂ u₂ := by
    simp [ha_c₁l, ha_c₁r, ha_12, ha_21]; ring
  have hb_w : b (coeff 0 • c₁ + coeff 1 • u₁ + coeff 2 • u₂)
      (coeff 0 • c₁ + coeff 1 • u₁ + coeff 2 • u₂) =
      (coeff 0) ^ 2 * b c₁ c₁ + (coeff 1) ^ 2 * b u₁ u₁ + (coeff 2) ^ 2 * b u₂ u₂ := by
    simp [hb_c₁u₁, hb_u₁c₁, hb_c₁u₂, hb_u₂c₁, hb_12, hb_21]; ring
  have ha₁ : a u₁ u₁ = r₁ * b u₁ u₁ := (div_mul_cancel₀ _ hbu₁.ne').symm
  have ha₂ : a u₂ u₂ = r₂ * b u₂ u₂ := (div_mul_cancel₀ _ hbu₂.ne').symm
  rw [ha_w, hb_w, ha₁, ha₂, mul_div_cancel_right₀ _ hbu₂.ne']
  have hterm0 : 0 ≤ r₂ * ((coeff 0) ^ 2 * b c₁ c₁) :=
    mul_nonneg hr₂_nn (mul_nonneg (sq_nonneg _) (hb.isNonnegOn c₁ trivial))
  have hterm1 : (coeff 1) ^ 2 * (r₁ * b u₁ u₁) ≤ r₂ * ((coeff 1) ^ 2 * b u₁ u₁) := by
    rw [show (coeff 1) ^ 2 * (r₁ * b u₁ u₁) = r₁ * ((coeff 1) ^ 2 * b u₁ u₁) by ring]
    exact mul_le_mul_of_nonneg_right hr_le (mul_nonneg (sq_nonneg _) hbu₁.le)
  linarith [show r₂ * ((coeff 0) ^ 2 * b c₁ c₁ + (coeff 1) ^ 2 * b u₁ u₁ +
      (coeff 2) ^ 2 * b u₂ u₂) = r₂ * ((coeff 0) ^ 2 * b c₁ c₁) +
    r₂ * ((coeff 1) ^ 2 * b u₁ u₁) + (coeff 2) ^ 2 * (r₂ * b u₂ u₂) by ring]

private theorem mem_genEigenspace_one_of_rayleigh_eq
    {a b : LinearMap.BilinForm ℝ X} (ha : a.IsSymm) (hb_symm : b.IsSymm)
    (ha_nn : ∀ x : X, 0 ≤ a x x) (hb : b.IsPosDefOn ⊤)
    {c₁ u : X} (hc₁ : c₁ ≠ 0) (hu : u ≠ 0)
    (ha_c₁l : ∀ v, a c₁ v = 0) (ha_c₁r : ∀ v, a v c₁ = 0)
    (hb_c₁u : b c₁ u = 0) (hb_uc₁ : b u c₁ = 0)
    (heq : a u u / b u u = a.courantFischer b ⊤ 1) :
    u ∈ a.genEigenspace b ⊤ (a.courantFischer b ⊤ 1) := by
  rw [LinearMap.BilinForm.mem_genEigenspace_iff]; refine ⟨trivial, fun v _ ↦ ?_⟩
  have hbc₁ : 0 < b c₁ c₁ := hb c₁ trivial hc₁
  have hau : a u u = a.courantFischer b ⊤ 1 * b u u := (div_eq_iff (hb u trivial hu).ne').mp heq
  let w : X := v - (b c₁ v / b c₁ c₁) • c₁
  have hb_c₁w : b c₁ w = 0 := by simp [w]; field_simp [hbc₁.ne']; ring
  have ha_uw : a u w = a u v := by simp [w, ha_c₁r u]
  have hb_uw : b u w = b u v := by simp [w, hb_uc₁]
  rw [← ha_uw, ← hb_uw]
  refine bilinform_apply_eq_mul_of_rayleigh_min a b ha hb_symm
    (fun x hx ↦ hb x trivial hx) hu hau fun t ht ↦ ?_
  have hb_c₁t : b c₁ (u + t • w) = 0 := by simp [hb_c₁u, hb_c₁w]
  exact courantFischer_one_le_of_orth_null ha_nn hb hc₁ ht ha_c₁l ha_c₁r hb_c₁t
    ((hb_symm.eq (u + t • w) c₁).trans hb_c₁t)

private theorem mem_genEigenspace_two_of_rayleigh_eq
    {a b : LinearMap.BilinForm ℝ X} (ha : a.IsSymm) (hb_symm : b.IsSymm)
    (ha_nn : ∀ x : X, 0 ≤ a x x) (hb : b.IsPosDefOn ⊤)
    {c₁ u₁ u₂ : X} (hc₁ : c₁ ≠ 0) (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (ha_c₁l : ∀ v, a c₁ v = 0) (ha_c₁r : ∀ v, a v c₁ = 0)
    (hb_c₁u₁ : b c₁ u₁ = 0) (hb_u₁c₁ : b u₁ c₁ = 0)
    (hb_c₁u₂ : b c₁ u₂ = 0) (hb_u₂c₁ : b u₂ c₁ = 0)
    (ha_12 : a u₁ u₂ = 0) (ha_21 : a u₂ u₁ = 0)
    (hb_12 : b u₁ u₂ = 0) (hb_21 : b u₂ u₁ = 0)
    (heq₁ : a u₁ u₁ / b u₁ u₁ = a.courantFischer b ⊤ 1)
    (heq₂ : a u₂ u₂ / b u₂ u₂ = a.courantFischer b ⊤ 2) :
    u₂ ∈ a.genEigenspace b ⊤ (a.courantFischer b ⊤ 2) := by
  have hu₁_eig : ∀ v : X, a u₁ v = a.courantFischer b ⊤ 1 * b u₁ v := fun v ↦
    ((LinearMap.BilinForm.mem_genEigenspace_iff a b ⊤ _ u₁).mp
      (mem_genEigenspace_one_of_rayleigh_eq ha hb_symm ha_nn hb hc₁ hu₁
        ha_c₁l ha_c₁r hb_c₁u₁ hb_u₁c₁ heq₁)).2 v trivial
  rw [LinearMap.BilinForm.mem_genEigenspace_iff]; refine ⟨trivial, fun v _ ↦ ?_⟩
  have hbc₁ : 0 < b c₁ c₁ := hb c₁ trivial hc₁; have hbu₁ : 0 < b u₁ u₁ := hb u₁ trivial hu₁
  have hau₂ : a u₂ u₂ = a.courantFischer b ⊤ 2 * b u₂ u₂ :=
    (div_eq_iff (hb u₂ trivial hu₂).ne').mp heq₂
  let w : X := v - (b c₁ v / b c₁ c₁) • c₁ - (b u₁ v / b u₁ u₁) • u₁
  have hb_c₁w : b c₁ w = 0 := by simp [w, hb_c₁u₁]; field_simp [hbc₁.ne']; ring
  have hb_u₁w : b u₁ w = 0 := by simp [w, hb_u₁c₁]; field_simp [hbu₁.ne']; ring
  have ha_u₁w : a u₁ w = 0 := by rw [hu₁_eig w, hb_u₁w, mul_zero]
  have ha_u₂w : a u₂ w = a u₂ v := by simp [w, ha_c₁r u₂, ha_21]
  have hb_u₂w : b u₂ w = b u₂ v := by simp [w, hb_u₂c₁, hb_21]
  rw [← ha_u₂w, ← hb_u₂w]
  refine bilinform_apply_eq_mul_of_rayleigh_min a b ha hb_symm
    (fun x hx ↦ hb x trivial hx) hu₂ hau₂ fun t ht ↦ ?_
  have hb_c₁t : b c₁ (u₂ + t • w) = 0 := by simp [hb_c₁u₂, hb_c₁w]
  have ha_u₁t : a u₁ (u₂ + t • w) = 0 := by simp [ha_12, ha_u₁w]
  have hb_u₁t : b u₁ (u₂ + t • w) = 0 := by simp [hb_12, hb_u₁w]
  by_cases hr_ord : a u₁ u₁ / b u₁ u₁ ≤ a (u₂ + t • w) (u₂ + t • w) / b (u₂ + t • w) (u₂ + t • w)
  · exact (courantFischer_one_two_le_of_orth_null ha_nn hb hc₁ hu₁ ht ha_c₁l ha_c₁r
      hb_c₁u₁ hb_u₁c₁ hb_c₁t ((hb_symm.eq (u₂ + t • w) c₁).trans hb_c₁t)
      ha_u₁t ((ha.eq (u₂ + t • w) u₁).trans ha_u₁t)
      hb_u₁t ((hb_symm.eq (u₂ + t • w) u₁).trans hb_u₁t) hr_ord).2
  · push Not at hr_ord
    linarith [courantFischer_one_le_of_orth_null ha_nn hb hc₁ ht ha_c₁l ha_c₁r hb_c₁t
      ((hb_symm.eq (u₂ + t • w) c₁).trans hb_c₁t)]

end AbstractRayleigh

variable {n : ℕ}

private theorem const_one_ne_zero {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    (hne : 0 < volume (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    (W1p.const (1 : ℝ) : W1p volume Ω 2) ≠ 0 := by
  intro h0
  have hval : (W1p.value (W1p.const (1 : ℝ) : W1p volume Ω 2) :
      EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] 0 := by
    rw [h0]; exact W1p.value_zero_ae
  have h10 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))), (1 : ℝ) = 0 := by
    filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (1 : ℝ), hval] with x hx1 hx0
    rw [W1p.value_const] at hx0; exact hx1.symm.trans hx0
  rw [ae_iff] at h10
  have hmeas : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))) Set.univ = 0 := by
    simpa using h10
  rw [Measure.restrict_apply_univ] at hmeas; exact hne.ne' hmeas

private theorem weightedDirichletBilin_const_left {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    (hA : IsUniformlyEllipticMatrix Ω A) (v : W1p volume Ω 2) :
    weightedDirichletBilin Ω A hA (W1p.const (1 : ℝ)) v = 0 := by
  rw [weightedDirichletBilin_apply]; refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin n)) 2
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))] with x hx
  rw [W1p.gradient_const, hx, Pi.zero_apply, Pi.zero_apply]; simp

private theorem weightedDirichletBilin_const_right {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    (hA : IsUniformlyEllipticMatrix Ω A) (u : W1p volume Ω 2) :
    weightedDirichletBilin Ω A hA u (W1p.const (1 : ℝ)) = 0 :=
  ((weightedDirichletBilin_symm hA).eq u _).trans (weightedDirichletBilin_const_left hA u)

private theorem weightedL2Bilin_const_eq_integral {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    [IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))]
    (hf : IsUniformlyBoundedPosWeight Ω f) (u : W1p volume Ω 2) :
    weightedL2Bilin Ω f hf (W1p.const (1 : ℝ)) u =
      ∫ y in (Ω : Set (EuclideanSpace ℝ (Fin n))), (f y)⁻¹ * W1p.value u y := by
  rw [weightedL2Bilin_apply]; refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞)
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) (1 : ℝ)] with y hy
  rw [W1p.value_const, hy, Function.const_apply, one_mul]

/-- **First positive weighted eigenvalue Rayleigh upper bound (`k = 1`, i.e., `μ₂`)**: on an open
set `Ω'` of positive finite volume, any nonzero `u ∈ W^{1,2}(Ω')` that is `f⁻¹`-orthogonal to
constants satisfies `weightedEigenvalue Ω' A f hA hf 1 ≤ a_{A, Ω'}(u, u) / b_{f, Ω'}(u, u)`. -/
theorem weightedEigenvalue_one_le_rayleigh {Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : IsUniformlyEllipticMatrix Ω' A) (hf : IsUniformlyBoundedPosWeight Ω' f)
    (hne : 0 < volume (Ω' : Set (EuclideanSpace ℝ (Fin n))))
    (hfin : volume (Ω' : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    {u : W1p volume Ω' 2} (hune : u ≠ 0)
    (hortho : ∫ y in (Ω' : Set (EuclideanSpace ℝ (Fin n))), (f y)⁻¹ * W1p.value u y = 0) :
    weightedEigenvalue Ω' A f hA hf 1 ≤
      weightedDirichletBilin Ω' A hA u u / weightedL2Bilin Ω' f hf u u := by
  have : IsFiniteMeasure (volume.restrict (Ω' : Set _)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hb := (weightedL2Bilin_const_eq_integral hf u).trans hortho
  exact courantFischer_one_le_of_orth_null (weightedDirichletBilin_nonneg hA)
    (weightedL2Bilin_isPosDefOn_top hf) (const_one_ne_zero hne) hune
    (weightedDirichletBilin_const_left hA) (weightedDirichletBilin_const_right hA)
    hb (((weightedL2Bilin_symm hf).eq u _).trans hb)

/-- Pullback corollary of `weightedEigenvalue_one_le_rayleigh` for
`TauCeti.PDE.neumannEigenvalue Ω 1`. -/
theorem neumannEigenvalue_one_le_pullback_rayleigh {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω') {L₁ L₂ c₀ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Ψ y‖ ≤ L₂) (hc₀ : 0 < c₀)
    (hdet : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), c₀ ≤ |(fderiv ℝ Φ x).det|)
    (hne : 0 < volume (Ω' : Set (EuclideanSpace ℝ (Fin n))))
    (hfin : volume (Ω' : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    {u : W1p volume Ω' 2} (hune : u ≠ 0)
    (hortho : ∫ y in (Ω' : Set (EuclideanSpace ℝ (Fin n))),
      (pullbackWeight Φ Ψ y)⁻¹ * W1p.value u y = 0) :
    TauCeti.PDE.neumannEigenvalue Ω 1 ≤
      weightedDirichletBilin Ω' (pullbackMatrix Φ Ψ)
        (isUniformlyEllipticMatrix_pullbackMatrix hΦ hΨ hmapsΨ hright hL₁ hL₂ hc₀ hdet) u u /
      weightedL2Bilin Ω' (pullbackWeight Φ Ψ)
        (isUniformlyBoundedPosWeight_pullbackWeight hΦ hΨ hmapsΨ hL₁ hc₀ hdet) u u := by
  rw [neumannEigenvalue_eq_weightedEigenvalue hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂ hc₀ hdet 1]
  exact weightedEigenvalue_one_le_rayleigh _ _ hne hfin hune hortho

/-- **First and second positive weighted eigenvalue bounds from an orthogonal pair**: if
`u₁, u₂ ∈ W^{1,2}(Ω')` are nonzero, `f⁻¹`-orthogonal to constants, mutually orthogonal in both
`a_{A, Ω'}` and `b_{f, Ω'}`, and satisfy `r₁ ≤ r₂` for their Rayleigh quotients, then
`weightedEigenvalue Ω' A f hA hf 1 ≤ r₁` and `weightedEigenvalue Ω' A f hA hf 2 ≤ r₂`. -/
theorem weightedEigenvalue_one_two_le_of_ortho_pair {Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : IsUniformlyEllipticMatrix Ω' A) (hf : IsUniformlyBoundedPosWeight Ω' f)
    (hne : 0 < volume (Ω' : Set (EuclideanSpace ℝ (Fin n))))
    (hfin : volume (Ω' : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    {u₁ u₂ : W1p volume Ω' 2} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hortho₁ : ∫ y in (Ω' : Set (EuclideanSpace ℝ (Fin n))), (f y)⁻¹ * W1p.value u₁ y = 0)
    (hortho₂ : ∫ y in (Ω' : Set (EuclideanSpace ℝ (Fin n))), (f y)⁻¹ * W1p.value u₂ y = 0)
    (ha_ortho : weightedDirichletBilin Ω' A hA u₁ u₂ = 0)
    (hb_ortho : weightedL2Bilin Ω' f hf u₁ u₂ = 0)
    (hr_le : weightedDirichletBilin Ω' A hA u₁ u₁ / weightedL2Bilin Ω' f hf u₁ u₁ ≤
      weightedDirichletBilin Ω' A hA u₂ u₂ / weightedL2Bilin Ω' f hf u₂ u₂) :
    weightedEigenvalue Ω' A f hA hf 1 ≤
        weightedDirichletBilin Ω' A hA u₁ u₁ / weightedL2Bilin Ω' f hf u₁ u₁ ∧
      weightedEigenvalue Ω' A f hA hf 2 ≤
        weightedDirichletBilin Ω' A hA u₂ u₂ / weightedL2Bilin Ω' f hf u₂ u₂ := by
  have : IsFiniteMeasure (volume.restrict (Ω' : Set _)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hb₁ := (weightedL2Bilin_const_eq_integral hf u₁).trans hortho₁
  have hb₂ := (weightedL2Bilin_const_eq_integral hf u₂).trans hortho₂
  exact courantFischer_one_two_le_of_orth_null (weightedDirichletBilin_nonneg hA)
    (weightedL2Bilin_isPosDefOn_top hf) (const_one_ne_zero hne) hu₁ hu₂
    (weightedDirichletBilin_const_left hA) (weightedDirichletBilin_const_right hA)
    hb₁ (((weightedL2Bilin_symm hf).eq u₁ _).trans hb₁)
    hb₂ (((weightedL2Bilin_symm hf).eq u₂ _).trans hb₂)
    ha_ortho (((weightedDirichletBilin_symm hA).eq u₂ u₁).trans ha_ortho)
    hb_ortho (((weightedL2Bilin_symm hf).eq u₂ u₁).trans hb_ortho) hr_le

/-- Pullback corollary of `weightedEigenvalue_one_two_le_of_ortho_pair` for
`TauCeti.PDE.neumannEigenvalue Ω 1` and `TauCeti.PDE.neumannEigenvalue Ω 2`. -/
theorem neumannEigenvalue_one_two_le_of_pullback_ortho_pair
    {Ω Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hΦ : ContDiffOn ℝ 1 Φ Ω) (hΨ : ContDiffOn ℝ 1 Ψ Ω')
    (hmapsΦ : MapsTo Φ Ω Ω') (hmapsΨ : MapsTo Ψ Ω' Ω)
    (hleft : LeftInvOn Ψ Φ Ω) (hright : RightInvOn Ψ Φ Ω') {L₁ L₂ c₀ : ℝ}
    (hL₁ : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Φ x‖ ≤ L₁)
    (hL₂ : ∀ y ∈ (Ω' : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ Ψ y‖ ≤ L₂) (hc₀ : 0 < c₀)
    (hdet : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), c₀ ≤ |(fderiv ℝ Φ x).det|)
    (hne : 0 < volume (Ω' : Set (EuclideanSpace ℝ (Fin n))))
    (hfin : volume (Ω' : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    {u₁ u₂ : W1p volume Ω' 2} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hortho₁ : ∫ y in (Ω' : Set (EuclideanSpace ℝ (Fin n))),
      (pullbackWeight Φ Ψ y)⁻¹ * W1p.value u₁ y = 0)
    (hortho₂ : ∫ y in (Ω' : Set (EuclideanSpace ℝ (Fin n))),
      (pullbackWeight Φ Ψ y)⁻¹ * W1p.value u₂ y = 0)
    (ha_ortho : weightedDirichletBilin Ω' (pullbackMatrix Φ Ψ)
      (isUniformlyEllipticMatrix_pullbackMatrix hΦ hΨ hmapsΨ hright hL₁ hL₂ hc₀ hdet) u₁ u₂ = 0)
    (hb_ortho : weightedL2Bilin Ω' (pullbackWeight Φ Ψ)
      (isUniformlyBoundedPosWeight_pullbackWeight hΦ hΨ hmapsΨ hL₁ hc₀ hdet) u₁ u₂ = 0)
    (hr_le :
      weightedDirichletBilin Ω' (pullbackMatrix Φ Ψ)
          (isUniformlyEllipticMatrix_pullbackMatrix hΦ hΨ hmapsΨ hright hL₁ hL₂ hc₀ hdet) u₁ u₁ /
        weightedL2Bilin Ω' (pullbackWeight Φ Ψ)
          (isUniformlyBoundedPosWeight_pullbackWeight hΦ hΨ hmapsΨ hL₁ hc₀ hdet) u₁ u₁ ≤
      weightedDirichletBilin Ω' (pullbackMatrix Φ Ψ)
          (isUniformlyEllipticMatrix_pullbackMatrix hΦ hΨ hmapsΨ hright hL₁ hL₂ hc₀ hdet) u₂ u₂ /
        weightedL2Bilin Ω' (pullbackWeight Φ Ψ)
          (isUniformlyBoundedPosWeight_pullbackWeight hΦ hΨ hmapsΨ hL₁ hc₀ hdet) u₂ u₂) :
    TauCeti.PDE.neumannEigenvalue Ω 1 ≤
        weightedDirichletBilin Ω' (pullbackMatrix Φ Ψ)
            (isUniformlyEllipticMatrix_pullbackMatrix hΦ hΨ hmapsΨ hright hL₁ hL₂ hc₀ hdet) u₁ u₁ /
          weightedL2Bilin Ω' (pullbackWeight Φ Ψ)
            (isUniformlyBoundedPosWeight_pullbackWeight hΦ hΨ hmapsΨ hL₁ hc₀ hdet) u₁ u₁ ∧
      TauCeti.PDE.neumannEigenvalue Ω 2 ≤
        weightedDirichletBilin Ω' (pullbackMatrix Φ Ψ)
            (isUniformlyEllipticMatrix_pullbackMatrix hΦ hΨ hmapsΨ hright hL₁ hL₂ hc₀ hdet) u₂ u₂ /
          weightedL2Bilin Ω' (pullbackWeight Φ Ψ)
            (isUniformlyBoundedPosWeight_pullbackWeight hΦ hΨ hmapsΨ hL₁ hc₀ hdet) u₂ u₂ := by
  rw [neumannEigenvalue_eq_weightedEigenvalue hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂ hc₀ hdet 1,
    neumannEigenvalue_eq_weightedEigenvalue hΦ hΨ hmapsΦ hmapsΨ hleft hright hL₁ hL₂ hc₀ hdet 2]
  exact weightedEigenvalue_one_two_le_of_ortho_pair _ _ hne hfin hu₁ hu₂ hortho₁ hortho₂
    ha_ortho hb_ortho hr_le

/-- **Equality characterization for minimizers of the first positive weighted eigenvalue (`k = 1`,
i.e., `μ₂`)**: if `u ≠ 0` is `f⁻¹`-orthogonal to constants and attains
`a_{A, Ω'}(u, u) / b_{f, Ω'}(u, u) = weightedEigenvalue Ω' A f hA hf 1`, then `u` is a weak
eigenfunction in `weightedGenEigenspace Ω' A f hA hf (weightedEigenvalue Ω' A f hA hf 1)`. -/
theorem mem_weightedGenEigenspace_of_rayleigh_eq_one {Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : IsUniformlyEllipticMatrix Ω' A) (hf : IsUniformlyBoundedPosWeight Ω' f)
    (hne : 0 < volume (Ω' : Set (EuclideanSpace ℝ (Fin n))))
    (hfin : volume (Ω' : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    {u : W1p volume Ω' 2} (hune : u ≠ 0)
    (hortho : ∫ y in (Ω' : Set (EuclideanSpace ℝ (Fin n))), (f y)⁻¹ * W1p.value u y = 0)
    (heq : weightedDirichletBilin Ω' A hA u u / weightedL2Bilin Ω' f hf u u =
      weightedEigenvalue Ω' A f hA hf 1) :
    u ∈ weightedGenEigenspace Ω' A f hA hf (weightedEigenvalue Ω' A f hA hf 1) := by
  have : IsFiniteMeasure (volume.restrict (Ω' : Set _)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hb := (weightedL2Bilin_const_eq_integral hf u).trans hortho
  exact mem_genEigenspace_one_of_rayleigh_eq (weightedDirichletBilin_symm hA)
    (weightedL2Bilin_symm hf) (weightedDirichletBilin_nonneg hA) (weightedL2Bilin_isPosDefOn_top hf)
    (const_one_ne_zero hne) hune (weightedDirichletBilin_const_left hA)
    (weightedDirichletBilin_const_right hA) hb (((weightedL2Bilin_symm hf).eq u _).trans hb) heq

/-- **Equality characterization for minimizers of the second positive weighted eigenvalue
(`k = 2`, i.e., `μ₃`)**: if `(u₁, u₂)` is an orthogonal pair of nonzero functions `f⁻¹`-orthogonal
to constants with `u₁` attaining `weightedEigenvalue Ω' A f hA hf 1` (`μ₂`) and `u₂` attaining
`weightedEigenvalue Ω' A f hA hf 2` (`μ₃`), then `u₂` is a weak eigenfunction in
`weightedGenEigenspace Ω' A f hA hf (weightedEigenvalue Ω' A f hA hf 2)`. -/
theorem mem_weightedGenEigenspace_of_rayleigh_eq_two {Ω' : Opens (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hA : IsUniformlyEllipticMatrix Ω' A) (hf : IsUniformlyBoundedPosWeight Ω' f)
    (hne : 0 < volume (Ω' : Set (EuclideanSpace ℝ (Fin n))))
    (hfin : volume (Ω' : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    {u₁ u₂ : W1p volume Ω' 2} (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0)
    (hortho₁ : ∫ y in (Ω' : Set (EuclideanSpace ℝ (Fin n))), (f y)⁻¹ * W1p.value u₁ y = 0)
    (hortho₂ : ∫ y in (Ω' : Set (EuclideanSpace ℝ (Fin n))), (f y)⁻¹ * W1p.value u₂ y = 0)
    (ha_ortho : weightedDirichletBilin Ω' A hA u₁ u₂ = 0)
    (hb_ortho : weightedL2Bilin Ω' f hf u₁ u₂ = 0)
    (heq₁ : weightedDirichletBilin Ω' A hA u₁ u₁ / weightedL2Bilin Ω' f hf u₁ u₁ =
      weightedEigenvalue Ω' A f hA hf 1)
    (heq₂ : weightedDirichletBilin Ω' A hA u₂ u₂ / weightedL2Bilin Ω' f hf u₂ u₂ =
      weightedEigenvalue Ω' A f hA hf 2) :
    u₂ ∈ weightedGenEigenspace Ω' A f hA hf (weightedEigenvalue Ω' A f hA hf 2) := by
  have : IsFiniteMeasure (volume.restrict (Ω' : Set _)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hb₁ := (weightedL2Bilin_const_eq_integral hf u₁).trans hortho₁
  have hb₂ := (weightedL2Bilin_const_eq_integral hf u₂).trans hortho₂
  exact mem_genEigenspace_two_of_rayleigh_eq (weightedDirichletBilin_symm hA)
    (weightedL2Bilin_symm hf) (weightedDirichletBilin_nonneg hA) (weightedL2Bilin_isPosDefOn_top hf)
    (const_one_ne_zero hne) hu₁ hu₂ (weightedDirichletBilin_const_left hA)
    (weightedDirichletBilin_const_right hA)
    hb₁ (((weightedL2Bilin_symm hf).eq u₁ _).trans hb₁)
    hb₂ (((weightedL2Bilin_symm hf).eq u₂ _).trans hb₂)
    ha_ortho (((weightedDirichletBilin_symm hA).eq u₂ u₁).trans ha_ortho)
    hb_ortho (((weightedL2Bilin_symm hf).eq u₂ u₁).trans hb_ortho) heq₁ heq₂

end RayleighBoundsAndEquality

end NeumannSpectrum

end
