/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Hamiltonian.SymplecticHenon.SymplecticMap

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Topological Symplectic Area Obstruction on Punctured Domains

Punctured-plane radial symplectic embedding `Φ(z) = √((‖z‖² + 3) / ‖z‖²) • z` on
`EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) \ {0}` and the topological symplectic area obstruction showing
that no globally defined `C²` symplectic map `σ` on `ℝ²` can uniformly approximate `Φ` within
`1 / 2` on the unit circle `S¹`. All results in this module are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Dynamics`.

## Main definitions

* `Dynamics.puncturedPlaneRadialEmbedding`: the radial map
  `z ↦ Real.sqrt ((‖z‖ ^ 2 + 3) / ‖z‖ ^ 2) • z` on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`.

## Main results

* `Dynamics.puncturedPlaneRadialEmbedding_of_mem_sphere_one`,
  `Dynamics.norm_puncturedPlaneRadialEmbedding`,
  `Dynamics.contDiffOn_puncturedPlaneRadialEmbedding`,
  `Dynamics.injOn_puncturedPlaneRadialEmbedding`,
  `Dynamics.isSymplecticMapOn_puncturedPlaneRadialEmbedding`: `Φ(z) = 2 • z` on `S¹`, radial norm
  formula `‖Φ(z)‖ = √(‖z‖² + 3)`, `C^∞` smoothness, injectivity, and symplecticity on `{0}ᶜ`.
* `Dynamics.closedBall_subset_image_closedBall_of_sphere_approx`: winding-number disk surjectivity
  showing that any `C²` map `σ` on `ℝ²` satisfying `‖σ(z) - 2 • z‖ < 1 / 2` on `S¹` maps the
  closed unit disk onto a superset of `Metric.closedBall 0 (7 / 5)`.
* `Dynamics.not_exists_global_symplecticMap_approx_puncturedPlaneRadialEmbedding`,
  `Dynamics.not_exists_global_symplectic_embedding_approx_puncturedPlaneRadialEmbedding`:
  nonexistence of any globally defined `C²` symplectic map (or injective symplectic embedding) on
  `ℝ²` approximating `puncturedPlaneRadialEmbedding` within `1 / 2` on `S¹`.

## References

* M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, *Invent. Math.* **82** (1985),
  307–347, `doi:10.1007/bf01388806`.
* H. Hofer and E. Zehnder, *Symplectic Invariants and Hamiltonian Dynamics*, Birkhäuser, Basel,
  1994, `doi:10.1007/978-3-0348-8540-9`.
* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, Oxford University Press, 2017,
  `doi:10.1093/oso/9780198794899.001.0001`.
* Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong, *Reduced-order modeling of Hamiltonian
  dynamics based on symplectic neural networks*, arXiv:2508.11911 (2025) (source licensed under
  CC BY 4.0).

## Tags

symplectic topology, symplectic area obstruction, punctured plane, winding number
-/

public section

namespace Dynamics

open Filter Function InnerProductSpace Matrix MeasureTheory Metric Set
open scoped ContDiff Interval RealInnerProductSpace Topology

/-! ### Punctured-plane symplectic radial embedding -/

section PuncturedPlaneRadialEmbedding

/-- The radial symplectic embedding `Φ(z) = √((‖z‖² + 3) / ‖z‖²) • z` of the punctured plane
`EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) \ {0}` into `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)` (taking the value
`0` at `0` by totalized division). -/
@[expose] noncomputable def puncturedPlaneRadialEmbedding
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  Real.sqrt ((‖z‖ ^ 2 + 3) / ‖z‖ ^ 2) • z

/-- Definitional unfolding of `Dynamics.puncturedPlaneRadialEmbedding`. -/
theorem puncturedPlaneRadialEmbedding_def :
    puncturedPlaneRadialEmbedding = fun z ↦ Real.sqrt ((‖z‖ ^ 2 + 3) / ‖z‖ ^ 2) • z := by rfl

/-- Pointwise application formula for `Dynamics.puncturedPlaneRadialEmbedding`. -/
@[simp, grind =]
theorem puncturedPlaneRadialEmbedding_apply (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    puncturedPlaneRadialEmbedding z = Real.sqrt ((‖z‖ ^ 2 + 3) / ‖z‖ ^ 2) • z := by rfl

/-- On the unit circle `Metric.sphere 0 1`, `puncturedPlaneRadialEmbedding` equals `(2 : ℝ) • z`. -/
theorem puncturedPlaneRadialEmbedding_of_mem_sphere_one
    (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))
    (hz : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1) :
    puncturedPlaneRadialEmbedding z = (2 : ℝ) • z := by
  have hnorm : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
  have hnum : ((1 : ℝ) ^ 2 + 3) / (1 : ℝ) ^ 2 = (2 : ℝ) ^ 2 := by norm_num
  rw [puncturedPlaneRadialEmbedding_apply, hnorm, hnum, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- For every nonzero `z`, `‖puncturedPlaneRadialEmbedding z‖ = √(‖z‖² + 3)`. -/
theorem norm_puncturedPlaneRadialEmbedding {z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)} (hz : z ≠ 0) :
    ‖puncturedPlaneRadialEmbedding z‖ = Real.sqrt (‖z‖ ^ 2 + 3) := by
  have hsq_ne : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
  have hdiv_nonneg : 0 ≤ (‖z‖ ^ 2 + 3) / ‖z‖ ^ 2 := by positivity
  calc ‖puncturedPlaneRadialEmbedding z‖
      = Real.sqrt ((‖z‖ ^ 2 + 3) / ‖z‖ ^ 2) * ‖z‖ := by
          rw [puncturedPlaneRadialEmbedding_apply, norm_smul,
            Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    _ = Real.sqrt ((‖z‖ ^ 2 + 3) / ‖z‖ ^ 2) * Real.sqrt (‖z‖ ^ 2) := by
          congr 1; exact (Real.sqrt_sq (norm_nonneg z)).symm
    _ = Real.sqrt ((‖z‖ ^ 2 + 3) / ‖z‖ ^ 2 * ‖z‖ ^ 2) := (Real.sqrt_mul hdiv_nonneg _).symm
    _ = Real.sqrt (‖z‖ ^ 2 + 3) := by rw [div_mul_cancel₀ _ hsq_ne]

/-- `puncturedPlaneRadialEmbedding` is `C^∞` smooth on `{0}ᶜ`. -/
theorem contDiffOn_puncturedPlaneRadialEmbedding :
    ContDiffOn ℝ ∞ puncturedPlaneRadialEmbedding ({0}ᶜ) := by
  have hnsq : ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖z‖ ^ 2) ({0}ᶜ) :=
    (contDiff_norm_sq ℝ).contDiffOn
  have hquot : ContDiffOn ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ (‖z‖ ^ 2 + 3) / ‖z‖ ^ 2) ({0}ᶜ) :=
    (hnsq.add contDiffOn_const).div hnsq fun z hz ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (mem_compl_singleton_iff.mp hz))
  have hsqrt : ContDiffOn ℝ ∞
      (fun z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ Real.sqrt ((‖z‖ ^ 2 + 3) / ‖z‖ ^ 2)) ({0}ᶜ) :=
    hquot.sqrt fun z hz ↦
      ne_of_gt (div_pos (by positivity)
        (sq_pos_of_pos (norm_pos_iff.mpr (mem_compl_singleton_iff.mp hz))))
  exact hsqrt.smul contDiffOn_id

/-- `puncturedPlaneRadialEmbedding` is injective on `{0}ᶜ`. -/
theorem injOn_puncturedPlaneRadialEmbedding :
    Set.InjOn puncturedPlaneRadialEmbedding ({0}ᶜ) := by
  intro z₁ hz₁ z₂ hz₂ hEq
  have hz₁' : z₁ ≠ 0 := mem_compl_singleton_iff.mp hz₁
  have hz₂' : z₂ ≠ 0 := mem_compl_singleton_iff.mp hz₂
  have hnorm_eq : Real.sqrt (‖z₁‖ ^ 2 + 3) = Real.sqrt (‖z₂‖ ^ 2 + 3) := by
    rw [← norm_puncturedPlaneRadialEmbedding hz₁', ← norm_puncturedPlaneRadialEmbedding hz₂', hEq]
  have hsq_eq : ‖z₁‖ ^ 2 = ‖z₂‖ ^ 2 := by
    have h1 := Real.sq_sqrt (by positivity : 0 ≤ ‖z₁‖ ^ 2 + 3)
    have h2 := Real.sq_sqrt (by positivity : 0 ≤ ‖z₂‖ ^ 2 + 3)
    linarith [congrArg (· ^ 2) hnorm_eq]
  rw [puncturedPlaneRadialEmbedding_apply, puncturedPlaneRadialEmbedding_apply, ← hsq_eq] at hEq
  have hc_pos : 0 < Real.sqrt ((‖z₁‖ ^ 2 + 3) / ‖z₁‖ ^ 2) :=
    Real.sqrt_pos.mpr (div_pos (by positivity) (sq_pos_of_pos (norm_pos_iff.mpr hz₁')))
  exact smul_right_injective _ hc_pos.ne' hEq

private lemma det_fin_one_sum_fin_one (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    A.det = A (Sum.inl 0) (Sum.inl 0) * A (Sum.inr 0) (Sum.inr 0) -
      A (Sum.inl 0) (Sum.inr 0) * A (Sum.inr 0) (Sum.inl 0) := by
  let e : Fin 2 ≃ Fin 1 ⊕ Fin 1 :=
    { toFun := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
      invFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with i | i <;> fin_cases i <;> rfl }
  rw [← Matrix.det_reindex_self e.symm A, Matrix.det_fin_two]
  rfl

private lemma transpose_mul_poissonMatrix_one_mul (A : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ) :
    Aᵀ * poissonMatrix 1 * A = A.det • poissonMatrix 1 := by
  rw [det_fin_one_sum_fin_one]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp only [poissonMatrix_eq_fromBlocks, Fin.zero_eta, Fin.isValue, Matrix.mul_apply,
      transpose_apply, Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, fromBlocks_apply₁₁, Matrix.zero_apply, mul_zero, fromBlocks_apply₂₁,
      Matrix.neg_apply, mul_neg, zero_add, neg_mul, Finset.sum_neg_distrib, one_apply_eq, mul_one,
      fromBlocks_apply₁₂, fromBlocks_apply₂₂, add_zero, Matrix.smul_apply, smul_eq_mul] <;> ring

private lemma det_radial_linearMap (α β : ℝ) (z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) :
    let L : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      α • ContinuousLinearMap.id ℝ _ + (β • innerSL ℝ z).smulRight z
    (Matrix.toEuclideanLin.symm L.toLinearMap).det = α * (α + β * ‖z‖ ^ 2) := by
  intro L
  set A := Matrix.toEuclideanLin.symm L.toLinearMap
  have hentry : ∀ i j : Fin 1 ⊕ Fin 1,
      A i j = (L (EuclideanSpace.single j 1)).ofLp i := fun i j ↦ by
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ u.ofLp i)
      (congrArg (fun f : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦
        f (EuclideanSpace.single j 1)) (Matrix.toEuclideanLin.apply_symm_apply L.toLinearMap))
    rw [Matrix.toLpLin_apply] at h
    simpa [A, EuclideanSpace.single, PiLp.toLp_single, mulVec_single] using h
  have hnsq : ‖z‖ ^ 2 = (z.ofLp (Sum.inl 0)) ^ 2 + (z.ofLp (Sum.inr 0)) ^ 2 := by
    simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  rw [det_fin_one_sum_fin_one, hnsq, hentry, hentry, hentry, hentry]
  simp only [EuclideanSpace.single, Fin.isValue, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, coe_innerSL_apply,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, smul_eq_mul, PiLp.add_apply,
    PiLp.smul_apply, PiLp.single_eq_same, mul_one, ne_eq, reduceCtorEq, not_false_eq_true,
    PiLp.single_eq_of_ne, mul_zero, zero_add, L]
  ring

private lemma hasFDerivAt_puncturedPlaneRadialEmbedding
    {z : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)} (hz : z ≠ 0) :
    let t := ‖z‖ ^ 2
    let α := Real.sqrt ((t + 3) / t)
    let β := -3 / (t ^ 2 * α)
    HasFDerivAt puncturedPlaneRadialEmbedding
      (α • ContinuousLinearMap.id ℝ _ + (β • innerSL ℝ z).smulRight z) z := by
  intro t α β
  have ht_pos : 0 < t := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hq_pos : 0 < (t + 3) / t := by positivity
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hq_pos
  have hderiv_q : HasDerivAt (fun s : ℝ ↦ (s + 3) / s) (-3 / t ^ 2) t :=
    (((hasDerivAt_id t).add_const (3 : ℝ)).fun_div (hasDerivAt_id t) ht_pos.ne').congr_deriv
      (by dsimp only [id]; ring)
  have hderiv_sqrt :
      HasDerivAt (fun s : ℝ ↦ Real.sqrt ((s + 3) / s)) ((-3 / t ^ 2) / (2 * α)) t :=
    hderiv_q.sqrt hq_pos.ne'
  have hfderiv_nsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ ‖w‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ z) z := by
    simpa [two_smul] using (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have hfderiv_c : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ↦ Real.sqrt ((‖w‖ ^ 2 + 3) / ‖w‖ ^ 2))
      (β • innerSL ℝ z) z := by
    refine (hderiv_sqrt.comp_hasFDerivAt z hfderiv_nsq).congr_fderiv ?_
    ext v
    change (-3 / t ^ 2 / (2 * α)) * (2 * ⟪z, v⟫_ℝ) = β * ⟪z, v⟫_ℝ
    simp only [β]
    field_simp [ht_pos.ne', hα_pos.ne']
  exact hfderiv_c.smul (hasFDerivAt_id z)

/-- `puncturedPlaneRadialEmbedding` is a symplectic map on the punctured plane `{0}ᶜ`. -/
theorem isSymplecticMapOn_puncturedPlaneRadialEmbedding :
    IsSymplecticMapOn puncturedPlaneRadialEmbedding ({0}ᶜ) := by
  rw [isSymplecticMapOn_iff]
  intro z hz
  have hz' : z ≠ 0 := mem_compl_singleton_iff.mp hz
  have hf := hasFDerivAt_puncturedPlaneRadialEmbedding hz'
  refine ⟨hf.differentiableAt, ?_⟩
  rw [transpose_mul_poissonMatrix_one_mul]
  suffices hdet : (euclidJacobian puncturedPlaneRadialEmbedding z).det = 1 by
    rw [hdet, one_smul]
  rw [euclidJacobian_def, hf.fderiv, det_radial_linearMap]
  set t := ‖z‖ ^ 2
  have ht_pos : 0 < t := sq_pos_of_pos (norm_pos_iff.mpr hz')
  have hq_nonneg : 0 ≤ (t + 3) / t := by positivity
  set α := Real.sqrt ((t + 3) / t)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hα_sq : α ^ 2 = (t + 3) / t := Real.sq_sqrt hq_nonneg
  calc α * (α + -3 / (t ^ 2 * α) * t)
      = α ^ 2 + α * (-3 / (t ^ 2 * α) * t) := by ring
    _ = (t + 3) / t + -3 / t := by
        rw [hα_sq]
        congr 1
        field_simp [ht_pos.ne', hα_pos.ne']
    _ = 1 := by field_simp [ht_pos.ne']; ring

example :
    let z₀ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) := phasePair (WithLp.toLp 2 fun _ ↦ 1) 0
    z₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1 ∧
      puncturedPlaneRadialEmbedding z₀ = (2 : ℝ) • z₀ := by
  intro z₀
  have hz₀ : z₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_phasePair_zero_right]
    simp [PiLp.norm_eq_of_L2]
  exact ⟨hz₀, puncturedPlaneRadialEmbedding_of_mem_sphere_one z₀ hz₀⟩

end PuncturedPlaneRadialEmbedding

/-! ### Winding-number surjectivity and symplectic area obstruction -/

section AreaObstruction

private noncomputable def phaseOneComplexLIE :
    EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) ≃ₗᵢ[ℝ] ℂ where
  toFun z := ⟨(phaseQ z).ofLp 0, (phaseP z).ofLp 0⟩
  invFun c := phasePair (WithLp.toLp 2 fun _ ↦ c.re) (WithLp.toLp 2 fun _ ↦ c.im)
  map_add' z₁ z₂ := Complex.ext (by simp) (by simp)
  map_smul' r z := Complex.ext (by simp) (by simp)
  left_inv z := by
    have hq : (WithLp.toLp 2 fun _ : Fin 1 ↦ (phaseQ z).ofLp 0) = phaseQ z := by
      ext i; fin_cases i; rfl
    have hp : (WithLp.toLp 2 fun _ : Fin 1 ↦ (phaseP z).ofLp 0) = phaseP z := by
      ext i; fin_cases i; rfl
    dsimp only
    rw [hq, hp, phasePair_phaseQ_phaseP]
  right_inv c := Complex.ext (by simp) (by simp)
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk,
      norm_sq_eq_phaseQ_add_phaseP]
    simp only [Fin.isValue, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.norm_sq_eq_of_L2, Finset.univ_unique, Fin.default_eq_zero, Real.norm_eq_abs, sq_abs,
      Finset.sum_singleton]
    ring

private noncomputable def fromPolar (r θ : ℝ) : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
  phaseOneComplexLIE.symm ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))

private lemma contDiff_uncurry_fromPolar : ContDiff ℝ ∞ (Function.uncurry fromPolar) := by
  have hre : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (p.1 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Complex.I * (p.2 : ℂ)) :=
    contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)
  exact phaseOneComplexLIE.symm.contDiff.comp (hre.mul him.cexp)

private lemma norm_fromPolar (r θ : ℝ) : ‖fromPolar r θ‖ = |r| := by
  have hexp : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  rw [fromPolar, LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    hexp, mul_one]

private lemma fromPolar_zero (θ : ℝ) : fromPolar 0 θ = 0 := by
  simp [fromPolar]

private lemma fromPolar_one_mem_sphere (θ : ℝ) :
    fromPolar 1 θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1 := by
  simp [norm_fromPolar]

private lemma fromPolar_mem_closedBall {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    fromPolar r θ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1 := by
  rw [mem_closedBall_zero_iff, norm_fromPolar, abs_of_nonneg hr.1]
  exact hr.2

private lemma phaseOneComplexLIE_fromPolar_one (θ : ℝ) :
    phaseOneComplexLIE (fromPolar 1 θ) = Complex.exp (Complex.I * (θ : ℂ)) := by
  simp [fromPolar]

private lemma fromPolar_two_pi (r : ℝ) : fromPolar r (2 * Real.pi) = fromPolar r 0 := by
  have hexp : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
    rw [mul_comm Complex.I (2 * (Real.pi : ℂ))]
    exact Complex.exp_two_pi_mul_I
  simp only [fromPolar, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, hexp]

private lemma exists_open_interval_nonvanishing {G : ℝ × ℝ → ℂ} (hG : Continuous G)
    (h_nz : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), G (r, θ) ≠ 0) :
    ∃ δ > 0, ∀ r ∈ Set.Ioo (-δ) (1 + δ), ∀ θ ∈ [[(0 : ℝ), 2 * Real.pi]], G (r, θ) ≠ 0 := by
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  have h_open : IsOpen {p : ℝ × ℝ | G p ≠ 0} := isOpen_ne.preimage hG
  have h_sub : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ {p : ℝ × ℝ | G p ≠ 0} :=
    fun p hp ↦ h_nz p.1 hp.1 p.2 hp.2
  obtain ⟨U, V, hU_open, -, h01_U, h2pi_V, hUV⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_Icc h_open h_sub
  obtain ⟨δ₁, hδ₁, hsub₁⟩ := Metric.isOpen_iff.mp hU_open 0 (h01_U (left_mem_Icc.mpr zero_le_one))
  obtain ⟨δ₂, hδ₂, hsub₂⟩ := Metric.isOpen_iff.mp hU_open 1 (h01_U (right_mem_Icc.mpr zero_le_one))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r hr θ hθ ↦ hUV ⟨?_, h2pi_V (uIcc_of_le hpi ▸ hθ)⟩⟩
  rcases le_or_gt r 0 with hr0 | hr0
  · exact hsub₁ (Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, sub_zero, abs_of_nonpos hr0]; linarith [hr.1, min_le_left δ₁ δ₂])
  · rcases le_or_gt r 1 with hr1 | hr1
    · exact h01_U ⟨hr0.le, hr1⟩
    · exact hsub₂ (Metric.mem_ball.mpr <| by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr1)]; linarith [hr.2, min_le_right δ₁ δ₂])

private lemma hasDerivAt_prod_left (r θ : ℝ) : HasDerivAt (fun s ↦ (s, θ)) (1, 0) r :=
  ((hasFDerivAt_id r).prodMk (hasFDerivAt_const θ r)).hasDerivAt

private lemma hasDerivAt_prod_right (r θ : ℝ) : HasDerivAt (fun t ↦ (r, t)) (0, 1) θ :=
  ((hasFDerivAt_const r θ).prodMk (hasFDerivAt_id θ)).hasDerivAt

private lemma hasDerivAt_fst_section {G : ℝ × ℝ → ℂ} (hG : Differentiable ℝ G) (r θ : ℝ) :
    HasDerivAt (fun s ↦ G (s, θ)) (fderiv ℝ G (r, θ) (1, 0)) r :=
  (hG (r, θ)).hasFDerivAt.comp_hasDerivAt r (hasDerivAt_prod_left r θ)

private lemma hasDerivAt_snd_section {G : ℝ × ℝ → ℂ} (hG : Differentiable ℝ G) (r θ : ℝ) :
    HasDerivAt (fun t ↦ G (r, t)) (fderiv ℝ G (r, θ) (0, 1)) θ :=
  (hG (r, θ)).hasFDerivAt.comp_hasDerivAt θ (hasDerivAt_prod_right r θ)

private lemma mixed_logDeriv_swap {G : ℝ × ℝ → ℂ} (hG : ContDiff ℝ 2 G) {r₀ θ : ℝ}
    (h_nz : G (r₀, θ) ≠ 0) :
    let q := (fderiv ℝ (fderiv ℝ G) (r₀, θ) (1, 0) (0, 1) * G (r₀, θ) -
      fderiv ℝ G (r₀, θ) (0, 1) * fderiv ℝ G (r₀, θ) (1, 0)) / G (r₀, θ) ^ 2
    HasDerivAt (fun r ↦ deriv (fun t ↦ G (r, t)) θ / G (r, θ)) q r₀ ∧
      HasDerivAt (fun t ↦ deriv (fun r ↦ G (r, t)) r₀ / G (r₀, t)) q θ := by
  intro q
  have hdG : Differentiable ℝ G := hG.differentiable (by decide)
  have hdfG : Differentiable ℝ (fderiv ℝ G) :=
    (hG.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
  have hsymm : fderiv ℝ (fderiv ℝ G) (r₀, θ) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ G) (r₀, θ) (0, 1) (1, 0) :=
    ((hG.contDiffAt (x := (r₀, θ))).isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have h_dθ_eq : ∀ r, deriv (fun t ↦ G (r, t)) θ = fderiv ℝ G (r, θ) (0, 1) :=
    fun r ↦ (hasDerivAt_snd_section hdG r θ).deriv
  have h_dr_eq : ∀ t, deriv (fun r ↦ G (r, t)) r₀ = fderiv ℝ G (r₀, t) (1, 0) :=
    fun t ↦ (hasDerivAt_fst_section hdG r₀ t).deriv
  let eval01 : (ℝ × ℝ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (0, 1)
  let eval10 : (ℝ × ℝ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (1, 0)
  have hdr_dθ : HasDerivAt (fun r ↦ deriv (fun t ↦ G (r, t)) θ)
      (fderiv ℝ (fderiv ℝ G) (r₀, θ) (1, 0) (0, 1)) r₀ := by
    simp_rw [h_dθ_eq]
    exact (eval01.hasFDerivAt.comp (r₀, θ) (hdfG (r₀, θ)).hasFDerivAt).comp_hasDerivAt r₀
      (hasDerivAt_prod_left r₀ θ)
  have hdθ_dr : HasDerivAt (fun t ↦ deriv (fun r ↦ G (r, t)) r₀)
      (fderiv ℝ (fderiv ℝ G) (r₀, θ) (0, 1) (1, 0)) θ := by
    simp_rw [h_dr_eq]
    exact (eval10.hasFDerivAt.comp (r₀, θ) (hdfG (r₀, θ)).hasFDerivAt).comp_hasDerivAt θ
      (hasDerivAt_prod_right r₀ θ)
  have hdr_G : HasDerivAt (fun r ↦ G (r, θ)) (fderiv ℝ G (r₀, θ) (1, 0)) r₀ :=
    hasDerivAt_fst_section hdG r₀ θ
  have hdθ_G : HasDerivAt (fun t ↦ G (r₀, t)) (fderiv ℝ G (r₀, θ) (0, 1)) θ :=
    hasDerivAt_snd_section hdG r₀ θ
  refine ⟨?_, ?_⟩
  · refine (hdr_dθ.fun_div hdr_G h_nz).congr_deriv ?_
    dsimp only [q]
    rw [h_dθ_eq r₀]
  · refine (hdθ_dr.fun_div hdθ_G h_nz).congr_deriv ?_
    dsimp only [q]
    rw [h_dr_eq θ, ← hsymm]
    ring

private lemma logDeriv_integral_one_eq_zero_of_nonvanishing {G : ℝ × ℝ → ℂ}
    (hG : ContDiff ℝ 2 G) (hper : ∀ r, G (r, 2 * Real.pi) = G (r, 0))
    (h_nz : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), G (r, θ) ≠ 0) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun t ↦ G (1, t)) θ / G (1, θ)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun t ↦ G (0, t)) θ / G (0, θ) := by
  -- Step 1: Extend nonvanishing to an open radial strip `U × [0, 2π]` and show `F` is `C¹`.
  obtain ⟨δ, hδ_pos, hU_nz⟩ := exists_open_interval_nonvanishing hG.continuous h_nz
  let U : Set ℝ := Set.Ioo (-δ) (1 + δ)
  have hU_open : IsOpen U := isOpen_Ioo
  have hdG : Differentiable ℝ G := hG.differentiable (by decide)
  let eval01 : (ℝ × ℝ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (0, 1)
  let eval10 : (ℝ × ℝ →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (1, 0)
  let F : ℝ → ℝ → ℂ := fun r θ ↦ deriv (fun t ↦ G (r, t)) θ / G (r, θ)
  have hF_eq : Function.uncurry F = fun p : ℝ × ℝ ↦ eval01 (fderiv ℝ G p) * (G p)⁻¹ := by
    ext ⟨r, θ⟩
    simp [F, eval01, (hasDerivAt_snd_section hdG r θ).deriv, div_eq_mul_inv]
  have hF_C1 : ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ [[(0 : ℝ), 2 * Real.pi]]) := by
    rw [hF_eq]
    have hnum : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ eval01 (fderiv ℝ G p)) :=
      eval01.contDiff.comp (hG.fderiv_right (m := 1) le_rfl)
    exact hnum.contDiffOn.mul
      ((hG.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).contDiffOn.fun_inv
        fun p hp ↦ hU_nz p.1 hp.1 p.2 hp.2)
  have hdfG_cont : Continuous (fderiv ℝ G) := (hG.fderiv_right (m := 1) le_rfl).continuous
  have hd2G_cont : Continuous (fderiv ℝ (fderiv ℝ G)) :=
    ((hG.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0) le_rfl).continuous
  -- Step 2: Differentiate `I(r) = ∫ F(r, θ) dθ` under the integral sign via Schwarz symmetry.
  let I : ℝ → ℂ := fun r ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), F r θ
  have hI_deriv : ∀ r₀ ∈ U, HasDerivAt I 0 r₀ := fun r₀ hr₀ ↦ by
    have hu_nhds : U ∈ 𝓝 r₀ := hU_open.mem_nhds hr₀
    have hfderiv := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
      (μ := MeasureTheory.volume) hu_nhds hF_C1
    let q : ℝ → ℂ := fun θ ↦
      (fderiv ℝ (fderiv ℝ G) (r₀, θ) (1, 0) (0, 1) * G (r₀, θ) -
        fderiv ℝ G (r₀, θ) (0, 1) * fderiv ℝ G (r₀, θ) (1, 0)) / G (r₀, θ) ^ 2
    have hq_cont : ContinuousOn q [[(0 : ℝ), 2 * Real.pi]] := by
      have hsec : Continuous (fun θ : ℝ ↦ (r₀, θ)) := continuous_const.prodMk continuous_id
      have h1 : Continuous (fun θ ↦ fderiv ℝ (fderiv ℝ G) (r₀, θ) (1, 0) (0, 1)) :=
        eval01.continuous.comp
          (((ContinuousLinearMap.apply ℝ (ℝ × ℝ →L[ℝ] ℂ) (1, 0)).continuous.comp hd2G_cont).comp
            hsec)
      have h2 : Continuous (fun θ ↦ G (r₀, θ)) := hG.continuous.comp hsec
      have h3 : Continuous (fun θ ↦ fderiv ℝ G (r₀, θ) (0, 1)) :=
        eval01.continuous.comp (hdfG_cont.comp hsec)
      have h4 : Continuous (fun θ ↦ fderiv ℝ G (r₀, θ) (1, 0)) :=
        eval10.continuous.comp (hdfG_cont.comp hsec)
      exact ((h1.mul h2).sub (h3.mul h4)).continuousOn.div (h2.pow 2).continuousOn
        fun θ hθ ↦ pow_ne_zero 2 (hU_nz r₀ hr₀ θ hθ)
    have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ (fun r ↦ F r θ) r₀ =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ContinuousLinearMap.toSpanSingleton ℝ (q θ) :=
      intervalIntegral.integral_congr fun θ hθ ↦
        (mixed_logDeriv_swap hG (hU_nz r₀ hr₀ θ hθ)).1.hasFDerivAt.fderiv
    let spanCLM : ℂ →L[ℝ] ℝ →L[ℝ] ℂ :=
      (ContinuousLinearMap.toSpanSingletonCLE : ℂ ≃L[ℝ] ℝ →L[ℝ] ℂ)
    have hq_int : IntervalIntegrable q MeasureTheory.volume 0 (2 * Real.pi) :=
      hq_cont.intervalIntegrable
    have hspan_comm : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ContinuousLinearMap.toSpanSingleton ℝ (q θ) =
        spanCLM (∫ θ in (0 : ℝ)..(2 * Real.pi), q θ) :=
      spanCLM.intervalIntegral_comp_comm hq_int
    -- Step 3: Evaluate the swapped integral by FTC and `2π`-periodicity.
    let H : ℝ → ℂ := fun t ↦ deriv (fun r ↦ G (r, t)) r₀ / G (r₀, t)
    have hH_ftc : ∫ θ in (0 : ℝ)..(2 * Real.pi), q θ = H (2 * Real.pi) - H 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun θ hθ ↦ (mixed_logDeriv_swap hG (hU_nz r₀ hr₀ θ hθ)).2) hq_int
    have hH_per : H (2 * Real.pi) - H 0 = 0 := by
      have hfun : (fun r ↦ G (r, 2 * Real.pi)) = fun r ↦ G (r, 0) := funext hper
      simp only [H, hfun, hper r₀, sub_self]
    have hint_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ (fun r ↦ F r θ) r₀ = 0 := by
      rw [hcongr, hspan_comm, hH_ftc, hH_per, map_zero]
    rw [hint_zero] at hfderiv
    simpa using hfderiv.hasDerivAt
  -- Step 4: `I` has zero derivative on the connected open interval `U`, so `I(1) = I(0)`.
  exact IsOpen.is_const_of_deriv_eq_zero hU_open (convex_Ioo (-δ) (1 + δ)).isPreconnected
    (fun r hr ↦ (hI_deriv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hI_deriv r hr).deriv)
    (⟨by linarith, by linarith⟩ : (1 : ℝ) ∈ U)
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ U)

private lemma logDeriv_integral_circle_approx
    {σ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    {w : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)} (hC2 : ContDiff ℝ 2 σ)
    (hsphere : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1,
      ‖σ z - (2 : ℝ) • z‖ < 1 / 2)
    (hw_norm : ‖w‖ ≤ 7 / 5) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (fun t ↦ phaseOneComplexLIE (σ (fromPolar 1 t) - w)) θ /
        phaseOneComplexLIE (σ (fromPolar 1 θ) - w)) =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
  let g₁ : ℝ → ℂ := fun θ ↦ phaseOneComplexLIE (σ (fromPolar 1 θ) - w)
  have hg₁_C2 : ContDiff ℝ 2 g₁ :=
    phaseOneComplexLIE.contDiff.comp
      (((hC2.comp (contDiff_uncurry_fromPolar.of_le (WithTop.coe_le_coe.mpr le_top))).comp
        (contDiff_const.prodMk contDiff_id)).sub contDiff_const)
  have hg₁_per : g₁ (2 * Real.pi) = g₁ 0 := by simp [g₁, fromPolar_two_pi]
  let ζ : ℝ → ℂ := fun θ ↦ Complex.exp (Complex.I * (θ : ℂ))
  have hζ_ne : ∀ θ, ζ θ ≠ 0 := fun θ ↦ Complex.exp_ne_zero _
  have h2ζ_ne : ∀ θ, 2 * ζ θ ≠ 0 := fun θ ↦ mul_ne_zero two_ne_zero (hζ_ne θ)
  have hζ_norm : ∀ θ, ‖ζ θ‖ = 1 := fun θ ↦ by
    dsimp [ζ]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hζ_deriv : ∀ θ, HasDerivAt ζ (Complex.I * ζ θ) θ := fun θ ↦ by
    have lin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I θ := by
      simpa using (Complex.ofRealCLM.hasFDerivAt (x := θ)).hasDerivAt.const_mul Complex.I
    convert lin.cexp using 1
    dsimp [ζ]; ring
  -- Step 1: Factor `g₁(θ) = 2 e^{iθ} u(θ)` and confine `u(θ)` to the right half-plane.
  let u : ℝ → ℂ := fun θ ↦ g₁ θ / (2 * ζ θ)
  have hu_C2 : ContDiff ℝ 2 u := by
    have h2ζ : ContDiff ℝ 2 (fun θ : ℝ ↦ 2 * ζ θ) :=
      contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)
    simpa only [u, div_eq_mul_inv] using hg₁_C2.mul (h2ζ.fun_inv h2ζ_ne)
  have hu_per : u (2 * Real.pi) = u 0 := by
    have hexp : Complex.exp (Complex.I * (2 * (Real.pi : ℂ))) = 1 := by
      rw [mul_comm Complex.I (2 * (Real.pi : ℂ))]
      exact Complex.exp_two_pi_mul_I
    have hζ_per : ζ (2 * Real.pi) = ζ 0 := by
      simp [ζ, hexp]
    simp [u, hg₁_per, hζ_per]
  have hu_slit : ∀ θ, u θ ∈ Complex.slitPlane := fun θ ↦ by
    have hdiff_eq : g₁ θ - 2 * ζ θ =
        phaseOneComplexLIE ((σ (fromPolar 1 θ) - (2 : ℝ) • fromPolar 1 θ) - w) := by
      simp only [g₁, map_sub, map_smul, phaseOneComplexLIE_fromPolar_one, ζ]
      change phaseOneComplexLIE (σ (fromPolar 1 θ)) - phaseOneComplexLIE w - 2 * ζ θ =
        phaseOneComplexLIE (σ (fromPolar 1 θ)) - (2 : ℝ) • ζ θ - phaseOneComplexLIE w
      rw [Complex.real_smul, Complex.ofReal_ofNat]
      ring
    have hnorm_lt : ‖u θ - 1‖ < 19 / 20 := by
      have hdiv : u θ - 1 = (g₁ θ - 2 * ζ θ) / (2 * ζ θ) := div_sub_one (h2ζ_ne θ)
      rw [hdiv, norm_div, norm_mul, Complex.norm_ofNat, hζ_norm θ, mul_one, hdiff_eq,
        LinearIsometryEquiv.norm_map]
      have hsph_lt := hsphere (fromPolar 1 θ) (fromPolar_one_mem_sphere θ)
      have htri := norm_sub_le (σ (fromPolar 1 θ) - (2 : ℝ) • fromPolar 1 θ) w
      linarith
    have hre_abs : |(u θ).re - 1| ≤ ‖u θ - 1‖ := by
      simpa using Complex.abs_re_le_norm (u θ - 1)
    have hre_pos : 0 < (u θ).re := by linarith [(abs_le.mp hre_abs).1]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre_pos)
  -- Step 2: Integrate `u' / u` via the single-valued principal logarithm on `slitPlane`.
  have hu_ne : ∀ θ, u θ ≠ 0 := fun θ ↦ Complex.slitPlane_ne_zero (hu_slit θ)
  have hu_diff : Differentiable ℝ u := hu_C2.differentiable (by decide)
  have hdu_cont : Continuous (fun θ ↦ deriv u θ / u θ) :=
    (hu_C2.continuous_deriv (by decide)).div hu_C2.continuous hu_ne
  have hdu_int :
      IntervalIntegrable (fun θ ↦ deriv u θ / u θ) MeasureTheory.volume 0 (2 * Real.pi) :=
    hdu_cont.intervalIntegrable 0 (2 * Real.pi)
  have hu_int : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv u θ / u θ) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ (hu_diff θ).hasDerivAt.clog_real (hu_slit θ)) hdu_int,
      hu_per, sub_self]
  -- Step 3: Split `g₁' / g₁ = i + u' / u` and integrate over `[0, 2π]`.
  have hlog_decomp : ∀ θ, deriv g₁ θ / g₁ θ = Complex.I + deriv u θ / u θ := fun θ ↦ by
    have hg₁_eq : g₁ = fun t ↦ (2 * ζ t) * u t := by
      ext t; exact (mul_div_cancel₀ _ (h2ζ_ne t)).symm
    have hg₁_val : g₁ θ = (2 * ζ θ) * u θ := congrFun hg₁_eq θ
    have hd_prod : HasDerivAt (fun t ↦ (2 * ζ t) * u t)
        ((2 * (Complex.I * ζ θ)) * u θ + (2 * ζ θ) * deriv u θ) θ :=
      ((hζ_deriv θ).const_mul 2).mul (hu_diff θ).hasDerivAt
    have hderiv_g₁ : deriv g₁ θ = (2 * (Complex.I * ζ θ)) * u θ + (2 * ζ θ) * deriv u θ := by
      rw [hg₁_eq, hd_prod.deriv]
    rw [hderiv_g₁, hg₁_val]
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have hz : ζ θ ≠ 0 := hζ_ne θ
    have hu0 : u θ ≠ 0 := hu_ne θ
    field_simp
  change (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv g₁ θ / g₁ θ) = _
  simp_rw [hlog_decomp]
  rw [intervalIntegral.integral_add intervalIntegrable_const hdu_int,
    hu_int, add_zero, intervalIntegral.integral_const, sub_zero, Complex.real_smul]

/-- **Winding-number disk surjectivity**: if `σ : ℝ² → ℝ²` is `C²` and satisfies
`‖σ(z) - 2 • z‖ < 1 / 2` for all `z ∈ Metric.sphere 0 1`, then `Metric.closedBall 0 (7 / 5)` is
contained in `σ '' Metric.closedBall 0 1`. -/
theorem closedBall_subset_image_closedBall_of_sphere_approx
    {σ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)}
    (hC2 : ContDiff ℝ 2 σ)
    (hsphere : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1,
      ‖σ z - (2 : ℝ) • z‖ < 1 / 2) :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (7 / 5) ⊆
      σ '' Metric.closedBall 0 1 := by
  intro w hw
  by_contra hw_not
  have hw_norm : ‖w‖ ≤ 7 / 5 := by simpa [mem_closedBall_zero_iff] using hw
  -- Step 1: Parameterize `σ - w` in polar coordinates on `[0, 1] × [0, 2π]` and note nonvanishing.
  let G : ℝ × ℝ → ℂ := fun p ↦ phaseOneComplexLIE (σ (fromPolar p.1 p.2) - w)
  have hG_C2 : ContDiff ℝ 2 G :=
    phaseOneComplexLIE.contDiff.comp
      ((hC2.comp (contDiff_uncurry_fromPolar.of_le (WithTop.coe_le_coe.mpr le_top))).sub
        contDiff_const)
  have hG_per : ∀ r, G (r, 2 * Real.pi) = G (r, 0) := fun r ↦ by
    simp [G, fromPolar_two_pi]
  have hG_nz : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), G (r, θ) ≠ 0 := by
    intro r hr θ _ hzero
    have hsub : σ (fromPolar r θ) - w = 0 :=
      (LinearIsometryEquiv.map_eq_zero_iff phaseOneComplexLIE).mp hzero
    exact hw_not ⟨fromPolar r θ, fromPolar_mem_closedBall hr θ, sub_eq_zero.mp hsub⟩
  -- Step 2: Homotopy invariance forces `I(1) = I(0) = 0`.
  have hI1_eq_I0 := logDeriv_integral_one_eq_zero_of_nonvanishing hG_C2 hG_per hG_nz
  have hI0 : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun t ↦ G (0, t)) θ / G (0, θ)) = 0 := by
    have hconst : (fun t : ℝ ↦ G (0, t)) = fun _ ↦ phaseOneComplexLIE (σ 0 - w) := by
      ext t; simp [G, fromPolar_zero]
    simp [hconst]
  -- Step 3: Boundary approximation gives `I(1) = 2πi`, contradicting `I(1) = 0`.
  have hI1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (fun t ↦ G (1, t)) θ / G (1, θ)) =
      ((2 * Real.pi : ℝ) : ℂ) * Complex.I :=
    logDeriv_integral_circle_approx hC2 hsphere hw_norm
  have hzero_eq : ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 0 := by
    rw [← hI1, hI1_eq_I0, hI0]
  have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  exact mul_ne_zero hpi_ne Complex.I_ne_zero hzero_eq

private lemma det_fderiv_eq_det_euclidJacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) :
    (fderiv ℝ Φ z).det = (euclidJacobian Φ z).det := by
  change LinearMap.det (fderiv ℝ Φ z).toLinearMap = (euclidJacobian Φ z).det
  rw [← toEuclideanLin_euclidJacobian, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.det_toLin]

private lemma volume_image_le_of_isSymplecticMap {n : ℕ}
    {σ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hσ : IsSymplecticMap σ) {s : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} (hs : MeasurableSet s) :
    MeasureTheory.volume (σ '' s) ≤ MeasureTheory.volume s := by
  have hle := MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv MeasureTheory.volume hs
    (f' := fderiv ℝ σ) fun z _ ↦ (hσ.differentiable z).hasFDerivAt.hasFDerivWithinAt
  have hdet : ∀ z, ENNReal.ofReal |(fderiv ℝ σ z).det| = 1 := fun z ↦ by
    rw [det_fderiv_eq_det_euclidJacobian, det_euclidJacobian_eq_one_of_isSymplecticMap hσ z,
      abs_one, ENNReal.ofReal_one]
  simp_rw [hdet] at hle
  rwa [setLIntegral_one] at hle

/-- **Topological symplectic area obstruction**: there exists no globally defined `C²` symplectic
map `σ` on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)` approximating `puncturedPlaneRadialEmbedding` within
`1 / 2` on the unit circle `Metric.sphere 0 1`. -/
theorem not_exists_global_symplecticMap_approx_puncturedPlaneRadialEmbedding :
    ¬ ∃ σ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      ContDiff ℝ 2 σ ∧ IsSymplecticMap σ ∧
        ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1,
          ‖σ z - puncturedPlaneRadialEmbedding z‖ < 1 / 2 := by
  rintro ⟨σ, hC2, hsymp, happrox⟩
  have hsphere : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1,
      ‖σ z - (2 : ℝ) • z‖ < 1 / 2 := fun z hz ↦ by
    have h := happrox z hz
    rwa [puncturedPlaneRadialEmbedding_of_mem_sphere_one z hz] at h
  have hsub := closedBall_subset_image_closedBall_of_sphere_approx hC2 hsphere
  let B₁ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1
  let B₂ := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (7 / 5)
  have hvol_le : MeasureTheory.volume B₂ ≤ MeasureTheory.volume B₁ :=
    (measure_mono hsub).trans (volume_image_le_of_isSymplecticMap hsymp measurableSet_closedBall)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) = 2 := by
    rw [finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]
  have hB₂_eq : MeasureTheory.volume B₂ = ENNReal.ofReal (49 / 25) * MeasureTheory.volume B₁ := by
    rw [Measure.addHaar_closedBall' MeasureTheory.volume
      (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) (by norm_num : (0 : ℝ) ≤ 7 / 5), hdim]
    congr 2
    norm_num
  have hB₁_pos : 0 < MeasureTheory.volume B₁ :=
    Metric.measure_closedBall_pos MeasureTheory.volume 0 one_pos
  have hB₁_fin : MeasureTheory.volume B₁ ≠ ⊤ := measure_closedBall_lt_top.ne
  have hgt : MeasureTheory.volume B₁ < MeasureTheory.volume B₂ := by
    rw [hB₂_eq, mul_comm]
    conv_lhs => rw [← mul_one (MeasureTheory.volume B₁)]
    exact ENNReal.mul_lt_mul_right hB₁_pos.ne' hB₁_fin
      (ENNReal.one_lt_ofReal.mpr (by norm_num))
  exact hgt.not_ge hvol_le

/-- **Topological symplectic area obstruction for global symplectic embeddings**: there exists no
globally defined injective `C²` symplectic map `σ` on `EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)`
approximating `puncturedPlaneRadialEmbedding` within `1 / 2` on `Metric.sphere 0 1`. -/
theorem not_exists_global_symplectic_embedding_approx_puncturedPlaneRadialEmbedding :
    ¬ ∃ σ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1),
      ContDiff ℝ 2 σ ∧ IsSymplecticMap σ ∧ Function.Injective σ ∧
        ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1,
          ‖σ z - puncturedPlaneRadialEmbedding z‖ < 1 / 2 := by
  rintro ⟨σ, hC2, hsymp, -, happrox⟩
  exact not_exists_global_symplecticMap_approx_puncturedPlaneRadialEmbedding
    ⟨σ, hC2, hsymp, happrox⟩

example :
    let σ : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) → EuclideanSpace ℝ (Fin 1 ⊕ Fin 1) :=
      fun z ↦ (2 : ℝ) • z
    ContDiff ℝ 2 σ ∧
      ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1 ⊕ Fin 1)) 1,
        ‖σ z - (2 : ℝ) • z‖ < 1 / 2 := by
  refine ⟨contDiff_id.const_smul (2 : ℝ), fun z _ ↦ ?_⟩
  simp

end AreaObstruction

end Dynamics
