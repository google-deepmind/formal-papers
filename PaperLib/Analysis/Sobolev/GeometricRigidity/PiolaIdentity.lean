module

public import PaperLib.Analysis.Sobolev.GeometricRigidity
public import PaperLib.LinearAlgebra.Matrix.CofactorMinor
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.Mollification.Interior
import TauCeti.Analysis.Sobolev.TestFunctionLp.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Basic
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity.Bilinear

/-!
# $n$-Dimensional Piola Identity (Smooth, Lipschitz Distributional, and $W^{1,2}_0$)

This module proves the classical $n$-dimensional Piola identity stating that the cofactor matrix
of a Jacobian matrix is row-wise divergence-free, first pointwise for $C^2$ maps, then in the
distributional sense for $C^2$ and locally Lipschitz maps, and finally tested against arbitrary
$W^{1,2}_0(U)$ Sobolev functions on bounded open domains, all under standard Lean axioms.

## Main declarations

All declarations live in `namespace PaperLib.GeometricRigidity`:

* `cofactor_apply_eq_sum_perm`: permutation expansion of `A.cofactor i j` over
  permutations `σ : Equiv.Perm (Fin n)` satisfying `σ i = j`.
* `sum_fderiv_cofactor_fderivMatrix_eq_zero`: smooth $n$-dimensional Piola
  identity `∑ j, ∂_j ((cof (Du))_{i, j}) = 0` at every point of $C^2$ regularity.
* `integral_cofactor_fderivMatrix_mul_lineDeriv_eq_zero_of_contDiffOn`:
  distributional Piola identity for $C^2$ maps on an open set `U`.
* `integral_cofactor_fderivMatrix_mul_lineDeriv_eq_zero_of_lipschitzOnWith`:
  distributional Piola identity for Lipschitz maps on an open set `U`, proved by interior
  mollification and uniform Lipschitz continuity of cofactors on bounded matrix balls.
* `integral_cofactor_fderivMatrix_inner_gradient_eq_zero_of_lipschitzOnWith`:
  extension of the Lipschitz Piola identity from test functions to `TauCeti.W1p0 volume U 2` on
  any bounded open set `U`.
-/

public section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace Matrix NNReal Topology

open GeometricRigidity

namespace PaperLib.GeometricRigidity

/-! ### 1. Permutation Expansion of the Cofactor Matrix -/

/-- Permutation expansion of the `(i, j)`-entry of the cofactor matrix of a real `n × n` matrix:
`A.cofactor i j = ∑_{σ i = j} sign(σ) ∏_{r ≠ i} A r (σ r)`. -/
theorem cofactor_apply_eq_sum_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    A.cofactor i j =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
        (Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, A r (σ r) := by
  rw [Matrix.cofactor_apply, Matrix.adjugate_apply, ← Matrix.det_transpose, Matrix.det_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [Matrix.transpose_apply, Matrix.updateRow_self, Pi.single_apply]
  have hprod :
      ∏ r ∈ Finset.univ.erase i, (A.updateRow i (Pi.single j 1)) r (σ r) =
        ∏ r ∈ Finset.univ.erase i, A r (σ r) :=
    Finset.prod_congr rfl fun r hr ↦ by
      rw [Matrix.updateRow_ne (Finset.ne_of_mem_erase hr)]
  rw [hprod]
  split_ifs with h
  · simp
  · simp

/-! ### 2. Smooth $n$-Dimensional Piola Identity -/

private noncomputable def entryEvalCLM {n : ℕ} (r j : Fin n) :
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj r).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace.single j 1))

private theorem entryEvalCLM_apply {n : ℕ} (r j : Fin n)
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
    entryEvalCLM r j L = fderivMatrix L r j := by
  rw [fderivMatrix_apply]
  rfl

private theorem hasFDerivAt_fderivMatrix_entry {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (r j : Fin n) :
    HasFDerivAt (fun z ↦ fderivMatrix (fderiv ℝ u z) r j)
      ((entryEvalCLM r j).comp (fderiv ℝ (fderiv ℝ u) x)) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (m := 1) (by norm_num)
  have hd : HasFDerivAt (fderiv ℝ u) (fderiv ℝ (fderiv ℝ u) x) x :=
    (h1.differentiableAt (by simp)).hasFDerivAt
  simpa only [Function.comp_def, entryEvalCLM_apply] using (entryEvalCLM r j).hasFDerivAt.comp x hd

private theorem hasFDerivAt_cofactor_fderivMatrix {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (i j : Fin n) :
    HasFDerivAt (fun z ↦ (fderivMatrix (fderiv ℝ u z)).cofactor i j)
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
        (Equiv.Perm.sign σ : ℝ) •
          ∑ r ∈ Finset.univ.erase i,
            (∏ t ∈ (Finset.univ.erase i).erase r, fderivMatrix (fderiv ℝ u x) t (σ t)) •
              ((entryEvalCLM r (σ r)).comp (fderiv ℝ (fderiv ℝ u) x))) x := by
  have hfun : (fun z ↦ (fderivMatrix (fderiv ℝ u z)).cofactor i j) =
      fun z ↦ ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ r ∈ Finset.univ.erase i, fderivMatrix (fderiv ℝ u z) r (σ r) := by
    ext z
    exact cofactor_apply_eq_sum_perm (fderivMatrix (fderiv ℝ u z)) i j
  rw [hfun]
  refine HasFDerivAt.fun_sum fun σ _ ↦ ?_
  have hprod : HasFDerivAt
      (fun z ↦ ∏ r ∈ Finset.univ.erase i, fderivMatrix (fderiv ℝ u z) r (σ r))
      (∑ r ∈ Finset.univ.erase i,
        (∏ t ∈ (Finset.univ.erase i).erase r, fderivMatrix (fderiv ℝ u x) t (σ t)) •
          ((entryEvalCLM r (σ r)).comp (fderiv ℝ (fderiv ℝ u) x))) x :=
    HasFDerivAt.finsetProd fun r _ ↦ hasFDerivAt_fderivMatrix_entry hu r (σ r)
  exact hprod.const_mul (Equiv.Perm.sign σ : ℝ)

/-- **Smooth $n$-dimensional Piola identity**: if `u : ℝⁿ → ℝⁿ` is $C^2$ at `x`, then each row
`i` of the cofactor matrix `cof (Du)` has vanishing divergence at `x`, i.e.,
`∑ j, ∂_j ((cof (Du))_{i, j}) (x) = 0`. -/
theorem sum_fderiv_cofactor_fderivMatrix_eq_zero {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (i : Fin n) :
    ∑ j : Fin n,
      fderiv ℝ (fun z ↦ (fderivMatrix (fderiv ℝ u z)).cofactor i j) x
        (EuclideanSpace.single j 1) = 0 := by
  have hsymm : IsSymmSndFDerivAt ℝ u x := hu.isSymmSndFDerivAt (by simp)
  have hterm (j : Fin n) :
      fderiv ℝ (fun z ↦ (fderivMatrix (fderiv ℝ u z)).cofactor i j) x
          (EuclideanSpace.single j 1) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
          (Equiv.Perm.sign σ : ℝ) *
            ∑ r ∈ Finset.univ.erase i,
              (∏ t ∈ (Finset.univ.erase i).erase r, fderivMatrix (fderiv ℝ u x) t (σ t)) *
                ((fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (σ i) 1))
                  (EuclideanSpace.single (σ r) 1) r) := by
    rw [(hasFDerivAt_cofactor_fderivMatrix hu i j).fderiv]
    simp only [sum_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, entryEvalCLM_apply, fderivMatrix_apply]
    refine Finset.sum_congr rfl fun σ hσ ↦ ?_
    have hσi : σ i = j := (Finset.mem_filter.mp hσ).2
    rw [hσi]
  simp_rw [hterm]
  rw [Finset.sum_fiberwise Finset.univ (fun σ : Equiv.Perm (Fin n) ↦ σ i)]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hri : r ≠ i := Finset.ne_of_mem_erase hr
  let τ : Equiv.Perm (Fin n) := Equiv.swap i r
  let H : Equiv.Perm (Fin n) → ℝ := fun σ ↦
    (Equiv.Perm.sign σ : ℝ) *
      ((∏ t ∈ (Finset.univ.erase i).erase r, fderivMatrix (fderiv ℝ u x) t (σ t)) *
        ((fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (σ i) 1))
          (EuclideanSpace.single (σ r) 1) r))
  have hH : ∀ σ : Equiv.Perm (Fin n), H (σ * τ) = - H σ := fun σ ↦ by
    dsimp only [H]
    have hsign : (Equiv.Perm.sign (σ * τ) : ℝ) = - (Equiv.Perm.sign σ : ℝ) := by
      rw [map_mul, Equiv.Perm.sign_swap hri.symm]
      simp
    have h1 : (σ * τ) i = σ r := by simp [τ]
    have h2 : (σ * τ) r = σ i := by simp [τ]
    have hprod :
        ∏ t ∈ (Finset.univ.erase i).erase r, fderivMatrix (fderiv ℝ u x) t ((σ * τ) t) =
          ∏ t ∈ (Finset.univ.erase i).erase r, fderivMatrix (fderiv ℝ u x) t (σ t) := by
      refine Finset.prod_congr rfl fun t ht ↦ ?_
      have htr : t ≠ r := Finset.ne_of_mem_erase ht
      have hti : t ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht)
      simp [τ, Equiv.swap_apply_of_ne_of_ne hti htr]
    have hsec :
        (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (σ r) 1))
            (EuclideanSpace.single (σ i) 1) r =
          (fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single (σ i) 1))
            (EuclideanSpace.single (σ r) 1) r := by
      rw [hsymm.eq]
    rw [hsign, h1, h2, hprod, hsec]
    ring
  have hsum_eq : ∑ σ : Equiv.Perm (Fin n), H σ = ∑ σ : Equiv.Perm (Fin n), H (σ * τ) :=
    (Equiv.sum_comp (Equiv.mulRight τ) H).symm
  have hsum_neg : ∑ σ : Equiv.Perm (Fin n), H σ = - ∑ σ : Equiv.Perm (Fin n), H σ := by
    calc ∑ σ : Equiv.Perm (Fin n), H σ
        = ∑ σ : Equiv.Perm (Fin n), H (σ * τ) := hsum_eq
      _ = ∑ σ : Equiv.Perm (Fin n), - H σ := Finset.sum_congr rfl fun σ _ ↦ hH σ
      _ = - ∑ σ : Equiv.Perm (Fin n), H σ := Finset.sum_neg_distrib H
  linarith

/-! ### 3. Distributional Piola Identity for Smooth Maps -/

private theorem contDiffAt_cofactor_fderivMatrix {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ 2 u x) (i j : Fin n) :
    ContDiffAt ℝ 1 (fun z ↦ (fderivMatrix (fderiv ℝ u z)).cofactor i j) x := by
  have hfun : (fun z ↦ (fderivMatrix (fderiv ℝ u z)).cofactor i j) =
      fun z ↦ ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
        (Equiv.Perm.sign σ : ℝ) *
          ∏ r ∈ Finset.univ.erase i, fderivMatrix (fderiv ℝ u z) r (σ r) := by
    ext z
    exact cofactor_apply_eq_sum_perm (fderivMatrix (fderiv ℝ u z)) i j
  rw [hfun]
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (m := 1) (by norm_num)
  refine ContDiffAt.sum fun σ _ ↦ ContDiffAt.mul contDiffAt_const ?_
  refine Finset.induction_on (Finset.univ.erase i) ?_ ?_
  · simpa using (contDiffAt_const (c := (1 : ℝ)))
  · intro r s hr ih
    simp_rw [Finset.prod_insert hr]
    refine ContDiffAt.mul ?_ ih
    simpa only [Function.comp_def, entryEvalCLM_apply] using
      (entryEvalCLM r (σ r)).contDiff.contDiffAt.comp x hf1

private theorem continuous_mul_of_continuousOn_of_tsupport_subset {E : Type*}
    [TopologicalSpace E] {U : Set E} (hU : IsOpen U) {f g : E → ℝ}
    (hf : ContinuousOn f U) (hg : Continuous g) (hsub : tsupport g ⊆ U) :
    Continuous (fun x ↦ f x * g x) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact (hf.continuousAt (hU.mem_nhds hx)).mul hg.continuousAt
  · have hx_compl : x ∈ (tsupport g)ᶜ := fun h ↦ hx (hsub h)
    have hzero : (fun z ↦ f z * g z) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx_compl] with z hz
      have hgz : g z = 0 := image_eq_zero_of_notMem_tsupport hz
      simp [hgz]
    exact continuousAt_const.congr hzero.symm

private theorem integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hfa (integrable_finset_sum_real s hfs), ih hfs]

private theorem continuous_cofactor_entry {n : ℕ} (i j : Fin n) :
    Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.cofactor i j) := by
  classical
  have hEq : (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A.cofactor i j) =
      fun A ↦ ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
        (Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, A r (σ r) := by
    ext A; exact cofactor_apply_eq_sum_perm A i j
  rw [hEq]
  refine Finset.induction_on (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j)) ?_ ?_
  · simpa using continuous_const
  · intro σ s hσ ih
    simp_rw [Finset.sum_insert hσ]
    refine (continuous_const.mul ?_).add ih
    refine Finset.induction_on (Finset.univ.erase i) ?_ ?_
    · simpa using continuous_const
    · intro r t hr iht
      simp_rw [Finset.prod_insert hr]
      have hrc : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A r (σ r)) :=
        (continuous_apply (σ r)).comp (continuous_apply r)
      exact hrc.mul iht

/-- **Distributional smooth $n$-dimensional Piola identity**: if `u : ℝⁿ → ℝⁿ` is $C^2$ on an
open set `U`, then for every test function `φ ∈ C_c^∞(U)` and row `i`,
`∫_U ∑_j (cof (Du))_{i, j} ∂_j φ = 0`. -/
theorem integral_cofactor_fderivMatrix_mul_lineDeriv_eq_zero_of_contDiffOn {n : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffOn ℝ 2 u (U : Set (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓓(U, ℝ)) (i : Fin n) :
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
      ∑ j : Fin n,
        (fderivMatrix (fderiv ℝ u x)).cofactor i j *
          _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
            (EuclideanSpace.single j 1) = 0 := by
  let c : Fin n → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun j z ↦ (fderivMatrix (fderiv ℝ u z)).cofactor i j
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun j ↦ EuclideanSpace.single j 1
  have hφ_cd : ContDiff ℝ ∞ (φ : EuclideanSpace ℝ (Fin n) → ℝ) := φ.contDiff
  have hφ_diff : ∀ x, DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x := fun x ↦
    (hφ_cd.differentiable (by simp)).differentiableAt
  have hφ_cpt : HasCompactSupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) := φ.hasCompactSupport
  have hφ_sub : tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) ⊆ (U : Set _) := φ.tsupport_subset
  have hc_cd : ∀ j, ContDiffOn ℝ 1 (c j) (U : Set _) := fun j x hx ↦
    (contDiffAt_cofactor_fderivMatrix (hu.contDiffAt (U.isOpen.mem_nhds hx)) i j).contDiffWithinAt
  have hc_cont : ∀ j, ContinuousOn (c j) (U : Set _) := fun j ↦ (hc_cd j).continuousOn
  have hfc_cont : ∀ j, ContinuousOn (fun x ↦ fderiv ℝ (c j) x (e j)) (U : Set _) := fun j ↦ by
    have hfd : ContinuousOn (fderiv ℝ (c j)) (U : Set _) :=
      (hc_cd j).continuousOn_fderiv_of_isOpen U.isOpen le_rfl
    exact (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous.comp_continuousOn hfd
  have hline : ∀ j x,
      _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (e j) =
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (e j) := fun j x ↦
    (hφ_diff x).lineDeriv_eq_fderiv
  have hfdφ_cont : ∀ j, Continuous (fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (e j)) :=
    fun j ↦ (ContinuousLinearMap.apply ℝ ℝ (e j)).continuous.comp
      (hφ_cd.continuous_fderiv (by simp))
  have hfdφ_sub : ∀ j,
      tsupport (fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (e j)) ⊆ (U : Set _) := by
    intro j
    have h1 : tsupport (fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (e j)) ⊆
        tsupport (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
      show tsupport ((ContinuousLinearMap.apply ℝ ℝ (e j)) ∘
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) ⊆ _ from
        tsupport_comp_subset (map_zero _) _
    exact h1.trans ((tsupport_fderiv_subset ℝ).trans hφ_sub)
  have hfdφ_cpt : ∀ j,
      HasCompactSupport (fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (e j)) := fun j ↦
    show HasCompactSupport ((ContinuousLinearMap.apply ℝ ℝ (e j)) ∘
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) from
      (hφ_cpt.fderiv ℝ).comp_left (map_zero _)
  have hint_fg' : ∀ j, Integrable
      (fun x ↦ c j x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (e j)) volume := fun j ↦
    (continuous_mul_of_continuousOn_of_tsupport_subset U.isOpen (hc_cont j) (hfdφ_cont j)
      (hfdφ_sub j)).integrable_of_hasCompactSupport (hfdφ_cpt j).mul_left
  have hint_f'g : ∀ j, Integrable
      (fun x ↦ fderiv ℝ (c j) x (e j) * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) volume := fun j ↦
    (continuous_mul_of_continuousOn_of_tsupport_subset U.isOpen (hfc_cont j) hφ_cd.continuous
      hφ_sub).integrable_of_hasCompactSupport hφ_cpt.mul_left
  have hint_fg : ∀ j, Integrable
      (fun x ↦ c j x * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) volume := fun j ↦
    (continuous_mul_of_continuousOn_of_tsupport_subset U.isOpen (hc_cont j) hφ_cd.continuous
      hφ_sub).integrable_of_hasCompactSupport hφ_cpt.mul_left
  have hset_eq :
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
          ∑ j : Fin n, c j x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (e j) =
        ∫ x, ∑ j : Fin n, c j x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (e j) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hzero : fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (e j) = 0 :=
      image_eq_zero_of_notMem_tsupport
        (f := fun z ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) z (e j))
        fun hmem ↦ hx (hfdφ_sub j hmem)
    rw [hzero, mul_zero]
  change ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
      ∑ j : Fin n, c j x * _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (e j) = 0
  simp_rw [hline]
  rw [hset_eq, integral_finset_sum_real Finset.univ (fun j _ ↦ hint_fg' j)]
  have hibp : ∀ j : Fin n,
      ∫ x, c j x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (e j) =
        - ∫ x, fderiv ℝ (c j) x (e j) * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x := fun j ↦
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (hint_f'g j) (hint_fg' j) (hint_fg j)
      (fun x hx ↦ (contDiffAt_cofactor_fderivMatrix
        (hu.contDiffAt (U.isOpen.mem_nhds (hφ_sub hx))) i j).differentiableAt (by simp))
      (fun x _ ↦ hφ_diff x)
  simp_rw [hibp, Finset.sum_neg_distrib,
    ← integral_finset_sum_real Finset.univ (fun j _ ↦ hint_f'g j)]
  have hzero_all : ∀ x,
      ∑ j : Fin n, fderiv ℝ (c j) x (e j) * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
    intro x
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ (U : Set (EuclideanSpace ℝ (Fin n)))
    · have hdiv := sum_fderiv_cofactor_fderivMatrix_eq_zero
        (hu.contDiffAt (U.isOpen.mem_nhds hx)) i
      rw [hdiv, zero_mul]
    · have hφ0 : (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hφ_sub hmem)
      rw [hφ0, mul_zero]
  simp [hzero_all]

/-! ### 4. Distributional Piola Identity for Lipschitz Maps -/

private theorem abs_finset_prod_sub_prod_le {ι : Type*} (s : Finset ι)
    {a b : ι → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ r ∈ s, |a r| ≤ M) (hb : ∀ r ∈ s, |b r| ≤ M) :
    |∏ r ∈ s, a r - ∏ r ∈ s, b r| ≤ M ^ (s.card - 1) * ∑ r ∈ s, |a r - b r| := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.sum_insert hx,
      Finset.card_insert_of_notMem hx, Nat.add_sub_cancel]
    have ha_x : |a x| ≤ M := ha x (Finset.mem_insert_self x s)
    have hb_x : |b x| ≤ M := hb x (Finset.mem_insert_self x s)
    have ha_s : ∀ r ∈ s, |a r| ≤ M := fun r hr ↦ ha r (Finset.mem_insert_of_mem hr)
    have hb_s : ∀ r ∈ s, |b r| ≤ M := fun r hr ↦ hb r (Finset.mem_insert_of_mem hr)
    have hprod_a : |∏ r ∈ s, a r| ≤ M ^ s.card := by
      rw [Finset.abs_prod]
      calc ∏ r ∈ s, |a r| ≤ ∏ _r ∈ s, M := Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) ha_s
        _ = M ^ s.card := by rw [Finset.prod_const]
    have hsplit : a x * ∏ r ∈ s, a r - b x * ∏ r ∈ s, b r =
        (a x - b x) * ∏ r ∈ s, a r + b x * (∏ r ∈ s, a r - ∏ r ∈ s, b r) := by ring
    rw [hsplit]
    calc |(a x - b x) * ∏ r ∈ s, a r + b x * (∏ r ∈ s, a r - ∏ r ∈ s, b r)|
        ≤ |(a x - b x) * ∏ r ∈ s, a r| + |b x * (∏ r ∈ s, a r - ∏ r ∈ s, b r)| := abs_add_le _ _
      _ = |a x - b x| * |∏ r ∈ s, a r| + |b x| * |∏ r ∈ s, a r - ∏ r ∈ s, b r| := by
          rw [abs_mul, abs_mul]
      _ ≤ |a x - b x| * M ^ s.card +
            M * (M ^ (s.card - 1) * ∑ r ∈ s, |a r - b r|) := by
          gcongr
          exact ih ha_s hb_s
      _ ≤ M ^ s.card * (|a x - b x| + ∑ r ∈ s, |a r - b r|) := by
          rcases s.eq_empty_or_nonempty with rfl | hne
          · simp
          · have hcard : 1 ≤ s.card := Finset.one_le_card.mpr hne
            have hpow : M * M ^ (s.card - 1) = M ^ s.card := by
              rw [← pow_succ', Nat.sub_add_cancel hcard]
            rw [← mul_assoc, hpow]
            linarith

private theorem abs_fderivMatrix_apply_le {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (r c : Fin n) :
    |fderivMatrix L r c| ≤ ‖L‖ := by
  rw [fderivMatrix_apply]
  have h1 : |L (EuclideanSpace.single c 1) r| ≤ ‖L (EuclideanSpace.single c 1)‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (L (EuclideanSpace.single c 1)) r
  have h2 : ‖L (EuclideanSpace.single c 1)‖ ≤ ‖L‖ * ‖(EuclideanSpace.single c (1 : ℝ) :
      EuclideanSpace ℝ (Fin n))‖ := L.le_opNorm _
  have h3 : ‖(EuclideanSpace.single c (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [EuclideanSpace.single]
  rw [h3, mul_one] at h2
  exact h1.trans h2

private theorem abs_cofactor_fderivMatrix_le {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {M : ℝ} (hM : 0 ≤ M) (hL : ‖L‖ ≤ M) (i j : Fin n) :
    |(fderivMatrix L).cofactor i j| ≤ (Nat.factorial n : ℝ) * M ^ (n - 1) := by
  rw [cofactor_apply_eq_sum_perm]
  calc |∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
          (Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, fderivMatrix L r (σ r)|
      ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
          |(Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, fderivMatrix L r (σ r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j), M ^ (n - 1) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [abs_mul, Finset.abs_prod]
        have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        calc ∏ r ∈ Finset.univ.erase i, |fderivMatrix L r (σ r)|
            ≤ ∏ _r ∈ Finset.univ.erase i, M :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
                fun r _ ↦ (abs_fderivMatrix_apply_le L r (σ r)).trans hL
          _ = M ^ (n - 1) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    _ = ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j)).card : ℝ) * M ^ (n - 1) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.factorial n : ℝ) * M ^ (n - 1) := by
        gcongr
        have hle : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j)).card ≤
            Fintype.card (Equiv.Perm (Fin n)) := Finset.card_le_univ _
        simpa [Fintype.card_perm, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hle

private theorem abs_cofactor_fderivMatrix_sub_le {n : ℕ}
    (L₁ L₂ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    {M : ℝ} (hM : 0 ≤ M) (hL₁ : ‖L₁‖ ≤ M) (hL₂ : ‖L₂‖ ≤ M) (i j : Fin n) :
    |(fderivMatrix L₁).cofactor i j - (fderivMatrix L₂).cofactor i j| ≤
      (Nat.factorial n : ℝ) * (M ^ (n - 2) * (n : ℝ)) * ‖L₁ - L₂‖ := by
  rw [cofactor_apply_eq_sum_perm, cofactor_apply_eq_sum_perm, ← Finset.sum_sub_distrib]
  have hcard_erase : (Finset.univ.erase i).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  calc |∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
          ((Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, fderivMatrix L₁ r (σ r) -
            (Equiv.Perm.sign σ : ℝ) * ∏ r ∈ Finset.univ.erase i, fderivMatrix L₂ r (σ r))|
      ≤ ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
          |(Equiv.Perm.sign σ : ℝ) * (∏ r ∈ Finset.univ.erase i, fderivMatrix L₁ r (σ r) -
            ∏ r ∈ Finset.univ.erase i, fderivMatrix L₂ r (σ r))| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun σ _ ↦ by ring_nf
    _ ≤ ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j),
          (M ^ (n - 2) * (n : ℝ) * ‖L₁ - L₂‖) := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [abs_mul]
        have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        have hprod := abs_finset_prod_sub_prod_le (Finset.univ.erase i) hM
          (fun r _ ↦ (abs_fderivMatrix_apply_le L₁ r (σ r)).trans hL₁)
          (fun r _ ↦ (abs_fderivMatrix_apply_le L₂ r (σ r)).trans hL₂)
        rw [hcard_erase, Nat.sub_sub] at hprod
        have hsum_le :
            ∑ r ∈ Finset.univ.erase i, |fderivMatrix L₁ r (σ r) - fderivMatrix L₂ r (σ r)| ≤
              (n : ℝ) * ‖L₁ - L₂‖ := by
          calc ∑ r ∈ Finset.univ.erase i, |fderivMatrix L₁ r (σ r) - fderivMatrix L₂ r (σ r)|
              ≤ ∑ _r ∈ Finset.univ.erase i, ‖L₁ - L₂‖ :=
                Finset.sum_le_sum fun r _ ↦ by
                  have hsub : fderivMatrix L₁ r (σ r) - fderivMatrix L₂ r (σ r) =
                      fderivMatrix (L₁ - L₂) r (σ r) := by simp
                  rw [hsub]
                  exact abs_fderivMatrix_apply_le (L₁ - L₂) r (σ r)
            _ = ((Finset.univ.erase i).card : ℝ) * ‖L₁ - L₂‖ := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (n : ℝ) * ‖L₁ - L₂‖ := by
                gcongr
                exact hcard_erase ▸ Nat.sub_le n 1
        calc |∏ r ∈ Finset.univ.erase i, fderivMatrix L₁ r (σ r) -
                ∏ r ∈ Finset.univ.erase i, fderivMatrix L₂ r (σ r)|
            ≤ M ^ (n - 2) * ∑ r ∈ Finset.univ.erase i,
                |fderivMatrix L₁ r (σ r) - fderivMatrix L₂ r (σ r)| := by
              simpa [show 1 + 1 = 2 by rfl] using hprod
          _ ≤ M ^ (n - 2) * ((n : ℝ) * ‖L₁ - L₂‖) := by gcongr
          _ = M ^ (n - 2) * (n : ℝ) * ‖L₁ - L₂‖ := by ring
    _ = ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j)).card : ℝ) *
          (M ^ (n - 2) * (n : ℝ) * ‖L₁ - L₂‖) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.factorial n : ℝ) * (M ^ (n - 2) * (n : ℝ)) * ‖L₁ - L₂‖ := by
        rw [mul_assoc (Nat.factorial n : ℝ)]
        gcongr
        have hle : (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i = j)).card ≤
            Fintype.card (Equiv.Perm (Fin n)) := Finset.card_le_univ _
        simpa [Fintype.card_perm, Fintype.card_fin] using (Nat.cast_le (α := ℝ)).mpr hle

private theorem norm_convolution_normed_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure E} [μ.IsAddHaarMeasure]
    (ρ : ContDiffBump (0 : E)) {g : E → F} {M : ℝ}
    (hg : ∀ x, ‖g x‖ ≤ M) (x : E) :
    ‖(g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] F →L[ℝ] F).flip, μ] ρ.normed μ) x‖ ≤ M := by
  rw [convolution_def]
  calc ‖∫ t, (ρ.normed μ (x - t)) • g t ∂μ‖
      ≤ ∫ t, ‖(ρ.normed μ (x - t)) • g t‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, ρ.normed μ (x - t) * M ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (Eventually.of_forall fun t ↦ ?_)
        · exact ((ρ.integrable_normed (μ := μ)).comp_sub_left x).mul_const M
        · dsimp only
          rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg_normed _)]
          exact mul_le_mul_of_nonneg_left (hg t) (ρ.nonneg_normed _)
    _ = (∫ t, ρ.normed μ (x - t) ∂μ) * M := integral_mul_const M _
    _ = (∫ t, ρ.normed μ t ∂μ) * M := by rw [integral_sub_left_eq_self]
    _ = M := by rw [ρ.integral_normed, one_mul]

private theorem continuous_lineDeriv_testFun {n : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(U, ℝ)) (j : Fin n) :
    Continuous (fun x ↦ _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
      (EuclideanSpace.single j 1)) := by
  have hEq : (fun x ↦ _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
      (EuclideanSpace.single j 1)) =
      fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) := by
    ext x
    exact (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
  rw [hEq]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).continuous.comp
    (φ.contDiff.continuous_fderiv (by simp))

private theorem hasCompactSupport_lineDeriv_testFun {n : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(U, ℝ)) (j : Fin n) :
    HasCompactSupport (fun x ↦ _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
      (EuclideanSpace.single j 1)) := by
  have hEq : (fun x ↦ _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
      (EuclideanSpace.single j 1)) =
      fun x ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1) := by
    ext x
    exact (φ.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
  rw [hEq]
  exact show HasCompactSupport
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) from
    (φ.hasCompactSupport.fderiv ℝ).comp_left (map_zero _)

private theorem lineDeriv_testFun_eq_zero_of_notMem_tsupport {n : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(U, ℝ)) (j : Fin n)
    {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)) :
    _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
      (EuclideanSpace.single j 1) = 0 := by
  have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  rw [hdiff.lineDeriv_eq_fderiv]
  have hsub : tsupport (fun z ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) z
      (EuclideanSpace.single j 1)) ⊆ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    (show tsupport ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)) ∘
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) ⊆ _ from
      tsupport_comp_subset (map_zero _) _).trans (tsupport_fderiv_subset ℝ)
  exact image_eq_zero_of_notMem_tsupport
    (f := fun z ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) z (EuclideanSpace.single j 1))
    fun hmem ↦ hx (hsub hmem)

private theorem exists_bound_lineDeriv_testFun {n : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(U, ℝ)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j x,
      |_root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
        (EuclideanSpace.single j 1)| ≤ B := by
  have hcont : Continuous (fun x ↦ ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖) :=
    (φ.contDiff.continuous_fderiv (by simp)).norm
  obtain ⟨B, hB⟩ :=
    hcont.bounded_above_of_compact_support (φ.hasCompactSupport.fderiv ℝ).norm
  refine ⟨max B 0, le_max_right B 0, fun j x ↦ ?_⟩
  have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  rw [hdiff.lineDeriv_eq_fderiv, ← Real.norm_eq_abs]
  have h1 : ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (EuclideanSpace.single j 1)‖ ≤
      ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ *
        ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h2 : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin n))‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp [EuclideanSpace.single]
  rw [h2, mul_one] at h1
  have hBx : ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ≤ B := by
    simpa only [norm_norm] using hB x
  exact h1.trans (hBx.trans (le_max_left B 0))

private theorem integrableOn_cofactor_mul_lineDeriv_of_lipschitzOnWith {n : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : NNReal}
    (hv : LipschitzOnWith K v (U : Set (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓓(U, ℝ)) (i : Fin n) :
    IntegrableOn
      (fun x ↦ ∑ j : Fin n,
        (fderivMatrix (fderiv ℝ v x)).cofactor i j *
          _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
            (EuclideanSpace.single j 1)) (U : Set (EuclideanSpace ℝ (Fin n))) volume := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)
  have hS_cpt : IsCompact S := φ.hasCompactSupport
  obtain ⟨B, hB_nonneg, hB⟩ := exists_bound_lineDeriv_testFun φ
  have hdom : Integrable
      (S.indicator fun _ : EuclideanSpace ℝ (Fin n) ↦
        (Nat.factorial n : ℝ) * (K : ℝ) ^ (n - 1) * B)
      (volume.restrict (U : Set (EuclideanSpace ℝ (Fin n)))) := by
    have hconst : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin n) ↦ (Nat.factorial n : ℝ) * (K : ℝ) ^ (n - 1) * B)
        S volume :=
      integrableOn_const (hs := hS_cpt.measure_lt_top.ne)
    exact (hconst.integrable_indicator hS_cpt.isClosed.measurableSet).integrableOn
  refine integrable_finset_sum_real Finset.univ fun j _ ↦ ?_
  have hc_meas : Measurable (fun x ↦ (fderivMatrix (fderiv ℝ v x)).cofactor i j) := by
    have h1 : Measurable (fun x ↦ fderivMatrix (fderiv ℝ v x)) := by
      simpa only [Function.comp_def, fderivMatrixCLE_apply] using
        (fderivMatrixCLE (n := n)).continuous.measurable.comp (measurable_fderiv ℝ v)
    exact (continuous_cofactor_entry i j).measurable.comp h1
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (fderivMatrix (fderiv ℝ v x)).cofactor i j *
        _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
          (EuclideanSpace.single j 1)) (volume.restrict U) :=
    (hc_meas.mul (continuous_lineDeriv_testFun φ j).measurable).aestronglyMeasurable
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs]
  by_cases hxS : x ∈ S
  · rw [Set.indicator_of_mem hxS, abs_mul]
    have hDv : ‖fderiv ℝ v x‖ ≤ (K : ℝ) :=
      norm_fderiv_le_of_lipschitzOn ℝ (U.isOpen.mem_nhds hx) hv
    exact mul_le_mul (abs_cofactor_fderivMatrix_le (fderiv ℝ v x) K.coe_nonneg hDv i j)
      (hB j x) (abs_nonneg _) (by positivity)
  · rw [Set.indicator_of_notMem hxS, lineDeriv_testFun_eq_zero_of_notMem_tsupport φ j hxS,
      mul_zero, abs_zero]

private theorem integrableOn_cofactor_mul_lineDeriv_of_contDiff {n : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hw : ContDiff ℝ ∞ w)
    (φ : 𝓓(U, ℝ)) (i : Fin n) :
    IntegrableOn
      (fun x ↦ ∑ j : Fin n,
        (fderivMatrix (fderiv ℝ w x)).cofactor i j *
          _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
            (EuclideanSpace.single j 1)) (U : Set (EuclideanSpace ℝ (Fin n))) volume := by
  refine integrable_finset_sum_real Finset.univ fun j _ ↦ ?_
  have hc_cont : Continuous (fun x ↦ (fderivMatrix (fderiv ℝ w x)).cofactor i j) := by
    have h1 : Continuous (fun x ↦ fderivMatrix (fderiv ℝ w x)) := by
      simpa only [Function.comp_def, fderivMatrixCLE_apply] using
        (fderivMatrixCLE (n := n)).continuous.comp (hw.continuous_fderiv (by simp))
    exact (continuous_cofactor_entry i j).comp h1
  have hcont : Continuous
      (fun x ↦ (fderivMatrix (fderiv ℝ w x)).cofactor i j *
        _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
          (EuclideanSpace.single j 1)) :=
    hc_cont.mul (continuous_lineDeriv_testFun φ j)
  have hcpt : HasCompactSupport
      (fun x ↦ (fderivMatrix (fderiv ℝ w x)).cofactor i j *
        _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
          (EuclideanSpace.single j 1)) :=
    (hasCompactSupport_lineDeriv_testFun φ j).mul_left
  exact (hcont.integrable_of_hasCompactSupport hcpt).integrableOn

private theorem tendsto_integral_norm_convolution_sub {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))}
    (hg : Integrable g volume) {ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n))}
    (hρ : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0)) :
    Tendsto
      (fun k ↦ ∫ x,
        ‖(g ⋆[(ContinuousLinearMap.lsmul ℝ ℝ :
            ℝ →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
              EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).flip, volume]
            (ρ k).normed volume) x - g x‖)
      atTop (𝓝 0) := by
  let L_D := (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).flip
  have hGk_int : ∀ k, Integrable (fun x ↦ (g ⋆[L_D, volume] (ρ k).normed volume) x - g x) volume :=
    fun k ↦ (hg.integrable_convolution L_D (ρ k).integrable_normed).sub hg
  have hl := TauCeti.tendsto_lintegral_enorm_normed_convolution_sub (mu := volume) hρ hg
  have hl' : Tendsto
      (fun k ↦ ∫⁻ x, ‖(g ⋆[L_D, volume] (ρ k).normed volume) x - g x‖ₑ) atTop (𝓝 0) := by
    refine hl.congr fun k ↦ lintegral_congr fun x ↦ ?_
    have hflip : (g ⋆[L_D, volume] (ρ k).normed volume) x =
        (((ρ k).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x :=
      congrFun (convolution_flip (f := (ρ k).normed volume) (g := g)
        (L := ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume)) x
    rw [hflip]
  have htoReal := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hl'
  simp only [Function.comp_def, ENNReal.toReal_zero] at htoReal
  exact htoReal.congr fun k ↦
    (integral_norm_eq_lintegral_eNorm (hGk_int k).aestronglyMeasurable).symm

/-- **Distributional $n$-dimensional Piola identity for Lipschitz maps**: if `v : ℝⁿ → ℝⁿ` is
Lipschitz on an open set `U`, then for every test function `φ ∈ C_c^∞(U)` and row `i`,
`∫_U ∑_j (cof (Dv))_{i, j} ∂_j φ = 0`. -/
theorem integral_cofactor_fderivMatrix_mul_lineDeriv_eq_zero_of_lipschitzOnWith {n : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : NNReal}
    (hv : LipschitzOnWith K v (U : Set (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓓(U, ℝ)) (i : Fin n) :
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
      ∑ j : Fin n,
        (fderivMatrix (fderiv ℝ v x)).cofactor i j *
          _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
            (EuclideanSpace.single j 1) = 0 := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)
  have hS_cpt : IsCompact S := φ.hasCompactSupport
  have hS_sub : S ⊆ (U : Set _) := φ.tsupport_subset
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := hS_cpt.exists_thickening_subset_open U.isOpen hS_sub
  let V : Opens (EuclideanSpace ℝ (Fin n)) := ⟨Metric.thickening δ S, Metric.isOpen_thickening⟩
  have hVU : (V : Set (EuclideanSpace ℝ (Fin n))) ⊆ (U : Set (EuclideanSpace ℝ (Fin n))) := hδ_sub
  have hV_bdd : IsBounded (V : Set (EuclideanSpace ℝ (Fin n))) := hS_cpt.isBounded.thickening
  have : Fact ((volume : Measure (EuclideanSpace ℝ (Fin n)))
      (V : Set (EuclideanSpace ℝ (Fin n))) < ⊤) :=
    ⟨hV_bdd.measure_lt_top⟩
  have hvV : LipschitzOnWith K v (V : Set (EuclideanSpace ℝ (Fin n))) := hv.mono hVU
  have hvW12 : MemVectorW12 V v (fderiv ℝ v) := memVectorW12_of_lipschitzOnWith hV_bdd hvV
  have hweak : TauCeti.HasWeakFDerivOn volume V v (fderiv ℝ v) := hvW12.hasWeakFDerivOn
  have hv_memLp : MemLp v 2 (volume.restrict V) := hvW12.memLp_value
  have hDv_bound : ∀ x ∈ (V : Set (EuclideanSpace ℝ (Fin n))), ‖fderiv ℝ v x‖ ≤ (K : ℝ) :=
    fun x hx ↦ norm_fderiv_le_of_lipschitzOn ℝ (V.isOpen.mem_nhds hx) hvV
  have hDv_memLp : MemLp (fderiv ℝ v) 2 (volume.restrict V) := by
    refine MemLp.of_bound (measurable_fderiv ℝ v).aestronglyMeasurable (K : ℝ) ?_
    filter_upwards [ae_restrict_mem V.isOpen.measurableSet] with x hx using hDv_bound x hx
  have hDv_ind_bound : ∀ x, ‖(V : Set _).indicator (fderiv ℝ v) x‖ ≤ (K : ℝ) := fun x ↦ by
    by_cases hx : x ∈ (V : Set _)
    · rw [Set.indicator_of_mem hx]; exact hDv_bound x hx
    · rw [Set.indicator_of_notMem hx, norm_zero]; exact K.coe_nonneg
  have hDv_ind_int : Integrable ((V : Set _).indicator (fderiv ℝ v)) volume := by
    have hmem1 : MemLp (fderiv ℝ v) 1 (volume.restrict V) :=
      hDv_memLp.mono_exponent (by norm_num)
    exact memLp_one_iff_integrable.mp
      ((memLp_indicator_iff_restrict V.isOpen.measurableSet.nullMeasurableSet).mpr hmem1)
  have hv_ind_locInt : LocallyIntegrable ((V : Set _).indicator v) volume :=
    ((memLp_indicator_iff_restrict V.isOpen.measurableSet.nullMeasurableSet).mpr
      hv_memLp).locallyIntegrable (by norm_num)
  let ρ : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun k ↦
    { rIn := δ / (2 * (k + 2 : ℝ))
      rOut := δ / (k + 2 : ℝ)
      rIn_pos := by positivity
      rIn_lt_rOut := by
        have hpos : (0 : ℝ) < (k + 2 : ℝ) := by positivity
        have h1 : (k + 2 : ℝ) < 2 * (k + 2 : ℝ) := by linarith
        exact div_lt_div_of_pos_left hδ_pos hpos h1 }
  have hρ_tendsto : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
    simpa [ρ, div_eq_mul_inv] using hinv.const_mul δ
  let L_v := (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).flip
  let L_D := (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).flip
  let vk : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun k ↦
    ((V : Set _).indicator v) ⋆[L_v, volume] (ρ k).normed volume
  let Gk : ℕ → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) := fun k ↦
    ((V : Set _).indicator (fderiv ℝ v)) ⋆[L_D, volume] (ρ k).normed volume
  have hvk_smooth : ∀ k, ContDiff ℝ ∞ (vk k) := fun k ↦
    (ρ k).hasCompactSupport_normed.contDiff_convolution_right L_v hv_ind_locInt
      (ρ k).contDiff_normed
  have hvk_fderiv : ∀ k, ∀ x ∈ S, fderiv ℝ (vk k) x = Gk k x := fun k x hx ↦ by
    refine hweak.fderiv_indicator_convolution_normed hv_memLp hDv_memLp
      (by norm_num) (by norm_num) (ρ k) x ?_
    intro y hy
    rw [Metric.mem_closedBall] at hy
    refine Metric.mem_thickening_iff.mpr ⟨x, hx, ?_⟩
    have hlt : (ρ k).rOut < δ := by
      dsimp only [ρ]
      have h1 : (1 : ℝ) < (k + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
    exact hy.trans_lt hlt
  have hvk_int_zero : ∀ k,
      ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
        ∑ j : Fin n,
          (fderivMatrix (fderiv ℝ (vk k) x)).cofactor i j *
            _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
              (EuclideanSpace.single j 1) = 0 := fun k ↦
    integral_cofactor_fderivMatrix_mul_lineDeriv_eq_zero_of_contDiffOn
      ((hvk_smooth k).of_le (by simp)).contDiffOn φ i
  obtain ⟨B, hB_nonneg, hB⟩ := exists_bound_lineDeriv_testFun φ
  let C₀ : ℝ := (Nat.factorial n : ℝ) * ((K : ℝ) ^ (n - 2) * (n : ℝ))
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  let C : ℝ := (n : ℝ) * (C₀ * B)
  have hC_nonneg : 0 ≤ C := by positivity
  let I₀ : ℝ :=
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
      ∑ j : Fin n,
        (fderivMatrix (fderiv ℝ v x)).cofactor i j *
          _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
            (EuclideanSpace.single j 1)
  have hGk_int : ∀ k, Integrable (fun x ↦ Gk k x - (V : Set _).indicator (fderiv ℝ v) x) volume :=
    fun k ↦ ((hDv_ind_int.integrable_convolution L_D (ρ k).integrable_normed).sub hDv_ind_int)
  have hGk_tendsto : Tendsto
      (fun k ↦ ∫ x, ‖Gk k x - (V : Set _).indicator (fderiv ℝ v) x‖) atTop (𝓝 0) :=
    tendsto_integral_norm_convolution_sub hDv_ind_int hρ_tendsto
  have hint_v := integrableOn_cofactor_mul_lineDeriv_of_lipschitzOnWith hv φ i
  have hI₀_le : ∀ k, |I₀| ≤ C * ∫ x, ‖Gk k x - (V : Set _).indicator (fderiv ℝ v) x‖ := by
    intro k
    have hint_vk := integrableOn_cofactor_mul_lineDeriv_of_contDiff (hvk_smooth k) φ i
    have hdiff_int : I₀ =
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
          ∑ j : Fin n,
            ((fderivMatrix (fderiv ℝ v x)).cofactor i j -
              (fderivMatrix (fderiv ℝ (vk k) x)).cofactor i j) *
              _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
                (EuclideanSpace.single j 1) := by
      calc I₀ = I₀ - 0 := (sub_zero I₀).symm
        _ = I₀ - ∫ x in (U : Set _), ∑ j : Fin n,
              (fderivMatrix (fderiv ℝ (vk k) x)).cofactor i j *
                _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
                  (EuclideanSpace.single j 1) := by rw [hvk_int_zero k]
        _ = ∫ x in (U : Set _),
              (∑ j : Fin n, (fderivMatrix (fderiv ℝ v x)).cofactor i j *
                  _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
                    (EuclideanSpace.single j 1)) -
              (∑ j : Fin n, (fderivMatrix (fderiv ℝ (vk k) x)).cofactor i j *
                  _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
                    (EuclideanSpace.single j 1)) := (integral_sub hint_v hint_vk).symm
        _ = _ := by
            refine setIntegral_congr_fun U.isOpen.measurableSet fun x _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdiff_int, ← Real.norm_eq_abs]
    calc ‖∫ x in (U : Set _),
            ∑ j : Fin n,
              ((fderivMatrix (fderiv ℝ v x)).cofactor i j -
                (fderivMatrix (fderiv ℝ (vk k) x)).cofactor i j) *
                _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
                  (EuclideanSpace.single j 1)‖
        ≤ ∫ x in (U : Set _),
            ‖∑ j : Fin n,
              ((fderivMatrix (fderiv ℝ v x)).cofactor i j -
                (fderivMatrix (fderiv ℝ (vk k) x)).cofactor i j) *
                _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
                  (EuclideanSpace.single j 1)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in (U : Set _), C * ‖Gk k x - (V : Set _).indicator (fderiv ℝ v) x‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            ((hGk_int k).norm.const_mul C).integrableOn ?_
          filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x _
          by_cases hxS : x ∈ S
          · have hxV : x ∈ (V : Set _) := Metric.self_subset_thickening hδ_pos S hxS
            have hGk_le : ‖Gk k x‖ ≤ (K : ℝ) :=
              norm_convolution_normed_le (ρ k) hDv_ind_bound x
            have hDv_le : ‖fderiv ℝ v x‖ ≤ (K : ℝ) := hDv_bound x hxV
            rw [hvk_fderiv k x hxS, Set.indicator_of_mem hxV, Real.norm_eq_abs]
            calc |∑ j : Fin n,
                    ((fderivMatrix (fderiv ℝ v x)).cofactor i j -
                      (fderivMatrix (Gk k x)).cofactor i j) *
                      _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
                        (EuclideanSpace.single j 1)|
                ≤ ∑ j : Fin n,
                    |((fderivMatrix (fderiv ℝ v x)).cofactor i j -
                      (fderivMatrix (Gk k x)).cofactor i j) *
                      _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
                        (EuclideanSpace.single j 1)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _j : Fin n, (C₀ * ‖Gk k x - fderiv ℝ v x‖ * B) := by
                  refine Finset.sum_le_sum fun j _ ↦ ?_
                  rw [abs_mul]
                  have hsub := abs_cofactor_fderivMatrix_sub_le (fderiv ℝ v x) (Gk k x)
                    K.coe_nonneg hDv_le hGk_le i j
                  rw [norm_sub_rev] at hsub
                  exact mul_le_mul hsub (hB j x) (abs_nonneg _)
                    (mul_nonneg hC₀_nonneg (norm_nonneg _))
              _ = C * ‖Gk k x - fderiv ℝ v x‖ := by
                  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                  dsimp only [C]; ring
          · have h0 : ∑ j : Fin n,
                ((fderivMatrix (fderiv ℝ v x)).cofactor i j -
                  (fderivMatrix (fderiv ℝ (vk k) x)).cofactor i j) *
                  _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
                    (EuclideanSpace.single j 1) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by
                rw [lineDeriv_testFun_eq_zero_of_notMem_tsupport φ j hxS, mul_zero]
            rw [h0, norm_zero]
            exact mul_nonneg hC_nonneg (norm_nonneg _)
      _ ≤ ∫ x, C * ‖Gk k x - (V : Set _).indicator (fderiv ℝ v) x‖ :=
          setIntegral_le_integral ((hGk_int k).norm.const_mul C)
            (Eventually.of_forall fun _ ↦ mul_nonneg hC_nonneg (norm_nonneg _))
      _ = C * ∫ x, ‖Gk k x - (V : Set _).indicator (fderiv ℝ v) x‖ := integral_const_mul C _
  have hlim : Tendsto (fun k ↦ C * ∫ x, ‖Gk k x - (V : Set _).indicator (fderiv ℝ v) x‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hGk_tendsto.const_mul C
  have habs_le : |I₀| ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hI₀_le)
  exact abs_eq_zero.mp (le_antisymm habs_le (abs_nonneg I₀))

/-! ### 5. Extension to $W^{1,2}_0(U)$ on Bounded Open Sets -/

/-- **$W^{1,2}_0$ Piola identity for Lipschitz maps**: if `U` is a bounded open set in `ℝⁿ`
and `v : ℝⁿ → ℝⁿ` is Lipschitz on `U`, then for every `w ∈ W^{1,2}_0(U)` and row `i`,
`∫_U ∑_j (cof (Dv))_{i, j} (∇ w)_j = 0`. -/
theorem integral_cofactor_fderivMatrix_inner_gradient_eq_zero_of_lipschitzOnWith {n : ℕ}
    {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hbdd : Bornology.IsBounded (U : Set (EuclideanSpace ℝ (Fin n))))
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : NNReal}
    (hv : LipschitzOnWith K v (U : Set (EuclideanSpace ℝ (Fin n))))
    (w : TauCeti.W1p0 MeasureTheory.volume U 2) (i : Fin n) :
    ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
      ∑ j : Fin n,
        (fderivMatrix (fderiv ℝ v x)).cofactor i j *
          (TauCeti.W1p.gradient (w : TauCeti.W1p MeasureTheory.volume U 2) x j) = 0 := by
  have : Fact ((volume : Measure (EuclideanSpace ℝ (Fin n))) (U : Set _) < ⊤) :=
    ⟨hbdd.measure_lt_top⟩
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x ↦
    WithLp.toLp 2 fun j : Fin n ↦ (fderivMatrix (fderiv ℝ v x)).cofactor i j
  have hF_meas : Measurable F := by
    have h1 : Measurable (fun x ↦ fderivMatrix (fderiv ℝ v x)) := by
      simpa only [Function.comp_def, fderivMatrixCLE_apply] using
        (fderivMatrixCLE (n := n)).continuous.measurable.comp (measurable_fderiv ℝ v)
    have h2 : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦
        WithLp.toLp 2 fun j : Fin n ↦ A.cofactor i j) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
        (continuous_pi fun j ↦ continuous_cofactor_entry i j)
    exact h2.measurable.comp h1
  have hF_memLp : MemLp F 2 (volume.restrict U) := by
    refine MemLp.of_bound hF_meas.aestronglyMeasurable
      (√(n : ℝ) * ((Nat.factorial n : ℝ) * (K : ℝ) ^ (n - 1))) ?_
    filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with x hx
    have hDv : ‖fderiv ℝ v x‖ ≤ (K : ℝ) :=
      norm_fderiv_le_of_lipschitzOn ℝ (U.isOpen.mem_nhds hx) hv
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    calc ∑ j : Fin n, ‖F x j‖ ^ 2
        ≤ ∑ _j : Fin n, ((Nat.factorial n : ℝ) * (K : ℝ) ^ (n - 1)) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _)
            (abs_cofactor_fderivMatrix_le (fderiv ℝ v x) K.coe_nonneg hDv i j) 2
      _ = (n : ℝ) * ((Nat.factorial n : ℝ) * (K : ℝ) ^ (n - 1)) ^ 2 := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  let FLp : Lp (EuclideanSpace ℝ (Fin n)) 2 (volume.restrict U) := hF_memLp.toLp F
  let Φ : TauCeti.W1p volume U 2 → ℝ := fun u ↦ ⟪FLp, TauCeti.W1p.gradient u⟫_ℝ
  have hΦ_cont : Continuous Φ :=
    (innerSL ℝ FLp).continuous.comp TauCeti.W1p.gradient.continuous
  have hΦ_eq : ∀ u : TauCeti.W1p volume U 2,
      Φ u = ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
        ∑ j : Fin n,
          (fderivMatrix (fderiv ℝ v x)).cofactor i j * TauCeti.W1p.gradient u x j := by
    intro u
    dsimp only [Φ]
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hF_memLp.coeFn_toLp] with x hx
    rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, F, mul_comm]
  have hclosed : IsClosed {u : TauCeti.W1p volume U 2 | Φ u = 0} :=
    isClosed_eq hΦ_cont continuous_const
  have htest : ∀ φ : 𝓓(U, ℝ),
      TauCeti.W1p.ofTestFunctionₗ volume U 2 φ ∈ {u : TauCeti.W1p volume U 2 | Φ u = 0} := by
    intro φ
    change Φ (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) = 0
    rw [hΦ_eq]
    have hgrad_ae :
        TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) =ᵐ[volume.restrict U]
          _root_.gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ) := by
      rw [TauCeti.W1p.gradient_ofTestFunctionₗ]
      exact TauCeti.gradientTestFunctionLp_apply_ae 2 φ
    have hcongr :
        ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
            ∑ j : Fin n,
              (fderivMatrix (fderiv ℝ v x)).cofactor i j *
                TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) x j =
          ∫ x in (U : Set (EuclideanSpace ℝ (Fin n))),
            ∑ j : Fin n,
              (fderivMatrix (fderiv ℝ v x)).cofactor i j *
                _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
                  (EuclideanSpace.single j 1) := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_ae] with x hx
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcoord :
          TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume U 2 φ) x j =
            _root_.lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
              (EuclideanSpace.single j 1) := by
        rw [hx]
        have hdiff : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x :=
          (φ.contDiff.differentiable (by simp)).differentiableAt
        rw [hdiff.lineDeriv_eq_fderiv, hdiff.hasGradientAt.hasFDerivAt.fderiv]
        rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_right]
        simp
      rw [hcoord]
    rw [hcongr]
    exact integral_cofactor_fderivMatrix_mul_lineDeriv_eq_zero_of_lipschitzOnWith hv φ i
  have hmem : (w : TauCeti.W1p volume U 2) ∈ {u : TauCeti.W1p volume U 2 | Φ u = 0} :=
    TauCeti.w1p0Submodule_subset_of_isClosed hclosed htest w.property
  rw [← hΦ_eq]
  exact hmem

end PaperLib.GeometricRigidity
