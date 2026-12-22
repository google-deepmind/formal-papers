/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.Analysis.Distribution.SchwartzSpace.FlatSubmodule
public import PaperLib.Analysis.Distribution.SchwartzSpace.TensorProduct

import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Distribution.SchwartzSpace.Slice

/-!
# Schwartz Structure Theorem for Hyperplane-Supported Tempered Distributions

This module establishes Laurent Schwartz's structure theorem characterizing tempered distributions
on `EuclideanSpace ℝ (Fin (d + 1))` annihilating all Schwartz functions flat on a coordinate
hyperplane `H_j = {x | x j = 0}` as unique finite sums of transverse Dirac derivatives tensored
with `d`-dimensional tempered distributions.

## Main declarations

* `SchwartzMap.hyperplaneRestrictCLM`, `SchwartzMap.hyperplaneRestrictCLM_apply`.
* `SchwartzMap.hyperplaneJetSliceCLM`, `SchwartzMap.hyperplaneJetSliceCLM_def`,
  `SchwartzMap.hyperplaneJetSliceCLM_apply`, `SchwartzMap.hyperplaneJetSliceCLM_succ`,
  `SchwartzMap.hyperplaneJetSliceCLM_completedCoordTensorCLE_tmul`.
* `SchwartzMap.taylorCutoff1D`, `SchwartzMap.iterate_lineDerivOp_taylorCutoff1D_zero`,
  `SchwartzMap.iteratedFDeriv_eq_zero_on_coordHyperplane_of_hyperplaneJetSliceCLM_eq_zero`.
* `TemperedDistribution.hyperplaneDiracDerivTensor`,
  `TemperedDistribution.hyperplaneDiracDerivTensor_def`,
  `TemperedDistribution.hyperplaneDiracDerivTensor_apply`,
  `TemperedDistribution.hyperplaneDiracDerivTensor_completedCoordTensorCLE_tmul`,
  `TemperedDistribution.hyperplaneDiracDerivTensor_mem_flatAnnihilator`,
  `TemperedDistribution.eq_zero_of_sum_hyperplaneDiracDerivTensor_eq_zero`,
  `TemperedDistribution.hyperplaneDiracDerivTensor_sum_eq_iff`.
* `TemperedDistribution.exists_apply_eq_zero_of_hyperplaneJetSliceCLM_eq_zero`,
  `TemperedDistribution.exists_eq_sum_hyperplaneDiracDerivTensor_of_mem_flatAnnihilator`,
  `TemperedDistribution.mem_flatAnnihilator_coordHyperplane_iff`,
  `TemperedDistribution.mem_flatAnnihilator_coordHyperplane_iff_finset`.
* `TemperedDistribution.hyperplaneDiracDerivTensor_ne_zero`,
  `TemperedDistribution.hyperplaneDiracDerivTensor_delta_zero_dimTwo_witness`,
  `TemperedDistribution.delta_single_notMem_flatAnnihilator_coordHyperplane`.
-/

public section

noncomputable section

open Filter LineDeriv LocallyConvex Metric Set TopologicalSpace Topology
open scoped BigOperators ContDiff Distributions NNReal SchwartzMap Topology

/-! ### Hyperplane jet slices and 1D Schwartz Taylor cutoffs -/

namespace SchwartzMap

section HyperplaneJetSlice

private def coordInsertCLE {d : ℕ} (j : Fin (d + 1)) :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (d + 1)) :=
  ({ toFun := fun p ↦ WithLp.toLp 2 (j.insertNth (p.1 0) (WithLp.ofLp p.2))
     invFun := fun x ↦
       (WithLp.toLp 2 fun _ : Fin 1 ↦ x j,
        WithLp.toLp 2 fun i : Fin d ↦ x (j.succAbove i))
     left_inv := fun ⟨u, v⟩ ↦ by
       ext i
       · simp [Fin.eq_zero i]
       · simp
     right_inv := fun x ↦ by ext i; refine j.succAboveCases (by simp) (fun k ↦ by simp) i
     map_add' := fun p q ↦ by ext i; refine j.succAboveCases (by simp) (fun k ↦ by simp) i
     map_smul' := fun c p ↦ by ext i; refine j.succAboveCases (by simp) (fun k ↦ by simp) i } :
    (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin (d + 1))).toContinuousLinearEquiv

private lemma coordInsertCLE_apply {d : ℕ} (j : Fin (d + 1))
    (u : EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin d)) :
    coordInsertCLE j (u, v) = WithLp.toLp 2 (j.insertNth (u 0) (WithLp.ofLp v)) := rfl

private lemma coordInsertCLE_single_zero {d : ℕ} (j : Fin (d + 1)) :
    coordInsertCLE j (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), 0) =
      EuclideanSpace.single j (1 : ℝ) := by
  ext i; refine j.succAboveCases ?_ (fun k ↦ ?_) i
  · simp [coordInsertCLE_apply]
  · simp [coordInsertCLE_apply, Fin.succAbove_ne]

/-- Continuous `ℂ`-linear restriction of a Schwartz function on `EuclideanSpace ℝ (Fin (d + 1))` to
the `j`-th coordinate hyperplane `H_j = {x | x j = 0}`, identified with
`EuclideanSpace ℝ (Fin d)`. -/
def hyperplaneRestrictCLM {d : ℕ} (j : Fin (d + 1)) :
    𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (sliceRightCLM ℂ (0 : EuclideanSpace ℝ (Fin 1))).comp
    (compCLMOfContinuousLinearEquiv ℂ (coordInsertCLE j))

/-- Pointwise evaluation of `SchwartzMap.hyperplaneRestrictCLM j`. -/
@[simp, grind =]
theorem hyperplaneRestrictCLM_apply {d : ℕ} (j : Fin (d + 1))
    (φ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (x' : EuclideanSpace ℝ (Fin d)) :
    hyperplaneRestrictCLM j φ x' =
      φ (WithLp.toLp 2 (j.insertNth (0 : ℝ) (WithLp.ofLp x'))) := by
  rw [hyperplaneRestrictCLM, ContinuousLinearMap.comp_apply, sliceRightCLM_apply,
    compCLMOfContinuousLinearEquiv_apply]
  rfl

/-- The `k`-th transverse jet slice along the `j`-th coordinate hyperplane `H_j = {x | x j = 0}`,
sending `φ ∈ 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)` to the `d`-dimensional Schwartz function
`x' ↦ (∂_{e_j}^[k] φ)(j.insertNth 0 x')`. -/
def hyperplaneJetSliceCLM {d : ℕ} (j : Fin (d + 1)) (k : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (hyperplaneRestrictCLM j).comp
    (LineDeriv.iteratedLineDerivOpCLM ℂ 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)
      (fun _ : Fin k ↦ EuclideanSpace.single j (1 : ℝ)))

/-- Definitional unfolding of `SchwartzMap.hyperplaneJetSliceCLM`. -/
theorem hyperplaneJetSliceCLM_def {d : ℕ} (j : Fin (d + 1)) (k : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    hyperplaneJetSliceCLM j k φ =
      hyperplaneRestrictCLM j (∂^{fun _ : Fin k ↦ EuclideanSpace.single j (1 : ℝ)} φ) := by rfl

/-- Pointwise evaluation of `SchwartzMap.hyperplaneJetSliceCLM j k`. -/
@[simp, grind =]
theorem hyperplaneJetSliceCLM_apply {d : ℕ} (j : Fin (d + 1)) (k : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (x' : EuclideanSpace ℝ (Fin d)) :
    hyperplaneJetSliceCLM j k φ x' =
      ((LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)))^[k] φ)
        (WithLp.toLp 2 (j.insertNth (0 : ℝ) (WithLp.ofLp x'))) := by
  rw [hyperplaneJetSliceCLM_def, hyperplaneRestrictCLM_apply,
    LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp]

/-- Successor recursion for `SchwartzMap.hyperplaneJetSliceCLM`. -/
theorem hyperplaneJetSliceCLM_succ {d : ℕ} (j : Fin (d + 1)) (k : ℕ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    hyperplaneJetSliceCLM j (k + 1) φ =
      hyperplaneJetSliceCLM j k (∂_{EuclideanSpace.single j (1 : ℝ)} φ) := by
  ext x'; rw [hyperplaneJetSliceCLM_apply, hyperplaneJetSliceCLM_apply, Function.iterate_succ_apply]

/-- Every transverse jet slice of a Schwartz function flat on `coordHyperplane (d + 1) j`
vanishes. -/
theorem hyperplaneJetSliceCLM_eq_zero_of_mem_flatSubmodule {d : ℕ} (j : Fin (d + 1)) (k : ℕ)
    {φ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)}
    (hφ : φ ∈ flatSubmodule ℂ (coordHyperplane (d + 1) j)) :
    hyperplaneJetSliceCLM j k φ = 0 := by
  ext x'
  rw [hyperplaneJetSliceCLM_apply, ← LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp,
    zero_apply]
  exact apply_eq_zero_of_mem_flatSubmodule
    (iteratedLineDerivOp_mem_flatSubmodule hφ (fun _ : Fin k ↦ EuclideanSpace.single j (1 : ℝ)))
    (by simp [mem_coordHyperplane_iff])

private lemma lineDerivOp_prodMul_left {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (v : D) (f : 𝓢(D, ℂ)) (g : 𝓢(E, ℂ)) :
    ∂_{(v, (0 : E))} (prodMul f g) = prodMul (∂_{v} f) g := by
  ext ⟨u, w⟩
  rw [lineDerivOp_apply_eq_fderiv, prodMul_apply, lineDerivOp_apply_eq_fderiv]
  have hcoe : (prodMul f g : D × E → ℂ) = (⇑f ∘ Prod.fst) * (⇑g ∘ Prod.snd) :=
    funext fun z ↦ prodMul_apply f g z
  have h1 := f.differentiableAt.hasFDerivAt.comp (u, w) (hasFDerivAt_fst (𝕜 := ℝ) (E := D) (F := E))
  have h2 := g.differentiableAt.hasFDerivAt.comp (u, w) (hasFDerivAt_snd (𝕜 := ℝ) (E := D) (F := E))
  rw [hcoe, (h1.mul h2).fderiv]; simp [mul_comm]

private lemma iterate_lineDerivOp_prodMul_left {D E : Type*} [NormedAddCommGroup D]
    [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : D) (k : ℕ) (f : 𝓢(D, ℂ)) (g : 𝓢(E, ℂ)) :
    (LineDeriv.lineDerivOp (v, (0 : E)))^[k] (prodMul f g) =
      prodMul ((LineDeriv.lineDerivOp v)^[k] f) g := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, lineDerivOp_prodMul_left, ih]

private lemma compCLM_coordInsertCLE_completedCoordTensorCLE_tmul {d : ℕ} (j : Fin (d + 1))
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    compCLMOfContinuousLinearEquiv ℂ (coordInsertCLE j)
        (completedCoordTensorCLE j (CompletedProjectiveTensor.tmul ℂ _ _ f g)) =
      prodMul f g := by
  ext ⟨u, v⟩
  rw [compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, completedCoordTensorCLE_tmul,
    prodMul_apply]
  congr 1
  · congr 1; ext i; simp [coordInsertCLE_apply, Fin.eq_zero i]
  · congr 1; ext i; simp [coordInsertCLE_apply]

/-- Evaluation of `SchwartzMap.hyperplaneJetSliceCLM j k` on a pure tensor
`completedCoordTensorCLE j (tmul f g)`. -/
theorem hyperplaneJetSliceCLM_completedCoordTensorCLE_tmul {d : ℕ} (j : Fin (d + 1)) (k : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    hyperplaneJetSliceCLM j k
        (completedCoordTensorCLE j (CompletedProjectiveTensor.tmul ℂ _ _ f g)) =
      (((LineDeriv.lineDerivOp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))^[k] f) 0) • g := by
  have hcomm : ∀ (m : ℕ) (φ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)),
      compCLMOfContinuousLinearEquiv ℂ (coordInsertCLE j)
          ((LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)))^[m] φ) =
        (LineDeriv.lineDerivOp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ),
            (0 : EuclideanSpace ℝ (Fin d))))^[m]
          (compCLMOfContinuousLinearEquiv ℂ (coordInsertCLE j) φ) := by
    intro m
    induction m with
    | zero => intro φ; rfl
    | succ m ih =>
      intro φ
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      have hstep := lineDerivOp_compCLMOfContinuousLinearEquiv (𝕜 := ℂ)
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : EuclideanSpace ℝ (Fin d)))
        (coordInsertCLE j) ((LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)))^[m] φ)
      rw [coordInsertCLE_single_zero j] at hstep
      exact hstep.symm
  change sliceRightCLM ℂ (0 : EuclideanSpace ℝ (Fin 1))
      (compCLMOfContinuousLinearEquiv ℂ (coordInsertCLE j)
        (∂^{fun _ : Fin k ↦ EuclideanSpace.single j (1 : ℝ)}
          (completedCoordTensorCLE j (CompletedProjectiveTensor.tmul ℂ _ _ f g)))) = _
  rw [LineDeriv.iteratedLineDerivOp_const_eq_iter_lineDerivOp, hcomm,
    compCLM_coordInsertCLE_completedCoordTensorCLE_tmul, iterate_lineDerivOp_prodMul_left]
  ext x'; simp [sliceRightCLM_apply, prodMul_apply]

end HyperplaneJetSlice

section TaylorCutoff1D

private def unitBump1D : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def unitCutoffTest1D : 𝓓((⊤ : Opens ℝ), ℝ) :=
  ⟨unitBump1D, unitBump1D.contDiff, unitBump1D.hasCompactSupport, fun _ _ ↦ trivial⟩

/-- Canonical `1`-dimensional Schwartz Taylor cutoff basis function on
`EuclideanSpace ℝ (Fin 1)`, given by `t ↦ (t 0)^k * (k!)⁻¹ * χ(t 0)` for a fixed smooth compactly
supported bump `χ` equal to `1` near `0`. -/
def taylorCutoff1D (k : ℕ) : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
  realToFin1CLE
    (TestFunction.toSchwartzMapCLM ℝ
      (TestFunction.postcompCLM Complex.ofRealCLM
        (TestFunction.taylorBasis (0 : ℝ) unitCutoffTest1D k)))

private lemma iteratedDeriv_ofReal_apply {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (m : ℕ)
    (t : ℝ) :
    iteratedDeriv m (fun s : ℝ ↦ (f s : ℂ)) t = Complex.ofReal (iteratedDeriv m f t) := by
  induction m generalizing f t with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd : deriv (fun s : ℝ ↦ (f s : ℂ)) = fun s : ℝ ↦ Complex.ofReal (deriv f s) :=
      funext fun s ↦ (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s
        (hf.differentiable (by simp) s).hasDerivAt).deriv
    rw [hd]
    exact ih ((contDiff_succ_iff_deriv (n := (⊤ : ℕ∞))).mp (by simpa using hf) |>.2.2) t

/-- Biorthogonality of `SchwartzMap.taylorCutoff1D` under iterated transverse differentiation at
the origin: `(∂_{e_0}^[m] (taylorCutoff1D k)) 0 = if m = k then 1 else 0`. -/
theorem iterate_lineDerivOp_taylorCutoff1D_zero (m k : ℕ) :
    ((LineDeriv.lineDerivOp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))^[m]
        (taylorCutoff1D k)) 0 =
      if m = k then 1 else 0 := by
  have h1 := TemperedDistribution.diracDeriv1D_apply m (taylorCutoff1D k)
  have h2 := TemperedDistribution.diracDeriv1D_apply_eq_iteratedDeriv m (taylorCutoff1D k)
  have hfun : (fun t : ℝ ↦ (taylorCutoff1D k) (EuclideanSpace.single (0 : Fin 1) t)) =
      fun t : ℝ ↦ ((TestFunction.taylorBasis (0 : ℝ) unitCutoffTest1D k : ℝ → ℝ) t : ℂ) := by
    ext t; simp [taylorCutoff1D]
  rw [hfun,
    iteratedDeriv_ofReal_apply (TestFunction.taylorBasis (0 : ℝ) unitCutoffTest1D k).contDiff,
    TestFunction.iteratedDeriv_taylorBasis_eq unitBump1D.eventuallyEq_one] at h2
  have heq : (-1 : ℂ) ^ m *
      ((LineDeriv.lineDerivOp (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))^[m]
        (taylorCutoff1D k)) 0 =
      (-1 : ℂ) ^ m * (if m = k then (1 : ℂ) else 0) := by
    rw [← h1, h2]; split_ifs <;> simp
  exact mul_left_cancel₀ (pow_ne_zero m (by norm_num)) heq

/-- Action of `SchwartzMap.hyperplaneJetSliceCLM j m` on a pure tensor with `taylorCutoff1D k`. -/
theorem hyperplaneJetSliceCLM_completedCoordTensorCLE_taylorCutoff1D {d : ℕ} (j : Fin (d + 1))
    (m k : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    hyperplaneJetSliceCLM j m
        (completedCoordTensorCLE j
          (CompletedProjectiveTensor.tmul ℂ _ _ (taylorCutoff1D k) g)) =
      if m = k then g else 0 := by
  rw [hyperplaneJetSliceCLM_completedCoordTensorCLE_tmul, iterate_lineDerivOp_taylorCutoff1D_zero]
  split_ifs <;> simp

end TaylorCutoff1D

section TransverseJetVanishing

private lemma lineDerivOp_iteratedLineDerivOp_comm {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : V) {p : ℕ} (u : Fin p → V) (ψ : 𝓢(V, F)) :
    ∂_{v} (∂^{u} ψ) = ∂^{u} (∂_{v} ψ) := by
  induction p generalizing ψ with
  | zero => simp
  | succ p ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left, LineDeriv.iteratedLineDerivOp_succ_left,
      lineDerivOp_comm, ih]

/-- If all transverse derivatives `(∂_{e_j})^[r] φ` of order `r ≤ N` vanish on the coordinate
hyperplane `coordHyperplane (d + 1) j`, then all total iterated Fréchet derivatives
`iteratedFDeriv ℝ m φ` of order `m ≤ N` vanish on `coordHyperplane (d + 1) j`. -/
theorem iteratedFDeriv_eq_zero_on_coordHyperplane_of_hyperplaneJetSliceCLM_eq_zero
    {d N : ℕ} {j : Fin (d + 1)} {φ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)}
    (hφ : ∀ r ≤ N, hyperplaneJetSliceCLM j r φ = 0) :
    ∀ m ≤ N, ∀ y ∈ coordHyperplane (d + 1) j,
      iteratedFDeriv ℝ m (φ : EuclideanSpace ℝ (Fin (d + 1)) → ℂ) y = 0 := by
  have htrans : ∀ r ≤ N, ∀ y ∈ coordHyperplane (d + 1) j,
      ((LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)))^[r] φ) y = 0 := by
    intro r hr y hy
    let x' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i : Fin d ↦ y (j.succAbove i)
    have hy_eq : WithLp.toLp 2 (j.insertNth (0 : ℝ) (WithLp.ofLp x')) = y := by
      ext i
      refine j.succAboveCases (by simp [mem_coordHyperplane_iff.mp hy]) (fun _ ↦ by simp [x']) i
    have h0 := congrArg (fun ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) ↦ ψ x') (hφ r hr)
    rwa [hyperplaneJetSliceCLM_apply, hy_eq, zero_apply] at h0
  suffices hgen : ∀ p q : ℕ, p + q ≤ N → ∀ y ∈ coordHyperplane (d + 1) j,
      iteratedFDeriv ℝ p ⇑((LineDeriv.lineDerivOp (EuclideanSpace.single j (1 : ℝ)))^[q] φ) y =
        0 by
    intro m hm y hy; simpa using hgen m 0 (by omega) y hy
  intro p
  induction p with
  | zero =>
    intro q hq y hy; ext v
    rw [iteratedFDeriv_zero_apply, zero_apply]
    exact htrans q (by omega) y hy
  | succ p ih =>
    intro q hpq y hy
    set e : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single j (1 : ℝ)
    set ψ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) := (LineDeriv.lineDerivOp e)^[q] φ
    ext v; rw [iteratedFDeriv_succ_apply_left, zero_apply]
    set w : EuclideanSpace ℝ (Fin (d + 1)) := v 0 - (v 0 j) • e
    have hv0 : v 0 = (v 0 j) • e + w := by simp [w]
    have hnorm_part : fderiv ℝ (iteratedFDeriv ℝ p ⇑ψ) y e (Fin.tail v) = 0 := by
      have hcons : fderiv ℝ (iteratedFDeriv ℝ p ⇑ψ) y e (Fin.tail v) =
          iteratedFDeriv ℝ (p + 1) ⇑ψ y (Fin.cons e (Fin.tail v)) := by
        rw [iteratedFDeriv_succ_apply_left]; simp
      rw [hcons, ← iteratedLineDerivOp_eq_iteratedFDeriv, LineDeriv.iteratedLineDerivOp_succ_left,
        Fin.cons_zero, Fin.tail_cons, lineDerivOp_iteratedLineDerivOp_comm,
        iteratedLineDerivOp_eq_iteratedFDeriv]
      have hψ' : ∂_{e} ψ = (LineDeriv.lineDerivOp e)^[q + 1] φ :=
        (Function.iterate_succ_apply' (LineDeriv.lineDerivOp e) q φ).symm
      rw [hψ', ih (q + 1) (by omega) y hy]; rfl
    have htan_part : fderiv ℝ (iteratedFDeriv ℝ p ⇑ψ) y w = 0 := by
      have hline : ∀ t : ℝ, y + t • w ∈ coordHyperplane (d + 1) j := fun t ↦ by
        have hyj : y j = 0 := hy; simp [mem_coordHyperplane_iff, w, e, hyj]
      have hconst : (fun t : ℝ ↦ iteratedFDeriv ℝ p ⇑ψ (y + t • w)) = fun _ ↦ 0 :=
        funext fun t ↦ ih q (by omega) (y + t • w) (hline t)
      have hcurve : HasDerivAt (fun t : ℝ ↦ y + t • w) w 0 := by
        have h := ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add y; rwa [one_smul] at h
      have hdiff : HasFDerivAt (iteratedFDeriv ℝ p ⇑ψ)
          (fderiv ℝ (iteratedFDeriv ℝ p ⇑ψ) y) (y + (0 : ℝ) • w) := by
        rw [zero_smul, add_zero]
        exact ((ψ.smooth ⊤).differentiable_iteratedFDeriv
          (mod_cast ENat.natCast_lt_top p) y).hasFDerivAt
      have hd : deriv (fun t : ℝ ↦ iteratedFDeriv ℝ p ⇑ψ (y + t • w)) 0 =
          fderiv ℝ (iteratedFDeriv ℝ p ⇑ψ) y w := (hdiff.comp_hasDerivAt 0 hcurve).deriv
      rw [hconst, deriv_const] at hd; exact hd.symm
    rw [hv0, map_add, map_smul, htan_part, add_zero, smul_apply, hnorm_part, smul_zero]

end TransverseJetVanishing

end SchwartzMap

/-! ### Hyperplane Dirac-derivative tensor terms and linear independence -/

namespace TemperedDistribution

section HyperplaneDiracDerivTensor

/-- Biorthogonality pairing between `TemperedDistribution.diracDeriv1D` and
`SchwartzMap.taylorCutoff1D`. -/
theorem diracDeriv1D_taylorCutoff1D (m k : ℕ) :
    diracDeriv1D m (SchwartzMap.taylorCutoff1D k) = if m = k then (-1 : ℂ) ^ m else 0 := by
  rw [diracDeriv1D_apply, SchwartzMap.iterate_lineDerivOp_taylorCutoff1D_zero]; split_ifs <;> simp

/-- Hyperplane Dirac-derivative tensor term `δ_0^{(k)}(x_j) ⊗ T(x')` as a tempered distribution on
`EuclideanSpace ℝ (Fin (d + 1))`. -/
def hyperplaneDiracDerivTensor {d : ℕ} (j : Fin (d + 1)) (k : ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓢'(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
  coordSliceTensor j (diracDeriv1D k) T

/-- Definitional unfolding of `TemperedDistribution.hyperplaneDiracDerivTensor`. -/
theorem hyperplaneDiracDerivTensor_def {d : ℕ} (j : Fin (d + 1)) (k : ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    hyperplaneDiracDerivTensor j k T = coordSliceTensor j (diracDeriv1D k) T := by rfl

/-- Evaluation of `TemperedDistribution.hyperplaneDiracDerivTensor j k T` on a pure tensor
`completedCoordTensorCLE j (tmul f g)`. -/
theorem hyperplaneDiracDerivTensor_completedCoordTensorCLE_tmul {d : ℕ} (j : Fin (d + 1))
    (k : ℕ) (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ))
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    hyperplaneDiracDerivTensor j k T
        (SchwartzMap.completedCoordTensorCLE j (CompletedProjectiveTensor.tmul ℂ _ _ f g)) =
      diracDeriv1D k f * T g :=
  coordSliceTensor_completedCoordTensorCLE_tmul j (diracDeriv1D k) T f g

/-- **Explicit slice evaluation formula** for `TemperedDistribution.hyperplaneDiracDerivTensor`:
for every Schwartz function `φ ∈ 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)`,
`(hyperplaneDiracDerivTensor j k T) φ = (-1)^k * T (hyperplaneJetSliceCLM j k φ)`. -/
@[simp, grind =]
theorem hyperplaneDiracDerivTensor_apply {d : ℕ} (j : Fin (d + 1)) (k : ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) (φ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    hyperplaneDiracDerivTensor j k T φ =
      (-1 : ℂ) ^ k * T (SchwartzMap.hyperplaneJetSliceCLM j k φ) := by
  let L₁ : CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)
      𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ :=
    { toLinearMap := (hyperplaneDiracDerivTensor j k T).toLinearMap.comp
        (SchwartzMap.completedCoordTensorCLE j).toLinearMap
      cont := (hyperplaneDiracDerivTensor j k T).continuous.comp
        (SchwartzMap.completedCoordTensorCLE j).continuous }
  let L₂ : CompletedProjectiveTensor ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)
      𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] ℂ :=
    (-1 : ℂ) ^ k •
      { toLinearMap := (T.toLinearMap.comp (SchwartzMap.hyperplaneJetSliceCLM j k).toLinearMap).comp
          (SchwartzMap.completedCoordTensorCLE j).toLinearMap
        cont := T.continuous.comp ((SchwartzMap.hyperplaneJetSliceCLM j k).continuous.comp
          (SchwartzMap.completedCoordTensorCLE j).continuous) }
  have hEq : L₁ = L₂ := CompletedProjectiveTensor.continuousLinearMap_ext fun f g ↦ by
    change hyperplaneDiracDerivTensor j k T
        (SchwartzMap.completedCoordTensorCLE j (CompletedProjectiveTensor.tmul ℂ _ _ f g)) =
      (-1 : ℂ) ^ k * T (SchwartzMap.hyperplaneJetSliceCLM j k
        (SchwartzMap.completedCoordTensorCLE j (CompletedProjectiveTensor.tmul ℂ _ _ f g)))
    rw [hyperplaneDiracDerivTensor_completedCoordTensorCLE_tmul, diracDeriv1D_apply,
      SchwartzMap.hyperplaneJetSliceCLM_completedCoordTensorCLE_tmul, map_smul, smul_eq_mul]
    ring
  have hφ : hyperplaneDiracDerivTensor j k T
      (SchwartzMap.completedCoordTensorCLE j ((SchwartzMap.completedCoordTensorCLE j).symm φ)) =
      (-1 : ℂ) ^ k * T (SchwartzMap.hyperplaneJetSliceCLM j k
        (SchwartzMap.completedCoordTensorCLE j ((SchwartzMap.completedCoordTensorCLE j).symm φ))) :=
    DFunLike.congr_fun hEq ((SchwartzMap.completedCoordTensorCLE j).symm φ)
  rwa [ContinuousLinearEquiv.apply_symm_apply] at hφ

@[simp]
theorem hyperplaneDiracDerivTensor_zero_right {d : ℕ} (j : Fin (d + 1)) (k : ℕ) :
    hyperplaneDiracDerivTensor j k (0 : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) = 0 := by ext φ; simp

/-- Additivity of `TemperedDistribution.hyperplaneDiracDerivTensor` in the slice distribution. -/
theorem hyperplaneDiracDerivTensor_add {d : ℕ} (j : Fin (d + 1)) (k : ℕ)
    (T U : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    hyperplaneDiracDerivTensor j k (T + U) =
      hyperplaneDiracDerivTensor j k T + hyperplaneDiracDerivTensor j k U := by
  ext φ; simp [mul_add]

/-- Negation law for `TemperedDistribution.hyperplaneDiracDerivTensor` in the slice distribution. -/
theorem hyperplaneDiracDerivTensor_neg {d : ℕ} (j : Fin (d + 1)) (k : ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    hyperplaneDiracDerivTensor j k (-T) = -hyperplaneDiracDerivTensor j k T := by ext φ; simp

/-- Subtraction law for `TemperedDistribution.hyperplaneDiracDerivTensor` in the slice
distribution. -/
theorem hyperplaneDiracDerivTensor_sub {d : ℕ} (j : Fin (d + 1)) (k : ℕ)
    (T U : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    hyperplaneDiracDerivTensor j k (T - U) =
      hyperplaneDiracDerivTensor j k T - hyperplaneDiracDerivTensor j k U := by
  ext φ; simp [mul_sub]

/-- Complex scalar homogeneity of `TemperedDistribution.hyperplaneDiracDerivTensor`. -/
theorem hyperplaneDiracDerivTensor_smul {d : ℕ} (j : Fin (d + 1)) (k : ℕ) (c : ℂ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    hyperplaneDiracDerivTensor j k (c • T) = c • hyperplaneDiracDerivTensor j k T := by
  ext φ; simp [mul_left_comm]

/-- Every hyperplane Dirac-derivative tensor `hyperplaneDiracDerivTensor j k T` annihilates all
Schwartz functions flat on `coordHyperplane (d + 1) j`. -/
theorem hyperplaneDiracDerivTensor_mem_flatAnnihilator {d : ℕ} (j : Fin (d + 1)) (k : ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)) :
    hyperplaneDiracDerivTensor j k T ∈
      flatAnnihilator (SchwartzMap.coordHyperplane (d + 1) j) := fun φ hφ ↦ by
  rw [hyperplaneDiracDerivTensor_apply,
    SchwartzMap.hyperplaneJetSliceCLM_eq_zero_of_mem_flatSubmodule j k hφ, map_zero, mul_zero]

private lemma sum_temperedDistribution_apply {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → 𝓢'(E, ℂ)) (φ : 𝓢(E, ℂ)) :
    (∑ i ∈ s, f i) φ = ∑ i ∈ s, f i φ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- **Coefficient extraction / linear independence** for hyperplane Dirac-derivative tensors: if a
finite sum `∑ k ∈ s, hyperplaneDiracDerivTensor j k (T k)` vanishes, then `T k = 0` for all
`k ∈ s`. -/
theorem eq_zero_of_sum_hyperplaneDiracDerivTensor_eq_zero {d : ℕ} {j : Fin (d + 1)}
    {s : Finset ℕ} {T : ℕ → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)}
    (h : ∑ k ∈ s, hyperplaneDiracDerivTensor j k (T k) = 0) {m : ℕ} (hm : m ∈ s) :
    T m = 0 := by
  ext ψ
  let φ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
    SchwartzMap.completedCoordTensorCLE j
      (CompletedProjectiveTensor.tmul ℂ _ _ (SchwartzMap.taylorCutoff1D m) ψ)
  have h0 : (∑ k ∈ s, hyperplaneDiracDerivTensor j k (T k)) φ = 0 := by rw [h]; rfl
  rw [sum_temperedDistribution_apply] at h0
  have hsum : ∑ k ∈ s, hyperplaneDiracDerivTensor j k (T k) φ = (-1 : ℂ) ^ m * T m ψ := by
    calc ∑ k ∈ s, hyperplaneDiracDerivTensor j k (T k) φ
        = ∑ k ∈ s, if k = m then (-1 : ℂ) ^ k * T k ψ else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hyperplaneDiracDerivTensor_completedCoordTensorCLE_tmul, diracDeriv1D_taylorCutoff1D]
          split_ifs <;> simp
      _ = (-1 : ℂ) ^ m * T m ψ := by simp [hm]
  rw [hsum] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero m (by norm_num))

/-- Uniqueness of coefficients in finite sums of hyperplane Dirac-derivative tensors. -/
theorem hyperplaneDiracDerivTensor_sum_eq_iff {d : ℕ} {j : Fin (d + 1)} {s : Finset ℕ}
    {T U : ℕ → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} :
    (∑ k ∈ s, hyperplaneDiracDerivTensor j k (T k) =
        ∑ k ∈ s, hyperplaneDiracDerivTensor j k (U k)) ↔
      ∀ k ∈ s, T k = U k := by
  refine ⟨fun heq k hk ↦ sub_eq_zero.mp (eq_zero_of_sum_hyperplaneDiracDerivTensor_eq_zero
      (j := j) (T := fun i ↦ T i - U i) ?_ hk),
    fun h ↦ Finset.sum_congr rfl fun k hk ↦ by rw [h k hk]⟩
  simp_rw [hyperplaneDiracDerivTensor_sub, Finset.sum_sub_distrib, heq, sub_self]

end HyperplaneDiracDerivTensor

/-! ### Transverse jet vanishing and hyperplane-support structure theorem -/

section StructureTheorem

private lemma norm_iteratedFDeriv_mul_le_of_segment_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : 𝓢(E, ℂ)} {y : E} {N : ℕ} (hy : ∀ r ≤ N, iteratedFDeriv ℝ r ⇑φ y = 0)
    {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C) {x : E} :
    ∀ (s m : ℕ), m + s ≤ N + 1 →
      (∀ z ∈ segment ℝ y x, a * ‖iteratedFDeriv ℝ (m + s) ⇑φ z‖ ≤ C) →
      ∀ z ∈ segment ℝ y x, a * ‖iteratedFDeriv ℝ m ⇑φ z‖ ≤ C * ‖z - y‖ ^ s := by
  intro s
  induction s with
  | zero => intro m _ hbound z hz; simpa using hbound z hz
  | succ s ih =>
    intro m hms hbound z hz
    have hstep : ∀ w ∈ segment ℝ y x, a * ‖iteratedFDeriv ℝ (m + 1) ⇑φ w‖ ≤ C * ‖w - y‖ ^ s :=
      ih (m + 1) (by omega) fun w hw ↦ by
        rw [show m + 1 + s = m + (s + 1) by omega]; exact hbound w hw
    by_cases ha0 : a = 0
    · simp only [ha0, zero_mul]; exact mul_nonneg hC (pow_nonneg (norm_nonneg _) _)
    have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hseg_sub : segment ℝ y z ⊆ segment ℝ y x :=
      (convex_segment y x).segment_subset (left_mem_segment ℝ y x) hz
    have hseg_norm : ∀ w ∈ segment ℝ y z, ‖w - y‖ ≤ ‖z - y‖ := by
      rintro w ⟨u, v, hu, hv, huv, rfl⟩
      have heq : u • y + v • z - y = v • (z - y) := by
        calc u • y + v • z - y = u • y + v • z - (u + v) • y := by rw [huv, one_smul]
          _ = v • (z - y) := by module
      rw [heq, norm_smul, Real.norm_of_nonneg hv]
      exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    have hmvt := (convex_segment y z).norm_image_sub_le_of_norm_fderiv_le
      (f := iteratedFDeriv ℝ m ⇑φ) (C := (C / a) * ‖z - y‖ ^ s)
      (fun w _ ↦ (φ.smooth ⊤).differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top m) w)
      (fun w hw ↦ by
        rw [norm_fderiv_iteratedFDeriv, div_mul_eq_mul_div, le_div_iff₀' hapos]
        exact (hstep w (hseg_sub hw)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hseg_norm w hw) s) hC))
      (left_mem_segment ℝ y z) (right_mem_segment ℝ y z)
    rw [hy m (by omega), sub_zero] at hmvt
    calc a * ‖iteratedFDeriv ℝ m ⇑φ z‖
        ≤ a * ((C / a) * ‖z - y‖ ^ s * ‖z - y‖) := mul_le_mul_of_nonneg_left hmvt ha
      _ = C * ‖z - y‖ ^ (s + 1) := by field_simp [ha0]; ring

private def transverseCutoff {d : ℕ} (j : Fin (d + 1)) (b : ContDiffBump (0 : ℝ)) (ε : ℝ) :
    EuclideanSpace ℝ (Fin (d + 1)) → ℂ :=
  fun x ↦ ((b (ε⁻¹ * x j) : ℝ) : ℂ)

private lemma hasTemperateGrowth_transverseCutoff {d : ℕ} (j : Fin (d + 1))
    (b : ContDiffBump (0 : ℝ)) (ε : ℝ) :
    (transverseCutoff j b ε).HasTemperateGrowth :=
  Complex.hasTemperateGrowth_ofReal.comp
    ((b.hasCompactSupport.hasTemperateGrowth b.contDiff).comp
      (ε⁻¹ • EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ).hasTemperateGrowth)

private lemma exists_seminorm_transverse_cutoff_le {d N : ℕ} {j : Fin (d + 1)}
    {φ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)}
    (hφ : ∀ r ≤ N, SchwartzMap.hyperplaneJetSliceCLM j r φ = 0)
    (b : ContDiffBump (0 : ℝ)) (hbR : b.rOut = 1) (k n : ℕ) (hn : n ≤ N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      SchwartzMap.seminorm ℂ k n (SchwartzMap.smulLeftCLM ℂ (transverseCutoff j b ε) φ) ≤
        D * ε := by
  have hflat :=
    SchwartzMap.iteratedFDeriv_eq_zero_on_coordHyperplane_of_hyperplaneJetSliceCLM_eq_zero hφ
  have hb_bound : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖iteratedFDeriv ℝ i b t‖ ≤ B := fun i ↦ by
    obtain ⟨B, hB⟩ := ((b.contDiff (n := ⊤)).continuous_iteratedFDeriv
      (mod_cast le_top)).norm.bddAbove_range_of_hasCompactSupport
      ((b.hasCompactSupport.iteratedFDeriv i).comp_left norm_zero)
    exact ⟨max 0 B, le_max_left _ _, fun t ↦ (hB (mem_range_self t)).trans (le_max_right _ _)⟩
  choose B hB_nonneg hB using hb_bound
  let M : ℝ := ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) * SchwartzMap.seminorm ℂ l (N + 1) φ
  have hM : 0 ≤ M := Finset.sum_nonneg fun l _ ↦ mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
  let D : ℝ := (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i) * M
  have hD : 0 ≤ D := mul_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB_nonneg i)) hM
  refine ⟨D, hD, fun {ε} hε hε1 ↦ ?_⟩
  let L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] ℝ := ε⁻¹ • EuclideanSpace.proj j
  have hL_norm : ‖L‖ ≤ ε⁻¹ :=
    ContinuousLinearMap.opNorm_le_bound L (inv_nonneg.mpr hε.le) fun x ↦ by
      change |ε⁻¹ * x j| ≤ ε⁻¹ * ‖x‖
      rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j)
        (inv_nonneg.mpr hε.le)
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (mul_nonneg hD hε.le) fun x ↦ ?_
  have hcoe : ⇑(SchwartzMap.smulLeftCLM ℂ (transverseCutoff j b ε) φ) =
      fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ (b (L z)) • φ z := funext fun z ↦ by
    rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_transverseCutoff j b ε),
      Complex.real_smul]; rfl
  rw [hcoe]
  by_cases hxj : |x j| ≤ ε
  · let e : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single j (1 : ℝ)
    let y : EuclideanSpace ℝ (Fin (d + 1)) := x - (x j) • e
    have hy_mem : y ∈ SchwartzMap.coordHyperplane (d + 1) j := by
      simp [SchwartzMap.mem_coordHyperplane_iff, y, e]
    have hxy : ‖x - y‖ = |x j| := by
      have he : ‖e‖ = 1 := by simp [e]
      rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, he, mul_one]
    have hseg_M : ∀ z ∈ segment ℝ y x, ‖x‖ ^ k * ‖iteratedFDeriv ℝ (N + 1) ⇑φ z‖ ≤ M := by
      rintro z ⟨u, v, hu, hv, huv, rfl⟩
      have hxz : ‖x - (u • y + v • x)‖ ≤ 1 := by
        have hdiff : x - (u • y + v • x) = u • (x - y) := by
          calc x - (u • y + v • x) = (u + v) • x - (u • y + v • x) := by rw [huv, one_smul]
            _ = u • (x - y) := by module
        rw [hdiff, norm_smul, Real.norm_of_nonneg hu, hxy]
        exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith)).trans (hxj.trans hε1)
      have hx_le : ‖x‖ ≤ ‖u • y + v • x‖ + 1 := by
        calc ‖x‖ = ‖(u • y + v • x) + (x - (u • y + v • x))‖ := by abel_nf
          _ ≤ ‖u • y + v • x‖ + ‖x - (u • y + v • x)‖ := norm_add_le _ _
          _ ≤ ‖u • y + v • x‖ + 1 := by linarith
      calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ (N + 1) ⇑φ (u • y + v • x)‖
          ≤ (‖u • y + v • x‖ + 1) ^ k * ‖iteratedFDeriv ℝ (N + 1) ⇑φ (u • y + v • x)‖ := by gcongr
        _ = ∑ l ∈ Finset.range (k + 1), (k.choose l : ℝ) *
              (‖u • y + v • x‖ ^ l * ‖iteratedFDeriv ℝ (N + 1) ⇑φ (u • y + v • x)‖) := by
            rw [add_pow, Finset.sum_mul]
            exact Finset.sum_congr rfl fun l _ ↦ by simp only [one_pow, mul_one]; ring
        _ ≤ M := Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left (φ.le_seminorm ℂ l (N + 1) _) (Nat.cast_nonneg _)
    have hleib := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (𝕜' := ℝ) (n := n)
      (b.contDiff.comp L.contDiff) (φ.smooth ⊤) x (mod_cast le_top)
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun z ↦ b (L z) • φ z) x‖
        ≤ ‖x‖ ^ k * ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (b ∘ L) x‖ *
              ‖iteratedFDeriv ℝ (n - i) ⇑φ x‖ :=
          mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg _) _)
      _ = ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (b ∘ L) x‖ *
              (‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) ⇑φ x‖) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ i ∈ Finset.range (n + 1),
            (n.choose i : ℝ) * (B i * (ε⁻¹) ^ i) * (M * ε ^ (i + 1)) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hin : i ≤ n := Finset.mem_range_succ_iff.mp hi
          have hbi : ‖iteratedFDeriv ℝ i (b ∘ L) x‖ ≤ B i * (ε⁻¹) ^ i :=
            (L.norm_iteratedFDeriv_comp_right_le b.contDiff x (i := i)
              (WithTop.coe_le_coe.2 le_top)).trans
              (mul_le_mul (hB i (L x)) (pow_le_pow_left₀ (norm_nonneg _) hL_norm i)
                (pow_nonneg (norm_nonneg _) _) (hB_nonneg i))
          have hφi : ‖x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) ⇑φ x‖ ≤ M * ε ^ (i + 1) := by
            have hjet := norm_iteratedFDeriv_mul_le_of_segment_bound
              (fun r hr ↦ hflat r hr y hy_mem) (pow_nonneg (norm_nonneg x) k) hM
              (N + 1 - (n - i)) (n - i) (by omega)
              (by rw [show n - i + (N + 1 - (n - i)) = N + 1 by omega]; exact hseg_M)
              x (right_mem_segment ℝ y x)
            rw [hxy] at hjet
            exact hjet.trans (mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (abs_nonneg _) hxj _).trans
                (pow_le_pow_of_le_one hε.le hε1 (by omega))) hM)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hbi (Nat.cast_nonneg _)) hφi
            (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hB_nonneg i) (by positivity)))
      _ = D * ε := by
          have hterm : ∀ i ∈ Finset.range (n + 1),
              (n.choose i : ℝ) * (B i * (ε⁻¹) ^ i) * (M * ε ^ (i + 1)) =
                (n.choose i : ℝ) * B i * (M * ε) := fun i _ ↦ by
            have hεne : ε ≠ 0 := hε.ne'; rw [inv_pow, pow_succ ε i]; field_simp [hεne]
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]; simp only [D]; ring
  · have hopen : IsOpen {z : EuclideanSpace ℝ (Fin (d + 1)) | ε < |z j|} :=
      isOpen_lt continuous_const (continuous_abs.comp (EuclideanSpace.proj j).continuous)
    have hev : (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ b (L z) • φ z) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds (lt_of_not_ge hxj)] with z hz
      have hdist : b.rOut ≤ dist (L z) 0 := by
        rw [hbR, dist_zero_right, Real.norm_eq_abs]; change 1 ≤ |ε⁻¹ * z j|
        rw [abs_mul, abs_of_pos (inv_pos.mpr hε)]; exact (le_inv_mul_iff₀ hε).mpr (by linarith [hz])
      simp [b.zero_of_le_dist hdist]
    rw [show iteratedFDeriv ℝ n (fun z ↦ b (L z) • φ z) x = 0 by
      simpa using (hev.iteratedFDeriv ℝ n).eq_of_nhds, norm_zero, mul_zero]
    exact mul_nonneg hD hε.le

/-- **Transverse jet-vanishing theorem**: every tempered distribution `T` annihilating all
Schwartz functions flat on `coordHyperplane (d + 1) j` has a finite transverse order `N` such that
`T φ = 0` whenever `hyperplaneJetSliceCLM j k φ = 0` for all `k ≤ N`. -/
theorem exists_apply_eq_zero_of_hyperplaneJetSliceCLM_eq_zero {d : ℕ} {j : Fin (d + 1)}
    {T : 𝓢'(EuclideanSpace ℝ (Fin (d + 1)), ℂ)}
    (hT : T ∈ flatAnnihilator (SchwartzMap.coordHyperplane (d + 1) j)) :
    ∃ N : ℕ, ∀ φ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ),
      (∀ k ≤ N, SchwartzMap.hyperplaneJetSliceCLM j k φ = 0) → T φ = 0 := by
  obtain ⟨s, C, -, hs⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin (d + 1))) ℂ)
    ((normSeminorm ℂ ℂ).comp T.toLinearMap) (continuous_norm.comp T.continuous)
  let N : ℕ := s.sup Prod.snd
  refine ⟨N, fun φ hφ ↦ ?_⟩
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hb_bound : ∀ p : ℕ × ℕ, ∃ D : ℝ, 0 ≤ D ∧
      (p.2 ≤ N → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
        SchwartzMap.seminorm ℂ p.1 p.2
          (SchwartzMap.smulLeftCLM ℂ (transverseCutoff j b ε) φ) ≤ D * ε) := fun p ↦ by
    by_cases hp : p.2 ≤ N
    · obtain ⟨D, hD, hle⟩ := exists_seminorm_transverse_cutoff_le hφ b rfl p.1 p.2 hp
      exact ⟨D, hD, fun _ ↦ hle⟩
    · exact ⟨0, le_rfl, fun h ↦ absurd h hp⟩
  choose D hD_nonneg hD using hb_bound
  let Dtot : ℝ := ∑ p ∈ s, D p
  have hDtot : 0 ≤ Dtot := Finset.sum_nonneg fun p _ ↦ hD_nonneg p
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun δ hδ ↦ ?_)
  rw [zero_add]
  let ε : ℝ := min 1 (δ / ((C : ℝ) * Dtot + 1))
  have hdenom : 0 < (C : ℝ) * Dtot + 1 := by positivity
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ hdenom)
  let ψ : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (transverseCutoff j b ε) φ
  have hdiff_flat :
      φ - ψ ∈ SchwartzMap.flatSubmodule ℂ (SchwartzMap.coordHyperplane (d + 1) j) := by
    refine SchwartzMap.mem_flatSubmodule_of_eq_zero_on_open_superset
      (U := {x : EuclideanSpace ℝ (Fin (d + 1)) | |x j| < ε / 2})
      (isOpen_lt (continuous_abs.comp (EuclideanSpace.proj j).continuous) continuous_const)
      (fun x hx ↦ by have hxj : x j = 0 := hx; simp only [mem_ofPred_eq, hxj, abs_zero]; linarith)
      fun x hx ↦ ?_
    have hb1 : b (ε⁻¹ * x j) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_mul,
        abs_of_pos (inv_pos.mpr hε_pos)]
      change ε⁻¹ * |x j| ≤ 1 / 2
      rw [inv_mul_le_iff₀ hε_pos]; have hx' : |x j| < ε / 2 := hx; linarith)
    simp [ψ, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_transverseCutoff j b ε),
      transverseCutoff, hb1]
  have hT_eq : T φ = T ψ := sub_eq_zero.mp (by rw [← map_sub]; exact hT (φ - ψ) hdiff_flat)
  have hsup : (s.sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin (d + 1))) ℂ)) ψ ≤
      Dtot * ε :=
    Seminorm.finset_sup_apply_le (mul_nonneg hDtot hε_pos.le) fun p hp ↦
      (hD p (Finset.le_sup (f := Prod.snd) hp) hε_pos (min_le_left _ _)).trans
        (mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun q _ ↦ hD_nonneg q) hp) hε_pos.le)
  have hbound : ‖T ψ‖ ≤ (C : ℝ) * (Dtot * ε) :=
    (hs ψ).trans (mul_le_mul_of_nonneg_left hsup C.coe_nonneg)
  rw [hT_eq]
  calc ‖T ψ‖ ≤ ((C : ℝ) * Dtot) * ε := by linarith
    _ ≤ ((C : ℝ) * Dtot + 1) * ε := by nlinarith
    _ ≤ ((C : ℝ) * Dtot + 1) * (δ / ((C : ℝ) * Dtot + 1)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hdenom.le
    _ = δ := mul_div_cancel₀ δ hdenom.ne'

private def tmulSliceCoeff {d : ℕ} (j : Fin (d + 1)) (k : ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) :
    𝓢'(EuclideanSpace ℝ (Fin d), ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) _ ℂ
    ((-1 : ℂ) ^ k •
      { toLinearMap :=
          (T.toLinearMap.comp (SchwartzMap.completedCoordTensorCLE j).toLinearMap).comp
            (CompletedProjectiveTensor.tmul ℂ 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)
              𝓢(EuclideanSpace ℝ (Fin d), ℂ) (SchwartzMap.taylorCutoff1D k))
        cont := T.continuous.comp
          ((SchwartzMap.completedCoordTensorCLE j).continuous.comp
            ((UniformSpace.Completion.continuous_coe _).comp
              (ProjectiveTensor.continuous_tmul_right (SchwartzMap.taylorCutoff1D k)))) })

private lemma tmulSliceCoeff_apply {d : ℕ} (j : Fin (d + 1)) (k : ℕ)
    (T : 𝓢'(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    tmulSliceCoeff j k T ψ =
      (-1 : ℂ) ^ k * T (SchwartzMap.completedCoordTensorCLE j
        (CompletedProjectiveTensor.tmul ℂ _ _ (SchwartzMap.taylorCutoff1D k) ψ)) := rfl

/-- **Laurent Schwartz's hyperplane-support structure theorem (forward direction)**: every tempered
distribution `T ∈ flatAnnihilator (coordHyperplane (d + 1) j)` decomposes as a finite sum
`∑ k : Fin (N + 1), hyperplaneDiracDerivTensor j k.1 (T_coeff k)`. -/
theorem exists_eq_sum_hyperplaneDiracDerivTensor_of_mem_flatAnnihilator {d : ℕ} {j : Fin (d + 1)}
    {T : 𝓢'(EuclideanSpace ℝ (Fin (d + 1)), ℂ)}
    (hT : T ∈ flatAnnihilator (SchwartzMap.coordHyperplane (d + 1) j)) :
    ∃ (N : ℕ) (T_coeff : Fin (N + 1) → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
      T = ∑ k : Fin (N + 1), hyperplaneDiracDerivTensor j k.val (T_coeff k) := by
  obtain ⟨N, hN⟩ := exists_apply_eq_zero_of_hyperplaneJetSliceCLM_eq_zero hT
  refine ⟨N, fun k ↦ tmulSliceCoeff j k.val T, ?_⟩
  ext φ
  let term (k : Fin (N + 1)) : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
    SchwartzMap.completedCoordTensorCLE j
      (CompletedProjectiveTensor.tmul ℂ _ _ (SchwartzMap.taylorCutoff1D k.val)
        (SchwartzMap.hyperplaneJetSliceCLM j k.val φ))
  have hR_zero : T (φ - ∑ k : Fin (N + 1), term k) = 0 := by
    refine hN _ fun m hm ↦ ?_
    simp only [term, map_sub, map_sum,
      SchwartzMap.hyperplaneJetSliceCLM_completedCoordTensorCLE_taylorCutoff1D]
    rw [Finset.sum_eq_single ⟨m, Nat.lt_succ_of_le hm⟩]
    · simp
    · intro k _ hne; have hmk : m ≠ k.val := fun h ↦ hne (Fin.ext h.symm); simp [hmk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hTφ : T φ = ∑ k : Fin (N + 1), T (term k) :=
    sub_eq_zero.mp (by simpa [map_sub, map_sum] using hR_zero)
  rw [sum_temperedDistribution_apply, hTφ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hyperplaneDiracDerivTensor_apply, tmulSliceCoeff_apply, ← mul_assoc, ← mul_pow]
  have hsq : ((-1 : ℂ) * (-1 : ℂ)) ^ k.val = 1 := by norm_num
  rw [hsq, one_mul]

/-- **Laurent Schwartz's hyperplane-support structure theorem**: a tempered distribution
`T ∈ 𝓢'(EuclideanSpace ℝ (Fin (d + 1)), ℂ)` annihilates all Schwartz functions flat on
`coordHyperplane (d + 1) j` if and only if `T` is a finite sum of transverse Dirac derivatives
tensored with `d`-dimensional tempered distributions. -/
theorem mem_flatAnnihilator_coordHyperplane_iff {d : ℕ} {j : Fin (d + 1)}
    {T : 𝓢'(EuclideanSpace ℝ (Fin (d + 1)), ℂ)} :
    T ∈ flatAnnihilator (SchwartzMap.coordHyperplane (d + 1) j) ↔
      ∃ (N : ℕ) (T_coeff : Fin (N + 1) → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
        T = ∑ k : Fin (N + 1), hyperplaneDiracDerivTensor j k.val (T_coeff k) :=
  ⟨exists_eq_sum_hyperplaneDiracDerivTensor_of_mem_flatAnnihilator, fun ⟨_, _, h⟩ ↦
    h ▸ Submodule.sum_mem _ fun k _ ↦ hyperplaneDiracDerivTensor_mem_flatAnnihilator j k.val _⟩

/-- `Finset`-indexed form of Laurent Schwartz's hyperplane-support structure theorem. -/
theorem mem_flatAnnihilator_coordHyperplane_iff_finset {d : ℕ} {j : Fin (d + 1)}
    {T : 𝓢'(EuclideanSpace ℝ (Fin (d + 1)), ℂ)} :
    T ∈ flatAnnihilator (SchwartzMap.coordHyperplane (d + 1) j) ↔
      ∃ (s : Finset ℕ) (T_coeff : ℕ → 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)),
        T = ∑ k ∈ s, hyperplaneDiracDerivTensor j k (T_coeff k) := by
  rw [mem_flatAnnihilator_coordHyperplane_iff]
  constructor
  · rintro ⟨N, T_coeff, rfl⟩
    refine ⟨Finset.range (N + 1), fun k ↦ if hk : k < N + 1 then T_coeff ⟨k, hk⟩ else 0, ?_⟩
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [k.isLt]
  · rintro ⟨s, T_coeff, rfl⟩
    by_cases hs : s.Nonempty
    · let N : ℕ := s.max' hs
      refine ⟨N, fun k ↦ if k.val ∈ s then T_coeff k.val else 0, ?_⟩
      have hsub : (Finset.range (N + 1)).filter (· ∈ s) = s := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
        exact fun hk ↦ Nat.lt_succ_of_le (Finset.le_max' s k hk)
      calc ∑ k ∈ s, hyperplaneDiracDerivTensor j k (T_coeff k)
          = ∑ k ∈ (Finset.range (N + 1)).filter (· ∈ s),
              hyperplaneDiracDerivTensor j k (T_coeff k) := by rw [hsub]
        _ = ∑ k ∈ Finset.range (N + 1),
              if k ∈ s then hyperplaneDiracDerivTensor j k (T_coeff k) else 0 :=
            Finset.sum_filter _ _
        _ = ∑ k : Fin (N + 1),
              hyperplaneDiracDerivTensor j k.val (if k.val ∈ s then T_coeff k.val else 0) := by
            rw [← Fin.sum_univ_eq_sum_range]
            exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k.val ∈ s <;> simp [hk]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty]
      exact ⟨0, fun _ ↦ 0, by simp⟩

end StructureTheorem

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness: `hyperplaneDiracDerivTensor j k T` is nonzero whenever `T ≠ 0`. -/
theorem hyperplaneDiracDerivTensor_ne_zero {d : ℕ} (j : Fin (d + 1)) (k : ℕ)
    {T : 𝓢'(EuclideanSpace ℝ (Fin d), ℂ)} (hT : T ≠ 0) :
    hyperplaneDiracDerivTensor j k T ≠ 0 := fun h0 ↦
  hT (eq_zero_of_sum_hyperplaneDiracDerivTensor_eq_zero
    (T := fun _ ↦ T) (s := {k}) (by simpa using h0) (Finset.mem_singleton_self k))

/-- Explicit two-dimensional witness (`d = 1`, `j = 0`): for every `k : ℕ`,
`hyperplaneDiracDerivTensor 0 k (delta 0)` is a nonzero element of
`flatAnnihilator (coordHyperplane 2 0)`. -/
theorem hyperplaneDiracDerivTensor_delta_zero_dimTwo_witness (k : ℕ) :
    hyperplaneDiracDerivTensor (d := 1) (0 : Fin 2) k
        (delta (0 : EuclideanSpace ℝ (Fin 1))) ∈
      flatAnnihilator (SchwartzMap.coordHyperplane 2 (0 : Fin 2)) ∧
    hyperplaneDiracDerivTensor (d := 1) (0 : Fin 2) k
        (delta (0 : EuclideanSpace ℝ (Fin 1))) ≠ 0 := by
  refine ⟨hyperplaneDiracDerivTensor_mem_flatAnnihilator (0 : Fin 2) k _,
    hyperplaneDiracDerivTensor_ne_zero (0 : Fin 2) k fun h0 ↦ ?_⟩
  have h1 : delta (0 : EuclideanSpace ℝ (Fin 1))
      (SchwartzMap.gaussian (b := 1) (by norm_num)) = 1 := by simp [SchwartzMap.gaussian_apply]
  rw [h0] at h1; exact zero_ne_one h1

/-- Sharpness witness: the Dirac mass at `EuclideanSpace.single j 1` does not belong to
`flatAnnihilator (coordHyperplane (d + 1) j)`. -/
theorem delta_single_notMem_flatAnnihilator_coordHyperplane {d : ℕ} (j : Fin (d + 1)) :
    delta (EuclideanSpace.single j (1 : ℝ)) ∉
      flatAnnihilator (SchwartzMap.coordHyperplane (d + 1) j) := by
  intro hmem
  let c : EuclideanSpace ℝ (Fin (d + 1)) := EuclideanSpace.single j (1 : ℝ)
  let b : ContDiffBump c := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let f : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) :=
    (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hflat : f ∈ SchwartzMap.flatSubmodule ℂ (SchwartzMap.coordHyperplane (d + 1) j) := by
    refine SchwartzMap.mem_flatSubmodule_of_disjoint_tsupport
      (Set.disjoint_left.mpr fun x hx hxhyp ↦ ?_)
    have hmem_ball : x ∈ closedBall c (1 / 2) := by
      have h : x ∈ tsupport (b : EuclideanSpace ℝ (Fin (d + 1)) → ℝ) := closure_minimal
        ((Function.support_comp_subset Complex.ofReal_zero b).trans subset_closure)
        (isClosed_tsupport _) hx
      rwa [b.tsupport_eq] at h
    have hxj : x j = 0 := hxhyp
    have hdist : |x j - 1| ≤ 1 / 2 := by
      simpa [c, dist_eq_norm, Real.norm_eq_abs] using
        (PiLp.norm_apply_le (x - c) j).trans (mem_closedBall.mp hmem_ball)
    rw [hxj] at hdist; norm_num at hdist
  have h0 : f c = 0 := hmem f hflat
  have h1 : f c = 1 := by
    change ((b c : ℝ) : ℂ) = 1
    simp [b.one_of_mem_closedBall (mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4))]
  rw [h0] at h1; exact zero_ne_one h1

end Witnesses

end TemperedDistribution
