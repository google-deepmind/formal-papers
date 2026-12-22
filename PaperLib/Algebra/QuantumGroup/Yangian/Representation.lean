/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.Yangian.Basic
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Highest-Weight Representations of Yangians

Representation theory of `Yangian A d`: weight spaces, primitive vectors, highest-weight modules,
highest-weight structure of finite-dimensional irreducible modules, root-lattice grading,
irreducibility of rank-one cyclic submodules $Y_i v$, Verma modules, and existence and uniqueness
of irreducible highest-weight modules $L_{\lambda(u)}$.

## Main declarations

* `Yangian.weightSpace`, `Yangian.IsPrimitiveVector`, `Yangian.IsHighestWeightVector`,
  `Yangian.IsHighestWeightModule`, `Yangian.vacuumSubspace`, `Yangian.EvalMatSl2Space`.
* `Yangian.hGen_smul_mem_vacuumSubspace`, `Yangian.exists_isPrimitiveVector_of_finiteDimensional`,
  `Yangian.exists_isHighestWeightModule_of_isSimpleModule`.
* `Yangian.IsNegWord`, `Yangian.negWeightSpan`, `Yangian.hwWeightPiece`,
  `Yangian.iSup_hwWeightPiece_eq_top`, `Yangian.iSupIndep_hwWeightPiece`,
  `Yangian.submodule_eq_iSup_inf_hwWeightPiece`,
  `Yangian.eq_zero_and_mem_span_of_isPrimitive_of_isSimpleModule`.
* `Yangian.sl2CyclicSubmodule`, `Yangian.isSimpleModule_sl2CyclicSubmodule`,
  `Yangian.isHighestWeightModule_sl2CyclicSubmodule`.
* `Yangian.vermaLeftIdeal`, `Yangian.VermaModule`, `Yangian.vermaGen`, `Yangian.vermaLift`,
  `Yangian.maxProperSubmodule`, `Yangian.IrreducibleQuot`, `Yangian.irreducibleHighestWeightEquiv`.

## References

* Anatolij Dvurečenskij, Omid Zahiri, *Representation and Embedding of Pseudo MV-algebras with
  Square Roots I. Strict Square Roots*, arXiv:2306.04623 (2023) (source licensed under CC BY
  4.0).
-/

public section

namespace Yangian

open Matrix

private lemma yangian_smul_complex_smul {ι : Type*} {A : Matrix ι ι ℤ} {d : ι → ℂ} {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V] [IsScalarTower ℂ (Yangian A d) V]
    (x : Yangian A d) (c : ℂ) (v : V) : x • (c • v) = c • (x • v) := by
  rw [← algebraMap_smul (Yangian A d) c v, ← mul_smul, ← Algebra.commutes, mul_smul,
    algebraMap_smul]

section WeightAndHighestWeight
variable {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ)

section Subspaces
variable (V : Type*) [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V]
  [IsScalarTower ℂ (Yangian A d) V]

/-- The weight space `V_μ` of a `Yangian A d`-module `V` for a weight family `μ : ι → ℕ → ℂ`. -/
def weightSpace (μ : ι → ℕ → ℂ) : Submodule ℂ V where
  carrier := {v : V | ∀ i r, hGen A d i r • v = μ i r • v}
  add_mem' {u v} hu hv i r := by rw [smul_add, smul_add, hu i r, hv i r]
  zero_mem' _ _ := by simp
  smul_mem' c {_} hv i r := by rw [yangian_smul_complex_smul, hv i r, smul_comm]

theorem weightSpace_def (μ : ι → ℕ → ℂ) :
    (weightSpace A d V μ : Set V) = {v : V | ∀ i r, hGen A d i r • v = μ i r • v} := by rfl

@[simp] theorem mem_weightSpace_iff {μ : ι → ℕ → ℂ} {v : V} :
    v ∈ weightSpace A d V μ ↔ ∀ i r, hGen A d i r • v = μ i r • v := by rfl

/-- The vacuum subspace of a `Yangian A d`-module `V`, annihilated by all `X⁺_{i, r}`. -/
def vacuumSubspace : Submodule ℂ V where
  carrier := {v : V | ∀ i r, xPos A d i r • v = 0}
  add_mem' {u v} hu hv i r := by rw [smul_add, hu i r, hv i r, add_zero]
  zero_mem' _ _ := smul_zero _
  smul_mem' c {_} hv i r := by rw [yangian_smul_complex_smul, hv i r, smul_zero]

theorem vacuumSubspace_def :
    (vacuumSubspace A d V : Set V) = {v : V | ∀ i r, xPos A d i r • v = 0} := by rfl

@[simp] theorem mem_vacuumSubspace_iff {v : V} :
    v ∈ vacuumSubspace A d V ↔ ∀ i r, xPos A d i r • v = 0 := by rfl
end Subspaces

section Predicates
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V]

/-- A nonzero vector `v` in a `Yangian A d`-module is primitive of weight `μ` if it lies in `V_μ`
and is annihilated by all raising generators `X⁺_{i, r}`. -/
def IsPrimitiveVector (μ : ι → ℕ → ℂ) (v : V) : Prop :=
  v ≠ 0 ∧ (∀ i r, hGen A d i r • v = μ i r • v) ∧ ∀ i r, xPos A d i r • v = 0

@[simp] theorem isPrimitiveVector_iff {μ : ι → ℕ → ℂ} {v : V} :
    IsPrimitiveVector A d μ v ↔
      v ≠ 0 ∧ (∀ i r, hGen A d i r • v = μ i r • v) ∧ ∀ i r, xPos A d i r • v = 0 := by rfl

/-- A highest-weight vector of weight `μ` is a primitive vector generating the module. -/
def IsHighestWeightVector (μ : ι → ℕ → ℂ) (v : V) : Prop :=
  IsPrimitiveVector A d μ v ∧ Submodule.span (Yangian A d) {v} = ⊤

@[simp] theorem isHighestWeightVector_iff {μ : ι → ℕ → ℂ} {v : V} :
    IsHighestWeightVector A d μ v ↔
      IsPrimitiveVector A d μ v ∧ Submodule.span (Yangian A d) {v} = ⊤ := by rfl

variable (V)
/-- A `Yangian A d`-module `V` is highest-weight of weight `μ` if it has a highest-weight vector. -/
def IsHighestWeightModule (μ : ι → ℕ → ℂ) : Prop := ∃ v : V, IsHighestWeightVector A d μ v

@[simp] theorem isHighestWeightModule_iff {μ : ι → ℕ → ℂ} :
    IsHighestWeightModule A d V μ ↔ ∃ v : V, IsHighestWeightVector A d μ v := by rfl
end Predicates

section VacuumInvariance
variable {A d} {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V]
  [IsScalarTower ℂ (Yangian A d) V]

/-- Every primitive vector of weight `μ` belongs to `weightSpace A d V μ`. -/
theorem mem_weightSpace_of_isPrimitiveVector {μ : ι → ℕ → ℂ} {v : V}
    (hv : IsPrimitiveVector A d μ v) : v ∈ weightSpace A d V μ := hv.2.1

/-- Every primitive vector belongs to `vacuumSubspace A d V`. -/
theorem mem_vacuumSubspace_of_isPrimitiveVector {μ : ι → ℕ → ℂ} {v : V}
    (hv : IsPrimitiveVector A d μ v) : v ∈ vacuumSubspace A d V := hv.2.2

/-- The Cartan generators `H_{j, s}` preserve the vacuum subspace `vacuumSubspace A d V`. -/
theorem hGen_smul_mem_vacuumSubspace {v : V} (hv : v ∈ vacuumSubspace A d V) (j : ι) (s : ℕ) :
    hGen A d j s • v ∈ vacuumSubspace A d V := by
  induction s with
  | zero =>
    rw [mem_vacuumSubspace_iff]; intro i r
    have hact := congrArg (· • v) (hGen_zero_comm_xPos (A := A) (d := d) j i r)
    rw [sub_smul, mul_smul, mul_smul, smul_assoc, hv i r, smul_zero, smul_zero, zero_sub,
      neg_eq_zero] at hact; exact hact
  | succ s ih =>
    rw [mem_vacuumSubspace_iff]; intro i r
    have hact := congrArg (· • v) (hGen_succ_comm_xPos (A := A) (d := d) j i s r)
    simp only [sub_smul, add_smul, mul_smul, smul_assoc, hv i r, hv i (r + 1), ih i r,
      ih i (r + 1), smul_zero, sub_zero, zero_add, zero_sub, neg_eq_zero] at hact; exact hact
end VacuumInvariance
end WeightAndHighestWeight

section EvaluationWitness

/-- Carrier for the 2-dimensional evaluation representation of `YangianSl2` at `a : ℂ`. -/
@[ext] structure EvalMatSl2Space (_a : ℂ) where
  /-- The underlying vector in `Fin 2 → ℂ`. -/
  vec : Fin 2 → ℂ

/-- Additive group structure on `EvalMatSl2Space a`. -/
instance instAddCommGroupEvalMatSl2Space (a : ℂ) : AddCommGroup (EvalMatSl2Space a) where
  add u v := ⟨u.vec + v.vec⟩; zero := ⟨0⟩; neg u := ⟨-u.vec⟩
  nsmul n u := ⟨n • u.vec⟩; zsmul z u := ⟨z • u.vec⟩
  add_assoc _ _ _ := EvalMatSl2Space.ext (add_assoc _ _ _)
  zero_add _ := EvalMatSl2Space.ext (zero_add _); add_zero _ := EvalMatSl2Space.ext (add_zero _)
  nsmul_zero _ := EvalMatSl2Space.ext (zero_smul ℕ _)
  nsmul_succ n u := EvalMatSl2Space.ext (succ_nsmul u.vec n)
  zsmul_zero' _ := EvalMatSl2Space.ext (zero_smul ℤ _)
  zsmul_succ' n u := EvalMatSl2Space.ext (SubNegMonoid.zsmul_succ' n u.vec)
  zsmul_neg' n u := EvalMatSl2Space.ext (SubNegMonoid.zsmul_neg' n u.vec)
  neg_add_cancel _ := EvalMatSl2Space.ext (neg_add_cancel _)
  add_comm _ _ := EvalMatSl2Space.ext (add_comm _ _)

/-- Complex vector space structure on `EvalMatSl2Space a`. -/
instance instModuleComplexEvalMatSl2Space (a : ℂ) : Module ℂ (EvalMatSl2Space a) where
  smul c u := ⟨c • u.vec⟩; one_smul _ := EvalMatSl2Space.ext (one_smul ℂ _)
  mul_smul _ _ _ := EvalMatSl2Space.ext (mul_smul _ _ _)
  smul_zero _ := EvalMatSl2Space.ext (smul_zero _)
  zero_smul _ := EvalMatSl2Space.ext (zero_smul ℂ _)
  smul_add _ _ _ := EvalMatSl2Space.ext (smul_add _ _ _)
  add_smul _ _ _ := EvalMatSl2Space.ext (add_smul _ _ _)

@[simp] theorem evalMatSl2Space_zero_vec (a : ℂ) : (0 : EvalMatSl2Space a).vec = 0 := by rfl

@[simp] theorem evalMatSl2Space_add_vec {a : ℂ} (u v : EvalMatSl2Space a) :
    (u + v).vec = u.vec + v.vec := by rfl

@[simp] theorem evalMatSl2Space_complex_smul_vec {a : ℂ} (c : ℂ) (u : EvalMatSl2Space a) :
    (c • u).vec = c • u.vec := by rfl

/-- Nontriviality of `EvalMatSl2Space a`. -/
instance instNontrivialEvalMatSl2Space (a : ℂ) : Nontrivial (EvalMatSl2Space a) :=
  ⟨⟨![1, 0]⟩, 0, fun h ↦ by simpa using congrFun (congrArg EvalMatSl2Space.vec h) 0⟩

/-- The 2-dimensional evaluation `YangianSl2`-module structure on `EvalMatSl2Space a`. -/
instance instModuleYangianSl2EvalMat (a : ℂ) : Module YangianSl2 (EvalMatSl2Space a) where
  smul y u := ⟨evalMatSl2 a y *ᵥ u.vec⟩
  one_smul u := EvalMatSl2Space.ext (by change evalMatSl2 a 1 *ᵥ u.vec = u.vec; simp)
  mul_smul x y u := EvalMatSl2Space.ext (by
    change evalMatSl2 a (x * y) *ᵥ u.vec = evalMatSl2 a x *ᵥ (evalMatSl2 a y *ᵥ u.vec)
    rw [map_mul, Matrix.mulVec_mulVec])
  smul_zero y := EvalMatSl2Space.ext (Matrix.mulVec_zero (evalMatSl2 a y))
  smul_add y u v := EvalMatSl2Space.ext (Matrix.mulVec_add (evalMatSl2 a y) u.vec v.vec)
  add_smul x y u := EvalMatSl2Space.ext (by
    change evalMatSl2 a (x + y) *ᵥ u.vec = evalMatSl2 a x *ᵥ u.vec + evalMatSl2 a y *ᵥ u.vec
    rw [map_add, Matrix.add_mulVec])
  zero_smul u := EvalMatSl2Space.ext (by change evalMatSl2 a 0 *ᵥ u.vec = 0; simp)

@[simp] theorem evalMatSl2Space_smul_vec {a : ℂ} (y : YangianSl2) (u : EvalMatSl2Space a) :
    (y • u).vec = evalMatSl2 a y *ᵥ u.vec := by rfl

/-- Scalar-tower compatibility between `ℂ` and `YangianSl2` on `EvalMatSl2Space a`. -/
instance instIsScalarTowerEvalMatSl2Space (a : ℂ) :
    IsScalarTower ℂ YangianSl2 (EvalMatSl2Space a) where
  smul_assoc _ _ _ := EvalMatSl2Space.ext (by simp [Matrix.smul_mulVec])

/-- Positive witness: in `EvalMatSl2Space 0`, `⟨![1, 0]⟩` is a highest-weight vector of weight
`r ↦ if r = 0 then 1 else 0`. -/
theorem evalMatSl2_highestWeight_witness :
    IsHighestWeightVector sl2Cartan sl2Symm (fun _ r ↦ if r = 0 then 1 else 0)
      (⟨![1, 0]⟩ : EvalMatSl2Space 0) := by
  refine ⟨⟨fun h ↦ by simpa using congrFun (congrArg EvalMatSl2Space.vec h) 0, ?_, ?_⟩, ?_⟩
  · intro ⟨⟩ r; ext k; rw [← sl2H_def]
    simp only [evalMatSl2Space_smul_vec, evalMatSl2Space_complex_smul_vec, evalMatSl2_sl2H]
    cases r <;> fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro ⟨⟩ r; ext k; rw [← sl2E_def]
    simp only [evalMatSl2Space_smul_vec, evalMatSl2Space_zero_vec, evalMatSl2_sl2E]
    fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [eq_top_iff]; intro w _; let e₀ : EvalMatSl2Space 0 := ⟨![1, 0]⟩
    have hw : w = algebraMap ℂ YangianSl2 (w.vec 0) • e₀ + (w.vec 1 • sl2F 0) • e₀ := by
      ext k; rw [algebraMap_smul, smul_assoc]
      simp only [evalMatSl2Space_add_vec, evalMatSl2Space_complex_smul_vec,
        evalMatSl2Space_smul_vec, evalMatSl2_sl2F, pow_zero, one_smul, e₀]
      fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hw]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
      (Submodule.smul_mem _ _ (Submodule.subset_span rfl))

/-- Positive witness for `IsHighestWeightModule` on the nontrivial carrier `EvalMatSl2Space 0`. -/
theorem evalMatSl2_isHighestWeightModule_witness :
    IsHighestWeightModule sl2Cartan sl2Symm (EvalMatSl2Space 0)
      (fun _ r ↦ if r = 0 then 1 else 0) := ⟨⟨![1, 0]⟩, evalMatSl2_highestWeight_witness⟩

/-- Negative witness: in `EvalMatSl2Space 0`, `⟨![0, 1]⟩` is not primitive for any weight `μ`. -/
theorem evalMatSl2_not_primitive_witness (μ : Unit → ℕ → ℂ) :
    ¬ IsPrimitiveVector sl2Cartan sl2Symm μ (⟨![0, 1]⟩ : EvalMatSl2Space 0) := by
  intro h; have h0 := congrFun (congrArg EvalMatSl2Space.vec (h.2.2 () 0)) 0
  rw [← sl2E_def, evalMatSl2Space_smul_vec, evalMatSl2Space_zero_vec, evalMatSl2_sl2E] at h0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
end EvaluationWitness

section FiniteDimIrreducible
universe u

/-- The Cartan matrix `(2)` of `sl₂` has invertible determinant over `ℂ`. -/
theorem isUnit_det_sl2Cartan : IsUnit (sl2Cartan.map (Int.cast : ℤ → ℂ)).det := by
  have h : (sl2Cartan.map (Int.cast : ℤ → ℂ)) () () = 2 := rfl
  rw [Matrix.det_unique, h]; norm_num

private theorem exists_common_eigenvector_of_commute {W : Type u} [AddCommGroup W] [Module ℂ W]
    [Module.Finite ℂ W] [Nontrivial W] {κ : Type*} (T : κ → Module.End ℂ W)
    (hcomm : ∀ α β, T α ∘ₗ T β = T β ∘ₗ T α) :
    ∃ (w : W), w ≠ 0 ∧ ∃ eig : κ → ℂ, ∀ α, T α w = eig α • w := by
  suffices ∀ n : ℕ, ∀ (U : Type u) [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U] [Nontrivial U],
      Module.finrank ℂ U = n → ∀ (S : κ → Module.End ℂ U), (∀ α β, S α ∘ₗ S β = S β ∘ₗ S α) →
        ∃ (w : U), w ≠ 0 ∧ ∃ eig : κ → ℂ, ∀ α, S α w = eig α • w from
    this (Module.finrank ℂ W) W rfl T hcomm
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ _ _ _ hdim S hS
    by_cases hall : ∀ α, ∃ c : ℂ, S α = c • LinearMap.id
    · obtain ⟨w, hw⟩ := exists_ne (0 : U)
      exact ⟨w, hw, fun α ↦ (hall α).choose, fun α ↦ by rw [(hall α).choose_spec]; rfl⟩
    · push Not at hall; obtain ⟨α₀, hα₀⟩ := hall; obtain ⟨c₀, hc₀⟩ := (S α₀).exists_eigenvalue
      let E : Submodule ℂ U := (S α₀).eigenspace c₀
      have _ : Nontrivial E := Submodule.nontrivial_iff_ne_bot.mpr hc₀
      have hE_ne_top : E ≠ ⊤ := fun htop ↦ hα₀ c₀ <| LinearMap.ext fun u ↦ by
        have hu : u ∈ E := by rw [htop]; trivial
        exact Module.End.mem_eigenspace_iff.mp hu
      have hS_inv : ∀ α, ∀ u ∈ E, S α u ∈ E := fun α u hu ↦ by
        rw [Module.End.mem_eigenspace_iff] at hu ⊢; have h1 := LinearMap.congr_fun (hS α₀ α) u
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hu, map_smul] at h1; exact h1
      let S' : κ → Module.End ℂ E := fun α ↦ (S α).restrict (hS_inv α)
      have hS'_comm : ∀ α β, S' α ∘ₗ S' β = S' β ∘ₗ S' α := fun α β ↦
        LinearMap.ext fun ⟨u, _⟩ ↦ Subtype.ext (LinearMap.congr_fun (hS α β) u)
      obtain ⟨⟨w, _⟩, hwne, eig, heig⟩ :=
        ih (Module.finrank ℂ E) (hdim ▸ Submodule.finrank_lt hE_ne_top) E rfl S' hS'_comm
      exact ⟨w, fun h0 ↦ hwne (Subtype.ext h0), eig, fun α ↦ congrArg Subtype.val (heig α)⟩

private theorem exists_grading_weights {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℤ} {d : ι → ℂ}
    (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det) (hd : ∀ i, d i ≠ 0) :
    ∃ w : ι → ℂ, ∀ j : ι, ∑ i : ι, w i * (d i * (A i j : ℂ)) = 1 := by
  let M : Matrix ι ι ℂ := (Matrix.diagonal d * A.map (Int.cast : ℤ → ℂ))ᵀ
  have hMdet : IsUnit M.det := by
    rw [Matrix.det_transpose, Matrix.det_mul, Matrix.det_diagonal]
    exact IsUnit.mul (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i)) hdet
  refine ⟨M⁻¹ *ᵥ (fun _ ↦ 1), fun j ↦ ?_⟩
  have hmul : M *ᵥ (M⁻¹ *ᵥ (fun _ : ι ↦ (1 : ℂ))) = fun _ ↦ 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hMdet, Matrix.one_mulVec]
  simpa only [M, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.diagonal_mul,
    Matrix.map_apply, mul_comm] using congrFun hmul j

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {d : ι → ℂ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V]
  [IsScalarTower ℂ (Yangian A d) V]

/-- Every nontrivial finite-dimensional `Yangian A d`-module has a nontrivial vacuum subspace
(when `A` has invertible complex determinant and `d i ≠ 0` for all `i`). -/
theorem nontrivial_vacuumSubspace_of_finiteDimensional
    (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det) (hd : ∀ i, d i ≠ 0)
    [Module.Finite ℂ V] [Nontrivial V] : Nontrivial (vacuumSubspace A d V) := by
  obtain ⟨w, hw⟩ := exists_grading_weights hdet hd
  let Hρ : Yangian A d := ∑ i : ι, w i • hGen A d i 0
  have hHρ_comm : ∀ j s, Hρ * xPos A d j s - xPos A d j s * Hρ = xPos A d j s := fun j s ↦ by
    calc Hρ * xPos A d j s - xPos A d j s * Hρ
        = ∑ i : ι, w i • (hGen A d i 0 * xPos A d j s - xPos A d j s * hGen A d i 0) := by
          simp only [Hρ, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
            smul_mul_assoc, mul_smul_comm, smul_sub]
      _ = (∑ i : ι, w i * (d i * (A i j : ℂ))) • xPos A d j s := by
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hGen_zero_comm_xPos, smul_smul]
      _ = xPos A d j s := by rw [hw j, one_smul]
  let T : Module.End ℂ V :=
    { toFun := (Hρ • ·), map_add' := smul_add Hρ, map_smul' := yangian_smul_complex_smul Hρ }
  obtain ⟨μ₀, hμ₀⟩ := T.exists_eigenvalue
  have hnotall : ¬ ∀ m : ℕ, T.HasEigenvalue (μ₀ + (m : ℂ)) := fun hall ↦ by
    let n := Module.finrank ℂ V + 1
    choose f hf using fun k : Fin n ↦ (hall k.val).exists_hasEigenvector
    have hinj : Function.Injective (fun k : Fin n ↦ μ₀ + (k.val : ℂ)) := fun a b hab ↦
      Fin.ext (Nat.cast_injective (add_left_cancel hab))
    have hcard := (T.eigenvectors_linearIndependent' _ hinj f hf).fintype_card_le_finrank
    simp only [Fintype.card_fin, n] at hcard; omega
  push Not at hnotall; obtain ⟨m₀, hm₀⟩ := hnotall
  have hex : ∃ m : ℕ, T.HasEigenvalue (μ₀ + (m : ℂ)) ∧
      ¬ T.HasEigenvalue (μ₀ + ((m + 1 : ℕ) : ℂ)) := by
    by_contra hnone; push Not at hnone
    exact hm₀ (Nat.rec (by simpa using hμ₀) (fun k ih ↦ hnone k ih) m₀)
  obtain ⟨m, hm_has, hm_not⟩ := hex; obtain ⟨v, hv⟩ := hm_has.exists_hasEigenvector
  refine ⟨⟨⟨v, ?_⟩, 0, fun h ↦ hv.2 (congrArg Subtype.val h)⟩⟩
  rw [mem_vacuumSubspace_iff]; intro j s; by_contra hne
  apply hm_not; rw [Module.End.hasEigenvalue_iff]; intro hbot
  have hmem : xPos A d j s • v ∈ T.eigenspace (μ₀ + ((m + 1 : ℕ) : ℂ)) := by
    rw [Module.End.mem_eigenspace_iff]
    change Hρ • (xPos A d j s • v) = (μ₀ + ((m + 1 : ℕ) : ℂ)) • (xPos A d j s • v)
    have hact := congrArg (· • v) (hHρ_comm j s); simp only [sub_smul, mul_smul] at hact
    have hTv : Hρ • v = (μ₀ + (m : ℂ)) • v := Module.End.mem_eigenspace_iff.mp hv.1
    rw [eq_add_of_sub_eq' hact, hTv, yangian_smul_complex_smul, Nat.cast_add, Nat.cast_one,
      ← add_assoc, add_smul (μ₀ + (m : ℂ)) 1, one_smul]
  rw [hbot] at hmem; exact hne ((Submodule.mem_bot ℂ).mp hmem)

/-- Every nontrivial finite-dimensional `Yangian A d`-module possesses a primitive vector
(when `A` has invertible complex determinant and `d i ≠ 0` for all `i`). -/
theorem exists_isPrimitiveVector_of_finiteDimensional
    (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det) (hd : ∀ i, d i ≠ 0)
    [Module.Finite ℂ V] [Nontrivial V] : ∃ (μ : ι → ℕ → ℂ) (v : V), IsPrimitiveVector A d μ v := by
  have _ : Nontrivial (vacuumSubspace A d V) :=
    nontrivial_vacuumSubspace_of_finiteDimensional hdet hd
  let T : ι × ℕ → Module.End ℂ (vacuumSubspace A d V) := fun p ↦
    { toFun := fun v ↦ ⟨hGen A d p.1 p.2 • v.val, hGen_smul_mem_vacuumSubspace v.property p.1 p.2⟩
      map_add' := fun u v ↦ Subtype.ext (smul_add _ u.val v.val)
      map_smul' := fun c v ↦ Subtype.ext (yangian_smul_complex_smul _ c v.val) }
  have hTcomm : ∀ α β, T α ∘ₗ T β = T β ∘ₗ T α := fun α β ↦ LinearMap.ext fun ⟨v, _⟩ ↦
    Subtype.ext <| by simp only [LinearMap.comp_apply, T, LinearMap.coe_mk, AddHom.coe_mk,
      ← mul_smul, hGen_mul_hGen]
  obtain ⟨⟨v, hv_vac⟩, hvne, eig, heig⟩ := exists_common_eigenvector_of_commute T hTcomm
  exact ⟨fun i r ↦ eig (i, r), v, fun h0 ↦ hvne (Subtype.ext h0),
    fun i r ↦ congrArg Subtype.val (heig (i, r)), hv_vac⟩

/-- Every finite-dimensional irreducible `Yangian A d`-module is a highest-weight module
(when `A` has invertible complex determinant and `d i ≠ 0` for all `i`). -/
theorem exists_isHighestWeightModule_of_isSimpleModule
    (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det) (hd : ∀ i, d i ≠ 0)
    [Module.Finite ℂ V] [IsSimpleModule (Yangian A d) V] :
    ∃ μ : ι → ℕ → ℂ, IsHighestWeightModule A d V μ := by
  have _ : Nontrivial V := IsSimpleModule.nontrivial (Yangian A d) V
  obtain ⟨μ, v, hv⟩ := exists_isPrimitiveVector_of_finiteDimensional (V := V) hdet hd
  exact ⟨μ, v, hv, (eq_bot_or_eq_top (Submodule.span (Yangian A d) {v})).resolve_left fun hbot ↦
    hv.1 ((Submodule.mem_bot (Yangian A d)).mp (hbot ▸ Submodule.subset_span rfl))⟩

/-- Specialization to finite-type Cartan matrices: every finite-dimensional irreducible
`Yangian A d`-module with `A.IsFiniteCartan` and `∀ i, d i ≠ 0` is highest-weight. -/
theorem exists_isHighestWeightModule_of_isFiniteCartan (hA : A.IsFiniteCartan) (hd : ∀ i, d i ≠ 0)
    [Module.Finite ℂ V] [IsSimpleModule (Yangian A d) V] :
    ∃ μ : ι → ℕ → ℂ, IsHighestWeightModule A d V μ :=
  exists_isHighestWeightModule_of_isSimpleModule
    ((Matrix.isUnit_iff_isUnit_det _).mp (hA.isUnit_map ℂ)) hd

/-- Specialization to $Y(\mathfrak{sl}_2)$: every finite-dimensional irreducible
`YangianSl2`-module is a highest-weight module. -/
theorem exists_isHighestWeightModule_sl2 {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module YangianSl2 W] [IsScalarTower ℂ YangianSl2 W] [Module.Finite ℂ W]
    [IsSimpleModule YangianSl2 W] :
    ∃ μ : Unit → ℕ → ℂ, IsHighestWeightModule sl2Cartan sl2Symm W μ :=
  exists_isHighestWeightModule_of_isSimpleModule isUnit_det_sl2Cartan (fun _ ↦ one_ne_zero)
end FiniteDimIrreducible

section RootLatticeGrading
variable {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ)

/-- Monomial products of lowering generators `X⁻_{i, r}` of total root-lattice weight `η`. -/
inductive IsNegWord : (ι →₀ ℕ) → Yangian A d → Prop
  | one : IsNegWord 0 1
  | cons (i : ι) (r : ℕ) {η : ι →₀ ℕ} {y : Yangian A d} :
      IsNegWord η y → IsNegWord (η + Finsupp.single i 1) (xNeg A d i r * y)

/-- The `ℂ`-linear span of lowering monomials of weight `η : ι →₀ ℕ` in `Yangian A d`. -/
def negWeightSpan (η : ι →₀ ℕ) : Submodule ℂ (Yangian A d) :=
  Submodule.span ℂ {y : Yangian A d | IsNegWord A d η y}

theorem negWeightSpan_def (η : ι →₀ ℕ) :
    negWeightSpan A d η = Submodule.span ℂ {y : Yangian A d | IsNegWord A d η y} := by rfl

/-- The root-lattice pairing scalar `∑ j ∈ η.support, η j * d i * A i j`. -/
def rootPairingScalar (i : ι) (η : ι →₀ ℕ) : ℂ := η.sum fun j n ↦ (n : ℂ) * d i * (A i j : ℂ)

theorem rootPairingScalar_def (i : ι) (η : ι →₀ ℕ) :
    rootPairingScalar A d i η = ∑ j ∈ η.support, (η j : ℂ) * d i * (A i j : ℂ) := by rfl

@[simp] theorem rootPairingScalar_zero (i : ι) : rootPairingScalar A d i 0 = 0 := by
  simp [rootPairingScalar_def]

@[simp] theorem rootPairingScalar_single (i j : ι) (n : ℕ) :
    rootPairingScalar A d i (Finsupp.single j n) = (n : ℂ) * d i * (A i j : ℂ) := by
  rw [rootPairingScalar_def]; by_cases hn : n = 0
  · subst hn; simp
  · rw [Finsupp.support_single j hn, Finset.sum_singleton, Finsupp.single_eq_same]

/-- Additivity of `rootPairingScalar` in the root-lattice variable `η`. -/
theorem rootPairingScalar_add (i : ι) (η₁ η₂ : ι →₀ ℕ) :
    rootPairingScalar A d i (η₁ + η₂) = rootPairingScalar A d i η₁ + rootPairingScalar A d i η₂ :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

variable {A d}

private theorem isNegWord_mul {η₁ η₂ : ι →₀ ℕ} {y₁ y₂ : Yangian A d}
    (h₁ : IsNegWord A d η₁ y₁) (h₂ : IsNegWord A d η₂ y₂) :
    IsNegWord A d (η₁ + η₂) (y₁ * y₂) := by
  induction h₁ with
  | one => simpa using h₂
  | cons i r _ ih => rw [mul_assoc, add_right_comm]; exact IsNegWord.cons i r ih

/-- Multiplication maps `negWeightSpan A d η₁` and `negWeightSpan A d η₂` into `η₁ + η₂`. -/
theorem mul_mem_negWeightSpan {η₁ η₂ : ι →₀ ℕ} {y₁ y₂ : Yangian A d}
    (hy₁ : y₁ ∈ negWeightSpan A d η₁) (hy₂ : y₂ ∈ negWeightSpan A d η₂) :
    y₁ * y₂ ∈ negWeightSpan A d (η₁ + η₂) := by
  rw [negWeightSpan_def] at hy₁ hy₂ ⊢
  refine Submodule.span_induction (p := fun x _ ↦ x * y₂ ∈ _)
    (fun x hx ↦ Submodule.span_induction (p := fun z _ ↦ x * z ∈ _)
      (fun z hz ↦ Submodule.subset_span (isNegWord_mul hx hz)) (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [mul_add]; exact Submodule.add_mem _ hu hv)
      (fun c _ _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hy₂) (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
    (fun c _ _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) hy₁

private theorem negWeightSpan_le_subNeg (η : ι →₀ ℕ) :
    negWeightSpan A d η ≤ (subNeg A d).toSubmodule := by
  rw [negWeightSpan_def, Submodule.span_le]; intro y hy; induction hy with
  | one => exact (subNeg A d).one_mem
  | cons i r _ ih => exact (subNeg A d).mul_mem (xNeg_mem_subNeg i r) ih

/-- Every element of `subNeg A d` lies in the supremum of `negWeightSpan A d η`. -/
theorem subNeg_le_iSup_negWeightSpan :
    (subNeg A d).toSubmodule ≤ ⨆ η : ι →₀ ℕ, negWeightSpan A d η := by
  intro x hx; change x ∈ subNeg A d at hx; rw [subNeg_def] at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨i, r, rfl⟩ := hy; refine Submodule.mem_iSup_of_mem (Finsupp.single i 1) ?_
    have hw := IsNegWord.cons (A := A) (d := d) i r IsNegWord.one
    rw [zero_add, mul_one] at hw; exact Submodule.subset_span hw
  | algebraMap c =>
    refine Submodule.mem_iSup_of_mem 0 ?_; rw [Algebra.algebraMap_eq_smul_one, negWeightSpan_def]
    exact Submodule.smul_mem _ c (Submodule.subset_span IsNegWord.one)
  | add _ _ _ _ ihx ihy => exact Submodule.add_mem _ ihx ihy
  | mul _ _ _ _ ihx ihy =>
    obtain ⟨fx, hfx, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp ihx
    obtain ⟨fy, hfy, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp ihy
    simp only [Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
    exact Submodule.sum_mem _ fun η₂ _ ↦ Submodule.sum_mem _ fun η₁ _ ↦
      Submodule.mem_iSup_of_mem (η₁ + η₂) (mul_mem_negWeightSpan (hfx η₁) (hfy η₂))

/-- The lowering subalgebra `subNeg A d` equals the supremum of its root-lattice graded pieces. -/
theorem iSup_negWeightSpan_eq_subNeg :
    ⨆ η : ι →₀ ℕ, negWeightSpan A d η = (subNeg A d).toSubmodule :=
  le_antisymm (iSup_le negWeightSpan_le_subNeg) subNeg_le_iSup_negWeightSpan

private theorem hGen_zero_comm_of_isNegWord {η : ι →₀ ℕ} {z : Yangian A d}
    (hz : IsNegWord A d η z) (i : ι) :
    hGen A d i 0 * z - z * hGen A d i 0 = -(rootPairingScalar A d i η) • z := by
  induction hz with
  | one => simp
  | @cons j r η' z' _ ih =>
    have hstep : hGen A d i 0 * (xNeg A d j r * z') - (xNeg A d j r * z') * hGen A d i 0 =
        (hGen A d i 0 * xNeg A d j r - xNeg A d j r * hGen A d i 0) * z' +
          xNeg A d j r * (hGen A d i 0 * z' - z' * hGen A d i 0) := by
      simp only [sub_mul, mul_sub, mul_assoc]; abel
    rw [hstep, hGen_zero_comm_xNeg, ih, rootPairingScalar_add, rootPairingScalar_single,
      Nat.cast_one, one_mul, neg_smul, neg_smul, neg_mul, smul_mul_assoc, mul_neg, mul_smul_comm,
      neg_add, add_smul, neg_smul, neg_smul, add_comm]

/-- Commutation relation of `H_{i, 0}` with any element of `negWeightSpan A d η`. -/
theorem hGen_zero_comm_of_mem_negWeightSpan {η : ι →₀ ℕ} {y : Yangian A d}
    (hy : y ∈ negWeightSpan A d η) (i : ι) :
    hGen A d i 0 * y - y * hGen A d i 0 = -(rootPairingScalar A d i η) • y := by
  rw [negWeightSpan_def] at hy
  exact Submodule.span_induction (p := fun z _ ↦
    hGen A d i 0 * z - z * hGen A d i 0 = -(rootPairingScalar A d i η) • z)
    (fun z hz ↦ hGen_zero_comm_of_isNegWord hz i) (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [mul_add, add_mul, smul_add, ← hu, ← hv]; abel)
    (fun c _ _ hu ↦ by rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hu, smul_comm]) hy

private theorem isNegWord_zero_eq_one {η : ι →₀ ℕ} {z : Yangian A d}
    (hz : IsNegWord A d η z) (h0 : η = 0) : z = 1 := by
  cases hz with
  | one => rfl
  | @cons i _ _ _ _ => exfalso; simpa using congrArg (fun f : ι →₀ ℕ ↦ f i) h0

section HighestWeightModuleGrading
variable (A d) {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V]
  [IsScalarTower ℂ (Yangian A d) V]

/-- The `η`-graded piece `(Y⁻)_η • v` of a `Yangian A d`-module with generator `v`. -/
def hwWeightPiece (v : V) (η : ι →₀ ℕ) : Submodule ℂ V :=
  (negWeightSpan A d η).map ((LinearMap.toSpanSingleton (Yangian A d) V v).restrictScalars ℂ)

theorem hwWeightPiece_def (v : V) (η : ι →₀ ℕ) :
    hwWeightPiece A d v η =
      (negWeightSpan A d η).map ((LinearMap.toSpanSingleton (Yangian A d) V v).restrictScalars ℂ) :=
  by rfl

@[simp] theorem mem_hwWeightPiece_iff {v : V} {η : ι →₀ ℕ} {w : V} :
    w ∈ hwWeightPiece A d v η ↔ ∃ y ∈ negWeightSpan A d η, y • v = w := by rfl

variable {A d}

private theorem smul_mem_hwWeightPiece {v : V} {η : ι →₀ ℕ} {y : Yangian A d}
    (hy : y ∈ negWeightSpan A d η) : y • v ∈ hwWeightPiece A d v η := ⟨y, hy, rfl⟩

private theorem mem_hwWeightPiece_zero (v : V) : v ∈ hwWeightPiece A d v 0 :=
  ⟨1, Submodule.subset_span IsNegWord.one, one_smul _ v⟩

/-- The zero-weight piece `(Y⁻)_0 • v` is the complex line `ℂ ∙ v`. -/
theorem hwWeightPiece_zero (v : V) : hwWeightPiece A d v 0 = ℂ ∙ v := by
  refine le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_hwWeightPiece_zero v))
  intro w hw; rw [mem_hwWeightPiece_iff] at hw; obtain ⟨y, hy, rfl⟩ := hw
  rw [negWeightSpan_def] at hy
  exact Submodule.span_induction (p := fun z _ ↦ z • v ∈ ℂ ∙ v)
    (fun z hz ↦ by rw [isNegWord_zero_eq_one hz rfl, one_smul]; exact Submodule.subset_span rfl)
    (by simp) (fun _ _ _ _ hx hy ↦ by rw [add_smul]; exact Submodule.add_mem _ hx hy)
    (fun c _ _ hx ↦ by rw [smul_assoc]; exact Submodule.smul_mem _ c hx) hy

/-- Lowering generators shift `hwWeightPiece A d v η` by `+ Finsupp.single i 1`. -/
theorem xNeg_smul_mem_hwWeightPiece {v : V} {η : ι →₀ ℕ} {w : V}
    (hw : w ∈ hwWeightPiece A d v η) (i : ι) (r : ℕ) :
    xNeg A d i r • w ∈ hwWeightPiece A d v (η + Finsupp.single i 1) := by
  rw [mem_hwWeightPiece_iff] at hw; obtain ⟨y, hy, rfl⟩ := hw; rw [← mul_smul, add_comm]
  have h1 := IsNegWord.cons (A := A) (d := d) i r IsNegWord.one; rw [zero_add, mul_one] at h1
  exact smul_mem_hwWeightPiece (mul_mem_negWeightSpan (Submodule.subset_span h1) hy)

private theorem negWeightSpan_smul_mem_hwWeightPiece {v : V} {η ξ : ι →₀ ℕ} {y : Yangian A d}
    {w : V} (hy : y ∈ negWeightSpan A d ξ) (hw : w ∈ hwWeightPiece A d v η) :
    y • w ∈ hwWeightPiece A d v (η + ξ) := by
  rw [mem_hwWeightPiece_iff] at hw; obtain ⟨z, hz, rfl⟩ := hw; rw [← mul_smul, add_comm]
  exact smul_mem_hwWeightPiece (mul_mem_negWeightSpan hy hz)

/-- `H_{i, 0}` acts on `hwWeightPiece A d v η` by the scalar `μ i 0 - rootPairingScalar A d i η`. -/
theorem hGen_zero_smul_of_mem_hwWeightPiece {μ : ι → ℕ → ℂ} {v : V}
    (hv0 : ∀ i, hGen A d i 0 • v = μ i 0 • v) {η : ι →₀ ℕ} {w : V}
    (hw : w ∈ hwWeightPiece A d v η) (i : ι) :
    hGen A d i 0 • w = (μ i 0 - rootPairingScalar A d i η) • w := by
  rw [mem_hwWeightPiece_iff] at hw; obtain ⟨y, hy, rfl⟩ := hw
  have hact := congrArg (· • v) (hGen_zero_comm_of_mem_negWeightSpan hy i)
  rw [sub_smul, mul_smul, mul_smul, neg_smul, neg_smul, smul_assoc] at hact
  have hstep : hGen A d i 0 • (y • v) =
      y • (hGen A d i 0 • v) - rootPairingScalar A d i η • (y • v) := by
    rw [sub_eq_add_neg]; exact eq_add_of_sub_eq' hact
  rw [hstep, hv0 i, yangian_smul_complex_smul, sub_smul]

private theorem subPos_smul_mem_span_singleton {v : V}
    (hp : ∀ i r, xPos A d i r • v = 0) {c : Yangian A d} (hc : c ∈ subPos A d) :
    c • v ∈ ℂ ∙ v := by
  rw [subPos_def] at hc; induction hc using Algebra.adjoin_induction with
  | mem _ hx => obtain ⟨i, r, rfl⟩ := hx; rw [hp i r]; exact Submodule.zero_mem _
  | algebraMap α => rw [algebraMap_smul]; exact Submodule.smul_mem _ α (Submodule.subset_span rfl)
  | add _ _ _ _ ihx ihy => rw [add_smul]; exact Submodule.add_mem _ ihx ihy
  | mul _ _ _ _ ihx ihy =>
    rw [mul_smul]; obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp ihy
    rw [← hβ, yangian_smul_complex_smul]; exact Submodule.smul_mem _ β ihx

/-- Every Cartan generator `H_{i, s}` preserves each graded piece `hwWeightPiece A d v η`. -/
theorem hGen_smul_mem_hwWeightPiece {μ : ι → ℕ → ℂ} {v : V}
    (hh : ∀ i r, hGen A d i r • v = μ i r • v)
    (η : ι →₀ ℕ) {w : V} (hw : w ∈ hwWeightPiece A d v η) (i : ι) (s : ℕ) :
    hGen A d i s • w ∈ hwWeightPiece A d v η := by
  suffices ∀ n : ℕ, ∀ (η : ι →₀ ℕ), η.sum (fun _ k ↦ k) = n →
      ∀ (i : ι) (s : ℕ) {w : V}, w ∈ hwWeightPiece A d v η →
        hGen A d i s • w ∈ hwWeightPiece A d v η from
    this (η.sum fun _ k ↦ k) η rfl i s hw
  intro n; induction n with
  | zero =>
    intro η hη i s w hw
    have hη0 : η = 0 := by
      ext j; simp only [FunLike.coe_zero, Pi.zero_apply]; by_contra hj
      have hpos : 0 < η j := Nat.pos_of_ne_zero hj
      have hle : η j ≤ η.sum (fun _ k ↦ k) := Finset.single_le_sum (f := fun j ↦ η j)
        (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hj)
      omega
    subst hη0; rw [hwWeightPiece_zero] at hw ⊢
    obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hw
    rw [yangian_smul_complex_smul, hh i s, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨α * μ i s, rfl⟩
  | succ n ih_deg =>
    intro η hη i s w hw; rw [mem_hwWeightPiece_iff] at hw; obtain ⟨y, hy, rfl⟩ := hw
    rw [negWeightSpan_def] at hy
    refine Submodule.span_induction (p := fun z _ ↦ hGen A d i s • (z • v) ∈ hwWeightPiece A d v η)
      ?_ (by simp)
      (fun _ _ _ _ ihx ihy ↦ by rw [add_smul, smul_add]; exact Submodule.add_mem _ ihx ihy)
      (fun α _ _ ihx ↦ by
        rw [smul_assoc, yangian_smul_complex_smul]; exact Submodule.smul_mem _ α ihx) hy
    intro z hz; cases hz with
    | one => simp at hη
    | @cons j t η' z' hz' =>
      have hη'_deg : η'.sum (fun _ k ↦ k) = n := by
        have hadd : (η' + Finsupp.single j 1).sum (fun _ k ↦ k) = η'.sum (fun _ k ↦ k) + 1 := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
        omega
      have hu : z' • v ∈ hwWeightPiece A d v η' :=
        smul_mem_hwWeightPiece (Submodule.subset_span hz')
      have hinner : ∀ m t', hGen A d i m • (xNeg A d j t' • (z' • v)) ∈
          hwWeightPiece A d v (η' + Finsupp.single j 1) := fun m ↦ by
        induction m with
        | zero =>
          intro t'
          have hact := congrArg (· • (z' • v)) (hGen_zero_comm_xNeg (A := A) (d := d) i j t')
          rw [sub_smul, mul_smul, mul_smul, neg_smul, neg_smul, smul_assoc] at hact
          have heq : hGen A d i 0 • (xNeg A d j t' • (z' • v)) =
              xNeg A d j t' • (hGen A d i 0 • (z' • v)) -
                (d i * (A i j : ℂ)) • (xNeg A d j t' • (z' • v)) := by
            rw [sub_eq_add_neg]; exact eq_add_of_sub_eq' hact
          rw [heq]; exact Submodule.sub_mem _
            (xNeg_smul_mem_hwWeightPiece (ih_deg η' hη'_deg i 0 hu) j t')
            (Submodule.smul_mem _ _ (xNeg_smul_mem_hwWeightPiece hu j t'))
        | succ m ihm =>
          intro t'
          have hact := congrArg (· • (z' • v)) (hGen_succ_comm_xNeg (A := A) (d := d) i j m t')
          rw [sub_smul, sub_smul, sub_smul, neg_smul, neg_smul, smul_assoc, add_smul] at hact
          simp only [mul_smul (α := Yangian A d)] at hact
          have heq : hGen A d i (m + 1) • (xNeg A d j t' • (z' • v)) =
              xNeg A d j t' • (hGen A d i (m + 1) • (z' • v)) +
              (hGen A d i m • (xNeg A d j (t' + 1) • (z' • v)) -
                xNeg A d j (t' + 1) • (hGen A d i m • (z' • v))) -
              ((1 / 2 : ℂ) * d i * (A i j : ℂ)) •
                (hGen A d i m • (xNeg A d j t' • (z' • v)) +
                  xNeg A d j t' • (hGen A d i m • (z' • v))) := by
            rw [sub_eq_add_neg, add_assoc]; exact eq_add_of_sub_eq' (eq_add_of_sub_eq' hact)
          rw [heq]; refine Submodule.sub_mem _ (Submodule.add_mem _
            (xNeg_smul_mem_hwWeightPiece (ih_deg η' hη'_deg i (m + 1) hu) j t')
            (Submodule.sub_mem _ (ihm (t' + 1))
              (xNeg_smul_mem_hwWeightPiece (ih_deg η' hη'_deg i m hu) j (t' + 1))))
            (Submodule.smul_mem _ _ (Submodule.add_mem _ (ihm t')
              (xNeg_smul_mem_hwWeightPiece (ih_deg η' hη'_deg i m hu) j t')))
      rw [mul_smul]; exact hinner s t

private theorem subZero_smul_mem_hwWeightPiece {μ : ι → ℕ → ℂ} {v : V}
    (hh : ∀ i r, hGen A d i r • v = μ i r • v) {η : ι →₀ ℕ} {b : Yangian A d} (hb : b ∈ subZero A d)
    {w : V} (hw : w ∈ hwWeightPiece A d v η) : b • w ∈ hwWeightPiece A d v η := by
  rw [subZero_def] at hb; induction hb using Algebra.adjoin_induction generalizing w with
  | mem _ hx => obtain ⟨i, r, rfl⟩ := hx; exact hGen_smul_mem_hwWeightPiece hh η hw i r
  | algebraMap α => rw [algebraMap_smul]; exact Submodule.smul_mem _ α hw
  | add _ _ _ _ ihx ihy => rw [add_smul]; exact Submodule.add_mem _ (ihx hw) (ihy hw)
  | mul _ _ _ _ ihx ihy => rw [mul_smul]; exact ihx (ihy hw)

private theorem span_vacuum_le_shifted_hwWeightPiece {μ : ι → ℕ → ℂ} {v : V}
    (hh : ∀ i r, hGen A d i r • v = μ i r • v) {η : ι →₀ ℕ} {w : V}
    (hw_piece : w ∈ hwWeightPiece A d v η) (hw_vac : ∀ i r, xPos A d i r • w = 0) :
    (Submodule.span (Yangian A d) {w}).restrictScalars ℂ ≤
      ⨆ ξ : ι →₀ ℕ, hwWeightPiece A d v (η + ξ) := by
  intro u hu; obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.mp hu
  have hx : x ∈ Submodule.span ℂ
      {y | ∃ a ∈ subNeg A d, ∃ b ∈ subZero A d, ∃ c ∈ subPos A d, y = a * b * c} := by
    rw [triangular_span A d]; trivial
  refine Submodule.span_induction (p := fun y _ ↦
    y • w ∈ ⨆ ξ : ι →₀ ℕ, hwWeightPiece A d v (η + ξ)) ?_ (by simp)
    (fun _ _ _ _ ihx ihy ↦ by rw [add_smul]; exact Submodule.add_mem _ ihx ihy)
    (fun α _ _ ihx ↦ by rw [smul_assoc]; exact Submodule.smul_mem _ α ihx) hx
  rintro _ ⟨a, ha, b, hb, c, hc, rfl⟩; rw [mul_smul, mul_smul]
  obtain ⟨γ, hγ⟩ := Submodule.mem_span_singleton.mp (subPos_smul_mem_span_singleton hw_vac hc)
  rw [← hγ, yangian_smul_complex_smul, yangian_smul_complex_smul]
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp
    (subNeg_le_iSup_negWeightSpan ha)
  refine Submodule.smul_mem _ γ ?_; rw [Finsupp.sum, Finset.sum_smul]
  exact Submodule.sum_mem _ fun ξ _ ↦ Submodule.mem_iSup_of_mem ξ
    (negWeightSpan_smul_mem_hwWeightPiece (hf ξ) (subZero_smul_mem_hwWeightPiece hh hb hw_piece))

/-- A cyclic module generated by a Cartan eigenvector `v` annihilated by all raising generators
is spanned over `ℂ` by its root-lattice graded pieces `hwWeightPiece A d v η`. -/
theorem iSup_hwWeightPiece_eq_top {μ : ι → ℕ → ℂ} {v : V}
    (hh : ∀ i r, hGen A d i r • v = μ i r • v) (hp : ∀ i r, xPos A d i r • v = 0)
    (hgen : Submodule.span (Yangian A d) {v} = ⊤) :
    ⨆ η : ι →₀ ℕ, hwWeightPiece A d v η = ⊤ := by
  rw [eq_top_iff]; intro w _
  simpa only [zero_add] using span_vacuum_le_shifted_hwWeightPiece hh (mem_hwWeightPiece_zero v) hp
    (hgen ▸ Submodule.mem_top (x := w))

private theorem xPos_smul_isNegWord {μ : ι → ℕ → ℂ} {v : V}
    (hh : ∀ i r, hGen A d i r • v = μ i r • v) (hp : ∀ i r, xPos A d i r • v = 0)
    {η : ι →₀ ℕ} {u : Yangian A d} (hu : IsNegWord A d η u) (i : ι) (r : ℕ) :
    (η i = 0 → xPos A d i r • (u • v) = 0) ∧
      (1 ≤ η i → xPos A d i r • (u • v) ∈ hwWeightPiece A d v (η - Finsupp.single i 1)) := by
  induction hu generalizing r with
  | one => exact ⟨fun _ ↦ by rw [one_smul, hp i r], fun h ↦ by simp at h⟩
  | @cons j t η' z' hz' ih =>
    classical
    have hu' : z' • v ∈ hwWeightPiece A d v η' := smul_mem_hwWeightPiece (Submodule.subset_span hz')
    by_cases hij : i = j
    · subst hij; have hpos : 1 ≤ (η' + Finsupp.single i 1 : ι →₀ ℕ) i := by simp
      rw [add_tsub_cancel_right η' (Finsupp.single i 1)]
      refine ⟨fun h0 ↦ by omega, fun _ ↦ ?_⟩; rw [mul_smul]
      have hact := congrArg (· • (z' • v)) (xPos_comm_xNeg_same (A := A) (d := d) i r t)
      rw [sub_smul, mul_smul, mul_smul] at hact; rw [eq_add_of_sub_eq' hact]
      refine Submodule.add_mem _ ?_ (hGen_smul_mem_hwWeightPiece hh η' hu' i (r + t))
      by_cases hη'i : η' i = 0
      · rw [(ih r).1 hη'i, smul_zero]; exact Submodule.zero_mem _
      · have hmem := xNeg_smul_mem_hwWeightPiece ((ih r).2 (Nat.pos_of_ne_zero hη'i)) i t
        have hcancel : η' - Finsupp.single i 1 + Finsupp.single i 1 = η' := by
          ext k; by_cases hki : k = i
          · subst hki; simp; omega
          · simp [Finsupp.single_eq_of_ne hki]
        rwa [hcancel] at hmem
    · have hact := congrArg (· • (z' • v)) (xPos_comm_xNeg_ne (A := A) (d := d) hij r t)
      rw [sub_smul, mul_smul, mul_smul, zero_smul] at hact; have heq := sub_eq_zero.mp hact
      have hval : (η' + Finsupp.single j 1 : ι →₀ ℕ) i = η' i := by
        rw [add_apply, Finsupp.single_eq_of_ne hij, add_zero]
      refine ⟨fun h0 ↦ by rw [mul_smul, heq, (ih r).1 (hval ▸ h0), smul_zero], fun h1 ↦ ?_⟩
      rw [mul_smul, heq]
      have hmem := xNeg_smul_mem_hwWeightPiece ((ih r).2 (hval ▸ h1)) j t
      have hshift : η' - Finsupp.single i 1 + Finsupp.single j 1 =
          η' + Finsupp.single j 1 - Finsupp.single i 1 := by
        ext k; by_cases hki : k = i
        · subst hki; simp [Finsupp.single_eq_of_ne hij]
        · simp [Finsupp.single_eq_of_ne hki]
      rwa [hshift] at hmem

/-- Raising generators shift `hwWeightPiece A d v η` down by `Finsupp.single i 1`, and annihilate
the piece whenever `η i = 0`. -/
theorem xPos_smul_hwWeightPiece {μ : ι → ℕ → ℂ} {v : V}
    (hh : ∀ i r, hGen A d i r • v = μ i r • v) (hp : ∀ i r, xPos A d i r • v = 0)
    (η : ι →₀ ℕ) {w : V} (hw : w ∈ hwWeightPiece A d v η) (i : ι) (r : ℕ) :
    (η i = 0 → xPos A d i r • w = 0) ∧
      (1 ≤ η i → xPos A d i r • w ∈ hwWeightPiece A d v (η - Finsupp.single i 1)) := by
  rw [mem_hwWeightPiece_iff] at hw; obtain ⟨y, hy, rfl⟩ := hw; rw [negWeightSpan_def] at hy
  exact Submodule.span_induction (p := fun u _ ↦
    (η i = 0 → xPos A d i r • (u • v) = 0) ∧
      (1 ≤ η i → xPos A d i r • (u • v) ∈ hwWeightPiece A d v (η - Finsupp.single i 1)))
    (fun u hu ↦ xPos_smul_isNegWord hh hp hu i r) ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
    (fun _ _ _ _ ih₁ ih₂ ↦ ⟨fun h0 ↦ by rw [add_smul, smul_add, ih₁.1 h0, ih₂.1 h0, add_zero],
      fun h1 ↦ by rw [add_smul, smul_add]; exact Submodule.add_mem _ (ih₁.2 h1) (ih₂.2 h1)⟩)
    (fun α _ _ ih ↦ ⟨fun h0 ↦ by rw [smul_assoc, yangian_smul_complex_smul, ih.1 h0, smul_zero],
      fun h1 ↦ by
        rw [smul_assoc, yangian_smul_complex_smul]; exact Submodule.smul_mem _ α (ih.2 h1)⟩) hy

/-- If `η i = 0`, then `X⁺_{i, r}` annihilates `hwWeightPiece A d v η`. -/
theorem xPos_smul_eq_zero_of_apply_eq_zero {μ : ι → ℕ → ℂ} {v : V}
    (hh : ∀ i r, hGen A d i r • v = μ i r • v) (hp : ∀ i r, xPos A d i r • v = 0)
    {η : ι →₀ ℕ} {w : V} (hw : w ∈ hwWeightPiece A d v η) {i : ι} (hi : η i = 0) (r : ℕ) :
    xPos A d i r • w = 0 := (xPos_smul_hwWeightPiece hh hp η hw i r).1 hi

/-- If `1 ≤ η i`, then `X⁺_{i, r}` maps `hwWeightPiece A d v η` into `η - Finsupp.single i 1`. -/
theorem xPos_smul_mem_hwWeightPiece {μ : ι → ℕ → ℂ} {v : V}
    (hh : ∀ i r, hGen A d i r • v = μ i r • v) (hp : ∀ i r, xPos A d i r • v = 0)
    {η : ι →₀ ℕ} {w : V} (hw : w ∈ hwWeightPiece A d v η) {i : ι} (hi : 1 ≤ η i) (r : ℕ) :
    xPos A d i r • w ∈ hwWeightPiece A d v (η - Finsupp.single i 1) :=
  (xPos_smul_hwWeightPiece hh hp η hw i r).2 hi

/-- A `Yangian A d`-submodule of a module generated by `v` is proper if and only if `v ∉ W`. -/
theorem submodule_lt_top_iff_not_mem {W_mod : Type*} [AddCommGroup W_mod]
    [Module (Yangian A d) W_mod] {v : W_mod} (hgen : Submodule.span (Yangian A d) {v} = ⊤)
    (W : Submodule (Yangian A d) W_mod) : W < ⊤ ↔ v ∉ W :=
  ⟨fun hlt hvW ↦ hlt.ne (eq_top_iff.mpr <| by
    rw [← hgen, Submodule.span_singleton_le_iff_mem]; exact hvW),
   fun hvW ↦ lt_top_iff_ne_top.mpr fun htop ↦ hvW (htop ▸ Submodule.mem_top)⟩
end HighestWeightModuleGrading

section WeightIndependence

private theorem finset_sum_mem_invariant_submodule {ι κ V : Type*}
    [AddCommGroup V] [Module ℂ V] (T : ι → Module.End ℂ V) (P : κ → Submodule ℂ V) (χ : κ → ι → ℂ)
    (hχ : Function.Injective χ) (hP : ∀ α, ∀ u ∈ P α, ∀ i, T i u = χ α i • u)
    (W : Submodule ℂ V) (hW : ∀ i, ∀ u ∈ W, T i u ∈ W) (s : Finset κ) (u : κ → V)
    (hu : ∀ α ∈ s, u α ∈ P α) (hsum : ∑ α ∈ s, u α ∈ W) : ∀ α ∈ s, u α ∈ W := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => intro _ h; exact (Finset.notMem_empty _ h).elim
  | @insert α₀ s hα₀ ih =>
    have hsum' : u α₀ + ∑ β ∈ s, u β ∈ W := by rwa [Finset.sum_insert hα₀] at hsum
    have hs_mem : ∀ β ∈ s, u β ∈ W := fun β hβ ↦ by
      obtain ⟨i, hi⟩ : ∃ i, χ β i ≠ χ α₀ i := by
        by_contra hall; push Not at hall; exact hα₀ (hχ (funext hall) ▸ hβ)
      have hdiff_mem : ∑ γ ∈ s, (χ γ i - χ α₀ i) • u γ ∈ W := by
        have hmem := W.sub_mem (hW i _ hsum') (W.smul_mem (χ α₀ i) hsum')
        rwa [map_add, map_sum, hP α₀ (u α₀) (hu α₀ (Finset.mem_insert_self α₀ s)) i, smul_add,
          Finset.smul_sum,
          Finset.sum_congr rfl fun γ hγ ↦ hP γ (u γ) (hu γ (Finset.mem_insert_of_mem hγ)) i,
          add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
          Finset.sum_congr rfl fun γ _ ↦ (sub_smul (χ γ i) (χ α₀ i) (u γ)).symm] at hmem
      have hinv := W.smul_mem (χ β i - χ α₀ i)⁻¹ <| ih (fun γ ↦ (χ γ i - χ α₀ i) • u γ)
        (fun γ hγ ↦ (P γ).smul_mem _ (hu γ (Finset.mem_insert_of_mem hγ))) hdiff_mem β hβ
      rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hi), one_smul] at hinv
    intro α hα; rcases Finset.mem_insert.mp hα with rfl | hαs
    · simpa only [add_sub_cancel_right] using W.sub_mem hsum' (W.sum_mem hs_mem)
    · exact hs_mem α hαs

private theorem iSupIndep_of_eigenspaces {ι κ V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : ι → Module.End ℂ V) (P : κ → Submodule ℂ V) (χ : κ → ι → ℂ)
    (hχ : Function.Injective χ) (hP : ∀ α, ∀ u ∈ P α, ∀ i, T i u = χ α i • u) : iSupIndep P := by
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]; intro s u hu hsum α hα
  exact (Submodule.mem_bot ℂ).mp <| finset_sum_mem_invariant_submodule T P χ hχ hP ⊥
    (fun _ _ hx ↦ by rw [(Submodule.mem_bot ℂ).mp hx, map_zero]; exact Submodule.zero_mem _)
    s u hu (by rw [hsum]; exact Submodule.zero_mem _) α hα

private theorem inf_iSup_of_eigenspaces {ι κ V : Type*} [AddCommGroup V] [Module ℂ V]
    (T : ι → Module.End ℂ V) (P : κ → Submodule ℂ V) (χ : κ → ι → ℂ)
    (hχ : Function.Injective χ) (hP : ∀ α, ∀ u ∈ P α, ∀ i, T i u = χ α i • u)
    (W : Submodule ℂ V) (hW : ∀ i, ∀ u ∈ W, T i u ∈ W) : W ⊓ (⨆ α, P α) = ⨆ α, W ⊓ P α := by
  refine le_antisymm ?_
    (le_inf_iff.mpr ⟨iSup_le fun _ ↦ inf_le_left, iSup_mono fun _ ↦ inf_le_right⟩)
  intro x ⟨hxW, hxP⟩; obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp P x).mp hxP
  have hmem := finset_sum_mem_invariant_submodule T P χ hχ hP W hW f.support f (fun α _ ↦ hf α) hxW
  rw [Finsupp.sum]
  exact Submodule.sum_mem _ fun α hα ↦ Submodule.mem_iSup_of_mem α ⟨hmem α hα, hf α⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} {d : ι → ℂ}

/-- When `A` has invertible complex determinant and `d i ≠ 0` for all `i`, the root-lattice
weight map `η ↦ (i ↦ μ i 0 - rootPairingScalar A d i η)` is injective. -/
theorem hwEigenvalue_injective (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hd : ∀ i, d i ≠ 0) (μ : ι → ℕ → ℂ) :
    Function.Injective (fun η : ι →₀ ℕ ↦ fun i : ι ↦ μ i 0 - rootPairingScalar A d i η) := by
  intro η₁ η₂ heq; let M : Matrix ι ι ℂ := Matrix.diagonal d * A.map (Int.cast : ℤ → ℂ)
  have hMdet : IsUnit M.det := by
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact IsUnit.mul (isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i)) hdet
  have hvec : M *ᵥ (fun j ↦ (η₁ j : ℂ)) = M *ᵥ (fun j ↦ (η₂ j : ℂ)) := funext fun i ↦ by
    have hsum : ∀ η : ι →₀ ℕ, (M *ᵥ (fun j ↦ (η j : ℂ))) i = rootPairingScalar A d i η := fun η ↦ by
      rw [rootPairingScalar_def, Matrix.mulVec, dotProduct]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Finset.sum_subset (Finset.subset_univ _)
        fun j _ hj ↦ by rw [Finsupp.notMem_support_iff.mp hj]; simp).symm
      simp only [M, Matrix.diagonal_mul, Matrix.map_apply]; ring
    rw [hsum η₁, hsum η₂, sub_right_injective (congrFun heq i)]
  have hmul := congrArg (M⁻¹ *ᵥ ·) hvec
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hMdet, Matrix.one_mulVec] at hmul
  exact Finsupp.ext fun j ↦ Nat.cast_injective (congrFun hmul j)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V]
  [IsScalarTower ℂ (Yangian A d) V]

private def hGenZeroEnd (i : ι) : Module.End ℂ V :=
  { toFun := (hGen A d i 0 • ·), map_add' := smul_add _, map_smul' := yangian_smul_complex_smul _ }

/-- The root-lattice graded pieces `hwWeightPiece A d v η` are mutually independent whenever
`A` has invertible complex determinant and `d i ≠ 0` for all `i`. -/
theorem iSupIndep_hwWeightPiece (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det) (hd : ∀ i, d i ≠ 0)
    {μ : ι → ℕ → ℂ} {v : V} (hv0 : ∀ i, hGen A d i 0 • v = μ i 0 • v) :
    iSupIndep (hwWeightPiece A d v) :=
  iSupIndep_of_eigenspaces (hGenZeroEnd (A := A) (d := d) (V := V)) (hwWeightPiece A d v)
    (fun η i ↦ μ i 0 - rootPairingScalar A d i η) (hwEigenvalue_injective hdet hd μ)
    (fun _ _ hu i ↦ hGen_zero_smul_of_mem_hwWeightPiece hv0 hu i)

/-- Every `Yangian A d`-submodule of a cyclic Cartan-eigenvector module annihilated by all
raising generators is graded with respect to `hwWeightPiece A d v`. -/
theorem submodule_eq_iSup_inf_hwWeightPiece
    (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det) (hd : ∀ i, d i ≠ 0) {μ : ι → ℕ → ℂ} {v : V}
    (hh : ∀ i r, hGen A d i r • v = μ i r • v) (hp : ∀ i r, xPos A d i r • v = 0)
    (hgen : Submodule.span (Yangian A d) {v} = ⊤) (W : Submodule (Yangian A d) V) :
    W.restrictScalars ℂ = ⨆ η : ι →₀ ℕ, W.restrictScalars ℂ ⊓ hwWeightPiece A d v η := by
  have hinf := inf_iSup_of_eigenspaces (hGenZeroEnd (A := A) (d := d) (V := V))
    (hwWeightPiece A d v) (fun η i ↦ μ i 0 - rootPairingScalar A d i η)
    (hwEigenvalue_injective hdet hd μ)
    (fun _ _ hu i ↦ hGen_zero_smul_of_mem_hwWeightPiece (fun j ↦ hh j 0) hu i)
    (W.restrictScalars ℂ) (fun i u hu ↦ W.smul_mem (hGen A d i 0) hu)
  rwa [iSup_hwWeightPiece_eq_top hh hp hgen, inf_top_eq] at hinf

/-- Uniqueness of vacuum vectors in an irreducible highest-weight module: if
`w ∈ hwWeightPiece A d v η` is nonzero and annihilated by all `X⁺_{i, r}`, then `η = 0` and
`w ∈ ℂ ∙ v`. -/
theorem eq_zero_and_mem_span_of_vacuum_of_isSimpleModule
    (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det) (hd : ∀ i, d i ≠ 0)
    [IsSimpleModule (Yangian A d) V] {μ : ι → ℕ → ℂ} {v : V} (hv : IsHighestWeightVector A d μ v)
    {η : ι →₀ ℕ} {w : V} (hw_piece : w ∈ hwWeightPiece A d v η)
    (hw_ne : w ≠ 0) (hw_vac : ∀ i r, xPos A d i r • w = 0) : η = 0 ∧ w ∈ ℂ ∙ v := by
  have hN_top : Submodule.span (Yangian A d) {w} = ⊤ :=
    (eq_bot_or_eq_top (Submodule.span (Yangian A d) {w})).resolve_left fun hbot ↦
      hw_ne ((Submodule.mem_bot (Yangian A d)).mp (hbot ▸ Submodule.subset_span rfl))
  have hN_le := span_vacuum_le_shifted_hwWeightPiece hv.1.2.1 hw_piece hw_vac
  have hη0 : η = 0 := by
    by_contra hηne
    have hv_mem : v ∈ ⨆ ξ : ι →₀ ℕ, hwWeightPiece A d v (η + ξ) :=
      hN_le (hN_top ▸ Submodule.mem_top)
    have hle : (⨆ ξ : ι →₀ ℕ, hwWeightPiece A d v (η + ξ)) ≤
        ⨆ (ζ : ι →₀ ℕ) (_ : ζ ≠ 0), hwWeightPiece A d v ζ :=
      iSup_le fun ξ ↦ le_iSup₂_of_le (η + ξ) (fun h0 ↦ hηne (add_eq_zero.mp h0).1) le_rfl
    have hdisj := iSupIndep_hwWeightPiece hdet hd (fun i ↦ hv.1.2.1 i 0) 0
    exact hv.1.1 <| (Submodule.mem_bot ℂ).mp
      (hdisj.le_bot ⟨mem_hwWeightPiece_zero v, hle hv_mem⟩)
  exact ⟨hη0, by rwa [hη0, hwWeightPiece_zero] at hw_piece⟩

/-- Primitive uniqueness in an irreducible highest-weight module: any primitive vector in
`hwWeightPiece A d v η` has `η = 0` and lies in `ℂ ∙ v`. -/
theorem eq_zero_and_mem_span_of_isPrimitive_of_isSimpleModule
    (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det) (hd : ∀ i, d i ≠ 0)
    [IsSimpleModule (Yangian A d) V] {μ ν : ι → ℕ → ℂ} {v : V} (hv : IsHighestWeightVector A d μ v)
    {η : ι →₀ ℕ} {w : V} (hw_piece : w ∈ hwWeightPiece A d v η)
    (hw_prim : IsPrimitiveVector A d ν w) : η = 0 ∧ w ∈ ℂ ∙ v :=
  eq_zero_and_mem_span_of_vacuum_of_isSimpleModule hdet hd hv hw_piece hw_prim.1 hw_prim.2.2
end WeightIndependence
end RootLatticeGrading

section RankOneSubmodule
variable {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ) (i : ι) (hAii : A i i = 2) (hdi : d i ≠ 0)
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V]
  [IsScalarTower ℂ (Yangian A d) V]

/-- The rank-one cyclic subspace $Y_i v = \mathrm{embedSl2}(Y(\mathfrak{sl}_2)) \cdot v \subseteq V$
generated by `v` under the `YangianSl2` subalgebra associated to vertex `i`. -/
noncomputable def sl2CyclicSubmodule (v : V) : Submodule ℂ V where
  carrier := {w : V | ∃ y : YangianSl2, embedSl2 A d i hAii hdi y • v = w}
  add_mem' := by rintro _ _ ⟨y₁, rfl⟩ ⟨y₂, rfl⟩; exact ⟨y₁ + y₂, by rw [map_add, add_smul]⟩
  zero_mem' := ⟨0, by rw [map_zero, zero_smul]⟩
  smul_mem' := by rintro c _ ⟨y, rfl⟩; exact ⟨c • y, by rw [map_smul, smul_assoc]⟩

theorem sl2CyclicSubmodule_def (v : V) :
    (sl2CyclicSubmodule A d i hAii hdi v : Set V) =
      {w : V | ∃ y : YangianSl2, embedSl2 A d i hAii hdi y • v = w} := by rfl

@[simp] theorem mem_sl2CyclicSubmodule_iff {v w : V} :
    w ∈ sl2CyclicSubmodule A d i hAii hdi v ↔
      ∃ y : YangianSl2, embedSl2 A d i hAii hdi y • v = w := by rfl

/-- The canonical `YangianSl2`-module structure on `sl2CyclicSubmodule A d i hAii hdi v`. -/
noncomputable instance instModuleYangianSl2Cyclic (v : V) :
    Module YangianSl2 (sl2CyclicSubmodule A d i hAii hdi v) where
  smul y w := ⟨embedSl2 A d i hAii hdi y • w.val, by
    obtain ⟨y', hy'⟩ := w.property; exact ⟨y * y', by rw [map_mul, mul_smul, hy']⟩⟩
  one_smul w := Subtype.ext (by change embedSl2 A d i hAii hdi 1 • w.val = w.val; simp)
  mul_smul y₁ y₂ w := Subtype.ext (by
    change embedSl2 A d i hAii hdi (y₁ * y₂) • w.val = _; rw [map_mul, mul_smul]; rfl)
  smul_zero y := Subtype.ext (by change embedSl2 A d i hAii hdi y • (0 : V) = 0; simp)
  smul_add y w₁ w₂ := Subtype.ext (by
    change embedSl2 A d i hAii hdi y • (w₁.val + w₂.val) = _; rw [smul_add]; rfl)
  add_smul y₁ y₂ w := Subtype.ext (by
    change embedSl2 A d i hAii hdi (y₁ + y₂) • w.val = _; rw [map_add, add_smul]; rfl)
  zero_smul w := Subtype.ext (by change embedSl2 A d i hAii hdi 0 • w.val = 0; simp)

/-- Scalar-tower compatibility between `ℂ` and `YangianSl2` on `sl2CyclicSubmodule`. -/
instance instIsScalarTowerYangianSl2Cyclic (v : V) :
    IsScalarTower ℂ YangianSl2 (sl2CyclicSubmodule A d i hAii hdi v) where
  smul_assoc c y w := Subtype.ext (by
    change embedSl2 A d i hAii hdi (c • y) • w.val = c • (embedSl2 A d i hAii hdi y • w.val)
    rw [map_smul, smul_assoc])

@[simp] theorem coe_smul_sl2CyclicSubmodule {v : V} (y : YangianSl2)
    (w : sl2CyclicSubmodule A d i hAii hdi v) :
    (y • w).val = embedSl2 A d i hAii hdi y • w.val := rfl

/-- The canonical cyclic generator `v` viewed in `sl2CyclicSubmodule A d i hAii hdi v`. -/
noncomputable def sl2CyclicGen (v : V) : sl2CyclicSubmodule A d i hAii hdi v := ⟨v, ⟨1, by simp⟩⟩

@[simp] theorem coe_sl2CyclicGen (v : V) : (sl2CyclicGen A d i hAii hdi v).val = v := by rfl

/-- `sl2CyclicGen A d i hAii hdi v` is a highest-weight vector for `YangianSl2` of rescaled
weight `r ↦ (d i)⁻¹ ^ (r + 1) * μ i r`. -/
theorem isHighestWeightVector_sl2CyclicGen {μ : ι → ℕ → ℂ} {v : V}
    (hv : IsPrimitiveVector A d μ v) :
    IsHighestWeightVector sl2Cartan sl2Symm (fun _ r ↦ (d i)⁻¹ ^ (r + 1) * μ i r)
      (sl2CyclicGen A d i hAii hdi v) := by
  refine ⟨⟨fun h ↦ hv.1 (congrArg Subtype.val h), ?_, ?_⟩, ?_⟩
  · intro ⟨⟩ r; apply Subtype.ext
    rw [← sl2H_def, coe_smul_sl2CyclicSubmodule, coe_sl2CyclicGen, Submodule.coe_smul,
      coe_sl2CyclicGen, embedSl2_sl2H, smul_assoc, hv.2.1 i r, smul_smul]
  · intro ⟨⟩ r; apply Subtype.ext
    rw [← sl2E_def, coe_smul_sl2CyclicSubmodule, coe_sl2CyclicGen, ZeroMemClass.coe_zero,
      embedSl2_sl2E, smul_assoc, hv.2.2 i r, smul_zero]
  · rw [eq_top_iff]; rintro ⟨w, y, hy⟩ _; exact Submodule.mem_span_singleton.mpr ⟨y, Subtype.ext hy⟩

/-- The rank-one cyclic submodule `Y_i v` is a highest-weight `YangianSl2`-module of rescaled
weight `r ↦ (d i)⁻¹ ^ (r + 1) * μ i r`. -/
theorem isHighestWeightModule_sl2CyclicSubmodule {μ : ι → ℕ → ℂ} {v : V}
    (hv : IsPrimitiveVector A d μ v) :
    IsHighestWeightModule sl2Cartan sl2Symm (sl2CyclicSubmodule A d i hAii hdi v)
      (fun _ r ↦ (d i)⁻¹ ^ (r + 1) * μ i r) :=
  ⟨sl2CyclicGen A d i hAii hdi v, isHighestWeightVector_sl2CyclicGen A d i hAii hdi hv⟩

private theorem embedSl2_smul_mem_hwWeightPiece_of_isNegWord {v : V}
    {η : Unit →₀ ℕ} {x : YangianSl2} (hx : IsNegWord sl2Cartan sl2Symm η x) :
    embedSl2 A d i hAii hdi x • v ∈ hwWeightPiece A d v (Finsupp.single i (η ())) := by
  induction hx with
  | one =>
    simp only [map_one, one_smul, FunLike.coe_zero, Pi.zero_apply, Finsupp.single_zero]
    exact mem_hwWeightPiece_zero v
  | @cons u r η' z' _ ih =>
    cases u
    have hmul : embedSl2 A d i hAii hdi (xNeg sl2Cartan sl2Symm () r * z') • v =
        ((d i)⁻¹ ^ r * (Complex.sqrt (d i))⁻¹) •
          (xNeg A d i r • (embedSl2 A d i hAii hdi z' • v)) := by
      rw [← sl2F_def, map_mul, mul_smul, embedSl2_sl2F, smul_assoc]
    rw [hmul, add_apply, Finsupp.single_eq_same, Finsupp.single_add]
    exact Submodule.smul_mem _ _ (xNeg_smul_mem_hwWeightPiece ih i r)

private theorem coe_mem_hwWeightPiece_of_sl2_mem_hwWeightPiece {v : V} {k : ℕ}
    {u : sl2CyclicSubmodule A d i hAii hdi v}
    (hu : u ∈ hwWeightPiece sl2Cartan sl2Symm (sl2CyclicGen A d i hAii hdi v)
      (Finsupp.single () k)) : u.val ∈ hwWeightPiece A d v (Finsupp.single i k) := by
  rw [mem_hwWeightPiece_iff] at hu; obtain ⟨y, hy, rfl⟩ := hu
  rw [coe_smul_sl2CyclicSubmodule, coe_sl2CyclicGen]; rw [negWeightSpan_def] at hy
  exact Submodule.span_induction (p := fun x _ ↦
    embedSl2 A d i hAii hdi x • v ∈ hwWeightPiece A d v (Finsupp.single i k))
    (fun _ hx ↦ by
      simpa only [Finsupp.single_eq_same] using
        embedSl2_smul_mem_hwWeightPiece_of_isNegWord A d i hAii hdi hx) (by simp)
    (fun _ _ _ _ ih₁ ih₂ ↦ by
      rw [map_add (embedSl2 A d i hAii hdi), add_smul]; exact Submodule.add_mem _ ih₁ ih₂)
    (fun c _ _ ih ↦ by
      rw [map_smul (embedSl2 A d i hAii hdi), smul_assoc]; exact Submodule.smul_mem _ c ih) hy

/-- Irreducibility of the rank-one cyclic submodule $Y_i v$: if `V` is an irreducible
highest-weight `Yangian A d`-module with highest-weight vector `v`, then `Y_i v` is an
irreducible `YangianSl2`-module. -/
theorem isSimpleModule_sl2CyclicSubmodule [Fintype ι] [DecidableEq ι]
    (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det) (hd : ∀ j, d j ≠ 0)
    [IsSimpleModule (Yangian A d) V] {μ : ι → ℕ → ℂ} {v : V} (hv : IsHighestWeightVector A d μ v) :
    IsSimpleModule YangianSl2 (sl2CyclicSubmodule A d i hAii hdi v) := by
  classical
  let W := sl2CyclicSubmodule A d i hAii hdi v
  have hg := isHighestWeightVector_sl2CyclicGen A d i hAii hdi hv.1
  have _ : Nontrivial (Submodule YangianSl2 W) :=
    ⟨⟨⊥, ⊤, fun h ↦ hg.1.1 ((Submodule.mem_bot YangianSl2).mp (h ▸ Submodule.mem_top))⟩⟩
  refine { eq_bot_or_eq_top := fun N ↦ ?_ }; by_cases hbot : N = ⊥
  · exact Or.inl hbot
  · right
    have hgrad := submodule_eq_iSup_inf_hwWeightPiece isUnit_det_sl2Cartan (fun _ ↦ one_ne_zero)
      hg.1.2.1 hg.1.2.2 hg.2 N
    have hex_k : ∃ k : ℕ, ∃ u : W, u ≠ 0 ∧ u ∈ N ∧
        u ∈ hwWeightPiece sl2Cartan sl2Symm (sl2CyclicGen A d i hAii hdi v)
          (Finsupp.single () k) := by
      by_contra hnone; push Not at hnone; apply hbot; rw [eq_bot_iff]; intro u hu
      have hu' : u ∈ ⨆ η : Unit →₀ ℕ, N.restrictScalars ℂ ⊓
          hwWeightPiece sl2Cartan sl2Symm (sl2CyclicGen A d i hAii hdi v) η := hgrad ▸ hu
      have hle_bot : (⨆ η : Unit →₀ ℕ, N.restrictScalars ℂ ⊓
          hwWeightPiece sl2Cartan sl2Symm (sl2CyclicGen A d i hAii hdi v) η) ≤ ⊥ :=
        iSup_le fun η x ⟨hxN, hxP⟩ ↦ by
          have hη : η = Finsupp.single () (η ()) := Finsupp.ext fun ⟨⟩ ↦ by simp
          by_contra hx0; exact hnone (η ()) x hx0 hxN (hη ▸ hxP)
      exact (Submodule.mem_bot YangianSl2).mpr ((Submodule.mem_bot ℂ).mp (hle_bot hu'))
    obtain ⟨u, hu_ne, hu_N, hu_piece⟩ := Nat.find_spec hex_k
    have hu_val_piece := coe_mem_hwWeightPiece_of_sl2_mem_hwWeightPiece A d i hAii hdi hu_piece
    have hu_val_vac : ∀ j r, xPos A d j r • u.val = 0 := fun j r ↦ by
      by_cases hji : j = i
      · subst hji
        have hcoeff_ne : (d j)⁻¹ ^ r * (Complex.sqrt (d j))⁻¹ ≠ 0 :=
          mul_ne_zero (pow_ne_zero r (inv_ne_zero hdi)) (inv_ne_zero (complex_sqrt_ne_zero hdi))
        have hsl2_zero : sl2E r • u = 0 := by
          cases hk : Nat.find hex_k with
          | zero =>
            rw [hk] at hu_piece; rw [sl2E_def]
            exact xPos_smul_eq_zero_of_apply_eq_zero hg.1.2.1 hg.1.2.2 hu_piece (by simp) r
          | succ k' =>
            rw [hk] at hu_piece
            have hmem := xPos_smul_mem_hwWeightPiece hg.1.2.1 hg.1.2.2 hu_piece
              (i := ()) (by simp) r
            rw [← sl2E_def] at hmem
            have hsub : Finsupp.single () (k' + 1) - Finsupp.single () 1 =
                Finsupp.single () k' := Finsupp.ext fun ⟨⟩ ↦ by simp
            by_contra hne0
            exact Nat.find_min hex_k (by omega : k' < Nat.find hex_k)
              ⟨sl2E r • u, hne0, N.smul_mem (sl2E r) hu_N, hsub ▸ hmem⟩
        have hval := congrArg Subtype.val hsl2_zero
        change embedSl2 A d j hAii hdi (sl2E r) • u.val = 0 at hval
        rw [embedSl2_sl2E, smul_assoc] at hval
        have hinv := congrArg (((d j)⁻¹ ^ r * (Complex.sqrt (d j))⁻¹)⁻¹ • ·) hval
        simpa only [smul_smul, inv_mul_cancel₀ hcoeff_ne, one_smul, smul_zero] using hinv
      · exact xPos_smul_eq_zero_of_apply_eq_zero hv.1.2.1 hv.1.2.2 hu_val_piece
          (Finsupp.single_eq_of_ne hji) r
    have ⟨_, hu_span⟩ := eq_zero_and_mem_span_of_vacuum_of_isSimpleModule hdet hd hv
      hu_val_piece (fun h0 ↦ hu_ne (Subtype.ext h0)) hu_val_vac
    obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hu_span
    have hα_ne : α ≠ 0 := fun h0 ↦ hu_ne (Subtype.ext (by rw [h0, zero_smul] at hα; exact hα.symm))
    have hg_eq : sl2CyclicGen A d i hAii hdi v = algebraMap ℂ YangianSl2 α⁻¹ • u :=
      Subtype.ext <| by
        rw [algebraMap_smul]; change v = α⁻¹ • u.val
        rw [← hα, smul_smul, inv_mul_cancel₀ hα_ne, one_smul]
    rw [eq_top_iff, ← hg.2, Submodule.span_singleton_le_iff_mem, hg_eq]
    exact N.smul_mem _ hu_N
end RankOneSubmodule

section VermaAndUniqueness
variable {ι : Type*} (A : Matrix ι ι ℤ) (d : ι → ℂ)

/-- The left ideal of `Yangian A d` generated by all `X⁺_{i, r}` and `H_{i, r} - μ i r`. -/
def vermaLeftIdeal (μ : ι → ℕ → ℂ) : Submodule (Yangian A d) (Yangian A d) :=
  Submodule.span (Yangian A d) ({x | ∃ i r, x = xPos A d i r} ∪
    {x | ∃ i r, x = hGen A d i r - algebraMap ℂ (Yangian A d) (μ i r)})

theorem vermaLeftIdeal_def (μ : ι → ℕ → ℂ) :
    vermaLeftIdeal A d μ = Submodule.span (Yangian A d) ({x | ∃ i r, x = xPos A d i r} ∪
      {x | ∃ i r, x = hGen A d i r - algebraMap ℂ (Yangian A d) (μ i r)}) := by rfl

/-- The Verma module $M(\mu) = Y(\mathfrak{g}) / I_\mu$ of highest weight `μ`. -/
@[expose] def VermaModule (μ : ι → ℕ → ℂ) : Type _ := Yangian A d ⧸ vermaLeftIdeal A d μ

/-- Additive group structure on `VermaModule A d μ`. -/
instance instAddCommGroupVermaModule (μ : ι → ℕ → ℂ) : AddCommGroup (VermaModule A d μ) :=
  inferInstanceAs (AddCommGroup (Yangian A d ⧸ vermaLeftIdeal A d μ))

/-- `Yangian A d`-module structure on `VermaModule A d μ`. -/
instance instModuleYangianVermaModule (μ : ι → ℕ → ℂ) :
    Module (Yangian A d) (VermaModule A d μ) :=
  inferInstanceAs (Module (Yangian A d) (Yangian A d ⧸ vermaLeftIdeal A d μ))

/-- Complex vector space structure on `VermaModule A d μ`. -/
instance instModuleComplexVermaModule (μ : ι → ℕ → ℂ) : Module ℂ (VermaModule A d μ) :=
  inferInstanceAs (Module ℂ (Yangian A d ⧸ vermaLeftIdeal A d μ))

/-- Scalar-tower compatibility between `ℂ` and `Yangian A d` on `VermaModule A d μ`. -/
instance instIsScalarTowerVermaModule (μ : ι → ℕ → ℂ) :
    IsScalarTower ℂ (Yangian A d) (VermaModule A d μ) :=
  inferInstanceAs (IsScalarTower ℂ (Yangian A d) (Yangian A d ⧸ vermaLeftIdeal A d μ))

/-- The canonical cyclic generator `1 + I_μ` of `VermaModule A d μ`. -/
def vermaGen (μ : ι → ℕ → ℂ) : VermaModule A d μ := Submodule.Quotient.mk (1 : Yangian A d)

theorem vermaGen_def (μ : ι → ℕ → ℂ) :
    vermaGen A d μ = Submodule.Quotient.mk (1 : Yangian A d) := by rfl

@[simp] theorem xPos_smul_vermaGen (μ : ι → ℕ → ℂ) (i : ι) (r : ℕ) :
    xPos A d i r • vermaGen A d μ = 0 := by
  change (Submodule.Quotient.mk (xPos A d i r * 1) : Yangian A d ⧸ vermaLeftIdeal A d μ) = 0
  rw [mul_one, Submodule.Quotient.mk_eq_zero]; exact Submodule.subset_span (Or.inl ⟨i, r, rfl⟩)

@[simp] theorem hGen_smul_vermaGen (μ : ι → ℕ → ℂ) (i : ι) (r : ℕ) :
    hGen A d i r • vermaGen A d μ = μ i r • vermaGen A d μ := by
  rw [← sub_eq_zero, ← algebraMap_smul (Yangian A d) (μ i r), ← sub_smul]
  change (Submodule.Quotient.mk
    ((hGen A d i r - algebraMap ℂ (Yangian A d) (μ i r)) * 1) :
      Yangian A d ⧸ vermaLeftIdeal A d μ) = 0
  rw [mul_one, Submodule.Quotient.mk_eq_zero]; exact Submodule.subset_span (Or.inr ⟨i, r, rfl⟩)

/-- `vermaGen A d μ` generates `VermaModule A d μ` over `Yangian A d`. -/
theorem span_vermaGen_eq_top (μ : ι → ℕ → ℂ) :
    Submodule.span (Yangian A d) {vermaGen A d μ} = ⊤ := by
  rw [eq_top_iff]; intro w _
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (vermaLeftIdeal A d μ) w
  exact Submodule.mem_span_singleton.mpr ⟨y, by
    change (Submodule.Quotient.mk (y * 1) : Yangian A d ⧸ vermaLeftIdeal A d μ) = _; rw [mul_one]⟩

section VermaUniversal
variable {A d} {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V]
  [IsScalarTower ℂ (Yangian A d) V]

/-- Universal property of `VermaModule A d μ`: any `v : V` with `H_{i, r} • v = μ i r • v` and
`X⁺_{i, r} • v = 0` induces `VermaModule A d μ →ₗ[Yangian A d] V` sending `vermaGen A d μ ↦ v`. -/
def vermaLift {μ : ι → ℕ → ℂ} (v : V)
    (hh : ∀ i r, hGen A d i r • v = μ i r • v) (hp : ∀ i r, xPos A d i r • v = 0) :
    VermaModule A d μ →ₗ[Yangian A d] V :=
  Submodule.liftQ (vermaLeftIdeal A d μ) (LinearMap.toSpanSingleton (Yangian A d) V v) <| by
    rw [vermaLeftIdeal_def, Submodule.span_le]; rintro x (⟨i, r, rfl⟩ | ⟨i, r, rfl⟩)
    · exact hp i r
    · change (hGen A d i r - algebraMap ℂ (Yangian A d) (μ i r)) • v = 0
      rw [sub_smul, algebraMap_smul, hh i r, sub_self]

@[simp] theorem vermaLift_vermaGen {μ : ι → ℕ → ℂ} (v : V)
    (hh : ∀ i r, hGen A d i r • v = μ i r • v) (hp : ∀ i r, xPos A d i r • v = 0) :
    vermaLift v hh hp (vermaGen A d μ) = v := one_smul (Yangian A d) v

/-- Uniqueness of `vermaLift` among `Yangian A d`-linear maps sending `vermaGen A d μ ↦ v`. -/
theorem vermaLift_unique {μ : ι → ℕ → ℂ} (v : V)
    (hh : ∀ i r, hGen A d i r • v = μ i r • v) (hp : ∀ i r, xPos A d i r • v = 0)
    (f : VermaModule A d μ →ₗ[Yangian A d] V) (hf : f (vermaGen A d μ) = v) :
    f = vermaLift v hh hp := by
  ext w; obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp
    ((span_vermaGen_eq_top A d μ) ▸ Submodule.mem_top (x := w))
  rw [map_smul, map_smul, hf, vermaLift_vermaGen]

/-- `vermaLift` is surjective whenever `v` generates `V` over `Yangian A d`. -/
theorem vermaLift_surjective {μ : ι → ℕ → ℂ} {v : V}
    (hh : ∀ i r, hGen A d i r • v = μ i r • v) (hp : ∀ i r, xPos A d i r • v = 0)
    (hgen : Submodule.span (Yangian A d) {v} = ⊤) :
    Function.Surjective (vermaLift v hh hp) := fun w ↦ by
  obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp (hgen ▸ Submodule.mem_top (x := w))
  exact ⟨y • vermaGen A d μ, by rw [map_smul, vermaLift_vermaGen]⟩

/-- Existence of a primitive vector of weight `μ` implies `vermaGen A d μ ≠ 0`. -/
theorem vermaGen_ne_zero_of_isPrimitiveVector {μ : ι → ℕ → ℂ} {v : V}
    (hv : IsPrimitiveVector A d μ v) : vermaGen A d μ ≠ 0 := fun h0 ↦
  hv.1 (by rw [← vermaLift_vermaGen v hv.2.1 hv.2.2, h0, map_zero])

/-- Whenever `vermaGen A d μ ≠ 0`, `vermaGen A d μ` is a highest-weight vector of weight `μ`. -/
theorem isHighestWeightVector_vermaGen {μ : ι → ℕ → ℂ} (hne : vermaGen A d μ ≠ 0) :
    IsHighestWeightVector A d μ (vermaGen A d μ) :=
  ⟨⟨hne, hGen_smul_vermaGen A d μ, xPos_smul_vermaGen A d μ⟩, span_vermaGen_eq_top A d μ⟩
end VermaUniversal

/-- The supremum of all proper submodules of `VermaModule A d μ` (not containing `vermaGen`). -/
def maxProperSubmodule (μ : ι → ℕ → ℂ) : Submodule (Yangian A d) (VermaModule A d μ) :=
  sSup {N : Submodule (Yangian A d) (VermaModule A d μ) | vermaGen A d μ ∉ N}

theorem maxProperSubmodule_def (μ : ι → ℕ → ℂ) :
    maxProperSubmodule A d μ =
      sSup {N : Submodule (Yangian A d) (VermaModule A d μ) | vermaGen A d μ ∉ N} := by rfl

/-- The canonical irreducible quotient $L(\mu) = M(\mu) / N_{\max}(\mu)$ of the Verma module. -/
@[expose] def IrreducibleQuot (μ : ι → ℕ → ℂ) : Type _ :=
  VermaModule A d μ ⧸ maxProperSubmodule A d μ

/-- Additive group structure on `IrreducibleQuot A d μ`. -/
instance instAddCommGroupIrreducibleQuot (μ : ι → ℕ → ℂ) :
    AddCommGroup (IrreducibleQuot A d μ) :=
  inferInstanceAs (AddCommGroup (VermaModule A d μ ⧸ maxProperSubmodule A d μ))

/-- `Yangian A d`-module structure on `IrreducibleQuot A d μ`. -/
instance instModuleYangianIrreducibleQuot (μ : ι → ℕ → ℂ) :
    Module (Yangian A d) (IrreducibleQuot A d μ) :=
  inferInstanceAs (Module (Yangian A d) (VermaModule A d μ ⧸ maxProperSubmodule A d μ))

/-- Complex vector space structure on `IrreducibleQuot A d μ`. -/
instance instModuleComplexIrreducibleQuot (μ : ι → ℕ → ℂ) : Module ℂ (IrreducibleQuot A d μ) :=
  inferInstanceAs (Module ℂ (VermaModule A d μ ⧸ maxProperSubmodule A d μ))

/-- Scalar-tower compatibility between `ℂ` and `Yangian A d` on `IrreducibleQuot A d μ`. -/
instance instIsScalarTowerIrreducibleQuot (μ : ι → ℕ → ℂ) :
    IsScalarTower ℂ (Yangian A d) (IrreducibleQuot A d μ) :=
  inferInstanceAs (IsScalarTower ℂ (Yangian A d) (VermaModule A d μ ⧸ maxProperSubmodule A d μ))

/-- The canonical highest-weight generator of `IrreducibleQuot A d μ`. -/
def irreducibleQuotGen (μ : ι → ℕ → ℂ) : IrreducibleQuot A d μ :=
  Submodule.Quotient.mk (vermaGen A d μ)

theorem irreducibleQuotGen_def (μ : ι → ℕ → ℂ) :
    irreducibleQuotGen A d μ = Submodule.Quotient.mk (vermaGen A d μ) := by rfl

section IrreducibleQuotProperties
variable {A d} [Fintype ι] [DecidableEq ι]

/-- When `vermaGen A d μ ≠ 0` (under invertible `A` and `∀ i, d i ≠ 0`), `maxProperSubmodule A d μ`
does not contain `vermaGen A d μ`. -/
theorem vermaGen_notMem_maxProperSubmodule
    (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det) (hd : ∀ i, d i ≠ 0)
    {μ : ι → ℕ → ℂ} (hne : vermaGen A d μ ≠ 0) :
    vermaGen A d μ ∉ maxProperSubmodule A d μ := by
  let g := vermaGen A d μ
  have hmax_le : (maxProperSubmodule A d μ).restrictScalars ℂ ≤
      ⨆ (η : ι →₀ ℕ) (_ : η ≠ 0), hwWeightPiece A d g η := by
    rw [maxProperSubmodule_def, Submodule.restrictScalars_sSup, sSup_image]
    refine iSup₂_le fun N hgN ↦ ?_
    rw [submodule_eq_iSup_inf_hwWeightPiece hdet hd (hGen_smul_vermaGen A d μ)
      (xPos_smul_vermaGen A d μ) (span_vermaGen_eq_top A d μ) N]
    refine iSup_le fun η ↦ ?_
    by_cases hη : η = 0
    · subst hη; intro x ⟨hxN, hx0⟩; rw [hwWeightPiece_zero] at hx0
      obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hx0
      by_cases hα : α = 0
      · subst hα; simp
      · exfalso; apply hgN
        have h1 : algebraMap ℂ (Yangian A d) α⁻¹ • (α • g) ∈ N := N.smul_mem _ hxN
        rwa [algebraMap_smul, smul_smul, inv_mul_cancel₀ hα, one_smul] at h1
    · exact le_trans inf_le_right (le_iSup₂_of_le η hη le_rfl)
  intro hmem
  have hdisj := iSupIndep_hwWeightPiece hdet hd (fun i ↦ hGen_smul_vermaGen A d μ i 0) 0
  exact hne ((Submodule.mem_bot ℂ).mp (hdisj.le_bot ⟨mem_hwWeightPiece_zero g, hmax_le hmem⟩))

/-- `maxProperSubmodule A d μ` is the unique maximal proper submodule of `VermaModule A d μ`
whenever `vermaGen A d μ ≠ 0`. -/
theorem isCoatom_maxProperSubmodule (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hd : ∀ i, d i ≠ 0) {μ : ι → ℕ → ℂ} (hne : vermaGen A d μ ≠ 0) :
    IsCoatom (maxProperSubmodule A d μ) := by
  have hnotmem := vermaGen_notMem_maxProperSubmodule hdet hd hne
  refine ⟨fun htop ↦ hnotmem (htop ▸ Submodule.mem_top), fun N hlt ↦ ?_⟩
  by_contra hne_top
  exact hlt.not_ge (le_sSup ((submodule_lt_top_iff_not_mem
    (span_vermaGen_eq_top A d μ) N).mp (lt_top_iff_ne_top.mpr hne_top)))

/-- `IrreducibleQuot A d μ` is irreducible whenever `vermaGen A d μ ≠ 0`. -/
theorem isSimpleModule_irreducibleQuot (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hd : ∀ i, d i ≠ 0) {μ : ι → ℕ → ℂ} (hne : vermaGen A d μ ≠ 0) :
    IsSimpleModule (Yangian A d) (IrreducibleQuot A d μ) :=
  isSimpleModule_iff_isCoatom.mpr (isCoatom_maxProperSubmodule hdet hd hne)

/-- `irreducibleQuotGen A d μ` is a highest-weight vector of weight `μ` when `vermaGen ≠ 0`. -/
theorem isHighestWeightVector_irreducibleQuotGen (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hd : ∀ i, d i ≠ 0) {μ : ι → ℕ → ℂ} (hne : vermaGen A d μ ≠ 0) :
    IsHighestWeightVector A d μ (irreducibleQuotGen A d μ) := by
  refine ⟨⟨fun h0 ↦ vermaGen_notMem_maxProperSubmodule hdet hd hne
    ((Submodule.Quotient.mk_eq_zero _).mp h0), ?_, ?_⟩, ?_⟩
  · intro i r; change Submodule.Quotient.mk (hGen A d i r • vermaGen A d μ) =
      Submodule.Quotient.mk (μ i r • vermaGen A d μ); rw [hGen_smul_vermaGen]
  · intro i r; change Submodule.Quotient.mk (xPos A d i r • vermaGen A d μ) = 0
    rw [xPos_smul_vermaGen, Submodule.Quotient.mk_zero]
  · rw [eq_top_iff]; intro w _
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective (maxProperSubmodule A d μ) w
    obtain ⟨y, rfl⟩ := Submodule.mem_span_singleton.mp
      ((span_vermaGen_eq_top A d μ) ▸ Submodule.mem_top (x := u))
    exact Submodule.mem_span_singleton.mpr ⟨y, rfl⟩

/-- `IrreducibleQuot A d μ` is a highest-weight module of weight `μ` when `vermaGen A d μ ≠ 0`. -/
theorem isHighestWeightModule_irreducibleQuot (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hd : ∀ i, d i ≠ 0) {μ : ι → ℕ → ℂ} (hne : vermaGen A d μ ≠ 0) :
    IsHighestWeightModule A d (IrreducibleQuot A d μ) μ :=
  ⟨irreducibleQuotGen A d μ, isHighestWeightVector_irreducibleQuotGen hdet hd hne⟩

section IrreducibleQuotEquiv
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian A d) V]
  [IsScalarTower ℂ (Yangian A d) V] [IsSimpleModule (Yangian A d) V]

/-- Canonical `Yangian A d`-linear isomorphism `IrreducibleQuot A d μ ≃ₗ[Yangian A d] V` to any
irreducible highest-weight module `V` with highest-weight vector `v` of weight `μ`. -/
noncomputable def irreducibleQuotEquiv (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hd : ∀ i, d i ≠ 0) {μ : ι → ℕ → ℂ} {v : V} (hv : IsHighestWeightVector A d μ v) :
    IrreducibleQuot A d μ ≃ₗ[Yangian A d] V :=
  let f : VermaModule A d μ →ₗ[Yangian A d] V := vermaLift v hv.1.2.1 hv.1.2.2
  have hsurj : Function.Surjective f := vermaLift_surjective hv.1.2.1 hv.1.2.2 hv.2
  have hne : vermaGen A d μ ≠ 0 := vermaGen_ne_zero_of_isPrimitiveVector hv.1
  have hker_eq : maxProperSubmodule A d μ = LinearMap.ker f := by
    have hsimple_q : IsSimpleModule (Yangian A d) (VermaModule A d μ ⧸ LinearMap.ker f) :=
      (f.quotKerEquivOfSurjective hsurj).isSimpleModule_iff.mpr inferInstance
    have hcoatom : IsCoatom (LinearMap.ker f) := isSimpleModule_iff_isCoatom.mp hsimple_q
    have hnotmem : vermaGen A d μ ∉ LinearMap.ker f := by
      rw [LinearMap.mem_ker]; simp only [f, vermaLift_vermaGen]; exact hv.1.1
    rcases eq_or_lt_of_le (le_sSup hnotmem : LinearMap.ker f ≤ maxProperSubmodule A d μ) with
      heq | hlt
    · exact heq.symm
    · exact ((isCoatom_maxProperSubmodule hdet hd hne).1 (hcoatom.2 _ hlt)).elim
  (Submodule.quotEquivOfEq (maxProperSubmodule A d μ) (LinearMap.ker f) hker_eq).trans
    (f.quotKerEquivOfSurjective hsurj)

@[simp] theorem irreducibleQuotEquiv_gen (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hd : ∀ i, d i ≠ 0) {μ : ι → ℕ → ℂ} {v : V} (hv : IsHighestWeightVector A d μ v) :
    irreducibleQuotEquiv hdet hd hv (irreducibleQuotGen A d μ) = v := by
  rw [irreducibleQuotGen_def]
  dsimp only [irreducibleQuotEquiv]
  erw [LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]
  exact vermaLift_vermaGen v hv.1.2.1 hv.1.2.2
end IrreducibleQuotEquiv

section IrreducibleUniqueness
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁] [Module (Yangian A d) V₁]
  [IsScalarTower ℂ (Yangian A d) V₁] [IsSimpleModule (Yangian A d) V₁]
  [AddCommGroup V₂] [Module ℂ V₂] [Module (Yangian A d) V₂]
  [IsScalarTower ℂ (Yangian A d) V₂] [IsSimpleModule (Yangian A d) V₂]

/-- Uniqueness up to explicit isomorphism: any two irreducible highest-weight `Yangian A d`-modules
of the same highest weight `μ` are `Yangian A d`-linearly isomorphic via `v₁ ↦ v₂`. -/
noncomputable def irreducibleHighestWeightEquiv (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hd : ∀ i, d i ≠ 0) {μ : ι → ℕ → ℂ} {v₁ : V₁} {v₂ : V₂}
    (hv₁ : IsHighestWeightVector A d μ v₁) (hv₂ : IsHighestWeightVector A d μ v₂) :
    V₁ ≃ₗ[Yangian A d] V₂ :=
  (irreducibleQuotEquiv hdet hd hv₁).symm.trans (irreducibleQuotEquiv hdet hd hv₂)

@[simp] theorem irreducibleHighestWeightEquiv_apply (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det)
    (hd : ∀ i, d i ≠ 0) {μ : ι → ℕ → ℂ} {v₁ : V₁} {v₂ : V₂}
    (hv₁ : IsHighestWeightVector A d μ v₁) (hv₂ : IsHighestWeightVector A d μ v₂) :
    irreducibleHighestWeightEquiv hdet hd hv₁ hv₂ v₁ = v₂ := by
  simp only [irreducibleHighestWeightEquiv, LinearEquiv.trans_apply]
  rw [(irreducibleQuotEquiv hdet hd hv₁).symm_apply_eq.mpr
    (irreducibleQuotEquiv_gen hdet hd hv₁).symm, irreducibleQuotEquiv_gen]

/-- Uniqueness of irreducible highest-weight `Yangian A d`-modules of a given highest weight `μ`. -/
theorem nonempty_linearEquiv_of_isHighestWeightModule
    (hdet : IsUnit (A.map (Int.cast : ℤ → ℂ)).det) (hd : ∀ i, d i ≠ 0) {μ : ι → ℕ → ℂ}
    (h₁ : IsHighestWeightModule A d V₁ μ) (h₂ : IsHighestWeightModule A d V₂ μ) :
    Nonempty (V₁ ≃ₗ[Yangian A d] V₂) := by
  obtain ⟨v₁, hv₁⟩ := h₁; obtain ⟨v₂, hv₂⟩ := h₂
  exact ⟨irreducibleHighestWeightEquiv hdet hd hv₁ hv₂⟩
end IrreducibleUniqueness
end IrreducibleQuotProperties
end VermaAndUniqueness

end Yangian
