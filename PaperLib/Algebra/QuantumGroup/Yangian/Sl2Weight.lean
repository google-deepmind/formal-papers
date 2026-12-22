/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.Yangian.Basic
public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# $h_0$-Weight Spaces and Weight Modules for $Y(\mathfrak{sl}_2)$

This module defines the Cartan $h_0$-weight space decomposition
$V_\mu = \{v \in V \mid h_0 \cdot v = \mu v\}$ of a left `YangianSl2`-module `V`
(`Yangian.sl2WeightSpace`), weight modules (`Yangian.IsSl2WeightModule`), lowest-weight modules
(`Yangian.IsSl2LowestWeightModule`), and the standard raising/lowering/Cartan weight-shift
lemmas (`Yangian.sl2H_mem_sl2WeightSpace`, `Yangian.sl2E_mem_sl2WeightSpace`,
`Yangian.sl2F_mem_sl2WeightSpace`).

Unlike `Yangian.weightSpace`, which requires simultaneous eigenvectors for all Cartan generators
`hGen i r`, `Yangian.sl2WeightSpace` grades `V` solely by eigenvalues of the degree-zero Cartan
element `sl2H 0`, matching the standard weight-module category over $\mathfrak{sl}_2 \subset
Y(\mathfrak{sl}_2)$.

## Main declarations

* `Yangian.sl2HZeroLinearMap`, `Yangian.sl2WeightSpace`, `Yangian.mem_sl2WeightSpace_iff`,
  `Yangian.sl2WeightSpace_eq_eigenspace`, `Yangian.sl2WeightSpace_iSupIndep`,
  `Yangian.sl2WeightSpace_disjoint_of_ne`: $h_0$-weight spaces and linear independence.
* `Yangian.IsSl2WeightModule`, `Yangian.isSl2WeightModule_iff`: direct-sum weight-module
  predicate $V = \bigoplus_{\mu \in \mathbb{C}} V_\mu$.
* `Yangian.IsSl2LowestWeightModule`, `Yangian.isSl2LowestWeightModule_iff`: lowest-weight
  $Y(\mathfrak{sl}_2)$-modules.
* `Yangian.sl2H_mem_sl2WeightSpace`, `Yangian.sl2E_mem_sl2WeightSpace`,
  `Yangian.sl2F_mem_sl2WeightSpace`: action of $h_k$, $e_k$, and $f_k$ on $V_\mu$.

## References

* Yikun Zhou, Yilan Tan, Limeng Xia, *Simple weight modules for Yangian
  $\operatorname{Y}(\mathfrak{sl}_{2})$*, arXiv:2207.04432 (2022) (source licensed under CC BY
  4.0).
-/

public section

universe u

namespace Yangian

private lemma sl2_smul_complex_smul {V : Type u} [AddCommGroup V] [Module ℂ V]
    [Module YangianSl2 V] [IsScalarTower ℂ YangianSl2 V] (y : YangianSl2) (c : ℂ) (v : V) :
    y • (c • v) = c • (y • v) := by
  rw [← algebraMap_smul YangianSl2 c v, ← mul_smul, ← Algebra.commutes, mul_smul,
    algebraMap_smul]

section ExplicitModule

variable (V : Type u) [AddCommGroup V] [Module ℂ V] [Module YangianSl2 V]
  [IsScalarTower ℂ YangianSl2 V]

/-- Left multiplication by `sl2H 0` as a `ℂ`-linear endomorphism of `V`. -/
def sl2HZeroLinearMap : V →ₗ[ℂ] V where
  toFun v := sl2H 0 • v
  map_add' u v := smul_add (sl2H 0) u v
  map_smul' c v := by
    simp only [RingHom.id_apply]
    exact sl2_smul_complex_smul (sl2H 0) c v

@[simp]
theorem sl2HZeroLinearMap_apply (v : V) : sl2HZeroLinearMap V v = sl2H 0 • v := by rfl

/-- The `μ`-weight space $V_\mu = \{v \in V \mid h_0 \cdot v = \mu v\}$ of a
`YangianSl2`-module `V`. -/
def sl2WeightSpace (μ : ℂ) : Submodule ℂ V :=
  Module.End.eigenspace (sl2HZeroLinearMap V) μ

theorem sl2WeightSpace_def (μ : ℂ) :
    sl2WeightSpace V μ = LinearMap.ker (sl2HZeroLinearMap V - μ • LinearMap.id) := by
  rw [sl2WeightSpace, Module.End.eigenspace_def, Module.End.one_eq_id]

theorem sl2WeightSpace_eq_eigenspace (μ : ℂ) :
    sl2WeightSpace V μ = Module.End.eigenspace (sl2HZeroLinearMap V) μ := by rfl

theorem sl2WeightSpace_iSupIndep : iSupIndep (sl2WeightSpace V) := by
  exact Module.End.eigenspaces_iSupIndep (sl2HZeroLinearMap V)

/-- A `YangianSl2`-module `V` is an $h_0$-weight module if $V = \bigoplus_{\mu \in \mathbb{C}}
V_\mu$. -/
def IsSl2WeightModule : Prop :=
  DirectSum.IsInternal (sl2WeightSpace V)

theorem isSl2WeightModule_iff :
    IsSl2WeightModule V ↔ DirectSum.IsInternal (sl2WeightSpace V) := by rfl

end ExplicitModule

section ImplicitModule

variable {V : Type u} [AddCommGroup V] [Module ℂ V] [Module YangianSl2 V]
  [IsScalarTower ℂ YangianSl2 V]

@[simp]
theorem mem_sl2WeightSpace_iff {μ : ℂ} {v : V} :
    v ∈ sl2WeightSpace V μ ↔ sl2H 0 • v = μ • v := by
  rw [sl2WeightSpace_eq_eigenspace, Module.End.mem_eigenspace_iff, sl2HZeroLinearMap_apply]

theorem sl2WeightSpace_disjoint_of_ne {μ ν : ℂ} (hne : μ ≠ ν) :
    Disjoint (sl2WeightSpace V μ) (sl2WeightSpace V ν) :=
  (sl2WeightSpace_iSupIndep V).pairwiseDisjoint hne

theorem sl2H_mem_sl2WeightSpace {μ : ℂ} {v : V}
    (hv : v ∈ sl2WeightSpace V μ) (k : ℕ) :
    sl2H k • v ∈ sl2WeightSpace V μ := by
  rw [mem_sl2WeightSpace_iff] at hv ⊢
  have hc := congr_arg (fun a : YangianSl2 ↦ a • v) (sl2H_comm 0 k)
  simp only [mul_smul] at hc
  rw [hc, hv, sl2_smul_complex_smul]

theorem sl2E_mem_sl2WeightSpace {μ : ℂ} {v : V}
    (hv : v ∈ sl2WeightSpace V μ) (k : ℕ) :
    sl2E k • v ∈ sl2WeightSpace V (μ + 2) := by
  rw [mem_sl2WeightSpace_iff] at hv ⊢
  have hc := congr_arg (fun a : YangianSl2 ↦ a • v) (sl2H_zero_comm_sl2E k)
  simp only [sub_smul, mul_smul] at hc
  rw [hv, sl2_smul_complex_smul, sub_eq_iff_eq_add] at hc
  rw [hc, add_smul, two_smul, two_smul, add_comm, add_smul]

theorem sl2F_mem_sl2WeightSpace {μ : ℂ} {v : V}
    (hv : v ∈ sl2WeightSpace V μ) (k : ℕ) :
    sl2F k • v ∈ sl2WeightSpace V (μ - 2) := by
  rw [mem_sl2WeightSpace_iff] at hv ⊢
  have hc := congr_arg (fun a : YangianSl2 ↦ a • v) (sl2H_zero_comm_sl2F k)
  simp only [sub_smul, mul_smul, neg_smul] at hc
  rw [hv, sl2_smul_complex_smul, sub_eq_iff_eq_add] at hc
  rw [hc, sub_smul, two_smul, two_smul, sub_eq_neg_add]
  simp only [add_smul]

end ImplicitModule

section LowestWeight

/-- A `YangianSl2`-module `V` is a lowest-weight module of weight `ν : ℕ → ℂ` if it is generated
by a nonzero vector annihilated by all `sl2F k` on which `sl2H k` acts by `ν k`. -/
def IsSl2LowestWeightModule (V : Type u) [AddCommGroup V] [Module ℂ V] [Module YangianSl2 V]
    (ν : ℕ → ℂ) : Prop :=
  ∃ v : V, v ≠ 0 ∧ Submodule.span YangianSl2 {v} = ⊤ ∧
    (∀ k, sl2F k • v = 0) ∧ (∀ k, sl2H k • v = ν k • v)

theorem isSl2LowestWeightModule_iff (V : Type u) [AddCommGroup V] [Module ℂ V]
    [Module YangianSl2 V] (ν : ℕ → ℂ) :
    IsSl2LowestWeightModule V ν ↔
      ∃ v : V, v ≠ 0 ∧ Submodule.span YangianSl2 {v} = ⊤ ∧
        (∀ k, sl2F k • v = 0) ∧ (∀ k, sl2H k • v = ν k • v) := by rfl

end LowestWeight

end Yangian
