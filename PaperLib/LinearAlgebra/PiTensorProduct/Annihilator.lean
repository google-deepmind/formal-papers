/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.PiTensorProduct.Braid
public import PaperLib.LinearAlgebra.TensorProduct.Decomposable

import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# Tensor Annihilators, Dual Subspaces, Decomposable Tensors, and Disjoint-Union Factors

This module develops, under standard Lean axioms, the Galois duality between submodules of an
indexed tensor product `⨂[R] i, V i` and submodules of the dual tensor product
`⨂[R] i, Module.Dual R (V i)` induced by `PiTensorProduct.dualDistrib`, characterizes indexed
decomposable tensors and decomposable rank-one submodules (together with exact bridges to and
separation from binary `TensorProduct.IsDecomposable`), and analyzes slot annihilator subspaces
across disjoint-union index types `ι₁ ⊕ ι₂`:

1. Dependent factor instances `Sum.instAddCommGroupElim` and `Sum.instModuleElim` on
   `Sum.elim V W x` for `x : ι₁ ⊕ ι₂`.
2. Tensor annihilators `PiTensorProduct.tensorAnnihilator` and dual subspaces
   `PiTensorProduct.dualSubspace` over a `CommSemiring`, their antitone `GaloisConnection`
   (`PiTensorProduct.dualSubspace_tensorAnnihilator_gc`), join-to-meet lattice laws, and
   contragredient naturality under `PiTensorProduct.braidCongr`.
3. Over a field with finite-dimensional factors, complementary `Module.finrank` identities,
   double-annihilator involutions, the bundled order isomorphism
   `PiTensorProduct.tensorAnnihilatorOrderIso`, duality bridges between
   `PiTensorProduct.slotSubspace` and `PiTensorProduct.annihilatorSubspace`, and predual braided
   compatibility via `Module.predualEquiv`.
4. Predicates `PiTensorProduct.IsDecomposable` (for arbitrary indexed families `⨂[R] i, V i`,
   genuinely distinct from binary `TensorProduct.IsDecomposable` on `M ⊗[R] N`) and
   `PiTensorProduct.IsDecomposableSubspace`, exact `Fin 2` agreement with
   `TensorProduct.IsDecomposable` via `PiTensorProduct.finTwoEquiv`, disjoint-union comparison
   across `PiTensorProduct.tmulEquivDep`, braided invariance, concrete `[Nontrivial]` positive,
   negative, and separation witnesses (empty index `IsEmpty ι`, `Fin 2 → K`, and `Fin 2 ⊕ Unit`),
   disjoint-union slot annihilators (`PiTensorProduct.annihilatorSubspace_sumElim_inl`,
   `PiTensorProduct.annihilatorSubspace_sumElim_inr`), and cofinite/infinite non-containment of
   one-dimensional dual subspaces in `PiTensorProduct.annihilatorSubspace`.

## Main declarations

- `Sum.instAddCommGroupElim`, `Sum.instModuleElim`: additive commutative group and module
  instances on `Sum.elim V W x`.
- `PiTensorProduct.tensorAnnihilator`, `PiTensorProduct.tensorAnnihilator_def`,
  `PiTensorProduct.mem_tensorAnnihilator_iff`, `PiTensorProduct.dualSubspace`,
  `PiTensorProduct.dualSubspace_def`, `PiTensorProduct.mem_dualSubspace_iff`: tensor annihilator
  and dual subspace operations.
- `PiTensorProduct.dualSubspace_tensorAnnihilator_gc`,
  `PiTensorProduct.le_dualSubspace_iff_le_tensorAnnihilator`,
  `PiTensorProduct.tensorAnnihilator_anti`, `PiTensorProduct.dualSubspace_anti`,
  `PiTensorProduct.le_dualSubspace_tensorAnnihilator`,
  `PiTensorProduct.le_tensorAnnihilator_dualSubspace`,
  `PiTensorProduct.tensorAnnihilator_sup`, `PiTensorProduct.dualSubspace_sup`,
  `PiTensorProduct.tensorAnnihilator_iSup`, `PiTensorProduct.dualSubspace_iSup`,
  `PiTensorProduct.tensorAnnihilator_bot`, `PiTensorProduct.dualSubspace_bot`,
  `PiTensorProduct.dualDistrib_braidCongr_dualMap_symm_apply`,
  `PiTensorProduct.map_braidCongr_dualSubspace_of_dualMap_symm`,
  `PiTensorProduct.map_braidCongr_tensorAnnihilator_of_dualMap_symm`: antitone Galois connection,
  lattice laws, and contragredient braided naturality.
- `PiTensorProduct.finrank_add_finrank_tensorAnnihilator`,
  `PiTensorProduct.finrank_dualSubspace_add_finrank`,
  `PiTensorProduct.dualSubspace_tensorAnnihilator`,
  `PiTensorProduct.tensorAnnihilator_dualSubspace`, `PiTensorProduct.tensorAnnihilator_inj`,
  `PiTensorProduct.tensorAnnihilatorOrderIso`, `PiTensorProduct.tprod_mem_slotSubspace`,
  `PiTensorProduct.annihilatorSubspace_eq_dualSubspace_slotSubspace`,
  `PiTensorProduct.tensorAnnihilator_annihilatorSubspace`,
  `PiTensorProduct.annihilatorSubspace_le_iff_tensorAnnihilator_le_slotSubspace`,
  `PiTensorProduct.finrank_tensorAnnihilator_eq_one`,
  `PiTensorProduct.dualDistrib_braidCongr_apply`,
  `PiTensorProduct.map_braidCongr_tensorAnnihilator`: finite-dimensional annihilator duality,
  slot-subspace bridges, and predual braiding.
- `PiTensorProduct.IsDecomposable`, `PiTensorProduct.isDecomposable_def`,
  `PiTensorProduct.isDecomposable_iff`, `PiTensorProduct.isDecomposable_tprod`,
  `PiTensorProduct.IsDecomposable.zero`, `PiTensorProduct.IsDecomposable.smul`,
  `PiTensorProduct.IsDecomposable.map_braidCongr`,
  `PiTensorProduct.isDecomposable_iff_tensorProduct_finTwoEquiv`,
  `PiTensorProduct.isDecomposable_finTwoEquiv_symm_iff`,
  `PiTensorProduct.IsDecomposable.tensorProduct_tmulEquivDep_symm`,
  `PiTensorProduct.isDecomposable_tmulEquivDep_iff`,
  `PiTensorProduct.IsDecomposableSubspace`, `PiTensorProduct.isDecomposableSubspace_iff`,
  `PiTensorProduct.isDecomposableSubspace_span_tprod`,
  `PiTensorProduct.IsDecomposableSubspace.map_braidCongr`,
  `PiTensorProduct.not_isDecomposable_zero_of_isEmpty`,
  `PiTensorProduct.not_isDecomposable_tprod_add_tprod_of_basis`,
  `PiTensorProduct.not_isDecomposable_fin_two`,
  `PiTensorProduct.exists_tensorProduct_isDecomposable_and_not_isDecomposable_tmulEquivDep`,
  `PiTensorProduct.isDecomposableSubspace_span_single_fin_two`,
  `PiTensorProduct.not_isDecomposableSubspace_bot`: indexed decomposable tensors, bridges to
  `TensorProduct.IsDecomposable`, decomposable rank-one submodules, and separation witnesses.
- `PiTensorProduct.annihilatorSubspace_sumElim_inl`,
  `PiTensorProduct.annihilatorSubspace_sumElim_inr`,
  `PiTensorProduct.finite_le_annihilatorSubspace`,
  `PiTensorProduct.eventually_cofinite_not_le_annihilatorSubspace`,
  `PiTensorProduct.infinite_not_le_annihilatorSubspace`: disjoint-union slot annihilators and
  cofinite/infinite non-containment.

## References

* W. H. Greub, *Multilinear Algebra*, 2nd ed., Universitext, Springer, 1978
  (`doi:10.1007/978-1-4613-9425-9`).
* J. M. Landsberg, *Tensors: Geometry and Applications*, Graduate Studies in Mathematics, vol. 128,
  American Mathematical Society, 2011 (`doi:10.1090/gsm/128`).
* Giuseppe Cotardo, *Zeta Functions for Tensor Codes*, arXiv:2212.06249 (2022) (source licensed
  under CC BY 4.0).
-/

public section

open scoped TensorProduct LinearAlgebra.Projectivization

/-! ### Disjoint-union (`Sum.elim`) dependent factor instances -/

section SumElimInstances

namespace Sum

universe u

variable {R : Type*} [Semiring R]
variable {ι₁ ι₂ : Type*}
variable (V : ι₁ → Type u) (W : ι₂ → Type u)

/-- Induced `AddCommGroup` structure on the disjoint-union factor family `Sum.elim V W x` for
`x : ι₁ ⊕ ι₂`. -/
scoped instance instAddCommGroupElim [∀ i, AddCommGroup (V i)] [∀ j, AddCommGroup (W j)]
    (x : ι₁ ⊕ ι₂) : AddCommGroup (Sum.elim V W x) :=
  match x with
  | .inl i => inferInstanceAs (AddCommGroup (V i))
  | .inr j => inferInstanceAs (AddCommGroup (W j))

/-- Induced `Module R` structure on the disjoint-union factor family `Sum.elim V W x` for
`x : ι₁ ⊕ ι₂`. -/
scoped instance instModuleElim [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module R (W j)]
    (x : ι₁ ⊕ ι₂) : Module R (Sum.elim V W x) :=
  match x with
  | .inl i => inferInstanceAs (Module R (V i))
  | .inr j => inferInstanceAs (Module R (W j))

end Sum

end SumElimInstances

/-! ### Tensor annihilators, dual subspaces, Galois connection, and contragredient braiding -/

section TensorAnnihilatorGaloisConnection

namespace PiTensorProduct

variable (R : Type*) [CommSemiring R]
variable {ι ι₁ ι₂ : Type*}
variable (V : ι → Type*) [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]

/-- For an `R`-submodule `H ≤ ⨂[R] i, Module.Dual R (V i)` over a finite index type `ι`, its
tensor annihilator `H⁰ ≤ ⨂[R] i, V i` is the submodule of tensors annihilated by every `f ∈ H`
under `PiTensorProduct.dualDistrib`. -/
@[expose]
noncomputable def tensorAnnihilator [Finite ι]
    (H : Submodule R (⨂[R] i, Module.Dual R (V i))) :
    Submodule R (⨂[R] i, V i) :=
  (H.map PiTensorProduct.dualDistrib).dualCoannihilator

/-- For an `R`-submodule `L ≤ ⨂[R] i, V i` over a finite index type `ι`, its dual subspace
`L⁰ ≤ ⨂[R] i, Module.Dual R (V i)` is the preimage of `L.dualAnnihilator` under
`PiTensorProduct.dualDistrib`. -/
@[expose]
noncomputable def dualSubspace [Finite ι] (L : Submodule R (⨂[R] i, V i)) :
    Submodule R (⨂[R] i, Module.Dual R (V i)) :=
  L.dualAnnihilator.comap PiTensorProduct.dualDistrib

/-- `PiTensorProduct.dualSubspace` and `PiTensorProduct.tensorAnnihilator` form an antitone
`GaloisConnection` between submodules of `⨂[R] i, V i` and submodules of
`⨂[R] i, Module.Dual R (V i)`. -/
theorem dualSubspace_tensorAnnihilator_gc [Finite ι] :
    GaloisConnection
      (OrderDual.toDual ∘ dualSubspace R V)
      (tensorAnnihilator R V ∘ OrderDual.ofDual) := by
  intro L H
  induction H using OrderDual.rec
  rw [Function.comp_apply, Function.comp_apply, OrderDual.toDual_le_toDual,
    OrderDual.ofDual_toDual, dualSubspace, ← Submodule.map_le_iff_le_comap, tensorAnnihilator]
  exact (Submodule.dualAnnihilator_gc R (⨂[R] i, V i)).le_iff_le

variable {R V}

/-- Unfolding identity for `PiTensorProduct.tensorAnnihilator`. -/
theorem tensorAnnihilator_def [Finite ι]
    (H : Submodule R (⨂[R] i, Module.Dual R (V i))) :
    tensorAnnihilator R V H = (H.map PiTensorProduct.dualDistrib).dualCoannihilator :=
  rfl

/-- Unfolding identity for `PiTensorProduct.dualSubspace`. -/
theorem dualSubspace_def [Finite ι] (L : Submodule R (⨂[R] i, V i)) :
    dualSubspace R V L = L.dualAnnihilator.comap PiTensorProduct.dualDistrib :=
  rfl

/-- Membership in `PiTensorProduct.tensorAnnihilator R V H`. -/
@[simp, grind =]
theorem mem_tensorAnnihilator_iff [Finite ι] {H : Submodule R (⨂[R] i, Module.Dual R (V i))}
    {v : ⨂[R] i, V i} :
    v ∈ tensorAnnihilator R V H ↔ ∀ f ∈ H, PiTensorProduct.dualDistrib f v = 0 := by
  rw [tensorAnnihilator, Submodule.mem_dualCoannihilator]
  constructor
  · intro hv f hf
    exact hv (PiTensorProduct.dualDistrib f) (Submodule.mem_map_of_mem hf)
  · rintro hv φ ⟨f, hf, rfl⟩
    exact hv f hf

/-- Membership in `PiTensorProduct.dualSubspace R V L`. -/
@[simp, grind =]
theorem mem_dualSubspace_iff [Finite ι] {L : Submodule R (⨂[R] i, V i)}
    {f : ⨂[R] i, Module.Dual R (V i)} :
    f ∈ dualSubspace R V L ↔ ∀ v ∈ L, PiTensorProduct.dualDistrib f v = 0 := by
  rw [dualSubspace, Submodule.mem_comap, Submodule.mem_dualAnnihilator]

/-- Antitone Galois equivalence `H ≤ dualSubspace R V L ↔ L ≤ tensorAnnihilator R V H`. -/
theorem le_dualSubspace_iff_le_tensorAnnihilator [Finite ι]
    {H : Submodule R (⨂[R] i, Module.Dual R (V i))}
    {L : Submodule R (⨂[R] i, V i)} :
    H ≤ dualSubspace R V L ↔ L ≤ tensorAnnihilator R V H :=
  (dualSubspace_tensorAnnihilator_gc R V).le_iff_le

/-- `PiTensorProduct.tensorAnnihilator` is order-reversing. -/
theorem tensorAnnihilator_anti [Finite ι] {H₁ H₂ : Submodule R (⨂[R] i, Module.Dual R (V i))}
    (h : H₁ ≤ H₂) :
    tensorAnnihilator R V H₂ ≤ tensorAnnihilator R V H₁ :=
  (dualSubspace_tensorAnnihilator_gc R V).monotone_u h

/-- `PiTensorProduct.dualSubspace` is order-reversing. -/
theorem dualSubspace_anti [Finite ι] {L₁ L₂ : Submodule R (⨂[R] i, V i)} (h : L₁ ≤ L₂) :
    dualSubspace R V L₂ ≤ dualSubspace R V L₁ :=
  (dualSubspace_tensorAnnihilator_gc R V).monotone_l h

/-- Inflation law `H ≤ dualSubspace R V (tensorAnnihilator R V H)`. -/
theorem le_dualSubspace_tensorAnnihilator [Finite ι]
    (H : Submodule R (⨂[R] i, Module.Dual R (V i))) :
    H ≤ dualSubspace R V (tensorAnnihilator R V H) :=
  (dualSubspace_tensorAnnihilator_gc R V).l_u_le H

/-- Inflation law `L ≤ tensorAnnihilator R V (dualSubspace R V L)`. -/
theorem le_tensorAnnihilator_dualSubspace [Finite ι] (L : Submodule R (⨂[R] i, V i)) :
    L ≤ tensorAnnihilator R V (dualSubspace R V L) :=
  (dualSubspace_tensorAnnihilator_gc R V).le_u_l L

/-- `PiTensorProduct.tensorAnnihilator` sends binary suprema to binary infima. -/
@[simp]
theorem tensorAnnihilator_sup [Finite ι]
    (H₁ H₂ : Submodule R (⨂[R] i, Module.Dual R (V i))) :
    tensorAnnihilator R V (H₁ ⊔ H₂) =
      tensorAnnihilator R V H₁ ⊓ tensorAnnihilator R V H₂ := by
  rw [tensorAnnihilator, Submodule.map_sup, Submodule.dualCoannihilator_sup_eq]
  rfl

/-- `PiTensorProduct.dualSubspace` sends binary suprema to binary infima. -/
@[simp]
theorem dualSubspace_sup [Finite ι]
    (L₁ L₂ : Submodule R (⨂[R] i, V i)) :
    dualSubspace R V (L₁ ⊔ L₂) =
      dualSubspace R V L₁ ⊓ dualSubspace R V L₂ := by
  rw [dualSubspace, Submodule.dualAnnihilator_sup_eq]
  rfl

/-- `PiTensorProduct.tensorAnnihilator` sends indexed suprema to indexed infima. -/
@[simp]
theorem tensorAnnihilator_iSup [Finite ι] {κ : Sort*}
    (H : κ → Submodule R (⨂[R] i, Module.Dual R (V i))) :
    tensorAnnihilator R V (⨆ k, H k) = ⨅ k, tensorAnnihilator R V (H k) := by
  rw [tensorAnnihilator, Submodule.map_iSup, Submodule.dualCoannihilator_iSup_eq]
  rfl

/-- `PiTensorProduct.dualSubspace` sends indexed suprema to indexed infima. -/
@[simp]
theorem dualSubspace_iSup [Finite ι] {κ : Sort*}
    (L : κ → Submodule R (⨂[R] i, V i)) :
    dualSubspace R V (⨆ k, L k) = ⨅ k, dualSubspace R V (L k) := by
  rw [dualSubspace, Submodule.dualAnnihilator_iSup_eq, Submodule.comap_iInf]
  rfl

/-- The tensor annihilator of `⊥` is `⊤`. -/
@[simp]
theorem tensorAnnihilator_bot [Finite ι] :
    tensorAnnihilator R V ⊥ = ⊤ :=
  (dualSubspace_tensorAnnihilator_gc R V).u_top

/-- The dual subspace of `⊥` is `⊤`. -/
@[simp]
theorem dualSubspace_bot [Finite ι] :
    dualSubspace R V ⊥ = ⊤ :=
  (dualSubspace_tensorAnnihilator_gc R V).l_bot

/-- Contragredient invariance of `PiTensorProduct.dualDistrib` under simultaneous application of
`PiTensorProduct.braidCongr` with `(ψ j).symm.dualMap` and `ψ j`. -/
theorem dualDistrib_braidCongr_dualMap_symm_apply
    [Finite ι₁] [Finite ι₂]
    {V₁ : ι₁ → Type*} [∀ i, AddCommMonoid (V₁ i)] [∀ i, Module R (V₁ i)]
    {V₂ : ι₂ → Type*} [∀ j, AddCommMonoid (V₂ j)] [∀ j, Module R (V₂ j)]
    (σ : ι₂ ≃ ι₁) (ψ : ∀ j : ι₂, V₁ (σ j) ≃ₗ[R] V₂ j)
    (f : ⨂[R] i, Module.Dual R (V₁ i)) (v : ⨂[R] i, V₁ i) :
    PiTensorProduct.dualDistrib
        (braidCongr R (fun i ↦ Module.Dual R (V₁ i)) (fun j ↦ Module.Dual R (V₂ j))
          σ (fun j ↦ (ψ j).symm.dualMap) f)
        (braidCongr R V₁ V₂ σ ψ v) =
      PiTensorProduct.dualDistrib f v := by
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  induction f using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    induction v using PiTensorProduct.induction_on with
    | smul_tprod s m =>
      simp only [map_smul, LinearMap.smul_apply, braidCongr_tprod, dualDistrib_apply,
        LinearEquiv.dualMap_apply, LinearEquiv.symm_apply_apply]
      congr 2
      exact Equiv.prod_comp σ (fun i ↦ f i (m i))
    | add v₁ v₂ ih₁ ih₂ =>
      rw [map_add, map_add, map_add, ih₁, ih₂]
  | add f₁ f₂ ih₁ ih₂ =>
    simp only [map_add, LinearMap.add_apply, ih₁, ih₂]

/-- Contragredient braided naturality of `PiTensorProduct.dualSubspace`. -/
theorem map_braidCongr_dualSubspace_of_dualMap_symm
    [Finite ι₁] [Finite ι₂]
    {V₁ : ι₁ → Type*} [∀ i, AddCommMonoid (V₁ i)] [∀ i, Module R (V₁ i)]
    {V₂ : ι₂ → Type*} [∀ j, AddCommMonoid (V₂ j)] [∀ j, Module R (V₂ j)]
    (σ : ι₂ ≃ ι₁) (ψ : ∀ j : ι₂, V₁ (σ j) ≃ₗ[R] V₂ j)
    (L : Submodule R (⨂[R] i, V₁ i)) :
    (dualSubspace R V₁ L).map
        (braidCongr R (fun i ↦ Module.Dual R (V₁ i)) (fun j ↦ Module.Dual R (V₂ j))
          σ (fun j ↦ (ψ j).symm.dualMap)).toLinearMap =
      dualSubspace R V₂ (L.map (braidCongr R V₁ V₂ σ ψ).toLinearMap) := by
  let eDual := braidCongr R (fun i ↦ Module.Dual R (V₁ i)) (fun j ↦ Module.Dual R (V₂ j))
    σ (fun j ↦ (ψ j).symm.dualMap)
  let ePrimal := braidCongr R V₁ V₂ σ ψ
  ext g
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_dualSubspace_iff]
  constructor
  · rintro ⟨f, hf, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [dualDistrib_braidCongr_dualMap_symm_apply]
    exact hf v hv
  · intro hg
    refine ⟨eDual.symm g, fun v hv ↦ ?_, eDual.apply_symm_apply g⟩
    rw [← dualDistrib_braidCongr_dualMap_symm_apply σ ψ (eDual.symm g) v]
    have h_inv : braidCongr R (fun i ↦ Module.Dual R (V₁ i)) (fun j ↦ Module.Dual R (V₂ j))
        σ (fun j ↦ (ψ j).symm.dualMap) (eDual.symm g) = g :=
      eDual.apply_symm_apply g
    rw [h_inv]
    exact hg (ePrimal v) ⟨v, hv, rfl⟩

/-- Contragredient braided naturality of `PiTensorProduct.tensorAnnihilator`. -/
theorem map_braidCongr_tensorAnnihilator_of_dualMap_symm
    [Finite ι₁] [Finite ι₂]
    {V₁ : ι₁ → Type*} [∀ i, AddCommMonoid (V₁ i)] [∀ i, Module R (V₁ i)]
    {V₂ : ι₂ → Type*} [∀ j, AddCommMonoid (V₂ j)] [∀ j, Module R (V₂ j)]
    (σ : ι₂ ≃ ι₁) (ψ : ∀ j : ι₂, V₁ (σ j) ≃ₗ[R] V₂ j)
    (H : Submodule R (⨂[R] i, Module.Dual R (V₁ i))) :
    (tensorAnnihilator R V₁ H).map (braidCongr R V₁ V₂ σ ψ).toLinearMap =
      tensorAnnihilator R V₂
        (H.map (braidCongr R (fun i ↦ Module.Dual R (V₁ i))
          (fun j ↦ Module.Dual R (V₂ j)) σ (fun j ↦ (ψ j).symm.dualMap)).toLinearMap) := by
  let eDual := braidCongr R (fun i ↦ Module.Dual R (V₁ i)) (fun j ↦ Module.Dual R (V₂ j))
    σ (fun j ↦ (ψ j).symm.dualMap)
  let ePrimal := braidCongr R V₁ V₂ σ ψ
  ext w
  simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, mem_tensorAnnihilator_iff]
  constructor
  · rintro ⟨v, hv, rfl⟩ _ ⟨f, hf, rfl⟩
    rw [dualDistrib_braidCongr_dualMap_symm_apply]
    exact hv f hf
  · intro hw
    refine ⟨ePrimal.symm w, fun f hf ↦ ?_, ePrimal.apply_symm_apply w⟩
    rw [← dualDistrib_braidCongr_dualMap_symm_apply σ ψ f (ePrimal.symm w)]
    have h_inv : braidCongr R V₁ V₂ σ ψ (ePrimal.symm w) = w :=
      ePrimal.apply_symm_apply w
    rw [h_inv]
    exact hw (eDual f) ⟨f, hf, rfl⟩

end PiTensorProduct

end TensorAnnihilatorGaloisConnection

/-! ### Finite-dimensional duality, order isomorphism, slot bridges, and predual braiding -/

section TensorAnnihilatorFieldDuality

namespace PiTensorProduct

variable {K : Type*} [Field K]
variable {ι ι₁ ι₂ : Type*}
variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

/-- For finite-dimensional vector spaces `V i` over a field `K` and any subspace
`H ≤ ⨂[K] i, Module.Dual K (V i)`,
`Module.finrank K H + Module.finrank K (tensorAnnihilator K V H) = ∏ i, Module.finrank K (V i)`. -/
theorem finrank_add_finrank_tensorAnnihilator [Fintype ι] [∀ i, FiniteDimensional K (V i)]
    (H : Submodule K (⨂[K] i, Module.Dual K (V i))) :
    Module.finrank K H + Module.finrank K (tensorAnnihilator K V H) =
      ∏ i, Module.finrank K (V i) := by
  have h1 := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (H.map (PiTensorProduct.dualDistribEquiv (R := K) (M := V)).toLinearMap)
  have h2 : Module.finrank K
      (H.map (PiTensorProduct.dualDistribEquiv (R := K) (M := V)).toLinearMap) =
      Module.finrank K H :=
    LinearEquiv.finrank_map_eq _ H
  rw [h2, finrank_piTensorProduct] at h1
  exact h1

/-- For finite-dimensional vector spaces `V i` over a field `K` and any subspace
`L ≤ ⨂[K] i, V i`,
`Module.finrank K (dualSubspace K V L) + Module.finrank K L = ∏ i, Module.finrank K (V i)`. -/
theorem finrank_dualSubspace_add_finrank [Fintype ι] [∀ i, FiniteDimensional K (V i)]
    (L : Submodule K (⨂[K] i, V i)) :
    Module.finrank K (dualSubspace K V L) + Module.finrank K L =
      ∏ i, Module.finrank K (V i) := by
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  have h2 : dualSubspace K V L =
      L.dualAnnihilator.map
        (PiTensorProduct.dualDistribEquiv (R := K) (M := V)).symm.toLinearMap :=
    Submodule.comap_equiv_eq_map_symm
      (PiTensorProduct.dualDistribEquiv (R := K) (M := V)) L.dualAnnihilator
  have h3 : Module.finrank K (dualSubspace K V L) = Module.finrank K L.dualAnnihilator := by
    rw [h2]
    exact LinearEquiv.finrank_map_eq _ L.dualAnnihilator
  rw [← h3, add_comm, finrank_piTensorProduct] at h1
  exact h1

/-- Double-annihilator involution `dualSubspace K V (tensorAnnihilator K V H) = H` for
finite-dimensional factors `V i` over a field `K`. -/
@[simp]
theorem dualSubspace_tensorAnnihilator [Finite ι] [∀ i, FiniteDimensional K (V i)]
    (H : Submodule K (⨂[K] i, Module.Dual K (V i))) :
    dualSubspace K V (tensorAnnihilator K V H) = H := by
  cases nonempty_fintype ι
  rw [dualSubspace, tensorAnnihilator, Subspace.dualCoannihilator_dualAnnihilator_eq]
  exact Submodule.comap_map_eq_of_injective
    (PiTensorProduct.dualDistribEquiv (R := K) (M := V)).injective H

/-- Double-annihilator involution `tensorAnnihilator K V (dualSubspace K V L) = L` for
finite-dimensional factors `V i` over a field `K`. -/
@[simp]
theorem tensorAnnihilator_dualSubspace [Finite ι] [∀ i, FiniteDimensional K (V i)]
    (L : Submodule K (⨂[K] i, V i)) :
    tensorAnnihilator K V (dualSubspace K V L) = L := by
  cases nonempty_fintype ι
  refine (Submodule.eq_of_le_of_finrank_eq (le_tensorAnnihilator_dualSubspace L) ?_).symm
  have h1 := finrank_dualSubspace_add_finrank L
  have h2 := finrank_add_finrank_tensorAnnihilator (dualSubspace K V L)
  omega

/-- Injectivity of `PiTensorProduct.tensorAnnihilator` on subspaces when all `V i` are
finite-dimensional over `K`. -/
theorem tensorAnnihilator_inj [Finite ι] [∀ i, FiniteDimensional K (V i)]
    {H₁ H₂ : Submodule K (⨂[K] i, Module.Dual K (V i))} :
    tensorAnnihilator K V H₁ = tensorAnnihilator K V H₂ ↔ H₁ = H₂ := by
  constructor
  · intro h
    rw [← dualSubspace_tensorAnnihilator H₁, ← dualSubspace_tensorAnnihilator H₂, h]
  · rintro rfl
    rfl

variable (K V) in
/-- Order-reversing isomorphism between subspaces of `⨂[K] i, Module.Dual K (V i)` and the order
dual of subspaces of `⨂[K] i, V i` when all `V i` are finite-dimensional over `K`. -/
@[expose]
noncomputable def tensorAnnihilatorOrderIso [Finite ι] [∀ i, FiniteDimensional K (V i)] :
    Submodule K (⨂[K] i, Module.Dual K (V i)) ≃o (Submodule K (⨂[K] i, V i))ᵒᵈ where
  toFun H := OrderDual.toDual (tensorAnnihilator K V H)
  invFun L := dualSubspace K V (OrderDual.ofDual L)
  left_inv H := dualSubspace_tensorAnnihilator H
  right_inv L := OrderDual.toDual_ofDual L ▸
    congrArg OrderDual.toDual (tensorAnnihilator_dualSubspace (OrderDual.ofDual L))
  map_rel_iff' {H₁ H₂} :=
    (@OrderDual.toDual_le_toDual (Submodule K (⨂[K] i, V i)) _
      (tensorAnnihilator K V H₁) (tensorAnnihilator K V H₂)).trans
      (le_dualSubspace_iff_le_tensorAnnihilator.symm.trans (by rw [dualSubspace_tensorAnnihilator]))

/-- Evaluation of `PiTensorProduct.tensorAnnihilatorOrderIso` on `H`. -/
@[simp, grind =]
theorem tensorAnnihilatorOrderIso_apply [Finite ι] [∀ i, FiniteDimensional K (V i)]
    (H : Submodule K (⨂[K] i, Module.Dual K (V i))) :
    tensorAnnihilatorOrderIso K V H = OrderDual.toDual (tensorAnnihilator K V H) :=
  rfl

/-- Evaluation of `(PiTensorProduct.tensorAnnihilatorOrderIso K V).symm` on `L`. -/
@[simp, grind =]
theorem tensorAnnihilatorOrderIso_symm_apply [Finite ι] [∀ i, FiniteDimensional K (V i)]
    (L : (Submodule K (⨂[K] i, V i))ᵒᵈ) :
    (tensorAnnihilatorOrderIso K V).symm L = dualSubspace K V (OrderDual.ofDual L) :=
  rfl

/-- If `m j ∈ ℓ.submodule`, then `⨂ₜ[K] i, m i ∈ slotSubspace K V j ℓ`. -/
theorem tprod_mem_slotSubspace [DecidableEq ι] {j : ι} {ℓ : Projectivization K (V j)}
    {m : ∀ i, V i} (hm : m j ∈ ℓ.submodule) :
    (⨂ₜ[K] i, m i) ∈ slotSubspace K V j ℓ := by
  rw [slotSubspace_eq_span]
  exact Submodule.subset_span ⟨m, hm, rfl⟩

/-- Over finite-dimensional factors `V i`, `annihilatorSubspace K V j ℓ` coincides with
`dualSubspace K V (slotSubspace K V j ℓ)`. -/
theorem annihilatorSubspace_eq_dualSubspace_slotSubspace [Finite ι] [DecidableEq ι]
    [∀ i, FiniteDimensional K (V i)] (j : ι) (ℓ : Projectivization K (V j)) :
    annihilatorSubspace K V j ℓ = dualSubspace K V (slotSubspace K V j ℓ) :=
  annihilatorSubspace_eq_comap_dualAnnihilator j ℓ

/-- Over finite-dimensional factors `V i`, `tensorAnnihilator K V (annihilatorSubspace K V j ℓ)`
equals `slotSubspace K V j ℓ`. -/
@[simp]
theorem tensorAnnihilator_annihilatorSubspace [Finite ι] [DecidableEq ι]
    [∀ i, FiniteDimensional K (V i)] (j : ι) (ℓ : Projectivization K (V j)) :
    tensorAnnihilator K V (annihilatorSubspace K V j ℓ) = slotSubspace K V j ℓ := by
  rw [annihilatorSubspace_eq_dualSubspace_slotSubspace, tensorAnnihilator_dualSubspace]

/-- Over finite-dimensional factors `V i`, `annihilatorSubspace K V j ℓ ≤ H` if and only if
`tensorAnnihilator K V H ≤ slotSubspace K V j ℓ`. -/
theorem annihilatorSubspace_le_iff_tensorAnnihilator_le_slotSubspace [Finite ι] [DecidableEq ι]
    [∀ i, FiniteDimensional K (V i)]
    {H : Submodule K (⨂[K] i, Module.Dual K (V i))}
    (j : ι) (ℓ : Projectivization K (V j)) :
    annihilatorSubspace K V j ℓ ≤ H ↔
      tensorAnnihilator K V H ≤ slotSubspace K V j ℓ := by
  rw [← tensorAnnihilator_annihilatorSubspace j ℓ]
  refine ⟨tensorAnnihilator_anti, fun h ↦ ?_⟩
  have h' := dualSubspace_anti h
  rwa [dualSubspace_tensorAnnihilator, dualSubspace_tensorAnnihilator] at h'

/-- When `Fintype.card ι = 2`, `Module.finrank K (V i) = 2` for all `i`, and
`Module.finrank K H = 3`, `tensorAnnihilator K V H` has dimension `1`. -/
theorem finrank_tensorAnnihilator_eq_one [Fintype ι]
    (hι : Fintype.card ι = 2) (hV : ∀ i, Module.finrank K (V i) = 2)
    {H : Submodule K (⨂[K] i, Module.Dual K (V i))} (hH : Module.finrank K H = 3) :
    Module.finrank K (tensorAnnihilator K V H) = 1 := by
  have : ∀ i, FiniteDimensional K (V i) :=
    fun i ↦ FiniteDimensional.of_finrank_pos (by rw [hV i]; omega)
  have h1 := finrank_add_finrank_tensorAnnihilator H
  have h2 : ∏ i, Module.finrank K (V i) = 4 := by
    simp [hV, hι]
  omega

/-- Predual braided invariance of `PiTensorProduct.dualDistrib` over reflexive `K`-vector spaces. -/
theorem dualDistrib_braidCongr_apply
    [Finite ι₁] [Finite ι₂]
    {V₁ : ι₁ → Type*} [∀ i, AddCommGroup (V₁ i)] [∀ i, Module K (V₁ i)]
    {V₂ : ι₂ → Type*} [∀ j, AddCommGroup (V₂ j)] [∀ j, Module K (V₂ j)]
    [∀ i, Module.IsReflexive K (V₁ i)] [∀ j, Module.IsReflexive K (V₂ j)]
    (σ : ι₂ ≃ ι₁) (ϕ : ∀ j : ι₂, Module.Dual K (V₁ (σ j)) ≃ₗ[K] Module.Dual K (V₂ j))
    (f : ⨂[K] i, Module.Dual K (V₁ i)) (v : ⨂[K] i, V₁ i) :
    PiTensorProduct.dualDistrib
        (braidCongr K (fun i ↦ Module.Dual K (V₁ i)) (fun j ↦ Module.Dual K (V₂ j)) σ ϕ f)
        (braidCongr K V₁ V₂ σ (fun j ↦ (Module.predualEquiv (ϕ j)).symm) v) =
      PiTensorProduct.dualDistrib f v := by
  have hϕ : ϕ = fun j ↦ ((Module.predualEquiv (ϕ j)).symm).symm.dualMap := by
    funext j
    ext α w
    exact (Module.apply_predualEquiv (ϕ j) α w).symm
  nth_rw 1 [hϕ]
  exact dualDistrib_braidCongr_dualMap_symm_apply σ
    (fun j ↦ (Module.predualEquiv (ϕ j)).symm) f v

/-- Predual braided naturality of `PiTensorProduct.tensorAnnihilator` over reflexive `K`-vector
spaces. -/
theorem map_braidCongr_tensorAnnihilator
    [Finite ι₁] [Finite ι₂]
    {V₁ : ι₁ → Type*} [∀ i, AddCommGroup (V₁ i)] [∀ i, Module K (V₁ i)]
    {V₂ : ι₂ → Type*} [∀ j, AddCommGroup (V₂ j)] [∀ j, Module K (V₂ j)]
    [∀ i, Module.IsReflexive K (V₁ i)] [∀ j, Module.IsReflexive K (V₂ j)]
    (σ : ι₂ ≃ ι₁) (ϕ : ∀ j : ι₂, Module.Dual K (V₁ (σ j)) ≃ₗ[K] Module.Dual K (V₂ j))
    (H : Submodule K (⨂[K] i, Module.Dual K (V₁ i))) :
    (tensorAnnihilator K V₁ H).map
        (braidCongr K V₁ V₂ σ (fun j ↦ (Module.predualEquiv (ϕ j)).symm)).toLinearMap =
      tensorAnnihilator K V₂
        (H.map (braidCongr K (fun i ↦ Module.Dual K (V₁ i))
          (fun j ↦ Module.Dual K (V₂ j)) σ ϕ).toLinearMap) := by
  have hϕ : ϕ = fun j ↦ ((Module.predualEquiv (ϕ j)).symm).symm.dualMap := by
    funext j
    ext α w
    exact (Module.apply_predualEquiv (ϕ j) α w).symm
  conv_rhs => rw [hϕ]
  exact map_braidCongr_tensorAnnihilator_of_dualMap_symm σ
    (fun j ↦ (Module.predualEquiv (ϕ j)).symm) H

end PiTensorProduct

end TensorAnnihilatorFieldDuality

/-! ### Decomposable tensors, rank-one submodules, disjoint unions, and witnesses -/

section DecomposableTensors

namespace PiTensorProduct

variable {R : Type*} [CommSemiring R]
variable {ι ι₁ ι₂ : Type*}
variable {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]

variable (R V) in
/-- A tensor `t : ⨂[R] i, V i` in an arbitrary `ι`-indexed tensor product is decomposable if
`t = ⨂ₜ[R] i, m i` for some tuple `m : ∀ i, V i`.

This multi-factor indexed predicate is genuinely distinct from binary
`TensorProduct.IsDecomposable` on `M ⊗[R] N`: when `ι` is empty and `R` is nontrivial, `0` is not
indexed-decomposable (`PiTensorProduct.not_isDecomposable_zero_of_isEmpty`), whereas
`TensorProduct.IsDecomposable.zero` always holds; when `ι = ι₁ ⊕ ι₂` has at least three factors,
binary decomposability across `PiTensorProduct.tmulEquivDep` is strictly weaker than indexed
decomposability
(`PiTensorProduct.exists_tensorProduct_isDecomposable_and_not_isDecomposable_tmulEquivDep`);
and on `ι = Fin 2` the two notions coincide canonically under `PiTensorProduct.finTwoEquiv`
(`PiTensorProduct.isDecomposable_iff_tensorProduct_finTwoEquiv`). -/
@[expose]
def IsDecomposable (t : ⨂[R] i, V i) : Prop :=
  ∃ m : ∀ i, V i, (⨂ₜ[R] i, m i) = t

/-- Definitional unfolding of `PiTensorProduct.IsDecomposable`. -/
theorem isDecomposable_def (t : ⨂[R] i, V i) :
    IsDecomposable R V t = ∃ m : ∀ i, V i, (⨂ₜ[R] i, m i) = t :=
  rfl

/-- Logical characterization of `PiTensorProduct.IsDecomposable`. -/
@[grind =]
theorem isDecomposable_iff {t : ⨂[R] i, V i} :
    IsDecomposable R V t ↔ ∃ m : ∀ i, V i, (⨂ₜ[R] i, m i) = t :=
  Iff.rfl

/-- Every pure tensor `⨂ₜ[R] i, m i` satisfies `PiTensorProduct.IsDecomposable`. -/
theorem isDecomposable_tprod (m : ∀ i, V i) :
    IsDecomposable R V (⨂ₜ[R] i, m i) :=
  ⟨m, rfl⟩

/-- When the index type `ι` is nonempty, the zero tensor `0 : ⨂[R] i, V i` is decomposable.
(This fails when `ι` is empty and `R` is nontrivial; see `not_isDecomposable_zero_of_isEmpty`.) -/
theorem IsDecomposable.zero [Nonempty ι] : IsDecomposable R V (0 : ⨂[R] i, V i) :=
  ⟨0, MultilinearMap.map_coord_zero _ (Classical.arbitrary ι) rfl⟩

/-- When the index type `ι` is nonempty, scalar multiples of indexed-decomposable tensors are
indexed-decomposable. -/
theorem IsDecomposable.smul [Nonempty ι] (c : R) {t : ⨂[R] i, V i}
    (ht : IsDecomposable R V t) : IsDecomposable R V (c • t) := by
  classical
  rcases ht with ⟨m, rfl⟩
  let i₀ : ι := Classical.arbitrary ι
  refine ⟨Function.update m i₀ (c • m i₀), ?_⟩
  rw [MultilinearMap.map_update_smul, RingHom.id_apply, Function.update_eq_self]

/-- `PiTensorProduct.braidCongr` preserves `PiTensorProduct.IsDecomposable`. -/
theorem IsDecomposable.map_braidCongr
    {V₁ : ι₁ → Type*} [∀ i, AddCommMonoid (V₁ i)] [∀ i, Module R (V₁ i)]
    {V₂ : ι₂ → Type*} [∀ j, AddCommMonoid (V₂ j)] [∀ j, Module R (V₂ j)]
    (σ : ι₂ ≃ ι₁) (ψ : ∀ j : ι₂, V₁ (σ j) ≃ₗ[R] V₂ j)
    {t : ⨂[R] i, V₁ i} (ht : IsDecomposable R V₁ t) :
    IsDecomposable R V₂ (braidCongr R V₁ V₂ σ ψ t) := by
  rcases ht with ⟨m, rfl⟩
  exact ⟨fun j ↦ ψ j (m (σ j)), (braidCongr_tprod σ ψ m).symm⟩

/-- Exact binary bridge: for a `Fin 2`-indexed family `V`, indexed decomposability
`PiTensorProduct.IsDecomposable` agrees with binary `TensorProduct.IsDecomposable` under
`PiTensorProduct.finTwoEquiv`. -/
@[grind =]
theorem isDecomposable_iff_tensorProduct_finTwoEquiv
    {V : Fin 2 → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    (t : ⨂[R] i : Fin 2, V i) :
    PiTensorProduct.IsDecomposable R V t ↔
      TensorProduct.IsDecomposable R (finTwoEquiv R V t) := by
  constructor
  · rintro ⟨m, rfl⟩
    exact TensorProduct.isDecomposable_iff.mpr ⟨m 0, m 1, (finTwoEquiv_tprod m).symm⟩
  · intro ht
    rcases TensorProduct.isDecomposable_iff.mp ht with ⟨x₀, x₁, hx⟩
    refine ⟨Fin.cases x₀ (Fin.cases x₁ finZeroElim), ?_⟩
    apply (finTwoEquiv R V).injective
    rw [finTwoEquiv_tprod]
    exact hx

/-- Inverse binary bridge: `z : V 0 ⊗[R] V 1` satisfies `TensorProduct.IsDecomposable` if and
only if `(PiTensorProduct.finTwoEquiv R V).symm z` satisfies `PiTensorProduct.IsDecomposable`. -/
@[grind =]
theorem isDecomposable_finTwoEquiv_symm_iff
    {V : Fin 2 → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
    (z : V 0 ⊗[R] V 1) :
    PiTensorProduct.IsDecomposable R V ((finTwoEquiv R V).symm z) ↔
      TensorProduct.IsDecomposable R z := by
  simpa using isDecomposable_iff_tensorProduct_finTwoEquiv (R := R) (V := V)
    ((finTwoEquiv R V).symm z)

/-- Disjoint-union comparison: every indexed-decomposable tensor in `⨂[R] x : ι₁ ⊕ ι₂, N x` maps
under `(PiTensorProduct.tmulEquivDep R N).symm` to a binary-decomposable tensor in
`(⨂[R] i₁, N (.inl i₁)) ⊗[R] (⨂[R] i₂, N (.inr i₂))`. -/
theorem IsDecomposable.tensorProduct_tmulEquivDep_symm
    {N : ι₁ ⊕ ι₂ → Type*} [∀ x, AddCommMonoid (N x)] [∀ x, Module R (N x)]
    {t : ⨂[R] x : ι₁ ⊕ ι₂, N x} (ht : PiTensorProduct.IsDecomposable R N t) :
    TensorProduct.IsDecomposable R ((tmulEquivDep R N).symm t) := by
  rcases ht with ⟨m, rfl⟩
  exact TensorProduct.isDecomposable_iff.mpr
    ⟨⨂ₜ[R] i₁, m (.inl i₁), ⨂ₜ[R] i₂, m (.inr i₂), (tmulEquivDep_symm_apply R N m).symm⟩

/-- Exact characterization of indexed decomposability across a disjoint union `ι₁ ⊕ ι₂`:
`tmulEquivDep R N z` is indexed-decomposable if and only if `z` is a pure binary tensor
`a ⊗ₜ[R] b` whose two factors `a` and `b` are themselves indexed-decomposable. -/
theorem isDecomposable_tmulEquivDep_iff
    {N : ι₁ ⊕ ι₂ → Type*} [∀ x, AddCommMonoid (N x)] [∀ x, Module R (N x)]
    (z : (⨂[R] i₁, N (.inl i₁)) ⊗[R] (⨂[R] i₂, N (.inr i₂))) :
    PiTensorProduct.IsDecomposable R N (tmulEquivDep R N z) ↔
      ∃ a b, PiTensorProduct.IsDecomposable R (fun i₁ ↦ N (.inl i₁)) a ∧
        PiTensorProduct.IsDecomposable R (fun i₂ ↦ N (.inr i₂)) b ∧
        a ⊗ₜ[R] b = z := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨⨂ₜ[R] i₁, m (.inl i₁), ⨂ₜ[R] i₂, m (.inr i₂),
      isDecomposable_tprod _, isDecomposable_tprod _, ?_⟩
    apply (tmulEquivDep R N).injective
    rw [tmulEquivDep_apply]
    have hrec : (fun x : ι₁ ⊕ ι₂ ↦
        Sum.rec (motive := N) (fun i₁ ↦ m (.inl i₁)) (fun i₂ ↦ m (.inr i₂)) x) = m :=
      funext fun x ↦ by cases x <;> rfl
    simpa [hrec] using hm
  · rintro ⟨_, _, ⟨m₁, rfl⟩, ⟨m₂, rfl⟩, rfl⟩
    exact ⟨Sum.rec m₁ m₂, (tmulEquivDep_apply R N m₁ m₂).symm⟩

variable (R V) in
/-- An `R`-submodule `L ≤ ⨂[R] i, V i` is a decomposable rank-one submodule if
`L = Submodule.span R {⨂ₜ[R] i, m i}` for some tuple of nonzero vectors `m i ≠ 0`. -/
@[expose]
def IsDecomposableSubspace (L : Submodule R (⨂[R] i, V i)) : Prop :=
  ∃ m : ∀ i, V i, (∀ i, m i ≠ 0) ∧ L = Submodule.span R {⨂ₜ[R] i, m i}

/-- Logical characterization of `PiTensorProduct.IsDecomposableSubspace`. -/
@[grind =]
theorem isDecomposableSubspace_iff {L : Submodule R (⨂[R] i, V i)} :
    IsDecomposableSubspace R V L ↔
      ∃ m : ∀ i, V i, (∀ i, m i ≠ 0) ∧ L = Submodule.span R {⨂ₜ[R] i, m i} :=
  Iff.rfl

/-- For any tuple of nonzero vectors `m i ≠ 0`, `Submodule.span R {⨂ₜ[R] i, m i}` satisfies
`PiTensorProduct.IsDecomposableSubspace`. -/
theorem isDecomposableSubspace_span_tprod {m : ∀ i, V i} (hm : ∀ i, m i ≠ 0) :
    IsDecomposableSubspace R V (Submodule.span R {⨂ₜ[R] i, m i}) :=
  ⟨m, hm, rfl⟩

/-- `PiTensorProduct.braidCongr` preserves `PiTensorProduct.IsDecomposableSubspace`. -/
theorem IsDecomposableSubspace.map_braidCongr
    {V₁ : ι₁ → Type*} [∀ i, AddCommMonoid (V₁ i)] [∀ i, Module R (V₁ i)]
    {V₂ : ι₂ → Type*} [∀ j, AddCommMonoid (V₂ j)] [∀ j, Module R (V₂ j)]
    (σ : ι₂ ≃ ι₁) (ψ : ∀ j : ι₂, V₁ (σ j) ≃ₗ[R] V₂ j)
    {L : Submodule R (⨂[R] i, V₁ i)} (hL : IsDecomposableSubspace R V₁ L) :
    IsDecomposableSubspace R V₂ (L.map (braidCongr R V₁ V₂ σ ψ).toLinearMap) := by
  rcases hL with ⟨m, hm, rfl⟩
  refine ⟨fun j ↦ ψ j (m (σ j)), fun j ↦ (ψ j).map_ne_zero_iff.mpr (hm (σ j)), ?_⟩
  rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_toLinearMap, braidCongr_tprod]

end PiTensorProduct

end DecomposableTensors

section DecomposableWitnesses

namespace PiTensorProduct

/-- Empty-index separation witness: over any nontrivial commutative semiring `R` and any empty
index type `ι`, the zero tensor `0 : ⨂[R] i, V i` is not indexed-decomposable (since the unique
pure tensor corresponds to `1 : R` under `PiTensorProduct.isEmptyEquiv`), contrasting with
`TensorProduct.IsDecomposable.zero` for binary tensor products. -/
theorem not_isDecomposable_zero_of_isEmpty {R : Type*} [CommSemiring R] [Nontrivial R]
    {ι : Type*} [IsEmpty ι]
    {V : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)] :
    ¬ IsDecomposable R V (0 : ⨂[R] i, V i) := by
  rintro ⟨m, hm⟩
  have h := congrArg (PiTensorProduct.isEmptyEquiv ι) hm
  simp only [isEmptyEquiv_apply_tprod, map_zero] at h
  exact one_ne_zero h

/-- Higher-arity separation witness: over any nontrivial commutative semiring `R`, there exists a
binary-decomposable tensor `z : (⨂[R] _ : Fin 2, (Fin 2 → R)) ⊗[R] (⨂[R] _ : Unit, (Fin 2 → R))`
whose image under `PiTensorProduct.tmulEquivDep` is not indexed-decomposable in
`⨂[R] _ : Fin 2 ⊕ Unit, (Fin 2 → R)`. -/
theorem exists_tensorProduct_isDecomposable_and_not_isDecomposable_tmulEquivDep
    {R : Type*} [CommSemiring R] [Nontrivial R] :
    ∃ z : (⨂[R] _ : Fin 2, (Fin 2 → R)) ⊗[R] (⨂[R] _ : Unit, (Fin 2 → R)),
      TensorProduct.IsDecomposable R z ∧
      ¬ PiTensorProduct.IsDecomposable R (fun _ : Fin 2 ⊕ Unit ↦ Fin 2 → R)
          (tmulEquivDep R (fun _ : Fin 2 ⊕ Unit ↦ Fin 2 → R) z) := by
  let b := Pi.basisFun R (Fin 2)
  let u : ⨂[R] _ : Fin 2, (Fin 2 → R) := (⨂ₜ[R] _ : Fin 2, b 0) + (⨂ₜ[R] _ : Fin 2, b 1)
  let v : ⨂[R] _ : Unit, (Fin 2 → R) := ⨂ₜ[R] _ : Unit, b 0
  refine ⟨u ⊗ₜ[R] v, TensorProduct.IsDecomposable.tmul u v, ?_⟩
  rw [isDecomposable_tmulEquivDep_iff]
  rintro ⟨a, c, ha, _, hac⟩
  let φ : (⨂[R] _ : Unit, (Fin 2 → R)) →ₗ[R] R :=
    (b.coord 0).comp (subsingletonEquiv (R := R) (s := fun _ : Unit ↦ Fin 2 → R) ()).toLinearMap
  have hφ : φ v = 1 := by
    simp [φ, v, b]
  have hcomp := congrArg (LinearMap.tensorComponent φ) hac
  simp only [LinearMap.tensorComponent_tmul, hφ, one_smul] at hcomp
  have hu : PiTensorProduct.IsDecomposable R (fun _ : Fin 2 ↦ Fin 2 → R) u := by
    rw [← hcomp]
    exact ha.smul (φ c)
  rw [isDecomposable_iff_tensorProduct_finTwoEquiv] at hu
  simp only [u, map_add, finTwoEquiv_tprod] at hu
  exact TensorProduct.not_isDecomposable_tmul_add_tmul b b hu

variable {K : Type*} [Field K]

/-- For a vector space `W` over a field `K` with a two-element basis `b : Module.Basis (Fin 2) K W`,
the rank-`2` tensor `(⨂ₜ[K] _ : Fin 2, b 0) + (⨂ₜ[K] _ : Fin 2, b 1)` is not decomposable. -/
theorem not_isDecomposable_tprod_add_tprod_of_basis
    {W : Type*} [AddCommGroup W] [Module K W]
    (b : Module.Basis (Fin 2) K W) :
    ¬ IsDecomposable K (fun _ : Fin 2 ↦ W)
      ((⨂ₜ[K] _ : Fin 2, b 0) + (⨂ₜ[K] _ : Fin 2, b 1)) := by
  rw [isDecomposable_iff_tensorProduct_finTwoEquiv, map_add, finTwoEquiv_tprod, finTwoEquiv_tprod]
  exact TensorProduct.not_isDecomposable_tmul_add_tmul b b

/-- Negative witness on `Fin 2 → K`: the sum of the two diagonal standard basis tensors in
`⨂[K] _ : Fin 2, (Fin 2 → K)` does not satisfy `PiTensorProduct.IsDecomposable`. -/
theorem not_isDecomposable_fin_two :
    ¬ IsDecomposable K (fun _ : Fin 2 ↦ Fin 2 → K)
      ((⨂ₜ[K] _ : Fin 2, Pi.basisFun K (Fin 2) 0) +
        (⨂ₜ[K] _ : Fin 2, Pi.basisFun K (Fin 2) 1)) :=
  not_isDecomposable_tprod_add_tprod_of_basis (Pi.basisFun K (Fin 2))

/-- Positive witness on `Fin 2 → K`: the line spanned by `⨂ₜ[K] _ : Fin 2, Pi.basisFun K (Fin 2) 0`
satisfies `PiTensorProduct.IsDecomposableSubspace`. -/
theorem isDecomposableSubspace_span_single_fin_two :
    IsDecomposableSubspace K (fun _ : Fin 2 ↦ Fin 2 → K)
      (Submodule.span K {⨂ₜ[K] _ : Fin 2, Pi.basisFun K (Fin 2) 0}) :=
  isDecomposableSubspace_span_tprod (fun _ ↦ (Pi.basisFun K (Fin 2)).ne_zero 0)

/-- Negative witness: over a field `K` and a finite index type `ι`, `⊥` does not satisfy
`PiTensorProduct.IsDecomposableSubspace`. -/
theorem not_isDecomposableSubspace_bot {ι : Type*} [Finite ι]
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] :
    ¬ IsDecomposableSubspace K V ⊥ := by
  rintro ⟨m, hm, hbot⟩
  have hmem : (⨂ₜ[K] i, m i) ∈ (⊥ : Submodule K (⨂[K] i, V i)) := by
    rw [hbot]
    exact Submodule.subset_span rfl
  exact tprod_ne_zero_pi_tensor_product hm ((Submodule.mem_bot K).mp hmem)

end PiTensorProduct

end DecomposableWitnesses

section SumElimTensorProduct

open scoped Sum

namespace PiTensorProduct

universe u

variable (K : Type*) [Field K]
variable {ι₁ ι₂ : Type*}
variable (V : ι₁ → Type u) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
variable (W : ι₂ → Type u) [∀ j, AddCommGroup (W j)] [∀ j, Module K (W j)]

private theorem map_tmulEquivDep_map₂_span_tprod
    {N : ι₁ ⊕ ι₂ → Type*} [∀ x, AddCommGroup (N x)] [∀ x, Module K (N x)]
    (P₁ : (∀ i, N (.inl i)) → Prop) (P₂ : (∀ j, N (.inr j)) → Prop) :
    (Submodule.map₂ (TensorProduct.mk K (⨂[K] i, N (.inl i)) (⨂[K] j, N (.inr j)))
        (Submodule.span K {t | ∃ f, P₁ f ∧ (⨂ₜ[K] i, f i) = t})
        (Submodule.span K {t | ∃ g, P₂ g ∧ (⨂ₜ[K] j, g j) = t})).map
      (PiTensorProduct.tmulEquivDep K N).toLinearMap =
      Submodule.span K
        {t | ∃ f : ∀ x, N x,
          P₁ (fun i ↦ f (.inl i)) ∧ P₂ (fun j ↦ f (.inr j)) ∧ (⨂ₜ[K] x, f x) = t} := by
  rw [Submodule.map₂_span_span, Submodule.map_span]
  congr 1
  ext t
  simp only [Set.mem_image, Set.mem_image2, Set.mem_ofPred_eq, LinearEquiv.coe_toLinearMap,
    TensorProduct.mk_apply]
  constructor
  · rintro ⟨_, ⟨_, ⟨f₁, hf₁, rfl⟩, _, ⟨f₂, hf₂, rfl⟩, rfl⟩, rfl⟩
    exact ⟨Sum.rec f₁ f₂, hf₁, hf₂, (PiTensorProduct.tmulEquivDep_apply K N f₁ f₂).symm⟩
  · rintro ⟨f, hf₁, hf₂, rfl⟩
    refine ⟨(⨂ₜ[K] i, f (.inl i)) ⊗ₜ[K] (⨂ₜ[K] j, f (.inr j)),
      ⟨_, ⟨_, hf₁, rfl⟩, _, ⟨_, hf₂, rfl⟩, rfl⟩, ?_⟩
    rw [PiTensorProduct.tmulEquivDep_apply]
    congr 1
    funext x
    cases x <;> rfl

/-- Slot annihilator decomposition at `Sum.inl i` across `Sum.elim V W` under
`PiTensorProduct.tmulEquivDep`. -/
theorem annihilatorSubspace_sumElim_inl [DecidableEq ι₁] [DecidableEq ι₂]
    (i : ι₁) (ℓ : Projectivization K (V i)) :
    annihilatorSubspace K (Sum.elim V W) (Sum.inl i) ℓ =
      (Submodule.map₂ (TensorProduct.mk K _ _)
        (annihilatorSubspace K V i ℓ) ⊤).map
        (PiTensorProduct.tmulEquivDep K
          (fun x : ι₁ ⊕ ι₂ ↦ Module.Dual K (Sum.elim V W x))).toLinearMap := by
  let ℓ' : Projectivization K (Sum.elim V W (Sum.inl i)) := ℓ
  have h := (map_tmulEquivDep_map₂_span_tprod K
    (N := fun x : ι₁ ⊕ ι₂ ↦ Module.Dual K (Sum.elim V W x))
    (fun f ↦ f i ∈ ℓ'.submodule.dualAnnihilator) (fun _ ↦ True)).symm
  simp only [true_and] at h
  rw [← annihilatorSubspace_eq_span (V := Sum.elim V W) (Sum.inl i) ℓ',
    ← annihilatorSubspace_eq_span (V := fun i₁ ↦ Sum.elim V W (.inl i₁)) i ℓ',
    show Submodule.span K {t | ∃ g : ∀ j, Module.Dual K (Sum.elim V W (.inr j)),
      (⨂ₜ[K] j, g j) = t} = ⊤ from PiTensorProduct.span_tprod_eq_top] at h
  exact h

/-- Slot annihilator decomposition at `Sum.inr j` across `Sum.elim V W` under
`PiTensorProduct.tmulEquivDep`. -/
theorem annihilatorSubspace_sumElim_inr [DecidableEq ι₁] [DecidableEq ι₂]
    (j : ι₂) (ℓ : Projectivization K (W j)) :
    annihilatorSubspace K (Sum.elim V W) (Sum.inr j) ℓ =
      (Submodule.map₂ (TensorProduct.mk K _ _)
        ⊤ (annihilatorSubspace K W j ℓ)).map
        (PiTensorProduct.tmulEquivDep K
          (fun x : ι₁ ⊕ ι₂ ↦ Module.Dual K (Sum.elim V W x))).toLinearMap := by
  let ℓ' : Projectivization K (Sum.elim V W (Sum.inr j)) := ℓ
  have h := (map_tmulEquivDep_map₂_span_tprod K
    (N := fun x : ι₁ ⊕ ι₂ ↦ Module.Dual K (Sum.elim V W x))
    (fun _ ↦ True) (fun g ↦ g j ∈ ℓ'.submodule.dualAnnihilator)).symm
  simp only [true_and] at h
  rw [← annihilatorSubspace_eq_span (V := Sum.elim V W) (Sum.inr j) ℓ',
    ← annihilatorSubspace_eq_span (V := fun i₂ ↦ Sum.elim V W (.inr i₂)) j ℓ',
    show Submodule.span K {t | ∃ f : ∀ i, Module.Dual K (Sum.elim V W (.inl i)),
      (⨂ₜ[K] i, f i) = t} = ⊤ from PiTensorProduct.span_tprod_eq_top] at h
  exact h

end PiTensorProduct

end SumElimTensorProduct

section CofiniteSlotAnnihilator

namespace PiTensorProduct

variable {K : Type*} [Field K]
variable {ι : Type*} [DecidableEq ι]
variable {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module K (U i)]

/-- For a one-dimensional subspace `S ≤ ⨂[K] i, Module.Dual K (U i)` and a slot `i : ι` with
`Module.finrank K (U i) = 2`, the set `{ℓ : ℙ K (U i) | S ≤ annihilatorSubspace K U i ℓ}` has at
most one element and is therefore finite. -/
theorem finite_le_annihilatorSubspace
    (S : Submodule K (⨂[K] i, Module.Dual K (U i)))
    (hS : Module.finrank K S = 1)
    (i : ι) (hUi : Module.finrank K (U i) = 2) :
    {ℓ : Projectivization K (U i) | S ≤ annihilatorSubspace K U i ℓ}.Finite := by
  apply Set.Subsingleton.finite
  intro ℓ₁ hℓ₁ ℓ₂ hℓ₂
  by_contra hne
  have hbot : S ≤ ⊥ := by
    rw [← annihilatorSubspace_inf_eq_bot_of_ne hUi hne]
    exact le_inf hℓ₁ hℓ₂
  have hS_bot : S = ⊥ := le_bot_iff.mp hbot
  rw [hS_bot, finrank_bot] at hS
  exact zero_ne_one hS

/-- For a one-dimensional subspace `S ≤ ⨂[K] i, Module.Dual K (U i)` and a slot `i : ι` with
`Module.finrank K (U i) = 2`, cofinitely many `ℓ : ℙ K (U i)` satisfy
`¬ S ≤ annihilatorSubspace K U i ℓ`. -/
theorem eventually_cofinite_not_le_annihilatorSubspace
    (S : Submodule K (⨂[K] i, Module.Dual K (U i)))
    (hS : Module.finrank K S = 1)
    (i : ι) (hUi : Module.finrank K (U i) = 2) :
    ∀ᶠ ℓ : Projectivization K (U i) in Filter.cofinite,
      ¬ S ≤ annihilatorSubspace K U i ℓ := by
  rw [Filter.eventually_cofinite]
  simpa using finite_le_annihilatorSubspace S hS i hUi

/-- Over an infinite field `K`, if `Module.finrank K S = 1` and `Module.finrank K (U i) = 2`, then
infinitely many `ℓ : ℙ K (U i)` satisfy `¬ S ≤ annihilatorSubspace K U i ℓ`. -/
theorem infinite_not_le_annihilatorSubspace [Infinite K]
    (S : Submodule K (⨂[K] i, Module.Dual K (U i)))
    (hS : Module.finrank K S = 1)
    (i : ι) (hUi : Module.finrank K (U i) = 2) :
    {ℓ : Projectivization K (U i) | ¬ S ≤ annihilatorSubspace K U i ℓ}.Infinite := by
  have : Infinite (Projectivization K (U i)) :=
    Projectivization.infinite_of_two_le_finrank (by rw [hUi])
  exact (finite_le_annihilatorSubspace S hS i hUi).infinite_compl

end PiTensorProduct

end CofiniteSlotAnnihilator
