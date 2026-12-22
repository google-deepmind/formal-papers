/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.SchurRing.Basic
public import PaperLib.Combinatorics.Digraph.Cayley
public import PaperLib.Combinatorics.SimpleGraph.GraphicalRegularRep

/-!
# Basic Cayley Digraphs, Muzychuk–Ponomarenko Duality, and Weisfeiler's GRR Criterion

This module connects the algebraic theory of Schur rings over a finite group `Γ` to Cayley
digraphs, two-step directed walk enumeration, permutation automorphism groups, and graphical
regular representations (GRRs):

1. **Basic Cayley digraphs and walk-count interpretation of structure constants**:
   `SchurRing.basicCayleyDigraph`, the two-step walk bijection `SchurRing.twoStepWalkEquiv`, the
   general convolution walk-count formula `SchurRing.ncard_twoStepWalk_eq_coeff_mul_simpleQuantity`,
   and the structure-constant specialization `SchurRing.ncard_twoStepWalk_eq_structConst`.
2. **Permutation automorphism groups and regular left translations**:
   permutation automorphism subgroups `SchurRing.cayleyDigraphAut`,
   `SchurRing.cayleySimpleGraphAut`, and `SchurRing.autGroup`, canonical group isomorphisms with
   bundled relation/graph automorphisms (`SchurRing.cayleyDigraphAutMulEquiv`,
   `SchurRing.cayleySimpleGraphAutMulEquiv`), undirected-to-directed comparison identities, and
   the simply transitive left regular permutation subgroup `SchurRing.leftMulSubgroup`.
3. **Muzychuk–Ponomarenko automorphism duality**:
   antitonicity of `SchurRing.autGroup`, the permutation-invariant Schur ring `SchurRing.ofPerm`,
   the Galois polarity `SchurRing.le_ofPerm_iff_mem_autGroup`, and the duality theorems
   `SchurRing.cayleyDigraphAut_eq_autGroup_ofSet` and
   `SchurRing.cayleySimpleGraphAut_eq_autGroup_ofSet`.
4. **Automorphisms of `⊤` / `⊥`, Weisfeiler's GRR criterion, and witnesses**:
   `SchurRing.autGroup_top`, `SchurRing.autGroup_bot`, Weisfeiler's sufficient criterion
   `SchurRing.isGRR_mulCayley_of_isTrivial_ofSet`, a non-abelian `12`-vertex positive witness on
   `DihedralGroup 6` (`SchurRing.isTrivial_ofSet_dihedralSixGRRSet`), and a sharpness witness on
   `Multiplicative (ZMod 3)` (`SchurRing.exists_isTrivial_ofSet_not_isGRR_of_not_symm`) showing
   that symmetry `C⁻¹ = C` cannot be dropped for `SimpleGraph.mulCayley C`.

## Main declarations

* `SchurRing.basicCayleyDigraph`, `SchurRing.twoStepWalkEquiv`,
  `SchurRing.ncard_twoStepWalk_eq_coeff_mul_simpleQuantity`,
  `SchurRing.ncard_twoStepWalk_eq_structConst`: basic Cayley digraphs and two-step walk
  enumeration.
* `SchurRing.cayleyDigraphAut`, `SchurRing.cayleyDigraphAutMulEquiv`,
  `SchurRing.cayleySimpleGraphAut`, `SchurRing.cayleySimpleGraphAutMulEquiv`,
  `SchurRing.cayleySimpleGraphAut_eq_cayleyDigraphAut_symmCore`,
  `SchurRing.cayleySimpleGraphAut_eq_cayleyDigraphAut`, `SchurRing.autGroup`,
  `SchurRing.leftMulPermHom`, `SchurRing.leftMulSubgroup`, `SchurRing.leftMulSubgroupMulEquiv`,
  `SchurRing.instIsSimplyTransitiveLeftMulSubgroup`: automorphism subgroups and regular left
  translations.
* `SchurRing.autGroup_le_cayleyDigraphAut_of_simpleQuantity_mem`, `SchurRing.autGroup_anti`,
  `SchurRing.ofPerm`, `SchurRing.mem_cayleyDigraphAut_iff_simpleQuantity_mem_ofPerm`,
  `SchurRing.le_ofPerm_iff_mem_autGroup`, `SchurRing.cayleyDigraphAut_eq_autGroup_ofSet`,
  `SchurRing.cayleyDigraphIsoAutGroupMulEquiv`,
  `SchurRing.cayleySimpleGraphAut_eq_autGroup_ofSet`,
  `SchurRing.cayleySimpleGraphIsoAutGroupMulEquiv`: Muzychuk–Ponomarenko duality.
* `SchurRing.autGroup_top`, `SchurRing.autGroup_bot`,
  `SchurRing.autGroup_eq_leftMulSubgroup_of_isTrivial`,
  `SchurRing.cayleyDigraphAut_eq_leftMulSubgroup_of_isTrivial_ofSet`,
  `SchurRing.cayleySimpleGraphAut_eq_leftMulSubgroup_of_isTrivial_ofSet`,
  `SchurRing.isGRR_mulCayley_of_isTrivial_ofSet`,
  `SchurRing.isGRR_mulCayley_of_isTrivial_ofSet_union_inv`,
  `SchurRing.isTrivial_ofSet_dihedralSixGRRSet`,
  `SchurRing.exists_isTrivial_ofSet_not_isGRR_of_not_symm`: Weisfeiler's GRR criterion and
  positive/sharpness witnesses.

## References

* Josef Lauri, Jonathan Ebejer, *Using Schur Rings to Produce GRRs for Dihedral Groups*,
  arXiv:2401.02305 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace SchurRing

/-! ### 1. Basic Cayley Digraphs and Two-Step Walk Interpretation of Structure Constants -/

section WalkCount
variable {Γ : Type*} [Group Γ]

/-- The **basic Cayley digraph** associated to a subset `B : Set Γ`, with directed arcs `(u, v)`
characterized by `u⁻¹ * v ∈ B`. -/
def basicCayleyDigraph (B : Set Γ) : Digraph Γ :=
  Digraph.cayley Γ B

/-- Definitional unfolding of `SchurRing.basicCayleyDigraph`. -/
theorem basicCayleyDigraph_def (B : Set Γ) :
    basicCayleyDigraph B = Digraph.cayley Γ B := rfl

/-- Adjacency characterization for `SchurRing.basicCayleyDigraph`. -/
@[simp, grind =] theorem basicCayleyDigraph_adj (B : Set Γ) (u v : Γ) :
    (basicCayleyDigraph B).Adj u v ↔ u⁻¹ * v ∈ B := Iff.rfl

/-- Canonical bijection between intermediate vertices `w : Γ` forming a two-step directed walk
`u → w → v` in `Digraph.cayley Γ B₁` and `Digraph.cayley Γ B₂` and pairs `(x, y) ∈ B₁ × B₂`
multiplying to `u⁻¹ * v`. -/
def twoStepWalkEquiv (B₁ B₂ : Set Γ) (u v : Γ) :
    {w : Γ | (Digraph.cayley Γ B₁).Adj u w ∧ (Digraph.cayley Γ B₂).Adj w v} ≃
      {p : Γ × Γ | p.1 ∈ B₁ ∧ p.2 ∈ B₂ ∧ p.1 * p.2 = u⁻¹ * v} where
  toFun w := ⟨(u⁻¹ * w.val, w.val⁻¹ * v), (Digraph.cayley_adj B₁ u w.val).mp w.property.1,
    (Digraph.cayley_adj B₂ w.val v).mp w.property.2, by simp only [mul_assoc, mul_inv_cancel_left]⟩
  invFun p := ⟨u * p.val.1, by
    change (Digraph.cayley Γ B₁).Adj u (u * p.val.1) ∧ (Digraph.cayley Γ B₂).Adj (u * p.val.1) v
    rw [Digraph.cayley_adj, Digraph.cayley_adj, inv_mul_cancel_left]
    refine ⟨p.property.1, ?_⟩
    have hprod : (u * p.val.1)⁻¹ * v = p.val.2 := by
      calc (u * p.val.1)⁻¹ * v = p.val.1⁻¹ * (u⁻¹ * v) := by simp only [mul_inv_rev, mul_assoc]
        _ = p.val.1⁻¹ * (p.val.1 * p.val.2) := congrArg (p.val.1⁻¹ * ·) p.property.2.2.symm
        _ = p.val.2 := inv_mul_cancel_left p.val.1 p.val.2
    exact hprod ▸ p.property.2.1⟩
  left_inv w := Subtype.ext (mul_inv_cancel_left u w.val)
  right_inv p := Subtype.ext <| Prod.ext (inv_mul_cancel_left u p.val.1) <| by
    calc (u * p.val.1)⁻¹ * v = p.val.1⁻¹ * (u⁻¹ * v) := by simp only [mul_inv_rev, mul_assoc]
      _ = p.val.1⁻¹ * (p.val.1 * p.val.2) := congrArg (p.val.1⁻¹ * ·) p.property.2.2.symm
      _ = p.val.2 := inv_mul_cancel_left p.val.1 p.val.2

@[simp] theorem twoStepWalkEquiv_apply_coe (B₁ B₂ : Set Γ) (u v : Γ)
    (w : {w : Γ | (Digraph.cayley Γ B₁).Adj u w ∧ (Digraph.cayley Γ B₂).Adj w v}) :
    (twoStepWalkEquiv B₁ B₂ u v w : Γ × Γ) = (u⁻¹ * w.val, w.val⁻¹ * v) := rfl

@[simp] theorem twoStepWalkEquiv_symm_apply_coe (B₁ B₂ : Set Γ) (u v : Γ)
    (p : {p : Γ × Γ | p.1 ∈ B₁ ∧ p.2 ∈ B₂ ∧ p.1 * p.2 = u⁻¹ * v}) :
    ((twoStepWalkEquiv B₁ B₂ u v).symm p : Γ) = u * p.val.1 := rfl

/-- Over a finite group `Γ`, the number of intermediate vertices `w` forming a two-step directed
walk from `u` to `v` through `Digraph.cayley Γ B₁` and `Digraph.cayley Γ B₂` equals the
coefficient of `u⁻¹ * v` in `simpleQuantity B₁ * simpleQuantity B₂`. -/
theorem ncard_twoStepWalk_eq_coeff_mul_simpleQuantity [Finite Γ] (B₁ B₂ : Set Γ) (u v : Γ) :
    ({w : Γ | (Digraph.cayley Γ B₁).Adj u w ∧ (Digraph.cayley Γ B₂).Adj w v}.ncard : ℤ) =
      (simpleQuantity B₁ * simpleQuantity B₂).coeff (u⁻¹ * v) := by
  rw [coeff_mul_simpleQuantity, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (twoStepWalkEquiv B₁ B₂ u v)]

/-- For basic sets `B₁, B₂, B₃ ∈ S.basicSets` of a Schur ring `S` and any directed arc `(u, v)` of
`Digraph.cayley Γ B₃`, the number of two-step directed walks from `u` to `v` via `B₁` and `B₂`
equals the structure constant `structConst B₁ B₂ B₃`. -/
theorem ncard_twoStepWalk_eq_structConst [Finite Γ] {S : SchurRing Γ} {B₁ B₂ B₃ : Set Γ}
    {u v : Γ} (h₁ : B₁ ∈ S.basicSets) (h₂ : B₂ ∈ S.basicSets) (h₃ : B₃ ∈ S.basicSets)
    (hadj : (Digraph.cayley Γ B₃).Adj u v) :
    {w : Γ | (Digraph.cayley Γ B₁).Adj u w ∧ (Digraph.cayley Γ B₂).Adj w v}.ncard =
      structConst B₁ B₂ B₃ := by
  apply Nat.cast_injective (R := ℤ)
  rw [ncard_twoStepWalk_eq_coeff_mul_simpleQuantity,
    coeff_mul_simpleQuantity_of_mem_basicSets h₁ h₂ h₃ ((Digraph.cayley_adj B₃ u v).mp hadj)]

end WalkCount

/-! ### 2. Permutation Automorphism Subgroups and Regular Left Translations -/

section Automorphisms
variable {Γ : Type*} [Group Γ]

/-- The permutation automorphism subgroup `Aut(Cay→(Γ, C)) ≤ Equiv.Perm Γ` of the Cayley digraph
`Digraph.cayley Γ C`, consisting of all permutations preserving directed arcs. -/
def cayleyDigraphAut (C : Set Γ) : Subgroup (Equiv.Perm Γ) where
  carrier := {σ : Equiv.Perm Γ |
    ∀ u v : Γ, (Digraph.cayley Γ C).Adj (σ u) (σ v) ↔ (Digraph.cayley Γ C).Adj u v}
  one_mem' _ _ := Iff.rfl
  mul_mem' {σ τ} hσ hτ u v := (hσ (τ u) (τ v)).trans (hτ u v)
  inv_mem' {σ} hσ u v := by
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using (hσ (σ⁻¹ u) (σ⁻¹ v)).symm

/-- Underlying carrier set of `SchurRing.cayleyDigraphAut`. -/
theorem cayleyDigraphAut_def (C : Set Γ) :
    (cayleyDigraphAut C : Set (Equiv.Perm Γ)) =
      {σ : Equiv.Perm Γ |
        ∀ u v : Γ, (Digraph.cayley Γ C).Adj (σ u) (σ v) ↔ (Digraph.cayley Γ C).Adj u v} := rfl

/-- Membership characterization of `SchurRing.cayleyDigraphAut` in terms of connection steps. -/
@[simp, grind =] theorem mem_cayleyDigraphAut_iff {C : Set Γ} {σ : Equiv.Perm Γ} :
    σ ∈ cayleyDigraphAut C ↔ ∀ u v : Γ, (σ u)⁻¹ * σ v ∈ C ↔ u⁻¹ * v ∈ C := Iff.rfl

/-- Membership characterization of `SchurRing.cayleyDigraphAut` in terms of digraph adjacency. -/
theorem mem_cayleyDigraphAut_iff_adj {C : Set Γ} {σ : Equiv.Perm Γ} :
    σ ∈ cayleyDigraphAut C ↔
      ∀ u v : Γ, (Digraph.cayley Γ C).Adj (σ u) (σ v) ↔ (Digraph.cayley Γ C).Adj u v := Iff.rfl

/-- Canonical group isomorphism between the relation automorphism group of `Digraph.cayley Γ C`
and `SchurRing.cayleyDigraphAut C`. -/
def cayleyDigraphAutMulEquiv (C : Set Γ) :
    ((Digraph.cayley Γ C).Iso (Digraph.cayley Γ C)) ≃* cayleyDigraphAut C where
  toFun e := ⟨e.toEquiv, fun _ _ ↦ e.map_rel_iff⟩
  invFun σ := { toEquiv := σ.val, map_rel_iff' := σ.property _ _ }
  left_inv _ := RelIso.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)

@[simp] theorem coe_cayleyDigraphAutMulEquiv_apply (C : Set Γ)
    (e : (Digraph.cayley Γ C).Iso (Digraph.cayley Γ C)) :
    (cayleyDigraphAutMulEquiv C e : Equiv.Perm Γ) = e.toEquiv := rfl

@[simp] theorem cayleyDigraphAutMulEquiv_symm_apply (C : Set Γ) (σ : cayleyDigraphAut C) (x : Γ) :
    (cayleyDigraphAutMulEquiv C).symm σ x = (σ : Equiv.Perm Γ) x := rfl

/-- Inverting a connection set preserves its Cayley digraph automorphism group. -/
theorem cayleyDigraphAut_inv (C : Set Γ) : cayleyDigraphAut C⁻¹ = cayleyDigraphAut C := by
  ext σ; simp only [mem_cayleyDigraphAut_iff, Set.mem_inv, mul_inv_rev, inv_inv]
  exact ⟨fun h u v ↦ h v u, fun h u v ↦ h v u⟩

/-- Removing the identity element from a connection set preserves `SchurRing.cayleyDigraphAut`. -/
theorem cayleyDigraphAut_sdiff_singleton_one (C : Set Γ) :
    cayleyDigraphAut (C \ {1}) = cayleyDigraphAut C := by
  ext σ; simp only [mem_cayleyDigraphAut_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    inv_mul_eq_one, σ.injective.eq_iff]
  refine ⟨fun h u v ↦ ?_, fun h u v ↦ and_congr_left fun _ ↦ h u v⟩
  by_cases huv : u = v
  · subst huv; simp only [inv_mul_cancel]
  · exact ⟨fun hC ↦ ((h u v).mp ⟨hC, huv⟩).1, fun hC ↦ ((h u v).mpr ⟨hC, huv⟩).1⟩

/-- The permutation automorphism subgroup `Aut(Cay(Γ, C)) ≤ Equiv.Perm Γ` of the undirected Cayley
simple graph `SimpleGraph.mulCayley C`. -/
def cayleySimpleGraphAut (C : Set Γ) : Subgroup (Equiv.Perm Γ) where
  carrier := {σ : Equiv.Perm Γ |
    ∀ u v : Γ, (SimpleGraph.mulCayley C).Adj (σ u) (σ v) ↔ (SimpleGraph.mulCayley C).Adj u v}
  one_mem' _ _ := Iff.rfl
  mul_mem' {σ τ} hσ hτ u v := (hσ (τ u) (τ v)).trans (hτ u v)
  inv_mem' {σ} hσ u v := by
    simpa only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] using (hσ (σ⁻¹ u) (σ⁻¹ v)).symm

/-- Underlying carrier set of `SchurRing.cayleySimpleGraphAut`. -/
theorem cayleySimpleGraphAut_def (C : Set Γ) :
    (cayleySimpleGraphAut C : Set (Equiv.Perm Γ)) =
      {σ : Equiv.Perm Γ | ∀ u v : Γ,
        (SimpleGraph.mulCayley C).Adj (σ u) (σ v) ↔ (SimpleGraph.mulCayley C).Adj u v} := rfl

/-- Membership characterization for `SchurRing.cayleySimpleGraphAut`. -/
@[simp, grind =] theorem mem_cayleySimpleGraphAut_iff {C : Set Γ} {σ : Equiv.Perm Γ} :
    σ ∈ cayleySimpleGraphAut C ↔
      ∀ u v : Γ, (SimpleGraph.mulCayley C).Adj (σ u) (σ v) ↔ (SimpleGraph.mulCayley C).Adj u v :=
  Iff.rfl

/-- Canonical group isomorphism between the graph automorphism group of `SimpleGraph.mulCayley C`
and `SchurRing.cayleySimpleGraphAut C`. -/
def cayleySimpleGraphAutMulEquiv (C : Set Γ) :
    (SimpleGraph.mulCayley C ≃g SimpleGraph.mulCayley C) ≃* cayleySimpleGraphAut C where
  toFun e := ⟨e.toEquiv, fun _ _ ↦ e.map_rel_iff⟩
  invFun σ := { toEquiv := σ.val, map_rel_iff' := σ.property _ _ }
  left_inv _ := RelIso.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)
  map_mul' _ _ := Subtype.ext (Equiv.ext fun _ ↦ rfl)

@[simp] theorem coe_cayleySimpleGraphAutMulEquiv_apply (C : Set Γ)
    (e : SimpleGraph.mulCayley C ≃g SimpleGraph.mulCayley C) :
    (cayleySimpleGraphAutMulEquiv C e : Equiv.Perm Γ) = e.toEquiv := rfl

@[simp] theorem cayleySimpleGraphAutMulEquiv_symm_apply (C : Set Γ) (σ : cayleySimpleGraphAut C)
    (x : Γ) : (cayleySimpleGraphAutMulEquiv C).symm σ x = (σ : Equiv.Perm Γ) x := rfl

/-- Every automorphism of the Cayley digraph `Digraph.cayley Γ C` is an automorphism of the
underlying Cayley simple graph `SimpleGraph.mulCayley C`. -/
theorem cayleyDigraphAut_le_cayleySimpleGraphAut (C : Set Γ) :
    cayleyDigraphAut C ≤ cayleySimpleGraphAut C := by
  intro σ hσ; rw [mem_cayleySimpleGraphAut_iff]; intro u v
  rw [SimpleGraph.mulCayley_adj, SimpleGraph.mulCayley_adj, ne_eq, σ.injective.eq_iff,
    mem_cayleyDigraphAut_iff.mp hσ u v, mem_cayleyDigraphAut_iff.mp hσ v u]

/-- For every `C : Set Γ`, the automorphism group of `SimpleGraph.mulCayley C` coincides with the
Cayley digraph automorphism group of the loopless symmetrization `(C ∪ C⁻¹) \ {1}`. -/
theorem cayleySimpleGraphAut_eq_cayleyDigraphAut_symmCore (C : Set Γ) :
    cayleySimpleGraphAut C = cayleyDigraphAut ((C ∪ C⁻¹) \ {1}) := by
  have hadj : ∀ x y : Γ, (SimpleGraph.mulCayley C).Adj x y ↔ x⁻¹ * y ∈ (C ∪ C⁻¹) \ {1} :=
    fun x y ↦ by
      rw [SimpleGraph.mulCayley_adj, Set.mem_sdiff, Set.mem_union, Set.mem_inv,
        Set.mem_singleton_iff, mul_inv_rev, inv_inv, ne_eq, inv_mul_eq_one, and_comm]
  ext σ; simp only [mem_cayleySimpleGraphAut_iff, mem_cayleyDigraphAut_iff, hadj]

/-- For every `C : Set Γ`, the automorphism group of `SimpleGraph.mulCayley C` coincides with the
Cayley digraph automorphism group of `C ∪ C⁻¹`. -/
theorem cayleySimpleGraphAut_eq_cayleyDigraphAut_union_inv (C : Set Γ) :
    cayleySimpleGraphAut C = cayleyDigraphAut (C ∪ C⁻¹) := by
  rw [cayleySimpleGraphAut_eq_cayleyDigraphAut_symmCore, cayleyDigraphAut_sdiff_singleton_one]

/-- When `C : Set Γ` is inverse-closed (`C⁻¹ = C`), the automorphism groups of
`SimpleGraph.mulCayley C` and `Digraph.cayley Γ C` coincide. -/
theorem cayleySimpleGraphAut_eq_cayleyDigraphAut {C : Set Γ} (hsym : C⁻¹ = C) :
    cayleySimpleGraphAut C = cayleyDigraphAut C := by
  rw [cayleySimpleGraphAut_eq_cayleyDigraphAut_union_inv, hsym, Set.union_self]

/-- The **automorphism group** `Aut(S) ≤ Equiv.Perm Γ` of a Schur ring `S`, defined as the
intersection of the automorphism groups of all basic Cayley digraphs of `S`. -/
def autGroup [Finite Γ] (S : SchurRing Γ) : Subgroup (Equiv.Perm Γ) :=
  ⨅ B ∈ S.basicSets, cayleyDigraphAut B

/-- Definitional unfolding of `SchurRing.autGroup`. -/
theorem autGroup_def [Finite Γ] (S : SchurRing Γ) :
    S.autGroup = ⨅ B ∈ S.basicSets, cayleyDigraphAut B := rfl

/-- Membership in `SchurRing.autGroup`: `σ ∈ S.autGroup` iff `σ` belongs to `cayleyDigraphAut B`
for every basic set `B ∈ S.basicSets`. -/
@[simp, grind =] theorem mem_autGroup_iff [Finite Γ] {S : SchurRing Γ} {σ : Equiv.Perm Γ} :
    σ ∈ S.autGroup ↔ ∀ B ∈ S.basicSets, σ ∈ cayleyDigraphAut B := by
  simp only [autGroup_def, Subgroup.mem_iInf]

variable (Γ) in
/-- The left regular permutation representation `L : Γ →* Equiv.Perm Γ` sending `a` to
`x ↦ a * x`. -/
def leftMulPermHom : Γ →* Equiv.Perm Γ :=
  MulAction.toPermHom Γ Γ

variable (Γ) in
/-- Definitional unfolding of `SchurRing.leftMulPermHom`. -/
theorem leftMulPermHom_def : leftMulPermHom Γ = MulAction.toPermHom Γ Γ := rfl

/-- Evaluation of `SchurRing.leftMulPermHom` acts by left multiplication. -/
@[simp, grind =] theorem leftMulPermHom_apply (a x : Γ) :
    leftMulPermHom Γ a x = a * x := rfl

/-- Injectivity of the left regular permutation homomorphism `SchurRing.leftMulPermHom`. -/
theorem leftMulPermHom_injective : Function.Injective (leftMulPermHom Γ) :=
  fun a b h ↦ by simpa only [leftMulPermHom_apply, mul_one] using Equiv.Perm.ext_iff.mp h 1

variable (Γ) in
/-- The **left regular permutation subgroup** `L(Γ) ≤ Equiv.Perm Γ` of left translations on `Γ`. -/
def leftMulSubgroup : Subgroup (Equiv.Perm Γ) :=
  (leftMulPermHom Γ).range

variable (Γ) in
/-- Definitional unfolding of `SchurRing.leftMulSubgroup`. -/
theorem leftMulSubgroup_def : leftMulSubgroup Γ = (leftMulPermHom Γ).range := rfl

/-- Membership characterization for `SchurRing.leftMulSubgroup`. -/
@[simp, grind =] theorem mem_leftMulSubgroup_iff {σ : Equiv.Perm Γ} :
    σ ∈ leftMulSubgroup Γ ↔ ∃ a : Γ, leftMulPermHom Γ a = σ := Iff.rfl

/-- Every left translation `leftMulPermHom Γ a` belongs to `leftMulSubgroup Γ`. -/
theorem leftMulPermHom_mem_leftMulSubgroup (a : Γ) :
    leftMulPermHom Γ a ∈ leftMulSubgroup Γ := ⟨a, rfl⟩

/-- Every left translation `leftMulPermHom Γ a` is an automorphism of `Digraph.cayley Γ C`. -/
theorem leftMulPermHom_mem_cayleyDigraphAut (C : Set Γ) (a : Γ) :
    leftMulPermHom Γ a ∈ cayleyDigraphAut C := by
  rw [mem_cayleyDigraphAut_iff]; intro u v
  simp only [leftMulPermHom_apply, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- The left regular subgroup `leftMulSubgroup Γ` is contained in `cayleyDigraphAut C` for every
`C : Set Γ`. -/
theorem leftMulSubgroup_le_cayleyDigraphAut (C : Set Γ) :
    leftMulSubgroup Γ ≤ cayleyDigraphAut C := by
  rintro _ ⟨a, rfl⟩; exact leftMulPermHom_mem_cayleyDigraphAut C a

/-- The left regular subgroup `leftMulSubgroup Γ` is contained in `cayleySimpleGraphAut C` for
every `C : Set Γ`. -/
theorem leftMulSubgroup_le_cayleySimpleGraphAut (C : Set Γ) :
    leftMulSubgroup Γ ≤ cayleySimpleGraphAut C :=
  (leftMulSubgroup_le_cayleyDigraphAut C).trans (cayleyDigraphAut_le_cayleySimpleGraphAut C)

/-- The left regular subgroup `leftMulSubgroup Γ` is contained in `S.autGroup` for every Schur
ring `S` over `Γ`. -/
theorem leftMulSubgroup_le_autGroup [Finite Γ] (S : SchurRing Γ) :
    leftMulSubgroup Γ ≤ S.autGroup :=
  fun _ hσ ↦ mem_autGroup_iff.mpr fun B _ ↦ leftMulSubgroup_le_cayleyDigraphAut B hσ

variable (Γ) in
/-- Canonical group isomorphism `Γ ≃* leftMulSubgroup Γ` sending `a ↦ L_a` with inverse
`σ ↦ σ 1`. -/
def leftMulSubgroupMulEquiv : Γ ≃* leftMulSubgroup Γ where
  toFun a := ⟨leftMulPermHom Γ a, a, rfl⟩
  invFun σ := (σ : Equiv.Perm Γ) 1
  left_inv a := mul_one a
  right_inv := by
    rintro ⟨_, ⟨a, rfl⟩⟩
    exact Subtype.ext (Equiv.ext fun x ↦ by simp only [leftMulPermHom_apply, mul_one])
  map_mul' a b := Subtype.ext (map_mul (leftMulPermHom Γ) a b)

@[simp] theorem coe_leftMulSubgroupMulEquiv_apply (a : Γ) :
    (leftMulSubgroupMulEquiv Γ a : Equiv.Perm Γ) = leftMulPermHom Γ a := rfl

@[simp] theorem leftMulSubgroupMulEquiv_symm_apply (σ : leftMulSubgroup Γ) :
    (leftMulSubgroupMulEquiv Γ).symm σ = (σ : Equiv.Perm Γ) 1 := rfl

variable (Γ) in
/-- The left regular permutation subgroup `leftMulSubgroup Γ` acts simply transitively on `Γ`. -/
instance instIsSimplyTransitiveLeftMulSubgroup :
    MulAction.IsSimplyTransitive (leftMulSubgroup Γ) Γ := by
  rw [MulAction.isSimplyTransitive_iff_existsUnique]
  intro u v
  refine ⟨leftMulSubgroupMulEquiv Γ (v * u⁻¹), inv_mul_cancel_right v u, ?_⟩
  rintro ⟨_, ⟨a, rfl⟩⟩ hau
  exact Subtype.ext (congrArg (leftMulPermHom Γ) (eq_mul_inv_of_mul_eq hau))

end Automorphisms

/-! ### 3. Muzychuk–Ponomarenko Automorphism Duality -/

private theorem coeff_mul_eq_sum_steps {G : Type*} [Group G] [Fintype G]
    (x y : MonoidAlgebra ℤ G) (u v : G) :
    (x * y).coeff (u⁻¹ * v) = ∑ z : G, x.coeff (u⁻¹ * z) * y.coeff (z⁻¹ * v) := by
  rw [MonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _),
    ← Equiv.sum_comp (Equiv.mulLeft u⁻¹)]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  change x.coeff (u⁻¹ * z) * y.coeff ((u⁻¹ * z)⁻¹ * (u⁻¹ * v)) =
    x.coeff (u⁻¹ * z) * y.coeff (z⁻¹ * v)
  simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]

section MuzychukPonomarenko
variable {Γ : Type*} [Group Γ] [Finite Γ]

/-- If `simpleQuantity C ∈ S`, then every automorphism of `S` preserves `Digraph.cayley Γ C`. -/
theorem autGroup_le_cayleyDigraphAut_of_simpleQuantity_mem {S : SchurRing Γ} {C : Set Γ}
    (hC : simpleQuantity C ∈ S) : S.autGroup ≤ cayleyDigraphAut C := by
  obtain ⟨Q, hQS, rfl⟩ := simpleQuantity_mem_iff.mp hC
  intro σ hσ; rw [mem_cayleyDigraphAut_iff]; intro u v
  simp only [Set.mem_sUnion]
  exact ⟨fun ⟨B, hBQ, hm⟩ ↦ ⟨B, hBQ,
      (mem_cayleyDigraphAut_iff.mp (mem_autGroup_iff.mp hσ B (hQS hBQ)) u v).mp hm⟩,
    fun ⟨B, hBQ, hm⟩ ↦ ⟨B, hBQ,
      (mem_cayleyDigraphAut_iff.mp (mem_autGroup_iff.mp hσ B (hQS hBQ)) u v).mpr hm⟩⟩

/-- Taking automorphism groups of Schur rings is antitone
(`S₁ ≤ S₂ → S₂.autGroup ≤ S₁.autGroup`). -/
theorem autGroup_anti : Antitone (autGroup (Γ := Γ)) :=
  fun _ _ hle _ hσ ↦ mem_autGroup_iff.mpr fun _ hB ↦
    autGroup_le_cayleyDigraphAut_of_simpleQuantity_mem
      (hle (simpleQuantity_mem_of_mem_basicSets hB)) hσ

/-- The **invariant Schur ring** `R_σ` of a permutation `σ : Equiv.Perm Γ`, consisting of all
`r : MonoidAlgebra ℤ Γ` whose relative step coefficients `r.coeff (u⁻¹ * v)` are `σ`-invariant. -/
noncomputable def ofPerm (σ : Equiv.Perm Γ) : SchurRing Γ :=
  ofLevelSetClosed
    { carrier := {r : MonoidAlgebra ℤ Γ | ∀ u v : Γ, r.coeff ((σ u)⁻¹ * σ v) = r.coeff (u⁻¹ * v)}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun {x y} hx hy u v ↦ by
        simp only [MonoidAlgebra.coeff_add, add_apply, hx u v, hy u v]
      neg_mem' := fun {x} hx u v ↦ by
        simp only [MonoidAlgebra.coeff_neg, neg_apply, hx u v]
      one_mem' := fun u v ↦ by
        classical
        simp only [MonoidAlgebra.one_def, MonoidAlgebra.coeff_single, Finsupp.single_apply,
          inv_mul_eq_one, σ.injective.eq_iff]
      mul_mem' := fun {x y} hx hy u v ↦ by
        cases nonempty_fintype Γ
        rw [coeff_mul_eq_sum_steps, coeff_mul_eq_sum_steps, ← Equiv.sum_comp σ]
        exact Finset.sum_congr rfl fun z _ ↦ by rw [hx u z, hy z v] }
    (fun _ _ ↦ by
      rw [coeff_simpleQuantity_of_mem (Set.mem_univ _),
        coeff_simpleQuantity_of_mem (Set.mem_univ _)])
    (fun r hr u v ↦ by simpa only [coeff_groupInv, mul_inv_rev, inv_inv] using hr v u)
    (fun r hr k u v ↦ by
      simp only [coeff_levelSet, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, hr u v])

/-- Membership characterization for `SchurRing.ofPerm`. -/
@[simp, grind =] theorem mem_ofPerm_iff {σ : Equiv.Perm Γ} {r : MonoidAlgebra ℤ Γ} :
    r ∈ ofPerm σ ↔ ∀ u v : Γ, r.coeff ((σ u)⁻¹ * σ v) = r.coeff (u⁻¹ * v) :=
  mem_ofLevelSetClosed

/-- A permutation `σ` is an automorphism of `Digraph.cayley Γ C` iff
`simpleQuantity C ∈ ofPerm σ`. -/
theorem mem_cayleyDigraphAut_iff_simpleQuantity_mem_ofPerm {σ : Equiv.Perm Γ} {C : Set Γ} :
    σ ∈ cayleyDigraphAut C ↔ simpleQuantity C ∈ ofPerm σ := by
  rw [mem_cayleyDigraphAut_iff, mem_ofPerm_iff]
  refine ⟨fun h u v ↦ ?_, fun h u v ↦ ⟨fun hσ ↦ ?_, fun huv ↦ ?_⟩⟩
  · by_cases huv : u⁻¹ * v ∈ C
    · rw [coeff_simpleQuantity_of_mem ((h u v).mpr huv), coeff_simpleQuantity_of_mem huv]
    · rw [coeff_simpleQuantity_of_notMem (mt (h u v).mp huv), coeff_simpleQuantity_of_notMem huv]
  · by_contra huv
    exact one_ne_zero ((coeff_simpleQuantity_of_mem hσ).symm.trans
      ((h u v).trans (coeff_simpleQuantity_of_notMem huv)))
  · by_contra hσ
    exact one_ne_zero ((coeff_simpleQuantity_of_mem huv).symm.trans
      ((h u v).symm.trans (coeff_simpleQuantity_of_notMem hσ)))

/-- Galois polarity between Schur rings and permutation automorphisms: `S ≤ ofPerm σ` iff
`σ ∈ S.autGroup`. -/
theorem le_ofPerm_iff_mem_autGroup {S : SchurRing Γ} {σ : Equiv.Perm Γ} :
    S ≤ ofPerm σ ↔ σ ∈ S.autGroup := by
  rw [mem_autGroup_iff]
  refine ⟨fun hle B hB ↦ mem_cayleyDigraphAut_iff_simpleQuantity_mem_ofPerm.mpr
    (hle (simpleQuantity_mem_of_mem_basicSets hB)), fun hσ r hr ↦ ?_⟩
  change r ∈ (S : Set (MonoidAlgebra ℤ Γ)) at hr
  rw [S.coe_eq_span_basicSets] at hr
  refine Submodule.span_induction (fun _ hx ↦ ?_) (ofPerm σ).zero_mem
    (fun _ _ _ _ ↦ (ofPerm σ).add_mem) (fun z _ _ ha ↦ (ofPerm σ).zsmul_mem ha z) hr
  rcases hx with ⟨B, hB, rfl⟩
  exact mem_cayleyDigraphAut_iff_simpleQuantity_mem_ofPerm.mp (hσ B hB)

/-- **Muzychuk–Ponomarenko Automorphism Duality** (directed form): for every `C : Set Γ`, the
automorphism group of `Digraph.cayley Γ C` equals the automorphism group of `ofSet C`. -/
theorem cayleyDigraphAut_eq_autGroup_ofSet (C : Set Γ) :
    cayleyDigraphAut C = (ofSet C).autGroup := by
  ext σ
  rw [mem_cayleyDigraphAut_iff_simpleQuantity_mem_ofPerm, ← ofSet_le_iff,
    le_ofPerm_iff_mem_autGroup]

/-- Bundled group isomorphism
`((Digraph.cayley Γ C).Iso (Digraph.cayley Γ C)) ≃* (ofSet C).autGroup`. -/
noncomputable def cayleyDigraphIsoAutGroupMulEquiv (C : Set Γ) :
    ((Digraph.cayley Γ C).Iso (Digraph.cayley Γ C)) ≃* (ofSet C).autGroup :=
  (cayleyDigraphAutMulEquiv C).trans (MulEquiv.subgroupCongr (cayleyDigraphAut_eq_autGroup_ofSet C))

/-- For any `C : Set Γ`, the automorphism group of `SimpleGraph.mulCayley C` equals the
automorphism group of the Schur ring generated by `(C ∪ C⁻¹) \ {1}`. -/
theorem cayleySimpleGraphAut_eq_autGroup_ofSet_symmCore (C : Set Γ) :
    cayleySimpleGraphAut C = (ofSet ((C ∪ C⁻¹) \ {1})).autGroup :=
  (cayleySimpleGraphAut_eq_cayleyDigraphAut_symmCore C).trans
    (cayleyDigraphAut_eq_autGroup_ofSet _)

/-- **Muzychuk–Ponomarenko Automorphism Duality** (undirected symmetric form): when `C⁻¹ = C`, the
automorphism group of `SimpleGraph.mulCayley C` equals `(ofSet C).autGroup`. -/
theorem cayleySimpleGraphAut_eq_autGroup_ofSet {C : Set Γ} (hsym : C⁻¹ = C) :
    cayleySimpleGraphAut C = (ofSet C).autGroup :=
  (cayleySimpleGraphAut_eq_cayleyDigraphAut hsym).trans (cayleyDigraphAut_eq_autGroup_ofSet C)

/-- Bundled group isomorphism
`(SimpleGraph.mulCayley C ≃g SimpleGraph.mulCayley C) ≃* (ofSet C).autGroup`
for an inverse-closed connection set `C⁻¹ = C`. -/
noncomputable def cayleySimpleGraphIsoAutGroupMulEquiv {C : Set Γ} (hsym : C⁻¹ = C) :
    (SimpleGraph.mulCayley C ≃g SimpleGraph.mulCayley C) ≃* (ofSet C).autGroup :=
  (cayleySimpleGraphAutMulEquiv C).trans
    (MulEquiv.subgroupCongr (cayleySimpleGraphAut_eq_autGroup_ofSet hsym))

end MuzychukPonomarenko

/-! ### 4. Automorphisms of `⊤` / `⊥`, Weisfeiler's GRR Criterion, and Witnesses -/

section Weisfeiler
variable {Γ : Type*} [Group Γ] [Finite Γ]

/-- The automorphism group of the top (trivial) Schur ring `⊤` is `leftMulSubgroup Γ`. -/
@[simp] theorem autGroup_top : (⊤ : SchurRing Γ).autGroup = leftMulSubgroup Γ := by
  refine le_antisymm (fun σ hσ ↦ ⟨σ 1, Equiv.ext fun g ↦ ?_⟩) (leftMulSubgroup_le_autGroup ⊤)
  have hg_mem : ({g} : Set Γ) ∈ (⊤ : SchurRing Γ).basicSets := by rw [basicSets_top]; exact ⟨g, rfl⟩
  have hstep := (mem_cayleyDigraphAut_iff.mp (mem_autGroup_iff.mp hσ {g} hg_mem) 1 g).mpr
    (by simp only [inv_one, one_mul, Set.mem_singleton_iff])
  rw [Set.mem_singleton_iff] at hstep
  simpa only [leftMulPermHom_apply] using (eq_mul_of_inv_mul_eq hstep).symm

/-- The automorphism group of the bottom Schur ring `⊥` is the full symmetric group `⊤`. -/
@[simp] theorem autGroup_bot : (⊥ : SchurRing Γ).autGroup = ⊤ := by
  rw [eq_top_iff]; intro σ _
  rcases subsingleton_or_nontrivial Γ with hsub | hnt
  · have hσ1 : σ = 1 := Equiv.ext fun x ↦ hsub.elim (σ x) x
    exact hσ1 ▸ (⊥ : SchurRing Γ).autGroup.one_mem
  · rw [mem_autGroup_iff, basicSets_bot_of_nontrivial]
    rintro B (rfl | rfl)
    · rw [mem_cayleyDigraphAut_iff]; intro u v
      simp only [Set.mem_singleton_iff, inv_mul_eq_one, σ.injective.eq_iff]
    · rw [mem_cayleyDigraphAut_iff]; intro u v
      simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_singleton_iff, inv_mul_eq_one,
        σ.injective.eq_iff]

/-- Every trivial Schur ring `S` has automorphism group `leftMulSubgroup Γ`. -/
theorem autGroup_eq_leftMulSubgroup_of_isTrivial {S : SchurRing Γ} (h : S.IsTrivial) :
    S.autGroup = leftMulSubgroup Γ := by
  rw [isTrivial_iff_eq_top.mp h, autGroup_top]

/-- If `ofSet C` is trivial, then `cayleyDigraphAut C = leftMulSubgroup Γ`. -/
theorem cayleyDigraphAut_eq_leftMulSubgroup_of_isTrivial_ofSet {C : Set Γ}
    (htriv : (ofSet C).IsTrivial) : cayleyDigraphAut C = leftMulSubgroup Γ := by
  rw [cayleyDigraphAut_eq_autGroup_ofSet, autGroup_eq_leftMulSubgroup_of_isTrivial htriv]

/-- If `C⁻¹ = C` and `ofSet C` is trivial, then `cayleySimpleGraphAut C = leftMulSubgroup Γ`. -/
theorem cayleySimpleGraphAut_eq_leftMulSubgroup_of_isTrivial_ofSet {C : Set Γ} (hsym : C⁻¹ = C)
    (htriv : (ofSet C).IsTrivial) : cayleySimpleGraphAut C = leftMulSubgroup Γ := by
  rw [cayleySimpleGraphAut_eq_autGroup_ofSet hsym, autGroup_eq_leftMulSubgroup_of_isTrivial htriv]

/-- **Weisfeiler's GRR Criterion**: if `C : Set Γ` is inverse-closed (`C⁻¹ = C`) and the generated
Schur ring `ofSet C` is trivial, then the undirected Cayley graph `SimpleGraph.mulCayley C` is a
graphical regular representation of `Γ`. -/
theorem isGRR_mulCayley_of_isTrivial_ofSet {C : Set Γ} (hsym : C⁻¹ = C)
    (htriv : (ofSet C).IsTrivial) : (SimpleGraph.mulCayley C).IsGRR Γ := by
  rw [SimpleGraph.isGRR_mulCayley_iff_stabilizer_one]
  intro φ hφ1
  have hmem : (cayleySimpleGraphAutMulEquiv C φ : Equiv.Perm Γ) ∈ leftMulSubgroup Γ :=
    cayleySimpleGraphAut_eq_leftMulSubgroup_of_isTrivial_ofSet hsym htriv ▸
      (cayleySimpleGraphAutMulEquiv C φ).property
  obtain ⟨a, ha⟩ := mem_leftMulSubgroup_iff.mp hmem
  have ha1 : a = 1 := by
    have h1 : leftMulPermHom Γ a 1 = φ 1 := Equiv.Perm.ext_iff.mp ha 1
    rwa [leftMulPermHom_apply, mul_one, hφ1] at h1
  subst ha1
  refine RelIso.ext fun x ↦ ?_
  have hx : φ x = leftMulPermHom Γ 1 x := Equiv.Perm.ext_iff.mp ha.symm x
  simpa only [leftMulPermHom_apply, one_mul, RelIso.one_apply] using hx

/-- Undirected symmetrized variant of Weisfeiler's criterion: if `ofSet (C ∪ C⁻¹)` is trivial,
then `SimpleGraph.mulCayley C` is a graphical regular representation of `Γ`. -/
theorem isGRR_mulCayley_of_isTrivial_ofSet_union_inv {C : Set Γ}
    (htriv : (ofSet (C ∪ C⁻¹)).IsTrivial) : (SimpleGraph.mulCayley C).IsGRR Γ := by
  have hsym : (C ∪ C⁻¹)⁻¹ = C ∪ C⁻¹ := by rw [Set.union_inv, inv_inv, Set.union_comm]
  have heq : SimpleGraph.mulCayley (C ∪ C⁻¹) = SimpleGraph.mulCayley C := by
    rw [SimpleGraph.mulCayley_union, SimpleGraph.mulCayley_inv, sup_idem]
  exact heq ▸ isGRR_mulCayley_of_isTrivial_ofSet hsym htriv

/-- Non-abelian `12`-vertex positive witness for Weisfeiler's criterion on `DihedralGroup 6`:
the Schur ring generated by `SimpleGraph.dihedralSixGRRSet` is trivial (`ofSet = ⊤`). -/
theorem isTrivial_ofSet_dihedralSixGRRSet :
    (ofSet SimpleGraph.dihedralSixGRRSet).IsTrivial := by
  let S := ofSet SimpleGraph.dihedralSixGRRSet
  let x := simpleQuantity SimpleGraph.dihedralSixGRRSet
  have hx2_mem : x * x ∈ S := S.mul_mem (simpleQuantity_mem_ofSet _) (simpleQuantity_mem_ofSet _)
  let f : DihedralGroup 6 → Finset (DihedralGroup 6 × DihedralGroup 6) := fun g ↦
    Finset.univ.filter fun p : DihedralGroup 6 × DihedralGroup 6 ↦
      (p.1 = .r 1 ∨ p.1 = .r 5 ∨ p.1 = .sr 0 ∨ p.1 = .sr 1 ∨ p.1 = .sr 3) ∧
      (p.2 = .r 1 ∨ p.2 = .r 5 ∨ p.2 = .sr 0 ∨ p.2 = .sr 1 ∨ p.2 = .sr 3) ∧
      p.1 * p.2 = g
  have hcoeff : ∀ g : DihedralGroup 6, (x * x).coeff g = ((f g).card : ℤ) := fun g ↦ by
    rw [coeff_mul_simpleQuantity]; congr 1
    rw [← Set.ncard_coe_finset]; congr 1; ext p
    simp only [f, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
      SimpleGraph.mem_dihedralSixGRRSet_iff]
  have hsr3_iso : S.IsIsolated (.sr 3) := by
    have hl : levelSet (x * x) 0 = MonoidAlgebra.single (.sr 3) 1 := by
      rw [← simpleQuantity_singleton]
      refine levelSet_eq_simpleQuantity (Set.ext fun g ↦ ?_)
      simp only [Set.mem_ofPred_eq, hcoeff, Nat.cast_eq_zero, Set.mem_singleton_iff]
      revert g; decide
    exact isIsolated_iff_single_mem.mpr (hl ▸ S.levelSet_mem hx2_mem 0)
  have hsr2_iso : S.IsIsolated (.sr 2) := by
    have hl : levelSet (x * x) 4 = MonoidAlgebra.single (.sr 2) 1 := by
      rw [← simpleQuantity_singleton]
      refine levelSet_eq_simpleQuantity (Set.ext fun g ↦ ?_)
      simp only [Set.mem_ofPred_eq, hcoeff, Set.mem_singleton_iff]
      have hcard : ((f g).card : ℤ) = 4 ↔ (f g).card = 4 := by omega
      rw [hcard]; revert g; decide
    exact isIsolated_iff_single_mem.mpr (hl ▸ S.levelSet_mem hx2_mem 4)
  refine isTrivial_of_closure_eq_top (X := {.sr 2, .sr 3}) ?_ ?_
  · rw [eq_top_iff]; rintro g -
    have hsr2 : DihedralGroup.sr (2 : ZMod 6) ∈
        Subgroup.closure ({.sr 2, .sr 3} : Set (DihedralGroup 6)) :=
      Subgroup.subset_closure (Or.inl rfl)
    have hsr3 : DihedralGroup.sr (3 : ZMod 6) ∈
        Subgroup.closure ({.sr 2, .sr 3} : Set (DihedralGroup 6)) :=
      Subgroup.subset_closure (Or.inr rfl)
    have hr1 : DihedralGroup.r (1 : ZMod 6) ∈
        Subgroup.closure ({.sr 2, .sr 3} : Set (DihedralGroup 6)) := by
      have hmul : DihedralGroup.sr (2 : ZMod 6) * DihedralGroup.sr 3 = DihedralGroup.r 1 := by
        decide
      exact hmul ▸ Subgroup.mul_mem _ hsr2 hsr3
    rcases g with k | k
    · have hk := (by decide : ∀ k : ZMod 6, DihedralGroup.r (1 : ZMod 6) ^ k.val =
          DihedralGroup.r k) k
      exact hk ▸ Subgroup.pow_mem _ hr1 k.val
    · have hk := (by decide : ∀ k : ZMod 6,
          DihedralGroup.sr (2 : ZMod 6) * DihedralGroup.r 1 ^ (k - 2).val =
            DihedralGroup.sr k) k
      exact hk ▸ Subgroup.mul_mem _ hsr2 (Subgroup.pow_mem _ hr1 (k - 2).val)
  · rintro g (rfl | rfl)
    · exact hsr2_iso
    · exact hsr3_iso

/-- Sharpness of `hsym : C⁻¹ = C` in `SchurRing.isGRR_mulCayley_of_isTrivial_ofSet`: on
`Multiplicative (ZMod 3)`, `C = {ofAdd 1}` generates the trivial Schur ring `ofSet C = ⊤` (so
`Digraph.cayley _ C` has regular automorphism group `leftMulSubgroup _`), yet `C⁻¹ ≠ C` and the
undirected Cayley graph `SimpleGraph.mulCayley C` (`K₃`) is not a GRR. -/
theorem exists_isTrivial_ofSet_not_isGRR_of_not_symm :
    ∃ C : Set (Multiplicative (ZMod 3)),
      C⁻¹ ≠ C ∧
        (ofSet C).IsTrivial ∧
        cayleyDigraphAut C = leftMulSubgroup (Multiplicative (ZMod 3)) ∧
        ¬ (SimpleGraph.mulCayley C).IsGRR (Multiplicative (ZMod 3)) := by
  let g₁ : Multiplicative (ZMod 3) := Multiplicative.ofAdd 1
  have htriv : (ofSet ({g₁} : Set (Multiplicative (ZMod 3)))).IsTrivial := by
    have hg₁ : (ofSet ({g₁} : Set (Multiplicative (ZMod 3)))).IsIsolated g₁ := by
      rw [isIsolated_iff_single_mem, ← simpleQuantity_singleton]
      exact simpleQuantity_mem_ofSet {g₁}
    intro x
    rcases (by decide : ∀ y : Multiplicative (ZMod 3),
        y = g₁ ^ 0 ∨ y = g₁ ^ 1 ∨ y = g₁ ^ 2) x with rfl | rfl | rfl
    · exact hg₁.pow 0
    · exact hg₁.pow 1
    · exact hg₁.pow 2
  refine ⟨{g₁}, ?_, htriv, cayleyDigraphAut_eq_leftMulSubgroup_of_isTrivial_ofSet htriv,
    SimpleGraph.not_isGRR_of_commGroup_of_exists_inv_ne_self _ ⟨g₁, by decide⟩⟩
  intro hsym
  have hmem : g₁⁻¹ ∈ ({g₁} : Set (Multiplicative (ZMod 3))) :=
    hsym ▸ Set.inv_mem_inv.mpr (Set.mem_singleton g₁)
  exact (by decide : g₁⁻¹ ≠ g₁) (Set.mem_singleton_iff.mp hmem)

end Weisfeiler
end SchurRing
