module

public import PaperLib.Algebra.NonAssociative.Leibniz.Basic
public import PaperLib.Geometry.Lie.ComplexProduct

/-!
# Nijenhuis Operators on Left Leibniz Algebras

This module defines Nijenhuis operators on left Leibniz algebras over arbitrary commutative rings
via vanishing of the Nijenhuis torsion of the left Leibniz bracket, establishes their elementwise
characterization, proves closure under zero, identity, scalar multiplication, negation, idempotent
endomorphisms, and equivalence conjugation, and proves a spanning-set criterion.

## Main declarations

- `LeftLeibnizAlgebra.IsNijenhuisOp`, `LeftLeibnizAlgebra.isNijenhuisOp_def`,
  `LeftLeibnizAlgebra.isNijenhuisOp_iff`: predicate and elementwise characterization of Nijenhuis
  operators on a left Leibniz `R`-algebra.
- `LeftLeibnizAlgebra.isNijenhuisOp_zero`, `LeftLeibnizAlgebra.isNijenhuisOp_id`,
  `LeftLeibnizAlgebra.IsNijenhuisOp.smul`, `LeftLeibnizAlgebra.IsNijenhuisOp.neg`: basic
  examples and algebraic closure properties of Nijenhuis operators.
- `LeftLeibnizAlgebra.IsNijenhuisOp.of_leibnizHom_idempotent`: every idempotent left Leibniz
  algebra endomorphism is a Nijenhuis operator.
- `LeibnizEquiv.isNijenhuisOp_conj_iff`: invariance of the Nijenhuis property under conjugation
  by a left Leibniz algebra equivalence.
- `LeftLeibnizAlgebra.isNijenhuisOp_iff_spanning`: spanning-set characterization of Nijenhuis
  operators.

## Source correspondence

- Cariñena, Grabowski, and Marmo (2004), *Quantum bi-Hamiltonian systems*, and
  Mondal and Saha (2024), *Nijenhuis operators on Leibniz algebras*:
 (`LeftLeibnizAlgebra.IsNijenhuisOp`,
  `LeftLeibnizAlgebra.isNijenhuisOp_def`, `LeftLeibnizAlgebra.isNijenhuisOp_iff`),
 (`LeftLeibnizAlgebra.isNijenhuisOp_zero`,
  `LeftLeibnizAlgebra.isNijenhuisOp_id`, `LeftLeibnizAlgebra.IsNijenhuisOp.smul`,
  `LeftLeibnizAlgebra.IsNijenhuisOp.neg`),

  (`LeftLeibnizAlgebra.IsNijenhuisOp.of_leibnizHom_idempotent`),
 (`LeibnizEquiv.isNijenhuisOp_conj_iff`), and
 (`LeftLeibnizAlgebra.isNijenhuisOp_iff_spanning`).

## References

* Tianshui Ma, Chan Zhao, *Classification of three-dimensional Nijenhuis Leibniz algebras*,
  arXiv:2507.12692 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v w

namespace LeftLeibnizAlgebra

variable (R : Type u) (L : Type v) [CommRing R] [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]

/-- A Nijenhuis operator on a left Leibniz `R`-algebra `L` is an `R`-linear endomorphism `N` whose
Nijenhuis torsion with respect to the left Leibniz bracket vanishes identically. -/
def IsNijenhuisOp (N : L →ₗ[R] L) : Prop :=
  LinearMap.nijenhuisTorsion (LeftLeibnizAlgebra.bracketBil R L) N = 0

/-- Definitional characterization of `LeftLeibnizAlgebra.IsNijenhuisOp`. -/
theorem isNijenhuisOp_def (N : L →ₗ[R] L) :
    IsNijenhuisOp R L N ↔ LinearMap.nijenhuisTorsion (bracketBil R L) N = 0 :=
  Iff.rfl

/-- Elementwise bracket characterization of a Nijenhuis operator on a left Leibniz algebra. -/
theorem isNijenhuisOp_iff (N : L →ₗ[R] L) :
    IsNijenhuisOp R L N ↔
      ∀ x y : L, ⁅N x, N y⁆ + N (N ⁅x, y⁆) = N ⁅N x, y⁆ + N ⁅x, N y⁆ := by
  rw [isNijenhuisOp_def, LinearMap.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [LinearMap.ext_iff]
  refine forall_congr' fun y ↦ ?_
  simp only [LinearMap.nijenhuisTorsion_apply, bracketBil_apply, LinearMap.zero_apply]
  have hrew :
      ⁅N x, N y⁆ - N ⁅N x, y⁆ - N ⁅x, N y⁆ + N (N ⁅x, y⁆) =
        (⁅N x, N y⁆ + N (N ⁅x, y⁆)) - (N ⁅N x, y⁆ + N ⁅x, N y⁆) := by
    abel
  rw [hrew, sub_eq_zero]

/-- The zero endomorphism on a left Leibniz algebra is a Nijenhuis operator. -/
@[simp] theorem isNijenhuisOp_zero : IsNijenhuisOp R L 0 := by
  rw [isNijenhuisOp_def, LinearMap.nijenhuisTorsion_zero_end]

/-- The identity endomorphism on a left Leibniz algebra is a Nijenhuis operator. -/
@[simp] theorem isNijenhuisOp_id : IsNijenhuisOp R L LinearMap.id := by
  rw [isNijenhuisOp_def, LinearMap.nijenhuisTorsion_id]

variable {R L}

/-- Any scalar multiple of a Nijenhuis operator on a left Leibniz algebra is a Nijenhuis
operator. -/
theorem IsNijenhuisOp.smul {N : L →ₗ[R] L} (hN : IsNijenhuisOp R L N) (c : R) :
    IsNijenhuisOp R L (c • N) := by
  rw [isNijenhuisOp_iff] at hN ⊢
  intro x y
  have hxy := congrArg (fun z : L ↦ (c * c) • z) (hN x y)
  simp only [LinearMap.smul_apply, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul,
    map_smul, smul_add] at hxy ⊢
  simpa only [mul_smul] using hxy

/-- The negation of a Nijenhuis operator on a left Leibniz algebra is a Nijenhuis operator. -/
theorem IsNijenhuisOp.neg {N : L →ₗ[R] L} (hN : IsNijenhuisOp R L N) :
    IsNijenhuisOp R L (-N) := by
  simpa only [neg_one_smul] using hN.smul (-1 : R)

/-- Every idempotent left Leibniz algebra endomorphism is a Nijenhuis operator. -/
theorem IsNijenhuisOp.of_leibnizHom_idempotent (f : LeibnizHom R L L)
    (hf : ∀ x : L, f (f x) = f x) :
    IsNijenhuisOp R L (f : L →ₗ[R] L) := by
  rw [isNijenhuisOp_iff]
  intro x y
  simp only [LeibnizHom.coe_toLinearMap, f.map_lie, hf]

/-- A linear endomorphism on a left Leibniz algebra is a Nijenhuis operator if and only if its
Nijenhuis torsion vanishes on all pairs of elements from a spanning family. -/
theorem isNijenhuisOp_iff_spanning {ι : Type*} (v : ι → L)
    (hv : Submodule.span R (Set.range v) = ⊤) (N : L →ₗ[R] L) :
    IsNijenhuisOp R L N ↔
      ∀ i j : ι, ⁅N (v i), N (v j)⁆ + N (N ⁅v i, v j⁆) = N ⁅N (v i), v j⁆ + N ⁅v i, N (v j)⁆ := by
  rw [isNijenhuisOp_iff]
  refine ⟨fun h i j ↦ h (v i) (v j), fun h x y ↦ ?_⟩
  have hx : x ∈ Submodule.span R (Set.range v) := hv ▸ Submodule.mem_top
  have hy : y ∈ Submodule.span R (Set.range v) := hv ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨i, rfl⟩
    induction hy using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨j, rfl⟩
      exact h i j
    | zero => simp
    | add w₁ w₂ _ _ hw₁ hw₂ =>
      simp only [map_add, LeftLeibnizRing.lie_add]
      rw [add_add_add_comm, hw₁, hw₂, add_add_add_comm]
    | smul s w _ hw =>
      simp only [map_smul, LeftLeibnizAlgebra.lie_smul, ← smul_add, hw]
  | zero => simp
  | add u₁ u₂ _ _ hu₁ hu₂ =>
    simp only [map_add, LeftLeibnizRing.add_lie]
    rw [add_add_add_comm, hu₁, hu₂, add_add_add_comm]
  | smul r u _ hu =>
    simp only [map_smul, LeftLeibnizAlgebra.smul_lie, ← smul_add, hu]

end LeftLeibnizAlgebra

namespace LeibnizEquiv

variable {R : Type u} {L : Type v} {L₂ : Type w} [CommRing R]
variable [LeftLeibnizRing L] [LeftLeibnizAlgebra R L]
variable [LeftLeibnizRing L₂] [LeftLeibnizAlgebra R L₂]

/-- Conjugation by a left Leibniz algebra equivalence preserves the Nijenhuis property. -/
theorem isNijenhuisOp_conj_iff (e : LeibnizEquiv R L L₂) (N : L →ₗ[R] L) :
    LeftLeibnizAlgebra.IsNijenhuisOp R L₂
        ((e : L ≃ₗ[R] L₂).toLinearMap ∘ₗ N ∘ₗ (e.symm : L₂ ≃ₗ[R] L).toLinearMap) ↔
      LeftLeibnizAlgebra.IsNijenhuisOp R L N := by
  rw [LeftLeibnizAlgebra.isNijenhuisOp_iff, LeftLeibnizAlgebra.isNijenhuisOp_iff]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LeibnizEquiv.coe_toLinearEquiv]
  constructor
  · intro h x y
    have hxy := congrArg e.symm (h (e x) (e y))
    simp only [LeibnizEquiv.symm_apply_apply, LeibnizEquiv.map_lie, map_add] at hxy
    exact hxy
  · intro h u v
    have huv := congrArg e (h (e.symm u) (e.symm v))
    simp only [LeibnizEquiv.symm_apply_apply, LeibnizEquiv.map_lie, map_add] at huv ⊢
    exact huv

end LeibnizEquiv
