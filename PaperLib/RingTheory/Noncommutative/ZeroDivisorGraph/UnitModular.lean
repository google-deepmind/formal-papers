module

public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import PaperLib.RingTheory.Noncommutative.ZeroDivisorGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Matrix Zero-Divisor Characterization and Two-Sided Unit Modular Decomposition

This module extends `PaperLib.RingTheory.Noncommutative.ZeroDivisorGraph.Basic`
(`PaperLib.Ring.twoSidedZeroDivisors`, `PaperLib.Ring.nonZeroTwoSidedZeroDivisors`, and
`PaperLib.SimpleGraph.twoSidedZeroDivisorGraph`) with:

1. **General $n \times n$ matrix zero-divisor characterization (`PaperLib.Matrix`)**: over any
   field `K` and finite index type `n`, `PaperLib.Matrix.mem_twoSidedZeroDivisors_iff` and
   `PaperLib.Matrix.mem_nonZeroTwoSidedZeroDivisors_iff` prove
   `A ∈ PaperLib.Ring.twoSidedZeroDivisors (Matrix n n K) ↔ A.det = 0` and
   `A ∈ PaperLib.Ring.nonZeroTwoSidedZeroDivisors (Matrix n n K) ↔ A ≠ 0 ∧ A.det = 0`.
2. **Two-sided unit equivalence (`PaperLib.Ring`)**: `PaperLib.Ring.twoSidedUnitRel`,
   `PaperLib.Ring.twoSidedUnitSetoid`, multiplicative zero-annihilation compatibility
   `PaperLib.Ring.twoSidedUnitRel_mul_eq_zero_iff`, preservation of
   `PaperLib.Ring.nonZeroTwoSidedZeroDivisors` and square-zero elements, and the restricted
   `Setoid` `PaperLib.Ring.twoSidedZeroDivisorSetoid`.
3. **Modular-partition and graph-substitution decomposition (`PaperLib.SimpleGraph`)**:
   `PaperLib.SimpleGraph.twoSidedZeroDivisorFiber`,
   `PaperLib.SimpleGraph.isModularPartition_twoSidedZeroDivisorFiber`,
   `PaperLib.SimpleGraph.twoSidedZeroDivisorFiber_induce_eq_top_of_sq_eq_zero`,
   `PaperLib.SimpleGraph.twoSidedZeroDivisorFiber_induce_eq_bot_of_sq_ne_zero`,
   `PaperLib.SimpleGraph.twoSidedZeroDivisorGraphSubstIso`, and the noncommutative witness
   `PaperLib.SimpleGraph.exists_adj_and_not_adj_twoSidedZeroDivisorGraph_matrix_fin_two_zmod_two`.

## Main definitions

* `PaperLib.Ring.twoSidedUnitRel`, `PaperLib.Ring.twoSidedUnitSetoid`,
  `PaperLib.Ring.twoSidedZeroDivisorSetoid`, `PaperLib.SimpleGraph.twoSidedZeroDivisorFiber`,
  `PaperLib.SimpleGraph.twoSidedZeroDivisorGraphSubstIso`.

## Main results

* **Matrix-ring characterization (`PaperLib.Matrix`)**:
  `PaperLib.Matrix.mem_twoSidedZeroDivisors_iff`,
  `PaperLib.Matrix.mem_nonZeroTwoSidedZeroDivisors_iff`.
* **Two-sided unit equivalence (`PaperLib.Ring`)**: `PaperLib.Ring.twoSidedUnitRel_def`,
  `PaperLib.Ring.twoSidedUnitRel_iff`, `PaperLib.Ring.twoSidedUnitRel_refl`,
  `PaperLib.Ring.twoSidedUnitRel_symm`, `PaperLib.Ring.twoSidedUnitRel_trans`,
  `PaperLib.Ring.twoSidedUnitSetoid_r_iff`, `PaperLib.Ring.twoSidedUnitRel_mul_eq_zero_iff`,
  `PaperLib.Ring.twoSidedUnitRel_sq_eq_zero_iff`,
  `PaperLib.Ring.twoSidedUnitRel_mem_nonZeroTwoSidedZeroDivisors_iff`,
  `PaperLib.Ring.twoSidedZeroDivisorSetoid_r_iff`,
  `PaperLib.Ring.quotient_mk_twoSidedZeroDivisorSetoid_eq_iff`.
* **Modular decomposition (`PaperLib.SimpleGraph`)**:
  `PaperLib.SimpleGraph.twoSidedZeroDivisorFiber_def`,
  `PaperLib.SimpleGraph.mem_twoSidedZeroDivisorFiber_iff`,
  `PaperLib.SimpleGraph.isModularPartition_twoSidedZeroDivisorFiber`,
  `PaperLib.SimpleGraph.twoSidedZeroDivisorFiber_induce_eq_top_of_sq_eq_zero`,
  `PaperLib.SimpleGraph.twoSidedZeroDivisorFiber_induce_eq_bot_of_sq_ne_zero`,
  `PaperLib.SimpleGraph.exists_adj_and_not_adj_twoSidedZeroDivisorGraph_matrix_fin_two_zmod_two`.

## References

* D. F. Anderson and P. S. Livingston, *The zero-divisor graph of a commutative ring*, J. Algebra
  217 (1999), 434–447.
* S. P. Redmond, *Structure in the zero-divisor graph of a non-commutative ring*, Houston J. Math.
  30 (2004), no. 2, 345–355.
* T. Y. Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics 189, Springer, 1999.
* Krishnat Masalkar, Anil Khairnar, Anita Lande, Lata Kadam, *On spectrum of the zero-divisor
  graph of matrix ring*, arXiv:2312.09934 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Matrix-Ring Characterization over a Field -/

namespace PaperLib.Matrix

section FieldMatrixZeroDivisors

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K]

/-- A square matrix `A : Matrix n n K` over a field `K` belongs to
`PaperLib.Ring.twoSidedZeroDivisors (Matrix n n K)` if and only if `A.det = 0`. -/
theorem mem_twoSidedZeroDivisors_iff {A : _root_.Matrix n n K} :
    A ∈ Ring.twoSidedZeroDivisors (_root_.Matrix n n K) ↔ A.det = 0 := by
  constructor
  · intro hA
    by_contra hdet
    have hu : IsUnit A :=
      ⟨⟨A, A⁻¹, _root_.Matrix.mul_nonsing_inv A (Ne.isUnit hdet),
        _root_.Matrix.nonsing_inv_mul A (Ne.isUnit hdet)⟩, rfl⟩
    exact Ring.not_isUnit_of_mem_twoSidedZeroDivisors hA hu
  · intro hdet
    have hnotUnit : ¬ IsUnit A := fun h ↦ by
      rcases h with ⟨u, hu⟩
      have hdetu : IsUnit A.det :=
        _root_.Matrix.isUnit_det_of_right_inverse (A := A)
          (B := (u⁻¹ : (_root_.Matrix n n K)ˣ)) (by rw [← hu]; exact u.mul_inv)
      exact (IsUnit.ne_zero hdetu) hdet
    have hnotInj : ¬ Function.Injective A.mulVec :=
      _root_.Matrix.mulVec_injective_iff_isUnit.not.mpr hnotUnit
    rw [Function.Injective] at hnotInj
    push Not at hnotInj
    obtain ⟨v₁, v₂, hEq, hne⟩ := hnotInj
    let v : n → K := v₁ - v₂
    have hv0 : v ≠ 0 := sub_ne_zero.mpr hne
    have hAv : A.mulVec v = 0 := by
      simp [v, _root_.Matrix.mulVec_sub, hEq]
    obtain ⟨k, hvk⟩ := Function.ne_iff.mp hv0
    let B : _root_.Matrix n n K := _root_.Matrix.of fun i _ ↦ v i
    have hB0 : B ≠ 0 := by
      intro hB
      exact hvk (by simpa [B] using congrFun (congrFun hB k) k)
    rw [Ring.mem_twoSidedZeroDivisors_iff]
    refine Or.inl ⟨B, hB0, ?_⟩
    ext i j
    rw [_root_.Matrix.mul_apply]
    simpa [B, _root_.Matrix.mulVec, dotProduct] using congrFun hAv i

/-- A square matrix `A : Matrix n n K` over a field `K` belongs to
`PaperLib.Ring.nonZeroTwoSidedZeroDivisors (Matrix n n K)` if and only if `A ≠ 0` and
`A.det = 0`. -/
theorem mem_nonZeroTwoSidedZeroDivisors_iff {A : _root_.Matrix n n K} :
    A ∈ Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix n n K) ↔ A ≠ 0 ∧ A.det = 0 := by
  rw [Ring.mem_nonZeroTwoSidedZeroDivisors_iff_mem_twoSidedZeroDivisors,
    mem_twoSidedZeroDivisors_iff]

end FieldMatrixZeroDivisors

end PaperLib.Matrix

/-! ### 2. Two-Sided Unit Equivalence and Generalized-Join Decomposition -/

namespace PaperLib.Ring

section UnitEquiv

variable {M : Type*} [Monoid M]

/-- Two-sided unit association relation on a monoid `M`:
`twoSidedUnitRel x y ↔ (∃ u : Mˣ, x = u * y) ∧ (∃ v : Mˣ, x = y * v)`. -/
def twoSidedUnitRel (x y : M) : Prop :=
  (∃ u : Mˣ, x = (u : M) * y) ∧ (∃ v : Mˣ, x = y * (v : M))

/-- Definitional unfolding of `PaperLib.Ring.twoSidedUnitRel`. -/
theorem twoSidedUnitRel_def (x y : M) :
    twoSidedUnitRel x y = ((∃ u : Mˣ, x = (u : M) * y) ∧ (∃ v : Mˣ, x = y * (v : M))) := by
  rfl

/-- Logical characterization of `PaperLib.Ring.twoSidedUnitRel`. -/
@[grind =]
theorem twoSidedUnitRel_iff {x y : M} :
    twoSidedUnitRel x y ↔ (∃ u : Mˣ, x = (u : M) * y) ∧ (∃ v : Mˣ, x = y * (v : M)) := by
  rfl

/-- `PaperLib.Ring.twoSidedUnitRel` is reflexive. -/
theorem twoSidedUnitRel_refl (x : M) : twoSidedUnitRel x x :=
  ⟨⟨1, by simp⟩, ⟨1, by simp⟩⟩

/-- `PaperLib.Ring.twoSidedUnitRel` is symmetric. -/
theorem twoSidedUnitRel_symm {x y : M} (h : twoSidedUnitRel x y) : twoSidedUnitRel y x := by
  rcases h with ⟨⟨u, rfl⟩, ⟨v, hv⟩⟩
  refine ⟨⟨u⁻¹, by simp⟩, ⟨v⁻¹, ?_⟩⟩
  calc
    y = y * ((v : M) * (v⁻¹ : Mˣ)) := by simp
    _ = (y * (v : M)) * (v⁻¹ : Mˣ) := by rw [mul_assoc]
    _ = ((u : M) * y) * (v⁻¹ : Mˣ) := by rw [← hv]

/-- `PaperLib.Ring.twoSidedUnitRel` is transitive. -/
theorem twoSidedUnitRel_trans {x y z : M} (hxy : twoSidedUnitRel x y)
    (hyz : twoSidedUnitRel y z) : twoSidedUnitRel x z := by
  rcases hxy with ⟨⟨u₁, rfl⟩, ⟨v₁, hv₁⟩⟩
  rcases hyz with ⟨⟨u₂, rfl⟩, ⟨v₂, hv₂⟩⟩
  refine ⟨⟨u₁ * u₂, by simp [mul_assoc]⟩, ⟨v₂ * v₁, ?_⟩⟩
  calc
    (u₁ : M) * ((u₂ : M) * z) = ((u₂ : M) * z) * (v₁ : M) := hv₁
    _ = (z * (v₂ : M)) * (v₁ : M) := by rw [hv₂]
    _ = z * ((v₂ * v₁ : Mˣ) : M) := by simp [mul_assoc]

variable (M) in
/-- The `Setoid` on a monoid `M` induced by `PaperLib.Ring.twoSidedUnitRel`. -/
def twoSidedUnitSetoid : Setoid M where
  r := twoSidedUnitRel
  iseqv := ⟨twoSidedUnitRel_refl, fun h ↦ twoSidedUnitRel_symm h,
    fun h₁ h₂ ↦ twoSidedUnitRel_trans h₁ h₂⟩

/-- Equivalence relation characterization for `PaperLib.Ring.twoSidedUnitSetoid`. -/
theorem twoSidedUnitSetoid_r_iff (x y : M) :
    (twoSidedUnitSetoid M).r x y ↔ twoSidedUnitRel x y := by
  rfl

end UnitEquiv

section UnitZeroCompatibility

variable {M : Type*} [MonoidWithZero M]

/-- Two-sided unit equivalence respects vanishing of products: if `twoSidedUnitRel x₁ x₂` and
`twoSidedUnitRel y₁ y₂`, then `x₁ * y₁ = 0 ↔ x₂ * y₂ = 0`. -/
theorem twoSidedUnitRel_mul_eq_zero_iff {x₁ x₂ y₁ y₂ : M}
    (hx : twoSidedUnitRel x₁ x₂) (hy : twoSidedUnitRel y₁ y₂) :
    x₁ * y₁ = 0 ↔ x₂ * y₂ = 0 := by
  rcases hx with ⟨⟨u, rfl⟩, -⟩
  rcases hy with ⟨-, ⟨v, rfl⟩⟩
  constructor
  · intro h
    have h' := congrArg (fun t : M ↦ ((u⁻¹ : Mˣ) : M) * t * ((v⁻¹ : Mˣ) : M)) h
    simpa [mul_assoc] using h'
  · intro h
    calc
      (u : M) * x₂ * (y₂ * (v : M)) = (u : M) * (x₂ * y₂) * (v : M) := by simp [mul_assoc]
      _ = 0 := by rw [h, mul_zero, zero_mul]

/-- Two-sided unit equivalence preserves square-zero elements: `x * x = 0 ↔ y * y = 0`. -/
theorem twoSidedUnitRel_sq_eq_zero_iff {x y : M} (h : twoSidedUnitRel x y) :
    x * x = 0 ↔ y * y = 0 :=
  twoSidedUnitRel_mul_eq_zero_iff h h

/-- Two-sided unit equivalence preserves membership in
`PaperLib.Ring.nonZeroTwoSidedZeroDivisors M`. -/
theorem twoSidedUnitRel_mem_nonZeroTwoSidedZeroDivisors_iff {x y : M} (h : twoSidedUnitRel x y) :
    x ∈ nonZeroTwoSidedZeroDivisors M ↔ y ∈ nonZeroTwoSidedZeroDivisors M := by
  rcases h with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  simp only [mem_nonZeroTwoSidedZeroDivisors_iff]
  have hne : x ≠ 0 ↔ y ≠ 0 := by
    refine not_congr ⟨fun hx0 ↦ ?_, fun hy0 ↦ by rw [hu, hy0, mul_zero]⟩
    have hmul : (u : M) * y = 0 := hu.symm.trans hx0
    simpa [mul_assoc] using congrArg (fun t : M ↦ ((u⁻¹ : Mˣ) : M) * t) hmul
  rw [hne]
  refine and_congr Iff.rfl
    ⟨fun hzx ↦ ?_, fun hzy ↦ ?_⟩
  · rcases hzx with ⟨z, hz, hxz⟩ | ⟨z, hz, hzx⟩
    · refine Or.inl ⟨z, hz, ?_⟩
      rw [hu, mul_assoc] at hxz
      simpa [mul_assoc] using congrArg (fun t : M ↦ ((u⁻¹ : Mˣ) : M) * t) hxz
    · refine Or.inr ⟨z, hz, ?_⟩
      rw [hv, ← mul_assoc] at hzx
      simpa [mul_assoc] using congrArg (fun t : M ↦ t * ((v⁻¹ : Mˣ) : M)) hzx
  · rcases hzy with ⟨z, hz, hyz⟩ | ⟨z, hz, hzy⟩
    · refine Or.inl ⟨z, hz, ?_⟩
      rw [hu, mul_assoc, hyz, mul_zero]
    · refine Or.inr ⟨z, hz, ?_⟩
      rw [hv, ← mul_assoc, hzy, zero_mul]

variable (M) in
/-- Restriction of `PaperLib.Ring.twoSidedUnitSetoid M` to
`PaperLib.Ring.nonZeroTwoSidedZeroDivisors M`. -/
def twoSidedZeroDivisorSetoid : Setoid (nonZeroTwoSidedZeroDivisors M) where
  r x y := twoSidedUnitRel x.val y.val
  iseqv :=
    { refl := fun x ↦ twoSidedUnitRel_refl x.val
      symm := fun h ↦ twoSidedUnitRel_symm h
      trans := fun h₁ h₂ ↦ twoSidedUnitRel_trans h₁ h₂ }

/-- Equivalence relation characterization for `PaperLib.Ring.twoSidedZeroDivisorSetoid`. -/
theorem twoSidedZeroDivisorSetoid_r_iff (x y : nonZeroTwoSidedZeroDivisors M) :
    (twoSidedZeroDivisorSetoid M).r x y ↔ twoSidedUnitRel x.val y.val := by
  rfl

/-- Quotient equality characterization for `PaperLib.Ring.twoSidedZeroDivisorSetoid`. -/
theorem quotient_mk_twoSidedZeroDivisorSetoid_eq_iff (x y : nonZeroTwoSidedZeroDivisors M) :
    Quotient.mk (twoSidedZeroDivisorSetoid M) x = Quotient.mk (twoSidedZeroDivisorSetoid M) y ↔
      twoSidedUnitRel x.val y.val :=
  Quotient.eq.trans (twoSidedZeroDivisorSetoid_r_iff x y)

end UnitZeroCompatibility

end PaperLib.Ring

namespace PaperLib.SimpleGraph

section UnitModularDecomposition

variable (M : Type*) [MonoidWithZero M]

/-- The equivalence-class fiber `twoSidedZeroDivisorFiber M c` inside
`PaperLib.Ring.nonZeroTwoSidedZeroDivisors M` indexed by
`c : Quotient (PaperLib.Ring.twoSidedZeroDivisorSetoid M)`. -/
def twoSidedZeroDivisorFiber
    (c : Quotient (Ring.twoSidedZeroDivisorSetoid M)) :
    Set (Ring.nonZeroTwoSidedZeroDivisors M) :=
  {x | Quotient.mk (Ring.twoSidedZeroDivisorSetoid M) x = c}

/-- Definitional unfolding of `PaperLib.SimpleGraph.twoSidedZeroDivisorFiber`. -/
theorem twoSidedZeroDivisorFiber_def
    (c : Quotient (Ring.twoSidedZeroDivisorSetoid M)) :
    twoSidedZeroDivisorFiber M c =
      {x | Quotient.mk (Ring.twoSidedZeroDivisorSetoid M) x = c} := by
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.twoSidedZeroDivisorFiber`. -/
@[simp, grind =]
theorem mem_twoSidedZeroDivisorFiber_iff
    {c : Quotient (Ring.twoSidedZeroDivisorSetoid M)}
    {x : Ring.nonZeroTwoSidedZeroDivisors M} :
    x ∈ twoSidedZeroDivisorFiber M c ↔
      Quotient.mk (Ring.twoSidedZeroDivisorSetoid M) x = c := by
  rfl

/-- The two-sided unit-equivalence classes form a modular partition of
`PaperLib.SimpleGraph.twoSidedZeroDivisorGraph M`. -/
theorem isModularPartition_twoSidedZeroDivisorFiber :
    (twoSidedZeroDivisorGraph M).IsModularPartition (twoSidedZeroDivisorFiber M) := by
  refine ⟨fun c ↦ ?_, fun i j hij ↦ ?_, ?_, fun c ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    exact ⟨x, rfl⟩
  · refine Set.disjoint_left.mpr fun x hxi hxj ↦ hij ?_
    exact hxi.symm.trans hxj
  · ext x
    simp only [Set.mem_iUnion, mem_twoSidedZeroDivisorFiber_iff, Set.mem_univ, iff_true]
    exact ⟨Quotient.mk _ x, rfl⟩
  · intro x hx u v hu hv
    have huv : Ring.twoSidedUnitRel u.val v.val :=
      (Ring.twoSidedZeroDivisorSetoid_r_iff u v).mp (Quotient.exact (hu.trans hv.symm))
    have hxu : x ≠ u := fun h ↦ hx (h ▸ hu)
    have hxv : x ≠ v := fun h ↦ hx (h ▸ hv)
    simp only [twoSidedZeroDivisorGraph_adj, hxu, ne_eq, not_false_eq_true, true_and, hxv]
    have hleft :=
      Ring.twoSidedUnitRel_mul_eq_zero_iff (Ring.twoSidedUnitRel_refl x.val) huv
    have hright :=
      Ring.twoSidedUnitRel_mul_eq_zero_iff huv (Ring.twoSidedUnitRel_refl x.val)
    exact or_congr hleft hright

/-- On a two-sided unit-equivalence fiber whose representative is square-zero (`x.val * x.val = 0`),
the induced subgraph of `PaperLib.SimpleGraph.twoSidedZeroDivisorGraph M` is complete (`⊤`). -/
theorem twoSidedZeroDivisorFiber_induce_eq_top_of_sq_eq_zero
    {c : Quotient (Ring.twoSidedZeroDivisorSetoid M)}
    {x : Ring.nonZeroTwoSidedZeroDivisors M}
    (hx : x ∈ twoSidedZeroDivisorFiber M c) (hsq : x.val * x.val = 0) :
    (twoSidedZeroDivisorGraph M).induce (twoSidedZeroDivisorFiber M c) = ⊤ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [_root_.SimpleGraph.induce_adj, twoSidedZeroDivisorGraph_adj,
    _root_.SimpleGraph.top_adj, ne_eq, Subtype.mk.injEq]
  refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, Or.inl ?_⟩⟩
  have hux : Ring.twoSidedUnitRel u.val x.val :=
    (Ring.twoSidedZeroDivisorSetoid_r_iff u x).mp (Quotient.exact (hu.trans hx.symm))
  have hvx : Ring.twoSidedUnitRel v.val x.val :=
    (Ring.twoSidedZeroDivisorSetoid_r_iff v x).mp (Quotient.exact (hv.trans hx.symm))
  exact (Ring.twoSidedUnitRel_mul_eq_zero_iff hux hvx).mpr hsq

/-- On a two-sided unit-equivalence fiber whose representative is not square-zero
(`x.val * x.val ≠ 0`), the induced subgraph of `PaperLib.SimpleGraph.twoSidedZeroDivisorGraph M` is
edgeless (`⊥`). -/
theorem twoSidedZeroDivisorFiber_induce_eq_bot_of_sq_ne_zero
    {c : Quotient (Ring.twoSidedZeroDivisorSetoid M)}
    {x : Ring.nonZeroTwoSidedZeroDivisors M}
    (hx : x ∈ twoSidedZeroDivisorFiber M c) (hsq : x.val * x.val ≠ 0) :
    (twoSidedZeroDivisorGraph M).induce (twoSidedZeroDivisorFiber M c) = ⊥ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [_root_.SimpleGraph.induce_adj, twoSidedZeroDivisorGraph_adj,
    _root_.SimpleGraph.bot_adj, iff_false, not_and, not_or]
  intro _
  have hux : Ring.twoSidedUnitRel u.val x.val :=
    (Ring.twoSidedZeroDivisorSetoid_r_iff u x).mp (Quotient.exact (hu.trans hx.symm))
  have hvx : Ring.twoSidedUnitRel v.val x.val :=
    (Ring.twoSidedZeroDivisorSetoid_r_iff v x).mp (Quotient.exact (hv.trans hx.symm))
  exact ⟨mt (Ring.twoSidedUnitRel_mul_eq_zero_iff hux hvx).mp hsq,
    mt (Ring.twoSidedUnitRel_mul_eq_zero_iff hvx hux).mp hsq⟩

/-- Canonical generalized-join (`SimpleGraph.subst`) decomposition of
`PaperLib.SimpleGraph.twoSidedZeroDivisorGraph M` over the two-sided unit-equivalence quotient
graph `(twoSidedZeroDivisorGraph M).modularQuotient (twoSidedZeroDivisorFiber M)`. -/
noncomputable def twoSidedZeroDivisorGraphSubstIso :
    twoSidedZeroDivisorGraph M ≃g
      ((twoSidedZeroDivisorGraph M).modularQuotient (twoSidedZeroDivisorFiber M)).subst
        (fun c ↦ (twoSidedZeroDivisorGraph M).induce (twoSidedZeroDivisorFiber M c)) :=
  (isModularPartition_twoSidedZeroDivisorFiber M).substIso.symm

end UnitModularDecomposition

section Witness

/-- Concrete non-vacuity and noncommutative witness on `Matrix (Fin 2) (Fin 2) (ZMod 2)`:
`twoSidedZeroDivisorGraph (Matrix (Fin 2) (Fin 2) (ZMod 2))` admits both an adjacent pair and a
nonadjacent distinct pair, together with an asymmetric annihilating pair `A * B = 0 ≠ B * A`. -/
theorem exists_adj_and_not_adj_twoSidedZeroDivisorGraph_matrix_fin_two_zmod_two :
    (∃ u v : Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) (ZMod 2)),
      (twoSidedZeroDivisorGraph (_root_.Matrix (Fin 2) (Fin 2) (ZMod 2))).Adj u v) ∧
    (∃ u v : Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) (ZMod 2)),
      u ≠ v ∧ ¬ (twoSidedZeroDivisorGraph (_root_.Matrix (Fin 2) (Fin 2) (ZMod 2))).Adj u v) ∧
    (∃ A B : _root_.Matrix (Fin 2) (Fin 2) (ZMod 2),
      A ∈ Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      B ∈ Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) (ZMod 2)) ∧
      A * B = 0 ∧ B * A ≠ 0) := by
  let E0 : _root_.Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    _root_.Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0
  let E1 : _root_.Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    _root_.Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0
  let Ea : _root_.Matrix (Fin 2) (Fin 2) (ZMod 2) :=
    _root_.Matrix.of fun i j ↦ if (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 1) then 1 else 0
  have hE0_ne : E0 ≠ 0 := by
    intro h
    have h1 := congrFun (congrFun h 1) 1
    simp [E0] at h1
  have hE1_ne : E1 ≠ 0 := by
    intro h
    have h1 := congrFun (congrFun h 0) 0
    simp [E1] at h1
  have hEa_ne : Ea ≠ 0 := by
    intro h
    have h1 := congrFun (congrFun h 1) 0
    simp [Ea] at h1
  have hE0_det : E0.det = 0 := by
    rw [_root_.Matrix.det_fin_two]
    simp [E0]
  have hE1_det : E1.det = 0 := by
    rw [_root_.Matrix.det_fin_two]
    simp [E1]
  have hEa_det : Ea.det = 0 := by
    rw [_root_.Matrix.det_fin_two]
    simp [Ea]
  have hE0_mem :
      E0 ∈ Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr ⟨hE0_ne, hE0_det⟩
  have hE1_mem :
      E1 ∈ Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr ⟨hE1_ne, hE1_det⟩
  have hEa_mem :
      Ea ∈ Ring.nonZeroTwoSidedZeroDivisors (_root_.Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    Matrix.mem_nonZeroTwoSidedZeroDivisors_iff.mpr ⟨hEa_ne, hEa_det⟩
  have hE0_E1 : E0 * E1 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, E0, E1]
  have hE0_Ea : E0 * Ea = Ea := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, E0, Ea]
  have hEa_E0 : Ea * E0 = E0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, E0, Ea]
  have hE0_ne_E1 : E0 ≠ E1 := by
    intro h
    have h1 := congrFun (congrFun h 0) 0
    simp [E0, E1] at h1
  have hE0_ne_Ea : E0 ≠ Ea := by
    intro h
    have h1 := congrFun (congrFun h 1) 0
    simp [E0, Ea] at h1
  have hE1_Ea : E1 * Ea = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [_root_.Matrix.mul_apply, E1, Ea]
  have hEa_E1 : Ea * E1 ≠ 0 := by
    intro h
    have h1 := congrFun (congrFun h 1) 0
    simp [_root_.Matrix.mul_apply, E1, Ea] at h1
  refine ⟨⟨⟨E0, hE0_mem⟩, ⟨E1, hE1_mem⟩, ?_⟩, ⟨⟨E0, hE0_mem⟩, ⟨Ea, hEa_mem⟩, ?_⟩,
    ⟨E1, Ea, hE1_mem, hEa_mem, hE1_Ea, hEa_E1⟩⟩
  · rw [twoSidedZeroDivisorGraph_adj]
    exact ⟨mt (congrArg Subtype.val) hE0_ne_E1, Or.inl hE0_E1⟩
  · refine ⟨mt (congrArg Subtype.val) hE0_ne_Ea, ?_⟩
    rw [twoSidedZeroDivisorGraph_adj, hE0_Ea, hEa_E0]
    exact fun h ↦ h.2.elim hEa_ne hE0_ne

end Witness

end PaperLib.SimpleGraph
