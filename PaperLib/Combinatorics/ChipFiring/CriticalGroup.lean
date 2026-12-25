/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ChipFiring.Basic
public import PaperLib.Combinatorics.MatrixTree.SpectralKirchhoff
public import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup
public import Mathlib.GroupTheory.OrderOfElement

import PaperLib.LinearAlgebra.Matrix.CriticalGroup
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Critical Group, Kirchhoff Order Formula, and `q`-Reduced Divisors

This module develops the algebraic and combinatorial theory of the critical group (or sandpile /
Jacobian group) and `q`-reduced divisors of a finite simple graph `G : SimpleGraph V`:

1. **Divisor degree and degree-zero subgroup**: `SimpleGraph.divisorDeg`,
   `SimpleGraph.degZeroDivisors`, degree conservation under chip-firing, and linear equivalence
   characterized via `LinearMap.range (G.lapMatrix ℤ).mulVecLin`.
2. **Graph critical group and degree-zero quotient bridge**:
`PaperLib.Combinatorics.ChipFiring.criticalGroup` as the
   integer torsion submodule `(G.lapMatrix ℤ).intCriticalGroup`, invariance under negating the
   Laplacian sign convention, degree-zero vanishing of all torsion classes, and for connected `G`
   the surjective homomorphism `SimpleGraph.Connected.toCriticalGroup` identifying
   `G.criticalGroup` with degree-zero divisors modulo `SimpleGraph.DivisorEquiv`.
3. **Kirchhoff critical group order formula**: for connected `G`,
   `Nat.card G.criticalGroup = G.spanningTreeCount`.
4. **`q`-reduced divisors**: `SimpleGraph.IsQReduced`, connectedness of graphs admitting a
   `q`-reduced divisor, uniqueness in each linear equivalence class, existence on connected
   graphs via shortest-path distance potentials, and unique `q`-reduced representatives for
   every element of `G.criticalGroup`.
5. **Concrete witnesses**: non-vacuity and sharpness computations on `completeGraph (Fin 3)` and
   the edgeless two-vertex graph `⊥ : SimpleGraph (Fin 2)`.

## Main declarations

* `SimpleGraph.divisorDeg`, `SimpleGraph.degZeroDivisors`,
  `SimpleGraph.divisorEquiv_iff_sub_mem_range_lapMatrix`,
  `SimpleGraph.divisorEquiv_zero_iff_mem_range_lapMatrix`.
* `PaperLib.Combinatorics.ChipFiring.criticalGroup`, `SimpleGraph.finite_criticalGroup`,
  `SimpleGraph.intCriticalGroup_neg_lapMatrix`,
  `SimpleGraph.divisorDeg_eq_zero_of_mkQ_mem_intCriticalGroup`,
  `SimpleGraph.Connected.mkQ_mem_intCriticalGroup_iff`,
  `SimpleGraph.Connected.toCriticalGroup`, `SimpleGraph.Connected.toCriticalGroup_surjective`,
  `SimpleGraph.Connected.toCriticalGroup_eq_zero_iff`,
  `SimpleGraph.Connected.toCriticalGroup_eq_iff`,
  `SimpleGraph.Connected.dvd_iff_nsmul_divisorEquiv_zero`.
* `SimpleGraph.Connected.natCard_criticalGroup_eq_spanningTreeCount`.
* `SimpleGraph.IsQReduced`, `SimpleGraph.IsQReduced.connected`,
  `SimpleGraph.eq_of_isQReduced_of_divisorEquiv`,
  `SimpleGraph.Connected.exists_isQReduced_divisorEquiv`,
  `SimpleGraph.Connected.existsUnique_isQReduced_divisorEquiv`,
  `SimpleGraph.Connected.existsUnique_isQReduced_of_criticalGroup`.
* `SimpleGraph.natCard_criticalGroup_top_fin_three`,
  `SimpleGraph.isQReduced_single_sub_single_top_fin_three`,
  `SimpleGraph.not_exists_isQReduced_bot_fin_two`.

## References

* Aren Martinian, Andrés R. Vindas-Meléndez, *On the critical group of hinge graphs*,
  arXiv:2210.01793 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset Matrix

/-! ### 1. Divisor Degree, Degree-Zero Subgroup, and Laplacian Range -/

section DivisorDegree

variable {V : Type*} [Fintype V]

/-- Total degree `∑ v, D v` of an integer divisor `D : V → ℤ` on a finite vertex type `V`. -/
def divisorDeg (D : V → ℤ) : ℤ :=
  ∑ v : V, D v

/-- Definitional equation for `SimpleGraph.divisorDeg`. -/
theorem divisorDeg_def (D : V → ℤ) : divisorDeg D = ∑ v : V, D v := by rfl

@[simp, grind =]
theorem divisorDeg_zero : divisorDeg (0 : V → ℤ) = 0 := by simp [divisorDeg_def]

@[simp, grind =]
theorem divisorDeg_add (D₁ D₂ : V → ℤ) :
    divisorDeg (D₁ + D₂) = divisorDeg D₁ + divisorDeg D₂ := by
  simp [divisorDeg_def, Finset.sum_add_distrib]

@[simp, grind =]
theorem divisorDeg_neg (D : V → ℤ) : divisorDeg (-D) = -divisorDeg D := by simp [divisorDeg_def]

@[simp, grind =]
theorem divisorDeg_sub (D₁ D₂ : V → ℤ) :
    divisorDeg (D₁ - D₂) = divisorDeg D₁ - divisorDeg D₂ := by
  simp [divisorDeg_def, Finset.sum_sub_distrib]

/-- `divisorDeg` commutes with `ℤ`-scalar multiplication. -/
theorem divisorDeg_smul (c : ℤ) (D : V → ℤ) :
    divisorDeg (c • D) = c * divisorDeg D := by simp [divisorDeg_def, Finset.mul_sum]

/-- `divisorDeg` commutes with `ℕ`-scalar multiplication. -/
theorem divisorDeg_nsmul (n : ℕ) (D : V → ℤ) :
    divisorDeg (n • D) = (n : ℤ) * divisorDeg D := by rw [← natCast_zsmul, divisorDeg_smul]

@[simp, grind =]
theorem divisorDeg_single [DecidableEq V] (v : V) (c : ℤ) :
    divisorDeg (Pi.single v c) = c := by simp [divisorDeg_def]

end DivisorDegree

/-- The additive subgroup of degree-zero integer divisors `{D : V → ℤ | divisorDeg D = 0}`. -/
def degZeroDivisors (V : Type*) [Fintype V] : AddSubgroup (V → ℤ) where
  carrier := {D : V → ℤ | divisorDeg D = 0}
  zero_mem' := divisorDeg_zero
  add_mem' {D₁ D₂} h₁ h₂ := by
    change divisorDeg (D₁ + D₂) = 0; rw [divisorDeg_add, h₁, h₂, add_zero]
  neg_mem' {D} h := by
    change divisorDeg (-D) = 0; rw [divisorDeg_neg, h, neg_zero]

@[simp, grind =]
theorem mem_degZeroDivisors_iff {V : Type*} [Fintype V] {D : V → ℤ} :
    D ∈ degZeroDivisors V ↔ divisorDeg D = 0 := by rfl

@[simp, grind =]
theorem divisorDeg_coe_degZeroDivisors {V : Type*} [Fintype V] (D : degZeroDivisors V) :
    divisorDeg D.val = 0 := D.property

section DivisorEquivRange

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

@[simp, grind =]
theorem divisorDeg_lapMatrix_mulVec (v : V → ℤ) :
    divisorDeg (G.lapMatrix ℤ *ᵥ v) = 0 := by
  rw [divisorDeg_def]; exact G.sum_lapMatrix_mulVec_eq_zero v

@[simp, grind =]
theorem divisorDeg_chipFire (D v : V → ℤ) :
    divisorDeg (G.chipFire D v) = divisorDeg D := by
  rw [divisorDeg_def, divisorDeg_def]; exact G.sum_chipFire D v

/-- Two divisors are linearly equivalent iff their difference lies in the image of
`(G.lapMatrix ℤ).mulVecLin`. -/
theorem divisorEquiv_iff_sub_mem_range_lapMatrix (C₁ C₂ : V → ℤ) :
    G.DivisorEquiv C₁ C₂ ↔ C₁ - C₂ ∈ LinearMap.range (G.lapMatrix ℤ).mulVecLin := by
  rw [G.divisorEquiv_iff]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v, by rw [Matrix.mulVecLin_apply, ← hv, G.chipFire_def]; abel⟩,
    fun ⟨v, hv⟩ ↦ ⟨v, by rw [G.chipFire_def, ← Matrix.mulVecLin_apply, hv]; abel⟩⟩

/-- A divisor `D` is linearly equivalent to `0` iff `D` lies in the image of
`(G.lapMatrix ℤ).mulVecLin`. -/
theorem divisorEquiv_zero_iff_mem_range_lapMatrix (D : V → ℤ) :
    G.DivisorEquiv D 0 ↔ D ∈ LinearMap.range (G.lapMatrix ℤ).mulVecLin := by
  simpa using G.divisorEquiv_iff_sub_mem_range_lapMatrix D 0

end DivisorEquivRange

/-- Linearly equivalent divisors have equal degree. -/
theorem DivisorEquiv.divisorDeg_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D₁ D₂ : V → ℤ} (h : G.DivisorEquiv D₁ D₂) :
    divisorDeg D₁ = divisorDeg D₂ := by
  obtain ⟨v, rfl⟩ := (G.divisorEquiv_iff D₁ D₂).mp h
  exact (G.divisorDeg_chipFire D₁ v).symm

/-! ### 2. Graph Critical Group and Degree-Zero Quotient Bridge -/

private lemma eq_of_eq_off_of_divisorDeg_eq {V : Type*} [Fintype V] {q : V} {f g : V → ℤ}
    (hoff : ∀ u : V, u ≠ q → f u = g u) (hdeg : divisorDeg f = divisorDeg g) : f = g := by
  classical
  ext u
  rcases eq_or_ne u q with rfl | hu
  · have hf : divisorDeg f = f u + ∑ v ∈ Finset.univ.erase u, f v := by
      rw [divisorDeg_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hg : divisorDeg g = g u + ∑ v ∈ Finset.univ.erase u, g v := by
      rw [divisorDeg_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hsum : ∑ v ∈ Finset.univ.erase u, f v = ∑ v ∈ Finset.univ.erase u, g v :=
      Finset.sum_congr rfl fun v hv ↦ hoff v (Finset.ne_of_mem_erase hv)
    linarith
  · exact hoff u hu

section CriticalGroupBridge

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The critical group (or sandpile / Jacobian group) of a finite simple graph `G`, defined as
the integer torsion subgroup `(G.lapMatrix ℤ).intCriticalGroup` of the Laplacian cokernel. -/
abbrev _root_.PaperLib.Combinatorics.ChipFiring.criticalGroup (G : SimpleGraph V)
  [DecidableRel G.Adj] : Type _ :=
  (G.lapMatrix ℤ).intCriticalGroup

/-- The critical group of any finite simple graph is finite. -/
theorem finite_criticalGroup (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finite (PaperLib.Combinatorics.ChipFiring.criticalGroup G) :=
  Matrix.finite_intCriticalGroup (G.lapMatrix ℤ)

/-- The negated Laplacian `-(G.lapMatrix ℤ)` and `G.lapMatrix ℤ` have identical column spaces. -/
theorem range_neg_lapMatrix_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    LinearMap.range (-(G.lapMatrix ℤ)).mulVecLin = LinearMap.range (G.lapMatrix ℤ).mulVecLin := by
  ext x
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Matrix.neg_mulVec]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨-v, by rw [Matrix.mulVec_neg, hv]⟩,
    fun ⟨v, hv⟩ ↦ ⟨-v, by rw [Matrix.mulVec_neg, neg_neg, hv]⟩⟩

/-- Negating the Laplacian matrix (passing between `degMatrix - adjMatrix` and
`adjMatrix - degMatrix`) preserves the integer column space and induces an additive isomorphism
on integer critical groups. -/
noncomputable def intCriticalGroupNegLapEquiv (G : SimpleGraph V) [DecidableRel G.Adj] :
    (-(G.lapMatrix ℤ)).intCriticalGroup ≃+ (PaperLib.Combinatorics.ChipFiring.criticalGroup G) := by
  let e := Submodule.quotEquivOfEq _ _ G.range_neg_lapMatrix_eq
  refine
    { toFun := fun x ↦ ⟨e x.val, by
        obtain ⟨c, hc, hcx⟩ := (Matrix.mem_intCriticalGroup_iff _ _).mp x.property
        exact (Matrix.mem_intCriticalGroup_iff _ _).mpr
          ⟨c, hc, by rw [← map_zsmul, hcx, map_zero]⟩⟩
      invFun := fun y ↦ ⟨e.symm y.val, by
        obtain ⟨c, hc, hcy⟩ := (Matrix.mem_intCriticalGroup_iff _ _).mp y.property
        exact (Matrix.mem_intCriticalGroup_iff _ _).mpr
          ⟨c, hc, by rw [← map_zsmul, hcy, map_zero]⟩⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun x₁ x₂ ↦ Subtype.ext (map_add e x₁.val x₂.val) }

/-- Every divisor whose cokernel class lies in `(G.lapMatrix ℤ).intCriticalGroup` has degree
zero. -/
theorem divisorDeg_eq_zero_of_mkQ_mem_intCriticalGroup {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : V → ℤ}
    (h : Submodule.mkQ (LinearMap.range (G.lapMatrix ℤ).mulVecLin) D ∈
      (G.lapMatrix ℤ).intCriticalGroup) :
    divisorDeg D = 0 := by
  rw [Matrix.mem_intCriticalGroup_iff] at h
  obtain ⟨c, hc, hcz⟩ := h
  rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    LinearMap.mem_range] at hcz
  obtain ⟨v, hv⟩ := hcz
  have hdeg : c * divisorDeg D = 0 := by
    rw [← divisorDeg_smul, ← hv, Matrix.mulVecLin_apply, G.divisorDeg_lapMatrix_mulVec]
  exact (mul_eq_zero.mp hdeg).resolve_left hc

private lemma det_reducedLapMatrix_eq_spanningTreeCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (q : V) :
    ((G.lapMatrix ℤ).submatrix (Subtype.val : {u : V // u ≠ q} → V)
      (Subtype.val : {u : V // u ≠ q} → V)).det = (G.spanningTreeCount : ℤ) := by
  rw [← Matrix.adjugate_apply_self_eq_det_submatrix_ne (G.lapMatrix ℤ) q,
    G.adjugate_lapMatrix_eq_spanningTreeCount q q]

private lemma lapMatrix_mulVec_extend_zero (G : SimpleGraph V) [DecidableRel G.Adj] (q : V)
    (w : {u : V // u ≠ q} → ℤ) (u : {u : V // u ≠ q}) :
    (G.lapMatrix ℤ *ᵥ fun v ↦ if hv : v = q then 0 else w ⟨v, hv⟩) u.val =
      (((G.lapMatrix ℤ).submatrix (Subtype.val : {v : V // v ≠ q} → V)
        (Subtype.val : {v : V // v ≠ q} → V)) *ᵥ w) u := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ q)]
  simp only [↓reduceDIte, mul_zero, zero_add]
  refine Finset.sum_bij (fun v hv ↦ ⟨v, Finset.ne_of_mem_erase hv⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun x _ ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩, rfl⟩) ?_
  intro v hv; simp [Finset.ne_of_mem_erase hv]

/-- On a connected graph `G`, the Laplacian cokernel class of `D : V → ℤ` is torsion iff
`divisorDeg D = 0`. -/
theorem Connected.mkQ_mem_intCriticalGroup_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (D : V → ℤ) :
    Submodule.mkQ (LinearMap.range (G.lapMatrix ℤ).mulVecLin) D ∈
      (G.lapMatrix ℤ).intCriticalGroup ↔ divisorDeg D = 0 := by
  refine ⟨divisorDeg_eq_zero_of_mkQ_mem_intCriticalGroup, fun hdeg ↦ ?_⟩
  let q : V := hG.nonempty.some
  let val : {u : V // u ≠ q} → V := Subtype.val
  let M : Matrix {u : V // u ≠ q} {u : V // u ≠ q} ℤ := (G.lapMatrix ℤ).submatrix val val
  have hMdet : M.det = (G.spanningTreeCount : ℤ) := det_reducedLapMatrix_eq_spanningTreeCount G q
  have hMne : M.det ≠ 0 := hMdet ▸ Nat.cast_ne_zero.mpr hG.spanningTreeCount_pos.ne'
  rw [Matrix.mem_intCriticalGroup_iff]
  refine ⟨M.det, hMne, ?_⟩
  rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_range]
  let w : {u : V // u ≠ q} → ℤ := M.adjugate *ᵥ fun u ↦ D u.val
  refine ⟨fun v ↦ if hv : v = q then 0 else w ⟨v, hv⟩, ?_⟩
  rw [Matrix.mulVecLin_apply]
  refine eq_of_eq_off_of_divisorDeg_eq (q := q) (fun u hu ↦ ?_) ?_
  · rw [lapMatrix_mulVec_extend_zero G q w ⟨u, hu⟩]
    dsimp [w]
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  · rw [G.divisorDeg_lapMatrix_mulVec, divisorDeg_smul, hdeg, mul_zero]

/-- Canonical additive homomorphism from `degZeroDivisors V` to `G.criticalGroup` for a
connected finite simple graph `G`. -/
def Connected.toCriticalGroup {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    degZeroDivisors V →+ (PaperLib.Combinatorics.ChipFiring.criticalGroup G) where
  toFun D := ⟨Submodule.mkQ (LinearMap.range (G.lapMatrix ℤ).mulVecLin) D.val,
    (hG.mkQ_mem_intCriticalGroup_iff D.val).mpr D.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' D₁ D₂ := Subtype.ext (map_add _ D₁.val D₂.val)

@[simp]
theorem Connected.coe_toCriticalGroup_apply {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (D : degZeroDivisors V) :
    (hG.toCriticalGroup D : (G.lapMatrix ℤ).intCokernel) =
      Submodule.mkQ (LinearMap.range (G.lapMatrix ℤ).mulVecLin) D.val := by rfl

/-- `Connected.toCriticalGroup` is surjective onto `G.criticalGroup`. -/
theorem Connected.toCriticalGroup_surjective {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) : Function.Surjective hG.toCriticalGroup := by
  rintro ⟨x, hx⟩
  obtain ⟨D, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨⟨D, divisorDeg_eq_zero_of_mkQ_mem_intCriticalGroup hx⟩, rfl⟩

@[simp]
theorem Connected.toCriticalGroup_eq_zero_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (D : degZeroDivisors V) :
    hG.toCriticalGroup D = 0 ↔ G.DivisorEquiv D.val 0 := by
  rw [Subtype.ext_iff, hG.coe_toCriticalGroup_apply, ZeroMemClass.coe_zero,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    G.divisorEquiv_zero_iff_mem_range_lapMatrix]

/-- Two degree-zero divisors define the same class in `G.criticalGroup` iff they are linearly
equivalent under chip-firing. -/
theorem Connected.toCriticalGroup_eq_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (D₁ D₂ : degZeroDivisors V) :
    hG.toCriticalGroup D₁ = hG.toCriticalGroup D₂ ↔ G.DivisorEquiv D₁.val D₂.val := by
  rw [← sub_eq_zero, ← map_sub, hG.toCriticalGroup_eq_zero_iff, AddSubgroup.coe_sub,
    G.divisorEquiv_zero_iff_mem_range_lapMatrix, G.divisorEquiv_iff_sub_mem_range_lapMatrix]

/-- The additive order of `hG.toCriticalGroup D` divides `n` iff `(n : ℤ) • D.1` is linearly
equivalent to `0`. -/
theorem Connected.dvd_iff_nsmul_divisorEquiv_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {n : ℕ} (D : degZeroDivisors V) :
    addOrderOf (hG.toCriticalGroup D) ∣ n ↔ G.DivisorEquiv ((n : ℤ) • D.val) 0 := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, hG.toCriticalGroup_eq_zero_iff]
  change G.DivisorEquiv (n • D.val) 0 ↔ G.DivisorEquiv ((n : ℤ) • D.val) 0
  rw [natCast_zsmul]

end CriticalGroupBridge

/-! ### 3. Kirchhoff Critical Group Order Formula -/

section KirchhoffOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Kirchhoff's critical group order theorem: for any connected finite simple graph `G`,
the order of `G.criticalGroup` equals the number of spanning trees `G.spanningTreeCount`. -/
theorem Connected.natCard_criticalGroup_eq_spanningTreeCount {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    Nat.card (PaperLib.Combinatorics.ChipFiring.criticalGroup G) = G.spanningTreeCount := by
  let q : V := hG.nonempty.some
  let val : {u : V // u ≠ q} → V := Subtype.val
  have hMdet : ((G.lapMatrix ℤ).submatrix val val).det =
      (G.spanningTreeCount : ℤ) := det_reducedLapMatrix_eq_spanningTreeCount G q
  have hMne : ((G.lapMatrix ℤ).submatrix val val).det ≠ 0 :=
    hMdet ▸ Nat.cast_ne_zero.mpr hG.spanningTreeCount_pos.ne'
  let e := Matrix.intCriticalGroupEquivIntCokernelSubmatrixNe (G.isSymm_lapMatrix ℤ)
    (G.lapMatrix_mulVec_const_eq_zero 1) (i := q) (by simp) hMne
  rw [Nat.card_congr e.toEquiv, Matrix.natCard_intCokernel_of_det_ne_zero hMne, hMdet,
    Int.natAbs_natCast]

end KirchhoffOrder

/-! ### 4. `q`-Reduced Divisors: Existence and Uniqueness -/

section QReduced

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A divisor `D : V → ℤ` on `G` is `q`-reduced with respect to root vertex `q : V` if `D` is
nonnegative away from `q` and firing every nonempty subset `S ⊆ V \ {q}` leaves at least one
vertex of `S` with negative chip count. -/
def IsQReduced (G : SimpleGraph V) [DecidableRel G.Adj] (q : V) (D : V → ℤ) : Prop :=
  (∀ v, v ≠ q → 0 ≤ D v) ∧
    ∀ S : Finset V, S.Nonempty → q ∉ S →
      ∃ v ∈ S, G.chipFire D (fun u ↦ if u ∈ S then 1 else 0) v < 0

/-- Definitional equation for `SimpleGraph.IsQReduced`. -/
theorem isQReduced_def (G : SimpleGraph V) [DecidableRel G.Adj] (q : V) (D : V → ℤ) :
    G.IsQReduced q D =
      ((∀ v, v ≠ q → 0 ≤ D v) ∧
        ∀ S : Finset V, S.Nonempty → q ∉ S →
          ∃ v ∈ S, G.chipFire D (fun u ↦ if u ∈ S then 1 else 0) v < 0) := by rfl

@[simp]
theorem isQReduced_iff (G : SimpleGraph V) [DecidableRel G.Adj] (q : V) (D : V → ℤ) :
    G.IsQReduced q D ↔
      (∀ v, v ≠ q → 0 ≤ D v) ∧
        ∀ S : Finset V, S.Nonempty → q ∉ S →
          ∃ v ∈ S, G.chipFire D (fun u ↦ if u ∈ S then 1 else 0) v < 0 := by rfl

/-- Any graph admitting a `q`-reduced divisor is connected. -/
theorem IsQReduced.connected {G : SimpleGraph V} [DecidableRel G.Adj] {q : V} {D : V → ℤ}
    (h : G.IsQReduced q D) : G.Connected := by
  classical
  have hreach : ∀ v : V, G.Reachable q v := by
    by_contra hnot
    push Not at hnot
    obtain ⟨v₀, hv₀⟩ := hnot
    let S : Finset V := Finset.univ.filter fun v ↦ ¬ G.Reachable q v
    have hS_ne : S.Nonempty := ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ v₀, hv₀⟩⟩
    have hqS : q ∉ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not]; exact ⟨.nil⟩
    obtain ⟨v, hvS, hlt⟩ := h.2 S hS_ne hqS
    have hv_nreach : ¬ G.Reachable q v := (Finset.mem_filter.mp hvS).2
    have hv_neq : v ≠ q := fun heq ↦ hv_nreach (by subst heq; exact ⟨.nil⟩)
    have hsum : ∑ u ∈ G.neighborFinset v, (if u ∈ S then (1 : ℤ) else 0) =
        (G.degree v : ℤ) := by
      have h1 : ∀ u ∈ G.neighborFinset v, (if u ∈ S then (1 : ℤ) else 0) = 1 := fun u hu ↦ by
        have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun hqu ↦
          hv_nreach (hqu.trans ((G.mem_neighborFinset v u).mp hu).symm.reachable)⟩
        simp [huS]
      rw [Finset.sum_congr rfl h1]
      simp [G.card_neighborFinset_eq_degree v]
    rw [G.chipFire_apply] at hlt
    simp only [hvS, ↓reduceIte, mul_one, hsum] at hlt
    linarith [h.1 v hv_neq]
  have : Nonempty V := ⟨q⟩
  exact Connected.mk fun u v ↦ (hreach u).symm.trans (hreach v)

private lemma nonpos_sub_of_isQReduced_chipFire {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : V} {D₁ D₂ v : V → ℤ} (h₁ : G.IsQReduced q D₁) (h₂ : ∀ u, u ≠ q → 0 ≤ D₂ u)
    (hf : G.chipFire D₁ v = D₂) (u : V) : v u - v q ≤ 0 := by
  let r : V → ℤ := v + fun _ ↦ -v q
  have hrq : r q = 0 := by simp [r]
  have hfr : G.chipFire D₁ r = D₂ := by rw [G.chipFire_add_const, hf]
  let M : ℤ := Finset.univ.sup' ⟨q, Finset.mem_univ q⟩ r
  have hr_le : ∀ w : V, r w ≤ M := fun w ↦ Finset.le_sup' r (Finset.mem_univ w)
  suffices hM : M ≤ 0 by
    have hu := hr_le u
    dsimp [r] at hu
    linarith
  by_contra hM_pos
  push Not at hM_pos
  let S : Finset V := Finset.univ.filter fun w ↦ r w = M
  obtain ⟨w₀, _, hw₀⟩ := Finset.exists_mem_eq_sup' ⟨q, Finset.mem_univ q⟩ r
  have hS_ne : S.Nonempty := ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, hw₀.symm⟩⟩
  have hqS : q ∉ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hrq]
    omega
  obtain ⟨w, hwS, hlt⟩ := h₁.2 S hS_ne hqS
  have hrw : r w = M := (Finset.mem_filter.mp hwS).2
  have hw_neq : w ≠ q := fun heq ↦ hqS (heq ▸ hwS)
  have hD₂w : 0 ≤ D₂ w := h₂ w hw_neq
  have hsum_le : ∑ z ∈ G.neighborFinset w, r z ≤
      (G.degree w : ℤ) * (M - 1) +
        ∑ z ∈ G.neighborFinset w, (if z ∈ S then (1 : ℤ) else 0) := by
    have hcard : ((G.neighborFinset w).card : ℤ) * (M - 1) =
        ∑ _z ∈ G.neighborFinset w, (M - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [← G.card_neighborFinset_eq_degree w, hcard, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    by_cases hzS : z ∈ S
    · rw [(Finset.mem_filter.mp hzS).2]
      simp [hzS]
    · have hz_ne : r z ≠ M := fun heq ↦ hzS (Finset.mem_filter.mpr ⟨Finset.mem_univ z, heq⟩)
      have hz_le := hr_le z
      simp only [hzS, ↓reduceIte, add_zero]
      omega
  have hfire_eq : D₂ w = D₁ w - (G.degree w : ℤ) * M + ∑ z ∈ G.neighborFinset w, r z := by
    rw [← hfr, G.chipFire_apply, hrw]
  rw [G.chipFire_apply] at hlt
  simp only [hwS, ↓reduceIte, mul_one] at hlt
  linarith

/-- Uniqueness of `q`-reduced divisors: at most one `q`-reduced divisor exists in each linear
equivalence class. -/
theorem eq_of_isQReduced_of_divisorEquiv {G : SimpleGraph V} [DecidableRel G.Adj]
    {q : V} {D₁ D₂ : V → ℤ} (h₁ : G.IsQReduced q D₁) (h₂ : G.IsQReduced q D₂)
    (heq : G.DivisorEquiv D₁ D₂) : D₁ = D₂ := by
  obtain ⟨v, hv⟩ := (G.divisorEquiv_iff D₁ D₂).mp heq
  have hv' : G.chipFire D₂ (-v) = D₁ := by
    rw [← hv, G.chipFire_chipFire, add_neg_cancel, G.chipFire_zero]
  have hconst : v = fun _ ↦ v q := by
    ext u
    have hle₁ := nonpos_sub_of_isQReduced_chipFire h₁ h₂.1 hv u
    have hle₂ := nonpos_sub_of_isQReduced_chipFire h₂ h₁.1 hv' u
    simp only [Pi.neg_apply] at hle₂
    linarith
  rw [← hv, hconst, G.chipFire_def, G.lapMatrix_mulVec_const_eq_zero, sub_zero]

private lemma chipFire_zero_distBase_ge_one {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (q : V) :
    let N := Fintype.card V
    let B : ℤ := 2 * (N : ℤ) + 1
    let r₀ : V → ℤ := fun w ↦ B ^ (N - G.dist q w)
    ∀ w : V, w ≠ q → 1 ≤ G.chipFire 0 r₀ w := by
  classical
  intro N B r₀ w hw
  have hreach : G.Reachable q w := hG.preconnected q w
  have hd_pos : 0 < G.dist q w := hreach.pos_dist_of_ne hw.symm
  obtain ⟨p, hp⟩ := G.exists_walk_of_dist_ne_zero hd_pos.ne'
  have hd_lt : G.dist q w < N := by
    calc G.dist q w ≤ p.bypass.length := G.dist_le p.bypass
      _ < Fintype.card V := p.bypass_isPath.length_lt
  have hrev_len : p.reverse.length = G.dist q w := by simp [hp]
  obtain ⟨u, hadj, hdu⟩ : ∃ u : V, G.Adj w u ∧ G.dist q u + 1 ≤ G.dist q w := by
    cases hrev : p.reverse with
    | nil =>
      rw [hrev, Walk.length_nil] at hrev_len
      omega
    | @cons _ u _ hadj p' =>
      refine ⟨u, hadj, ?_⟩
      rw [hrev, Walk.length_cons] at hrev_len
      have hle : G.dist q u ≤ p'.reverse.length := G.dist_le p'.reverse
      simp only [Walk.length_reverse] at hle
      omega
  have hB_pos : (1 : ℤ) ≤ B := by dsimp [B]; omega
  have hr₀_nonneg : ∀ z : V, 0 ≤ r₀ z := fun z ↦ pow_nonneg (by omega) _
  have hr₀_ge_one : 1 ≤ r₀ w := one_le_pow₀ hB_pos
  have hu_mem : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr hadj
  have hpow_le : B * r₀ w ≤ r₀ u := by
    have hexp : N - G.dist q w + 1 ≤ N - G.dist q u := by omega
    calc B * r₀ w = B ^ (N - G.dist q w + 1) := by dsimp [r₀]; rw [pow_succ']
      _ ≤ B ^ (N - G.dist q u) := pow_le_pow_right₀ hB_pos hexp
  have hsum_ge : B * r₀ w ≤ ∑ z ∈ G.neighborFinset w, r₀ z :=
    hpow_le.trans (Finset.single_le_sum (fun z _ ↦ hr₀_nonneg z) hu_mem)
  have hdeg_le : (G.degree w : ℤ) * r₀ w ≤ (N : ℤ) * r₀ w := by
    have hdeg : G.degree w ≤ N := by
      rw [← G.card_neighborFinset_eq_degree w]
      exact Finset.card_le_univ _
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg) (by linarith)
  rw [G.chipFire_apply, Pi.zero_apply, zero_sub]
  dsimp [B] at hsum_ge
  nlinarith

/-- Existence of `q`-reduced divisors on connected graphs: every divisor `D` is linearly
equivalent to some `q`-reduced divisor `D'`. -/
theorem Connected.exists_isQReduced_divisorEquiv {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (q : V) (D : V → ℤ) :
    ∃ D' : V → ℤ, G.IsQReduced q D' ∧ G.DivisorEquiv D D' := by
  let N := Fintype.card V
  let B : ℤ := 2 * (N : ℤ) + 1
  let r₀ : V → ℤ := fun w ↦ B ^ (N - G.dist q w)
  have hr₀_step : ∀ w : V, w ≠ q → 1 ≤ G.chipFire 0 r₀ w :=
    chipFire_zero_distBase_ge_one hG q
  let k : ℤ := ∑ w : V, max 0 (-D w)
  have hk_nonneg : 0 ≤ k := Finset.sum_nonneg fun w _ ↦ le_max_left 0 (-D w)
  let D₀ : V → ℤ := G.chipFire D (k • r₀)
  have hD₀_equiv : G.DivisorEquiv D D₀ := (G.divisorEquiv_iff D D₀).mpr ⟨k • r₀, rfl⟩
  have hD₀_nonneg : ∀ w : V, w ≠ q → 0 ≤ D₀ w := fun w hw ↦ by
    have hkw : -D w ≤ k :=
      (le_max_right 0 (-D w)).trans
        (Finset.single_le_sum (fun z _ ↦ le_max_left 0 (-D z)) (Finset.mem_univ w))
    have hfire : D₀ w = D w + k * G.chipFire 0 r₀ w := by
      dsimp [D₀]
      simp only [G.chipFire_def, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply,
        Pi.zero_apply, zero_sub, smul_eq_mul]
      ring
    nlinarith [hr₀_step w hw]
  let h : V → ℤ := fun w ↦ B ^ N - r₀ w
  have hhq : h q = 0 := by simp [h, r₀]
  have hh_nonneg : ∀ w : V, 0 ≤ h w := fun w ↦ by
    have hle : r₀ w ≤ B ^ N :=
      pow_le_pow_right₀ (by dsimp [B]; omega) (Nat.sub_le N (G.dist q w))
    dsimp [h]
    linarith
  have hLh : G.lapMatrix ℤ *ᵥ h = G.chipFire 0 r₀ := by
    have hdef : h = (fun _ ↦ B ^ N) - r₀ := rfl
    rw [hdef, Matrix.mulVec_sub, G.lapMatrix_mulVec_const_eq_zero, G.chipFire_def]
  let pot : (V → ℤ) → ℤ := fun E ↦ ∑ w : V, E w * h w
  have hpot_nonneg : ∀ E : V → ℤ, (∀ w, w ≠ q → 0 ≤ E w) → 0 ≤ pot E := fun E hE ↦ by
    refine Finset.sum_nonneg fun w _ ↦ ?_
    rcases eq_or_ne w q with rfl | hw
    · simp [hhq]
    · exact mul_nonneg (hE w hw) (hh_nonneg w)
  suffices hrec : ∀ m : ℕ, ∀ E : V → ℤ, pot E < m → (∀ w, w ≠ q → 0 ≤ E w) →
      ∃ D' : V → ℤ, G.IsQReduced q D' ∧ G.DivisorEquiv E D' by
    have hlt : pot D₀ < ((pot D₀).toNat + 1 : ℕ) := by
      have hp0 := hpot_nonneg D₀ hD₀_nonneg
      omega
    obtain ⟨D', hred, heq⟩ := hrec ((pot D₀).toNat + 1) D₀ hlt hD₀_nonneg
    exact ⟨D', hred, hD₀_equiv.trans heq⟩
  intro m
  induction m with
  | zero =>
    intro E hlt hE
    simp only [Nat.cast_zero] at hlt
    linarith [hpot_nonneg E hE]
  | succ m ih =>
    intro E hlt hE
    by_cases hred : G.IsQReduced q E
    · exact ⟨E, hred, G.divisorEquiv_refl E⟩
    · rw [G.isQReduced_iff, not_and_or] at hred
      have hnot := hred.resolve_left (not_not.mpr hE)
      push Not at hnot
      obtain ⟨S, hS_ne, hqS, hS_nonneg⟩ := hnot
      let indS : V → ℤ := fun u ↦ if u ∈ S then 1 else 0
      let E' : V → ℤ := G.chipFire E indS
      have hE'_nonneg : ∀ w : V, w ≠ q → 0 ≤ E' w := fun w hw ↦ by
        by_cases hwS : w ∈ S
        · exact hS_nonneg w hwS
        · rw [show E' w = G.chipFire E indS w from rfl, G.chipFire_apply]
          have h0 : indS w = 0 := by simp [indS, hwS]
          have hsum0 : 0 ≤ ∑ j ∈ G.neighborFinset w, indS j :=
            Finset.sum_nonneg fun j _ ↦ by dsimp [indS]; split_ifs <;> omega
          rw [h0, mul_zero, sub_zero]
          linarith [hE w hw]
      have hdrop : pot E' ≤ pot E - (S.card : ℤ) := by
        have hdiff : pot E - pot E' = (G.lapMatrix ℤ *ᵥ indS) ⬝ᵥ h := by
          dsimp [pot, E']
          simp only [G.chipFire_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, dotProduct]
          ring
        have hsymm : (G.lapMatrix ℤ *ᵥ indS) ⬝ᵥ h = ∑ w ∈ S, (G.lapMatrix ℤ *ᵥ h) w := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            (G.isSymm_lapMatrix ℤ).eq, dotProduct_comm, dotProduct]
          simp [indS]
        have hS_ge : (S.card : ℤ) ≤ ∑ w ∈ S, (G.lapMatrix ℤ *ᵥ h) w := by
          rw [hLh, ← Nat.smul_one_eq_cast, ← Finset.sum_const]
          refine Finset.sum_le_sum fun w hwS ↦ hr₀_step w fun heq ↦ hqS (heq ▸ hwS)
        linarith
      have hScard_pos : 0 < S.card := hS_ne.card_pos
      have hlt' : pot E' < (m : ℤ) := by push_cast at hlt; omega
      obtain ⟨D', hD'_red, hE'_eq⟩ := ih E' hlt' hE'_nonneg
      exact ⟨D', hD'_red, ((G.divisorEquiv_iff E E').mpr ⟨indS, rfl⟩).trans hE'_eq⟩

/-- Every divisor on a connected graph is linearly equivalent to a unique `q`-reduced divisor. -/
theorem Connected.existsUnique_isQReduced_divisorEquiv {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (q : V) (D : V → ℤ) :
    ∃! D' : V → ℤ, G.IsQReduced q D' ∧ G.DivisorEquiv D D' := by
  obtain ⟨D', hred, heq⟩ := hG.exists_isQReduced_divisorEquiv q D
  exact ⟨D', ⟨hred, heq⟩, fun D'' ⟨hred'', heq''⟩ ↦
    eq_of_isQReduced_of_divisorEquiv hred'' hred (heq''.symm.trans heq)⟩

/-- Every class in `G.criticalGroup` on a connected graph is represented by a unique
`q`-reduced degree-zero divisor. -/
theorem Connected.existsUnique_isQReduced_of_criticalGroup {G : SimpleGraph V}
    [DecidableRel
      G.Adj] (hG : G.Connected) (q : V) (x : (PaperLib.Combinatorics.ChipFiring.criticalGroup G)) :
    ∃! D : degZeroDivisors V, G.IsQReduced q D.val ∧ hG.toCriticalGroup D = x := by
  obtain ⟨D₀, rfl⟩ := hG.toCriticalGroup_surjective x
  obtain ⟨D', hred, heq⟩ := hG.exists_isQReduced_divisorEquiv q D₀.val
  have hdeg : divisorDeg D' = 0 := heq.divisorDeg_eq.symm.trans D₀.property
  refine ⟨⟨D', hdeg⟩, ⟨hred, (hG.toCriticalGroup_eq_iff ⟨D', hdeg⟩ D₀).mpr heq.symm⟩, ?_⟩
  rintro D'' ⟨hred'', hcls⟩
  apply Subtype.ext
  exact eq_of_isQReduced_of_divisorEquiv hred'' hred
    ((hG.toCriticalGroup_eq_iff D'' ⟨D', hdeg⟩).mp
      (hcls.trans ((hG.toCriticalGroup_eq_iff ⟨D', hdeg⟩ D₀).mpr heq.symm).symm))

end QReduced

/-! ### 5. Concrete Non-Degenerate and Sharpness Witnesses -/

section Witnesses

/-- The critical group of the triangle `K₃ = (⊤ : SimpleGraph (Fin 3))` has order `3`. -/
theorem natCard_criticalGroup_top_fin_three :
    Nat.card (PaperLib.Combinatorics.ChipFiring.criticalGroup (⊤ : SimpleGraph (Fin 3))) = 3 := by
  have hconn : (⊤ : SimpleGraph (Fin 3)).Connected := connected_top
  rw [hconn.natCard_criticalGroup_eq_spanningTreeCount, spanningTreeCount_top_fin_three]

/-- On `K₃`, the degree-zero difference divisor `Pi.single 1 1 - Pi.single 0 1` is `0`-reduced. -/
theorem isQReduced_single_sub_single_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsQReduced 0 (Pi.single (1 : Fin 3) 1 - Pi.single 0 1) := by
  let D : Fin 3 → ℤ := Pi.single (1 : Fin 3) 1 - Pi.single 0 1
  change (⊤ : SimpleGraph (Fin 3)).IsQReduced 0 D
  rw [isQReduced_iff]
  refine ⟨fun v hv ↦ ?_, fun S hSne h0S ↦ ?_⟩
  · fin_cases v
    · exact absurd rfl hv
    · decide
    · decide
  · by_cases h2 : (2 : Fin 3) ∈ S
    · refine ⟨2, h2, ?_⟩
      rw [(⊤ : SimpleGraph (Fin 3)).chipFire_apply]
      have hdeg : (⊤ : SimpleGraph (Fin 3)).degree 2 = 2 := by decide
      have h0 : (0 : Fin 3) ∉ S := h0S
      have hsum : ∑ j ∈ (⊤ : SimpleGraph (Fin 3)).neighborFinset 2,
          (if j ∈ S then (1 : ℤ) else 0) ≤ 1 := by
        have hnb : (⊤ : SimpleGraph (Fin 3)).neighborFinset 2 = {0, 1} := by decide
        rw [hnb, Finset.sum_pair (by decide)]
        simp only [h0, ↓reduceIte, zero_add]
        split_ifs <;> omega
      have hval : D 2 = 0 := by decide
      simp only [hval, hdeg, h2, ↓reduceIte]
      omega
    · have h1 : (1 : Fin 3) ∈ S := by
        obtain ⟨v, hv⟩ := hSne
        fin_cases v
        · exact absurd hv h0S
        · exact hv
        · exact absurd hv h2
      refine ⟨1, h1, ?_⟩
      rw [(⊤ : SimpleGraph (Fin 3)).chipFire_apply]
      have hdeg : (⊤ : SimpleGraph (Fin 3)).degree 1 = 2 := by decide
      have hsum : ∑ j ∈ (⊤ : SimpleGraph (Fin 3)).neighborFinset 1,
          (if j ∈ S then (1 : ℤ) else 0) = 0 := by
        have hnb : (⊤ : SimpleGraph (Fin 3)).neighborFinset 1 = {0, 2} := by decide
        rw [hnb, Finset.sum_pair (by decide)]
        simp [h0S, h2]
      have hval : D 1 = 1 := by decide
      simp only [hval, hdeg, h1, ↓reduceIte, hsum]
      omega

/-- Sharpness of connectedness for `q`-reduced existence: on the disconnected edgeless graph
`(⊥ : SimpleGraph (Fin 2))`, no divisor is `0`-reduced. -/
theorem not_exists_isQReduced_bot_fin_two :
    ¬ ∃ D : Fin 2 → ℤ, (⊥ : SimpleGraph (Fin 2)).IsQReduced 0 D := by
  rintro ⟨D, hD⟩
  have hconn := hD.connected
  obtain ⟨p⟩ := hconn.preconnected (0 : Fin 2) 1
  cases p with
  | cons hadj _ => exact hadj

end Witnesses

end SimpleGraph
