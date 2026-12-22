module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Fin.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Canonical Euclidean Regular Polygon and Commutator Quotient

Shared canonical carrier for closed orientable surfaces of genus $g \ge 1$ obtained from the
regular Euclidean $4g$-gon by identifying opposite commutator sides $a_j, b_j, a_j^{-1}, b_j^{-1}$.
This tiny interface module bridges combinatorial polygonal classification and hyperbolic
Poincaré-polygon uniformization.

## Main declarations

- `TopologicalSpace.commPair`: fixed-point-free involution pairing sides $4q+0 \leftrightarrow 4q+2$
  and $4q+1 \leftrightarrow 4q+3$ on `Fin (4 * g)`.
- `TopologicalSpace.regularPolyVertex`, `TopologicalSpace.regularPolyParam`,
  `TopologicalSpace.regularPolygon`: vertices, boundary side parametrizations, and convex hull of
  the unit regular $n$-gon in `ℂ`.
- `TopologicalSpace.commPolygonSetoid`, `TopologicalSpace.CommPolygonQuotient`: quotient surface
  obtained from the regular $4g$-gon by the standard commutator side pairing.
-/

@[expose] public section

noncomputable section

open Complex Real Set unitInterval

namespace TopologicalSpace

section CommPair

/-- Auxiliary index map on `Fin (4 * g)` pairing `4q + 0 ↔ 4q + 2` and `4q + 1 ↔ 4q + 3`. -/
def commPairFun (g : ℕ) (i : Fin (4 * g)) : Fin (4 * g) :=
  if h : i.val % 4 < 2 then
    ⟨i.val + 2, by omega⟩
  else
    ⟨i.val - 2, by omega⟩

theorem commPairFun_val (g : ℕ) (i : Fin (4 * g)) :
    (commPairFun g i).val = if i.val % 4 < 2 then i.val + 2 else i.val - 2 := by
  unfold commPairFun
  split_ifs <;> rfl

theorem commPairFun_involutive (g : ℕ) : Function.Involutive (commPairFun g) := by
  intro ⟨k, hk⟩
  apply Fin.ext
  rw [commPairFun_val, commPairFun_val]
  split_ifs <;> omega

/-- The standard commutator side-pairing involution on `Fin (4 * g)`:
`4q + 0 ↔ 4q + 2` and `4q + 1 ↔ 4q + 3`. -/
def commPair (g : ℕ) : Equiv.Perm (Fin (4 * g)) :=
  (commPairFun_involutive g).toPerm (commPairFun g)

@[simp]
theorem commPair_apply (g : ℕ) (i : Fin (4 * g)) :
    commPair g i = commPairFun g i := rfl

theorem commPair_commPair (g : ℕ) (i : Fin (4 * g)) :
    commPair g (commPair g i) = i :=
  commPairFun_involutive g i

@[simp]
theorem commPair_symm (g : ℕ) : (commPair g).symm = commPair g :=
  Equiv.ext fun i ↦ (commPair g).symm_apply_eq.mpr (commPair_commPair g i).symm

theorem commPair_val (g : ℕ) (i : Fin (4 * g)) :
    (commPair g i).val = if i.val % 4 < 2 then i.val + 2 else i.val - 2 :=
  commPairFun_val g i

theorem commPair_ne_self (g : ℕ) (i : Fin (4 * g)) : commPair g i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [commPair_val] at hv
  split_ifs at hv <;> omega

/-- The vertex-cycle step `j ↦ commPair g j + 1` on `Fin (4 * g)`. -/
def commNext (g : ℕ) [NeZero g] (j : Fin (4 * g)) : Fin (4 * g) :=
  commPair g j + 1

theorem commNext_val {g : ℕ} [NeZero g] (j : Fin (4 * g)) :
    (commNext g j).val =
      if j.val % 4 = 0 then j.val + 3
      else if j.val % 4 = 1 then (j.val + 3) % (4 * g)
      else j.val - 1 := by
  have hg : 0 < g := NeZero.pos g
  have h1 : (1 : Fin (4 * g)).val = 1 := Nat.mod_eq_of_lt (by omega : (1 : ℕ) < 4 * g)
  have hadd : (commNext g j).val = ((commPair g j).val + 1) % (4 * g) := by
    change ((commPair g j).val + (1 : Fin (4 * g)).val) % (4 * g) = _
    rw [h1]
  rw [hadd, commPair_val]
  by_cases h0 : j.val % 4 = 0
  · simp only [h0, Nat.ofNat_pos, ↓reduceIte]
    rw [show j.val + 2 + 1 = j.val + 3 by omega, Nat.mod_eq_of_lt (by omega)]
  · by_cases h1' : j.val % 4 = 1
    · simp [h1']
    · have hge : ¬ j.val % 4 < 2 := by omega
      simp only [hge, h0, h1', ↓reduceIte]
      have : j.val - 2 + 1 = j.val - 1 := by omega
      rw [this, Nat.mod_eq_of_lt (by omega)]

end CommPair

section RegularPolygon

/-- The `k`-th vertex `exp (2πi k / n)` of the regular `n`-gon in `ℂ`. -/
def regularPolyVertex (n : ℕ) (k : Fin n) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.val : ℝ) / n)

@[simp]
theorem norm_regularPolyVertex (n : ℕ) (k : Fin n) :
    ‖regularPolyVertex n k‖ = 1 := by
  unfold regularPolyVertex
  have h : (2 * Real.pi * Complex.I * (k.val : ℝ) / (n : ℂ)) =
      ((2 * Real.pi * (k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- The closed regular `n`-gon in `ℂ`, defined as the convex hull of its `n` vertices. -/
def regularPolygon (n : ℕ) : Set ℂ :=
  convexHull ℝ (Set.range (regularPolyVertex n))

theorem regularPolyVertex_mem_regularPolygon (n : ℕ) (k : Fin n) :
    regularPolyVertex n k ∈ regularPolygon n :=
  subset_convexHull ℝ _ ⟨k, rfl⟩

/-- Linear parametrization of side `i` (from vertex `i` to vertex `i + 1`) of the
regular `n`-gon. -/
def regularPolyParam (n : ℕ) [NeZero n] (i : Fin n) (t : I) : ℂ :=
  (1 - (t : ℝ)) • regularPolyVertex n i + (t : ℝ) • regularPolyVertex n (i + 1)

@[simp]
theorem regularPolyParam_zero (n : ℕ) [NeZero n] (i : Fin n) :
    regularPolyParam n i 0 = regularPolyVertex n i := by
  simp [regularPolyParam]

@[simp]
theorem regularPolyParam_one (n : ℕ) [NeZero n] (i : Fin n) :
    regularPolyParam n i 1 = regularPolyVertex n (i + 1) := by
  simp [regularPolyParam]

theorem regularPolyParam_mem_regularPolygon (n : ℕ) [NeZero n] (i : Fin n) (t : I) :
    regularPolyParam n i t ∈ regularPolygon n := by
  have hconv : Convex ℝ (regularPolygon n) := convex_convexHull ℝ _
  exact hconv (regularPolyVertex_mem_regularPolygon n i)
    (regularPolyVertex_mem_regularPolygon n (i + 1))
    (sub_nonneg.mpr t.property.2) t.property.1 (sub_add_cancel 1 (t : ℝ))

theorem continuous_regularPolyParam (n : ℕ) [NeZero n] (i : Fin n) :
    Continuous (regularPolyParam n i) := by
  unfold regularPolyParam
  fun_prop

theorem isCompact_regularPolygon (n : ℕ) : IsCompact (regularPolygon n) :=
  (Set.finite_range (regularPolyVertex n)).isCompact_convexHull ℝ

/-- Elementary side-pairing step on `regularPolygon (4 * g)` identifying side `i` at `t` with
side `commPair g i` at `1 - t` (reversing boundary orientation). -/
def commPolygonRel (g : ℕ) [NeZero g] (x y : regularPolygon (4 * g)) : Prop :=
  ∃ (i : Fin (4 * g)) (t : I),
    x.val = regularPolyParam (4 * g) i t ∧
    y.val = regularPolyParam (4 * g) (commPair g i) (unitInterval.symm t)

/-- The commutator side-pairing equivalence relation on the regular `4g`-gon. -/
def commPolygonSetoid (g : ℕ) [NeZero g] : Setoid (regularPolygon (4 * g)) :=
  Relation.EqvGen.setoid (commPolygonRel g)

/-- The canonical topological quotient surface obtained from the regular Euclidean `4g`-gon by
identifying opposite commutator sides. -/
def CommPolygonQuotient (g : ℕ) [NeZero g] : Type :=
  Quotient (commPolygonSetoid g)

instance instTopologicalSpaceCommPolygonQuotient (g : ℕ) [NeZero g] :
    TopologicalSpace (CommPolygonQuotient g) :=
  instTopologicalSpaceQuotient

end RegularPolygon

end TopologicalSpace
