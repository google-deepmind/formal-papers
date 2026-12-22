module

public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Combinatorics.Quiver.ConnectedComponent
public import Mathlib.Combinatorics.Quiver.Covering
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.RepresentationTheory.Quiver.OneLoop.Basic
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Grading

/-!
# Auxiliary Quivers, Opposite Path Algebras, Ideal Unwrapping, and Cyclic McKay Quivers

For a quiver `Q` and `d : ℕ`, the `d`-th auxiliary quiver `Q^{(d)} = Q ⊗ P_d` unfolds paths of
length at most `d` into an acyclic leveled quiver on `Fin (d + 1) × Q` with arrows
`x^{(k+1)} : (k, s) ⟶ (k + 1, t)`. This module develops auxiliary quivers, opposite path algebras
without involutive reversal, the nilpotent shift operator `τ`, unwrapping of paths, elements, and
two-sided ideals, combinatorial quiver degrees, and cyclic McKay quivers.

## Main declarations

* `TauCeti.PathQuiver`, `TauCeti.PathQuiver.step`, `TauCeti.card_pathQuiver`,
  `TauCeti.card_pathQuiver_arrows`: the length-`d` path quiver `P_d`.
* `TauCeti.AuxiliaryQuiver`, `TauCeti.auxVertex`, `TauCeti.auxArrow`,
  `TauCeti.card_auxiliaryQuiver`, `TauCeti.card_auxiliaryQuiver_arrows`,
  `TauCeti.AuxiliaryQuiver.level_target_eq`, `TauCeti.AuxiliaryQuiver.liftPath`,
  `TauCeti.AuxiliaryQuiver.liftTotalPath`: `Q^{(d)}` and path lifting.
* `TauCeti.Quiver.TotalPath.toOp`, `TauCeti.Quiver.TotalPath.ofOp`,
  `TauCeti.PathAlgebra.opAlgEquiv`: `pathAlgebra k Qᵒᵖ ≃ₐ[k] (pathAlgebra k Q)ᵐᵒᵖ`.
* `TauCeti.PathAlgebra.shiftEndo`, `TauCeti.PathAlgebra.shiftEndoPow`,
  `TauCeti.PathAlgebra.shiftEndoPow_succ_eq_zero`, `TauCeti.PathAlgebra.shiftEndo_mem_grade`:
  the nilpotent non-unital shift endomorphism `τ` on `kQ^{(d)}`.
* `TauCeti.PathAlgebra.unwrapPath`, `TauCeti.PathAlgebra.unwrapElement`,
  `TauCeti.PathAlgebra.unwrapElement_mul_of_mem_grade`, `TauCeti.PathAlgebra.unwrapIdeal`,
  `TauCeti.PathAlgebra.unwrapIdeal_eq_span_of_eq_span`,
  `TauCeti.PathAlgebra.unwrapIdeal_eq_span_of_mem_grade_le`,
  `TauCeti.PathAlgebra.unwrapIdeal_eq_span_of_mem_grade_eq`,
  `TauCeti.PathAlgebra.unwrapIdeal_succ_eq_span_of_lower_deg_gen`: ideal unwrapping and criteria.
* `Quiver.inDegree`, `Quiver.outDegree`, `Quiver.IsBalanced`, `Quiver.IsRegular`,
  `Quiver.HasNoIsolatedVertex`, `TauCeti.CyclicMcKayQuiver`, `TauCeti.isRegular_cyclicMcKayQuiver`,
  `TauCeti.isBalanced_cyclicMcKayQuiver`, `TauCeti.isStronglyConnected_cyclicMcKayQuiver_iff`:
  quiver degree invariants and cyclic McKay quivers.

## References

* José Luis Cisneros-Molina, Meral Tosun, *McKay quivers of small finite subgroups of
  $GL(2,\mathbb{C})$*, arXiv:2507.23171 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v w

/-! ### Path quivers and auxiliary quivers -/

namespace TauCeti

open _root_.Quiver

/-- The linearly oriented path quiver `P_d` of length `d` on `Fin (d + 1)`, with a unique arrow
`i ⟶ j` whenever `i.val + 1 = j.val`. -/
@[ext]
structure PathQuiver (d : ℕ) : Type where
  /-- The underlying vertex index in `Fin (d + 1)`. -/
  toFin : Fin (d + 1)
  deriving DecidableEq

namespace PathQuiver

/-- Equivalence between vertices of `PathQuiver d` and `Fin (d + 1)`. -/
@[expose, simps] def equivFin (d : ℕ) : PathQuiver d ≃ Fin (d + 1) :=
  ⟨toFin, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance (d : ℕ) : Fintype (PathQuiver d) := Fintype.ofEquiv (Fin (d + 1)) (equivFin d).symm
instance (d : ℕ) : Quiver.{0} (PathQuiver d) where
  Hom i j := PLift (i.toFin.val + 1 = j.toFin.val)
instance {d : ℕ} (i j : PathQuiver d) : Subsingleton (i ⟶ j) :=
  inferInstanceAs (Subsingleton (PLift (i.toFin.val + 1 = j.toFin.val)))
instance {d : ℕ} (i j : PathQuiver d) : DecidableEq (i ⟶ j) :=
  inferInstanceAs (DecidableEq (PLift (i.toFin.val + 1 = j.toFin.val)))
instance {d : ℕ} (i j : PathQuiver d) : Fintype (i ⟶ j) :=
  inferInstanceAs (Fintype (PLift (i.toFin.val + 1 = j.toFin.val)))

/-- The unique step arrow `k ⟶ k + 1` in `PathQuiver d` for `k : Fin d`. -/
@[expose] def step {d : ℕ} (k : Fin d) : mk k.castSucc ⟶ mk k.succ := ⟨by simp⟩
theorem step_def {d : ℕ} (k : Fin d) : step k = (⟨by simp⟩ : mk k.castSucc ⟶ mk k.succ) := (rfl)

/-- The arrows of `PathQuiver d` are in bijection with `Fin d`. -/
def arrowEquivFin (d : ℕ) : (Σ i j : PathQuiver d, i ⟶ j) ≃ Fin d where
  toFun e := ⟨e.1.toFin.val, by have h := e.2.2.down; omega⟩
  invFun k := ⟨mk k.castSucc, mk k.succ, step k⟩
  left_inv := by rintro ⟨⟨⟨i, hi⟩⟩, ⟨⟨j, hj⟩⟩, ⟨h⟩⟩; dsimp only at h; subst h; rfl
  right_inv _ := rfl

end PathQuiver

/-- `PathQuiver d` has `d + 1` vertices. -/
@[simp, grind =] theorem card_pathQuiver (d : ℕ) : Fintype.card (PathQuiver d) = d + 1 := by
  rw [Fintype.card_congr (PathQuiver.equivFin d), Fintype.card_fin]

/-- `PathQuiver d` has `d` arrows. -/
@[grind =] theorem card_pathQuiver_arrows (d : ℕ) :
    Fintype.card (Σ i j : PathQuiver d, i ⟶ j) = d := by
  rw [Fintype.card_congr (PathQuiver.arrowEquivFin d), Fintype.card_fin]

/-- The `d`-th auxiliary quiver `Q^{(d)} = Q ⊗ P_d`: vertices are `(i, v) ∈ Fin (d + 1) × Q` and
arrows `(i, s) ⟶ (j, t)` are pairs of a step `i + 1 = j` and an arrow `s ⟶ t` in `Q`. -/
@[ext]
structure AuxiliaryQuiver (Q : Type u) (d : ℕ) : Type u where
  /-- The level `0 ≤ i ≤ d` along `P_d`. -/
  level : Fin (d + 1)
  /-- The underlying vertex in `Q`. -/
  vertex : Q

/-- Constructor for the vertex `v_{i, v}` of `AuxiliaryQuiver Q d`. -/
@[expose] def auxVertex {Q : Type u} {d : ℕ} (i : Fin (d + 1)) (v : Q) : AuxiliaryQuiver Q d :=
  ⟨i, v⟩

theorem auxVertex_def {Q : Type u} {d : ℕ} (i : Fin (d + 1)) (v : Q) :
    auxVertex i v = AuxiliaryQuiver.mk i v := (rfl)
@[simp, grind =] theorem auxVertex_level {Q : Type u} {d : ℕ} (i : Fin (d + 1)) (v : Q) :
    (auxVertex i v).level = i := (rfl)
@[simp, grind =] theorem auxVertex_vertex {Q : Type u} {d : ℕ} (i : Fin (d + 1)) (v : Q) :
    (auxVertex i v).vertex = v := (rfl)

namespace AuxiliaryQuiver

/-- Equivalence between vertices of `AuxiliaryQuiver Q d` and `Fin (d + 1) × Q`. -/
@[expose, simps] def equivProd (Q : Type u) (d : ℕ) : AuxiliaryQuiver Q d ≃ Fin (d + 1) × Q :=
  ⟨fun u ↦ (u.level, u.vertex), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance {Q : Type u} {d : ℕ} [DecidableEq Q] : DecidableEq (AuxiliaryQuiver Q d) :=
  (equivProd Q d).decidableEq
instance {Q : Type u} {d : ℕ} [Fintype Q] : Fintype (AuxiliaryQuiver Q d) :=
  Fintype.ofEquiv (Fin (d + 1) × Q) (equivProd Q d).symm
instance {Q : Type u} {d : ℕ} [Finite Q] : Finite (AuxiliaryQuiver Q d) :=
  Finite.of_equiv (Fin (d + 1) × Q) (equivProd Q d).symm
instance {Q : Type u} [Quiver.{v} Q] {d : ℕ} : Quiver.{v} (AuxiliaryQuiver Q d) where
  Hom u v := (PathQuiver.mk u.level ⟶ PathQuiver.mk v.level) × (u.vertex ⟶ v.vertex)
instance {Q : Type u} [Quiver.{v} Q] {d : ℕ} (u v : AuxiliaryQuiver Q d)
    [DecidableEq (u.vertex ⟶ v.vertex)] : DecidableEq (u ⟶ v) :=
  inferInstanceAs
    (DecidableEq ((PathQuiver.mk u.level ⟶ PathQuiver.mk v.level) × (u.vertex ⟶ v.vertex)))
instance {Q : Type u} [Quiver.{v} Q] {d : ℕ} (u v : AuxiliaryQuiver Q d)
    [Fintype (u.vertex ⟶ v.vertex)] : Fintype (u ⟶ v) :=
  inferInstanceAs
    (Fintype ((PathQuiver.mk u.level ⟶ PathQuiver.mk v.level) × (u.vertex ⟶ v.vertex)))
instance {Q : Type u} [Quiver.{v} Q] {d : ℕ} (u v : AuxiliaryQuiver Q d)
    [Finite (u.vertex ⟶ v.vertex)] : Finite (u ⟶ v) :=
  inferInstanceAs
    (Finite ((PathQuiver.mk u.level ⟶ PathQuiver.mk v.level) × (u.vertex ⟶ v.vertex)))

/-- Total arrows of `AuxiliaryQuiver Q d` are in bijection with `Fin d × (Σ s t : Q, s ⟶ t)`. -/
def arrowEquiv (Q : Type u) [Quiver.{v} Q] (d : ℕ) :
    (Σ u v : AuxiliaryQuiver Q d, u ⟶ v) ≃ Fin d × (Σ s t : Q, s ⟶ t) where
  toFun e := (⟨e.1.level.val, by have h := e.2.2.1.down; dsimp only at h; omega⟩,
    ⟨e.1.vertex, e.2.1.vertex, e.2.2.2⟩)
  invFun p :=
    ⟨auxVertex p.1.castSucc p.2.1, auxVertex p.1.succ p.2.2.1, (PathQuiver.step p.1, p.2.2.2)⟩
  left_inv := by rintro ⟨⟨⟨i, hi⟩, s⟩, ⟨⟨j, hj⟩, t⟩, ⟨h⟩, a⟩; dsimp only at h; subst h; rfl
  right_inv _ := rfl

variable {Q : Type u} [Quiver.{v} Q] {d : ℕ}

/-- Every directed path in `AuxiliaryQuiver Q d` increases the level by its length. -/
theorem level_target_eq {u v : AuxiliaryQuiver Q d} (p : Path u v) :
    v.level.val = u.level.val + p.length := by
  induction p with
  | nil => simp
  | cons _ e ih => have h := e.1.down; dsimp only at h; simp only [Path.length_cons]; omega

/-- Every directed path in `AuxiliaryQuiver Q d` has length at most `d`. -/
theorem length_le {u v : AuxiliaryQuiver Q d} (p : Path u v) : p.length ≤ d := by
  have := level_target_eq p; have := v.level.isLt; omega

/-- Lift a path `p : Path s t` in `Q` starting at level `i` into `AuxiliaryQuiver Q d`. -/
@[expose] def liftPath (d i : ℕ) :
    ∀ {s t : Q} (p : Path s t) (_ : i + p.length ≤ d),
      Path (auxVertex (d := d) ⟨i, by omega⟩ s) (auxVertex (d := d) ⟨i + p.length, by omega⟩ t)
  | _, _, .nil, _ => .nil
  | _, _, .cons p e, h =>
    (liftPath d i p (by simp only [Path.length_cons] at h; omega)).cons
      (⟨by simp [Path.length_cons, Nat.add_assoc]⟩, e)

@[simp, grind =] theorem length_liftPath (d i : ℕ) {s t : Q} (p : Path s t)
    (h : i + p.length ≤ d) : (liftPath d i p h).length = p.length := by
  induction p <;> simp [liftPath, *]

/-- Lift an indexed path `x : Quiver.TotalPath Q` starting at level `i` into `Q^{(d)}`. -/
@[expose] def liftTotalPath (d i : ℕ) (x : TauCeti.Quiver.TotalPath Q) (h : i + x.2.2.length ≤ d) :
    TauCeti.Quiver.TotalPath (AuxiliaryQuiver Q d) :=
  ⟨auxVertex ⟨i, by omega⟩ x.1, auxVertex ⟨i + x.2.2.length, by omega⟩ x.2.1, liftPath d i x.2.2 h⟩

theorem liftTotalPath_def (d i : ℕ) (x : TauCeti.Quiver.TotalPath Q) (h : i + x.2.2.length ≤ d) :
    liftTotalPath d i x h =
      ⟨auxVertex ⟨i, by omega⟩ x.1, auxVertex ⟨i + x.2.2.length, by omega⟩ x.2.1,
        liftPath d i x.2.2 h⟩ := (rfl)

/-- Shift a path in `AuxiliaryQuiver Q d` up by one level when its target level is `< d`. -/
@[expose] def shiftPath {u v : AuxiliaryQuiver Q d} :
    ∀ (p : Path u v) (_ : v.level.val < d),
      Path (auxVertex (d := d) ⟨u.level.val + 1, by have := level_target_eq p; omega⟩ u.vertex)
        (auxVertex (d := d) ⟨v.level.val + 1, by omega⟩ v.vertex)
  | .nil, _ => .nil
  | @Path.cons _ _ _ b c p e, hv =>
    have he : b.level.val + 1 = c.level.val := e.1.down
    (shiftPath p (by omega)).cons (⟨by simp [auxVertex, he]⟩, e.2)

@[simp, grind =] theorem length_shiftPath {u v : AuxiliaryQuiver Q d} (p : Path u v)
    (hv : v.level.val < d) : (shiftPath p hv).length = p.length := by
  induction p <;> simp [shiftPath, *]

private theorem shiftPath_comp {a b c : AuxiliaryQuiver Q d} (q : Path c a) (p : Path a b)
    (hb : b.level.val < d) :
    shiftPath (q.comp p) hb =
      (shiftPath q (by have := level_target_eq p; omega)).comp (shiftPath p hb) := by
  induction p <;> simp [Path.comp_cons, shiftPath, *]

/-- Shift an indexed path in `AuxiliaryQuiver Q d` up by one level, or `none` at level `d`. -/
def shiftTotalPath (d : ℕ) (x : TauCeti.Quiver.TotalPath (AuxiliaryQuiver Q d)) :
    Option (TauCeti.Quiver.TotalPath (AuxiliaryQuiver Q d)) :=
  if h : x.2.1.level.val < d then
    some ⟨auxVertex ⟨x.1.level.val + 1, by have := level_target_eq x.2.2; omega⟩ x.1.vertex,
      auxVertex ⟨x.2.1.level.val + 1, by omega⟩ x.2.1.vertex, shiftPath x.2.2 h⟩
  else none

theorem shiftTotalPath_of_lt {x : TauCeti.Quiver.TotalPath (AuxiliaryQuiver Q d)}
    (h : x.2.1.level.val < d) :
    shiftTotalPath d x =
      some ⟨auxVertex ⟨x.1.level.val + 1, by have := level_target_eq x.2.2; omega⟩ x.1.vertex,
        auxVertex ⟨x.2.1.level.val + 1, by omega⟩ x.2.1.vertex, shiftPath x.2.2 h⟩ :=
  dite_eq_left h

theorem shiftTotalPath_of_ge {x : TauCeti.Quiver.TotalPath (AuxiliaryQuiver Q d)}
    (h : d ≤ x.2.1.level.val) : shiftTotalPath d x = none := dite_eq_right (by omega)

end AuxiliaryQuiver

/-- The lifted arrow `a^{(k+1)} : (k, s) ⟶ (k + 1, t)` in `AuxiliaryQuiver Q d`. -/
@[expose] def auxArrow {Q : Type u} [Quiver.{v} Q] {d : ℕ} (k : Fin d) {s t : Q} (a : s ⟶ t) :
    auxVertex (d := d) k.castSucc s ⟶ auxVertex (d := d) k.succ t := (PathQuiver.step k, a)

theorem auxArrow_def {Q : Type u} [Quiver.{v} Q] {d : ℕ} (k : Fin d) {s t : Q} (a : s ⟶ t) :
    auxArrow (d := d) k a = (PathQuiver.step k, a) := (rfl)

/-- `AuxiliaryQuiver Q d` has `(d + 1) * Fintype.card Q` vertices. -/
@[simp, grind =] theorem card_auxiliaryQuiver (Q : Type u) [Fintype Q] (d : ℕ) :
    Fintype.card (AuxiliaryQuiver Q d) = (d + 1) * Fintype.card Q := by
  rw [Fintype.card_congr (AuxiliaryQuiver.equivProd Q d), Fintype.card_prod, Fintype.card_fin]

/-- `AuxiliaryQuiver Q d` has `d * Fintype.card (Σ s t : Q, s ⟶ t)` arrows. -/
@[simp, grind =] theorem card_auxiliaryQuiver_arrows (Q : Type u) [Quiver.{v} Q] (d : ℕ)
    [Fintype (Σ u v : AuxiliaryQuiver Q d, u ⟶ v)] [Fintype (Σ s t : Q, s ⟶ t)] :
    Fintype.card (Σ u v : AuxiliaryQuiver Q d, u ⟶ v) = d * Fintype.card (Σ s t : Q, s ⟶ t) := by
  rw [Fintype.card_congr (AuxiliaryQuiver.arrowEquiv Q d), Fintype.card_prod, Fintype.card_fin]

/-! ### Opposite path algebras without involutive reversal -/

/-- The opposite of a finite type is finite. -/
instance instFiniteOpposite (Q : Type u) [Finite Q] : Finite Qᵒᵖ :=
  Finite.of_equiv Q Opposite.equivToOpposite

namespace Quiver

section OppositePath

variable {Q : Type u} [Quiver.{v} Q]

/-- Reverse a path in `Q` into a path in `Qᵒᵖ`. -/
def Path.toOpPath {a b : Q} : Path a b → Path (Opposite.op b) (Opposite.op a)
  | .nil => .nil
  | .cons p e => e.op.toPath.comp (Path.toOpPath p)

/-- Reverse a path in `Qᵒᵖ` back into a path in `Q`. -/
def Path.ofOpPath {a b : Qᵒᵖ} : Path a b → Path (Opposite.unop b) (Opposite.unop a)
  | .nil => .nil
  | .cons p e => e.unop.toPath.comp (Path.ofOpPath p)

@[simp, grind =] theorem Path.toOpPath_nil (a : Q) :
    Path.toOpPath (Path.nil : Path a a) = Path.nil := (rfl)
@[simp, grind =] theorem Path.ofOpPath_nil (a : Qᵒᵖ) :
    Path.ofOpPath (Path.nil : Path a a) = Path.nil := (rfl)
@[simp, grind =] theorem Path.toOpPath_toPath {a b : Q} (e : a ⟶ b) :
    Path.toOpPath e.toPath = e.op.toPath := (rfl)
@[simp, grind =] theorem Path.ofOpPath_toPath {a b : Qᵒᵖ} (e : a ⟶ b) :
    Path.ofOpPath e.toPath = e.unop.toPath := (rfl)
@[simp, grind =] theorem Path.toOpPath_comp {a b c : Q} (p : Path a b) (q : Path b c) :
    Path.toOpPath (p.comp q) = (Path.toOpPath q).comp (Path.toOpPath p) := by
  induction q <;> simp [Path.toOpPath, Path.comp_assoc, *]
@[simp, grind =] theorem Path.ofOpPath_comp {a b c : Qᵒᵖ} (p : Path a b) (q : Path b c) :
    Path.ofOpPath (p.comp q) = (Path.ofOpPath q).comp (Path.ofOpPath p) := by
  induction q <;> simp [Path.ofOpPath, Path.comp_assoc, *]
@[simp, grind =] theorem Path.ofOpPath_toOpPath {a b : Q} (p : Path a b) :
    Path.ofOpPath (Path.toOpPath p) = p := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [Path.toOpPath, ih]; rfl
@[simp, grind =] theorem Path.toOpPath_ofOpPath {a b : Qᵒᵖ} (p : Path a b) :
    Path.toOpPath (Path.ofOpPath p) = p := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [Path.ofOpPath, ih]; rfl
@[simp, grind =] theorem Path.length_toOpPath {a b : Q} (p : Path a b) :
    (Path.toOpPath p).length = p.length := by induction p <;> simp [Path.toOpPath, Nat.add_comm, *]
@[simp, grind =] theorem Path.length_ofOpPath {a b : Qᵒᵖ} (p : Path a b) :
    (Path.ofOpPath p).length = p.length := by induction p <;> simp [Path.ofOpPath, Nat.add_comm, *]

/-- Send an indexed path of `Q` to the reversed indexed path of `Qᵒᵖ`. -/
def TotalPath.toOp (x : TotalPath Q) : TotalPath Qᵒᵖ :=
  ⟨Opposite.op x.2.1, Opposite.op x.1, Path.toOpPath x.2.2⟩
/-- Send an indexed path of `Qᵒᵖ` back to the reversed indexed path of `Q`. -/
def TotalPath.ofOp (x : TotalPath Qᵒᵖ) : TotalPath Q :=
  ⟨Opposite.unop x.2.1, Opposite.unop x.1, Path.ofOpPath x.2.2⟩

@[simp, grind =] theorem TotalPath.toOp_mk {a b : Q} (p : Path a b) :
    TotalPath.toOp ⟨a, b, p⟩ = ⟨Opposite.op b, Opposite.op a, Path.toOpPath p⟩ := (rfl)
@[simp, grind =] theorem TotalPath.ofOp_mk {a b : Qᵒᵖ} (p : Path a b) :
    TotalPath.ofOp ⟨a, b, p⟩ = ⟨Opposite.unop b, Opposite.unop a, Path.ofOpPath p⟩ := (rfl)
@[simp, grind =] theorem TotalPath.ofOp_toOp (x : TotalPath Q) : (TotalPath.toOp x).ofOp = x := by
  obtain ⟨a, b, p⟩ := x; simp
@[simp, grind =] theorem TotalPath.toOp_ofOp (x : TotalPath Qᵒᵖ) : (TotalPath.ofOp x).toOp = x := by
  obtain ⟨a, b, p⟩ := x; simp
@[simp, grind =] theorem TotalPath.length_toOp (x : TotalPath Q) :
    (TotalPath.toOp x).2.2.length = x.2.2.length := Path.length_toOpPath x.2.2
@[simp, grind =] theorem TotalPath.length_ofOp (x : TotalPath Qᵒᵖ) :
    (TotalPath.ofOp x).2.2.length = x.2.2.length := Path.length_ofOpPath x.2.2

end OppositePath

end Quiver

namespace PathAlgebra

section OppositeQuiver

open MulOpposite

variable (k : Type w) (Q : Type u) [CommSemiring k] [Quiver.{v} Q]

private theorem opAlgHomTo_hcomp {a b c : Qᵒᵖ} (p : Path a b) (q : Path c a) :
    op (ofPath (Quiver.TotalPath.ofOp ⟨a, b, p⟩) : pathAlgebra k Q) *
        op (ofPath (Quiver.TotalPath.ofOp ⟨c, a, q⟩) : pathAlgebra k Q) =
      op (ofPath (Quiver.TotalPath.ofOp ⟨c, b, q.comp p⟩) : pathAlgebra k Q) := by
  rw [← op_mul, Quiver.TotalPath.ofOp_mk, Quiver.TotalPath.ofOp_mk, ofPath_mul_ofPath_of_comp,
    Quiver.TotalPath.ofOp_mk, Quiver.Path.ofOpPath_comp]

private theorem opAlgHomTo_hzero {x y : Quiver.TotalPath Qᵒᵖ} (h : y.2.1 ≠ x.1) :
    op (ofPath x.ofOp : pathAlgebra k Q) * op (ofPath y.ofOp : pathAlgebra k Q) = 0 := by
  rw [← op_mul, ofPath_mul_ofPath_of_not_composable (fun hc ↦ h (Opposite.unop_injective hc.symm)),
    op_zero]

private theorem opAlgHomFrom_hcomp {a b c : Q} (p : Path a b) (q : Path c a) :
    op (ofPath (Quiver.TotalPath.toOp ⟨a, b, p⟩) : pathAlgebra k Qᵒᵖ) *
        op (ofPath (Quiver.TotalPath.toOp ⟨c, a, q⟩) : pathAlgebra k Qᵒᵖ) =
      op (ofPath (Quiver.TotalPath.toOp ⟨c, b, q.comp p⟩) : pathAlgebra k Qᵒᵖ) := by
  rw [← op_mul, Quiver.TotalPath.toOp_mk, Quiver.TotalPath.toOp_mk, ofPath_mul_ofPath_of_comp,
    Quiver.TotalPath.toOp_mk, Quiver.Path.toOpPath_comp]

private theorem opAlgHomFrom_hzero {x y : Quiver.TotalPath Q} (h : y.2.1 ≠ x.1) :
    op (ofPath x.toOp : pathAlgebra k Qᵒᵖ) * op (ofPath y.toOp : pathAlgebra k Qᵒᵖ) = 0 := by
  rw [← op_mul, ofPath_mul_ofPath_of_not_composable (fun hc ↦ h (Opposite.op_injective hc.symm)),
    op_zero]

variable [Finite Q]

private theorem opAlgHomTo_hone :
    let _ := Fintype.ofFinite Qᵒᵖ
    ∑ a : Qᵒᵖ, op (ofPath (Quiver.TotalPath.ofOp ⟨a, a, Path.nil⟩) : pathAlgebra k Q) = 1 := by
  let _ := Fintype.ofFinite Qᵒᵖ; let _ := Fintype.ofFinite Q
  simp only [Quiver.TotalPath.ofOp_mk, Quiver.Path.ofOpPath_nil, ← vertexIdempotent_eq_ofPath]
  rw [← Finset.op_sum Finset.univ]
  have hsum : ∑ a : Qᵒᵖ, (vertexIdempotent k a.unop : pathAlgebra k Q) =
      ∑ v : Q, (vertexIdempotent k v : pathAlgebra k Q) :=
    Fintype.sum_equiv Opposite.equivToOpposite.symm _ _ fun _ ↦ rfl
  rw [hsum, ← one_def, op_one]

private theorem opAlgHomFrom_hone :
    let _ := Fintype.ofFinite Q
    ∑ a : Q, op (ofPath (Quiver.TotalPath.toOp ⟨a, a, Path.nil⟩) : pathAlgebra k Qᵒᵖ) = 1 := by
  let _ := Fintype.ofFinite Q; let _ := Fintype.ofFinite Qᵒᵖ
  simp only [Quiver.TotalPath.toOp_mk, Quiver.Path.toOpPath_nil, ← vertexIdempotent_eq_ofPath]
  rw [← Finset.op_sum Finset.univ]
  have hsum : ∑ a : Q, (vertexIdempotent k (Opposite.op a) : pathAlgebra k Qᵒᵖ) =
      ∑ v : Qᵒᵖ, (vertexIdempotent k v : pathAlgebra k Qᵒᵖ) :=
    Fintype.sum_equiv Opposite.equivToOpposite _ _ fun _ ↦ rfl
  rw [hsum, ← one_def, op_one]

private noncomputable def opAlgHomTo : pathAlgebra k Qᵒᵖ →ₐ[k] (pathAlgebra k Q)ᵐᵒᵖ :=
  liftAlgHom k (fun x ↦ op (ofPath x.ofOp)) (opAlgHomTo_hcomp k Q)
    (opAlgHomTo_hzero k Q) (opAlgHomTo_hone k Q)

private noncomputable def opAlgHomFromAux : pathAlgebra k Q →ₐ[k] (pathAlgebra k Qᵒᵖ)ᵐᵒᵖ :=
  liftAlgHom k (fun x ↦ op (ofPath x.toOp)) (opAlgHomFrom_hcomp k Q)
    (opAlgHomFrom_hzero k Q) (opAlgHomFrom_hone k Q)

/-- Canonical `k`-algebra isomorphism `pathAlgebra k Qᵒᵖ ≃ₐ[k] (pathAlgebra k Q)ᵐᵒᵖ` for any
finite-vertex quiver `Q`, without requiring involutive arrow reversal. -/
noncomputable def opAlgEquiv : pathAlgebra k Qᵒᵖ ≃ₐ[k] (pathAlgebra k Q)ᵐᵒᵖ :=
  AlgEquiv.ofAlgHom (opAlgHomTo k Q) (AlgHom.opComm (opAlgHomFromAux k Q))
    (AlgHom.unop.injective (algHom_ext k fun x ↦ by simp [opAlgHomTo, opAlgHomFromAux]))
    (algHom_ext k fun x ↦ by simp [opAlgHomTo, opAlgHomFromAux])

@[simp, grind =] theorem opAlgEquiv_ofPath (x : Quiver.TotalPath Qᵒᵖ) :
    opAlgEquiv k Q (ofPath x) = op (ofPath x.ofOp) := by
  rw [opAlgEquiv, AlgEquiv.ofAlgHom_apply, opAlgHomTo, liftAlgHom_ofPath]
@[simp, grind =] theorem opAlgEquiv_symm_op_ofPath (x : Quiver.TotalPath Q) :
    (opAlgEquiv k Q).symm (op (ofPath x)) = ofPath x.toOp := by
  apply (opAlgEquiv k Q).injective; simp
@[simp, grind =] theorem opAlgEquiv_vertexIdempotent (v : Q) :
    opAlgEquiv k Q (vertexIdempotent k (Opposite.op v)) = op (vertexIdempotent k v) := by
  simpa only [vertexIdempotent_eq_ofPath, Quiver.TotalPath.ofOp_mk, Quiver.Path.ofOpPath_nil] using
    opAlgEquiv_ofPath k Q ⟨Opposite.op v, Opposite.op v, Path.nil⟩
@[simp, grind =] theorem opAlgEquiv_symm_op_vertexIdempotent (v : Q) :
    (opAlgEquiv k Q).symm (op (vertexIdempotent k v)) = vertexIdempotent k (Opposite.op v) := by
  apply (opAlgEquiv k Q).injective; simp

/-- `opAlgEquiv` sends `ofArrow a.op` to `MulOpposite.op (ofArrow a)`. Not `@[simp]` since
`TauCeti.PathAlgebra.ofArrow_eq_ofPath` normalizes the LHS. -/
@[grind =] theorem opAlgEquiv_ofArrow {s t : Q} (a : s ⟶ t) :
    opAlgEquiv k Q (ofArrow a.op) = op (ofArrow a) := by simp; rfl

/-- `(opAlgEquiv k Q).symm` sends `MulOpposite.op (ofArrow a)` to `ofArrow a.op`. Not `@[simp]`
since `TauCeti.PathAlgebra.ofArrow_eq_ofPath` normalizes the LHS. -/
@[grind =] theorem opAlgEquiv_symm_op_ofArrow {s t : Q} (a : s ⟶ t) :
    (opAlgEquiv k Q).symm (op (ofArrow a)) = ofArrow a.op := by simp

/-- `opAlgEquiv` preserves path-length grading into the opposite path algebra. -/
theorem opAlgEquiv_mem_opGrade {n : ℕ} {x : pathAlgebra k Qᵒᵖ}
    (hx : x ∈ grade k Qᵒᵖ n) : opAlgEquiv k Q x ∈ opGrade k Q n := by
  rw [grade_eq_span_range] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨p, rfl⟩ := hy
    rw [opAlgEquiv_ofPath, mem_opGrade_iff, MulOpposite.unop_op]
    exact ofPath_mem_grade_of_length (by simpa only [Quiver.TotalPath.length_ofOp] using p.property)
  | zero => simp
  | add _ _ _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | smul r _ _ hx => simpa only [map_smul] using Submodule.smul_mem _ r hx

/-- `(opAlgEquiv k Q).symm` preserves path-length grading back to `pathAlgebra k Qᵒᵖ`. -/
theorem opAlgEquiv_symm_mem_grade {n : ℕ} {x : (pathAlgebra k Q)ᵐᵒᵖ}
    (hx : x ∈ opGrade k Q n) : (opAlgEquiv k Q).symm x ∈ grade k Qᵒᵖ n := by
  have hx' := (mem_opGrade_iff k Q).1 hx
  rw [grade_eq_span_range] at hx'
  have h : ∀ y ∈ Submodule.span k (Set.range fun p : {p : Quiver.TotalPath Q // p.2.2.length = n} ↦
      (ofPath p.val : pathAlgebra k Q)), (opAlgEquiv k Q).symm (op y) ∈ grade k Qᵒᵖ n := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨p, rfl⟩ := hy; rw [opAlgEquiv_symm_op_ofPath]
      exact ofPath_mem_grade_of_length
        (by simpa only [Quiver.TotalPath.length_toOp] using p.property)
    | zero => simp
    | add _ _ _ _ hx hy => simpa only [op_add, map_add] using add_mem hx hy
    | smul r _ _ hx => simpa only [op_smul, map_smul] using Submodule.smul_mem _ r hx
  simpa only [op_unop] using h x.unop hx'

end OppositeQuiver

/-! ### Shift operator and unwrapping of paths, elements, and ideals -/

section ShiftAndUnwrap

variable (k : Type w) (Q : Type u) [CommSemiring k] [Quiver.{v} Q] (d : ℕ)

private theorem ofArrow_auxArrow_congr {j₁ j₂ : Fin d} (hj : j₁ = j₂) {s t : Q} (a : s ⟶ t) :
    (ofArrow (auxArrow (d := d) j₁ a) : pathAlgebra k (AuxiliaryQuiver Q d)) =
      ofArrow (auxArrow (d := d) j₂ a) := by subst hj; rfl

private theorem ofPath_liftTotalPath_nil (i : ℕ) (s : Q)
    (h : i + (Path.nil : Path s s).length ≤ d) :
    (ofPath (AuxiliaryQuiver.liftTotalPath d i ⟨s, s, Path.nil⟩ h) :
      pathAlgebra k (AuxiliaryQuiver Q d)) = vertexIdempotent k (auxVertex ⟨i, by omega⟩ s) := by
  rw [vertexIdempotent_eq_ofPath, AuxiliaryQuiver.liftTotalPath_def]
  simp [AuxiliaryQuiver.liftPath]

private theorem ofPath_liftTotalPath_cons (i : ℕ) {s b c : Q} (p : Path s b) (e : b ⟶ c)
    (h : i + (p.cons e).length ≤ d) :
    (ofPath (AuxiliaryQuiver.liftTotalPath d i ⟨s, c, p.cons e⟩ h) :
        pathAlgebra k (AuxiliaryQuiver Q d)) =
      ofArrow (auxArrow (d := d) ⟨i + p.length, by simp only [Path.length_cons] at h; omega⟩ e) *
        ofPath (AuxiliaryQuiver.liftTotalPath d i ⟨s, b, p⟩
          (by dsimp; simp only [Path.length_cons] at h; omega)) := by
  rw [AuxiliaryQuiver.liftTotalPath_def (x := ⟨s, c, p.cons e⟩)]
  simp only [AuxiliaryQuiver.liftPath]
  exact (ofArrow_mul_ofPath (k := k)
    (auxArrow (d := d) ⟨i + p.length, by simp only [Path.length_cons] at h; omega⟩ e)
    (AuxiliaryQuiver.liftPath d i p (by simp only [Path.length_cons] at h; omega))).symm

private theorem ofPath_liftTotalPath_mul (i : ℕ) {a b c : Q} (p : Path a b) (q : Path c a)
    (h : i + q.length + p.length ≤ d) :
    (ofPath (AuxiliaryQuiver.liftTotalPath d (i + q.length) ⟨a, b, p⟩ (by dsimp; omega)) :
        pathAlgebra k (AuxiliaryQuiver Q d)) *
      ofPath (AuxiliaryQuiver.liftTotalPath d i ⟨c, a, q⟩ (by dsimp; omega)) =
    ofPath (AuxiliaryQuiver.liftTotalPath d i ⟨c, b, q.comp p⟩
      (by dsimp; rw [Path.length_comp]; omega)) := by
  induction p with
  | nil =>
    rw [ofPath_liftTotalPath_nil k Q d (i + q.length) a (by simpa using h),
      AuxiliaryQuiver.liftTotalPath_def, vertexIdempotent_mul_ofPath]
    rfl
  | cons p e ih =>
    have h' : i + q.length + (p.cons e).length ≤ d := h
    rw [ofPath_liftTotalPath_cons k Q d (i + q.length) p e h', mul_assoc,
      ih (by simp only [Path.length_cons] at h; omega)]
    have hqp : i + ((q.comp p).cons e).length ≤ d := by
      simp only [Path.length_cons, Path.length_comp] at h ⊢; omega
    change _ = ofPath (AuxiliaryQuiver.liftTotalPath d i ⟨c, _, (q.comp p).cons e⟩ hqp)
    have hj₁ : i + q.length + p.length < d := by simp only [Path.length_cons] at h; omega
    have hj₂ : i + (q.comp p).length < d := by
      rw [Path.length_comp]; simp only [Path.length_cons] at h; omega
    rw [ofPath_liftTotalPath_cons k Q d i (q.comp p) e hqp,
      ofArrow_auxArrow_congr k Q d (j₁ := ⟨i + q.length + p.length, hj₁⟩)
        (j₂ := ⟨i + (q.comp p).length, hj₂⟩) (Fin.ext (by simp [Path.length_comp, Nat.add_assoc]))]

private noncomputable def shiftBasis (x : Quiver.TotalPath (AuxiliaryQuiver Q d)) :
    pathAlgebra k (AuxiliaryQuiver Q d) :=
  (AuxiliaryQuiver.shiftTotalPath d x).elim 0 ofPath

private theorem shiftBasis_hcomp {a b c : AuxiliaryQuiver Q d} (p : Path a b) (q : Path c a) :
    shiftBasis k Q d ⟨a, b, p⟩ * shiftBasis k Q d ⟨c, a, q⟩ =
      shiftBasis k Q d ⟨c, b, q.comp p⟩ := by
  by_cases hb : b.level.val < d
  · have ha : a.level.val < d := by have := AuxiliaryQuiver.level_target_eq p; omega
    have h1 := AuxiliaryQuiver.shiftTotalPath_of_lt (x := (⟨a, b, p⟩ : Quiver.TotalPath _)) hb
    have h2 := AuxiliaryQuiver.shiftTotalPath_of_lt (x := (⟨c, a, q⟩ : Quiver.TotalPath _)) ha
    have h3 := AuxiliaryQuiver.shiftTotalPath_of_lt
      (x := (⟨c, b, q.comp p⟩ : Quiver.TotalPath _)) hb
    simp only [shiftBasis, h1, h2, h3, Option.elim_some, ofPath_mul_ofPath_of_comp]
    congr 1; refine Sigma.ext rfl (heq_of_eqRec_eq rfl (Sigma.ext rfl ?_))
    exact heq_of_eq (AuxiliaryQuiver.shiftPath_comp q p hb).symm
  · have hge : d ≤ b.level.val := by omega
    have h1 := AuxiliaryQuiver.shiftTotalPath_of_ge (x := (⟨a, b, p⟩ : Quiver.TotalPath _)) hge
    have h3 := AuxiliaryQuiver.shiftTotalPath_of_ge
      (x := (⟨c, b, q.comp p⟩ : Quiver.TotalPath _)) hge
    simp [shiftBasis, h1, h3]

private theorem shiftBasis_hzero {x y : Quiver.TotalPath (AuxiliaryQuiver Q d)} (h : y.2.1 ≠ x.1) :
    shiftBasis k Q d x * shiftBasis k Q d y = 0 := by
  by_cases hx : x.2.1.level.val < d
  · by_cases hy : y.2.1.level.val < d
    · simp only [shiftBasis, AuxiliaryQuiver.shiftTotalPath_of_lt hx,
        AuxiliaryQuiver.shiftTotalPath_of_lt hy, Option.elim_some]
      refine ofPath_mul_ofPath_of_not_composable fun hc ↦ h ?_
      dsimp only at hc
      ext
      · have hlev := congrArg (fun u : AuxiliaryQuiver Q d ↦ u.level.val) hc
        simp only [auxVertex_level] at hlev; omega
      · simpa using congrArg AuxiliaryQuiver.vertex hc
    · simp [shiftBasis, AuxiliaryQuiver.shiftTotalPath_of_ge (by omega : d ≤ y.2.1.level.val)]
  · simp [shiftBasis, AuxiliaryQuiver.shiftTotalPath_of_ge (by omega : d ≤ x.2.1.level.val)]

/-- The shift operator `τ : kQ^{(d)} →ₙₐ[k] kQ^{(d)}`, a non-unital `k`-algebra endomorphism
sending `v_{i, v} ↦ v_{i+1, v}` for `i < d` (`0` for `i = d`) and `a^{(k+1)} ↦ a^{(k+2)}`
for `k + 1 < d` (`0` for `k + 1 = d`). -/
noncomputable def shiftEndo :
    pathAlgebra k (AuxiliaryQuiver Q d) →ₙₐ[k] pathAlgebra k (AuxiliaryQuiver Q d) :=
  liftNonUnitalAlgHom k (shiftBasis k Q d) (shiftBasis_hcomp k Q d) (shiftBasis_hzero k Q d)

theorem shiftEndo_ofPath (x : Quiver.TotalPath (AuxiliaryQuiver Q d)) :
    shiftEndo k Q d (ofPath x) = (AuxiliaryQuiver.shiftTotalPath d x).elim 0 ofPath :=
  liftNonUnitalAlgHom_ofPath k _ _ _ x

@[simp, grind =] theorem shiftEndo_ofPath_of_lt {x : Quiver.TotalPath (AuxiliaryQuiver Q d)}
    (h : x.2.1.level.val < d) :
    shiftEndo k Q d (ofPath x) =
      ofPath ⟨auxVertex ⟨x.1.level.val + 1, by have := AuxiliaryQuiver.level_target_eq x.2.2; omega⟩
        x.1.vertex, auxVertex ⟨x.2.1.level.val + 1, by omega⟩ x.2.1.vertex,
        AuxiliaryQuiver.shiftPath x.2.2 h⟩ := by
  rw [shiftEndo_ofPath, AuxiliaryQuiver.shiftTotalPath_of_lt h, Option.elim_some]

@[simp, grind =] theorem shiftEndo_ofPath_of_ge {x : Quiver.TotalPath (AuxiliaryQuiver Q d)}
    (h : d ≤ x.2.1.level.val) : shiftEndo k Q d (ofPath x) = 0 := by
  rw [shiftEndo_ofPath, AuxiliaryQuiver.shiftTotalPath_of_ge h, Option.elim_none]

@[simp, grind =] theorem shiftEndo_vertexIdempotent_of_lt {i : Fin (d + 1)} (hi : i.val < d)
    (v : Q) :
    shiftEndo k Q d (vertexIdempotent k (auxVertex i v)) =
      vertexIdempotent k (auxVertex ⟨i.val + 1, by omega⟩ v) := by
  rw [vertexIdempotent_eq_ofPath, shiftEndo_ofPath_of_lt k Q d hi, vertexIdempotent_eq_ofPath]; rfl

@[simp, grind =] theorem shiftEndo_vertexIdempotent_last (v : Q) :
    shiftEndo k Q d (vertexIdempotent k (auxVertex (Fin.last d) v)) = 0 := by
  rw [vertexIdempotent_eq_ofPath, shiftEndo_ofPath_of_ge k Q d (by simp)]

/-- `shiftEndo` shifts `auxArrow j a` to `auxArrow (j + 1) a` when `j + 1 < d`. Not `@[simp]`
since `TauCeti.PathAlgebra.ofArrow_eq_ofPath` normalizes the LHS. -/
@[grind =] theorem shiftEndo_ofArrow_of_lt {j : Fin d} (hj : j.val + 1 < d) {s t : Q} (a : s ⟶ t) :
    shiftEndo k Q d (ofArrow (auxArrow (d := d) j a)) =
      ofArrow (auxArrow (d := d) ⟨j.val + 1, hj⟩ a) := by
  rw [ofArrow_eq_ofPath, shiftEndo_ofPath_of_lt k Q d (by simpa using hj), ofArrow_eq_ofPath]; rfl

/-- `shiftEndo` annihilates top-level arrows `auxArrow j a` with `j + 1 = d`. Not `@[simp]`
since `TauCeti.PathAlgebra.ofArrow_eq_ofPath` normalizes the LHS. -/
@[grind =] theorem shiftEndo_ofArrow_of_eq {j : Fin d} (hj : j.val + 1 = d) {s t : Q} (a : s ⟶ t) :
    shiftEndo k Q d (ofArrow (auxArrow (d := d) j a)) = 0 := by
  rw [ofArrow_eq_ofPath, shiftEndo_ofPath_of_ge k Q d (by simp [hj])]

theorem shiftEndo_ofPath_liftTotalPath (i : ℕ) (x : Quiver.TotalPath Q)
    (h : i + 1 + x.2.2.length ≤ d) :
    shiftEndo k Q d (ofPath (AuxiliaryQuiver.liftTotalPath d i x (by omega))) =
      ofPath (AuxiliaryQuiver.liftTotalPath d (i + 1) x h) := by
  obtain ⟨s, t, p⟩ := x
  induction p with
  | nil =>
    rw [ofPath_liftTotalPath_nil k Q d i s (by dsimp at h ⊢; omega),
      shiftEndo_vertexIdempotent_of_lt k Q d (by dsimp at h ⊢; omega),
      ofPath_liftTotalPath_nil k Q d (i + 1) s (by dsimp at h ⊢; omega)]
  | cons p e ih =>
    have hlen : i + 1 + p.length + 1 ≤ d := by
      dsimp only at h; simp only [Path.length_cons] at h; omega
    have hp : i + 1 + p.length ≤ d := by omega
    have h1 : i + (p.cons e).length ≤ d := by simp only [Path.length_cons]; omega
    have h2 : i + 1 + (p.cons e).length ≤ d := h
    rw [ofPath_liftTotalPath_cons k Q d i p e h1, map_mul,
      shiftEndo_ofArrow_of_lt k Q d (j := ⟨i + p.length, by omega⟩) (by dsimp; omega), ih hp,
      ofPath_liftTotalPath_cons k Q d (i + 1) p e h2,
      ofArrow_auxArrow_congr k Q d (j₁ := ⟨i + p.length + 1, by omega⟩)
        (j₂ := ⟨i + 1 + p.length, by omega⟩) (Fin.ext (by dsimp; omega))]

/-- `shiftEndo` preserves the path-length grading `grade k (AuxiliaryQuiver Q d) n`. -/
theorem shiftEndo_mem_grade {n : ℕ} {x : pathAlgebra k (AuxiliaryQuiver Q d)}
    (hx : x ∈ grade k (AuxiliaryQuiver Q d) n) :
    shiftEndo k Q d x ∈ grade k (AuxiliaryQuiver Q d) n := by
  rw [grade_eq_span_range] at hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨p, hp⟩, rfl⟩ := hy
    by_cases hlt : p.2.1.level.val < d
    · rw [shiftEndo_ofPath_of_lt k Q d hlt]; exact ofPath_mem_grade_of_length (by simpa using hp)
    · rw [shiftEndo_ofPath_of_ge k Q d (by dsimp only; omega)]; exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | smul r _ _ hx => simpa only [map_smul] using Submodule.smul_mem _ r hx

/-- The `r`-th iterate `τ^r : kQ^{(d)} →ₙₐ[k] kQ^{(d)}` of the shift operator. -/
noncomputable def shiftEndoPow :
    ℕ → (pathAlgebra k (AuxiliaryQuiver Q d) →ₙₐ[k] pathAlgebra k (AuxiliaryQuiver Q d))
  | 0 => NonUnitalAlgHom.id k _
  | r + 1 => (shiftEndo k Q d).comp (shiftEndoPow r)

@[simp, grind =] theorem shiftEndoPow_zero :
    shiftEndoPow k Q d 0 = NonUnitalAlgHom.id k (pathAlgebra k (AuxiliaryQuiver Q d)) := (rfl)
@[simp, grind =] theorem shiftEndoPow_succ (r : ℕ) :
    shiftEndoPow k Q d (r + 1) = (shiftEndo k Q d).comp (shiftEndoPow k Q d r) := (rfl)
@[grind =] theorem shiftEndoPow_one (x : pathAlgebra k (AuxiliaryQuiver Q d)) :
    shiftEndoPow k Q d 1 x = shiftEndo k Q d x := (rfl)

theorem shiftEndoPow_add (r s : ℕ) (x : pathAlgebra k (AuxiliaryQuiver Q d)) :
    shiftEndoPow k Q d (r + s) x = shiftEndoPow k Q d r (shiftEndoPow k Q d s x) := by
  induction r <;> simp [Nat.succ_add, *]

theorem shiftEndoPow_apply (r : ℕ) (x : pathAlgebra k (AuxiliaryQuiver Q d)) :
    shiftEndoPow k Q d r x = (shiftEndo k Q d)^[r] x := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [shiftEndoPow_succ, NonUnitalAlgHom.comp_apply, ih, Function.iterate_succ_apply']

/-- Every iterate `τ^r` preserves the path-length grading `grade k (AuxiliaryQuiver Q d) n`. -/
theorem shiftEndoPow_mem_grade (r : ℕ) {n : ℕ} {x : pathAlgebra k (AuxiliaryQuiver Q d)}
    (hx : x ∈ grade k (AuxiliaryQuiver Q d) n) :
    shiftEndoPow k Q d r x ∈ grade k (AuxiliaryQuiver Q d) n := by
  induction r with
  | zero => exact hx
  | succ _ ih => exact shiftEndo_mem_grade k Q d ih

/-- Shifting a lifted path by `r` raises its starting level from `i` to `i + r`. -/
theorem shiftEndoPow_liftTotalPath (i r : ℕ) (x : Quiver.TotalPath Q)
    (h : i + r + x.2.2.length ≤ d) :
    shiftEndoPow k Q d r (ofPath (AuxiliaryQuiver.liftTotalPath d i x (by omega))) =
      ofPath (AuxiliaryQuiver.liftTotalPath d (i + r) x h) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [shiftEndoPow_succ, NonUnitalAlgHom.comp_apply, ih (by omega),
      shiftEndo_ofPath_liftTotalPath k Q d (i + r) x (by omega)]; rfl

/-- `τ^r` annihilates every basis path whose target level plus `r` exceeds `d`. -/
theorem shiftEndoPow_ofPath_eq_zero_of_lt {r : ℕ}
    {x : Quiver.TotalPath (AuxiliaryQuiver Q d)} (h : d < x.2.1.level.val + r) :
    shiftEndoPow k Q d r (ofPath x) = 0 := by
  induction r generalizing x with
  | zero => have := x.2.1.level.isLt; omega
  | succ r ih =>
    rw [shiftEndoPow_add k Q d r 1, shiftEndoPow_one]
    by_cases hlt : x.2.1.level.val < d
    · rw [shiftEndo_ofPath_of_lt k Q d hlt]; exact ih (by simp; omega)
    · rw [shiftEndo_ofPath_of_ge k Q d (by omega), map_zero]

/-- `τ^r = 0` for every `r > d`. -/
theorem shiftEndoPow_eq_zero_of_lt {r : ℕ} (hr : d < r) : shiftEndoPow k Q d r = 0 :=
  nonUnitalAlgHom_ext k fun _ ↦ shiftEndoPow_ofPath_eq_zero_of_lt k Q d (by omega)

/-- **Nilpotency of the shift operator**: `τ^{d+1} = 0`. -/
@[grind =] theorem shiftEndoPow_succ_eq_zero : shiftEndoPow k Q d (d + 1) = 0 :=
  shiftEndoPow_eq_zero_of_lt k Q d (Nat.lt_succ_self d)

@[simp, grind =] theorem shiftEndo_iterate_succ_eq_zero (x : pathAlgebra k (AuxiliaryQuiver Q d)) :
    (shiftEndo k Q d)^[d + 1] x = 0 := by
  rw [← shiftEndoPow_apply, shiftEndoPow_succ_eq_zero]; rfl

/-- The `d`-th unwrapping `p^{(d)} ∈ kQ^{(d)}` of a basis path `p` in `Q`. -/
noncomputable def unwrapPath (x : Quiver.TotalPath Q) : pathAlgebra k (AuxiliaryQuiver Q d) :=
  if h : x.2.2.length ≤ d then
    ofPath (AuxiliaryQuiver.liftTotalPath d 0 x (by simpa using h))
  else 0

theorem unwrapPath_def (x : Quiver.TotalPath Q) :
    unwrapPath k Q d x =
      if h : x.2.2.length ≤ d then
        ofPath (AuxiliaryQuiver.liftTotalPath d 0 x (by simpa using h))
      else 0 := (rfl)

@[simp, grind =] theorem unwrapPath_of_le {x : Quiver.TotalPath Q} (h : x.2.2.length ≤ d) :
    unwrapPath k Q d x = ofPath (AuxiliaryQuiver.liftTotalPath d 0 x (by simpa using h)) :=
  dite_eq_left h

@[simp, grind =] theorem unwrapPath_of_gt {x : Quiver.TotalPath Q} (h : d < x.2.2.length) :
    unwrapPath k Q d x = 0 := dite_eq_right (by omega)

/-- The `d`-th unwrapping `f ↦ f^{(d)}` as a `k`-linear map `kQ →ₗ[k] kQ^{(d)}`. -/
noncomputable def unwrapElement : pathAlgebra k Q →ₗ[k] pathAlgebra k (AuxiliaryQuiver Q d) :=
  liftLinear k (unwrapPath k Q d)

theorem unwrapElement_def : unwrapElement k Q d = liftLinear k (unwrapPath k Q d) := (rfl)

@[simp, grind =] theorem unwrapElement_ofPath (x : Quiver.TotalPath Q) :
    unwrapElement k Q d (ofPath x) = unwrapPath k Q d x :=
  liftLinear_ofPath k (unwrapPath k Q d) x

@[simp, grind =] theorem unwrapElement_vertexIdempotent (v : Q) :
    unwrapElement k Q d (vertexIdempotent k v) =
      vertexIdempotent k (auxVertex (0 : Fin (d + 1)) v) := by
  rw [vertexIdempotent_eq_ofPath, unwrapElement_ofPath,
    unwrapPath_of_le k Q d (x := ⟨v, v, Path.nil⟩) (Nat.zero_le d),
    ofPath_liftTotalPath_nil k Q d 0 v (by simp)]
  rfl

/-- Unwrapping a single arrow `a : s ⟶ t` when `0 < d` produces `a^{(1)} = auxArrow 0 a`.
Not `@[simp]` since `TauCeti.PathAlgebra.ofArrow_eq_ofPath` normalizes the LHS. -/
@[grind =] theorem unwrapElement_ofArrow (hd : 0 < d) {s t : Q} (a : s ⟶ t) :
    unwrapElement k Q d (ofArrow a) = ofArrow (auxArrow (d := d) ⟨0, hd⟩ a) := by
  rw [ofArrow_eq_ofPath, unwrapElement_ofPath,
    unwrapPath_of_le k Q d (x := ⟨s, t, a.toPath⟩) (by simpa using Nat.succ_le_of_lt hd)]
  change ofPath (AuxiliaryQuiver.liftTotalPath d 0 ⟨s, t, Path.nil.cons a⟩ _) = _
  rw [ofPath_liftTotalPath_cons k Q d 0 Path.nil a (by simpa using Nat.succ_le_of_lt hd),
    ofPath_liftTotalPath_nil k Q d 0 s (by simp),
    ofArrow_auxArrow_congr k Q d (j₁ := ⟨0 + Path.nil.length, by simp [hd]⟩) (j₂ := ⟨0, hd⟩)
      (Fin.ext (by simp)),
    ofArrow_eq_ofPath, vertexIdempotent_eq_ofPath]
  change ofPath ⟨auxVertex ⟨0, _⟩ s, _, _⟩ * ofPath ⟨auxVertex ⟨0, _⟩ s, auxVertex ⟨0, _⟩ s, _⟩ = _
  rw [ofPath_mul_ofPath_of_comp, Path.nil_comp]
  rfl

/-- `unwrapElement` preserves the path-length grading `grade k _ n`. -/
theorem unwrapElement_mem_grade {n : ℕ} {f : pathAlgebra k Q} (hf : f ∈ grade k Q n) :
    unwrapElement k Q d f ∈ grade k (AuxiliaryQuiver Q d) n := by
  rw [grade_eq_span_range] at hf
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨x, hx⟩, rfl⟩ := hy; dsimp only at hx ⊢; rw [unwrapElement_ofPath]
    by_cases hle : x.2.2.length ≤ d
    · rw [unwrapPath_of_le k Q d hle]
      exact ofPath_mem_grade_of_length (by
        rw [AuxiliaryQuiver.liftTotalPath_def]; dsimp only
        rw [AuxiliaryQuiver.length_liftPath]; exact hx)
    · rw [unwrapPath_of_gt k Q d (by omega)]; exact Submodule.zero_mem _
  | zero => simp
  | add _ _ _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | smul r _ _ hx => simpa only [map_smul] using Submodule.smul_mem _ r hx

/-- `unwrapElement` annihilates homogeneous elements of degree strictly greater than `d`. -/
theorem unwrapElement_eq_zero_of_gt {n : ℕ} (hn : d < n) {f : pathAlgebra k Q}
    (hf : f ∈ grade k Q n) : unwrapElement k Q d f = 0 := by
  rw [grade_eq_span_range] at hf
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨x, hx⟩, rfl⟩ := hy; dsimp only at hx ⊢
    rw [unwrapElement_ofPath, unwrapPath_of_gt k Q d (by omega)]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul _ _ _ hx => rw [map_smul, hx, smul_zero]

/-- Shifting the unwrapping of a degree-`n` element `r` times vanishes whenever `d < n + r`. -/
theorem shiftEndoPow_unwrapElement_eq_zero_of_lt {n r : ℕ} (h : d < n + r)
    {f : pathAlgebra k Q} (hf : f ∈ grade k Q n) :
    shiftEndoPow k Q d r (unwrapElement k Q d f) = 0 := by
  rw [grade_eq_span_range] at hf
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨⟨x, hx⟩, rfl⟩ := hy; dsimp only at hx ⊢; rw [unwrapElement_ofPath]
    by_cases hle : x.2.2.length ≤ d
    · rw [unwrapPath_of_le k Q d hle]
      exact shiftEndoPow_ofPath_eq_zero_of_lt k Q d (by simp [AuxiliaryQuiver.liftTotalPath]; omega)
    · rw [unwrapPath_of_gt k Q d (by omega), map_zero]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul _ _ _ hx => rw [map_smul, map_smul, hx, smul_zero]

private theorem unwrapPath_mul_ofPath (x y : Quiver.TotalPath Q) :
    unwrapElement k Q d (ofPath x * ofPath y) =
      shiftEndoPow k Q d y.2.2.length (unwrapPath k Q d x) * unwrapPath k Q d y := by
  obtain ⟨a, b, p⟩ := x; obtain ⟨c, a', q⟩ := y; dsimp only
  by_cases htot : q.length + p.length ≤ d
  · rw [unwrapPath_of_le k Q d (x := ⟨a, b, p⟩) (by dsimp; omega),
      unwrapPath_of_le k Q d (x := ⟨c, a', q⟩) (by dsimp; omega),
      shiftEndoPow_liftTotalPath k Q d 0 q.length ⟨a, b, p⟩ (by dsimp; omega)]
    by_cases hcomp : a' = a
    · subst hcomp
      rw [ofPath_mul_ofPath_of_comp, unwrapElement_ofPath,
        unwrapPath_of_le k Q d (x := ⟨c, b, q.comp p⟩) (by simp [Path.length_comp, htot]),
        ofPath_liftTotalPath_mul k Q d 0 p q (by omega)]
    · rw [ofPath_mul_ofPath_of_not_composable hcomp, map_zero]
      exact (ofPath_mul_ofPath_of_not_composable fun hc ↦
        hcomp (congrArg AuxiliaryQuiver.vertex hc)).symm
  · rw [unwrapElement_eq_zero_of_gt k Q d (n := p.length + q.length) (by omega)
      (ofPath_mul_ofPath_mem_grade ⟨a, b, p⟩ ⟨c, a', q⟩)]
    by_cases hp : p.length ≤ d
    · rw [unwrapPath_of_le k Q d (x := ⟨a, b, p⟩) hp,
        shiftEndoPow_ofPath_eq_zero_of_lt k Q d (by simp [AuxiliaryQuiver.liftTotalPath]; omega),
        zero_mul]
    · rw [unwrapPath_of_gt k Q d (x := ⟨a, b, p⟩) (by dsimp; omega), map_zero, zero_mul]

/-- **Multiplicativity of unwrapping on homogeneous elements**: for `q ∈ grade k Q r₂` and
`p ∈ grade k Q r₁`, `(q * p)^{(d)} = τ^{r₁}(q^{(d)}) * p^{(d)}`. -/
theorem unwrapElement_mul_of_mem_grade {r₁ r₂ : ℕ} {q p : pathAlgebra k Q}
    (hq : q ∈ grade k Q r₂) (hp : p ∈ grade k Q r₁) :
    unwrapElement k Q d (q * p) =
      shiftEndoPow k Q d r₁ (unwrapElement k Q d q) * unwrapElement k Q d p := by
  rw [grade_eq_span_range] at hq hp
  induction hq using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨x, _⟩, rfl⟩ := hx
    induction hp using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨y, hylen⟩, rfl⟩ := hy; subst hylen
      simpa only [unwrapElement_ofPath] using unwrapPath_mul_ofPath k Q d x y
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => simp only [mul_add, map_add, ih₁, ih₂]
    | smul _ _ _ ih => simp only [mul_smul_comm, map_smul, ih]
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => simp only [add_mul, map_add, ih₁, ih₂]
  | smul _ _ _ ih => simp only [smul_mul_assoc, map_smul, ih]

/-- Shifted multiplicativity: `τ^m((q * p)^{(d)}) = τ^{m + r₁}(q^{(d)}) * τ^m(p^{(d)})`. -/
theorem shiftEndoPow_unwrapElement_mul_of_mem_grade (m : ℕ) {r₁ r₂ : ℕ} {q p : pathAlgebra k Q}
    (hq : q ∈ grade k Q r₂) (hp : p ∈ grade k Q r₁) :
    shiftEndoPow k Q d m (unwrapElement k Q d (q * p)) =
      shiftEndoPow k Q d (m + r₁) (unwrapElement k Q d q) *
        shiftEndoPow k Q d m (unwrapElement k Q d p) := by
  rw [unwrapElement_mul_of_mem_grade k Q d hq hp, map_mul, shiftEndoPow_add]

end ShiftAndUnwrap

section UnwrapIdeal

variable (k : Type w) (Q : Type u) [CommRing k] [Quiver.{v} Q] (d : ℕ)

private noncomputable def projGrade (m : ℕ) : pathAlgebra k Q →ₗ[k] pathAlgebra k Q :=
  liftLinear k fun x ↦ if x.2.2.length = m then ofPath x else 0

private theorem projGrade_ofPath (m : ℕ) (x : Quiver.TotalPath Q) :
    projGrade k Q m (ofPath x) = if x.2.2.length = m then ofPath x else 0 :=
  liftLinear_ofPath k _ x

private theorem projGrade_mem_grade (m : ℕ) (f : pathAlgebra k Q) :
    projGrade k Q m f ∈ grade k Q m := by
  induction f using induction_linear with
  | zero => simp
  | add _ _ hf hg => rw [map_add]; exact add_mem hf hg
  | single x c =>
    rw [single_eq_smul_ofPath, map_smul, projGrade_ofPath]
    split_ifs with h
    · exact Submodule.smul_mem _ c (ofPath_mem_grade_of_length h)
    · simp

private theorem projGrade_of_mem_grade {n m : ℕ} {f : pathAlgebra k Q} (hf : f ∈ grade k Q n) :
    projGrade k Q m f = if n = m then f else 0 := by
  rw [grade_eq_span_range] at hf
  induction hf using Submodule.span_induction with
  | mem y hy => obtain ⟨⟨x, hx⟩, rfl⟩ := hy; rw [projGrade_ofPath, hx]
  | zero => simp
  | add _ _ _ _ hx hy => rw [map_add, hx, hy]; split_ifs <;> simp
  | smul _ _ _ hx => rw [map_smul, hx]; split_ifs <;> simp

private theorem projGrade_single_mul (m : ℕ) (x : Quiver.TotalPath Q) (c : k)
    (f : pathAlgebra k Q) :
    projGrade k Q m (single x c * f) =
      if x.2.2.length ≤ m then single x c * projGrade k Q (m - x.2.2.length) f else 0 := by
  induction f using induction_linear with
  | zero => simp
  | add _ _ hf hg => rw [mul_add, map_add, hf, hg, map_add, mul_add]; split_ifs <;> simp
  | single y c' =>
    obtain ⟨a, b, p⟩ := x; obtain ⟨u, a', q⟩ := y
    by_cases hcomp : a' = a
    · subst hcomp
      rw [single_mul_single_of_comp, single_eq_smul_ofPath, map_smul, projGrade_ofPath,
        single_eq_smul_ofPath ⟨u, a', q⟩, map_smul, projGrade_ofPath]
      split_ifs <;> try (simp [Path.length_comp] at *; omega)
      · rw [mul_smul_comm, single_eq_smul_ofPath, smul_mul_assoc, ofPath_mul_ofPath_of_comp,
          smul_smul, mul_comm c c']
      · simp
      · simp
    · rw [single_mul_single_of_not_composable hcomp, map_zero, single_eq_smul_ofPath ⟨u, a', q⟩,
        map_smul, projGrade_ofPath]
      split_ifs
      · rw [mul_smul_comm, single_eq_smul_ofPath, smul_mul_assoc,
          ofPath_mul_ofPath_of_not_composable hcomp, smul_zero, smul_zero]
      · simp
      · rfl

private theorem projGrade_mul_single (m : ℕ) (f : pathAlgebra k Q) (y : Quiver.TotalPath Q)
    (c' : k) :
    projGrade k Q m (f * single y c') =
      if y.2.2.length ≤ m then projGrade k Q (m - y.2.2.length) f * single y c' else 0 := by
  induction f using induction_linear with
  | zero => simp
  | add _ _ hf hg => rw [add_mul, map_add, hf, hg, map_add, add_mul]; split_ifs <;> simp
  | single x c =>
    obtain ⟨a, b, p⟩ := x; obtain ⟨u, a', q⟩ := y
    by_cases hcomp : a' = a
    · subst hcomp
      rw [single_mul_single_of_comp, single_eq_smul_ofPath, map_smul, projGrade_ofPath,
        single_eq_smul_ofPath ⟨a', b, p⟩, map_smul, projGrade_ofPath]
      split_ifs <;> try (simp [Path.length_comp] at *; omega)
      · rw [smul_mul_assoc, single_eq_smul_ofPath, mul_smul_comm, ofPath_mul_ofPath_of_comp,
          smul_smul]
      · simp
      · simp
    · rw [single_mul_single_of_not_composable hcomp, map_zero, single_eq_smul_ofPath ⟨a, b, p⟩,
        map_smul, projGrade_ofPath]
      split_ifs
      · rw [smul_mul_assoc, single_eq_smul_ofPath, mul_smul_comm,
          ofPath_mul_ofPath_of_not_composable hcomp, smul_zero, smul_zero]
      · simp
      · rfl

/-- The `d`-th unwrapping `I^{(d)}` of a two-sided ideal `I` of `kQ`: the two-sided ideal of
`kQ^{(d)}` generated by all shifted unwrappings `τ^r(f^{(d)})` of homogeneous `f ∈ I ∩ (kQ)_n`
with `n + r ≤ d`. -/
noncomputable def unwrapIdeal (I : TwoSidedIdeal (pathAlgebra k Q)) :
    TwoSidedIdeal (pathAlgebra k (AuxiliaryQuiver Q d)) :=
  TwoSidedIdeal.span
    {y | ∃ (n r : ℕ) (f : pathAlgebra k Q),
      f ∈ I ∧ f ∈ grade k Q n ∧ n + r ≤ d ∧ y = shiftEndoPow k Q d r (unwrapElement k Q d f)}

theorem unwrapIdeal_def (I : TwoSidedIdeal (pathAlgebra k Q)) :
    unwrapIdeal k Q d I =
      TwoSidedIdeal.span
        {y | ∃ (n r : ℕ) (f : pathAlgebra k Q),
          f ∈ I ∧ f ∈ grade k Q n ∧ n + r ≤ d ∧
            y = shiftEndoPow k Q d r (unwrapElement k Q d f)} := (rfl)

/-- Every shifted unwrapping `τ^r(f^{(d)})` of a homogeneous element `f ∈ I` lies in
`unwrapIdeal k Q d I`. -/
theorem shiftEndoPow_unwrapElement_mem_unwrapIdeal {I : TwoSidedIdeal (pathAlgebra k Q)}
    {n : ℕ} (r : ℕ) {f : pathAlgebra k Q} (hfI : f ∈ I) (hfn : f ∈ grade k Q n) :
    shiftEndoPow k Q d r (unwrapElement k Q d f) ∈ unwrapIdeal k Q d I := by
  by_cases hle : n + r ≤ d
  · exact TwoSidedIdeal.subset_span ⟨n, r, f, hfI, hfn, hle, rfl⟩
  · rw [shiftEndoPow_unwrapElement_eq_zero_of_lt k Q d (by omega) hfn]
    exact TwoSidedIdeal.zero_mem _

private theorem shiftEndoPow_unwrapElement_projGrade_mem_of_span
    {S : Set (pathAlgebra k Q)} (hS : ∀ s ∈ S, ∃ n, s ∈ grade k Q n)
    {J : TwoSidedIdeal (pathAlgebra k (AuxiliaryQuiver Q d))} {b : ℕ}
    (hgen : ∀ s ∈ S, ∀ n ≤ b, s ∈ grade k Q n → ∀ r, n + r ≤ d →
      shiftEndoPow k Q d r (unwrapElement k Q d s) ∈ J)
    {f : pathAlgebra k Q} (hf : f ∈ TwoSidedIdeal.span S) :
    ∀ m ≤ b, ∀ r, shiftEndoPow k Q d r (unwrapElement k Q d (projGrade k Q m f)) ∈ J := by
  induction hf using TwoSidedIdeal.span_induction with
  | mem s hs =>
    intro m hm r; obtain ⟨n, hsn⟩ := hS s hs; rw [projGrade_of_mem_grade k Q hsn]
    split_ifs with hnm
    · subst hnm
      by_cases hle : n + r ≤ d
      · exact hgen s hs n hm hsn r hle
      · rw [shiftEndoPow_unwrapElement_eq_zero_of_lt k Q d (by omega) hsn]; exact J.zero_mem
    · simp
  | zero => intro _ _ _; simp
  | add _ _ _ _ ihx ihy =>
    intro m hm r; rw [map_add, map_add, map_add]; exact J.add_mem (ihx m hm r) (ihy m hm r)
  | neg _ _ ihx => intro m hm r; rw [map_neg, map_neg, map_neg]; exact J.neg_mem (ihx m hm r)
  | left_absorb a x _ ihx =>
    intro m hm r
    induction a using induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => rw [add_mul, map_add, map_add, map_add]; exact J.add_mem ih₁ ih₂
    | single p c =>
      rw [projGrade_single_mul]
      split_ifs with hle
      · rw [shiftEndoPow_unwrapElement_mul_of_mem_grade k Q d r
          (single_mem_grade_of_length rfl c) (projGrade_mem_grade k Q _ x)]
        exact J.mul_mem_left _ _ (ihx (m - p.2.2.length) (by omega) r)
      · simp
  | right_absorb a x _ ihx =>
    intro m hm r
    induction a using induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => rw [mul_add, map_add, map_add, map_add]; exact J.add_mem ih₁ ih₂
    | single q c =>
      rw [projGrade_mul_single]
      split_ifs with hle
      · rw [shiftEndoPow_unwrapElement_mul_of_mem_grade k Q d r
          (projGrade_mem_grade k Q _ x) (single_mem_grade_of_length rfl c)]
        exact J.mul_mem_right _ _ (ihx (m - q.2.2.length) (by omega) (r + q.2.2.length))
      · simp

/-- **Independence of generating set for ideal unwrapping**: if `I = TwoSidedIdeal.span S` with
`S` homogeneous, `I^{(d)}` is generated by `{τ^r(s^{(d)}) | s ∈ S, s ∈ grade k Q n, n + r ≤ d}`. -/
theorem unwrapIdeal_eq_span_of_eq_span {I : TwoSidedIdeal (pathAlgebra k Q)}
    {S : Set (pathAlgebra k Q)} (hI : I = TwoSidedIdeal.span S)
    (hS : ∀ s ∈ S, ∃ n, s ∈ grade k Q n) :
    unwrapIdeal k Q d I =
      TwoSidedIdeal.span
        {y | ∃ (n r : ℕ) (s : pathAlgebra k Q),
          s ∈ S ∧ s ∈ grade k Q n ∧ n + r ≤ d ∧
            y = shiftEndoPow k Q d r (unwrapElement k Q d s)} := by
  apply le_antisymm
  · rw [unwrapIdeal_def, TwoSidedIdeal.span_le]
    rintro y ⟨n, r, f, hfI, hfn, hnr, rfl⟩; rw [hI] at hfI
    have hmem := shiftEndoPow_unwrapElement_projGrade_mem_of_span k Q d hS (b := d)
      (J := TwoSidedIdeal.span {y | ∃ (n r : ℕ) (s : pathAlgebra k Q),
        s ∈ S ∧ s ∈ grade k Q n ∧ n + r ≤ d ∧ y = shiftEndoPow k Q d r (unwrapElement k Q d s)})
      (fun s hs m _ hsm t hmt ↦ TwoSidedIdeal.subset_span ⟨m, t, s, hs, hsm, hmt, rfl⟩)
      hfI n (by omega) r
    simp only [projGrade_of_mem_grade k Q hfn, ite_true] at hmem
    exact hmem
  · rw [TwoSidedIdeal.span_le]
    rintro y ⟨n, r, s, hsS, hsn, _, rfl⟩
    exact shiftEndoPow_unwrapElement_mem_unwrapIdeal k Q d r
      (hI ▸ TwoSidedIdeal.subset_span hsS) hsn

/-- When `I = TwoSidedIdeal.span S` is generated in degrees `≤ d` by homogeneous elements `S`,
`I^{(d)}` is generated by `{τ^r(s^{(d)}) | s ∈ S, deg s ≤ d, 0 ≤ r ≤ d - deg s}`. -/
theorem unwrapIdeal_eq_span_of_mem_grade_le {I : TwoSidedIdeal (pathAlgebra k Q)}
    {S : Set (pathAlgebra k Q)} (hI : I = TwoSidedIdeal.span S)
    (hS : ∀ s ∈ S, ∃ n ≤ d, s ∈ grade k Q n) :
    unwrapIdeal k Q d I =
      TwoSidedIdeal.span
        {y | ∃ (n r : ℕ) (s : pathAlgebra k Q),
          s ∈ S ∧ n ≤ d ∧ s ∈ grade k Q n ∧ r ≤ d - n ∧
            y = shiftEndoPow k Q d r (unwrapElement k Q d s)} := by
  rw [unwrapIdeal_eq_span_of_eq_span k Q d hI fun s hs ↦ let ⟨n, _, hn⟩ := hS s hs; ⟨n, hn⟩]
  congr 1; ext y
  exact ⟨fun ⟨n, r, s, hs, hsn, hnr, hy⟩ ↦ ⟨n, r, s, hs, by omega, hsn, by omega, hy⟩,
    fun ⟨n, r, s, hs, hnd, hsn, hr, hy⟩ ↦ ⟨n, r, s, hs, hsn, by omega, hy⟩⟩

/-- When `I = TwoSidedIdeal.span S` is generated purely in degree `d`, `I^{(d)}` is generated by
the unshifted unwrappings `{s^{(d)} | s ∈ S}`. -/
theorem unwrapIdeal_eq_span_of_mem_grade_eq {I : TwoSidedIdeal (pathAlgebra k Q)}
    {S : Set (pathAlgebra k Q)} (hI : I = TwoSidedIdeal.span S)
    (hS : ∀ s ∈ S, s ∈ grade k Q d) :
    unwrapIdeal k Q d I = TwoSidedIdeal.span (unwrapElement k Q d '' S) := by
  rw [unwrapIdeal_eq_span_of_eq_span k Q d hI (fun s hs ↦ ⟨d, hS s hs⟩)]
  apply le_antisymm
  · rw [TwoSidedIdeal.span_le]
    rintro y ⟨n, r, s, hs, hsn, hnr, rfl⟩
    have hproj := projGrade_of_mem_grade k Q (m := n) (hS s hs)
    have hproj' : projGrade k Q n s = s := by
      simpa only [ite_true] using projGrade_of_mem_grade k Q (m := n) hsn
    by_cases hdn : d = n
    · have hr0 : r = 0 := by omega
      subst hr0; exact TwoSidedIdeal.subset_span ⟨s, hs, rfl⟩
    · rw [ite_eq_right hdn] at hproj
      rw [← hproj', hproj, map_zero, map_zero]; exact TwoSidedIdeal.zero_mem _
  · rw [TwoSidedIdeal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    exact TwoSidedIdeal.subset_span ⟨d, 0, s, hs, hS s hs, Nat.le_refl d, rfl⟩

/-- **Low-degree unwrapping criterion**: if `I = TwoSidedIdeal.span S` is generated by homogeneous
elements `S` and `I_{d+1} ⊆ (kQ)_1 · I_d + I_d · (kQ)_1`, then `I^{(d+1)}` is already generated by
`τ^r(s^{(d+1)})` for generators `s ∈ S` of degree `n ≤ d` with `n + r ≤ d + 1`. -/
theorem unwrapIdeal_succ_eq_span_of_lower_deg_gen {I : TwoSidedIdeal (pathAlgebra k Q)}
    {S : Set (pathAlgebra k Q)} (hI : I = TwoSidedIdeal.span S)
    (hS : ∀ s ∈ S, ∃ n, s ∈ grade k Q n)
    (hdeg : ∀ f ∈ I, f ∈ grade k Q (d + 1) →
      f ∈ Submodule.span k
        {x : pathAlgebra k Q | ∃ a ∈ grade k Q 1, ∃ g ∈ I, g ∈ grade k Q d ∧
          (x = a * g ∨ x = g * a)}) :
    unwrapIdeal k Q (d + 1) I =
      TwoSidedIdeal.span
        {y | ∃ (n r : ℕ) (s : pathAlgebra k Q),
          s ∈ S ∧ n ≤ d ∧ s ∈ grade k Q n ∧ n + r ≤ d + 1 ∧
            y = shiftEndoPow k Q (d + 1) r (unwrapElement k Q (d + 1) s)} := by
  let J := TwoSidedIdeal.span
    {y | ∃ (n r : ℕ) (s : pathAlgebra k Q),
      s ∈ S ∧ n ≤ d ∧ s ∈ grade k Q n ∧ n + r ≤ d + 1 ∧
        y = shiftEndoPow k Q (d + 1) r (unwrapElement k Q (d + 1) s)}
  have hlow : ∀ g ∈ I, g ∈ grade k Q d → ∀ r,
      shiftEndoPow k Q (d + 1) r (unwrapElement k Q (d + 1) g) ∈ J := by
    intro g hgI hgd r; rw [hI] at hgI
    have hmem := shiftEndoPow_unwrapElement_projGrade_mem_of_span k Q (d + 1) hS (b := d)
      (J := J) (fun s hs m hmd hsm t hmt ↦
        TwoSidedIdeal.subset_span ⟨m, t, s, hs, hmd, hsm, hmt, rfl⟩)
      hgI d le_rfl r
    simpa only [projGrade_of_mem_grade k Q hgd, ite_true] using hmem
  have hspan_mem : ∀ z ∈ Submodule.span k
      {x : pathAlgebra k Q | ∃ a ∈ grade k Q 1, ∃ g ∈ I, g ∈ grade k Q d ∧
        (x = a * g ∨ x = g * a)}, ∀ c : k, unwrapElement k Q (d + 1) (c • z) ∈ J := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      intro c; obtain ⟨a, ha1, g, hgI, hgd, rfl | rfl⟩ := hx
      · rw [← smul_mul_assoc, unwrapElement_mul_of_mem_grade k Q (d + 1)
          (Submodule.smul_mem _ c ha1) hgd]
        exact J.mul_mem_left _ _ (hlow g hgI hgd 0)
      · rw [← mul_smul_comm, unwrapElement_mul_of_mem_grade k Q (d + 1) hgd
          (Submodule.smul_mem _ c ha1)]
        exact J.mul_mem_right _ _ (hlow g hgI hgd 1)
    | zero => intro _; simp
    | add _ _ _ _ ih₁ ih₂ => intro c; rw [smul_add, map_add]; exact J.add_mem (ih₁ c) (ih₂ c)
    | smul c' _ _ ih => intro c; rw [smul_comm, ← mul_smul]; exact ih (c' * c)
  apply le_antisymm
  · rw [unwrapIdeal_eq_span_of_eq_span k Q (d + 1) hI hS, TwoSidedIdeal.span_le]
    rintro y ⟨n, r, s, hs, hsn, hnr, rfl⟩
    by_cases hnd : n ≤ d
    · exact TwoSidedIdeal.subset_span ⟨n, r, s, hs, hnd, hsn, hnr, rfl⟩
    · have hn : n = d + 1 := by omega
      have hr : r = 0 := by omega
      subst hn hr
      have h1 := hspan_mem s (hdeg s (hI ▸ TwoSidedIdeal.subset_span hs) hsn) 1
      rw [one_smul] at h1
      exact h1
  · rw [TwoSidedIdeal.span_le]
    rintro y ⟨n, r, s, hs, _, hsn, _, rfl⟩
    exact shiftEndoPow_unwrapElement_mem_unwrapIdeal k Q (d + 1) r
      (hI ▸ TwoSidedIdeal.subset_span hs) hsn

end UnwrapIdeal

end PathAlgebra

end TauCeti

/-! ### Combinatorial quiver properties -/

namespace Quiver

section Combinatorics

variable (Q : Type u) [Quiver.{v} Q]

/-- The in-degree of a vertex `x` in `Q`: `Nat.card (Quiver.Costar x)`. -/
noncomputable def inDegree (x : Q) : ℕ := Nat.card (Quiver.Costar x)
/-- The out-degree of a vertex `x` in `Q`: `Nat.card (Quiver.Star x)`. -/
noncomputable def outDegree (x : Q) : ℕ := Nat.card (Quiver.Star x)

theorem inDegree_def (x : Q) : inDegree Q x = Nat.card (Quiver.Costar x) := (rfl)
theorem outDegree_def (x : Q) : outDegree Q x = Nat.card (Quiver.Star x) := (rfl)

/-- A quiver is balanced if every vertex has equal in-degree and out-degree. -/
def IsBalanced : Prop := ∀ x : Q, inDegree Q x = outDegree Q x
/-- A quiver is `r`-regular if every vertex has in-degree `r` and out-degree `r`. -/
def IsRegular (r : ℕ) : Prop := ∀ x : Q, inDegree Q x = r ∧ outDegree Q x = r
/-- A quiver has no isolated vertices if every vertex is incident to at least one arrow. -/
def HasNoIsolatedVertex : Prop := ∀ x : Q, Nonempty (Quiver.Star x) ∨ Nonempty (Quiver.Costar x)

theorem isBalanced_def : IsBalanced Q = ∀ x : Q, inDegree Q x = outDegree Q x := (rfl)
theorem isRegular_def (r : ℕ) :
    IsRegular Q r = ∀ x : Q, inDegree Q x = r ∧ outDegree Q x = r := (rfl)
theorem hasNoIsolatedVertex_def :
    HasNoIsolatedVertex Q = ∀ x : Q, Nonempty (Quiver.Star x) ∨ Nonempty (Quiver.Costar x) := (rfl)

@[simp, grind =] theorem isBalanced_iff :
    IsBalanced Q ↔ ∀ x : Q, inDegree Q x = outDegree Q x := Iff.rfl
@[simp, grind =] theorem isRegular_iff (r : ℕ) :
    IsRegular Q r ↔ ∀ x : Q, inDegree Q x = r ∧ outDegree Q x = r := Iff.rfl
@[simp, grind =] theorem hasNoIsolatedVertex_iff :
    HasNoIsolatedVertex Q ↔
      ∀ x : Q, Nonempty (Quiver.Star x) ∨ Nonempty (Quiver.Costar x) := Iff.rfl

/-- Every `r`-regular quiver is balanced. -/
theorem IsRegular.isBalanced {Q : Type u} [Quiver.{v} Q] {r : ℕ} (h : IsRegular Q r) :
    IsBalanced Q := fun x ↦ (h x).1.trans (h x).2.symm

/-- Every `r`-regular quiver with `r > 0` has no isolated vertices. -/
theorem IsRegular.hasNoIsolatedVertex {Q : Type u} [Quiver.{v} Q] {r : ℕ}
    (h : IsRegular Q r) (hr : 0 < r) : HasNoIsolatedVertex Q := fun x ↦
  Or.inl (Nat.card_pos_iff.mp (by rw [← outDegree_def, (h x).2]; exact hr)).1

/-- Every nontrivial strongly connected quiver has no isolated vertices. -/
theorem IsStronglyConnected.hasNoIsolatedVertex {Q : Type u} [Quiver.{v} Q] [Nontrivial Q]
    (h : IsStronglyConnected Q) : HasNoIsolatedVertex Q := by
  intro x; obtain ⟨y, hyx⟩ := exists_ne x; obtain ⟨p⟩ := h x y
  obtain ⟨z, e, _, _, _⟩ := (Path.length_ne_zero_iff_eq_comp p).mp
    fun h0 ↦ hyx (p.eq_of_length_zero h0).symm
  exact Or.inl ⟨⟨z, e⟩⟩

/-- Outgoing arrows from `Opposite.op x` in `Qᵒᵖ` correspond to incoming arrows into `x` in `Q`. -/
def starOpEquivCostar (x : Q) : Quiver.Star (Opposite.op x) ≃ Quiver.Costar x :=
  ⟨fun s ↦ ⟨Opposite.unop s.1, s.2.unop⟩, fun c ↦ ⟨Opposite.op c.1, c.2.op⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Incoming arrows into `Opposite.op x` in `Qᵒᵖ` correspond to outgoing arrows from `x` in `Q`. -/
def costarOpEquivStar (x : Q) : Quiver.Costar (Opposite.op x) ≃ Quiver.Star x :=
  ⟨fun c ↦ ⟨Opposite.unop c.1, c.2.unop⟩, fun s ↦ ⟨Opposite.op s.1, s.2.op⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem outDegree_op (x : Q) : outDegree Qᵒᵖ (Opposite.op x) = inDegree Q x :=
  Nat.card_congr (starOpEquivCostar Q x)
@[simp, grind =] theorem inDegree_op (x : Q) : inDegree Qᵒᵖ (Opposite.op x) = outDegree Q x :=
  Nat.card_congr (costarOpEquivStar Q x)

@[grind =] theorem isBalanced_op_iff : IsBalanced Qᵒᵖ ↔ IsBalanced Q :=
  ⟨fun h x ↦ by have hx := h (Opposite.op x); rw [inDegree_op, outDegree_op] at hx; exact hx.symm,
    fun h ⟨x⟩ ↦ by rw [inDegree_op, outDegree_op]; exact (h x).symm⟩

@[grind =] theorem isRegular_op_iff (r : ℕ) : IsRegular Qᵒᵖ r ↔ IsRegular Q r :=
  ⟨fun h x ↦ by
      have hx := h (Opposite.op x); rw [inDegree_op, outDegree_op] at hx; exact ⟨hx.2, hx.1⟩,
    fun h ⟨x⟩ ↦ by rw [inDegree_op, outDegree_op]; exact ⟨(h x).2, (h x).1⟩⟩

@[grind =] theorem hasNoIsolatedVertex_op_iff :
    HasNoIsolatedVertex Qᵒᵖ ↔ HasNoIsolatedVertex Q :=
  ⟨fun h x ↦ (h (Opposite.op x)).elim
      (fun hs ↦ Or.inr (hs.map (starOpEquivCostar Q x)))
      (fun hc ↦ Or.inl (hc.map (costarOpEquivStar Q x))),
    fun h ⟨x⟩ ↦ (h x).elim
      (fun hs ↦ Or.inr (hs.map (costarOpEquivStar Q x).symm))
      (fun hc ↦ Or.inl (hc.map (starOpEquivCostar Q x).symm))⟩

@[grind =] theorem isStronglyConnected_op_iff :
    IsStronglyConnected Qᵒᵖ ↔ IsStronglyConnected Q :=
  ⟨fun h i j ↦ let ⟨p⟩ := h (Opposite.op j) (Opposite.op i); ⟨TauCeti.Quiver.Path.ofOpPath p⟩,
    fun h ⟨i⟩ ⟨j⟩ ↦ let ⟨p⟩ := h j i; ⟨TauCeti.Quiver.Path.toOpPath p⟩⟩

end Combinatorics

end Quiver

/-! ### Cyclic McKay quivers -/

namespace TauCeti

open _root_.Quiver

/-- The cyclic McKay quiver associated to `w : ι → ZMod n`: vertices are `ZMod n` and arrows from
`i` to `j` are indices `a : ι` satisfying `i + w a = j`. -/
@[ext]
structure CyclicMcKayQuiver (n : ℕ) [NeZero n] {ι : Type u} (w : ι → ZMod n) : Type where
  /-- The underlying residue class in `ZMod n`. -/
  val : ZMod n

instance {n : ℕ} [NeZero n] {ι : Type u} {w : ι → ZMod n} :
    DecidableEq (CyclicMcKayQuiver n w)
  | ⟨a⟩, ⟨b⟩ => decidable_of_iff (a = b) ⟨fun h ↦ h ▸ rfl, fun h ↦ by cases h; rfl⟩

namespace CyclicMcKayQuiver

/-- Equivalence between vertices of `CyclicMcKayQuiver n w` and `ZMod n`. -/
@[expose, simps] def equivZMod (n : ℕ) [NeZero n] {ι : Type u} (w : ι → ZMod n) :
    CyclicMcKayQuiver n w ≃ ZMod n := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable {n : ℕ} [NeZero n] {ι : Type u} {w : ι → ZMod n}

instance : Fintype (CyclicMcKayQuiver n w) := Fintype.ofEquiv (ZMod n) (equivZMod n w).symm
instance : Quiver.{u} (CyclicMcKayQuiver n w) where
  Hom u v := {a : ι // u.val + w a = v.val}

/-- The arrow `i ⟶ i + w a` in `CyclicMcKayQuiver n w` indexed by `a : ι`. -/
@[expose] def arrow (i : ZMod n) (a : ι) :
    (mk i : CyclicMcKayQuiver n w) ⟶ mk (i + w a) := ⟨a, rfl⟩

theorem arrow_def (i : ZMod n) (a : ι) :
    arrow (w := w) i a = (⟨a, rfl⟩ : (mk i : CyclicMcKayQuiver n w) ⟶ mk (i + w a)) := (rfl)

/-- Outgoing arrows from any vertex `u` of `CyclicMcKayQuiver n w` are in bijection with `ι`. -/
def starEquiv (u : CyclicMcKayQuiver n w) : Quiver.Star u ≃ ι where
  toFun s := s.2.val
  invFun a := ⟨mk (u.val + w a), ⟨a, rfl⟩⟩
  left_inv := by rintro ⟨⟨v⟩, a, h⟩; dsimp only at h; subst h; rfl
  right_inv _ := rfl

/-- Incoming arrows into any vertex `v` of `CyclicMcKayQuiver n w` are in bijection with `ι`. -/
def costarEquiv (v : CyclicMcKayQuiver n w) : Quiver.Costar v ≃ ι where
  toFun c := c.2.val
  invFun a := ⟨mk (v.val - w a), ⟨a, sub_add_cancel v.val (w a)⟩⟩
  left_inv := by
    rintro ⟨⟨u⟩, a, h⟩; have hu : u = v.val - w a := eq_sub_of_add_eq h; subst hu; rfl
  right_inv _ := rfl

end CyclicMcKayQuiver

@[simp, grind =] theorem outDegree_cyclicMcKayQuiver {n : ℕ} [NeZero n] {ι : Type u}
    (w : ι → ZMod n) (u : CyclicMcKayQuiver n w) :
    _root_.Quiver.outDegree (CyclicMcKayQuiver n w) u = Nat.card ι :=
  Nat.card_congr (CyclicMcKayQuiver.starEquiv u)

@[simp, grind =] theorem inDegree_cyclicMcKayQuiver {n : ℕ} [NeZero n] {ι : Type u}
    (w : ι → ZMod n) (v : CyclicMcKayQuiver n w) :
    _root_.Quiver.inDegree (CyclicMcKayQuiver n w) v = Nat.card ι :=
  Nat.card_congr (CyclicMcKayQuiver.costarEquiv v)

/-- Every cyclic McKay quiver `CyclicMcKayQuiver n w` is `Nat.card ι`-regular. -/
theorem isRegular_cyclicMcKayQuiver {n : ℕ} [NeZero n] {ι : Type u} (w : ι → ZMod n) :
    _root_.Quiver.IsRegular (CyclicMcKayQuiver n w) (Nat.card ι) :=
  fun _ ↦ ⟨inDegree_cyclicMcKayQuiver w _, outDegree_cyclicMcKayQuiver w _⟩

/-- Every cyclic McKay quiver `CyclicMcKayQuiver n w` is balanced. -/
theorem isBalanced_cyclicMcKayQuiver {n : ℕ} [NeZero n] {ι : Type u} (w : ι → ZMod n) :
    _root_.Quiver.IsBalanced (CyclicMcKayQuiver n w) :=
  (isRegular_cyclicMcKayQuiver w).isBalanced

/-- **Strong connectivity criterion for cyclic McKay quivers**: `CyclicMcKayQuiver n w` is
strongly connected if and only if `Set.range w` generates `ZMod n` as an additive group. -/
theorem isStronglyConnected_cyclicMcKayQuiver_iff {n : ℕ} [NeZero n] {ι : Type u}
    (w : ι → ZMod n) :
    _root_.Quiver.IsStronglyConnected (CyclicMcKayQuiver n w) ↔
      AddSubgroup.closure (Set.range w) = ⊤ := by
  constructor
  · intro hconn; rw [eq_top_iff]; intro g _; obtain ⟨p⟩ := hconn ⟨0⟩ ⟨g⟩
    have hdiff : ∀ {u v : CyclicMcKayQuiver n w}, Path u v →
        v.val - u.val ∈ AddSubgroup.closure (Set.range w) := by
      intro u v q
      induction q with
      | nil => simp
      | @cons mid v' _ e ih =>
        obtain ⟨a, ha⟩ := e
        have hstep : v'.val - u.val = (mid.val - u.val) + w a := by rw [← ha]; ring
        rw [hstep]
        exact (AddSubgroup.closure _).add_mem ih (AddSubgroup.subset_closure ⟨a, rfl⟩)
    simpa using hdiff p
  · intro htop u v
    let S : Set (ZMod n) := {g | ∀ x : CyclicMcKayQuiver n w, Nonempty (Path x ⟨x.val + g⟩)}
    have hzero : (0 : ZMod n) ∈ S := fun x ↦ by simpa using (⟨Path.nil⟩ : Nonempty (Path x x))
    have hadd : ∀ {g₁ g₂ : ZMod n}, g₁ ∈ S → g₂ ∈ S → g₁ + g₂ ∈ S := by
      intro g₁ g₂ h₁ h₂ x; obtain ⟨p₁⟩ := h₁ x; obtain ⟨p₂⟩ := h₂ ⟨x.val + g₁⟩
      exact ⟨(by ext; exact add_assoc x.val g₁ g₂ :
        (⟨x.val + g₁ + g₂⟩ : CyclicMcKayQuiver n w) = ⟨x.val + (g₁ + g₂)⟩) ▸ p₁.comp p₂⟩
    have hnsmul : ∀ (m : ℕ) {g : ZMod n}, g ∈ S → m • g ∈ S := fun m g hg ↦ by
      induction m with
      | zero => simpa using hzero
      | succ _ ih => rw [succ_nsmul]; exact hadd ih hg
    let H : AddSubgroup (ZMod n) :=
      { carrier := S, zero_mem' := hzero, add_mem' := hadd
        neg_mem' := fun {g} hg ↦ by
          have hng : ((n - 1 : ℕ) • g) = -g := eq_neg_of_add_eq_zero_left
            (by rw [← succ_nsmul, Nat.sub_add_cancel (NeZero.pos n)]; simp)
          rw [← hng]; exact hnsmul (n - 1) hg }
    have hle : AddSubgroup.closure (Set.range w) ≤ H := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨a, rfl⟩ x; exact ⟨(CyclicMcKayQuiver.arrow x.val a).toPath⟩
    obtain ⟨p⟩ := hle (htop.symm ▸ trivial : v.val - u.val ∈ _) u
    exact ⟨(by ext; exact add_sub_cancel u.val v.val :
      (⟨u.val + (v.val - u.val)⟩ : CyclicMcKayQuiver n w) = v) ▸ p⟩

/-! ### Non-vacuity, separation, and unwrapping computation witnesses -/

section Witnesses

/-- `AuxiliaryQuiver Quiver.OneLoop d` has `d + 1` vertices and `d` arrows. -/
theorem card_auxiliaryQuiver_oneLoop (d : ℕ) :
    Fintype.card (AuxiliaryQuiver Quiver.OneLoop d) = d + 1 ∧
      Nat.card (Σ u v : AuxiliaryQuiver Quiver.OneLoop d, u ⟶ v) = d := by
  refine ⟨by simp, ?_⟩
  have e : (Σ s t : Quiver.OneLoop, s ⟶ t) ≃ Unit :=
    ⟨fun _ ↦ (), fun _ ↦ ⟨Quiver.OneLoop.vertex, Quiver.OneLoop.vertex, Quiver.OneLoop.loop⟩,
      fun ⟨s, t, a⟩ ↦ by cases s; cases t; cases a; rfl, fun _ ↦ rfl⟩
  rw [Nat.card_congr (AuxiliaryQuiver.arrowEquiv Quiver.OneLoop d),
    Nat.card_congr (Equiv.prodCongr (Equiv.refl (Fin d)) e), Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_unique, mul_one]

/-- Positive witness: the nontrivial 2-vertex quantum-plane cyclic McKay quiver is `2`-regular,
balanced, strongly connected, and has no isolated vertices. -/
theorem quantumPlaneMcKayQuiver_witness :
    let Q := CyclicMcKayQuiver 2 (![0, 1] : Fin 2 → ZMod 2)
    Nontrivial Q ∧ _root_.Quiver.IsRegular Q 2 ∧ _root_.Quiver.IsBalanced Q ∧
      _root_.Quiver.IsStronglyConnected Q ∧ _root_.Quiver.HasNoIsolatedVertex Q := by
  intro Q
  have hreg : _root_.Quiver.IsRegular Q 2 := by
    convert isRegular_cyclicMcKayQuiver (![0, 1] : Fin 2 → ZMod 2)
    simp
  have hsc : _root_.Quiver.IsStronglyConnected Q := by
    rw [isStronglyConnected_cyclicMcKayQuiver_iff, eq_top_iff]; intro g _
    have h1 : (1 : ZMod 2) ∈ AddSubgroup.closure (Set.range (![0, 1] : Fin 2 → ZMod 2)) :=
      AddSubgroup.subset_closure ⟨1, rfl⟩
    fin_cases g
    · exact (AddSubgroup.closure _).zero_mem
    · exact h1
  exact ⟨⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩, hreg, hreg.isBalanced, hsc, hreg.hasNoIsolatedVertex (by omega)⟩

/-- Negative witnesses: the nontrivial quiver `PathQuiver 1` (`0 ⟶ 1`) is neither balanced, nor
`r`-regular, nor strongly connected; `Quiver.Empty (Fin 2)` has isolated vertices; and
`CyclicMcKayQuiver 2 ![0]` is `1`-regular yet not strongly connected. -/
theorem negative_quiver_witnesses (r : ℕ) :
    Nontrivial (PathQuiver 1) ∧ ¬ _root_.Quiver.IsBalanced (PathQuiver 1) ∧
      ¬ _root_.Quiver.IsRegular (PathQuiver 1) r ∧
      ¬ _root_.Quiver.IsStronglyConnected (PathQuiver 1) ∧
      ¬ _root_.Quiver.HasNoIsolatedVertex (_root_.Quiver.Empty (Fin 2)) ∧
      ¬ _root_.Quiver.IsStronglyConnected (CyclicMcKayQuiver 2 (![0] : Fin 1 → ZMod 2)) := by
  have hnb : ¬ _root_.Quiver.IsBalanced (PathQuiver 1) := fun h ↦ by
    have h0 := h ⟨0⟩
    have hin : _root_.Quiver.inDegree (PathQuiver 1) ⟨0⟩ = 0 := by
      rw [_root_.Quiver.inDegree_def, Nat.card_eq_zero]
      exact Or.inl ⟨fun c ↦ by have := c.2.down; simp at this⟩
    have hout : _root_.Quiver.outDegree (PathQuiver 1) ⟨0⟩ = 1 := by
      rw [_root_.Quiver.outDegree_def]
      have e : _root_.Quiver.Star (⟨0⟩ : PathQuiver 1) ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ ⟨⟨1⟩, PathQuiver.step (0 : Fin 1)⟩, by
          rintro ⟨⟨j⟩, ⟨hj⟩⟩; have hj1 : j = 1 := Fin.ext (by simpa using hj.symm); subst hj1; rfl,
          fun _ ↦ rfl⟩
      rw [Nat.card_congr e, Nat.card_unique]
    omega
  have hnsc : ¬ _root_.Quiver.IsStronglyConnected (PathQuiver 1) := fun h ↦ by
    obtain ⟨p⟩ := h ⟨1⟩ ⟨0⟩
    have hmono : ∀ {a b : PathQuiver 1}, Path a b → a.toFin.val ≤ b.toFin.val := by
      intro a b q; induction q with
      | nil => exact le_rfl
      | cons _ e ih => have := e.down; omega
    have := hmono p; simp at this
  refine ⟨⟨⟨⟨0⟩, ⟨1⟩, by decide⟩⟩, hnb, fun h ↦ hnb h.isBalanced, hnsc,
    fun h ↦ by rcases h (0 : Fin 2) with ⟨⟨_, e⟩⟩ | ⟨⟨_, e⟩⟩ <;> exact e.elim, ?_⟩
  rw [isStronglyConnected_cyclicMcKayQuiver_iff]; intro htop
  have hle : AddSubgroup.closure (Set.range (![0] : Fin 1 → ZMod 2)) ≤ ⊥ := by
    rw [AddSubgroup.closure_le]; rintro _ ⟨i, rfl⟩; fin_cases i; rfl
  exact one_ne_zero (hle (htop.symm ▸ trivial : (1 : ZMod 2) ∈ _))

/-- Concrete unwrapping computation witness (`eg.path_unwrap`): on the 2-vertex quantum-plane
McKay quiver with `y₁ : 0 ⟶ 1` and `x₂ : 1 ⟶ 1`, `(x₂ * y₁)^{(2)} = x₂^{(2)} * y₁^{(1)}`
with `τ((x₂ * y₁)^{(2)}) = 0`, and `τ((x₂ * y₁)^{(3)}) = x₂^{(3)} * y₁^{(2)}`. -/
theorem unwrapElement_quantumPlane_two (k : Type w) [CommSemiring k] :
    let Q := CyclicMcKayQuiver 2 (![0, 1] : Fin 2 → ZMod 2)
    let y₁ : (⟨0⟩ : Q) ⟶ ⟨1⟩ := ⟨1, by decide⟩
    let x₂ : (⟨1⟩ : Q) ⟶ ⟨1⟩ := ⟨0, by decide⟩
    PathAlgebra.unwrapElement k Q 2 (PathAlgebra.ofArrow x₂ * PathAlgebra.ofArrow y₁) =
      PathAlgebra.ofArrow (auxArrow (d := 2) ⟨1, by omega⟩ x₂) *
        PathAlgebra.ofArrow (auxArrow (d := 2) ⟨0, by omega⟩ y₁) ∧
    PathAlgebra.shiftEndo k Q 2
      (PathAlgebra.unwrapElement k Q 2 (PathAlgebra.ofArrow x₂ * PathAlgebra.ofArrow y₁)) = 0 ∧
    PathAlgebra.shiftEndo k Q 3
      (PathAlgebra.unwrapElement k Q 3 (PathAlgebra.ofArrow x₂ * PathAlgebra.ofArrow y₁)) =
      PathAlgebra.ofArrow (auxArrow (d := 3) ⟨2, by omega⟩ x₂) *
        PathAlgebra.ofArrow (auxArrow (d := 3) ⟨1, by omega⟩ y₁) := by
  intro Q y₁ x₂
  have h2 : PathAlgebra.unwrapElement k Q 2 (PathAlgebra.ofArrow x₂ * PathAlgebra.ofArrow y₁) =
      PathAlgebra.ofArrow (auxArrow (d := 2) ⟨1, by omega⟩ x₂) *
        PathAlgebra.ofArrow (auxArrow (d := 2) ⟨0, by omega⟩ y₁) := by
    rw [PathAlgebra.unwrapElement_mul_of_mem_grade k Q 2
      (PathAlgebra.ofArrow_mem_grade_one x₂) (PathAlgebra.ofArrow_mem_grade_one y₁),
      PathAlgebra.shiftEndoPow_one, PathAlgebra.unwrapElement_ofArrow k Q 2 (by omega) x₂,
      PathAlgebra.unwrapElement_ofArrow k Q 2 (by omega) y₁,
      PathAlgebra.shiftEndo_ofArrow_of_lt k Q 2 (by decide) x₂]
  have h3 : PathAlgebra.unwrapElement k Q 3 (PathAlgebra.ofArrow x₂ * PathAlgebra.ofArrow y₁) =
      PathAlgebra.ofArrow (auxArrow (d := 3) ⟨1, by omega⟩ x₂) *
        PathAlgebra.ofArrow (auxArrow (d := 3) ⟨0, by omega⟩ y₁) := by
    rw [PathAlgebra.unwrapElement_mul_of_mem_grade k Q 3
      (PathAlgebra.ofArrow_mem_grade_one x₂) (PathAlgebra.ofArrow_mem_grade_one y₁),
      PathAlgebra.shiftEndoPow_one, PathAlgebra.unwrapElement_ofArrow k Q 3 (by omega) x₂,
      PathAlgebra.unwrapElement_ofArrow k Q 3 (by omega) y₁,
      PathAlgebra.shiftEndo_ofArrow_of_lt k Q 3 (by decide) x₂]
  refine ⟨h2, ?_, ?_⟩
  · rw [h2, map_mul, PathAlgebra.shiftEndo_ofArrow_of_eq k Q 2 rfl x₂, zero_mul]
  · rw [h3, map_mul, PathAlgebra.shiftEndo_ofArrow_of_lt k Q 3 (by decide) x₂,
      PathAlgebra.shiftEndo_ofArrow_of_lt k Q 3 (by decide) y₁]

end Witnesses

end TauCeti
