module

public import Mathlib.Combinatorics.Configuration

/-!
# Partial Linear Configurations, Morphisms, Polarities, and Tactical Regularity

This module develops partial linear configurations, bundled incidence isomorphisms, collineation
groups, correlations and polarities, and tactical/symmetric degree regularity on `(P, L)` with
`[Membership P L]`, extending `Mathlib.Combinatorics.Configuration`.

## Main declarations

- `Configuration.PartialLinear`: partial linear incidence axiom (`eq_or_eq`) and `Dual` symmetry.
- `Configuration.Iso`, `Configuration.Collineation`: bundled incidence isomorphisms, flag subtype
  equivalences, structure transport (`ProjectivePlane`, `order_eq`), and automorphism `Group`.
- `Configuration.IsPolarity`, `Configuration.IsAbsolutePoint`, `Configuration.IsAbsoluteLine`:
  polarities, `IsPolarity.absoluteEquiv`, and unique absolute flags under `PartialLinear`.
- `Configuration.IsPointRegular`, `Configuration.IsLineRegular`, `Configuration.IsTactical`,
  `Configuration.IsSymmetricConfig`: double-counting, point lower bound `IsTactical.card_points_ge`,
  sharp equality `IsTactical.card_points_eq_iff`, and `ProjectivePlane.instIsSymmetricConfig`.
- `Configuration.CyclicLine`, `Configuration.fanoPolarity`: cyclic difference configurations and
  concrete `[Nontrivial]` witnesses on `ZMod 4`, `ZMod 7`, and `Fin 3` / `Fin 2`.

## References

* Ryan McCulloch, *Incidence Gain Graphs and Generalized Quadrangles*, arXiv:2502.01805 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Configuration

namespace Dual

/-- Canonical equivalence from a carrier to its `Configuration.Dual` type synonym. -/
def toDual {α : Type*} : α ≃ Dual α := Equiv.refl α

/-- Canonical equivalence from `Configuration.Dual` back to the underlying carrier. -/
def ofDual {α : Type*} : Dual α ≃ α := Equiv.refl α

/-- Definitional unfolding of `Configuration.Dual.toDual`. -/
lemma toDual_def {α : Type*} : (toDual : α ≃ Dual α) = Equiv.refl α := rfl

/-- Definitional unfolding of `Configuration.Dual.ofDual`. -/
lemma ofDual_def {α : Type*} : (ofDual : Dual α ≃ α) = Equiv.refl α := rfl

/-- The inverse of `Configuration.Dual.toDual` is `Configuration.Dual.ofDual`. -/
@[simp, grind =] lemma toDual_symm {α : Type*} :
    (toDual (α := α)).symm = ofDual := rfl

/-- The inverse of `Configuration.Dual.ofDual` is `Configuration.Dual.toDual`. -/
@[simp, grind =] lemma ofDual_symm {α : Type*} :
    (ofDual (α := α)).symm = toDual := rfl

/-- `ofDual` is a left inverse to `toDual`. -/
@[simp, grind =] lemma ofDual_toDual {α : Type*} (x : α) :
    ofDual (toDual x) = x := rfl

/-- `toDual` is a left inverse to `ofDual`. -/
@[simp, grind =] lemma toDual_ofDual {α : Type*} (x : Dual α) :
    toDual (ofDual x) = x := rfl

/-- Dual incidence expressed via `Configuration.Dual.toDual`. -/
@[simp, grind =] lemma mem_toDual {P L : Type*} [Membership P L] {p : P} {l : L} :
    toDual l ∈ toDual p ↔ p ∈ l := Iff.rfl

/-- Dual incidence expressed via `Configuration.Dual.ofDual`. -/
@[simp, grind =] lemma ofDual_mem {P L : Type*} [Membership P L] {l : Dual L} {p : Dual P} :
    ofDual p ∈ ofDual l ↔ l ∈ p := Iff.rfl

end Dual

section PartialLinear
/-- A point-line configuration `(P, L)` is *partial linear* if any two distinct points lie on at
most one common line (equivalently, any two distinct lines intersect in at most one point). -/
class PartialLinear (P L : Type*) [Membership P L] : Prop where
  /-- Fourfold incidence implies coincidence of the two points or coincidence of the two lines. -/
  eq_or_eq : ∀ {p₁ p₂ : P} {l₁ l₂ : L},
    p₁ ∈ l₁ → p₂ ∈ l₁ → p₁ ∈ l₂ → p₂ ∈ l₂ → p₁ = p₂ ∨ l₁ = l₂

variable {P L : Type*} [Membership P L]

/-- Explicit characterization of `Configuration.PartialLinear`. -/
@[simp, grind =] lemma partialLinear_iff :
    PartialLinear P L ↔ ∀ {p₁ p₂ : P} {l₁ l₂ : L},
      p₁ ∈ l₁ → p₂ ∈ l₁ → p₁ ∈ l₂ → p₂ ∈ l₂ → p₁ = p₂ ∨ l₁ = l₂ :=
  ⟨fun h ↦ h.eq_or_eq, fun h ↦ ⟨h⟩⟩

/-- Two lines sharing two distinct points in a partial linear configuration are equal. -/
lemma PartialLinear.eq_of_ne_point [PartialLinear P L] {p₁ p₂ : P} {l₁ l₂ : L} (hne : p₁ ≠ p₂)
    (h₁₁ : p₁ ∈ l₁) (h₂₁ : p₂ ∈ l₁) (h₁₂ : p₁ ∈ l₂) (h₂₂ : p₂ ∈ l₂) : l₁ = l₂ :=
  (PartialLinear.eq_or_eq h₁₁ h₂₁ h₁₂ h₂₂).resolve_left hne

/-- Two points lying on two distinct lines in a partial linear configuration are equal. -/
lemma PartialLinear.eq_of_ne_line [PartialLinear P L] {p₁ p₂ : P} {l₁ l₂ : L} (hne : l₁ ≠ l₂)
    (h₁₁ : p₁ ∈ l₁) (h₂₁ : p₂ ∈ l₁) (h₁₂ : p₁ ∈ l₂) (h₂₂ : p₂ ∈ l₂) : p₁ = p₂ :=
  (PartialLinear.eq_or_eq h₁₁ h₂₁ h₁₂ h₂₂).resolve_right hne

/-- Through two distinct points in a partial linear configuration there is at most one line. -/
lemma PartialLinear.subsingleton_linesThrough [PartialLinear P L] {p₁ p₂ : P} (hne : p₁ ≠ p₂) :
    Subsingleton {l : L // p₁ ∈ l ∧ p₂ ∈ l} :=
  ⟨fun l₁ l₂ ↦
    Subtype.ext
    (PartialLinear.eq_of_ne_point hne l₁.property.1 l₁.property.2 l₂.property.1 l₂.property.2)⟩

/-- On two distinct lines in a partial linear configuration there is at most one common point. -/
lemma PartialLinear.subsingleton_pointsOn [PartialLinear P L] {l₁ l₂ : L} (hne : l₁ ≠ l₂) :
    Subsingleton {p : P // p ∈ l₁ ∧ p ∈ l₂} :=
  ⟨fun p₁ p₂ ↦
    Subtype.ext
    (PartialLinear.eq_of_ne_line hne p₁.property.1 p₂.property.1 p₁.property.2 p₂.property.2)⟩

/-- Every `Configuration.Nondegenerate` configuration is partial linear. -/
instance instPartialLinearOfNondegenerate [Nondegenerate P L] : PartialLinear P L where
  eq_or_eq := Nondegenerate.eq_or_eq

namespace Dual
/-- The dual of a partial linear configuration is partial linear. -/
instance instPartialLinear [PartialLinear P L] : PartialLinear (Dual L) (Dual P) where
  eq_or_eq h₁ h₂ h₃ h₄ := (PartialLinear.eq_or_eq (P := P) (L := L) h₁ h₃ h₂ h₄).symm
end Dual

end PartialLinear

/-- A bundled incidence isomorphism between two point-line configurations `(P₁, L₁)` and
`(P₂, L₂)`. -/
structure Iso (P₁ L₁ P₂ L₂ : Type*) [Membership P₁ L₁] [Membership P₂ L₂] where
  /-- Underlying bijection on points. -/
  pointEquiv : P₁ ≃ P₂
  /-- Underlying bijection on lines. -/
  lineEquiv : L₁ ≃ L₂
  /-- Preservation and reflection of point-line incidence. -/
  mem_iff' : ∀ {p : P₁} {l : L₁}, pointEquiv p ∈ lineEquiv l ↔ p ∈ l

namespace Iso
variable {P₁ L₁ P₂ L₂ P₃ L₃ : Type*}
  [Membership P₁ L₁] [Membership P₂ L₂] [Membership P₃ L₃]

/-- Two incidence isomorphisms are equal if their point and line equivalences coincide. -/
@[ext (iff := false)]
theorem ext {x y : Iso P₁ L₁ P₂ L₂} (hp : x.pointEquiv = y.pointEquiv)
    (hl : x.lineEquiv = y.lineEquiv) : x = y := by
  cases x; cases y; congr

/-- Two incidence isomorphisms are equal if and only if their point and line equivalences
coincide. -/
theorem ext_iff {x y : Iso P₁ L₁ P₂ L₂} :
    x = y ↔ x.pointEquiv = y.pointEquiv ∧ x.lineEquiv = y.lineEquiv :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hp, hl⟩ ↦ ext hp hl⟩

/-- An incidence isomorphism preserves and reflects point-line incidence. -/
@[simp, grind =] lemma mem_iff (e : Iso P₁ L₁ P₂ L₂) {p : P₁} {l : L₁} :
    e.pointEquiv p ∈ e.lineEquiv l ↔ p ∈ l := e.mem_iff'

/-- Incidence with the image line `e.lineEquiv l` reduces via `e.pointEquiv.symm`. -/
lemma mem_lineEquiv_iff (e : Iso P₁ L₁ P₂ L₂) {p : P₂} {l : L₁} :
    p ∈ e.lineEquiv l ↔ e.pointEquiv.symm p ∈ l := by rw [← e.mem_iff, Equiv.apply_symm_apply]

/-- Incidence of `e.pointEquiv.symm p` with `l` is equivalent to `p ∈ e.lineEquiv l`. -/
lemma pointEquiv_symm_mem_iff (e : Iso P₁ L₁ P₂ L₂) {p : P₂} {l : L₁} :
    e.pointEquiv.symm p ∈ l ↔ p ∈ e.lineEquiv l := e.mem_lineEquiv_iff.symm

/-- Incidence of `e.pointEquiv p` with `l` reduces via `e.lineEquiv.symm`. -/
lemma pointEquiv_mem_iff (e : Iso P₁ L₁ P₂ L₂) {p : P₁} {l : L₂} :
    e.pointEquiv p ∈ l ↔ p ∈ e.lineEquiv.symm l := by rw [← e.mem_iff, Equiv.apply_symm_apply]

variable (P₁ L₁) in
/-- Identity incidence isomorphism on `(P₁, L₁)`. -/
def refl : Iso P₁ L₁ P₁ L₁ := ⟨Equiv.refl P₁, Equiv.refl L₁, Iff.rfl⟩

variable (P₁ L₁) in
/-- Definitional unfolding of `Configuration.Iso.refl`. -/
lemma refl_def : refl P₁ L₁ = ⟨Equiv.refl P₁, Equiv.refl L₁, Iff.rfl⟩ := rfl

/-- The point bijection of `Configuration.Iso.refl` is `Equiv.refl`. -/
@[simp, grind =] lemma refl_pointEquiv : (refl P₁ L₁).pointEquiv = Equiv.refl P₁ := rfl

/-- The line bijection of `Configuration.Iso.refl` is `Equiv.refl`. -/
@[simp, grind =] lemma refl_lineEquiv : (refl P₁ L₁).lineEquiv = Equiv.refl L₁ := rfl

/-- Inverse incidence isomorphism. -/
def symm (e : Iso P₁ L₁ P₂ L₂) : Iso P₂ L₂ P₁ L₁ where
  pointEquiv := e.pointEquiv.symm
  lineEquiv := e.lineEquiv.symm
  mem_iff' {p l} := by rw [← e.mem_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Definitional unfolding of `Configuration.Iso.symm`. -/
lemma symm_def (e : Iso P₁ L₁ P₂ L₂) :
    e.symm = ⟨e.pointEquiv.symm, e.lineEquiv.symm, e.symm.mem_iff'⟩ := rfl

/-- The point bijection of `e.symm` is `e.pointEquiv.symm`. -/
@[simp, grind =] lemma symm_pointEquiv (e : Iso P₁ L₁ P₂ L₂) :
    e.symm.pointEquiv = e.pointEquiv.symm := rfl

/-- The line bijection of `e.symm` is `e.lineEquiv.symm`. -/
@[simp, grind =] lemma symm_lineEquiv (e : Iso P₁ L₁ P₂ L₂) :
    e.symm.lineEquiv = e.lineEquiv.symm := rfl

/-- Taking the inverse incidence isomorphism twice recovers the original isomorphism. -/
@[simp, grind =] lemma symm_symm (e : Iso P₁ L₁ P₂ L₂) : e.symm.symm = e := rfl

/-- The inverse of the identity incidence isomorphism is the identity. -/
@[simp, grind =] lemma refl_symm : (refl P₁ L₁).symm = refl P₁ L₁ := rfl

/-- Composition of incidence isomorphisms (diagrammatic order, matching `Equiv.trans`). -/
def trans (e₁ : Iso P₁ L₁ P₂ L₂) (e₂ : Iso P₂ L₂ P₃ L₃) : Iso P₁ L₁ P₃ L₃ :=
  ⟨e₁.pointEquiv.trans e₂.pointEquiv, e₁.lineEquiv.trans e₂.lineEquiv, e₂.mem_iff.trans e₁.mem_iff⟩

/-- Definitional unfolding of `Configuration.Iso.trans`. -/
lemma trans_def (e₁ : Iso P₁ L₁ P₂ L₂) (e₂ : Iso P₂ L₂ P₃ L₃) :
    e₁.trans e₂ = ⟨e₁.pointEquiv.trans e₂.pointEquiv, e₁.lineEquiv.trans e₂.lineEquiv,
      (e₁.trans e₂).mem_iff'⟩ := rfl

/-- The point bijection of `e₁.trans e₂` is `e₁.pointEquiv.trans e₂.pointEquiv`. -/
@[simp, grind =] lemma trans_pointEquiv (e₁ : Iso P₁ L₁ P₂ L₂) (e₂ : Iso P₂ L₂ P₃ L₃) :
    (e₁.trans e₂).pointEquiv = e₁.pointEquiv.trans e₂.pointEquiv := rfl

/-- The line bijection of `e₁.trans e₂` is `e₁.lineEquiv.trans e₂.lineEquiv`. -/
@[simp, grind =] lemma trans_lineEquiv (e₁ : Iso P₁ L₁ P₂ L₂) (e₂ : Iso P₂ L₂ P₃ L₃) :
    (e₁.trans e₂).lineEquiv = e₁.lineEquiv.trans e₂.lineEquiv := rfl

/-- Postcomposing an incidence isomorphism with `Iso.refl` leaves it unchanged. -/
@[simp, grind =] lemma trans_refl (e : Iso P₁ L₁ P₂ L₂) : e.trans (refl P₂ L₂) = e := by ext <;> rfl

/-- Precomposing an incidence isomorphism with `Iso.refl` leaves it unchanged. -/
@[simp, grind =] lemma refl_trans (e : Iso P₁ L₁ P₂ L₂) : (refl P₁ L₁).trans e = e := by ext <;> rfl

/-- Composing `e.symm` followed by `e` gives the identity on `(P₂, L₂)`. -/
@[simp, grind =] lemma symm_trans_self (e : Iso P₁ L₁ P₂ L₂) : e.symm.trans e = refl P₂ L₂ := by
  ext <;> simp

/-- Composing `e` followed by `e.symm` gives the identity on `(P₁, L₁)`. -/
@[simp, grind =] lemma self_trans_symm (e : Iso P₁ L₁ P₂ L₂) : e.trans e.symm = refl P₁ L₁ := by
  ext <;> simp

/-- Associativity of composition of incidence isomorphisms. -/
lemma trans_assoc {P₄ L₄ : Type*} [Membership P₄ L₄]
    (e₁ : Iso P₁ L₁ P₂ L₂) (e₂ : Iso P₂ L₂ P₃ L₃) (e₃ : Iso P₃ L₃ P₄ L₄) :
    (e₁.trans e₂).trans e₃ = e₁.trans (e₂.trans e₃) := by ext <;> rfl

/-- The inverse of a composite incidence isomorphism reverses the order of factors. -/
@[simp, grind =] lemma trans_symm (e₁ : Iso P₁ L₁ P₂ L₂) (e₂ : Iso P₂ L₂ P₃ L₃) :
    (e₁.trans e₂).symm = e₂.symm.trans e₁.symm := by ext <;> rfl

/-- Induced incidence isomorphism between the dual configurations. -/
def dual (e : Iso P₁ L₁ P₂ L₂) : Iso (Dual L₁) (Dual P₁) (Dual L₂) (Dual P₂) :=
  ⟨Dual.ofDual.trans (e.lineEquiv.trans Dual.toDual),
    Dual.ofDual.trans (e.pointEquiv.trans Dual.toDual), e.mem_iff⟩

/-- Definitional unfolding of `Configuration.Iso.dual`. -/
lemma dual_def (e : Iso P₁ L₁ P₂ L₂) :
    e.dual = ⟨Dual.ofDual.trans (e.lineEquiv.trans Dual.toDual),
      Dual.ofDual.trans (e.pointEquiv.trans Dual.toDual), e.mem_iff⟩ := rfl

/-- The point bijection of `e.dual` is `e.lineEquiv` conjugated by `Dual.ofDual`/`Dual.toDual`. -/
@[simp, grind =] lemma dual_pointEquiv (e : Iso P₁ L₁ P₂ L₂) :
    e.dual.pointEquiv = Dual.ofDual.trans (e.lineEquiv.trans Dual.toDual) := rfl

/-- The line bijection of `e.dual` is `e.pointEquiv` conjugated by `Dual.ofDual`/`Dual.toDual`. -/
@[simp, grind =] lemma dual_lineEquiv (e : Iso P₁ L₁ P₂ L₂) :
    e.dual.lineEquiv = Dual.ofDual.trans (e.pointEquiv.trans Dual.toDual) := rfl

/-- Dualizing the identity incidence isomorphism yields the identity on the dual configuration. -/
@[simp, grind =] lemma dual_refl : (refl P₁ L₁).dual = refl (Dual L₁) (Dual P₁) := by ext <;> rfl

/-- Dualizing commutes with inversion of incidence isomorphisms. -/
@[simp, grind =] lemma dual_symm (e : Iso P₁ L₁ P₂ L₂) : e.dual.symm = e.symm.dual := by ext <;> rfl

/-- Dualizing preserves composition of incidence isomorphisms. -/
@[simp, grind =] lemma dual_trans (e₁ : Iso P₁ L₁ P₂ L₂) (e₂ : Iso P₂ L₂ P₃ L₃) :
    (e₁.trans e₂).dual = e₁.dual.trans e₂.dual := by ext <;> rfl

/-- Equivalence between lines through `p` and lines through `e.pointEquiv p`. -/
def linesThroughEquiv (e : Iso P₁ L₁ P₂ L₂) (p : P₁) :
    {l : L₁ // p ∈ l} ≃ {l : L₂ // e.pointEquiv p ∈ l} :=
  ⟨fun l ↦ ⟨e.lineEquiv l.val, e.mem_iff.mpr l.property⟩,
    fun l ↦ ⟨e.lineEquiv.symm l.val, e.pointEquiv_mem_iff.mp l.property⟩,
    fun l ↦ Subtype.ext (e.lineEquiv.symm_apply_apply l.val),
    fun l ↦ Subtype.ext (e.lineEquiv.apply_symm_apply l.val)⟩

/-- Underlying line of `e.linesThroughEquiv p l` is `e.lineEquiv l.1`. -/
@[simp, grind =] lemma coe_linesThroughEquiv (e : Iso P₁ L₁ P₂ L₂) (p : P₁)
    (l : {l : L₁ // p ∈ l}) : (e.linesThroughEquiv p l : L₂) = e.lineEquiv l.val := rfl

/-- Underlying line of `(e.linesThroughEquiv p).symm l` is `e.lineEquiv.symm l.1`. -/
@[simp, grind =] lemma coe_linesThroughEquiv_symm (e : Iso P₁ L₁ P₂ L₂) (p : P₁)
    (l : {l : L₂ // e.pointEquiv p ∈ l}) :
    ((e.linesThroughEquiv p).symm l : L₁) = e.lineEquiv.symm l.val := rfl

/-- Equivalence between points on `l` and points on `e.lineEquiv l`. -/
def pointsOnEquiv (e : Iso P₁ L₁ P₂ L₂) (l : L₁) :
    {p : P₁ // p ∈ l} ≃ {p : P₂ // p ∈ e.lineEquiv l} :=
  ⟨fun p ↦ ⟨e.pointEquiv p.val, e.mem_iff.mpr p.property⟩,
    fun p ↦ ⟨e.pointEquiv.symm p.val, e.mem_lineEquiv_iff.mp p.property⟩,
    fun p ↦ Subtype.ext (e.pointEquiv.symm_apply_apply p.val),
    fun p ↦ Subtype.ext (e.pointEquiv.apply_symm_apply p.val)⟩

/-- Underlying point of `e.pointsOnEquiv l p` is `e.pointEquiv p.1`. -/
@[simp, grind =] lemma coe_pointsOnEquiv (e : Iso P₁ L₁ P₂ L₂) (l : L₁)
    (p : {p : P₁ // p ∈ l}) : (e.pointsOnEquiv l p : P₂) = e.pointEquiv p.val := rfl

/-- Underlying point of `(e.pointsOnEquiv l).symm p` is `e.pointEquiv.symm p.1`. -/
@[simp, grind =] lemma coe_pointsOnEquiv_symm (e : Iso P₁ L₁ P₂ L₂) (l : L₁)
    (p : {p : P₂ // p ∈ e.lineEquiv l}) :
    ((e.pointsOnEquiv l).symm p : P₁) = e.pointEquiv.symm p.val := rfl

/-- Incidence isomorphisms preserve point degrees (`Configuration.lineCount`). -/
@[simp, grind =] lemma lineCount_eq (e : Iso P₁ L₁ P₂ L₂) (p : P₁) :
    lineCount L₂ (e.pointEquiv p) = lineCount L₁ p :=
  (Nat.card_congr (e.linesThroughEquiv p)).symm

/-- Incidence isomorphisms preserve line degrees (`Configuration.pointCount`). -/
@[simp, grind =] lemma pointCount_eq (e : Iso P₁ L₁ P₂ L₂) (l : L₁) :
    pointCount P₂ (e.lineEquiv l) = pointCount P₁ l :=
  (Nat.card_congr (e.pointsOnEquiv l)).symm

/-- Transport `Configuration.PartialLinear` forward along an incidence isomorphism. -/
lemma partialLinear (e : Iso P₁ L₁ P₂ L₂) [PartialLinear P₁ L₁] : PartialLinear P₂ L₂ where
  eq_or_eq h₁₁ h₂₁ h₁₂ h₂₂ :=
    (PartialLinear.eq_or_eq (e.symm.mem_iff.mpr h₁₁) (e.symm.mem_iff.mpr h₂₁)
      (e.symm.mem_iff.mpr h₁₂) (e.symm.mem_iff.mpr h₂₂)).imp
      (fun hp ↦ e.pointEquiv.symm.injective hp) (fun hl ↦ e.lineEquiv.symm.injective hl)

/-- Partial linearity is invariant under incidence isomorphism. -/
lemma partialLinear_iff (e : Iso P₁ L₁ P₂ L₂) : PartialLinear P₁ L₁ ↔ PartialLinear P₂ L₂ :=
  ⟨fun h ↦ @partialLinear _ _ _ _ _ _ e h, fun h ↦ @partialLinear _ _ _ _ _ _ e.symm h⟩

/-- Transport `Configuration.Nondegenerate` forward along an incidence isomorphism. -/
lemma nondegenerate (e : Iso P₁ L₁ P₂ L₂) [Nondegenerate P₁ L₁] : Nondegenerate P₂ L₂ where
  exists_point l := by
    obtain ⟨p, hp⟩ := Nondegenerate.exists_point (P := P₁) (e.lineEquiv.symm l)
    exact ⟨e.pointEquiv p, mt e.pointEquiv_mem_iff.mp hp⟩
  exists_line p := by
    obtain ⟨l, hl⟩ := Nondegenerate.exists_line (L := L₁) (e.pointEquiv.symm p)
    exact ⟨e.lineEquiv l, mt e.mem_lineEquiv_iff.mp hl⟩
  eq_or_eq := e.partialLinear.eq_or_eq

/-- Nondegeneracy is invariant under incidence isomorphism. -/
lemma nondegenerate_iff (e : Iso P₁ L₁ P₂ L₂) : Nondegenerate P₁ L₁ ↔ Nondegenerate P₂ L₂ :=
  ⟨fun h ↦ @nondegenerate _ _ _ _ _ _ e h, fun h ↦ @nondegenerate _ _ _ _ _ _ e.symm h⟩

/-- Transport `Configuration.HasPoints` across an incidence isomorphism. -/
@[instance_reducible]
noncomputable def hasPoints (e : Iso P₁ L₁ P₂ L₂) [HasPoints P₁ L₁] : HasPoints P₂ L₂ :=
  { e.nondegenerate with
    mkPoint := fun hne ↦ e.pointEquiv (HasPoints.mkPoint (e.lineEquiv.symm.injective.ne hne))
    mkPoint_ax := fun hne ↦ by
      have hax := HasPoints.mkPoint_ax (P := P₁) (e.lineEquiv.symm.injective.ne hne)
      exact ⟨e.pointEquiv_mem_iff.mpr hax.1, e.pointEquiv_mem_iff.mpr hax.2⟩ }

/-- Transport `Configuration.HasLines` across an incidence isomorphism. -/
@[instance_reducible]
noncomputable def hasLines (e : Iso P₁ L₁ P₂ L₂) [HasLines P₁ L₁] : HasLines P₂ L₂ :=
  { e.nondegenerate with
    mkLine := fun hne ↦ e.lineEquiv (HasLines.mkLine (e.pointEquiv.symm.injective.ne hne))
    mkLine_ax := fun hne ↦ by
      have hax := HasLines.mkLine_ax (L := L₁) (e.pointEquiv.symm.injective.ne hne)
      exact ⟨e.mem_lineEquiv_iff.mpr hax.1, e.mem_lineEquiv_iff.mpr hax.2⟩ }

/-- Transport `Configuration.ProjectivePlane` across an incidence isomorphism. -/
@[instance_reducible]
noncomputable def projectivePlane (e : Iso P₁ L₁ P₂ L₂) [ProjectivePlane P₁ L₁] :
    ProjectivePlane P₂ L₂ :=
  { e.hasPoints, e.hasLines with
    exists_config := by
      obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, h₁₂, h₁₃, h₂₁, h₂₂, h₂₃, h₃₁, h₃₂, h₃₃⟩ :=
        ProjectivePlane.exists_config (P := P₁) (L := L₁)
      exact ⟨e.pointEquiv p₁, e.pointEquiv p₂, e.pointEquiv p₃,
        e.lineEquiv l₁, e.lineEquiv l₂, e.lineEquiv l₃,
        mt e.mem_iff.mp h₁₂, mt e.mem_iff.mp h₁₃, mt e.mem_iff.mp h₂₁,
        e.mem_iff.mpr h₂₂, e.mem_iff.mpr h₂₃, mt e.mem_iff.mp h₃₁,
        e.mem_iff.mpr h₃₂, mt e.mem_iff.mp h₃₃⟩ }

/-- Isomorphic finite projective planes have the same order. -/
lemma order_eq (e : Iso P₁ L₁ P₂ L₂) [Finite P₁] [Finite L₁]
    [ProjectivePlane P₁ L₁] [ProjectivePlane P₂ L₂] :
    ProjectivePlane.order P₂ L₂ = ProjectivePlane.order P₁ L₁ := by
  have : Finite P₂ := Finite.of_equiv P₁ e.pointEquiv
  have : Finite L₂ := Finite.of_equiv L₁ e.lineEquiv
  obtain ⟨p, -⟩ := ProjectivePlane.exists_config (P := P₁) (L := L₁)
  have hdeg := e.lineCount_eq p
  rw [ProjectivePlane.lineCount_eq L₂ (e.pointEquiv p), ProjectivePlane.lineCount_eq L₁ p] at hdeg
  exact Nat.add_right_cancel hdeg
end Iso

/-- A *collineation* (incidence automorphism) of a point-line configuration `(P, L)`. -/
structure Collineation (P L : Type*) [Membership P L] extends Iso P L P L

/-- Underlying incidence self-isomorphism of a `Configuration.Collineation`. -/
add_decl_doc Collineation.toIso

namespace Collineation
variable {P L : Type*} [Membership P L]

/-- Two collineations are equal if their point and line equivalences coincide. -/
@[ext (iff := false)]
theorem ext {x y : Collineation P L} (hp : x.pointEquiv = y.pointEquiv)
    (hl : x.lineEquiv = y.lineEquiv) : x = y := by
  cases x; cases y; congr 1; exact Iso.ext hp hl

/-- Two collineations are equal if and only if their point and line equivalences coincide. -/
theorem ext_iff {x y : Collineation P L} :
    x = y ↔ x.pointEquiv = y.pointEquiv ∧ x.lineEquiv = y.lineEquiv :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hp, hl⟩ ↦ ext hp hl⟩

/-- A collineation preserves and reflects point-line incidence. -/
lemma mem_iff (f : Collineation P L) {p : P} {l : L} :
    f.pointEquiv p ∈ f.lineEquiv l ↔ p ∈ l := f.toIso.mem_iff

/-- Identity collineation. -/
instance instOne : One (Collineation P L) := ⟨⟨Iso.refl P L⟩⟩

/-- Composition of collineations (`(f * g) p = f (g p)`). -/
instance instMul : Mul (Collineation P L) := ⟨fun f g ↦ ⟨g.toIso.trans f.toIso⟩⟩

/-- Inverse collineation. -/
instance instInv : Inv (Collineation P L) := ⟨fun f ↦ ⟨f.toIso.symm⟩⟩

/-- Division of collineations (`f / g = f * g⁻¹`). -/
instance instDiv : Div (Collineation P L) := ⟨fun f g ↦ f * g⁻¹⟩

/-- Definitional unfolding of the identity collineation `1`. -/
lemma one_def : (1 : Collineation P L) = ⟨Iso.refl P L⟩ := rfl

/-- Definitional unfolding of collineation multiplication `f * g`. -/
lemma mul_def (f g : Collineation P L) : f * g = ⟨g.toIso.trans f.toIso⟩ := rfl

/-- Definitional unfolding of collineation inversion `f⁻¹`. -/
lemma inv_def (f : Collineation P L) : f⁻¹ = ⟨f.toIso.symm⟩ := rfl

/-- Definitional unfolding of collineation division `f / g`. -/
lemma div_def (f g : Collineation P L) : f / g = f * g⁻¹ := rfl

/-- The underlying incidence isomorphism of `1` is `Configuration.Iso.refl`. -/
@[simp, grind =] lemma one_toIso : (1 : Collineation P L).toIso = Iso.refl P L := rfl

/-- The underlying incidence isomorphism of `f * g` is `g.toIso.trans f.toIso`. -/
@[simp, grind =] lemma mul_toIso (f g : Collineation P L) :
    (f * g).toIso = g.toIso.trans f.toIso := rfl

/-- The underlying incidence isomorphism of `f⁻¹` is `f.toIso.symm`. -/
@[simp, grind =] lemma inv_toIso (f : Collineation P L) : f⁻¹.toIso = f.toIso.symm := rfl

/-- The point bijection of the identity collineation is `Equiv.refl P`. -/
lemma one_pointEquiv : (1 : Collineation P L).pointEquiv = Equiv.refl P := rfl

/-- The line bijection of the identity collineation is `Equiv.refl L`. -/
lemma one_lineEquiv : (1 : Collineation P L).lineEquiv = Equiv.refl L := rfl

/-- The point bijection of `f * g` is `f.pointEquiv * g.pointEquiv`. -/
lemma mul_pointEquiv (f g : Collineation P L) :
    (f * g).pointEquiv = f.pointEquiv * g.pointEquiv := rfl

/-- The line bijection of `f * g` is `f.lineEquiv * g.lineEquiv`. -/
lemma mul_lineEquiv (f g : Collineation P L) :
    (f * g).lineEquiv = f.lineEquiv * g.lineEquiv := rfl

/-- The point bijection of `f⁻¹` is `f.pointEquiv⁻¹`. -/
lemma inv_pointEquiv (f : Collineation P L) : f⁻¹.pointEquiv = f.pointEquiv⁻¹ := rfl

/-- The line bijection of `f⁻¹` is `f.lineEquiv⁻¹`. -/
lemma inv_lineEquiv (f : Collineation P L) : f⁻¹.lineEquiv = f.lineEquiv⁻¹ := rfl

/-- Group structure on collineations of `(P, L)`. -/
instance instGroup : Group (Collineation P L) where
  mul_assoc _ _ _ := by ext <;> rfl
  one_mul _ := by ext <;> rfl
  mul_one _ := by ext <;> rfl
  inv_mul_cancel _ := by ext <;> simp
  div_eq_mul_inv _ _ := rfl

/-- Action homomorphism from the collineation group to permutations of points. -/
def pointPermHom : Collineation P L →* Equiv.Perm P := ⟨⟨fun f ↦ f.pointEquiv, rfl⟩, fun _ _ ↦ rfl⟩

/-- Definitional unfolding of `Configuration.Collineation.pointPermHom`. -/
lemma pointPermHom_def :
    (pointPermHom : Collineation P L →* Equiv.Perm P) =
      ⟨⟨fun f ↦ f.pointEquiv, rfl⟩, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of `Configuration.Collineation.pointPermHom` on a collineation `f`. -/
@[simp, grind =] lemma pointPermHom_apply (f : Collineation P L) :
    pointPermHom f = f.pointEquiv := rfl

/-- Action homomorphism from the collineation group to permutations of lines. -/
def linePermHom : Collineation P L →* Equiv.Perm L := ⟨⟨fun f ↦ f.lineEquiv, rfl⟩, fun _ _ ↦ rfl⟩

/-- Definitional unfolding of `Configuration.Collineation.linePermHom`. -/
lemma linePermHom_def :
    (linePermHom : Collineation P L →* Equiv.Perm L) =
      ⟨⟨fun f ↦ f.lineEquiv, rfl⟩, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of `Configuration.Collineation.linePermHom` on a collineation `f`. -/
@[simp, grind =] lemma linePermHom_apply (f : Collineation P L) : linePermHom f = f.lineEquiv := rfl
end Collineation

section Polarity
variable {P L : Type*} [Membership P L]

/-- A correlation `π : Iso P L (Dual L) (Dual P)` is a *polarity* if applying `π` to a point and
then to the resulting polar line recovers the original point. -/
def IsPolarity (π : Iso P L (Dual L) (Dual P)) : Prop := ∀ p : P, π.lineEquiv (π.pointEquiv p) = p

/-- Definitional unfolding of `Configuration.IsPolarity`. -/
lemma isPolarity_def (π : Iso P L (Dual L) (Dual P)) :
    IsPolarity π = ∀ p : P, π.lineEquiv (π.pointEquiv p) = p := rfl

/-- Explicit characterization of `Configuration.IsPolarity`. -/
@[simp, grind =] lemma isPolarity_iff {π : Iso P L (Dual L) (Dual P)} :
    IsPolarity π ↔ ∀ p : P, π.lineEquiv (π.pointEquiv p) = p := Iff.rfl

/-- Under a polarity `π`, applying `π.pointEquiv` after `π.lineEquiv` is the identity on lines. -/
lemma IsPolarity.pointEquiv_lineEquiv {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π)
    (l : L) : π.pointEquiv (π.lineEquiv l) = l :=
  π.lineEquiv.injective (hπ (Dual.ofDual (π.lineEquiv l)))

/-- Symmetric polarity incidence: `q` lies on the polar line of `p` iff `p` lies on the polar line
of `q`. -/
lemma IsPolarity.mem_pointEquiv_comm {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π)
    {p q : P} : q ∈ Dual.ofDual (π.pointEquiv p) ↔ p ∈ Dual.ofDual (π.pointEquiv q) := by
  have h1 : q ∈ Dual.ofDual (π.pointEquiv p) ↔
      π.pointEquiv p ∈ π.lineEquiv (Dual.ofDual (π.pointEquiv q)) := by
    change q ∈ Dual.ofDual (π.pointEquiv p) ↔
      Dual.ofDual (π.lineEquiv (Dual.ofDual (π.pointEquiv q))) ∈ Dual.ofDual (π.pointEquiv p)
    rw [show Dual.ofDual (π.lineEquiv (Dual.ofDual (π.pointEquiv q))) = q from hπ q]
  exact h1.trans π.mem_iff

/-- Dual symmetry of pole incidence: the pole of `l` lies on `m` iff the pole of `m` lies on `l`. -/
lemma IsPolarity.lineEquiv_mem_comm {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π)
    {l m : L} : Dual.ofDual (π.lineEquiv l) ∈ m ↔ Dual.ofDual (π.lineEquiv m) ∈ l := by
  have hp := hπ.mem_pointEquiv_comm (p := Dual.ofDual (π.lineEquiv m))
    (q := Dual.ofDual (π.lineEquiv l))
  have hm : Dual.ofDual (π.pointEquiv (Dual.ofDual (π.lineEquiv m))) = m :=
    hπ.pointEquiv_lineEquiv m
  have hl : Dual.ofDual (π.pointEquiv (Dual.ofDual (π.lineEquiv l))) = l :=
    hπ.pointEquiv_lineEquiv l
  rwa [hm, hl] at hp

/-- A point `p` is *absolute* with respect to a correlation `π` if `p` lies on its image line
`π.pointEquiv p`. -/
def IsAbsolutePoint (π : Iso P L (Dual L) (Dual P)) (p : P) : Prop :=
  p ∈ Dual.ofDual (π.pointEquiv p)

/-- Definitional unfolding of `Configuration.IsAbsolutePoint`. -/
lemma isAbsolutePoint_def (π : Iso P L (Dual L) (Dual P)) (p : P) :
    IsAbsolutePoint π p = (p ∈ Dual.ofDual (π.pointEquiv p)) := rfl

/-- Explicit characterization of `Configuration.IsAbsolutePoint`. -/
@[simp, grind =] lemma isAbsolutePoint_iff {π : Iso P L (Dual L) (Dual P)} {p : P} :
    IsAbsolutePoint π p ↔ p ∈ Dual.ofDual (π.pointEquiv p) := Iff.rfl

/-- A line `l` is *absolute* with respect to a correlation `π` if `l` contains its image point
`π.lineEquiv l`. -/
def IsAbsoluteLine (π : Iso P L (Dual L) (Dual P)) (l : L) : Prop :=
  Dual.ofDual (π.lineEquiv l) ∈ l

/-- Definitional unfolding of `Configuration.IsAbsoluteLine`. -/
lemma isAbsoluteLine_def (π : Iso P L (Dual L) (Dual P)) (l : L) :
    IsAbsoluteLine π l = (Dual.ofDual (π.lineEquiv l) ∈ l) := rfl

/-- Explicit characterization of `Configuration.IsAbsoluteLine`. -/
@[simp, grind =] lemma isAbsoluteLine_iff {π : Iso P L (Dual L) (Dual P)} {l : L} :
    IsAbsoluteLine π l ↔ Dual.ofDual (π.lineEquiv l) ∈ l := Iff.rfl

/-- Under a polarity `π`, the polar line of `p` is absolute iff `p` is an absolute point. -/
lemma IsPolarity.isAbsoluteLine_pointEquiv_iff {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) {p : P} :
    IsAbsoluteLine π (Dual.ofDual (π.pointEquiv p)) ↔ IsAbsolutePoint π p := by
  simp only [isAbsoluteLine_iff, isAbsolutePoint_iff]
  rw [show Dual.ofDual (π.lineEquiv (Dual.ofDual (π.pointEquiv p))) = p from hπ p]

/-- Under a polarity `π`, the pole of `l` is an absolute point iff `l` is an absolute line. -/
lemma IsPolarity.isAbsolutePoint_lineEquiv_iff {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) {l : L} :
    IsAbsolutePoint π (Dual.ofDual (π.lineEquiv l)) ↔ IsAbsoluteLine π l := by
  simp only [isAbsolutePoint_iff, isAbsoluteLine_iff]
  rw [show Dual.ofDual (π.pointEquiv (Dual.ofDual (π.lineEquiv l))) = l from
    hπ.pointEquiv_lineEquiv l]

/-- Explicit bijection between absolute points and absolute lines induced by a polarity. -/
def IsPolarity.absoluteEquiv {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π) :
    {p : P // IsAbsolutePoint π p} ≃ {l : L // IsAbsoluteLine π l} :=
  ⟨fun p ↦ ⟨Dual.ofDual (π.pointEquiv p.val), hπ.isAbsoluteLine_pointEquiv_iff.mpr p.property⟩,
    fun l ↦ ⟨Dual.ofDual (π.lineEquiv l.val), hπ.isAbsolutePoint_lineEquiv_iff.mpr l.property⟩,
    fun p ↦ Subtype.ext (hπ p.val), fun l ↦ Subtype.ext (hπ.pointEquiv_lineEquiv l.val)⟩

/-- Underlying line of `hπ.absoluteEquiv p` is `Dual.ofDual (π.pointEquiv p.1)`. -/
@[simp, grind =] lemma IsPolarity.coe_absoluteEquiv {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) (p : {p : P // IsAbsolutePoint π p}) :
    (hπ.absoluteEquiv p : L) = Dual.ofDual (π.pointEquiv p.val) := rfl

/-- Underlying point of `hπ.absoluteEquiv.symm l` is `Dual.ofDual (π.lineEquiv l.1)`. -/
@[simp, grind =] lemma IsPolarity.coe_absoluteEquiv_symm {π : Iso P L (Dual L) (Dual P)}
    (hπ : IsPolarity π) (l : {l : L // IsAbsoluteLine π l}) :
    (hπ.absoluteEquiv.symm l : P) = Dual.ofDual (π.lineEquiv l.val) := rfl

/-- In a partial linear configuration equipped with a polarity `π`, every absolute line `l`
contains a unique absolute point, namely its pole `π.lineEquiv l`. -/
theorem IsPolarity.existsUnique_absolutePoint_mem [PartialLinear P L]
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π) {l : L} (hl : IsAbsoluteLine π l) :
    ∃! p : P, p ∈ l ∧ IsAbsolutePoint π p := by
  refine ⟨Dual.ofDual (π.lineEquiv l), ⟨hl, hπ.isAbsolutePoint_lineEquiv_iff.mpr hl⟩, ?_⟩
  rintro q ⟨hql, hqabs⟩
  by_contra hne
  have hp_in_pq : Dual.ofDual (π.lineEquiv l) ∈ Dual.ofDual (π.pointEquiv q) := by
    rw [hπ.mem_pointEquiv_comm]
    rwa [show Dual.ofDual (π.pointEquiv (Dual.ofDual (π.lineEquiv l))) = l from
      hπ.pointEquiv_lineEquiv l]
  have hline_eq : l = Dual.ofDual (π.pointEquiv q) :=
    PartialLinear.eq_of_ne_point hne hql hl hqabs hp_in_pq
  have hcongr : Dual.ofDual (π.lineEquiv l) =
      Dual.ofDual (π.lineEquiv (Dual.ofDual (π.pointEquiv q))) :=
    congrArg (fun m ↦ Dual.ofDual (π.lineEquiv m)) hline_eq
  exact hne ((hcongr.trans (hπ q)).symm)

/-- In a partial linear configuration equipped with a polarity `π`, every absolute point `p` lies
on a unique absolute line, namely its polar `π.pointEquiv p`. -/
theorem IsPolarity.existsUnique_absoluteLine_mem [PartialLinear P L]
    {π : Iso P L (Dual L) (Dual P)} (hπ : IsPolarity π) {p : P} (hp : IsAbsolutePoint π p) :
    ∃! l : L, p ∈ l ∧ IsAbsoluteLine π l := by
  refine ⟨Dual.ofDual (π.pointEquiv p), ⟨hp, hπ.isAbsoluteLine_pointEquiv_iff.mpr hp⟩, ?_⟩
  rintro l ⟨hpl, hlabs⟩
  by_contra hne
  have hql_in_pp : Dual.ofDual (π.lineEquiv l) ∈ Dual.ofDual (π.pointEquiv p) := by
    rw [hπ.mem_pointEquiv_comm]
    rwa [show Dual.ofDual (π.pointEquiv (Dual.ofDual (π.lineEquiv l))) = l from
      hπ.pointEquiv_lineEquiv l]
  have hpt_eq : p = Dual.ofDual (π.lineEquiv l) :=
    PartialLinear.eq_of_ne_line hne hpl hlabs hp hql_in_pp
  have hcongr : Dual.ofDual (π.pointEquiv p) =
      Dual.ofDual (π.pointEquiv (Dual.ofDual (π.lineEquiv l))) :=
    congrArg (fun q ↦ Dual.ofDual (π.pointEquiv q)) hpt_eq
  exact hne ((hcongr.trans (hπ.pointEquiv_lineEquiv l)).symm)
end Polarity

/-- A configuration `(P, L)` is *point-regular* of degree `r` if every point has a finite pencil of
`r` incident lines. -/
class IsPointRegular (P L : Type*) [Membership P L] (r : ℕ) : Prop where
  /-- Every point lies on finitely many lines. -/
  finite_linesThrough : ∀ p : P, Finite {l : L // p ∈ l} := by intro _; infer_instance
  /-- Every point has `lineCount` equal to `r`. -/
  lineCount_eq : ∀ p : P, lineCount L p = r

/-- A configuration `(P, L)` is *line-regular* of degree `k` if every line has a finite range of
`k` incident points. -/
class IsLineRegular (P L : Type*) [Membership P L] (k : ℕ) : Prop where
  /-- Every line contains finitely many points. -/
  finite_pointsOn : ∀ l : L, Finite {p : P // p ∈ l} := by intro _; infer_instance
  /-- Every line has `pointCount` equal to `k`. -/
  pointCount_eq : ∀ l : L, pointCount P l = k

/-- A configuration `(P, L)` is *tactical* with bidegree `(r, k)` if every point has a finite
pencil of `r` lines and every line has a finite range of `k` points. -/
class IsTactical (P L : Type*) [Membership P L] (r k : ℕ) : Prop extends
    IsPointRegular P L r, IsLineRegular P L k

/-- A configuration `(P, L)` is *symmetric* of degree `k` if it is `(k, k)`-tactical. -/
class IsSymmetricConfig (P L : Type*) [Membership P L] (k : ℕ) : Prop extends IsTactical P L k k

section RegularityAPI
variable {P L : Type*} [Membership P L] {r k : ℕ}
/-- Explicit characterization of `Configuration.IsPointRegular`. -/
@[simp, grind =] lemma isPointRegular_iff :
    IsPointRegular P L r ↔ (∀ p : P, Finite {l : L // p ∈ l}) ∧ ∀ p : P, lineCount L p = r :=
  ⟨fun h ↦ ⟨h.finite_linesThrough, h.lineCount_eq⟩, fun ⟨hf, h⟩ ↦ ⟨hf, h⟩⟩

/-- Explicit characterization of `Configuration.IsLineRegular`. -/
@[simp, grind =] lemma isLineRegular_iff :
    IsLineRegular P L k ↔ (∀ l : L, Finite {p : P // p ∈ l}) ∧ ∀ l : L, pointCount P l = k :=
  ⟨fun h ↦ ⟨h.finite_pointsOn, h.pointCount_eq⟩, fun ⟨hf, h⟩ ↦ ⟨hf, h⟩⟩

/-- Explicit characterization of `Configuration.IsTactical`. -/
@[simp, grind =] lemma isTactical_iff : IsTactical P L r k ↔
    ((∀ p : P, Finite {l : L // p ∈ l}) ∧ ∀ p : P, lineCount L p = r) ∧
      (∀ l : L, Finite {p : P // p ∈ l}) ∧ ∀ l : L, pointCount P l = k :=
  ⟨fun h ↦ ⟨⟨h.finite_linesThrough, h.lineCount_eq⟩, h.finite_pointsOn, h.pointCount_eq⟩,
    fun ⟨⟨hfp, hp⟩, hfl, hl⟩ ↦ { finite_linesThrough := hfp, lineCount_eq := hp,
                                 finite_pointsOn := hfl, pointCount_eq := hl }⟩

/-- Explicit characterization of `Configuration.IsSymmetricConfig`. -/
@[simp, grind =] lemma isSymmetricConfig_iff : IsSymmetricConfig P L k ↔
    ((∀ p : P, Finite {l : L // p ∈ l}) ∧ ∀ p : P, lineCount L p = k) ∧
      (∀ l : L, Finite {p : P // p ∈ l}) ∧ ∀ l : L, pointCount P l = k :=
  ⟨fun h ↦ ⟨⟨h.finite_linesThrough, h.lineCount_eq⟩, h.finite_pointsOn, h.pointCount_eq⟩,
    fun ⟨⟨hfp, hp⟩, hfl, hl⟩ ↦ { finite_linesThrough := hfp, lineCount_eq := hp,
                                 finite_pointsOn := hfl, pointCount_eq := hl }⟩

namespace Dual
/-- Point-regularity of `(P, L)` becomes line-regularity of `(Dual L, Dual P)`. -/
instance instIsLineRegular [IsPointRegular P L r] : IsLineRegular (Dual L) (Dual P) r where
  finite_pointsOn p := IsPointRegular.finite_linesThrough (L := L) (r := r) (ofDual p)
  pointCount_eq p := IsPointRegular.lineCount_eq (L := L) (ofDual p)

/-- Line-regularity of `(P, L)` becomes point-regularity of `(Dual L, Dual P)`. -/
instance instIsPointRegular [IsLineRegular P L k] : IsPointRegular (Dual L) (Dual P) k where
  finite_linesThrough l := IsLineRegular.finite_pointsOn (P := P) (k := k) (ofDual l)
  lineCount_eq l := IsLineRegular.pointCount_eq (P := P) (ofDual l)

/-- Duality swaps the bidegree `(r, k)` of a tactical configuration to `(k, r)`. -/
instance instIsTactical [IsTactical P L r k] : IsTactical (Dual L) (Dual P) k r where

/-- Duality preserves `k`-symmetric configurations. -/
instance instIsSymmetricConfig [IsSymmetricConfig P L k] :
    IsSymmetricConfig (Dual L) (Dual P) k where

/-- Point-regularity of the dual configuration is equivalent to line-regularity of `(P, L)`. -/
lemma isPointRegular_iff_isLineRegular :
    IsPointRegular (Dual L) (Dual P) k ↔ IsLineRegular P L k :=
  ⟨fun h ↦ ⟨fun l ↦ h.finite_linesThrough (toDual l),
    fun l ↦ h.lineCount_eq (toDual l)⟩, fun _ ↦ inferInstance⟩

/-- Line-regularity of the dual configuration is equivalent to point-regularity of `(P, L)`. -/
lemma isLineRegular_iff_isPointRegular :
    IsLineRegular (Dual L) (Dual P) r ↔ IsPointRegular P L r :=
  ⟨fun h ↦ ⟨fun p ↦ h.finite_pointsOn (toDual p),
    fun p ↦ h.pointCount_eq (toDual p)⟩, fun _ ↦ inferInstance⟩
end Dual
end RegularityAPI

section IsoRegularity
variable {P₁ L₁ P₂ L₂ : Type*} [Membership P₁ L₁] [Membership P₂ L₂] {r k : ℕ}
/-- Point-regularity is invariant under incidence isomorphism. -/
lemma Iso.isPointRegular_iff (e : Iso P₁ L₁ P₂ L₂) :
    IsPointRegular P₁ L₁ r ↔ IsPointRegular P₂ L₂ r := by
  simp only [Configuration.isPointRegular_iff]
  refine ⟨fun ⟨hf, h⟩ ↦ ⟨fun p ↦ @Finite.of_equiv _ _ (hf (e.pointEquiv.symm p))
    (e.symm.linesThroughEquiv p).symm, fun p ↦ (e.symm.lineCount_eq p).symm.trans (h _)⟩,
    fun ⟨hf, h⟩ ↦ ⟨fun p ↦ @Finite.of_equiv _ _ (hf (e.pointEquiv p))
    (e.linesThroughEquiv p).symm, fun p ↦ (e.lineCount_eq p).symm.trans (h _)⟩⟩

/-- Line-regularity is invariant under incidence isomorphism. -/
lemma Iso.isLineRegular_iff (e : Iso P₁ L₁ P₂ L₂) :
    IsLineRegular P₁ L₁ k ↔ IsLineRegular P₂ L₂ k := by
  simp only [Configuration.isLineRegular_iff]
  refine ⟨fun ⟨hf, h⟩ ↦ ⟨fun l ↦ @Finite.of_equiv _ _ (hf (e.lineEquiv.symm l))
    (e.symm.pointsOnEquiv l).symm, fun l ↦ (e.symm.pointCount_eq l).symm.trans (h _)⟩,
    fun ⟨hf, h⟩ ↦ ⟨fun l ↦ @Finite.of_equiv _ _ (hf (e.lineEquiv l))
    (e.pointsOnEquiv l).symm, fun l ↦ (e.pointCount_eq l).symm.trans (h _)⟩⟩

/-- Tactical regularity is invariant under incidence isomorphism. -/
lemma Iso.isTactical_iff (e : Iso P₁ L₁ P₂ L₂) : IsTactical P₁ L₁ r k ↔ IsTactical P₂ L₂ r k := by
  rw [Configuration.isTactical_iff, Configuration.isTactical_iff,
    ← Configuration.isPointRegular_iff, ← Configuration.isLineRegular_iff,
    ← Configuration.isPointRegular_iff, ← Configuration.isLineRegular_iff,
    e.isPointRegular_iff, e.isLineRegular_iff]

/-- Symmetric regularity is invariant under incidence isomorphism. -/
lemma Iso.isSymmetricConfig_iff (e : Iso P₁ L₁ P₂ L₂) :
    IsSymmetricConfig P₁ L₁ k ↔ IsSymmetricConfig P₂ L₂ k := by
  rw [Configuration.isSymmetricConfig_iff, Configuration.isSymmetricConfig_iff,
    ← Configuration.isTactical_iff, ← Configuration.isTactical_iff, e.isTactical_iff]
end IsoRegularity

section CountingAndBounds
variable {P L : Type*} [Membership P L] {r k : ℕ}

/-- Double-counting incidence flags in a `Fintype` tactical configuration yields
`Fintype.card P * r = Fintype.card L * k`. -/
theorem IsTactical.fintypeCard_points_mul_eq_fintypeCard_lines_mul [Fintype P] [Fintype L]
    [IsTactical P L r k] : Fintype.card P * r = Fintype.card L * k := by
  have hp : ∑ p : P, lineCount L p = Fintype.card P * r := by
    simp_rw [IsPointRegular.lineCount_eq (L := L) (r := r), Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  have hl : ∑ l : L, pointCount P l = Fintype.card L * k := by
    simp_rw [IsLineRegular.pointCount_eq (P := P) (k := k), Finset.sum_const, Finset.card_univ,
      smul_eq_mul]
  rw [← hp, ← hl]; exact sum_lineCount_eq_sum_pointCount P L

/-- Double-counting incidence flags in a finite tactical configuration yields
`Nat.card P * r = Nat.card L * k`. -/
theorem IsTactical.card_points_mul_eq_card_lines_mul [Finite P] [Finite L]
    [IsTactical P L r k] : Nat.card P * r = Nat.card L * k := by
  cases nonempty_fintype P; cases nonempty_fintype L
  simpa only [Nat.card_eq_fintype_card] using
    IsTactical.fintypeCard_points_mul_eq_fintypeCard_lines_mul (P := P) (L := L) (r := r) (k := k)

/-- In a finite `k`-symmetric configuration with `0 < k`, `Nat.card P = Nat.card L`. -/
theorem IsSymmetricConfig.card_points_eq_card_lines [Finite P] [Finite L]
    [IsSymmetricConfig P L k] (hk : 0 < k) : Nat.card P = Nat.card L :=
  Nat.eq_of_mul_eq_mul_right hk
    (IsTactical.card_points_mul_eq_card_lines_mul (P := P) (L := L) (r := k) (k := k))

/-- `Fintype.card` version of `IsSymmetricConfig.card_points_eq_card_lines`. -/
theorem IsSymmetricConfig.fintypeCard_points_eq_fintypeCard_lines [Fintype P] [Fintype L]
    [IsSymmetricConfig P L k] (hk : 0 < k) : Fintype.card P = Fintype.card L :=
  Nat.eq_of_mul_eq_mul_right hk
    (IsTactical.fintypeCard_points_mul_eq_fintypeCard_lines_mul
      (P := P) (L := L) (r := k) (k := k))

/-- In a nonempty finite `(r, k)`-tactical configuration with `1 ≤ r`, every line has positive
degree `1 ≤ k`. -/
theorem IsTactical.one_le_lineDegree_of_one_le_pointDegree [Finite P] [Finite L] [Nonempty P]
    [IsTactical P L r k] (hr : 1 ≤ r) : 1 ≤ k := by
  have hpos : 0 < Nat.card P * r := Nat.mul_pos Nat.card_pos hr
  rw [IsTactical.card_points_mul_eq_card_lines_mul (P := P) (L := L) (r := r) (k := k)] at hpos
  exact Nat.pos_of_mul_pos_left hpos

private noncomputable def incidentOtherPointsEquiv [PartialLinear P L] (p₀ : P) :
    (Σ l : {l : L // p₀ ∈ l}, {p : P // p ∈ l.val ∧ p ≠ p₀}) ≃
      {p : P // p ≠ p₀ ∧ ∃ l : L, p₀ ∈ l ∧ p ∈ l} where
  toFun x := ⟨x.2.val, x.2.property.2, x.1.val, x.1.property, x.2.property.1⟩
  invFun y := ⟨⟨Classical.choose y.property.2, (Classical.choose_spec y.property.2).1⟩,
    y.val, (Classical.choose_spec y.property.2).2, y.property.1⟩
  left_inv := by
    rintro ⟨⟨l, hl₀⟩, p, hpl, hpne⟩
    have hspec := Classical.choose_spec (⟨l, hl₀, hpl⟩ : ∃ l' : L, p₀ ∈ l' ∧ p ∈ l')
    have hleq : Classical.choose (⟨l, hl₀, hpl⟩ : ∃ l' : L, p₀ ∈ l' ∧ p ∈ l') = l :=
      PartialLinear.eq_of_ne_point hpne hspec.2 hspec.1 hpl hl₀
    ext <;> [exact hleq; rfl]
  right_inv := by rintro ⟨p, _, _⟩; rfl

private lemma card_otherPointsOnLine [Finite P] (p₀ : P) {l : L} (hl : p₀ ∈ l) :
    Nat.card {p : P // p ∈ l ∧ p ≠ p₀} = pointCount P l - 1 := by
  classical
  cases nonempty_fintype P
  simp only [pointCount, Nat.card_eq_fintype_card]
  rw [← Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ l) (· ≠ p₀)),
    Fintype.card_subtype_compl fun x : {p : P // p ∈ l} ↦ x.val = p₀]
  have h1 : Fintype.card {x : {p : P // p ∈ l} // x.val = p₀} = 1 := by
    convert Fintype.card_subtype_eq (⟨p₀, hl⟩ : {p : P // p ∈ l}) using 2
    simp [Subtype.ext_iff]
  rw [h1]

private lemma card_collinearOtherPoints [Finite P] [Finite L] [PartialLinear P L]
    [IsTactical P L r k] (p₀ : P) :
    Nat.card {p : P // p ≠ p₀ ∧ ∃ l : L, p₀ ∈ l ∧ p ∈ l} = r * (k - 1) := by
  classical
  cases nonempty_fintype P; cases nonempty_fintype L
  rw [← Nat.card_congr (incidentOtherPointsEquiv p₀)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
  have hfib : ∀ l : {l : L // p₀ ∈ l}, Fintype.card {p : P // p ∈ l.val ∧ p ≠ p₀} = k - 1 := fun l ↦
    by rw [← Nat.card_eq_fintype_card, card_otherPointsOnLine p₀ l.property,
      IsLineRegular.pointCount_eq (P := P) (k := k) l.val]
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← Nat.card_eq_fintype_card, ← lineCount, IsPointRegular.lineCount_eq (L := L) (r := r) p₀]

private lemma filter_collinear_subset_erase [Fintype P] [DecidableEq P]
    (p₀ : P) [DecidablePred fun p : P ↦ p ≠ p₀ ∧ ∃ l : L, p₀ ∈ l ∧ p ∈ l] :
    (Finset.univ.filter fun p : P ↦ p ≠ p₀ ∧ ∃ l : L, p₀ ∈ l ∧ p ∈ l) ⊆ Finset.univ.erase p₀ :=
  fun p hp ↦ Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hp).2.1, Finset.mem_univ p⟩

/-- Point lower bound for nonempty finite tactical partial linear configurations:
`r * (k - 1) + 1 ≤ Nat.card P`. -/
theorem IsTactical.card_points_ge [Finite P] [Finite L] [Nonempty P] [PartialLinear P L]
    [IsTactical P L r k] : r * (k - 1) + 1 ≤ Nat.card P := by
  classical
  cases nonempty_fintype P; cases nonempty_fintype L
  obtain ⟨p₀⟩ := ‹Nonempty P›
  have hcol := card_collinearOtherPoints (P := P) (L := L) (r := r) (k := k) p₀
  have hle := Finset.card_le_card (filter_collinear_subset_erase (L := L) p₀)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcol
  rw [Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ] at hle
  rw [Nat.card_eq_fintype_card]
  have : 1 ≤ Fintype.card P := Fintype.card_pos_iff.mpr ⟨p₀⟩
  omega

/-- Subtraction-free form of the tactical point lower bound when `1 ≤ k`:
`r * k + 1 ≤ Nat.card P + r`. -/
theorem IsTactical.card_points_ge_of_one_le [Finite P] [Finite L] [Nonempty P]
    [PartialLinear P L] [IsTactical P L r k] (hk : 1 ≤ k) : r * k + 1 ≤ Nat.card P + r := by
  have h := IsTactical.card_points_ge (P := P) (L := L) (r := r) (k := k)
  have hmul : r * (k - 1) + r = r * k := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hk]
  omega

/-- `Fintype.card` version of `IsTactical.card_points_ge`. -/
theorem IsTactical.fintypeCard_points_ge [Fintype P] [Finite L] [Nonempty P]
    [PartialLinear P L] [IsTactical P L r k] : r * (k - 1) + 1 ≤ Fintype.card P := by
  simpa [Nat.card_eq_fintype_card] using
    IsTactical.card_points_ge (P := P) (L := L) (r := r) (k := k)

/-- Sharp equality characterization in the tactical point lower bound:
`Nat.card P = r * (k - 1) + 1` holds if and only if every pair of distinct points is collinear. -/
theorem IsTactical.card_points_eq_iff [Finite P] [Finite L] [Nonempty P] [PartialLinear P L]
    [IsTactical P L r k] :
    Nat.card P = r * (k - 1) + 1 ↔ ∀ p₁ p₂ : P, p₁ ≠ p₂ → ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l := by
  classical
  cases nonempty_fintype P; cases nonempty_fintype L
  have hp_pos : 1 ≤ Fintype.card P := Fintype.card_pos
  constructor
  · intro hcard p₁ p₂ hne
    have hcol := card_collinearOtherPoints (P := P) (L := L) (r := r) (k := k) p₁
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcol
    rw [Nat.card_eq_fintype_card] at hcard
    have heq : (Finset.univ.filter fun p : P ↦ p ≠ p₁ ∧ ∃ l : L, p₁ ∈ l ∧ p ∈ l) =
        Finset.univ.erase p₁ := by
      refine Finset.eq_of_subset_of_card_le (filter_collinear_subset_erase p₁) ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ p₁), Finset.card_univ, hcol]; omega
    have hmem : p₂ ∈ Finset.univ.erase p₁ := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ p₂⟩
    rw [← heq, Finset.mem_filter] at hmem; exact hmem.2.2
  · intro hall
    obtain ⟨p₀⟩ := ‹Nonempty P›
    have hcol := card_collinearOtherPoints (P := P) (L := L) (r := r) (k := k) p₀
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcol
    have heq : (Finset.univ.filter fun p : P ↦ p ≠ p₀ ∧ ∃ l : L, p₀ ∈ l ∧ p ∈ l) =
        Finset.univ.erase p₀ := by
      ext p; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hall p₀ p h.symm⟩⟩
    have hce := congrArg Finset.card heq
    rw [hcol, Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ] at hce
    rw [Nat.card_eq_fintype_card]; omega

/-- Subtraction-free form of `IsTactical.card_points_eq_iff` when `1 ≤ k`:
`Nat.card P + r = r * k + 1` holds iff every pair of distinct points is collinear. -/
theorem IsTactical.card_points_eq_iff_of_one_le [Finite P] [Finite L] [Nonempty P]
    [PartialLinear P L] [IsTactical P L r k] (hk : 1 ≤ k) :
    Nat.card P + r = r * k + 1 ↔ ∀ p₁ p₂ : P, p₁ ≠ p₂ → ∃ l : L, p₁ ∈ l ∧ p₂ ∈ l := by
  have hmul : r * (k - 1) + r = r * k := by rw [← Nat.mul_add_one, Nat.sub_add_cancel hk]
  rw [← IsTactical.card_points_eq_iff (P := P) (L := L) (r := r) (k := k)]; omega

namespace ProjectivePlane
/-- Every finite `Configuration.ProjectivePlane` of order `q` is `(q + 1)`-symmetric. -/
instance instIsSymmetricConfig [Finite P] [Finite L] [ProjectivePlane P L] :
    IsSymmetricConfig P L (order P L + 1) :=
  { lineCount_eq := lineCount_eq L,
    pointCount_eq := pointCount_eq P }
end ProjectivePlane
end CountingAndBounds

/-- Line carrier for the cyclic difference configuration on `ZMod n` with base block
`D : Finset (ZMod n)`: a line `l` with shift `l.shift` contains point `p` iff `p - l.shift ∈ D`. -/
structure CyclicLine (n : ℕ) (D : Finset (ZMod n)) where
  /-- Cyclic translation parameter `s : ZMod n` representing the block `s + D`. -/
  shift : ZMod n

namespace CyclicLine

/-- Two cyclic lines are equal if their translation shifts coincide. -/
@[ext (iff := false)]
theorem ext {n : ℕ} {D : Finset (ZMod n)} {x y : CyclicLine n D} (h : x.shift = y.shift) :
    x = y := by
  cases x; cases y; congr

/-- Two cyclic lines are equal if and only if their translation shifts coincide. -/
theorem ext_iff {n : ℕ} {D : Finset (ZMod n)} {x y : CyclicLine n D} :
    x = y ↔ x.shift = y.shift :=
  ⟨fun h ↦ h ▸ rfl, ext⟩

end CyclicLine

/-- Decidable equality on `Configuration.CyclicLine n D`, transported from `ZMod n`. -/
instance instDecidableEqCyclicLine {n : ℕ} {D : Finset (ZMod n)} :
    DecidableEq (CyclicLine n D) :=
  fun x y ↦ decidable_of_iff (x.shift = y.shift) CyclicLine.ext_iff.symm

namespace CyclicLine

/-- Canonical equivalence between `CyclicLine n D` and `ZMod n`. -/
def equiv (n : ℕ) (D : Finset (ZMod n)) : CyclicLine n D ≃ ZMod n :=
  ⟨CyclicLine.shift, fun s ↦ ⟨s⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Definitional unfolding of `Configuration.CyclicLine.equiv`. -/
lemma equiv_def (n : ℕ) (D : Finset (ZMod n)) :
    equiv n D = ⟨CyclicLine.shift, fun s ↦ ⟨s⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Applying `Configuration.CyclicLine.equiv` extracts the translation shift. -/
@[simp, grind =] lemma equiv_apply {n : ℕ} {D : Finset (ZMod n)} (l : CyclicLine n D) :
    equiv n D l = l.shift := rfl

/-- Applying `(Configuration.CyclicLine.equiv n D).symm` wraps a shift as a cyclic line. -/
@[simp, grind =] lemma equiv_symm_apply {n : ℕ} {D : Finset (ZMod n)} (s : ZMod n) :
    (equiv n D).symm s = ⟨s⟩ := rfl

/-- `Fintype` structure on `CyclicLine n D` for `[NeZero n]`. -/
instance instFintype (n : ℕ) [NeZero n] (D : Finset (ZMod n)) :
    Fintype (CyclicLine n D) := Fintype.ofEquiv (ZMod n) (equiv n D).symm

/-- `Nontrivial` structure on `CyclicLine n D` whenever `Nontrivial (ZMod n)`. -/
instance instNontrivial (n : ℕ) [Nontrivial (ZMod n)] (D : Finset (ZMod n)) :
    Nontrivial (CyclicLine n D) := (equiv n D).nontrivial

/-- Cyclic difference incidence: `p ∈ l` iff `p - l.shift ∈ D`. -/
instance instMembership (n : ℕ) (D : Finset (ZMod n)) :
    Membership (ZMod n) (CyclicLine n D) := ⟨fun l p ↦ p - l.shift ∈ D⟩

/-- Characterization of point-line incidence in `Configuration.CyclicLine n D`. -/
@[simp, grind =] lemma mem_iff {n : ℕ} {D : Finset (ZMod n)} {p : ZMod n}
    {l : CyclicLine n D} : p ∈ l ↔ p - l.shift ∈ D := Iff.rfl

/-- Decidable point-line incidence on `CyclicLine n D`. -/
instance instDecidableMem (n : ℕ) (D : Finset (ZMod n)) (p : ZMod n)
    (l : CyclicLine n D) : Decidable (p ∈ l) := inferInstanceAs (Decidable (p - l.shift ∈ D))

/-- The `Nat.card` of `Configuration.CyclicLine n D` equals `n`. -/
@[simp, grind =] lemma card_eq (n : ℕ) (D : Finset (ZMod n)) :
    Nat.card (CyclicLine n D) = n := by
  rw [Nat.card_congr (equiv n D), Nat.card_zmod]

/-- The `Fintype.card` of `Configuration.CyclicLine n D` equals `n` for `[NeZero n]`. -/
@[simp, grind =] lemma fintypeCard_eq (n : ℕ) [NeZero n] (D : Finset (ZMod n)) :
    Fintype.card (CyclicLine n D) = n := by
  rw [Fintype.card_congr (equiv n D), ZMod.card]

/-- Equivalence between lines through `p` in `CyclicLine n D` and elements of `D`. -/
def linesThroughEquiv {n : ℕ} (D : Finset (ZMod n)) (p : ZMod n) :
    {l : CyclicLine n D // p ∈ l} ≃ {d : ZMod n // d ∈ D} :=
  ⟨fun l ↦ ⟨p - l.val.shift, l.property⟩, fun d ↦ ⟨⟨p - d.val⟩, by simp [d.property]⟩,
    fun l ↦ by ext; simp, fun d ↦ by ext; simp⟩

/-- Equivalence between points on `l : CyclicLine n D` and elements of `D`. -/
def pointsOnEquiv {n : ℕ} (D : Finset (ZMod n)) (l : CyclicLine n D) :
    {p : ZMod n // p ∈ l} ≃ {d : ZMod n // d ∈ D} :=
  ⟨fun p ↦ ⟨p.val - l.shift, p.property⟩, fun d ↦ ⟨d.val + l.shift, by simp [d.property]⟩,
    fun p ↦ by ext; simp, fun d ↦ by ext; simp⟩

/-- Every point `p : ZMod n` (`[NeZero n]`) lies on `D.card` lines of `CyclicLine n D`. -/
@[simp, grind =] lemma lineCount_eq {n : ℕ} [NeZero n] (D : Finset (ZMod n))
    (p : ZMod n) : lineCount (CyclicLine n D) p = D.card := by
  rw [lineCount, Nat.card_eq_fintype_card, Fintype.card_congr (linesThroughEquiv D p),
    Fintype.card_coe]

/-- Every line `l : CyclicLine n D` (`[NeZero n]`) contains `D.card` points of `ZMod n`. -/
@[simp, grind =] lemma pointCount_eq {n : ℕ} [NeZero n] (D : Finset (ZMod n))
    (l : CyclicLine n D) : pointCount (ZMod n) l = D.card := by
  rw [pointCount, Nat.card_eq_fintype_card, Fintype.card_congr (pointsOnEquiv D l),
    Fintype.card_coe]

/-- Every cyclic difference configuration on `ZMod n` (`[NeZero n]`) is `#D`-symmetric. -/
instance instIsSymmetricConfig (n : ℕ) [NeZero n] (D : Finset (ZMod n)) :
    IsSymmetricConfig (ZMod n) (CyclicLine n D) D.card :=
  { lineCount_eq := lineCount_eq D, pointCount_eq := pointCount_eq D }

/-- If nonzero differences in `D` are uniquely represented, `(ZMod n, CyclicLine n D)` is partial
linear. -/
lemma partialLinear_of_sub_inj {n : ℕ} {D : Finset (ZMod n)}
    (hD : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, ∀ d ∈ D, a - b = c - d → a = b ∨ a = c) :
    PartialLinear (ZMod n) (CyclicLine n D) where
  eq_or_eq {p₁ p₂ l₁ l₂} h₁₁ h₂₁ h₁₂ h₂₂ := by
    have hsub : (p₁ - l₁.shift) - (p₂ - l₁.shift) = (p₁ - l₂.shift) - (p₂ - l₂.shift) := by abel
    rcases hD _ h₁₁ _ h₂₁ _ h₁₂ _ h₂₂ hsub with hab | hac
    · exact Or.inl (sub_left_inj.mp hab)
    · refine Or.inr (ext ?_); simpa using congrArg (fun x ↦ p₁ - x) hac

end CyclicLine

/-- Base difference pair `{0, 1}` on `ZMod 4`, realizing the `4`-cycle configuration. -/
def zmodFourPairSet : Finset (ZMod 4) := {0, 1}

/-- Definitional unfolding of `Configuration.zmodFourPairSet`. -/
lemma zmodFourPairSet_def : zmodFourPairSet = ({0, 1} : Finset (ZMod 4)) := rfl

/-- Line type of the `4`-cycle configuration on `ZMod 4`. -/
abbrev ZModFourCycleLine : Type := CyclicLine 4 zmodFourPairSet

/-- The `4`-cycle configuration `(ZMod 4, ZModFourCycleLine)` is partial linear. -/
instance instPartialLinearZModFourCycle : PartialLinear (ZMod 4) ZModFourCycleLine :=
  CyclicLine.partialLinear_of_sub_inj (by decide)

/-- The `4`-cycle configuration `(ZMod 4, ZModFourCycleLine)` is `2`-symmetric. -/
instance instIsSymmetricConfigZModFourCycle : IsSymmetricConfig (ZMod 4) ZModFourCycleLine 2 where
  lineCount_eq p := (CyclicLine.lineCount_eq zmodFourPairSet p).trans (by decide)
  pointCount_eq l := (CyclicLine.pointCount_eq zmodFourPairSet l).trans (by decide)

/-- Strict inequality in the tactical point lower bound on `(ZMod 4, ZModFourCycleLine)`:
`2 * (2 - 1) + 1 = 3 < 4 = Nat.card (ZMod 4)`, with opposite residues `p` and `p + 2` lying on no
common line for every `p : ZMod 4`. -/
theorem card_zmodFourCycle_gt_bound :
    2 * (2 - 1) + 1 < Nat.card (ZMod 4) ∧
      ∀ p : ZMod 4, ¬ ∃ l : ZModFourCycleLine, p ∈ l ∧ p + 2 ∈ l := by
  refine ⟨by simp, fun p ⟨⟨s⟩, hp, hp₂⟩ ↦ ?_⟩
  revert p s hp hp₂; decide

/-- Planar cyclic difference set `{0, 1, 3}` in `ZMod 7` realizing the Fano plane `PG(2, 2)`. -/
def fanoDiffSet : Finset (ZMod 7) := {0, 1, 3}

/-- Definitional unfolding of `Configuration.fanoDiffSet`. -/
lemma fanoDiffSet_def : fanoDiffSet = ({0, 1, 3} : Finset (ZMod 7)) := rfl

/-- Line type of the cyclic Fano configuration on `ZMod 7`. -/
abbrev FanoCyclicLine : Type := CyclicLine 7 fanoDiffSet

/-- Dual incidence instance for `FanoCyclicLine`. -/
instance instMembershipDualFanoCyclicLine :
    Membership (Dual FanoCyclicLine) (Dual (ZMod 7)) :=
  Configuration.instMembershipDual (ZMod 7) FanoCyclicLine

/-- The cyclic Fano configuration `(ZMod 7, FanoCyclicLine)` is partial linear. -/
instance instPartialLinearFanoCyclic : PartialLinear (ZMod 7) FanoCyclicLine :=
  CyclicLine.partialLinear_of_sub_inj (by decide)

/-- The cyclic Fano configuration `(ZMod 7, FanoCyclicLine)` is `3`-symmetric. -/
instance instIsSymmetricConfigFanoCyclic : IsSymmetricConfig (ZMod 7) FanoCyclicLine 3 where
  lineCount_eq p := (CyclicLine.lineCount_eq fanoDiffSet p).trans (by decide)
  pointCount_eq l := (CyclicLine.pointCount_eq fanoDiffSet l).trans (by decide)

/-- Sharp equality in the tactical point lower bound on `(ZMod 7, FanoCyclicLine)`
(`Nat.card = 7 = 3 * (3 - 1) + 1`), together with pairwise collinearity of distinct points. -/
theorem card_fanoCyclic_eq_bound :
    Nat.card (ZMod 7) = 3 * (3 - 1) + 1 ∧
      ∀ p₁ p₂ : ZMod 7, p₁ ≠ p₂ → ∃ l : FanoCyclicLine, p₁ ∈ l ∧ p₂ ∈ l := by
  have hcard : Nat.card (ZMod 7) = 3 * (3 - 1) + 1 := by simp
  exact ⟨hcard, (IsTactical.card_points_eq_iff (P := ZMod 7) (L := FanoCyclicLine)
    (r := 3) (k := 3)).mp hcard⟩

/-- Explicit correlation `π` (`p ↦ ⟨-p⟩`, `l ↦ -l.shift`) on the cyclic Fano plane. -/
def fanoPolarity : Iso (ZMod 7) FanoCyclicLine (Dual FanoCyclicLine) (Dual (ZMod 7)) where
  pointEquiv := ⟨fun p ↦ Dual.toDual ⟨-p⟩, fun l ↦ -(Dual.ofDual l).shift, neg_neg,
    fun _ ↦ Dual.ofDual.injective (CyclicLine.ext (neg_neg _))⟩
  lineEquiv := ⟨fun l ↦ Dual.toDual (-l.shift), fun p ↦ ⟨-(Dual.ofDual p)⟩,
    fun _ ↦ CyclicLine.ext (neg_neg _), fun p ↦ Dual.ofDual.injective (neg_neg (Dual.ofDual p))⟩
  mem_iff' {p l} := by
    change Dual.toDual (⟨-p⟩ : FanoCyclicLine) ∈ Dual.toDual (-l.shift) ↔ p ∈ l
    rw [Dual.mem_toDual, CyclicLine.mem_iff, CyclicLine.mem_iff, neg_sub_neg]

/-- Definitional unfolding of `Configuration.fanoPolarity.pointEquiv`. -/
lemma fanoPolarity_pointEquiv_def :
    fanoPolarity.pointEquiv = ⟨fun p ↦ Dual.toDual ⟨-p⟩, fun l ↦ -(Dual.ofDual l).shift,
      neg_neg, fun _ ↦ Dual.ofDual.injective (CyclicLine.ext (neg_neg _))⟩ := rfl

/-- Definitional unfolding of `Configuration.fanoPolarity.lineEquiv`. -/
lemma fanoPolarity_lineEquiv_def :
    fanoPolarity.lineEquiv = ⟨fun l ↦ Dual.toDual (-l.shift), fun p ↦ ⟨-(Dual.ofDual p)⟩,
      fun _ ↦ CyclicLine.ext (neg_neg _),
      fun p ↦ Dual.ofDual.injective (neg_neg (Dual.ofDual p))⟩ := rfl

/-- Evaluation of `Configuration.fanoPolarity.pointEquiv` on a point `p : ZMod 7`. -/
@[simp, grind =] lemma fanoPolarity_pointEquiv_apply (p : ZMod 7) :
    Dual.ofDual (fanoPolarity.pointEquiv p) = ⟨-p⟩ := rfl

/-- Evaluation of `Configuration.fanoPolarity.lineEquiv` on a line `l : FanoCyclicLine`. -/
@[simp, grind =] lemma fanoPolarity_lineEquiv_apply (l : FanoCyclicLine) :
    Dual.ofDual (fanoPolarity.lineEquiv l) = -l.shift := rfl

/-- `fanoPolarity` is an involutive incidence polarity on `(ZMod 7, FanoCyclicLine)`. -/
theorem isPolarity_fanoPolarity : IsPolarity fanoPolarity :=
  fun p ↦ Dual.toDual.injective (neg_neg p)

/-- `fanoPolarity` admits both an absolute point (`0`) and a non-absolute point (`1`). -/
theorem exists_absolute_and_nonAbsolute_fanoPolarity :
    IsAbsolutePoint fanoPolarity 0 ∧ ¬ IsAbsolutePoint fanoPolarity 1 := by
  simp only [isAbsolutePoint_iff, fanoPolarity_pointEquiv_apply]; decide

/-- `fanoPolarity` admits both an absolute line (`⟨0⟩`) and a non-absolute line (`⟨1⟩`). -/
theorem exists_absoluteLine_and_nonAbsoluteLine_fanoPolarity :
    IsAbsoluteLine fanoPolarity ⟨0⟩ ∧ ¬ IsAbsoluteLine fanoPolarity ⟨1⟩ := by
  simp only [isAbsoluteLine_iff, fanoPolarity_lineEquiv_apply]; decide

/-- Non-involutive order-`6` correlation on the cyclic Fano plane (`p ↦ ⟨-(2p + 1)⟩`,
`l ↦ -2 * l.shift`), witnessing `¬ IsPolarity` on a `[Nontrivial]` configuration. -/
def fanoNonPolarity : Iso (ZMod 7) FanoCyclicLine (Dual FanoCyclicLine) (Dual (ZMod 7)) where
  pointEquiv := ⟨fun p ↦ Dual.toDual ⟨-(2 * p + 1)⟩, fun l ↦ 4 * (-(Dual.ofDual l).shift - 1),
    by decide, fun l ↦ Dual.ofDual.injective <| CyclicLine.ext <|
      (by decide : ∀ s : ZMod 7, -(2 * (4 * (-s - 1)) + 1) = s) (Dual.ofDual l).shift⟩
  lineEquiv := ⟨fun l ↦ Dual.toDual (-2 * l.shift), fun p ↦ ⟨-4 * Dual.ofDual p⟩,
    fun l ↦ CyclicLine.ext ((by decide : ∀ s : ZMod 7, -4 * (-2 * s) = s) l.shift),
    fun p ↦ Dual.ofDual.injective ((by decide : ∀ x : ZMod 7, -2 * (-4 * x) = x) (Dual.ofDual p))⟩
  mem_iff' {p l} := by
    change Dual.toDual (⟨-(2 * p + 1)⟩ : FanoCyclicLine) ∈ Dual.toDual (-2 * l.shift) ↔ p ∈ l
    rw [Dual.mem_toDual, CyclicLine.mem_iff, CyclicLine.mem_iff]
    have hd : ∀ d : ZMod 7, 2 * d + 1 ∈ fanoDiffSet ↔ d ∈ fanoDiffSet := by decide
    have heq : (-2 * l.shift) - -(2 * p + 1) = 2 * (p - l.shift) + 1 := by ring
    rw [heq]; exact hd (p - l.shift)

/-- `fanoNonPolarity` is a correlation of `(ZMod 7, FanoCyclicLine)` that is not a polarity. -/
theorem not_isPolarity_fanoNonPolarity : ¬ IsPolarity fanoNonPolarity := by
  intro h
  have h0 : Dual.ofDual (fanoNonPolarity.lineEquiv (fanoNonPolarity.pointEquiv 0)) =
      Dual.ofDual (Dual.toDual (0 : ZMod 7)) := congrArg Dual.ofDual (h 0)
  change (-2 * -((2 : ZMod 7) * 0 + 1) : ZMod 7) = 0 at h0
  revert h0; decide

/-- Cyclic difference set `{0, 1, 2}` on `ZMod 4` is not partial linear: lines `⟨0⟩` and `⟨1⟩`
are distinct yet both contain distinct points `1` and `2`. -/
theorem not_partialLinear_zmodFourTriple :
    ¬ PartialLinear (ZMod 4) (CyclicLine 4 ({0, 1, 2} : Finset (ZMod 4))) := by
  intro h
  have h₁₀ : (1 : ZMod 4) ∈ (⟨0⟩ : CyclicLine 4 ({0, 1, 2} : Finset (ZMod 4))) := by decide
  have h₂₀ : (2 : ZMod 4) ∈ (⟨0⟩ : CyclicLine 4 ({0, 1, 2} : Finset (ZMod 4))) := by decide
  have h₁₁ : (1 : ZMod 4) ∈ (⟨1⟩ : CyclicLine 4 ({0, 1, 2} : Finset (ZMod 4))) := by decide
  have h₂₁ : (2 : ZMod 4) ∈ (⟨1⟩ : CyclicLine 4 ({0, 1, 2} : Finset (ZMod 4))) := by decide
  rcases h.eq_or_eq h₁₀ h₂₀ h₁₁ h₂₁ with hp | hl
  · revert hp; decide
  · have hs : (0 : ZMod 4) = 1 := congrArg CyclicLine.shift hl
    revert hs; decide

/-- Non-regular incidence witness on `Fin 3` points and `Fin 2` lines: line `0` is `{0, 1}` while
line `1` is `{0}`, failing both `IsPointRegular` and `IsLineRegular` for every degree. -/
theorem exists_nontrivial_not_pointRegular_and_not_lineRegular :
    ∃ (m : Membership (Fin 3) (Fin 2)),
      (∀ r : ℕ, ¬ @IsPointRegular (Fin 3) (Fin 2) m r) ∧
      (∀ k : ℕ, ¬ @IsLineRegular (Fin 3) (Fin 2) m k) := by
  let m : Membership (Fin 3) (Fin 2) := ⟨fun l p ↦ (l = 0 ∧ p ≠ 2) ∨ (l = 1 ∧ p = 0)⟩
  let _ : Membership (Fin 3) (Fin 2) := m
  let _ : ∀ p : Fin 3, ∀ l : Fin 2, Decidable (p ∈ l) := fun p l ↦
    inferInstanceAs (Decidable ((l = 0 ∧ p ≠ 2) ∨ (l = 1 ∧ p = 0)))
  have hlc0 : lineCount (Fin 2) (0 : Fin 3) = 2 := by
    rw [lineCount, Nat.card_eq_fintype_card]; decide
  have hlc2 : lineCount (Fin 2) (2 : Fin 3) = 0 := by
    rw [lineCount, Nat.card_eq_fintype_card]; decide
  have hpc0 : pointCount (Fin 3) (0 : Fin 2) = 2 := by
    rw [pointCount, Nat.card_eq_fintype_card]; decide
  have hpc1 : pointCount (Fin 3) (1 : Fin 2) = 1 := by
    rw [pointCount, Nat.card_eq_fintype_card]; decide
  exact ⟨m, fun r hr ↦ by have := hr.lineCount_eq 0; have := hr.lineCount_eq 2; omega,
    fun k hk ↦ by have := hk.pointCount_eq 0; have := hk.pointCount_eq 1; omega⟩

/-- `[Nontrivial]` negative witness on `(Fin 3, Fin 2)` failing both `IsTactical` and
`IsSymmetricConfig` for all degrees. -/
theorem exists_nontrivial_not_tactical_and_not_symmetricConfig :
    ∃ (m : Membership (Fin 3) (Fin 2)),
      (∀ r k : ℕ, ¬ @IsTactical (Fin 3) (Fin 2) m r k) ∧
      (∀ k : ℕ, ¬ @IsSymmetricConfig (Fin 3) (Fin 2) m k) := by
  obtain ⟨m, hpr, -⟩ := exists_nontrivial_not_pointRegular_and_not_lineRegular
  exact ⟨m, fun r _ h ↦ hpr r h.toIsPointRegular, fun k h ↦ hpr k h.toIsPointRegular⟩

end Configuration

end
