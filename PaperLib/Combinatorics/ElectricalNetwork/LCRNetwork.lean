/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ElectricalNetwork.WheatstoneBridge
public import Mathlib.Data.Fintype.Sum
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Concrete LCR Elements and Two-Terminal LCR Impedance Networks

Idealized passive and active two-terminal electrical components (resistors, nonzero-capacitance
capacitors, and inductors) over a field `F`, finite directed LCR networks `LCRNetwork V E F` with
realized impedance in `RatFunc F`, impedance-to-admittance element duality, and network composition
operations (single-edge, negation, nonzero scaling, series, parallel, and special Wheatstone
bridge substitution).

## Main declarations

- `ElectricalNetwork.LCRElement`, `LCRElement.impedance`, `LCRElement.neg`,
  `LCRElement.neg_impedance`, `LCRElement.scale`, `LCRElement.scale_impedance`,
  `LCRElement.IsInvertible`, `LCRElement.impedance_ne_zero`, `LCRElement.dual`,
  `LCRElement.dual_impedance`: concrete LCR elements, impedances in `RatFunc F`, scaling, and
  impedance-to-admittance duality.
- `ElectricalNetwork.LCRNetwork`, `LCRNetwork.toImpedanceNetwork`, `LCRNetwork.reindex`,
  `LCRNetwork.HasImpedance`, `LCRNetwork.reindex_hasImpedance_iff`: finite directed LCR networks
  and two-terminal realized impedance over `RatFunc F`.
- `ElectricalNetwork.LCRNetwork.singleEdge`, `LCRNetwork.hasImpedance_singleEdge`,
  `LCRNetwork.negImp`, `LCRNetwork.HasImpedance.negImp`, `LCRNetwork.scaleImp`,
  `LCRNetwork.HasImpedance.scaleImp`, `LCRNetwork.series`, `LCRNetwork.HasImpedance.series`,
  `LCRNetwork.parallel`, `LCRNetwork.HasImpedance.parallel`, `LCRNetwork.wheatstoneSubst`,
  `LCRNetwork.HasImpedance.wheatstoneSubst`, `LCRNetwork.specialWheatstone`,
  `LCRNetwork.HasImpedance.specialWheatstone`: LCR network combinators and impedance laws.

## References

* Andrew Mackay, *Representation of arbitrary rational functions and polynomials by non-Foster
  resistor-capacitor-inductor networks*, arXiv:2609.06047 (2026) (source licensed under CC BY
  4.0).
-/

public section

namespace ElectricalNetwork

universe u u' v v' w

section LCRElements

/-- An idealized passive or active two-terminal LCR component over scalar field `F`: a resistor of
resistance `r`, a capacitor of nonzero capacitance `c`, or an inductor of inductance `l`. -/
inductive LCRElement (F : Type u) [Zero F] where
  /-- A resistor of impedance `r` (possibly negative in active networks). -/
  | resistor (r : F)
  /-- A capacitor of nonzero capacitance `c` and impedance `1 / (s * c)`. -/
  | capacitor (c : F) (hc : c ≠ 0)
  /-- An inductor of inductance `l` and impedance `s * l`. -/
  | inductor (l : F)

namespace LCRElement

private lemma ratFuncC_ne_zero {F : Type u} [Field F] {a : F} (ha : a ≠ 0) :
    RatFunc.C a ≠ 0 := by
  rw [← map_zero RatFunc.C]
  exact RatFunc.C_injective.ne ha

/-- Frequency-domain impedance of an LCR element in `RatFunc F`. -/
noncomputable def impedance {F : Type u} [Field F] : LCRElement F → RatFunc F
  | .resistor r => RatFunc.C r
  | .capacitor c _ => (RatFunc.X * RatFunc.C c)⁻¹
  | .inductor l => RatFunc.X * RatFunc.C l

theorem impedance_def {F : Type u} [Field F] (e : LCRElement F) :
    e.impedance = match e with
      | .resistor r => RatFunc.C r
      | .capacitor c _ => (RatFunc.X * RatFunc.C c)⁻¹
      | .inductor l => RatFunc.X * RatFunc.C l := by cases e <;> rfl

@[simp, grind =] theorem impedance_resistor {F : Type u} [Field F] (r : F) :
    (LCRElement.resistor r).impedance = RatFunc.C r := by rfl

@[simp, grind =] theorem impedance_capacitor {F : Type u} [Field F] (c : F) (hc : c ≠ 0) :
    (LCRElement.capacitor c hc).impedance = (RatFunc.X * RatFunc.C c)⁻¹ := by rfl

@[simp, grind =] theorem impedance_inductor {F : Type u} [Field F] (l : F) :
    (LCRElement.inductor l).impedance = RatFunc.X * RatFunc.C l := by rfl

/-- Negate the parameter of an LCR element. -/
def neg {F : Type u} [SubtractionMonoid F] : LCRElement F → LCRElement F
  | .resistor r => .resistor (-r)
  | .capacitor c hc => .capacitor (-c) (neg_ne_zero.mpr hc)
  | .inductor l => .inductor (-l)

theorem neg_def {F : Type u} [SubtractionMonoid F] (e : LCRElement F) :
    e.neg = match e with
      | .resistor r => .resistor (-r)
      | .capacitor c hc => .capacitor (-c) (neg_ne_zero.mpr hc)
      | .inductor l => .inductor (-l) := by cases e <;> rfl

@[simp, grind =] theorem neg_resistor {F : Type u} [SubtractionMonoid F] (r : F) :
    (LCRElement.resistor r).neg = .resistor (-r) := by rfl

@[simp, grind =] theorem neg_capacitor {F : Type u} [SubtractionMonoid F] (c : F) (hc : c ≠ 0) :
    (LCRElement.capacitor c hc).neg = .capacitor (-c) (neg_ne_zero.mpr hc) := by rfl

@[simp, grind =] theorem neg_inductor {F : Type u} [SubtractionMonoid F] (l : F) :
    (LCRElement.inductor l).neg = .inductor (-l) := by rfl

/-- Negating an LCR element negates its impedance in `RatFunc F`. -/
@[simp, grind =] theorem neg_impedance {F : Type u} [Field F] (e : LCRElement F) :
    e.neg.impedance = -e.impedance := by
  cases e with
  | resistor r => simp
  | capacitor c hc => simp [inv_neg, mul_neg]
  | inductor l => simp

/-- Scale the impedance of an LCR element by a nonzero scalar `a` (`R ↦ aR`, `L ↦ aL`, `C ↦ C/a`).
-/
def scale {F : Type u} [Field F] {a : F} (ha : a ≠ 0) : LCRElement F → LCRElement F
  | .resistor r => .resistor (a * r)
  | .capacitor c hc => .capacitor (c / a) (div_ne_zero hc ha)
  | .inductor l => .inductor (a * l)

theorem scale_def {F : Type u} [Field F] {a : F} (ha : a ≠ 0) (e : LCRElement F) :
    e.scale ha = match e with
      | .resistor r => .resistor (a * r)
      | .capacitor c hc => .capacitor (c / a) (div_ne_zero hc ha)
      | .inductor l => .inductor (a * l) := by cases e <;> rfl

@[simp, grind =] theorem scale_resistor {F : Type u} [Field F] {a : F} (ha : a ≠ 0) (r : F) :
    (LCRElement.resistor r).scale ha = .resistor (a * r) := by rfl

@[simp, grind =] theorem scale_capacitor {F : Type u} [Field F] {a : F} (ha : a ≠ 0)
    (c : F) (hc : c ≠ 0) :
    (LCRElement.capacitor c hc).scale ha = .capacitor (c / a) (div_ne_zero hc ha) := by rfl

@[simp, grind =] theorem scale_inductor {F : Type u} [Field F] {a : F} (ha : a ≠ 0) (l : F) :
    (LCRElement.inductor l).scale ha = .inductor (a * l) := by rfl

/-- Scaling an LCR element by `a ≠ 0` multiplies its impedance by `RatFunc.C a`. -/
@[simp, grind =] theorem scale_impedance {F : Type u} [Field F] {a : F} (ha : a ≠ 0)
    (e : LCRElement F) : (e.scale ha).impedance = RatFunc.C a * e.impedance := by
  cases e with
  | resistor r => simp [map_mul]
  | capacitor c hc =>
    have haC : RatFunc.C a ≠ 0 := ratFuncC_ne_zero ha
    have hcC : RatFunc.C c ≠ 0 := ratFuncC_ne_zero hc
    simp only [scale_capacitor, impedance_capacitor, map_div₀]
    field_simp [RatFunc.X_ne_zero, haC, hcC]
  | inductor l => simp only [scale_inductor, impedance_inductor, map_mul]; ring

/-- Predicate asserting that an LCR element has nonzero parameter (nonzero impedance). -/
def IsInvertible {F : Type u} [Field F] : LCRElement F → Prop
  | .resistor r => r ≠ 0
  | .capacitor _ _ => True
  | .inductor l => l ≠ 0

theorem isInvertible_def {F : Type u} [Field F] (e : LCRElement F) :
    e.IsInvertible = match e with
      | .resistor r => r ≠ 0
      | .capacitor _ _ => True
      | .inductor l => l ≠ 0 := by cases e <;> rfl

@[simp, grind =] theorem isInvertible_resistor_iff {F : Type u} [Field F] (r : F) :
    (LCRElement.resistor r).IsInvertible ↔ r ≠ 0 := by rfl

@[simp, grind =] theorem isInvertible_capacitor_iff {F : Type u} [Field F] (c : F) (hc : c ≠ 0) :
    (LCRElement.capacitor c hc).IsInvertible ↔ True := by rfl

@[simp, grind =] theorem isInvertible_inductor_iff {F : Type u} [Field F] (l : F) :
    (LCRElement.inductor l).IsInvertible ↔ l ≠ 0 := by rfl

/-- An invertible LCR element has nonzero impedance in `RatFunc F`. -/
theorem impedance_ne_zero {F : Type u} [Field F] {e : LCRElement F} (h : e.IsInvertible) :
    e.impedance ≠ 0 := by
  cases e with
  | resistor r => exact ratFuncC_ne_zero h
  | capacitor c hc =>
    exact inv_ne_zero (mul_ne_zero RatFunc.X_ne_zero (ratFuncC_ne_zero hc))
  | inductor l =>
    exact mul_ne_zero RatFunc.X_ne_zero (ratFuncC_ne_zero h)

/-- Impedance-to-admittance dual of an invertible LCR element: `R ↦ R⁻¹`, `C ↦ L = C`, `L ↦ C = L`.
-/
def dual {F : Type u} [Field F] : (e : LCRElement F) → e.IsInvertible → LCRElement F
  | .resistor r, _ => .resistor r⁻¹
  | .capacitor c _hc, _ => .inductor c
  | .inductor l, hl => .capacitor l hl

@[simp, grind =] theorem dual_resistor {F : Type u} [Field F] (r : F)
    (h : (LCRElement.resistor r).IsInvertible) :
    LCRElement.dual (.resistor r) h = .resistor r⁻¹ := by rfl

@[simp, grind =] theorem dual_capacitor {F : Type u} [Field F] (c : F) (hc : c ≠ 0)
    (h : (LCRElement.capacitor c hc).IsInvertible) :
    LCRElement.dual (.capacitor c hc) h = .inductor c := by rfl

@[simp, grind =] theorem dual_inductor {F : Type u} [Field F] (l : F)
    (h : (LCRElement.inductor l).IsInvertible) :
    LCRElement.dual (.inductor l) h = .capacitor l ((isInvertible_inductor_iff l).mp h) := by rfl

/-- The dual of an invertible LCR element has reciprocal impedance `(e.impedance)⁻¹`. -/
@[simp, grind =] theorem dual_impedance {F : Type u} [Field F] {e : LCRElement F}
    (h : e.IsInvertible) : (e.dual h).impedance = (e.impedance)⁻¹ := by
  cases e with
  | resistor r => simp
  | capacitor c hc => simp
  | inductor l => simp

end LCRElement

end LCRElements

section LCRNetworks

/-- A finite directed LCR network with edge labels in `LCRElement F` and distinct terminals. -/
@[ext]
structure LCRNetwork (V : Type u) (E : Type v) (F : Type w) [Zero F] where
  /-- Source (tail) vertex of each directed edge. -/
  src : E → V
  /-- Target (head) vertex of each directed edge. -/
  dst : E → V
  /-- LCR element placed on each edge. -/
  elem : E → LCRElement F
  /-- Positive external terminal. -/
  source : V
  /-- Negative external terminal. -/
  sink : V
  /-- The two external terminals are distinct. -/
  source_ne_sink : source ≠ sink

namespace LCRNetwork

/-- Underlying `ImpedanceNetwork` over `RatFunc F` obtained by taking element impedances. -/
@[expose] noncomputable def toImpedanceNetwork {V : Type u} {E : Type v} {F : Type w} [Field F]
    (N : LCRNetwork V E F) : ImpedanceNetwork V E (RatFunc F) where
  src := N.src; dst := N.dst; imp e := (N.elem e).impedance
  source := N.source; sink := N.sink; source_ne_sink := N.source_ne_sink

@[simp, grind =] theorem toImpedanceNetwork_src {V : Type u} {E : Type v} {F : Type w} [Field F]
    (N : LCRNetwork V E F) (e : E) : N.toImpedanceNetwork.src e = N.src e := by rfl

@[simp, grind =] theorem toImpedanceNetwork_dst {V : Type u} {E : Type v} {F : Type w} [Field F]
    (N : LCRNetwork V E F) (e : E) : N.toImpedanceNetwork.dst e = N.dst e := by rfl

@[simp, grind =] theorem toImpedanceNetwork_imp {V : Type u} {E : Type v} {F : Type w} [Field F]
    (N : LCRNetwork V E F) (e : E) : N.toImpedanceNetwork.imp e = (N.elem e).impedance := by rfl

@[simp, grind =] theorem toImpedanceNetwork_source {V : Type u} {E : Type v} {F : Type w} [Field F]
    (N : LCRNetwork V E F) : N.toImpedanceNetwork.source = N.source := by rfl

@[simp, grind =] theorem toImpedanceNetwork_sink {V : Type u} {E : Type v} {F : Type w} [Field F]
    (N : LCRNetwork V E F) : N.toImpedanceNetwork.sink = N.sink := by rfl

/-- Relabel vertices and edges of an `LCRNetwork` along bijections `eV` and `eE`. -/
def reindex {V : Type u} {V' : Type u'} {E : Type v} {E' : Type v'} {F : Type w} [Zero F]
    (eV : V ≃ V') (eE : E ≃ E') (N : LCRNetwork V E F) : LCRNetwork V' E' F where
  src e' := eV (N.src (eE.symm e')); dst e' := eV (N.dst (eE.symm e'))
  elem e' := N.elem (eE.symm e'); source := eV N.source; sink := eV N.sink
  source_ne_sink := eV.injective.ne N.source_ne_sink

theorem toImpedanceNetwork_reindex {V : Type u} {V' : Type u'} {E : Type v} {E' : Type v'}
    {F : Type w} [Field F] (eV : V ≃ V') (eE : E ≃ E') (N : LCRNetwork V E F) :
    (N.reindex eV eE).toImpedanceNetwork = N.toImpedanceNetwork.reindex eV eE := by
  ext e <;> simp [toImpedanceNetwork, reindex]

/-- `N` realizes two-terminal impedance `Z : RatFunc F` if its induced impedance network has
linear impedance `Z`. -/
def HasImpedance {V : Type u} {E : Type v} {F : Type w} [Field F] [DecidableEq V] [Fintype E]
    (N : LCRNetwork V E F) (Z : RatFunc F) : Prop :=
  N.toImpedanceNetwork.LinearImpedance Z

theorem hasImpedance_def {V : Type u} {E : Type v} {F : Type w} [Field F] [DecidableEq V]
    [Fintype E] (N : LCRNetwork V E F) (Z : RatFunc F) :
    N.HasImpedance Z = N.toImpedanceNetwork.LinearImpedance Z := by rfl

theorem hasImpedance_iff {V : Type u} {E : Type v} {F : Type w} [Field F] [DecidableEq V]
    [Fintype E] (N : LCRNetwork V E F) (Z : RatFunc F) :
    N.HasImpedance Z ↔ N.toImpedanceNetwork.LinearImpedance Z := by rfl

/-- Reindexing an `LCRNetwork` preserves `HasImpedance`. -/
theorem reindex_hasImpedance_iff {V : Type u} {V' : Type u'} {E : Type v} {E' : Type v'}
    {F : Type w} [Field F] [DecidableEq V] [DecidableEq V'] [Fintype E] [Fintype E']
    (eV : V ≃ V') (eE : E ≃ E') (N : LCRNetwork V E F) (Z : RatFunc F) :
    (N.reindex eV eE).HasImpedance Z ↔ N.HasImpedance Z := by
  rw [hasImpedance_iff, hasImpedance_iff, toImpedanceNetwork_reindex]
  exact ImpedanceNetwork.reindex_linearImpedance_iff eV eE N.toImpedanceNetwork Z

/-- Two-terminal impedance realized by an `LCRNetwork` is unique. -/
theorem HasImpedance.unique {V : Type u} {E : Type v} {F : Type w} [Field F] [DecidableEq V]
    [Fintype E] {N : LCRNetwork V E F} {Z₁ Z₂ : RatFunc F}
    (h₁ : N.HasImpedance Z₁) (h₂ : N.HasImpedance Z₂) : Z₁ = Z₂ :=
  ImpedanceNetwork.LinearImpedance.unique h₁ h₂

/-- A single-edge LCR network on `Bool` with element `e`. -/
def singleEdge {F : Type w} [Zero F] (e : LCRElement F) : LCRNetwork Bool Unit F where
  src _ := false; dst _ := true; elem _ := e
  source := false; sink := true; source_ne_sink := Bool.false_ne_true

theorem toImpedanceNetwork_singleEdge {F : Type w} [Field F] (e : LCRElement F) :
    (singleEdge e).toImpedanceNetwork = ImpedanceNetwork.singleEdge e.impedance := by
  ext e <;> simp [toImpedanceNetwork, singleEdge]

/-- A single-edge LCR network realizes its element's impedance. -/
theorem hasImpedance_singleEdge {F : Type w} [Field F] (e : LCRElement F) :
    (singleEdge e).HasImpedance e.impedance := by
  rw [hasImpedance_iff, toImpedanceNetwork_singleEdge]
  exact ImpedanceNetwork.linearImpedance_singleEdge e.impedance

/-- Negate every LCR element in an `LCRNetwork`. -/
def negImp {V : Type u} {E : Type v} {F : Type w} [SubtractionMonoid F]
    (N : LCRNetwork V E F) : LCRNetwork V E F where
  src := N.src; dst := N.dst; elem e := (N.elem e).neg
  source := N.source; sink := N.sink; source_ne_sink := N.source_ne_sink

theorem toImpedanceNetwork_negImp {V : Type u} {E : Type v} {F : Type w} [Field F]
    (N : LCRNetwork V E F) :
    N.negImp.toImpedanceNetwork = N.toImpedanceNetwork.negImp := by
  ext e <;> simp [toImpedanceNetwork, negImp]

/-- Negating every element of an `LCRNetwork` negates its realized impedance. -/
theorem HasImpedance.negImp {V : Type u} {E : Type v} {F : Type w} [Field F] [DecidableEq V]
    [Fintype E] {N : LCRNetwork V E F} {Z : RatFunc F} (h : N.HasImpedance Z) :
    N.negImp.HasImpedance (-Z) := by
  rw [hasImpedance_iff, toImpedanceNetwork_negImp]
  exact ImpedanceNetwork.LinearImpedance.negImp h

/-- Scale every LCR element in an `LCRNetwork` by `a ≠ 0`. -/
def scaleImp {V : Type u} {E : Type v} {F : Type w} [Field F] {a : F} (ha : a ≠ 0)
    (N : LCRNetwork V E F) : LCRNetwork V E F where
  src := N.src; dst := N.dst; elem e := (N.elem e).scale ha
  source := N.source; sink := N.sink; source_ne_sink := N.source_ne_sink

theorem toImpedanceNetwork_scaleImp {V : Type u} {E : Type v} {F : Type w} [Field F]
    {a : F} (ha : a ≠ 0) (N : LCRNetwork V E F) :
    (N.scaleImp ha).toImpedanceNetwork = N.toImpedanceNetwork.scaleImp (RatFunc.C a) := by
  ext e <;> simp [toImpedanceNetwork, scaleImp]

/-- Scaling every element of an `LCRNetwork` by `a ≠ 0` scales its realized impedance by
`RatFunc.C a`. -/
theorem HasImpedance.scaleImp {V : Type u} {E : Type v} {F : Type w} [Field F] [DecidableEq V]
    [Fintype E] {a : F} (ha : a ≠ 0) {N : LCRNetwork V E F} {Z : RatFunc F}
    (h : N.HasImpedance Z) : (N.scaleImp ha).HasImpedance (RatFunc.C a * Z) := by
  rw [hasImpedance_iff, toImpedanceNetwork_scaleImp ha]
  refine ImpedanceNetwork.LinearImpedance.scaleImp ?_ h
  rw [← map_zero RatFunc.C]; exact RatFunc.C_injective.ne ha

/-- Series composition of two LCR networks, identifying `N₁.sink` with `N₂.source`. -/
def series {V₁ : Type u} {E₁ : Type v} {V₂ : Type u'} {E₂ : Type v'} {F : Type w} [Zero F]
    [DecidableEq V₂] (N₁ : LCRNetwork V₁ E₁ F) (N₂ : LCRNetwork V₂ E₂ F) :
    LCRNetwork (V₁ ⊕ {v : V₂ // v ≠ N₂.source}) (E₁ ⊕ E₂) F where
  src := Sum.elim (fun e₁ ↦ .inl (N₁.src e₁))
    (fun e₂ ↦ if h : N₂.src e₂ = N₂.source then .inl N₁.sink else .inr ⟨N₂.src e₂, h⟩)
  dst := Sum.elim (fun e₁ ↦ .inl (N₁.dst e₁))
    (fun e₂ ↦ if h : N₂.dst e₂ = N₂.source then .inl N₁.sink else .inr ⟨N₂.dst e₂, h⟩)
  elem := Sum.elim N₁.elem N₂.elem
  source := .inl N₁.source; sink := .inr ⟨N₂.sink, N₂.source_ne_sink.symm⟩
  source_ne_sink := Sum.inl_ne_inr

theorem toImpedanceNetwork_series {V₁ : Type u} {E₁ : Type v} {V₂ : Type u'} {E₂ : Type v'}
    {F : Type w} [Field F] [DecidableEq V₂] (N₁ : LCRNetwork V₁ E₁ F) (N₂ : LCRNetwork V₂ E₂ F) :
    (N₁.series N₂).toImpedanceNetwork = N₁.toImpedanceNetwork.series N₂.toImpedanceNetwork := by
  ext e
  · rcases e with e₁ | e₂ <;> simp [toImpedanceNetwork, series]
  · rcases e with e₁ | e₂ <;> simp [toImpedanceNetwork, series]
  · rcases e with e₁ | e₂ <;> simp [toImpedanceNetwork, series]
  · simp [toImpedanceNetwork, series]
  · simp [toImpedanceNetwork, series]

/-- Series composition adds realized LCR impedances. -/
theorem HasImpedance.series {V₁ : Type u} {E₁ : Type v} {V₂ : Type u'} {E₂ : Type v'} {F : Type w}
    [Field F] [Finite V₁] [Finite V₂] [DecidableEq V₁] [DecidableEq V₂] [Fintype E₁] [Fintype E₂]
    {N₁ : LCRNetwork V₁ E₁ F} {N₂ : LCRNetwork V₂ E₂ F} {Z₁ Z₂ : RatFunc F}
    (h₁ : N₁.HasImpedance Z₁) (h₂ : N₂.HasImpedance Z₂) :
    (N₁.series N₂).HasImpedance (Z₁ + Z₂) := by
  rw [hasImpedance_iff, toImpedanceNetwork_series]
  exact ImpedanceNetwork.LinearImpedance.series h₁ h₂

/-- Parallel composition of two LCR networks, identifying their `source` and `sink` terminals. -/
def parallel {V₁ : Type u} {E₁ : Type v} {V₂ : Type u'} {E₂ : Type v'} {F : Type w} [Zero F]
    [DecidableEq V₂] (N₁ : LCRNetwork V₁ E₁ F) (N₂ : LCRNetwork V₂ E₂ F) :
    LCRNetwork (V₁ ⊕ {v : V₂ // v ≠ N₂.source ∧ v ≠ N₂.sink}) (E₁ ⊕ E₂) F where
  src := Sum.elim (fun e₁ ↦ .inl (N₁.src e₁))
    (fun e₂ ↦ if hs : N₂.src e₂ = N₂.source then .inl N₁.source
      else if ht : N₂.src e₂ = N₂.sink then .inl N₁.sink else .inr ⟨N₂.src e₂, hs, ht⟩)
  dst := Sum.elim (fun e₁ ↦ .inl (N₁.dst e₁))
    (fun e₂ ↦ if hs : N₂.dst e₂ = N₂.source then .inl N₁.source
      else if ht : N₂.dst e₂ = N₂.sink then .inl N₁.sink else .inr ⟨N₂.dst e₂, hs, ht⟩)
  elem := Sum.elim N₁.elem N₂.elem
  source := .inl N₁.source; sink := .inl N₁.sink
  source_ne_sink := Sum.inl_injective.ne N₁.source_ne_sink

theorem toImpedanceNetwork_parallel {V₁ : Type u} {E₁ : Type v} {V₂ : Type u'} {E₂ : Type v'}
    {F : Type w} [Field F] [DecidableEq V₂] (N₁ : LCRNetwork V₁ E₁ F) (N₂ : LCRNetwork V₂ E₂ F) :
    (N₁.parallel N₂).toImpedanceNetwork =
      N₁.toImpedanceNetwork.parallel N₂.toImpedanceNetwork := by
  ext e
  · rcases e with e₁ | e₂ <;> simp [toImpedanceNetwork, parallel]
  · rcases e with e₁ | e₂ <;> simp [toImpedanceNetwork, parallel]
  · rcases e with e₁ | e₂ <;> simp [toImpedanceNetwork, parallel]
  · simp [toImpedanceNetwork, parallel]
  · simp [toImpedanceNetwork, parallel]

/-- Parallel composition combines realized LCR impedances harmonically when `Z₁ + Z₂ ≠ 0`. -/
theorem HasImpedance.parallel {V₁ : Type u} {E₁ : Type v} {V₂ : Type u'} {E₂ : Type v'}
    {F : Type w} [Field F] [Finite V₁] [Finite V₂] [DecidableEq V₁] [DecidableEq V₂]
    [Fintype E₁] [Fintype E₂] {N₁ : LCRNetwork V₁ E₁ F} {N₂ : LCRNetwork V₂ E₂ F}
    {Z₁ Z₂ : RatFunc F} (h₁ : N₁.HasImpedance Z₁) (h₂ : N₂.HasImpedance Z₂)
    (hsum : Z₁ + Z₂ ≠ 0) :
    (N₁.parallel N₂).HasImpedance ((Z₁ * Z₂) / (Z₁ + Z₂)) := by
  rw [hasImpedance_iff, toImpedanceNetwork_parallel]
  exact ImpedanceNetwork.LinearImpedance.parallel h₁ h₂ hsum

/-- Substitute five LCR subnetworks into the five arms of a Wheatstone bridge on `Fin 4`. -/
noncomputable def wheatstoneSubst {V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ : Type*} {F : Type w} [Field F]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃] [DecidableEq V₄]
    (N₀ : LCRNetwork V₀ E₀ F) (N₁ : LCRNetwork V₁ E₁ F) (N₂ : LCRNetwork V₂ E₂ F)
    (N₃ : LCRNetwork V₃ E₃ F) (N₄ : LCRNetwork V₄ E₄ F) :
    LCRNetwork (Fin 4 ⊕ ImpedanceNetwork.WheatstoneInt N₀.toImpedanceNetwork
      N₁.toImpedanceNetwork N₂.toImpedanceNetwork N₃.toImpedanceNetwork N₄.toImpedanceNetwork)
      (E₀ ⊕ E₁ ⊕ E₂ ⊕ E₃ ⊕ E₄) F where
  src := Sum.elim (fun e ↦ ImpedanceNetwork.embedTwo N₀.toImpedanceNetwork 0 1 .arm0 (N₀.src e))
    (Sum.elim (fun e ↦ ImpedanceNetwork.embedTwo N₁.toImpedanceNetwork 0 2 .arm1 (N₁.src e))
      (Sum.elim (fun e ↦ ImpedanceNetwork.embedTwo N₂.toImpedanceNetwork 1 3 .arm2 (N₂.src e))
        (Sum.elim (fun e ↦ ImpedanceNetwork.embedTwo N₃.toImpedanceNetwork 2 3 .arm3 (N₃.src e))
          (fun e ↦ ImpedanceNetwork.embedTwo N₄.toImpedanceNetwork 1 2 .arm4 (N₄.src e)))))
  dst := Sum.elim (fun e ↦ ImpedanceNetwork.embedTwo N₀.toImpedanceNetwork 0 1 .arm0 (N₀.dst e))
    (Sum.elim (fun e ↦ ImpedanceNetwork.embedTwo N₁.toImpedanceNetwork 0 2 .arm1 (N₁.dst e))
      (Sum.elim (fun e ↦ ImpedanceNetwork.embedTwo N₂.toImpedanceNetwork 1 3 .arm2 (N₂.dst e))
        (Sum.elim (fun e ↦ ImpedanceNetwork.embedTwo N₃.toImpedanceNetwork 2 3 .arm3 (N₃.dst e))
          (fun e ↦ ImpedanceNetwork.embedTwo N₄.toImpedanceNetwork 1 2 .arm4 (N₄.dst e)))))
  elem := Sum.elim N₀.elem (Sum.elim N₁.elem (Sum.elim N₂.elem (Sum.elim N₃.elem N₄.elem)))
  source := Sum.inl 0; sink := Sum.inl 3; source_ne_sink := Sum.inl_injective.ne (by decide)

theorem toImpedanceNetwork_wheatstoneSubst {V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ : Type*} {F : Type w}
    [Field F] [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃] [DecidableEq V₄]
    (N₀ : LCRNetwork V₀ E₀ F) (N₁ : LCRNetwork V₁ E₁ F) (N₂ : LCRNetwork V₂ E₂ F)
    (N₃ : LCRNetwork V₃ E₃ F) (N₄ : LCRNetwork V₄ E₄ F) :
    (wheatstoneSubst N₀ N₁ N₂ N₃ N₄).toImpedanceNetwork =
      ImpedanceNetwork.wheatstoneSubst N₀.toImpedanceNetwork N₁.toImpedanceNetwork
        N₂.toImpedanceNetwork N₃.toImpedanceNetwork N₄.toImpedanceNetwork := by
  ext e
  · rcases e with e | e | e | e | e <;> simp [toImpedanceNetwork, wheatstoneSubst]
  · rcases e with e | e | e | e | e <;> simp [toImpedanceNetwork, wheatstoneSubst]
  · rcases e with e | e | e | e | e <;> simp [toImpedanceNetwork, wheatstoneSubst]
  · simp [toImpedanceNetwork, wheatstoneSubst]
  · simp [toImpedanceNetwork, wheatstoneSubst]

/-- Five-arm Wheatstone substitution of LCR subnetworks realizes the Wheatstone bridge impedance.
-/
theorem HasImpedance.wheatstoneSubst {V₀ V₁ V₂ V₃ V₄ E₀ E₁ E₂ E₃ E₄ : Type*} {F : Type w}
    [Field F] [Finite V₀] [Finite V₁] [Finite V₂] [Finite V₃] [Finite V₄]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq V₃] [DecidableEq V₄]
    [Fintype E₀] [Fintype E₁] [Fintype E₂] [Fintype E₃] [Fintype E₄]
    {N₀ : LCRNetwork V₀ E₀ F} {N₁ : LCRNetwork V₁ E₁ F} {N₂ : LCRNetwork V₂ E₂ F}
    {N₃ : LCRNetwork V₃ E₃ F} {N₄ : LCRNetwork V₄ E₄ F} {Z₀ Z₁ Z₂ Z₃ Z₄ Z_W : RatFunc F}
    (h₀ : N₀.HasImpedance Z₀) (h₁ : N₁.HasImpedance Z₁) (h₂ : N₂.HasImpedance Z₂)
    (h₃ : N₃.HasImpedance Z₃) (h₄ : N₄.HasImpedance Z₄)
    (hW : (ImpedanceNetwork.wheatstoneBridge Z₀ Z₁ Z₂ Z₃ Z₄).LinearImpedance Z_W) :
    (wheatstoneSubst N₀ N₁ N₂ N₃ N₄).HasImpedance Z_W := by
  rw [hasImpedance_iff, toImpedanceNetwork_wheatstoneSubst]
  exact ImpedanceNetwork.LinearImpedance.wheatstoneSubst h₀ h₁ h₂ h₃ h₄ hW

/-- Special unbalanced Wheatstone LCR bridge with bridge subnetwork `Nb`, load subnetwork `NL`,
and reference resistor `r₀`. -/
noncomputable def specialWheatstone {V₀ V₁ : Type*} {E₀ E₁ : Type*} {F : Type w} [Field F]
    [DecidableEq V₀] [DecidableEq V₁] (r₀ : F) (Nb : LCRNetwork V₀ E₀ F)
    (NL : LCRNetwork V₁ E₁ F) :
    LCRNetwork (Fin 4 ⊕ ImpedanceNetwork.WheatstoneInt
      ((singleEdge (.resistor r₀)).series Nb).toImpedanceNetwork
      ((singleEdge (.resistor r₀)).series Nb.negImp).toImpedanceNetwork
      ((singleEdge (.resistor (-r₀))).series Nb).toImpedanceNetwork
      ((singleEdge (.resistor (-r₀))).series Nb.negImp).toImpedanceNetwork
      NL.toImpedanceNetwork)
      ((Unit ⊕ E₀) ⊕ (Unit ⊕ E₀) ⊕ (Unit ⊕ E₀) ⊕ (Unit ⊕ E₀) ⊕ E₁) F :=
  wheatstoneSubst
    ((singleEdge (.resistor r₀)).series Nb)
    ((singleEdge (.resistor r₀)).series Nb.negImp)
    ((singleEdge (.resistor (-r₀))).series Nb)
    ((singleEdge (.resistor (-r₀))).series Nb.negImp)
    NL

/-- The special unbalanced Wheatstone LCR bridge realizes `(Zb / RatFunc.C r₀) ^ 2 * ZL` whenever
`r₀ ≠ 0` and `(2 : F) ≠ 0`. -/
theorem HasImpedance.specialWheatstone {V₀ V₁ : Type*} {E₀ E₁ : Type*} {F : Type w} [Field F]
    [Finite V₀] [Finite V₁] [DecidableEq V₀] [DecidableEq V₁] [Fintype E₀] [Fintype E₁]
    {r₀ : F} (hr₀ : r₀ ≠ 0) (h2 : (2 : F) ≠ 0) {Nb : LCRNetwork V₀ E₀ F}
    {NL : LCRNetwork V₁ E₁ F} {Zb ZL : RatFunc F} (hb : Nb.HasImpedance Zb)
    (hL : NL.HasImpedance ZL) :
    (specialWheatstone r₀ Nb NL).HasImpedance ((Zb / RatFunc.C r₀) ^ 2 * ZL) := by
  have h0 : ((singleEdge (.resistor r₀)).series Nb).HasImpedance (RatFunc.C r₀ + Zb) :=
    (hasImpedance_singleEdge (.resistor r₀)).series hb
  have h1 : ((singleEdge (.resistor r₀)).series Nb.negImp).HasImpedance (RatFunc.C r₀ - Zb) := by
    simpa only [LCRElement.impedance_resistor, sub_eq_add_neg] using
      (hasImpedance_singleEdge (.resistor r₀)).series hb.negImp
  have h2arm : ((singleEdge (.resistor (-r₀))).series Nb).HasImpedance (Zb - RatFunc.C r₀) := by
    have h := (hasImpedance_singleEdge (.resistor (-r₀))).series hb
    rwa [LCRElement.impedance_resistor, map_neg, neg_add_eq_sub] at h
  have h3arm : ((singleEdge (.resistor (-r₀))).series Nb.negImp).HasImpedance
      (-Zb - RatFunc.C r₀) := by
    have h := (hasImpedance_singleEdge (.resistor (-r₀))).series hb.negImp
    rwa [LCRElement.impedance_resistor, map_neg, show -RatFunc.C r₀ + -Zb = -Zb - RatFunc.C r₀ by
      ring] at h
  have hr₀C : RatFunc.C r₀ ≠ 0 := by
    rw [← map_zero RatFunc.C]; exact RatFunc.C_injective.ne hr₀
  have h2C : (2 : RatFunc F) ≠ 0 := by
    rw [← map_ofNat (RatFunc.C : F →+* RatFunc F) 2, ← map_zero RatFunc.C]
    exact RatFunc.C_injective.ne h2
  exact HasImpedance.wheatstoneSubst h0 h1 h2arm h3arm hL
    (ImpedanceNetwork.linearImpedance_specialWheatstoneBridge hr₀C h2C)

end LCRNetwork

end LCRNetworks

end ElectricalNetwork
