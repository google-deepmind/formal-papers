/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Geometric.ComplexOfGroups.Basic

/-!
# Fundamental Groups of Categories and Complexes of Groups

This module formalizes the fundamental group `π₁(C, x₀)` of a small category via homotopy classes
of oriented edge loops, the fundamental group `π₁(Λ, σ₀)` of a complex of groups via `Λ`-loops and
`Λ`-homotopy (Bridson--Haefliger III.C.3.7), and the canonical group isomorphism
`π₁(Λ, σ₀) ≃* π₁(CΛ, σ₀)` identifying `π₁(Λ, σ₀)` with the fundamental group of the
Bridson--Haefliger category `CΛ` (Bridson--Haefliger III.C.A.12). All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `GeometricGroupTheory.CatHomotopyStep`, `GeometricGroupTheory.CatHomotopyRel`: elementary
  homotopy moves and homotopy equivalence on oriented edge paths in a small category.
* `GeometricGroupTheory.catLoopSetoid`, `GeometricGroupTheory.CategoryFundamentalGroup`:
  fundamental group `π₁(C, x₀)` of a small category with multiplication `[p] * [q] = [q.append p]`,
  identity `[.nil x₀]`, and inverse `[p]⁻¹ = [p.reverse]`.
* `GeometricGroupTheory.ComplexOfGroups.PathStep`, `GeometricGroupTheory.ComplexOfGroups.LoopPath`,
  `GeometricGroupTheory.ComplexOfGroups.Loop`: `Λ`-paths and `Λ`-loops in a complex of groups.
* `GeometricGroupTheory.ComplexOfGroups.LoopHomotopyStep`,
  `GeometricGroupTheory.ComplexOfGroups.LoopHomotopyRel`,
  `GeometricGroupTheory.ComplexOfGroups.loopSetoid`,
  `GeometricGroupTheory.ComplexOfGroups.fundamentalGroup`: `Λ`-homotopy and the fundamental group
  `π₁(Λ, σ₀)`.
* `GeometricGroupTheory.ComplexOfGroups.bhFundamentalGroup`: fundamental group `π₁(CΛ, σ₀)` of the
  Bridson--Haefliger category `CΛ`.

## Main results

* `GeometricGroupTheory.CatHomotopyRel.append`,
  `GeometricGroupTheory.CatHomotopyRel.append_reverse`,
  `GeometricGroupTheory.CatHomotopyRel.reverse_append`,
  `GeometricGroupTheory.CatHomotopyRel.reverse`: congruence and inversion laws for categorical
  path homotopy.
* `GeometricGroupTheory.CategoryFundamentalGroup.instGroup`: group structure on `π₁(C, x₀)`.
* `GeometricGroupTheory.ComplexOfGroups.LoopHomotopyRel.append`,
  `GeometricGroupTheory.ComplexOfGroups.LoopHomotopyRel.append_reverse`,
  `GeometricGroupTheory.ComplexOfGroups.LoopHomotopyRel.reverse_append`,
  `GeometricGroupTheory.ComplexOfGroups.LoopHomotopyRel.reverse`: congruence and inversion laws
  for `Λ`-homotopy.
* `GeometricGroupTheory.ComplexOfGroups.fundamentalGroup.instGroup`: group structure on
  `π₁(Λ, σ₀)`.
* `GeometricGroupTheory.ComplexOfGroups.fundamentalGroupEquivBH`: canonical group isomorphism
  `π₁(Λ, σ₀) ≃* π₁(CΛ, σ₀)` (Bridson--Haefliger III.C.A.12).

## References

* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999), Grundlehren der
  mathematischen Wissenschaften 319, Chapter III.C, Definitions 3.6–3.7 and Appendix A.12,
  doi:10.1007/978-3-662-12494-9, ISBN 978-3-540-64324-1.
* A. Haefliger, *Complexes of groups and orbihedra* (1991), Group Theory from a Geometrical
  Viewpoint (Trieste, 1990), 504--540, Sections 2–3, ISBN 981-02-0442-6, MR1170375.
* Joshua L. Faber, *Sheaves over complexes of groups and developability*, arXiv:2202.05899
  (2022) (source licensed under CC BY 4.0).

## Tags

complex of groups, scwol, Bridson-Haefliger category, fundamental group, geometric group theory
-/

universe u v w

open CategoryTheory

namespace GeometricGroupTheory

public section

/-! ### Fundamental group of a small category -/

/-- Elementary homotopy moves on edge paths in a category `C`: backtracking cancellation,
identity arrow elimination, and composition triangles. -/
inductive CatHomotopyStep {C : Type u} [Category.{v} C] :
    {x y : C} → EdgePath C x y → EdgePath C x y → Prop where
  /-- Cancellation of adjacent mutually reverse oriented edges. -/
  | cancel {x u w y : C} (p : EdgePath C x u) (e : OrientedEdge C u w)
      (q : EdgePath C u y) :
      CatHomotopyStep (p.append (.cons e (.cons e.rev q))) (p.append q)
  /-- Elimination of a forward identity arrow. -/
  | id_elim {x u y : C} (p : EdgePath C x u) (q : EdgePath C u y) :
      CatHomotopyStep (p.append (.cons (.fwd (𝟙 u)) q)) (p.append q)
  /-- Composition triangle replacing `b` followed by `a` with `b ≫ a`. -/
  | comp {x u₁ u₂ u₃ y : C} (p : EdgePath C x u₁)
      (b : u₁ ⟶ u₂) (a : u₂ ⟶ u₃) (q : EdgePath C u₃ y) :
      CatHomotopyStep
        (p.append (.cons (.fwd b) (.cons (.fwd a) q)))
        (p.append (.cons (.fwd (b ≫ a)) q))

/-- Homotopy equivalence relation on edge paths in a category `C`. -/
@[expose]
def CatHomotopyRel {C : Type u} [Category.{v} C] {x y : C} :
    EdgePath C x y → EdgePath C x y → Prop :=
  Relation.EqvGen CatHomotopyStep

namespace CatHomotopyRel

variable {C : Type u} [Category.{v} C]

/-- Embed an elementary homotopy step into `CatHomotopyRel`. -/
theorem of_step {x y : C} {p q : EdgePath C x y} (h : CatHomotopyStep p q) :
    CatHomotopyRel p q :=
  Relation.EqvGen.rel p q h

/-- Reflexivity of `CatHomotopyRel`. -/
theorem refl {x y : C} (p : EdgePath C x y) : CatHomotopyRel p p :=
  Relation.EqvGen.refl p

/-- Symmetry of `CatHomotopyRel`. -/
theorem symm {x y : C} {p q : EdgePath C x y} (h : CatHomotopyRel p q) :
    CatHomotopyRel q p :=
  Relation.EqvGen.symm p q h

/-- Transitivity of `CatHomotopyRel`. -/
theorem trans {x y : C} {p q r : EdgePath C x y}
    (h₁ : CatHomotopyRel p q) (h₂ : CatHomotopyRel q r) :
    CatHomotopyRel p r :=
  Relation.EqvGen.trans p q r h₁ h₂

private theorem step_append_left {x y z : C} (r : EdgePath C x y) {p q : EdgePath C y z}
    (h : CatHomotopyStep p q) : CatHomotopyStep (r.append p) (r.append q) := by
  cases h with
  | cancel p e q =>
    rw [← EdgePath.append_assoc, ← EdgePath.append_assoc]
    exact CatHomotopyStep.cancel (r.append p) e q
  | id_elim p q =>
    rw [← EdgePath.append_assoc, ← EdgePath.append_assoc]
    exact CatHomotopyStep.id_elim (r.append p) q
  | comp p b a q =>
    rw [← EdgePath.append_assoc, ← EdgePath.append_assoc]
    exact CatHomotopyStep.comp (r.append p) b a q

private theorem step_append_right {x y z : C} {p q : EdgePath C x y} (s : EdgePath C y z)
    (h : CatHomotopyStep p q) : CatHomotopyStep (p.append s) (q.append s) := by
  cases h with
  | cancel p e q =>
    rw [EdgePath.append_assoc, EdgePath.append_assoc]
    simpa only [EdgePath.cons_append] using CatHomotopyStep.cancel p e (q.append s)
  | id_elim p q =>
    rw [EdgePath.append_assoc, EdgePath.append_assoc]
    simpa only [EdgePath.cons_append] using CatHomotopyStep.id_elim p (q.append s)
  | comp p b a q =>
    rw [EdgePath.append_assoc, EdgePath.append_assoc]
    simpa only [EdgePath.cons_append] using CatHomotopyStep.comp p b a (q.append s)

/-- Left congruence of `CatHomotopyRel` with respect to path concatenation. -/
theorem append_left {x y z : C} (r : EdgePath C x y) {p q : EdgePath C y z}
    (h : CatHomotopyRel p q) : CatHomotopyRel (r.append p) (r.append q) := by
  induction h with
  | rel _ _ h => exact of_step (step_append_left r h)
  | refl _ => exact refl _
  | symm _ _ _ ih => exact symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact trans ih₁ ih₂

/-- Right congruence of `CatHomotopyRel` with respect to path concatenation. -/
theorem append_right {x y z : C} {p q : EdgePath C x y} (s : EdgePath C y z)
    (h : CatHomotopyRel p q) : CatHomotopyRel (p.append s) (q.append s) := by
  induction h with
  | rel _ _ h => exact of_step (step_append_right s h)
  | refl _ => exact refl _
  | symm _ _ _ ih => exact symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact trans ih₁ ih₂

/-- Two-sided congruence of `CatHomotopyRel` with respect to path concatenation. -/
theorem append {x y z : C} {p₁ p₂ : EdgePath C x y} {q₁ q₂ : EdgePath C y z}
    (hp : CatHomotopyRel p₁ p₂) (hq : CatHomotopyRel q₁ q₂) :
    CatHomotopyRel (p₁.append q₁) (p₂.append q₂) :=
  trans (append_right q₁ hp) (append_left p₂ hq)

/-- Every path followed by its reverse is homotopic to the constant path. -/
theorem append_reverse {x y : C} (p : EdgePath C x y) :
    CatHomotopyRel (p.append p.reverse) (.nil x) := by
  induction p with
  | nil _ =>
    rw [EdgePath.reverse_nil, EdgePath.nil_append]
    exact refl _
  | cons e p ih =>
    rw [EdgePath.reverse_cons, EdgePath.cons_append, ← EdgePath.append_assoc]
    have h1 : CatHomotopyRel
        (EdgePath.cons e ((p.append p.reverse).append (.cons e.rev (.nil _))))
        (EdgePath.cons e ((EdgePath.nil _).append (.cons e.rev (.nil _)))) := by
      simpa only [EdgePath.cons_append, EdgePath.nil_append] using
        append_left (.cons e (.nil _)) (append_right (.cons e.rev (.nil _)) ih)
    refine trans h1 ?_
    simpa only [EdgePath.nil_append] using of_step (CatHomotopyStep.cancel (.nil _) e (.nil _))

/-- Every reversed path followed by the original path is homotopic to the constant path. -/
theorem reverse_append {x y : C} (p : EdgePath C x y) :
    CatHomotopyRel (p.reverse.append p) (.nil y) := by
  simpa only [EdgePath.reverse_reverse] using append_reverse p.reverse

/-- Homotopy equivalence is preserved by path reversal. -/
theorem reverse {x y : C} {p q : EdgePath C x y} (h : CatHomotopyRel p q) :
    CatHomotopyRel p.reverse q.reverse := by
  have h_insert : CatHomotopyRel p.reverse (p.reverse.append (q.append q.reverse)) := by
    simpa only [EdgePath.append_nil] using append_left p.reverse (symm (append_reverse q))
  have h_subst : CatHomotopyRel (p.reverse.append (q.append q.reverse))
      (p.reverse.append (p.append q.reverse)) :=
    append_left p.reverse (append_right q.reverse (symm h))
  have h_cancel : CatHomotopyRel ((p.reverse.append p).append q.reverse) q.reverse := by
    simpa only [EdgePath.nil_append] using append_right q.reverse (reverse_append p)
  rw [EdgePath.append_assoc] at h_cancel
  exact trans h_insert (trans h_subst h_cancel)

end CatHomotopyRel

/-- Setoid of homotopy classes of edge loops at `x₀` in a category `C`. -/
@[expose]
def catLoopSetoid (C : Type u) [Category.{v} C] (x₀ : C) : Setoid (EdgePath C x₀ x₀) where
  r := CatHomotopyRel
  iseqv := Relation.EqvGen.equivalence _

/-- Fundamental group `π₁(C, x₀)` of a small category `C` based at `x₀`, defined as homotopy
classes of edge loops with group multiplication `[p] * [q] = [q.append p]` matching
Bridson--Haefliger III.C.A.12. -/
@[expose]
def CategoryFundamentalGroup (C : Type u) [Category.{v} C] (x₀ : C) : Type (max u v) :=
  Quotient (catLoopSetoid C x₀)

namespace CategoryFundamentalGroup

variable {C : Type u} [Category.{v} C] {x₀ : C}

/-- Quotient map sending an edge loop at `x₀` to its class in `π₁(C, x₀)`. -/
@[expose]
def mk (p : EdgePath C x₀ x₀) : CategoryFundamentalGroup C x₀ :=
  Quotient.mk (catLoopSetoid C x₀) p

/-- Two homotopic edge loops represent the same element of `π₁(C, x₀)`. -/
theorem sound {p q : EdgePath C x₀ x₀} (h : CatHomotopyRel p q) :
    mk p = mk q :=
  Quotient.sound h

/-- Group structure on `CategoryFundamentalGroup C x₀` with `[p] * [q] = [q.append p]`,
`1 = [.nil x₀]`, and `[p]⁻¹ = [p.reverse]`. -/
instance instGroup (C : Type u) [Category.{v} C] (x₀ : C) :
    Group (CategoryFundamentalGroup C x₀) where
  one := mk (.nil x₀)
  mul := Quotient.lift₂ (fun (p q : EdgePath C x₀ x₀) ↦ mk (q.append p)) fun _ _ _ _ h₁ h₂ ↦
    sound (CatHomotopyRel.append h₂ h₁)
  inv := Quotient.lift (fun (p : EdgePath C x₀ x₀) ↦ mk p.reverse) fun _ _ h ↦
    sound (CatHomotopyRel.reverse h)
  mul_assoc a b c :=
    Quotient.inductionOn₃ a b c fun p q r ↦ congrArg mk (EdgePath.append_assoc r q p).symm
  one_mul a :=
    Quotient.inductionOn a fun p ↦ congrArg mk (EdgePath.append_nil p)
  mul_one a :=
    Quotient.inductionOn a fun p ↦ congrArg mk (EdgePath.nil_append p)
  inv_mul_cancel a :=
    Quotient.inductionOn a fun p ↦ sound (CatHomotopyRel.append_reverse p)

@[simp]
theorem one_eq : (1 : CategoryFundamentalGroup C x₀) = mk (.nil x₀) :=
  rfl

@[simp]
theorem mk_mul (p q : EdgePath C x₀ x₀) :
    mk p * mk q = mk (q.append p) :=
  rfl

@[simp]
theorem mk_inv (p : EdgePath C x₀ x₀) :
    (mk p)⁻¹ = mk p.reverse :=
  rfl

end CategoryFundamentalGroup

/-! ### Fundamental group of a complex of groups and Bridson--Haefliger III.C.A.12 -/

namespace ComplexOfGroups

section FundamentalGroup

variable {X : Type u} [Category.{v} X] [IsScwol X]

/-- A single step in a `Λ`-path over a scwol `X`: either a local group element `g ∈ G_σ` or an
oriented edge in `X`. -/
inductive PathStep (Λ : ComplexOfGroups.{u, v, w} X) : X → X → Type (max u v w) where
  /-- A local group element `g ∈ G_σ` at vertex `σ`. -/
  | localElem (σ : X) (g : Λ.localGroup σ) : PathStep Λ σ σ
  /-- An oriented edge `e : σ → τ` in the base scwol `X`. -/
  | edge {σ τ : X} (e : OrientedEdge X σ τ) : PathStep Λ σ τ

/-- Reverse of a single `Λ`-path step. -/
def PathStep.rev {Λ : ComplexOfGroups.{u, v, w} X} :
    {σ τ : X} → PathStep Λ σ τ → PathStep Λ τ σ
  | _, _, .localElem σ g => .localElem σ g⁻¹
  | _, _, .edge e => .edge e.rev

@[simp]
theorem PathStep.rev_localElem {Λ : ComplexOfGroups.{u, v, w} X} (σ : X) (g : Λ.localGroup σ) :
    (PathStep.localElem σ g).rev = .localElem σ g⁻¹ := by
  rfl

@[simp]
theorem PathStep.rev_edge {Λ : ComplexOfGroups.{u, v, w} X} {σ τ : X} (e : OrientedEdge X σ τ) :
    (PathStep.edge (Λ := Λ) e).rev = .edge e.rev := by
  rfl

/-- A `Λ`-path in a complex of groups from `σ` to `τ` (Bridson--Haefliger III.C.3.6). -/
inductive LoopPath (Λ : ComplexOfGroups.{u, v, w} X) : X → X → Type (max u v w) where
  /-- Constant (empty) `Λ`-path at `σ`. -/
  | nil (σ : X) : LoopPath Λ σ σ
  /-- Prepend a step `s : σ → τ` to a `Λ`-path from `τ` to `ρ`. -/
  | cons {σ τ ρ : X} (s : PathStep Λ σ τ) (p : LoopPath Λ τ ρ) : LoopPath Λ σ ρ

/-- A `Λ`-loop based at `σ₀` (Bridson--Haefliger III.C.3.6). -/
abbrev Loop (Λ : ComplexOfGroups.{u, v, w} X) (σ₀ : X) : Type (max u v w) :=
  LoopPath Λ σ₀ σ₀

namespace LoopPath

variable {Λ : ComplexOfGroups.{u, v, w} X}

/-- Concatenation of `Λ`-paths. -/
def append : {σ τ ρ : X} → LoopPath Λ σ τ → LoopPath Λ τ ρ → LoopPath Λ σ ρ
  | _, _, _, .nil _, q => q
  | _, _, _, .cons s p, q => .cons s (p.append q)

@[simp]
theorem nil_append {σ τ : X} (q : LoopPath Λ σ τ) : (LoopPath.nil σ).append q = q := by
  rfl

@[simp]
theorem cons_append {σ τ ρ η : X} (s : PathStep Λ σ τ) (p : LoopPath Λ τ ρ)
    (q : LoopPath Λ ρ η) : (LoopPath.cons s p).append q = .cons s (p.append q) := by
  rfl

@[simp]
theorem append_nil {σ τ : X} (p : LoopPath Λ σ τ) : p.append (.nil τ) = p := by
  induction p with
  | nil _ => rfl
  | cons _ _ ih => simp [ih]

/-- Associativity of `Λ`-path concatenation. -/
theorem append_assoc {σ τ ρ η : X} (p : LoopPath Λ σ τ) (q : LoopPath Λ τ ρ)
    (r : LoopPath Λ ρ η) : (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ => rfl
  | cons _ _ ih => simp [ih]

/-- Reversal of a `Λ`-path. -/
def reverse : {σ τ : X} → LoopPath Λ σ τ → LoopPath Λ τ σ
  | _, _, .nil σ => .nil σ
  | _, _, .cons s p => p.reverse.append (.cons s.rev (.nil _))

@[simp]
theorem reverse_nil (σ : X) : (LoopPath.nil (Λ := Λ) σ).reverse = .nil σ := by
  rfl

@[simp]
theorem reverse_cons {σ τ ρ : X} (s : PathStep Λ σ τ) (p : LoopPath Λ τ ρ) :
    (LoopPath.cons s p).reverse = p.reverse.append (.cons s.rev (.nil σ)) := by
  rfl

end LoopPath

/-- Elementary `Λ`-homotopy moves on `Λ`-paths (Bridson--Haefliger III.C.3.7). -/
inductive LoopHomotopyStep (Λ : ComplexOfGroups.{u, v, w} X) :
    {σ τ : X} → LoopPath Λ σ τ → LoopPath Λ σ τ → Prop where
  /-- Local group multiplication in diagram order: `h` followed by `g` equals `g * h`. -/
  | local_mul {σ τ ρ : X} (p : LoopPath Λ σ τ) (g h : Λ.localGroup τ) (q : LoopPath Λ τ ρ) :
      LoopHomotopyStep Λ
        (p.append (.cons (.localElem τ h) (.cons (.localElem τ g) q)))
        (p.append (.cons (.localElem τ (g * h)) q))
  /-- Elimination of the local identity element `1 ∈ G_τ`. -/
  | local_one {σ τ ρ : X} (p : LoopPath Λ σ τ) (q : LoopPath Λ τ ρ) :
      LoopHomotopyStep Λ (p.append (.cons (.localElem τ 1) q)) (p.append q)
  /-- Backtracking cancellation of adjacent mutually reverse oriented edges. -/
  | edge_cancel {σ τ η ρ : X} (p : LoopPath Λ σ τ) (e : OrientedEdge X τ η)
      (q : LoopPath Λ τ ρ) :
      LoopHomotopyStep Λ (p.append (.cons (.edge e) (.cons (.edge e.rev) q))) (p.append q)
  /-- Elimination of a forward identity edge. -/
  | edge_id {σ τ ρ : X} (p : LoopPath Λ σ τ) (q : LoopPath Λ τ ρ) :
      LoopHomotopyStep Λ (p.append (.cons (.edge (.fwd (𝟙 τ))) q)) (p.append q)
  /-- Commutation relation: `g` followed by `a⁺` is homotopic to `a⁺` followed by `ψ_a(g)`. -/
  | comm {σ τ η ρ : X} (p : LoopPath Λ σ τ) (a : τ ⟶ η) (g : Λ.localGroup τ)
      (q : LoopPath Λ η ρ) :
      LoopHomotopyStep Λ
        (p.append (.cons (.localElem τ g) (.cons (.edge (.fwd a)) q)))
        (p.append (.cons (.edge (.fwd a)) (.cons (.localElem η (Λ.hom a g)) q)))
  /-- Composition relation: `b⁺` followed by `a⁺` is homotopic to `(b ≫ a)⁺` followed by
  `g_{a,b}`. -/
  | comp {σ u₁ u₂ u₃ ρ : X} (p : LoopPath Λ σ u₁) (b : u₁ ⟶ u₂) (a : u₂ ⟶ u₃)
      (q : LoopPath Λ u₃ ρ) :
      LoopHomotopyStep Λ
        (p.append (.cons (.edge (.fwd b)) (.cons (.edge (.fwd a)) q)))
        (p.append (.cons (.edge (.fwd (b ≫ a))) (.cons (.localElem u₃ (Λ.twist a b)) q)))

/-- `Λ`-homotopy equivalence relation on `Λ`-paths. -/
@[expose]
def LoopHomotopyRel (Λ : ComplexOfGroups.{u, v, w} X) {σ τ : X} :
    LoopPath Λ σ τ → LoopPath Λ σ τ → Prop :=
  Relation.EqvGen (LoopHomotopyStep Λ)

namespace LoopHomotopyRel

variable {Λ : ComplexOfGroups.{u, v, w} X}

/-- Embed an elementary `Λ`-homotopy move into `LoopHomotopyRel`. -/
theorem of_step {σ τ : X} {p q : LoopPath Λ σ τ} (h : LoopHomotopyStep Λ p q) :
    LoopHomotopyRel Λ p q :=
  Relation.EqvGen.rel p q h

/-- Reflexivity of `LoopHomotopyRel`. -/
theorem refl {σ τ : X} (p : LoopPath Λ σ τ) : LoopHomotopyRel Λ p p :=
  Relation.EqvGen.refl p

/-- Symmetry of `LoopHomotopyRel`. -/
theorem symm {σ τ : X} {p q : LoopPath Λ σ τ} (h : LoopHomotopyRel Λ p q) :
    LoopHomotopyRel Λ q p :=
  Relation.EqvGen.symm p q h

/-- Transitivity of `LoopHomotopyRel`. -/
theorem trans {σ τ : X} {p q r : LoopPath Λ σ τ}
    (h₁ : LoopHomotopyRel Λ p q) (h₂ : LoopHomotopyRel Λ q r) :
    LoopHomotopyRel Λ p r :=
  Relation.EqvGen.trans p q r h₁ h₂

private theorem step_append_left {σ τ ρ : X} (r : LoopPath Λ σ τ) {p q : LoopPath Λ τ ρ}
    (h : LoopHomotopyStep Λ p q) : LoopHomotopyStep Λ (r.append p) (r.append q) := by
  cases h with
  | local_mul p g h q =>
    rw [← LoopPath.append_assoc, ← LoopPath.append_assoc]
    exact LoopHomotopyStep.local_mul (r.append p) g h q
  | local_one p q =>
    rw [← LoopPath.append_assoc, ← LoopPath.append_assoc]
    exact LoopHomotopyStep.local_one (r.append p) q
  | edge_cancel p e q =>
    rw [← LoopPath.append_assoc, ← LoopPath.append_assoc]
    exact LoopHomotopyStep.edge_cancel (r.append p) e q
  | edge_id p q =>
    rw [← LoopPath.append_assoc, ← LoopPath.append_assoc]
    exact LoopHomotopyStep.edge_id (r.append p) q
  | comm p a g q =>
    rw [← LoopPath.append_assoc, ← LoopPath.append_assoc]
    exact LoopHomotopyStep.comm (r.append p) a g q
  | comp p b a q =>
    rw [← LoopPath.append_assoc, ← LoopPath.append_assoc]
    exact LoopHomotopyStep.comp (r.append p) b a q

private theorem step_append_right {σ τ ρ : X} {p q : LoopPath Λ σ τ} (s : LoopPath Λ τ ρ)
    (h : LoopHomotopyStep Λ p q) : LoopHomotopyStep Λ (p.append s) (q.append s) := by
  cases h with
  | local_mul p g h q =>
    rw [LoopPath.append_assoc, LoopPath.append_assoc]
    simpa only [LoopPath.cons_append] using LoopHomotopyStep.local_mul p g h (q.append s)
  | local_one p q =>
    rw [LoopPath.append_assoc, LoopPath.append_assoc]
    simpa only [LoopPath.cons_append] using LoopHomotopyStep.local_one p (q.append s)
  | edge_cancel p e q =>
    rw [LoopPath.append_assoc, LoopPath.append_assoc]
    simpa only [LoopPath.cons_append] using LoopHomotopyStep.edge_cancel p e (q.append s)
  | edge_id p q =>
    rw [LoopPath.append_assoc, LoopPath.append_assoc]
    simpa only [LoopPath.cons_append] using LoopHomotopyStep.edge_id p (q.append s)
  | comm p a g q =>
    rw [LoopPath.append_assoc, LoopPath.append_assoc]
    simpa only [LoopPath.cons_append] using LoopHomotopyStep.comm p a g (q.append s)
  | comp p b a q =>
    rw [LoopPath.append_assoc, LoopPath.append_assoc]
    simpa only [LoopPath.cons_append] using LoopHomotopyStep.comp p b a (q.append s)

/-- Left congruence of `LoopHomotopyRel` with respect to path concatenation. -/
theorem append_left {σ τ ρ : X} (r : LoopPath Λ σ τ) {p q : LoopPath Λ τ ρ}
    (h : LoopHomotopyRel Λ p q) : LoopHomotopyRel Λ (r.append p) (r.append q) := by
  induction h with
  | rel _ _ h => exact of_step (step_append_left r h)
  | refl _ => exact refl _
  | symm _ _ _ ih => exact symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact trans ih₁ ih₂

/-- Right congruence of `LoopHomotopyRel` with respect to path concatenation. -/
theorem append_right {σ τ ρ : X} {p q : LoopPath Λ σ τ} (s : LoopPath Λ τ ρ)
    (h : LoopHomotopyRel Λ p q) : LoopHomotopyRel Λ (p.append s) (q.append s) := by
  induction h with
  | rel _ _ h => exact of_step (step_append_right s h)
  | refl _ => exact refl _
  | symm _ _ _ ih => exact symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact trans ih₁ ih₂

/-- Two-sided congruence of `LoopHomotopyRel` with respect to path concatenation. -/
theorem append {σ τ ρ : X} {p₁ p₂ : LoopPath Λ σ τ} {q₁ q₂ : LoopPath Λ τ ρ}
    (hp : LoopHomotopyRel Λ p₁ p₂) (hq : LoopHomotopyRel Λ q₁ q₂) :
    LoopHomotopyRel Λ (p₁.append q₁) (p₂.append q₂) :=
  trans (append_right q₁ hp) (append_left p₂ hq)

private theorem step_rev_cancel {σ τ : X} (s : PathStep Λ σ τ) :
    LoopHomotopyRel Λ (.cons s (.cons s.rev (.nil σ))) (.nil σ) := by
  cases s with
  | localElem g =>
    have h1 := of_step (LoopHomotopyStep.local_mul (.nil σ) g⁻¹ g (.nil σ))
    rw [inv_mul_cancel] at h1
    have h2 := of_step (LoopHomotopyStep.local_one (Λ := Λ) (.nil σ) (.nil σ))
    simpa only [LoopPath.nil_append, PathStep.rev_localElem] using trans h1 h2
  | edge e =>
    simpa only [LoopPath.nil_append, PathStep.rev_edge] using
      of_step (LoopHomotopyStep.edge_cancel (Λ := Λ) (.nil σ) e (.nil σ))

/-- Every `Λ`-path followed by its reverse is `Λ`-homotopic to the constant path. -/
theorem append_reverse {σ τ : X} (p : LoopPath Λ σ τ) :
    LoopHomotopyRel Λ (p.append p.reverse) (.nil σ) := by
  induction p with
  | nil _ =>
    rw [LoopPath.reverse_nil, LoopPath.nil_append]
    exact refl _
  | cons s p ih =>
    rw [LoopPath.reverse_cons, LoopPath.cons_append, ← LoopPath.append_assoc]
    have h1 : LoopHomotopyRel Λ
        (LoopPath.cons s ((p.append p.reverse).append (.cons s.rev (.nil _))))
        (LoopPath.cons s ((LoopPath.nil _).append (.cons s.rev (.nil _)))) := by
      simpa only [LoopPath.cons_append, LoopPath.nil_append] using
        append_left (.cons s (.nil _)) (append_right (.cons s.rev (.nil _)) ih)
    simpa only [LoopPath.nil_append] using trans h1 (step_rev_cancel s)

/-- Every reversed `Λ`-path followed by the original path is `Λ`-homotopic to the constant
path. -/
theorem reverse_append {σ τ : X} (p : LoopPath Λ σ τ) :
    LoopHomotopyRel Λ (p.reverse.append p) (.nil τ) := by
  induction p with
  | nil _ =>
    rw [LoopPath.reverse_nil, LoopPath.nil_append]
    exact refl _
  | cons s p ih =>
    rw [LoopPath.reverse_cons, LoopPath.append_assoc]
    have hstep : LoopHomotopyRel Λ (.cons s.rev (.cons s p)) p := by
      cases s with
      | localElem g =>
        have h1 := of_step (LoopHomotopyStep.local_mul (.nil _) g g⁻¹ p)
        rw [mul_inv_cancel] at h1
        have h2 := of_step (LoopHomotopyStep.local_one (Λ := Λ) (.nil _) p)
        simpa only [LoopPath.nil_append, PathStep.rev_localElem] using trans h1 h2
      | edge e =>
        have h1 := of_step (LoopHomotopyStep.edge_cancel (Λ := Λ) (.nil _) e.rev p)
        simpa only [LoopPath.nil_append, PathStep.rev_edge, OrientedEdge.rev_rev] using h1
    simpa only [LoopPath.cons_append, LoopPath.nil_append] using
      trans (append_left p.reverse hstep) ih

/-- `Λ`-homotopy equivalence is preserved by path reversal. -/
theorem reverse {σ τ : X} {p q : LoopPath Λ σ τ} (h : LoopHomotopyRel Λ p q) :
    LoopHomotopyRel Λ p.reverse q.reverse := by
  have h_insert : LoopHomotopyRel Λ p.reverse (p.reverse.append (q.append q.reverse)) := by
    simpa only [LoopPath.append_nil] using append_left p.reverse (symm (append_reverse q))
  have h_subst : LoopHomotopyRel Λ (p.reverse.append (q.append q.reverse))
      (p.reverse.append (p.append q.reverse)) :=
    append_left p.reverse (append_right q.reverse (symm h))
  have h_cancel : LoopHomotopyRel Λ ((p.reverse.append p).append q.reverse) q.reverse := by
    simpa only [LoopPath.nil_append] using append_right q.reverse (reverse_append p)
  rw [LoopPath.append_assoc] at h_cancel
  exact trans h_insert (trans h_subst h_cancel)

end LoopHomotopyRel

/-- Setoid of `Λ`-homotopy classes of `Λ`-loops based at `σ₀`. -/
@[expose]
def loopSetoid (Λ : ComplexOfGroups.{u, v, w} X) (σ₀ : X) : Setoid (Loop Λ σ₀) where
  r := LoopHomotopyRel Λ
  iseqv := Relation.EqvGen.equivalence _

/-- The fundamental group `π₁(Λ, σ₀)` of a complex of groups based at `σ₀`
(Bridson--Haefliger III.C.3.7). -/
@[expose]
def fundamentalGroup (Λ : ComplexOfGroups.{u, v, w} X) (σ₀ : X) : Type (max u v w) :=
  Quotient (loopSetoid Λ σ₀)

namespace fundamentalGroup

variable {Λ : ComplexOfGroups.{u, v, w} X} {σ₀ : X}

/-- Quotient map sending a `Λ`-loop at `σ₀` to its class in `π₁(Λ, σ₀)`. -/
@[expose]
def mk (p : Loop Λ σ₀) : Λ.fundamentalGroup σ₀ :=
  Quotient.mk (loopSetoid Λ σ₀) p

/-- Two `Λ`-homotopic loops represent the same element of `π₁(Λ, σ₀)`. -/
theorem sound {p q : Loop Λ σ₀} (h : LoopHomotopyRel Λ p q) :
    mk p = mk q :=
  Quotient.sound h

/-- Group structure on `Λ.fundamentalGroup σ₀` with `[p] * [q] = [q.append p]`, `1 = [.nil σ₀]`,
and `[p]⁻¹ = [p.reverse]`. -/
instance instGroup (Λ : ComplexOfGroups.{u, v, w} X) (σ₀ : X) :
    Group (Λ.fundamentalGroup σ₀) where
  one := mk (.nil σ₀)
  mul := Quotient.lift₂ (fun (p q : Loop Λ σ₀) ↦ mk (q.append p)) fun _ _ _ _ h₁ h₂ ↦
    sound (LoopHomotopyRel.append h₂ h₁)
  inv := Quotient.lift (fun (p : Loop Λ σ₀) ↦ mk p.reverse) fun _ _ h ↦
    sound (LoopHomotopyRel.reverse h)
  mul_assoc a b c :=
    Quotient.inductionOn₃ a b c fun p q r ↦ congrArg mk (LoopPath.append_assoc r q p).symm
  one_mul a :=
    Quotient.inductionOn a fun p ↦ congrArg mk (LoopPath.append_nil p)
  mul_one a :=
    Quotient.inductionOn a fun p ↦ congrArg mk (LoopPath.nil_append p)
  inv_mul_cancel a :=
    Quotient.inductionOn a fun p ↦ sound (LoopHomotopyRel.append_reverse p)

@[simp]
theorem one_eq : (1 : Λ.fundamentalGroup σ₀) = mk (.nil σ₀) :=
  rfl

@[simp]
theorem mk_mul (p q : Loop Λ σ₀) :
    mk p * mk q = mk (q.append p) :=
  rfl

@[simp]
theorem mk_inv (p : Loop Λ σ₀) :
    (mk p)⁻¹ = mk p.reverse :=
  rfl

end fundamentalGroup

/-- The fundamental group `π₁(CΛ, σ₀)` of the Bridson--Haefliger category of `Λ` based at `σ₀`. -/
abbrev bhFundamentalGroup (Λ : ComplexOfGroups.{u, v, w} X) (σ₀ : X) : Type (max u v w) :=
  CategoryFundamentalGroup (BHCategory Λ) (BHCategory.mk σ₀)

private def stepToBHEdge {Λ : ComplexOfGroups.{u, v, w} X} :
    {σ τ : X} → PathStep Λ σ τ → OrientedEdge (BHCategory Λ) (BHCategory.mk σ) (BHCategory.mk τ)
  | _, _, .localElem σ g => .fwd (BHCategory.localHom σ g)
  | _, _, .edge (.fwd a) => .fwd (BHCategory.arrowHom a)
  | _, _, .edge (.bwd a) => .bwd (BHCategory.arrowHom a)

private def loopPathToBHPath {Λ : ComplexOfGroups.{u, v, w} X} :
    {σ τ : X} → LoopPath Λ σ τ → EdgePath (BHCategory Λ) (BHCategory.mk σ) (BHCategory.mk τ)
  | _, _, .nil σ => .nil (BHCategory.mk σ)
  | _, _, .cons s p => .cons (stepToBHEdge s) (loopPathToBHPath p)

private theorem loopPathToBHPath_append {Λ : ComplexOfGroups.{u, v, w} X} {σ τ ρ : X}
    (p : LoopPath Λ σ τ) (q : LoopPath Λ τ ρ) :
    loopPathToBHPath (p.append q) = (loopPathToBHPath p).append (loopPathToBHPath q) := by
  induction p with
  | nil _ => simp [loopPathToBHPath]
  | cons _ _ ih => simp [loopPathToBHPath, ih]

private theorem loopPathToBHPath_respects {Λ : ComplexOfGroups.{u, v, w} X} {σ τ : X}
    {p q : LoopPath Λ σ τ} (h : LoopHomotopyRel Λ p q) :
    CatHomotopyRel (loopPathToBHPath p) (loopPathToBHPath q) := by
  induction h with
  | refl _ => exact CatHomotopyRel.refl _
  | symm _ _ _ ih => exact CatHomotopyRel.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact CatHomotopyRel.trans ih₁ ih₂
  | rel _ _ hstep =>
    cases hstep with
    | local_mul p g h q =>
      rw [loopPathToBHPath_append, loopPathToBHPath_append]
      have h_comp := CatHomotopyRel.of_step
        (CatHomotopyStep.comp (loopPathToBHPath p)
          (BHCategory.localHom _ h) (BHCategory.localHom _ g) (loopPathToBHPath q))
      rwa [BHCategory.localHom_mul] at h_comp
    | local_one p q =>
      rw [loopPathToBHPath_append, loopPathToBHPath_append]
      have h_id := CatHomotopyRel.of_step
        (CatHomotopyStep.id_elim (loopPathToBHPath p) (loopPathToBHPath q))
      simpa only [loopPathToBHPath, stepToBHEdge, BHCategory.localHom_one] using h_id
    | edge_cancel p e q =>
      rw [loopPathToBHPath_append, loopPathToBHPath_append]
      cases e with
      | fwd a =>
        have h_cancel := CatHomotopyRel.of_step
          (CatHomotopyStep.cancel (loopPathToBHPath p)
            (.fwd (BHCategory.arrowHom a)) (loopPathToBHPath q))
        simpa only [loopPathToBHPath, stepToBHEdge, OrientedEdge.rev_fwd] using h_cancel
      | bwd a =>
        have h_cancel := CatHomotopyRel.of_step
          (CatHomotopyStep.cancel (loopPathToBHPath p)
            (.bwd (BHCategory.arrowHom a)) (loopPathToBHPath q))
        simpa only [loopPathToBHPath, stepToBHEdge, OrientedEdge.rev_bwd] using h_cancel
    | edge_id p q =>
      rw [loopPathToBHPath_append, loopPathToBHPath_append]
      have h_id := CatHomotopyRel.of_step
        (CatHomotopyStep.id_elim (loopPathToBHPath p) (loopPathToBHPath q))
      simpa only [loopPathToBHPath, stepToBHEdge, BHCategory.arrowHom_id] using h_id
    | comm p a g q =>
      rw [loopPathToBHPath_append, loopPathToBHPath_append]
      have h_lhs := CatHomotopyRel.of_step
        (CatHomotopyStep.comp (loopPathToBHPath p)
          (BHCategory.localHom _ g) (BHCategory.arrowHom a) (loopPathToBHPath q))
      have h_rhs := CatHomotopyRel.of_step
        (CatHomotopyStep.comp (loopPathToBHPath p)
          (BHCategory.arrowHom a) (BHCategory.localHom _ (Λ.hom a g)) (loopPathToBHPath q))
      rw [BHCategory.localHom_comp_arrowHom] at h_lhs
      exact CatHomotopyRel.trans h_lhs (CatHomotopyRel.symm h_rhs)
    | comp p b a q =>
      rw [loopPathToBHPath_append, loopPathToBHPath_append]
      have h_lhs := CatHomotopyRel.of_step
        (CatHomotopyStep.comp (loopPathToBHPath p)
          (BHCategory.arrowHom b) (BHCategory.arrowHom a) (loopPathToBHPath q))
      have h_rhs := CatHomotopyRel.of_step
        (CatHomotopyStep.comp (loopPathToBHPath p)
          (BHCategory.arrowHom (b ≫ a)) (BHCategory.localHom _ (Λ.twist a b)) (loopPathToBHPath q))
      rw [BHCategory.arrowHom_comp_arrowHom] at h_lhs
      exact CatHomotopyRel.trans h_lhs (CatHomotopyRel.symm h_rhs)

private def bhEdgeToLoopPath {Λ : ComplexOfGroups.{u, v, w} X} :
    {σ τ : BHCategory Λ} → OrientedEdge (BHCategory Λ) σ τ → LoopPath Λ σ.obj τ.obj
  | _, τ, .fwd f => .cons (.edge (.fwd f.arrow)) (.cons (.localElem τ.obj f.elem) (.nil τ.obj))
  | σ, _, .bwd f => .cons (.localElem σ.obj f.elem⁻¹) (.cons (.edge (.bwd f.arrow)) (.nil _))

private def bhPathToLoopPath {Λ : ComplexOfGroups.{u, v, w} X} :
    {σ τ : BHCategory Λ} → EdgePath (BHCategory Λ) σ τ → LoopPath Λ σ.obj τ.obj
  | _, _, .nil σ => .nil σ.obj
  | _, _, .cons e p => (bhEdgeToLoopPath e).append (bhPathToLoopPath p)

private theorem bhPathToLoopPath_append {Λ : ComplexOfGroups.{u, v, w} X}
    {σ τ ρ : BHCategory Λ} (p : EdgePath (BHCategory Λ) σ τ) (q : EdgePath (BHCategory Λ) τ ρ) :
    bhPathToLoopPath (p.append q) = (bhPathToLoopPath p).append (bhPathToLoopPath q) := by
  induction p with
  | nil _ => simp [bhPathToLoopPath]
  | cons _ _ ih => simp [bhPathToLoopPath, ih, LoopPath.append_assoc]

private theorem bhPathToLoopPath_respects {Λ : ComplexOfGroups.{u, v, w} X}
    {σ τ : BHCategory Λ} {p q : EdgePath (BHCategory Λ) σ τ} (h : CatHomotopyRel p q) :
    LoopHomotopyRel Λ (bhPathToLoopPath p) (bhPathToLoopPath q) := by
  induction h with
  | refl _ => exact LoopHomotopyRel.refl _
  | symm _ _ _ ih => exact LoopHomotopyRel.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact LoopHomotopyRel.trans ih₁ ih₂
  | rel _ _ hstep =>
    cases hstep with
    | cancel p e q =>
      rw [bhPathToLoopPath_append, bhPathToLoopPath_append]
      apply LoopHomotopyRel.append_left
      cases e with
      | fwd f =>
        rw [OrientedEdge.rev_fwd]
        simp only [bhPathToLoopPath, bhEdgeToLoopPath, LoopPath.cons_append, LoopPath.nil_append]
        have h_mul := LoopHomotopyRel.of_step
          (LoopHomotopyStep.local_mul (.cons (.edge (.fwd f.arrow)) (.nil _))
            f.elem⁻¹ f.elem (.cons (.edge (.bwd f.arrow)) (bhPathToLoopPath q)))
        rw [inv_mul_cancel] at h_mul
        have h_one := LoopHomotopyRel.of_step
          (LoopHomotopyStep.local_one (Λ := Λ) (.cons (.edge (.fwd f.arrow)) (.nil _))
            (.cons (.edge (.bwd f.arrow)) (bhPathToLoopPath q)))
        have h_cancel := LoopHomotopyRel.of_step
          (LoopHomotopyStep.edge_cancel (Λ := Λ) (.nil _) (.fwd f.arrow) (bhPathToLoopPath q))
        simp only [LoopPath.cons_append, LoopPath.nil_append, OrientedEdge.rev_fwd]
          at h_mul h_one h_cancel
        exact LoopHomotopyRel.trans h_mul (LoopHomotopyRel.trans h_one h_cancel)
      | bwd f =>
        rw [OrientedEdge.rev_bwd]
        simp only [bhPathToLoopPath, bhEdgeToLoopPath, LoopPath.cons_append, LoopPath.nil_append]
        have h_cancel := LoopHomotopyRel.of_step
          (LoopHomotopyStep.edge_cancel (Λ := Λ) (.cons (.localElem _ f.elem⁻¹) (.nil _))
            (.bwd f.arrow) (.cons (.localElem _ f.elem) (bhPathToLoopPath q)))
        have h_mul := LoopHomotopyRel.of_step
          (LoopHomotopyStep.local_mul (.nil _) f.elem f.elem⁻¹ (bhPathToLoopPath q))
        rw [mul_inv_cancel] at h_mul
        have h_one := LoopHomotopyRel.of_step
          (LoopHomotopyStep.local_one (Λ := Λ) (.nil _) (bhPathToLoopPath q))
        simp only [LoopPath.cons_append, LoopPath.nil_append, OrientedEdge.rev_bwd]
          at h_cancel h_mul h_one
        exact LoopHomotopyRel.trans h_cancel (LoopHomotopyRel.trans h_mul h_one)
    | id_elim p q =>
      rw [bhPathToLoopPath_append, bhPathToLoopPath_append]
      apply LoopHomotopyRel.append_left
      simp only [bhPathToLoopPath, bhEdgeToLoopPath, BHCategory.id_arrow, BHCategory.id_elem,
        LoopPath.cons_append, LoopPath.nil_append]
      have h_one := LoopHomotopyRel.of_step
        (LoopHomotopyStep.local_one (Λ := Λ) (.cons (.edge (.fwd (𝟙 _))) (.nil _))
          (bhPathToLoopPath q))
      have h_edge_id := LoopHomotopyRel.of_step
        (LoopHomotopyStep.edge_id (Λ := Λ) (.nil _) (bhPathToLoopPath q))
      simp only [LoopPath.cons_append, LoopPath.nil_append] at h_one h_edge_id
      exact LoopHomotopyRel.trans h_one h_edge_id
    | comp p f g q =>
      rw [bhPathToLoopPath_append, bhPathToLoopPath_append]
      apply LoopHomotopyRel.append_left
      simp only [bhPathToLoopPath, bhEdgeToLoopPath, BHCategory.comp_arrow, BHCategory.comp_elem,
        LoopPath.cons_append, LoopPath.nil_append]
      -- Step 1: commute `f.elem` past the forward edge `g.arrow`.
      have h_comm := LoopHomotopyRel.of_step
        (LoopHomotopyStep.comm (.cons (.edge (.fwd f.arrow)) (.nil _))
          g.arrow f.elem (.cons (.localElem _ g.elem) (bhPathToLoopPath q)))
      -- Step 2: compose `f.arrow` and `g.arrow`, producing `Λ.twist g.arrow f.arrow`.
      have h_comp := LoopHomotopyRel.of_step
        (LoopHomotopyStep.comp (.nil _) f.arrow g.arrow
          (.cons (.localElem _ (Λ.hom g.arrow f.elem))
            (.cons (.localElem _ g.elem) (bhPathToLoopPath q))))
      -- Step 3: multiply the outer local factors `g.elem` and `Λ.hom g.arrow f.elem`.
      have h_mul_outer := LoopHomotopyRel.of_step
        (LoopHomotopyStep.local_mul
          (.cons (.edge (.fwd (f.arrow ≫ g.arrow)))
            (.cons (.localElem _ (Λ.twist g.arrow f.arrow)) (.nil _)))
          g.elem (Λ.hom g.arrow f.elem) (bhPathToLoopPath q))
      -- Step 4: multiply the result with the twist element `Λ.twist g.arrow f.arrow`.
      have h_mul_twist := LoopHomotopyRel.of_step
        (LoopHomotopyStep.local_mul (.cons (.edge (.fwd (f.arrow ≫ g.arrow))) (.nil _))
          (g.elem * Λ.hom g.arrow f.elem) (Λ.twist g.arrow f.arrow) (bhPathToLoopPath q))
      simp only [LoopPath.cons_append, LoopPath.nil_append]
        at h_comm h_comp h_mul_outer h_mul_twist
      exact LoopHomotopyRel.trans h_comm
        (LoopHomotopyRel.trans h_comp (LoopHomotopyRel.trans h_mul_outer h_mul_twist))

private theorem bhPathToLoopPath_loopPathToBHPath {Λ : ComplexOfGroups.{u, v, w} X} {σ τ : X}
    (p : LoopPath Λ σ τ) :
    LoopHomotopyRel Λ (bhPathToLoopPath (loopPathToBHPath p)) p := by
  induction p with
  | nil _ => exact LoopHomotopyRel.refl _
  | cons s p ih =>
    change LoopHomotopyRel Λ
      ((bhEdgeToLoopPath (stepToBHEdge s)).append (bhPathToLoopPath (loopPathToBHPath p)))
      (.cons s p)
    refine LoopHomotopyRel.trans (LoopHomotopyRel.append_left _ ih) ?_
    cases s with
    | localElem g =>
      have h_edge_id := LoopHomotopyRel.of_step
        (LoopHomotopyStep.edge_id (Λ := Λ) (.nil _) (.cons (.localElem _ g) p))
      simpa only [bhEdgeToLoopPath, stepToBHEdge, BHCategory.localHom_arrow,
        BHCategory.localHom_elem, LoopPath.cons_append, LoopPath.nil_append] using h_edge_id
    | edge e =>
      cases e with
      | fwd a =>
        have h_one := LoopHomotopyRel.of_step
          (LoopHomotopyStep.local_one (Λ := Λ) (.cons (.edge (.fwd a)) (.nil _)) p)
        simpa only [bhEdgeToLoopPath, stepToBHEdge, BHCategory.arrowHom_arrow,
          BHCategory.arrowHom_elem, LoopPath.cons_append, LoopPath.nil_append] using h_one
      | bwd a =>
        have h_one := LoopHomotopyRel.of_step
          (LoopHomotopyStep.local_one (Λ := Λ) (.nil _) (.cons (.edge (.bwd a)) p))
        simpa only [bhEdgeToLoopPath, stepToBHEdge, BHCategory.arrowHom_arrow,
          BHCategory.arrowHom_elem, inv_one, LoopPath.cons_append, LoopPath.nil_append] using h_one

private theorem loopPathToBHPath_bhPathToLoopPath {Λ : ComplexOfGroups.{u, v, w} X}
    {σ τ : BHCategory Λ} (p : EdgePath (BHCategory Λ) σ τ) :
    CatHomotopyRel (loopPathToBHPath (bhPathToLoopPath p)) p := by
  induction p with
  | nil _ => exact CatHomotopyRel.refl _
  | @cons v u _ e p ih =>
    change CatHomotopyRel
      (loopPathToBHPath ((bhEdgeToLoopPath e).append (bhPathToLoopPath p)))
      (.cons e p)
    rw [loopPathToBHPath_append]
    refine CatHomotopyRel.trans (CatHomotopyRel.append_left _ ih) ?_
    cases e with
    | fwd f =>
      cases v with
      | mk s =>
        cases u with
        | mk t =>
          have h_comp := CatHomotopyRel.of_step
            (CatHomotopyStep.comp (.nil (BHCategory.mk s))
              (BHCategory.arrowHom f.arrow) (BHCategory.localHom t f.elem) p)
          rw [← BHCategory.hom_eq_arrowHom_comp_localHom f] at h_comp
          simpa only [bhEdgeToLoopPath, loopPathToBHPath, stepToBHEdge,
            EdgePath.cons_append, EdgePath.nil_append] using h_comp
    | bwd f =>
      cases v with
      | mk s =>
        cases u with
        | mk t =>
          -- Step 1: insert backtracking `f · f⁻¹` after `(localHom g⁻¹) · (arrowHom a)⁻¹`.
          have h_insert := CatHomotopyRel.symm (CatHomotopyRel.of_step
            (CatHomotopyStep.cancel
              (.cons (.fwd (BHCategory.localHom s f.elem⁻¹))
                (.cons (.bwd (BHCategory.arrowHom f.arrow)) (.nil (BHCategory.mk t))))
              (.fwd f) p))
          -- Step 2: expand `f = arrowHom f.arrow ≫ localHom s f.elem`.
          have h_factor := CatHomotopyRel.symm (CatHomotopyRel.of_step
            (CatHomotopyStep.comp
              (.cons (.fwd (BHCategory.localHom s f.elem⁻¹))
                (.cons (.bwd (BHCategory.arrowHom f.arrow)) (.nil (BHCategory.mk t))))
              (BHCategory.arrowHom f.arrow) (BHCategory.localHom s f.elem) (.cons (.bwd f) p)))
          rw [← BHCategory.hom_eq_arrowHom_comp_localHom f] at h_factor
          -- Step 3: cancel `(arrowHom f.arrow)⁻¹` against `arrowHom f.arrow`.
          have h_cancel_arrow := CatHomotopyRel.of_step
            (CatHomotopyStep.cancel
              (.cons (.fwd (BHCategory.localHom s f.elem⁻¹)) (.nil (BHCategory.mk s)))
              (.bwd (BHCategory.arrowHom f.arrow))
              (.cons (.fwd (BHCategory.localHom s f.elem)) (.cons (.bwd f) p)))
          -- Step 4: compose `localHom s f.elem⁻¹` with `localHom s f.elem` to `𝟙`.
          have h_mul_local := CatHomotopyRel.of_step
            (CatHomotopyStep.comp (.nil (BHCategory.mk s))
              (BHCategory.localHom s f.elem⁻¹) (BHCategory.localHom s f.elem) (.cons (.bwd f) p))
          rw [BHCategory.localHom_mul, mul_inv_cancel, BHCategory.localHom_one] at h_mul_local
          -- Step 5: eliminate the resulting identity arrow.
          have h_elim_id := CatHomotopyRel.of_step
            (CatHomotopyStep.id_elim (.nil (BHCategory.mk s)) (.cons (.bwd f) p))
          simp only [EdgePath.cons_append, EdgePath.nil_append, OrientedEdge.rev_fwd,
            OrientedEdge.rev_bwd] at h_insert h_factor h_cancel_arrow h_mul_local h_elim_id
          simpa only [bhEdgeToLoopPath, loopPathToBHPath, stepToBHEdge,
            EdgePath.cons_append, EdgePath.nil_append] using
            CatHomotopyRel.trans h_insert
              (CatHomotopyRel.trans h_factor
                (CatHomotopyRel.trans h_cancel_arrow
                  (CatHomotopyRel.trans h_mul_local h_elim_id)))

/-- Bridson--Haefliger III.C.A.12: canonical group isomorphism between the fundamental group
`π₁(Λ, σ₀)` of a complex of groups and the fundamental group `π₁(CΛ, σ₀)` of its B.H. category. -/
def fundamentalGroupEquivBH (Λ : ComplexOfGroups.{u, v, w} X) (σ₀ : X) :
    Λ.fundamentalGroup σ₀ ≃* Λ.bhFundamentalGroup σ₀ where
  toFun := Quotient.lift (fun p ↦ CategoryFundamentalGroup.mk (loopPathToBHPath p))
    fun _ _ h ↦ CategoryFundamentalGroup.sound (loopPathToBHPath_respects h)
  invFun := Quotient.lift (fun p ↦ fundamentalGroup.mk (bhPathToLoopPath p))
    fun _ _ h ↦ fundamentalGroup.sound (bhPathToLoopPath_respects h)
  left_inv a :=
    Quotient.inductionOn a fun p ↦ fundamentalGroup.sound (bhPathToLoopPath_loopPathToBHPath p)
  right_inv a :=
    Quotient.inductionOn a fun p ↦
      CategoryFundamentalGroup.sound (loopPathToBHPath_bhPathToLoopPath p)
  map_mul' a b :=
    Quotient.inductionOn₂ a b fun p q ↦ congrArg CategoryFundamentalGroup.mk
      (loopPathToBHPath_append q p)

end FundamentalGroup

end ComplexOfGroups

end

end GeometricGroupTheory
