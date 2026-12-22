/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Quandle.Quotient
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Dynamical Cocycles and Rack/Quandle Extensions

Formalization of dynamical cocycles on racks and quandles (Andruskiewitsch--Graña 2003,
*Adv. Math.* 178, §2), the associated dynamical extension $Y \times_\alpha F$, the recognition
theorem characterizing surjective rack homomorphisms with equicardinal fibers as dynamical
extensions, and nontrivial split and non-split examples.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `Rack.IsDynamicalCocycle`, `Rack.isDynamicalCocycle_iff`, `Quandle.IsDynamicalCocycle`,
  `Quandle.isDynamicalCocycle_iff`, `Quandle.isDynamicalCocycle_iff_forall`: dynamical rack and
  quandle cocycles $\alpha : Y \times Y \times F \times F \to F$.
- `Rack.DynamicalExt`, `Rack.DynamicalExt.equivProd`, `Rack.DynamicalExt.instRack`,
  `Rack.DynamicalExt.act_eq`, `Rack.DynamicalExt.base_act`, `Rack.DynamicalExt.fiber_act`,
  `Rack.DynamicalExt.base_invAct`, `Rack.DynamicalExt.act_fiber_invAct`,
  `Rack.DynamicalExt.instQuandle`, `Rack.DynamicalExt.fstHom`,
  `Rack.DynamicalExt.surjective_fstHom`, `Rack.DynamicalExt.fiberEquiv`,
  `Rack.DynamicalExt.card_fiber_fstHom`: the dynamical extension $Y \times_\alpha F$, its rack
  and quandle structures, canonical projection $\pi_1 : Y \times_\alpha F \to◃ Y$, and fiber
  equivalences with $F$.

## Main results

- `Rack.card_fiber_act_eq`, `Rack.card_fiber_eq_of_isConnected`,
  `Rack.exists_dynamicalExt_of_surjective_of_same_fiber_card`: fiber cardinality invariance along
  inner actions and over connected bases, and reconstruction of a surjective rack homomorphism
  with equicardinal fibers as a dynamical extension.
- `Rack.trivialDynamicalCocycle`, `Rack.isDynamicalCocycle_trivialDynamicalCocycle`,
  `Quandle.isDynamicalCocycle_trivialDynamicalCocycle`,
  `Rack.DynamicalExt.trivialEquivProdTrivial`, `Quandle.dihedralFourDynamicalCocycle`,
  `Quandle.isQuandleDynamicalCocycle_dihedralFourDynamicalCocycle`,
  `Quandle.not_exists_base_preserving_equiv_dihedralFourDynamicalCocycle`,
  `Rack.exists_nontrivial_isDynamicalCocycle_and_not`,
  `Quandle.exists_nontrivial_isDynamicalCocycle_and_not`: split product isomorphism for trivial
  dynamical cocycles, a non-split dynamical quandle extension of $R_4$ by $\mathbb{Z}/2\mathbb{Z}$,
  and nontrivial positive/negative witnesses.

## References

* N. Andruskiewitsch and M. Graña, *From racks to pointed Hopf algebras*, Adv. Math. 178 (2003),
  no. 2, 177--243, §2.
* Selçuk Kayacan, *Presentations of Racks*, arXiv:2502.08401 (2025) (source licensed under CC BY
  4.0).

## Tags

rack, quandle, dynamical cocycle, rack extension, dihedral quandle
-/

public section

universe u v

open scoped Quandles

/-! ### Dynamical Cocycles on Racks and Quandles -/

namespace Rack

/-- A map $\alpha : Y \to Y \to F \to F \to F$ on a rack $Y$ with fiber set $F$ is a **dynamical
rack cocycle** (Andruskiewitsch--Graña) if each fiber translation $\alpha(y_1, y_2)(i, -)$ is
bijective and $\alpha$ satisfies the dynamical self-distributivity identity
$\alpha(y_1, y_2 \triangleright y_3)(i, \alpha(y_2, y_3)(j, k)) =
\alpha(y_1 \triangleright y_2, y_1 \triangleright y_3)(\alpha(y_1, y_2)(i, j),
\alpha(y_1, y_3)(i, k))$. -/
class IsDynamicalCocycle (Y : Type*) (F : Type*) [Rack Y] (α : Y → Y → F → F → F) : Prop where
  /-- Every fiber translation `j ↦ α y₁ y₂ i j` is bijective. -/
  bijective_act : ∀ y₁ y₂ : Y, ∀ i : F, Function.Bijective (α y₁ y₂ i)
  /-- The dynamical cocycle identity ensuring left self-distributivity on `Y ×_α F`. -/
  cocycle : ∀ y₁ y₂ y₃ : Y, ∀ i j k : F,
    α y₁ (y₂ ◃ y₃) i (α y₂ y₃ j k) = α (y₁ ◃ y₂) (y₁ ◃ y₃) (α y₁ y₂ i j) (α y₁ y₃ i k)

/-- Characterization of `Rack.IsDynamicalCocycle Y F α` by fiber bijectivity and the dynamical
cocycle identity. -/
theorem isDynamicalCocycle_iff {Y : Type*} {F : Type*} [Rack Y]
    (α : Y → Y → F → F → F) :
    IsDynamicalCocycle Y F α ↔
      (∀ y₁ y₂ : Y, ∀ i : F, Function.Bijective (α y₁ y₂ i)) ∧
        ∀ y₁ y₂ y₃ : Y, ∀ i j k : F,
          α y₁ (y₂ ◃ y₃) i (α y₂ y₃ j k) = α (y₁ ◃ y₂) (y₁ ◃ y₃) (α y₁ y₂ i j) (α y₁ y₃ i k) :=
  ⟨fun h ↦ ⟨h.bijective_act, h.cocycle⟩, fun h ↦ { bijective_act := h.1, cocycle := h.2 }⟩

end Rack

namespace Quandle

/-- A dynamical rack cocycle $\alpha : Q \to Q \to F \to F \to F$ on a quandle $Q$ is a **dynamical
quandle cocycle** if it satisfies the diagonal idempotency condition $\alpha(y, y)(i, i) = i$ for
all $y \in Q$ and $i \in F$. -/
class IsDynamicalCocycle (Q : Type*) (F : Type*) [Quandle Q] (α : Q → Q → F → F → F) : Prop
    extends Rack.IsDynamicalCocycle Q F α where
  /-- Diagonal idempotency `α y y i i = i` ensuring `(y, i) ◃ (y, i) = (y, i)`. -/
  diag_idem : ∀ y : Q, ∀ i : F, α y y i i = i

/-- Underlying dynamical rack cocycle of a dynamical quandle cocycle. -/
add_decl_doc Quandle.IsDynamicalCocycle.toIsDynamicalCocycle

/-- Characterization of `Quandle.IsDynamicalCocycle Q F α` as a dynamical rack cocycle satisfying
diagonal idempotency `α y y i i = i`. -/
theorem isDynamicalCocycle_iff {Q : Type*} {F : Type*} [Quandle Q]
    (α : Q → Q → F → F → F) :
    IsDynamicalCocycle Q F α ↔
      Rack.IsDynamicalCocycle Q F α ∧ ∀ y : Q, ∀ i : F, α y y i i = i :=
  ⟨fun h ↦ ⟨h.toIsDynamicalCocycle, h.diag_idem⟩,
    fun h ↦ { bijective_act := h.1.bijective_act, cocycle := h.1.cocycle, diag_idem := h.2 }⟩

/-- Expanded characterization of `Quandle.IsDynamicalCocycle Q F α` into its three defining
conditions. -/
theorem isDynamicalCocycle_iff_forall {Q : Type*} {F : Type*} [Quandle Q]
    (α : Q → Q → F → F → F) :
    IsDynamicalCocycle Q F α ↔
      (∀ y₁ y₂ : Q, ∀ i : F, Function.Bijective (α y₁ y₂ i)) ∧
        (∀ y₁ y₂ y₃ : Q, ∀ i j k : F,
          α y₁ (y₂ ◃ y₃) i (α y₂ y₃ j k) = α (y₁ ◃ y₂) (y₁ ◃ y₃) (α y₁ y₂ i j) (α y₁ y₃ i k)) ∧
        ∀ y : Q, ∀ i : F, α y y i i = i := by
  rw [isDynamicalCocycle_iff, Rack.isDynamicalCocycle_iff, and_assoc]

end Quandle

/-! ### Dynamical Extension `Y ×_α F` -/

namespace Rack

/-- The dynamical cocycle extension $Y \times_\alpha F$ of a base $Y$ by a fiber type $F$ along
$\alpha : Y \to Y \to F \to F \to F$, with carrier $Y \times F$ and operation
$(y_1, i) \triangleright (y_2, j) = (y_1 \triangleright y_2, \alpha(y_1, y_2)(i, j))$. -/
@[ext]
structure DynamicalExt (Y : Type*) (F : Type*) (α : Y → Y → F → F → F) where
  /-- Base coordinate in `Y`. -/
  base : Y
  /-- Fiber coordinate in `F`. -/
  fiber : F

namespace DynamicalExt

section CarrierAPI

variable (Y : Type*) (F : Type*) (α : Y → Y → F → F → F)

/-- Canonical bijection between `Rack.DynamicalExt Y F α` and the Cartesian product `Y × F`. -/
@[expose] def equivProd : DynamicalExt Y F α ≃ Y × F where
  toFun p := (p.base, p.fiber)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Evaluation of `Rack.DynamicalExt.equivProd Y F α` on `p`. -/
@[simp, grind =] theorem equivProd_apply (p : DynamicalExt Y F α) :
    equivProd Y F α p = (p.base, p.fiber) := rfl

/-- Evaluation of `(Rack.DynamicalExt.equivProd Y F α).symm` on `p`. -/
@[simp, grind =] theorem equivProd_symm_apply (p : Y × F) :
    (equivProd Y F α).symm p = ⟨p.1, p.2⟩ := rfl

/-- `Rack.DynamicalExt Y F α` is nonempty whenever `Y` and `F` are nonempty. -/
instance instNonempty [Nonempty Y] [Nonempty F] : Nonempty (DynamicalExt Y F α) :=
  ⟨⟨Classical.arbitrary Y, Classical.arbitrary F⟩⟩

/-- `Rack.DynamicalExt Y F α` is inhabited whenever `Y` and `F` are inhabited. -/
instance instInhabited [Inhabited Y] [Inhabited F] : Inhabited (DynamicalExt Y F α) :=
  ⟨⟨default, default⟩⟩

/-- `Rack.DynamicalExt Y F α` is a subsingleton whenever `Y` and `F` are subsingletons. -/
instance instSubsingleton [Subsingleton Y] [Subsingleton F] : Subsingleton (DynamicalExt Y F α) :=
  (equivProd Y F α).injective.subsingleton

/-- `Rack.DynamicalExt Y F α` is nontrivial whenever `Y × F` is nontrivial. -/
instance instNontrivial [Nontrivial (Y × F)] : Nontrivial (DynamicalExt Y F α) :=
  (equivProd Y F α).nontrivial

/-- `Rack.DynamicalExt Y F α` is finite whenever `Y` and `F` are finite. -/
instance instFinite [Finite Y] [Finite F] : Finite (DynamicalExt Y F α) :=
  Finite.of_equiv (Y × F) (equivProd Y F α).symm

/-- `Rack.DynamicalExt Y F α` carries a canonical `Fintype` instance when `Y` and `F` do. -/
instance instFintype [Fintype Y] [Fintype F] : Fintype (DynamicalExt Y F α) :=
  Fintype.ofEquiv (Y × F) (equivProd Y F α).symm

/-- `Rack.DynamicalExt Y F α` carries decidable equality inherited from `Y` and `F`. -/
instance instDecidableEq [DecidableEq Y] [DecidableEq F] : DecidableEq (DynamicalExt Y F α) :=
  (equivProd Y F α).decidableEq

end CarrierAPI

section RackStructure

variable {Y : Type*} {F : Type*} {α : Y → Y → F → F → F} [Rack Y] [IsDynamicalCocycle Y F α]

/-- Canonical `Rack` structure on `Rack.DynamicalExt Y F α` for a dynamical rack cocycle `α`. -/
noncomputable instance instRack : Rack (DynamicalExt Y F α) where
  act p q := ⟨p.base ◃ q.base, α p.base q.base p.fiber q.fiber⟩
  self_distrib {p q r} := by
    ext
    · exact Shelf.self_distrib
    · exact IsDynamicalCocycle.cocycle p.base q.base r.base p.fiber q.fiber r.fiber
  invAct p q :=
    ⟨p.base ◃⁻¹ q.base,
      (Equiv.ofBijective (α p.base (p.base ◃⁻¹ q.base) p.fiber)
        (IsDynamicalCocycle.bijective_act _ _ _)).symm q.fiber⟩
  left_inv p q := by
    ext
    · exact Rack.left_inv p.base q.base
    · dsimp only
      have hbase : p.base ◃⁻¹ (p.base ◃ q.base) = q.base := Rack.left_inv p.base q.base
      apply (Equiv.ofBijective (α p.base (p.base ◃⁻¹ (p.base ◃ q.base)) p.fiber)
        (IsDynamicalCocycle.bijective_act _ _ _)).injective
      rw [Equiv.apply_symm_apply]
      change α p.base q.base p.fiber q.fiber =
        α p.base (p.base ◃⁻¹ (p.base ◃ q.base)) p.fiber q.fiber
      rw [hbase]
  right_inv p q := by
    ext
    · exact Rack.right_inv p.base q.base
    · exact (Equiv.ofBijective (α p.base (p.base ◃⁻¹ q.base) p.fiber)
        (IsDynamicalCocycle.bijective_act _ _ _)).apply_symm_apply q.fiber

/-- Explicit formula for the forward action `p ◃ q` in `Rack.DynamicalExt Y F α`. -/
theorem act_eq (p q : DynamicalExt Y F α) :
    p ◃ q = ⟨p.base ◃ q.base, α p.base q.base p.fiber q.fiber⟩ := rfl

/-- Base coordinate of `p ◃ q` in `Rack.DynamicalExt Y F α`. -/
@[simp, grind =] theorem base_act (p q : DynamicalExt Y F α) :
    (p ◃ q).base = p.base ◃ q.base := rfl

/-- Fiber coordinate of `p ◃ q` in `Rack.DynamicalExt Y F α`. -/
@[simp, grind =] theorem fiber_act (p q : DynamicalExt Y F α) :
    (p ◃ q).fiber = α p.base q.base p.fiber q.fiber := rfl

/-- Base coordinate of `p ◃⁻¹ q` in `Rack.DynamicalExt Y F α`. -/
@[simp, grind =] theorem base_invAct (p q : DynamicalExt Y F α) :
    (p ◃⁻¹ q).base = p.base ◃⁻¹ q.base := rfl

/-- Applying `α p.base (p.base ◃⁻¹ q.base) p.fiber` to `(p ◃⁻¹ q).fiber` recovers `q.fiber`. -/
theorem act_fiber_invAct (p q : DynamicalExt Y F α) :
    α p.base (p.base ◃⁻¹ q.base) p.fiber (p ◃⁻¹ q).fiber = q.fiber :=
  (Equiv.ofBijective (α p.base (p.base ◃⁻¹ q.base) p.fiber)
    (IsDynamicalCocycle.bijective_act _ _ _)).apply_symm_apply q.fiber

variable (Y F α) in
/-- Canonical first-coordinate projection `Rack.DynamicalExt Y F α →◃ Y`. -/
@[expose] def fstHom : DynamicalExt Y F α →◃ Y where
  toFun := DynamicalExt.base
  map_act' := rfl

/-- Evaluation of `Rack.DynamicalExt.fstHom Y F α` on `p`. -/
@[simp, grind =] theorem fstHom_apply (p : DynamicalExt Y F α) :
    fstHom Y F α p = p.base := rfl

variable (Y F α) in
/-- The projection `Rack.DynamicalExt.fstHom Y F α` is surjective whenever `F` is nonempty. -/
theorem surjective_fstHom [Nonempty F] :
    Function.Surjective (fstHom Y F α) := fun y ↦ by
  obtain ⟨i⟩ := ‹Nonempty F›
  exact ⟨⟨y, i⟩, rfl⟩

variable (Y F α) in
/-- Canonical bijection identifying the fiber `(fstHom Y F α ⁻¹' {y})` over `y : Y` with `F`. -/
@[expose] def fiberEquiv (y : Y) :
    (fstHom Y F α ⁻¹' {y}) ≃ F where
  toFun p := p.val.fiber
  invFun i := ⟨⟨y, i⟩, rfl⟩
  left_inv p := by
    ext
    · exact p.property.symm
    · rfl
  right_inv _ := rfl

/-- Evaluation of `Rack.DynamicalExt.fiberEquiv Y F α y`. -/
@[simp, grind =] theorem fiberEquiv_apply (y : Y) (p : fstHom Y F α ⁻¹' {y}) :
    fiberEquiv Y F α y p = p.val.fiber := rfl

/-- Evaluation of `(Rack.DynamicalExt.fiberEquiv Y F α y).symm`. -/
@[simp, grind =] theorem fiberEquiv_symm_apply (y : Y) (i : F) :
    (fiberEquiv Y F α y).symm i = ⟨⟨y, i⟩, rfl⟩ := rfl

variable (Y F α) in
/-- Every fiber of `Rack.DynamicalExt.fstHom Y F α` has the same cardinality as `F`. -/
theorem card_fiber_fstHom (y : Y) :
    Cardinal.mk (fstHom Y F α ⁻¹' {y}) = Cardinal.lift (Cardinal.mk F) :=
  (Cardinal.mk_congr ((fiberEquiv Y F α y).trans Equiv.ulift.symm)).trans
    (Cardinal.mk_uLift F)

end RackStructure

section QuandleStructure

variable {Q : Type*} {F : Type*} {α : Q → Q → F → F → F} [Quandle Q]
  [Quandle.IsDynamicalCocycle Q F α]

/-- Canonical `Quandle` structure on `Rack.DynamicalExt Q F α` for a dynamical quandle cocycle
`α`. -/
noncomputable instance instQuandle : Quandle (DynamicalExt Q F α) where
  fix {p} := by
    ext
    · exact Quandle.fix
    · exact Quandle.IsDynamicalCocycle.diag_idem p.base p.fiber

end QuandleStructure

end DynamicalExt

end Rack

/-! ### Recognition of Surjective Rack Homomorphisms with Equicardinal Fibers -/

namespace Rack

section FiberCardinality

variable {X : Type*} {Y : Type*} [Rack X] [Rack Y]

private def fiberActFiberEquiv (f : X →◃ Y) {x₁ : X} {y₁ y₂ : Y} (hx₁ : f x₁ = y₁) :
    (f ⁻¹' {y₂}) ≃ (f ⁻¹' {y₁ ◃ y₂}) where
  toFun z := ⟨x₁ ◃ z.val, by
    change f (x₁ ◃ z.val) = y₁ ◃ y₂
    rw [f.map_act, hx₁, show f z.val = y₂ from z.property]⟩
  invFun w := ⟨x₁ ◃⁻¹ w.val, by
    change f (x₁ ◃⁻¹ w.val) = y₂
    rw [f.map_invAct, hx₁, show f w.val = y₁ ◃ y₂ from w.property, Rack.left_inv]⟩
  left_inv z := Subtype.ext (Rack.left_inv x₁ z.val)
  right_inv w := Subtype.ext (Rack.right_inv x₁ w.val)

/-- For a surjective rack homomorphism `f : X →◃ Y`, the fibers over `y₂` and `y₁ ◃ y₂` have the
same cardinality for all `y₁ y₂ : Y`. -/
theorem card_fiber_act_eq (f : X →◃ Y) (hf : Function.Surjective f) (y₁ y₂ : Y) :
    Cardinal.mk (f ⁻¹' {y₂}) = Cardinal.mk (f ⁻¹' {y₁ ◃ y₂}) := by
  obtain ⟨x₁, hx₁⟩ := hf y₁
  exact Cardinal.mk_congr (fiberActFiberEquiv f hx₁)

/-- For a surjective rack homomorphism `f : X →◃ Y` onto a connected rack `Y`, all fibers of `f`
have the same cardinality. -/
theorem card_fiber_eq_of_isConnected (hconn : IsConnected Y) (f : X →◃ Y)
    (hf : Function.Surjective f) (y₁ y₂ : Y) :
    Cardinal.mk (f ⁻¹' {y₁}) = Cardinal.mk (f ⁻¹' {y₂}) := by
  obtain ⟨_, htrans⟩ := isConnected_iff.mp hconn
  obtain ⟨⟨g, hg⟩, hgy⟩ := htrans y₁ y₂
  change g y₁ = y₂ at hgy
  rw [← hgy]
  clear hgy y₂
  revert y₁
  induction hg using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨a, rfl⟩ := hu
    intro y₁
    exact card_fiber_act_eq f hf a y₁
  | one => intro _; rfl
  | mul u v _ _ ihu ihv =>
    intro y₁
    exact (ihv y₁).trans (ihu (v y₁))
  | inv u _ ihu =>
    intro y₁
    have h := ihu (u.symm y₁)
    rw [ShelfEquiv.apply_symm_apply] at h
    exact h.symm

end FiberCardinality

section Recognition

private noncomputable def fiberSectionEquiv {X : Type*} {Y : Type*} {F : Type*}
    (f : X → Y) (φ : ∀ y : Y, (f ⁻¹' {y}) ≃ F) : X ≃ Y × F where
  toFun x := (f x, φ (f x) ⟨x, rfl⟩)
  invFun p := ((φ p.1).symm p.2).val
  left_inv x := congrArg Subtype.val ((φ (f x)).symm_apply_apply ⟨x, rfl⟩)
  right_inv := by
    rintro ⟨y, i⟩
    rcases h : (φ y).symm i with ⟨x, hx⟩
    change f x = y at hx
    subst hx
    dsimp only
    rw [h]
    ext
    · rfl
    · dsimp only
      exact (congrArg (φ (f x)) h.symm).trans (Equiv.apply_symm_apply (φ (f x)) i)

/-- Recognition theorem for dynamical rack extensions: if `f : X →◃ Y` is a surjective rack
homomorphism all of whose fibers have the same cardinality, then `X` is isomorphic over `Y` to a
dynamical extension `Rack.DynamicalExt Y F α`. -/
theorem exists_dynamicalExt_of_surjective_of_same_fiber_card
    {X : Type u} {Y : Type v} [Rack X] [Rack Y] (f : X →◃ Y) (hf : Function.Surjective f)
    (hcard : ∀ y₁ y₂ : Y, Cardinal.mk (f ⁻¹' {y₁}) = Cardinal.mk (f ⁻¹' {y₂})) :
    ∃ (F : Type u) (α : Y → Y → F → F → F) (_ : IsDynamicalCocycle Y F α)
      (e : X ≃◃ @DynamicalExt Y F α), ∀ x : X, (e x).base = f x := by
  by_cases hX : Nonempty X
  · -- Step 1: Trivialize the fibers of `f` to obtain a section equivalence `ψ : X ≃ Y × F`.
    obtain ⟨x₀⟩ := hX
    let y₀ : Y := f x₀
    let F : Type u := ↥(f ⁻¹' {y₀})
    have hφ : ∀ y : Y, Nonempty ((f ⁻¹' {y}) ≃ F) := fun y ↦ Cardinal.eq.mp (hcard y y₀)
    let φ : ∀ y : Y, (f ⁻¹' {y}) ≃ F := fun y ↦ Classical.choice (hφ y)
    let ψ : X ≃ Y × F := fiberSectionEquiv f φ
    have hψ_fst : ∀ x : X, (ψ x).1 = f x := fun _ ↦ rfl
    have hf_symm : ∀ (y : Y) (i : F), f (ψ.symm (y, i)) = y := fun y i ↦ ((φ y).symm i).property
    -- Step 2: Transport the rack operation of `X` along `ψ` to define the cocycle `α`.
    let α : Y → Y → F → F → F := fun y₁ y₂ i j ↦
      φ (y₁ ◃ y₂) ⟨ψ.symm (y₁, i) ◃ ψ.symm (y₂, j), by
        change f (ψ.symm (y₁, i) ◃ ψ.symm (y₂, j)) = y₁ ◃ y₂
        rw [f.map_act, hf_symm y₁ i, hf_symm y₂ j]⟩
    have hφ_congr : ∀ {x : X} {a b : Y}, a = b → ∀ (ha : f x = a) (hb : f x = b),
        φ a ⟨x, ha⟩ = φ b ⟨x, hb⟩ := by
      rintro x a _ rfl ha _
      rfl
    have hψ_act : ∀ x₁ x₂ : X, (ψ (x₁ ◃ x₂)).2 = α (f x₁) (f x₂) (ψ x₁).2 (ψ x₂).2 := by
      intro x₁ x₂
      have hf12 : f (x₁ ◃ x₂) = f x₁ ◃ f x₂ := f.map_act
      have hx1 : ψ.symm (f x₁, (ψ x₁).2) = x₁ := ψ.symm_apply_apply x₁
      have hx2 : ψ.symm (f x₂, (ψ x₂).2) = x₂ := ψ.symm_apply_apply x₂
      refine (hφ_congr hf12 rfl hf12).trans ?_
      change φ (f x₁ ◃ f x₂) ⟨x₁ ◃ x₂, hf12⟩ =
        φ (f x₁ ◃ f x₂) ⟨ψ.symm (f x₁, (ψ x₁).2) ◃ ψ.symm (f x₂, (ψ x₂).2), _⟩
      congr 1
      ext
      exact (congrArg₂ Shelf.act hx1 hx2).symm
    -- Step 3: Verify fiber bijectivity and the dynamical cocycle identity for `α`.
    have hbij : ∀ y₁ y₂ : Y, ∀ i : F, Function.Bijective (α y₁ y₂ i) := by
      intro y₁ y₂ i
      let x₁ : X := ψ.symm (y₁, i)
      have hx₁ : f x₁ = y₁ := hf_symm y₁ i
      let compEquiv : F ≃ F :=
        ((φ y₂).symm.trans (fiberActFiberEquiv f hx₁)).trans (φ (y₁ ◃ y₂))
      have hcomp : (compEquiv : F → F) = α y₁ y₂ i := by
        ext j
        rfl
      rw [← hcomp]
      exact compEquiv.bijective
    have hcoc : ∀ y₁ y₂ y₃ : Y, ∀ i j k : F,
        α y₁ (y₂ ◃ y₃) i (α y₂ y₃ j k) =
          α (y₁ ◃ y₂) (y₁ ◃ y₃) (α y₁ y₂ i j) (α y₁ y₃ i k) := by
      intro y₁ y₂ y₃ i j k
      let x₁ : X := ψ.symm (y₁, i)
      let x₂ : X := ψ.symm (y₂, j)
      let x₃ : X := ψ.symm (y₃, k)
      have hp1 : ψ x₁ = (y₁, i) := ψ.apply_symm_apply (y₁, i)
      have hp2 : ψ x₂ = (y₂, j) := ψ.apply_symm_apply (y₂, j)
      have hp3 : ψ x₃ = (y₃, k) := ψ.apply_symm_apply (y₃, k)
      have hf1 : f x₁ = y₁ := congrArg Prod.fst hp1
      have hf2 : f x₂ = y₂ := congrArg Prod.fst hp2
      have hf3 : f x₃ = y₃ := congrArg Prod.fst hp3
      have hi : (ψ x₁).2 = i := congrArg Prod.snd hp1
      have hj : (ψ x₂).2 = j := congrArg Prod.snd hp2
      have hk : (ψ x₃).2 = k := congrArg Prod.snd hp3
      have h23 : (ψ (x₂ ◃ x₃)).2 = α y₂ y₃ j k := by
        rw [hψ_act x₂ x₃, hf2, hf3, hj, hk]
      have h12 : (ψ (x₁ ◃ x₂)).2 = α y₁ y₂ i j := by
        rw [hψ_act x₁ x₂, hf1, hf2, hi, hj]
      have h13 : (ψ (x₁ ◃ x₃)).2 = α y₁ y₃ i k := by
        rw [hψ_act x₁ x₃, hf1, hf3, hi, hk]
      have hlhs : (ψ (x₁ ◃ (x₂ ◃ x₃))).2 = α y₁ (y₂ ◃ y₃) i (α y₂ y₃ j k) := by
        rw [hψ_act x₁ (x₂ ◃ x₃), f.map_act, hf1, hf2, hf3, hi, h23]
      have hrhs : (ψ ((x₁ ◃ x₂) ◃ (x₁ ◃ x₃))).2 =
          α (y₁ ◃ y₂) (y₁ ◃ y₃) (α y₁ y₂ i j) (α y₁ y₃ i k) := by
        rw [hψ_act (x₁ ◃ x₂) (x₁ ◃ x₃), f.map_act, f.map_act, hf1, hf2, hf3, h12, h13]
      rw [← hlhs, ← hrhs, Shelf.self_distrib]
    -- Step 4: Package `ψ` as a base-preserving rack isomorphism `X ≃◃ DynamicalExt Y F α`.
    let hα : IsDynamicalCocycle Y F α := ⟨hbij, hcoc⟩
    let instR : Rack (DynamicalExt Y F α) := @DynamicalExt.instRack Y F α _ hα
    let e : X ≃◃ DynamicalExt Y F α :=
      { toFun := fun x ↦ ⟨(ψ x).1, (ψ x).2⟩
        invFun := fun p ↦ ψ.symm (p.base, p.fiber)
        left_inv := fun x ↦ ψ.symm_apply_apply x
        right_inv := fun p ↦
          DynamicalExt.ext
            (congrArg Prod.fst (ψ.apply_symm_apply (p.base, p.fiber)))
            (congrArg Prod.snd (ψ.apply_symm_apply (p.base, p.fiber)))
        map_act' := fun {x₁ x₂} ↦ DynamicalExt.ext f.map_act (hψ_act x₁ x₂) }
    exact ⟨F, α, hα, e, fun x ↦ hψ_fst x⟩
  · -- Empty case: `X` and `Y` are both empty, so a `PUnit` fiber with trivial cocycle suffices.
    have hEmptyX : IsEmpty X := not_nonempty_iff.mp hX
    have hEmptyY : IsEmpty Y := ⟨fun y ↦ let ⟨x, _⟩ := hf y; IsEmpty.false x⟩
    let F : Type u := PUnit.{u + 1}
    let α : Y → Y → F → F → F := fun _ _ _ j ↦ j
    let hα : IsDynamicalCocycle Y F α := ⟨fun _ _ _ ↦ Function.bijective_id, fun _ _ _ _ _ _ ↦ rfl⟩
    let instR : Rack (DynamicalExt Y F α) := @DynamicalExt.instRack Y F α _ hα
    let e : X ≃◃ DynamicalExt Y F α :=
      { toFun := fun x ↦ False.elim (IsEmpty.false x)
        invFun := fun p ↦ False.elim (IsEmpty.false p.base)
        left_inv := fun x ↦ False.elim (IsEmpty.false x)
        right_inv := fun p ↦ False.elim (IsEmpty.false p.base)
        map_act' := fun {x₁ _} ↦ False.elim (IsEmpty.false x₁) }
    exact ⟨F, α, hα, e, fun x ↦ False.elim (IsEmpty.false x)⟩

end Recognition

end Rack

/-! ### Trivial and Non-Split Dynamical Extensions -/

namespace Rack

/-- The trivial dynamical cocycle $\alpha(y_1, y_2)(i, j) = j$ on $Y$ with fiber $F$. -/
@[expose] def trivialDynamicalCocycle (Y : Type*) (F : Type*) : Y → Y → F → F → F :=
  fun _ _ _ j ↦ j

/-- Evaluation of `Rack.trivialDynamicalCocycle Y F`. -/
@[simp, grind =] theorem trivialDynamicalCocycle_apply (Y : Type*) (F : Type*)
    (y₁ y₂ : Y) (i j : F) :
    trivialDynamicalCocycle Y F y₁ y₂ i j = j := rfl

/-- `Rack.trivialDynamicalCocycle Y F` is a dynamical rack cocycle for any rack `Y` and type `F`. -/
instance isDynamicalCocycle_trivialDynamicalCocycle (Y : Type*) (F : Type*) [Rack Y] :
    IsDynamicalCocycle Y F (trivialDynamicalCocycle Y F) where
  bijective_act _ _ _ := Function.bijective_id
  cocycle _ _ _ _ _ _ := rfl

namespace DynamicalExt

/-- Canonical rack isomorphism between the trivial dynamical extension
`Rack.DynamicalExt Y F (Rack.trivialDynamicalCocycle Y F)` and the direct product
`Y × Shelf.Trivial F`. -/
@[expose] noncomputable def trivialEquivProdTrivial (Y : Type*) (F : Type*) [Rack Y] :
    DynamicalExt Y F (trivialDynamicalCocycle Y F) ≃◃ Y × Shelf.Trivial F where
  toFun p := (p.base, Shelf.Trivial.ofVal p.fiber)
  invFun q := ⟨q.1, q.2.val⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_act' := by intro p q; ext <;> rfl

/-- Evaluation of `Rack.DynamicalExt.trivialEquivProdTrivial Y F` on `p`. -/
@[simp, grind =] theorem trivialEquivProdTrivial_apply (Y : Type*) (F : Type*) [Rack Y]
    (p : DynamicalExt Y F (trivialDynamicalCocycle Y F)) :
    trivialEquivProdTrivial Y F p = (p.base, Shelf.Trivial.ofVal p.fiber) := rfl

/-- Evaluation of `(Rack.DynamicalExt.trivialEquivProdTrivial Y F).symm` on `q`. -/
@[simp, grind =] theorem trivialEquivProdTrivial_symm_apply (Y : Type*) (F : Type*) [Rack Y]
    (q : Y × Shelf.Trivial F) :
    (trivialEquivProdTrivial Y F).symm q = ⟨q.1, q.2.val⟩ := rfl

end DynamicalExt

/-- Positive and negative nontrivial witnesses for `Rack.IsDynamicalCocycle`. -/
theorem exists_nontrivial_isDynamicalCocycle_and_not :
    (∃ (Y F : Type) (_ : Rack Y) (_ : Nontrivial Y) (_ : Nontrivial F)
      (α : Y → Y → F → F → F), IsDynamicalCocycle Y F α) ∧
    (∃ (Y F : Type) (_ : Rack Y) (_ : Nontrivial Y) (_ : Nontrivial F)
      (α : Y → Y → F → F → F), ¬ IsDynamicalCocycle Y F α) := by
  refine ⟨⟨Shelf.Trivial (ZMod 2), ZMod 2, inferInstance, inferInstance, inferInstance,
      trivialDynamicalCocycle (Shelf.Trivial (ZMod 2)) (ZMod 2), inferInstance⟩,
    ⟨Shelf.Trivial (ZMod 2), ZMod 2, inferInstance, inferInstance, inferInstance,
      fun _ _ _ _ ↦ (0 : ZMod 2), fun h ↦ ?_⟩⟩
  have hbij := (h.bijective_act (.ofVal 0) (.ofVal 0) 0).1 (a₁ := (0 : ZMod 2)) (a₂ := 1) rfl
  exact zero_ne_one hbij

end Rack

namespace Quandle

/-- `Rack.trivialDynamicalCocycle Q F` is a dynamical quandle cocycle for any quandle `Q` and type
`F`. -/
instance isDynamicalCocycle_trivialDynamicalCocycle (Q : Type*) (F : Type*) [Quandle Q] :
    IsDynamicalCocycle Q F (Rack.trivialDynamicalCocycle Q F) where
  diag_idem _ _ := rfl

/-- Explicit dynamical quandle cocycle on the four-element dihedral quandle $R_4$ with fiber
$\mathbb{Z}/2\mathbb{Z}$, defined by
$\alpha(y_1, y_2)(i, j) = j + \phi_4(y_1, y_2)$ where $\phi_4(y_1, y_2) = 1$ iff $y_2 = 1$ and
$y_1 \in \{0, 2\}$. -/
@[expose] def dihedralFourDynamicalCocycle (y₁ y₂ : Dihedral 4) (_i j : ZMod 2) : ZMod 2 :=
  j + if Dihedral.toZMod y₂ = 1 ∧
      (Dihedral.toZMod y₁ = 0 ∨ Dihedral.toZMod y₁ = 2) then 1 else 0

/-- Definitional unfolding of `Quandle.dihedralFourDynamicalCocycle`. -/
theorem dihedralFourDynamicalCocycle_def (y₁ y₂ : Dihedral 4) (i j : ZMod 2) :
    dihedralFourDynamicalCocycle y₁ y₂ i j =
      j + if Dihedral.toZMod y₂ = 1 ∧
          (Dihedral.toZMod y₁ = 0 ∨ Dihedral.toZMod y₁ = 2) then 1 else 0 := rfl

/-- Evaluation of `Quandle.dihedralFourDynamicalCocycle` on `Dihedral.ofZMod` inputs. -/
@[simp, grind =] theorem dihedralFourDynamicalCocycle_ofZMod (x y : ZMod 4) (i j : ZMod 2) :
    dihedralFourDynamicalCocycle (Dihedral.ofZMod x) (Dihedral.ofZMod y) i j =
      j + if y = 1 ∧ (x = 0 ∨ x = 2) then 1 else 0 := rfl

/-- `Quandle.dihedralFourDynamicalCocycle` is a dynamical quandle cocycle on $R_4$ with fiber
$\mathbb{Z}/2\mathbb{Z}$. -/
instance isQuandleDynamicalCocycle_dihedralFourDynamicalCocycle :
    IsDynamicalCocycle (Dihedral 4) (ZMod 2) dihedralFourDynamicalCocycle where
  bijective_act y₁ y₂ _ :=
    (Equiv.addRight (if Dihedral.toZMod y₂ = 1 ∧
      (Dihedral.toZMod y₁ = 0 ∨ Dihedral.toZMod y₁ = 2) then (1 : ZMod 2) else 0)).bijective
  cocycle y₁ y₂ y₃ i j k := by
    obtain ⟨y₁, rfl⟩ := (Dihedral.equivZMod 4).symm.surjective y₁
    obtain ⟨y₂, rfl⟩ := (Dihedral.equivZMod 4).symm.surjective y₂
    obtain ⟨y₃, rfl⟩ := (Dihedral.equivZMod 4).symm.surjective y₃
    simp only [Dihedral.equivZMod_symm_apply, Dihedral.ofZMod_act,
      dihedralFourDynamicalCocycle_ofZMod]
    revert y₁ y₂ y₃ i j k
    decide
  diag_idem y i := by
    obtain ⟨y, rfl⟩ := (Dihedral.equivZMod 4).symm.surjective y
    simp only [Dihedral.equivZMod_symm_apply, dihedralFourDynamicalCocycle_ofZMod]
    revert y i
    decide

/-- The dynamical extension $R_4 \times_\alpha \mathbb{Z}/2\mathbb{Z}$ along
`Quandle.dihedralFourDynamicalCocycle` is **non-split**: there is no base-preserving quandle
isomorphism $R_4 \times_\alpha \mathbb{Z}/2\mathbb{Z} \simeq_\triangleright
R_4 \times \mathrm{Triv}(\mathbb{Z}/2\mathbb{Z})$. -/
theorem not_exists_base_preserving_equiv_dihedralFourDynamicalCocycle :
    ¬ ∃ e : Rack.DynamicalExt (Dihedral 4) (ZMod 2) dihedralFourDynamicalCocycle ≃◃
        Dihedral 4 × Shelf.Trivial (ZMod 2),
      ∀ p, (e p).1 = p.base := by
  rintro ⟨e, he⟩
  -- Step 1: Compare the two fiber images `(e ⟨y, 0⟩).2` and `(e ⟨y, 1⟩).2` in `ZMod 2`.
  let γ : Dihedral 4 → ZMod 2 := fun y ↦ (e ⟨y, 0⟩).2.val
  have hfiber_ne : ∀ y : Dihedral 4, (e ⟨y, 1⟩).2.val ≠ γ y := by
    intro y hEq
    have hfull : e ⟨y, 1⟩ = e ⟨y, 0⟩ := by
      ext
      · exact (he ⟨y, 1⟩).trans (he ⟨y, 0⟩).symm
      · exact hEq
    have h01 := congrArg Rack.DynamicalExt.fiber (e.injective hfull)
    exact one_ne_zero h01
  have hfiber_one : ∀ y : Dihedral 4, (e ⟨y, 1⟩).2.val = γ y + 1 := by
    intro y
    have hne := hfiber_ne y
    generalize (e ⟨y, 1⟩).2.val = a at hne ⊢
    generalize γ y = b at hne ⊢
    revert a b hne
    decide
  -- Step 2: Deduce the coboundary relation `α y₁ y₂ 0 0 + γ (y₁ ◃ y₂) = γ y₂`.
  have hcob : ∀ y₁ y₂ : Dihedral 4,
      dihedralFourDynamicalCocycle y₁ y₂ 0 0 + γ (y₁ ◃ y₂) = γ y₂ := by
    intro y₁ y₂
    have hact := congrArg (fun q : Dihedral 4 × Shelf.Trivial (ZMod 2) ↦ q.2.val)
      (e.map_act ⟨y₁, 0⟩ ⟨y₂, 0⟩)
    simp only [Shelf.snd_act, Shelf.Trivial.act_eq, Rack.DynamicalExt.act_eq] at hact
    rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1)
      (dihedralFourDynamicalCocycle y₁ y₂ 0 0) with hc | hc
    · rw [hc] at hact ⊢
      simpa only [zero_add] using hact
    · rw [hc, hfiber_one] at hact
      rw [hc, add_comm]
      exact hact
  -- Step 3: Evaluate at `(0, 1)` and `(0, 3)` in `R₄` to derive `1 = 0` in `ZMod 2`.
  have h01 := hcob (Dihedral.ofZMod 0) (Dihedral.ofZMod 1)
  have h03 := hcob (Dihedral.ofZMod 0) (Dihedral.ofZMod 3)
  have he01 : Dihedral.ofZMod (0 : ZMod 4) ◃ Dihedral.ofZMod 1 = Dihedral.ofZMod 3 :=
    congrArg Dihedral.ofZMod (by decide)
  have he03 : Dihedral.ofZMod (0 : ZMod 4) ◃ Dihedral.ofZMod 3 = Dihedral.ofZMod 1 :=
    congrArg Dihedral.ofZMod (by decide)
  rw [he01] at h01
  rw [he03] at h03
  have hv01 :
      dihedralFourDynamicalCocycle (Dihedral.ofZMod 0) (Dihedral.ofZMod 1) 0 0 = 1 := by
    decide
  have hv03 :
      dihedralFourDynamicalCocycle (Dihedral.ofZMod 0) (Dihedral.ofZMod 3) 0 0 = 0 := by
    decide
  rw [hv01] at h01
  rw [hv03, zero_add] at h03
  have hsum : (1 + γ (Dihedral.ofZMod 3)) + γ (Dihedral.ofZMod 1) =
      γ (Dihedral.ofZMod 1) + γ (Dihedral.ofZMod 3) := by
    rw [h01, h03]
  generalize γ (Dihedral.ofZMod 1) = a at hsum
  generalize γ (Dihedral.ofZMod 3) = b at hsum
  revert a b hsum
  decide

/-- Positive and negative nontrivial witnesses for `Quandle.IsDynamicalCocycle`. -/
theorem exists_nontrivial_isDynamicalCocycle_and_not :
    (∃ (Q F : Type) (_ : Quandle Q) (_ : Nontrivial Q) (_ : Nontrivial F)
      (α : Q → Q → F → F → F), IsDynamicalCocycle Q F α) ∧
    (∃ (Q F : Type) (_ : Quandle Q) (_ : Nontrivial Q) (_ : Nontrivial F)
      (α : Q → Q → F → F → F), Rack.IsDynamicalCocycle Q F α ∧ ¬ IsDynamicalCocycle Q F α) := by
  have : Fact (1 < 4) := ⟨by decide⟩
  refine ⟨⟨Dihedral 4, ZMod 2, inferInstance, inferInstance, inferInstance,
      dihedralFourDynamicalCocycle, inferInstance⟩,
    ⟨Shelf.Trivial (ZMod 2), ZMod 2, inferInstance, inferInstance, inferInstance,
      fun _ _ _ j ↦ j + 1, ?_, fun h ↦ ?_⟩⟩
  · exact ⟨fun _ _ _ ↦ (Equiv.addRight (1 : ZMod 2)).bijective, fun _ _ _ _ _ _ ↦ rfl⟩
  · have hid := h.diag_idem (Shelf.Trivial.ofVal (0 : ZMod 2)) 0
    simp only [zero_add] at hid
    exact one_ne_zero hid

end Quandle

end
