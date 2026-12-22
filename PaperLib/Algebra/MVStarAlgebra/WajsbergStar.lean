module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Wajsberg* Algebras, the Standard Real Model, and Syntactic Terms

This module introduces Wajsberg* algebras (`WajsbergStarAlgebra`), the `(→, ¬, 1)` algebraic
signature term-equivalent to Chang's `MV*`-algebras, independently of `MVStarAlgebra.Basic`. It
develops the equational and join-semilattice calculus from `(W*1)`–`(W*11)`, homomorphisms
(`WajsbergStarHom`) and isomorphisms (`WajsbergStarEquiv`), `Prod`, `Pi`, and `ULift` instances,
the real model `StandardWajsbergStar := Set.Icc (-1 : ℝ) 1`, and the term algebra
`WajsbergStarTerm V` with semantic consequence `WajsbergStarTerm.SemConsequence`.

## Main declarations

- `WajsbergStarAlgebra`, `WajsbergStarAlgebra.ext_inst`: typeclass obeying `(W*1)`–`(W*11)`.
- `WajsbergStarAlgebra.wsZero`, `posPart`, `negPart`, `wsSup`, `wsLe`, `IsDesignated`: derived
  operations, partial order, and designated elements.
- `WajsbergStarHom`, `WajsbergStarEquiv`, `Prod.instWajsbergStarAlgebra`,
  `Pi.instWajsbergStarAlgebra`, `ULift.instWajsbergStarAlgebra`.
- `StandardWajsbergStar`, `StandardWajsbergStar.instWajsbergStarAlgebra`: canonical instance on
  `Set.Icc (-1 : ℝ) 1` where `IsDesignated x ↔ 0 ≤ (x : ℝ)`.
- `WajsbergStarTerm`, `evalOps`, `eval`, `bind`, `map`, `SemConsequence`: terms, substitution,
  evaluation, semantic consequence, and nontrivial positive/negative witnesses.

## References

* Lei Cai, Wenjuan Chen, *Strong quasi-MV* algebras and their logics*, arXiv:2503.13887 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

section WajsbergStarAlgebras

/-- A Wajsberg* algebra `(M, →, ¬, 1)` of type `⟨2, 1, 0⟩` obeying axioms `(W*1)`–`(W*11)`.
Dedicated field names avoid typeclass diamonds with ordered rings and lattices. -/
class WajsbergStarAlgebra (M : Type*) where
  /-- Wajsberg* implication `x → y`. -/
  wsImp : M → M → M
  /-- Wajsberg* negation `¬x`. -/
  wsNeg : M → M
  /-- Top constant `1`. -/
  wsOne : M
  /-- `(W*1)` Contraposition: `x → y = (¬y) → (¬x)`. -/
  wsImp_contrapose (x y : M) : wsImp x y = wsImp (wsNeg y) (wsNeg x)
  /-- `(W*2)` Left-exchange: `(x → 1) → ((y → 1) → z) = (y → 1) → ((x → 1) → z)`. -/
  wsImp_wsOne_swap (x y z : M) :
    wsImp (wsImp x wsOne) (wsImp (wsImp y wsOne) z) =
      wsImp (wsImp y wsOne) (wsImp (wsImp x wsOne) z)
  /-- `(W*3)` Top absorption: `(1 → x) → 1 = 1`. -/
  wsImp_wsOne_left (x : M) : wsImp (wsImp wsOne x) wsOne = wsOne
  /-- `(W*4)` Zero left-neutrality: `(y → y) → x = x`. -/
  wsImp_self_wsImp (x y : M) : wsImp (wsImp y y) x = x
  /-- `(W*5)` Positive/negative decomposition: `x → y = (y⁺ → x⁻) → (x⁺ → y⁻)`. -/
  wsImp_decomp' (x y : M) :
    let pos (a : M) := wsImp (wsImp a wsOne) wsOne
    let neg (a : M) := wsImp (wsImp a (wsNeg wsOne)) (wsNeg wsOne)
    wsImp x y = wsImp (wsImp (pos y) (neg x)) (wsImp (pos x) (neg y))
  /-- `(W*6)` Anti-symmetry of negation over implication: `¬(x → y) = y → x`. -/
  wsNeg_wsImp (x y : M) : wsNeg (wsImp x y) = wsImp y x
  /-- `(W*7)` Involution of negation: `¬¬x = x`. -/
  wsNeg_wsNeg (x : M) : wsNeg (wsNeg x) = x
  /-- `(W*8)` Positive-part compatibility: `(x → (¬x → y))⁺ = x⁺ → (¬x⁺ → y⁺)`. -/
  posPart_wsImp_wsNeg' (x y : M) :
    let pos (a : M) := wsImp (wsImp a wsOne) wsOne
    pos (wsImp x (wsImp (wsNeg x) y)) = wsImp (pos x) (wsImp (wsNeg (pos x)) (pos y))
  /-- `(W*9)` Commutativity of derived join: `x ∨ y = y ∨ x`. -/
  wsSup_comm' (x y : M) :
    let pos (a : M) := wsImp (wsImp a wsOne) wsOne
    let neg (a : M) := wsImp (wsImp a (wsNeg wsOne)) (wsNeg wsOne)
    let sup (a b : M) := wsImp (wsImp (pos (wsImp (pos a) (pos b))) (neg (wsNeg a)))
      (wsImp (neg (wsImp (neg b) (neg a))) (neg a))
    sup x y = sup y x
  /-- `(W*10)` Associativity of derived join: `x ∨ (y ∨ z) = (x ∨ y) ∨ z`. -/
  wsSup_assoc' (x y z : M) :
    let pos (a : M) := wsImp (wsImp a wsOne) wsOne
    let neg (a : M) := wsImp (wsImp a (wsNeg wsOne)) (wsNeg wsOne)
    let sup (a b : M) := wsImp (wsImp (pos (wsImp (pos a) (pos b))) (neg (wsNeg a)))
      (wsImp (neg (wsImp (neg b) (neg a))) (neg a))
    sup x (sup y z) = sup (sup x y) z
  /-- `(W*11)` Right-distributivity over join: `x → (y ∨ z) = (x → y) ∨ (x → z)`. -/
  wsImp_wsSup' (x y z : M) :
    let pos (a : M) := wsImp (wsImp a wsOne) wsOne
    let neg (a : M) := wsImp (wsImp a (wsNeg wsOne)) (wsNeg wsOne)
    let sup (a b : M) := wsImp (wsImp (pos (wsImp (pos a) (pos b))) (neg (wsNeg a)))
      (wsImp (neg (wsImp (neg b) (neg a))) (neg a))
    wsImp x (sup y z) = sup (wsImp x y) (wsImp x z)

attribute [simp, grind =] WajsbergStarAlgebra.wsImp_wsOne_left
  WajsbergStarAlgebra.wsNeg_wsImp WajsbergStarAlgebra.wsNeg_wsNeg

namespace WajsbergStarAlgebra

/-- Extensionality for `WajsbergStarAlgebra` instances on the same carrier `M`. -/
@[ext] theorem ext_inst {M : Type*} {M₁ M₂ : WajsbergStarAlgebra M}
    (hImp : ∀ x y : M, @wsImp M M₁ x y = @wsImp M M₂ x y)
    (hNeg : ∀ x : M, @wsNeg M M₁ x = @wsNeg M M₂ x)
    (hOne : @wsOne M M₁ = @wsOne M M₂) : M₁ = M₂ := by
  cases M₁ with | mk i₁ n₁ o₁ _ _ _ _ _ _ _ _ _ _ _ =>
  cases M₂ with | mk i₂ n₂ o₂ _ _ _ _ _ _ _ _ _ _ _ =>
  have hI : i₁ = i₂ := funext fun x ↦ funext fun y ↦ hImp x y
  have hN : n₁ = n₂ := funext hNeg
  dsimp only at hOne; subst hI hN hOne; rfl

/-! ### Derived Operations and Equational Calculus -/

section Calculus
variable {M : Type*} [WajsbergStarAlgebra M]

/-- Neutral zero element `0 := 1 → 1`. -/
def wsZero : M := wsImp wsOne wsOne

theorem wsZero_def : (wsZero : M) = wsImp wsOne wsOne := rfl

/-- Positive part `x⁺ := (x → 1) → 1`. -/
def posPart (x : M) : M := wsImp (wsImp x wsOne) wsOne

theorem posPart_def (x : M) : posPart x = wsImp (wsImp x wsOne) wsOne := rfl

/-- Negative part `x⁻ := (x → ¬1) → ¬1`. -/
def negPart (x : M) : M := wsImp (wsImp x (wsNeg wsOne)) (wsNeg wsOne)

theorem negPart_def (x : M) : negPart x = wsImp (wsImp x (wsNeg wsOne)) (wsNeg wsOne) := rfl

/-- Derived join `((x⁺ → y⁺)⁺ → (¬x)⁻) → ((y⁻ → x⁻)⁻ → x⁻)`. -/
def wsSup (x y : M) : M :=
  wsImp (wsImp (posPart (wsImp (posPart x) (posPart y))) (negPart (wsNeg x)))
    (wsImp (negPart (wsImp (negPart y) (negPart x))) (negPart x))

theorem wsSup_def (x y : M) :
    wsSup x y = wsImp (wsImp (posPart (wsImp (posPart x) (posPart y))) (negPart (wsNeg x)))
      (wsImp (negPart (wsImp (negPart y) (negPart x))) (negPart x)) := rfl

/-- Induced partial order `x ≤ y ↔ x ∨ y = y`. -/
def wsLe (x y : M) : Prop := wsSup x y = y

theorem wsLe_def (x y : M) : wsLe x y ↔ wsSup x y = y := Iff.rfl

/-- An element `x` is *designated* (positive) if `x = c⁺` for some `c`. -/
def IsDesignated (x : M) : Prop := ∃ c : M, x = posPart c

theorem isDesignated_def (x : M) : IsDesignated x = ∃ c : M, x = posPart c := rfl

theorem isDesignated_iff (x : M) : IsDesignated x ↔ ∃ c : M, x = posPart c := Iff.rfl

@[simp] theorem isDesignated_posPart (x : M) : IsDesignated (posPart x) := ⟨x, rfl⟩

/-- Negation involution yields `x → ¬y = y → ¬x`. -/
theorem wsImp_wsNeg_comm (x y : M) : wsImp x (wsNeg y) = wsImp y (wsNeg x) := by
  rw [wsImp_contrapose x (wsNeg y), wsNeg_wsNeg]

/-- Negation involution yields `¬x → y = ¬y → x`. -/
theorem wsNeg_wsImp_comm (x y : M) : wsImp (wsNeg x) y = wsImp (wsNeg y) x := by
  rw [wsImp_contrapose (wsNeg x) y, wsNeg_wsNeg]

section Rules
variable (x y z : M)
/-- `(W*5)` expressed via `posPart` and `negPart`. -/
theorem wsImp_decomp :
    wsImp x y = wsImp (wsImp (posPart y) (negPart x)) (wsImp (posPart x) (negPart y)) :=
  wsImp_decomp' x y

/-- `(W*8)` expressed via `posPart`. -/
theorem posPart_wsImp_wsNeg : posPart (wsImp x (wsImp (wsNeg x) y)) =
    wsImp (posPart x) (wsImp (wsNeg (posPart x)) (posPart y)) := posPart_wsImp_wsNeg' x y

/-- `(W*9)` Commutativity of `wsSup`. -/
theorem wsSup_comm : wsSup x y = wsSup y x := wsSup_comm' x y

/-- `(W*10)` Associativity of `wsSup`. -/
theorem wsSup_assoc : wsSup x (wsSup y z) = wsSup (wsSup x y) z := wsSup_assoc' x y z

/-- `(W*11)` Right-distributivity of `wsImp` over `wsSup`. -/
theorem wsImp_wsSup : wsImp x (wsSup y z) = wsSup (wsImp x y) (wsImp x z) := wsImp_wsSup' x y z

@[simp, grind =] theorem wsNeg_wsImp_wsNeg : wsImp (wsNeg x) (wsNeg y) = wsImp y x :=
  (wsImp_contrapose y x).symm

/-- Self-implication is constant across elements: `x → x = y → y`. -/
theorem wsImp_self_eq : wsImp x x = wsImp y y := by
  calc wsImp x x = wsImp (wsImp y y) (wsImp x x) := (wsImp_self_wsImp (wsImp x x) y).symm
    _ = wsNeg (wsImp (wsImp x x) (wsImp y y)) := (wsNeg_wsImp _ _).symm
    _ = wsNeg (wsImp y y) := by rw [wsImp_self_wsImp]
    _ = wsImp y y := wsNeg_wsImp y y

@[simp, grind =] theorem wsImp_self : wsImp x x = wsZero := wsImp_self_eq x wsOne

@[simp, grind =] theorem wsZero_wsImp : wsImp wsZero x = x := wsImp_self_wsImp x wsOne

@[simp, grind =] theorem wsImp_wsZero : wsImp x wsZero = wsNeg x := by
  rw [← wsNeg_wsImp wsZero x, wsZero_wsImp]

@[simp, grind =] theorem wsNeg_wsZero : wsNeg (wsZero : M) = wsZero := wsNeg_wsImp wsOne wsOne

@[simp, grind =] theorem wsNeg_posPart : wsNeg (posPart x) = negPart (wsNeg x) := by
  calc wsNeg (posPart x) = wsImp wsOne (wsImp x wsOne) := wsNeg_wsImp _ _
    _ = wsImp (wsNeg (wsImp x wsOne)) (wsNeg wsOne) := wsImp_contrapose _ _
    _ = wsImp (wsImp wsOne x) (wsNeg wsOne) := by rw [wsNeg_wsImp]
    _ = negPart (wsNeg x) := by rw [wsImp_contrapose wsOne x]; rfl

@[simp, grind =] theorem wsNeg_negPart : wsNeg (negPart x) = posPart (wsNeg x) := by
  have h := wsNeg_posPart (wsNeg x); rw [wsNeg_wsNeg] at h
  exact (congrArg wsNeg h).symm.trans (by rw [wsNeg_wsNeg])

@[simp, grind =] theorem wsImp_wsNeg_one_one : wsImp (wsNeg (wsOne : M)) wsOne = wsOne := by
  have h := wsImp_wsOne_left (wsZero : M); rwa [wsImp_wsZero] at h

@[simp, grind =] theorem wsImp_one_wsNeg_one : wsImp (wsOne : M) (wsNeg wsOne) = wsNeg wsOne := by
  rw [← wsNeg_wsImp (wsNeg wsOne) wsOne, wsImp_wsNeg_one_one]

@[simp, grind =] theorem posPart_one : posPart (wsOne : M) = wsOne := by
  rw [posPart_def, wsImp_self, wsZero_wsImp]

@[simp, grind =] theorem posPart_zero : posPart (wsZero : M) = wsZero := by
  rw [posPart_def, wsZero_wsImp, wsImp_self]

@[simp, grind =] theorem negPart_zero : negPart (wsZero : M) = wsZero := by
  rw [negPart_def, wsZero_wsImp, wsImp_self]

@[simp, grind =] theorem negPart_neg_one : negPart (wsNeg (wsOne : M)) = wsNeg wsOne := by
  rw [negPart_def, wsImp_self, wsZero_wsImp]

@[simp, grind =] theorem posPart_neg_one : posPart (wsNeg (wsOne : M)) = wsZero := by
  rw [posPart_def, wsImp_wsNeg_one_one, wsImp_self]

@[simp, grind =] theorem negPart_one : negPart (wsOne : M) = wsZero := by
  have h := wsNeg_posPart (wsNeg (wsOne : M))
  rw [posPart_neg_one, wsNeg_wsZero, wsNeg_wsNeg] at h; exact h.symm

@[simp] theorem isDesignated_one : IsDesignated (wsOne : M) := ⟨wsOne, posPart_one.symm⟩

@[simp] theorem isDesignated_zero : IsDesignated (wsZero : M) := ⟨wsZero, posPart_zero.symm⟩

/-- Decomposition of any element into its positive and negative parts: `¬(x⁺) → x⁻ = x`. -/
theorem wsImp_wsNeg_posPart_negPart : wsImp (wsNeg (posPart x)) (negPart x) = x := by
  simpa [wsZero_wsImp, posPart_zero, negPart_zero, wsImp_wsZero] using
    (wsImp_decomp (wsZero : M) x).symm

@[simp, grind =] theorem wsSup_idem : wsSup x x = x := by
  rw [wsSup_def, wsImp_self, posPart_zero, wsZero_wsImp, wsImp_self, negPart_zero, wsZero_wsImp,
    ← wsNeg_posPart]
  exact wsImp_wsNeg_posPart_negPart x

@[simp] theorem wsLe_refl : wsLe x x := wsSup_idem x

/-- Left upper bound property for `wsSup`: `x ≤ x ∨ y`. -/
theorem wsLe_wsSup_left : wsLe x (wsSup x y) := by rw [wsLe_def, wsSup_assoc, wsSup_idem]

/-- Right upper bound property for `wsSup`: `y ≤ x ∨ y`. -/
theorem wsLe_wsSup_right : wsLe y (wsSup x y) := by rw [wsSup_comm x y]; exact wsLe_wsSup_left y x
end Rules

/-- Involution equivalence for negation: `¬x = y ↔ x = ¬y`. -/
theorem wsNeg_eq_iff {x y : M} : wsNeg x = y ↔ x = wsNeg y :=
  ⟨fun h ↦ by rw [← h, wsNeg_wsNeg], fun h ↦ by rw [h, wsNeg_wsNeg]⟩

/-- Antisymmetry of `wsLe`. -/
theorem wsLe_antisymm {x y : M} (hxy : wsLe x y) (hyx : wsLe y x) : x = y := by
  rw [wsLe_def] at hxy hyx; exact hyx.symm.trans ((wsSup_comm y x).trans hxy)

/-- Transitivity of `wsLe`. -/
theorem wsLe_trans {x y z : M} (hxy : wsLe x y) (hyz : wsLe y z) : wsLe x z := by
  rw [wsLe_def] at hxy hyz ⊢; rw [← hyz, wsSup_assoc, hxy, hyz]

/-- Least upper bound property for `wsSup`: `x ≤ z` and `y ≤ z` imply `x ∨ y ≤ z`. -/
theorem wsSup_le {x y z : M} (hxz : wsLe x z) (hyz : wsLe y z) : wsLe (wsSup x y) z := by
  rw [wsLe_def] at hxz hyz ⊢; rw [← wsSup_assoc, hyz, hxz]

/-- Monotonicity of `wsImp` in its second argument. -/
theorem wsLe_wsImp_right {x y z : M} (hyz : wsLe y z) : wsLe (wsImp x y) (wsImp x z) := by
  rw [wsLe_def] at hyz ⊢; rw [← wsImp_wsSup, hyz]
end Calculus
end WajsbergStarAlgebra

/-! ### Morphisms and Isomorphisms -/

section HomEquiv
open WajsbergStarAlgebra hiding posPart_def negPart_def

/-- Bundled homomorphism between Wajsberg* algebras preserving `wsImp`, `wsNeg`, and `wsOne`. -/
structure WajsbergStarHom (M₁ M₂ : Type*) [WajsbergStarAlgebra M₁]
    [WajsbergStarAlgebra M₂] where
  /-- Underlying function. -/
  toFun : M₁ → M₂
  /-- Preservation of `wsImp`. -/
  map_wsImp' (x y : M₁) : toFun (wsImp x y) = wsImp (toFun x) (toFun y)
  /-- Preservation of `wsNeg`. -/
  map_wsNeg' (x : M₁) : toFun (wsNeg x) = wsNeg (toFun x)
  /-- Preservation of `wsOne`. -/
  map_wsOne' : toFun wsOne = wsOne

namespace WajsbergStarHom
variable {M₁ M₂ M₃ M₄ : Type*} [WajsbergStarAlgebra M₁] [WajsbergStarAlgebra M₂]
  [WajsbergStarAlgebra M₃] [WajsbergStarAlgebra M₄]

/-- `FunLike` coercion for `WajsbergStarHom`. -/
instance instFunLike : FunLike (WajsbergStarHom M₁ M₂) M₁ M₂ where
  coe f := f.toFun
  coe_injective | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl => rfl

/-- Extensionality for Wajsberg* homomorphisms. -/
@[ext] theorem ext {f g : WajsbergStarHom M₁ M₂} (h : ∀ x : M₁, f x = g x) : f = g :=
  DFunLike.ext f g h

section MapLemmas
variable (f : WajsbergStarHom M₁ M₂) (x y : M₁)
@[simp, grind =] theorem map_wsImp : f (wsImp x y) = wsImp (f x) (f y) := f.map_wsImp' x y

@[simp, grind =] theorem map_wsNeg : f (wsNeg x) = wsNeg (f x) := f.map_wsNeg' x

@[simp, grind =] theorem map_wsOne : f wsOne = wsOne := f.map_wsOne'

@[simp, grind =] theorem map_wsZero : f wsZero = wsZero := by
  rw [wsZero_def, map_wsImp, map_wsOne, wsImp_self]

@[simp, grind =] theorem map_posPart : f (posPart x) = posPart (f x) := by
  simp only [WajsbergStarAlgebra.posPart_def, map_wsImp, map_wsOne]

@[simp, grind =] theorem map_negPart : f (negPart x) = negPart (f x) := by
  simp only [WajsbergStarAlgebra.negPart_def, map_wsImp, map_wsNeg, map_wsOne]

@[simp, grind =] theorem map_wsSup : f (wsSup x y) = wsSup (f x) (f y) := by
  simp only [wsSup_def, map_wsImp, map_posPart, map_negPart, map_wsNeg]
end MapLemmas

/-- Homomorphisms preserve the induced partial order `wsLe`. -/
theorem map_wsLe (f : WajsbergStarHom M₁ M₂) {x y : M₁} (h : wsLe x y) :
    wsLe (f x) (f y) := by rw [wsLe_def] at h ⊢; rw [← map_wsSup, h]

/-- Homomorphisms preserve designated elements. -/
theorem map_isDesignated (f : WajsbergStarHom M₁ M₂) {x : M₁} (h : IsDesignated x) :
    IsDesignated (f x) := by
  rcases h with ⟨c, rfl⟩; rw [map_posPart]; exact isDesignated_posPart _

/-- Identity Wajsberg* algebra homomorphism. -/
def id (M : Type*) [WajsbergStarAlgebra M] : WajsbergStarHom M M :=
  ⟨_root_.id, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩

@[simp, grind =] theorem id_apply (x : M₁) : id M₁ x = x := rfl

/-- Composition of Wajsberg* algebra homomorphisms. -/
def comp (g : WajsbergStarHom M₂ M₃) (f : WajsbergStarHom M₁ M₂) :
    WajsbergStarHom M₁ M₃ :=
  ⟨fun x ↦ g (f x), fun _ _ ↦ by rw [map_wsImp, map_wsImp],
    fun _ ↦ by rw [map_wsNeg, map_wsNeg], by rw [map_wsOne, map_wsOne]⟩
section CompLemmas
variable (g : WajsbergStarHom M₂ M₃) (f : WajsbergStarHom M₁ M₂)
@[simp, grind =] theorem comp_apply (x : M₁) : g.comp f x = g (f x) := rfl

@[simp, grind =] theorem comp_id : f.comp (id M₁) = f := ext fun _ ↦ rfl

@[simp, grind =] theorem id_comp : (id M₂).comp f = f := ext fun _ ↦ rfl
end CompLemmas
/-- Associativity of homomorphism composition. -/
theorem comp_assoc (h : WajsbergStarHom M₃ M₄) (g : WajsbergStarHom M₂ M₃)
    (f : WajsbergStarHom M₁ M₂) : (h.comp g).comp f = h.comp (g.comp f) := ext fun _ ↦ rfl
end WajsbergStarHom

/-- Bundled isomorphism between Wajsberg* algebras preserving `wsImp`, `wsNeg`, and `wsOne`. -/
structure WajsbergStarEquiv (M₁ M₂ : Type*) [WajsbergStarAlgebra M₁]
    [WajsbergStarAlgebra M₂] extends M₁ ≃ M₂ where
  /-- Preservation of `wsImp`. -/
  map_wsImp' (x y : M₁) : toFun (wsImp x y) = wsImp (toFun x) (toFun y)
  /-- Preservation of `wsNeg`. -/
  map_wsNeg' (x : M₁) : toFun (wsNeg x) = wsNeg (toFun x)
  /-- Preservation of `wsOne`. -/
  map_wsOne' : toFun wsOne = wsOne

namespace WajsbergStarEquiv
variable {M₁ M₂ M₃ : Type*} [WajsbergStarAlgebra M₁] [WajsbergStarAlgebra M₂]
  [WajsbergStarAlgebra M₃]

/-- `EquivLike` instance for `WajsbergStarEquiv`. -/
instance instEquivLike : EquivLike (WajsbergStarEquiv M₁ M₂) M₁ M₂ where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr 1; exact Equiv.ext (congrFun h₁)

/-- Extensionality for Wajsberg* isomorphisms. -/
@[ext] theorem ext {e₁ e₂ : WajsbergStarEquiv M₁ M₂}
    (h : ∀ x : M₁, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

/-- Underlying homomorphism of a `WajsbergStarEquiv`. -/
def toWajsbergStarHom (e : WajsbergStarEquiv M₁ M₂) : WajsbergStarHom M₁ M₂ :=
  ⟨e, e.map_wsImp', e.map_wsNeg', e.map_wsOne'⟩

section MapLemmas
variable (e : WajsbergStarEquiv M₁ M₂) (x y : M₁)
@[simp, grind =] theorem toWajsbergStarHom_apply : e.toWajsbergStarHom x = e x := rfl

@[simp, grind =] theorem map_wsImp : e (wsImp x y) = wsImp (e x) (e y) := e.map_wsImp' x y

@[simp, grind =] theorem map_wsNeg : e (wsNeg x) = wsNeg (e x) := e.map_wsNeg' x

@[simp, grind =] theorem map_wsOne : e wsOne = wsOne := e.map_wsOne'

@[simp, grind =] theorem map_wsZero : e wsZero = wsZero := e.toWajsbergStarHom.map_wsZero

@[simp, grind =] theorem map_posPart : e (posPart x) = posPart (e x) :=
  e.toWajsbergStarHom.map_posPart x

@[simp, grind =] theorem map_negPart : e (negPart x) = negPart (e x) :=
  e.toWajsbergStarHom.map_negPart x

@[simp, grind =] theorem map_wsSup : e (wsSup x y) = wsSup (e x) (e y) :=
  e.toWajsbergStarHom.map_wsSup x y
end MapLemmas

/-- Identity Wajsberg* algebra isomorphism. -/
def refl (M : Type*) [WajsbergStarAlgebra M] : WajsbergStarEquiv M M :=
  ⟨Equiv.refl M, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩

@[simp, grind =] theorem refl_apply (x : M₁) : refl M₁ x = x := rfl

/-- Inverse of a Wajsberg* algebra isomorphism. -/
def symm (e : WajsbergStarEquiv M₁ M₂) : WajsbergStarEquiv M₂ M₁ where
  toEquiv := e.toEquiv.symm
  map_wsImp' x y := e.toEquiv.injective (by
    change e.toFun (e.invFun (wsImp x y)) = e.toFun (wsImp (e.invFun x) (e.invFun y))
    rw [e.map_wsImp', e.right_inv, e.right_inv, e.right_inv])
  map_wsNeg' x := e.toEquiv.injective (by
    change e.toFun (e.invFun (wsNeg x)) = e.toFun (wsNeg (e.invFun x))
    rw [e.map_wsNeg', e.right_inv, e.right_inv])
  map_wsOne' := e.toEquiv.injective (by
    change e.toFun (e.invFun wsOne) = e.toFun wsOne; rw [e.map_wsOne', e.right_inv])

section SymmLemmas
variable (e : WajsbergStarEquiv M₁ M₂)
@[simp, grind =] theorem symm_apply_apply (x : M₁) : e.symm (e x) = x := e.left_inv x

@[simp, grind =] theorem apply_symm_apply (y : M₂) : e (e.symm y) = y := e.right_inv y

@[simp, grind =] theorem symm_symm : e.symm.symm = e := ext fun _ ↦ rfl

/-- Isomorphisms reflect and preserve `wsLe`. -/
theorem map_wsLe_iff (x y : M₁) : wsLe (e x) (e y) ↔ wsLe x y :=
  ⟨fun h ↦ by simpa [symm_apply_apply] using e.symm.toWajsbergStarHom.map_wsLe h,
    e.toWajsbergStarHom.map_wsLe⟩

/-- Isomorphisms reflect and preserve `IsDesignated`. -/
theorem map_isDesignated_iff (x : M₁) : IsDesignated (e x) ↔ IsDesignated x :=
  ⟨fun h ↦ by simpa [symm_apply_apply] using e.symm.toWajsbergStarHom.map_isDesignated h,
    e.toWajsbergStarHom.map_isDesignated⟩
end SymmLemmas

/-- Composition of Wajsberg* algebra isomorphisms. -/
def trans (e₁ : WajsbergStarEquiv M₁ M₂) (e₂ : WajsbergStarEquiv M₂ M₃) :
    WajsbergStarEquiv M₁ M₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_wsImp' x y := by
    change e₂ (e₁ (wsImp x y)) = wsImp (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [map_wsImp, map_wsImp]
  map_wsNeg' x := by
    change e₂ (e₁ (wsNeg x)) = wsNeg (e₂ (e₁ x)); rw [map_wsNeg, map_wsNeg]
  map_wsOne' := by change e₂ (e₁ wsOne) = wsOne; rw [map_wsOne, map_wsOne]

@[simp, grind =] theorem trans_apply (e₁ : WajsbergStarEquiv M₁ M₂)
    (e₂ : WajsbergStarEquiv M₂ M₃) (x : M₁) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl
end WajsbergStarEquiv
end HomEquiv

/-! ### Products, Dependent Products, and Universe Lifts -/

section AlgebraicConstructions
open WajsbergStarAlgebra

/-- Direct product `WajsbergStarAlgebra` instance on `M₁ × M₂`. -/
instance Prod.instWajsbergStarAlgebra {M₁ M₂ : Type*} [WajsbergStarAlgebra M₁]
    [WajsbergStarAlgebra M₂] : WajsbergStarAlgebra (M₁ × M₂) where
  wsImp x y := (wsImp x.1 y.1, wsImp x.2 y.2)
  wsNeg x := (wsNeg x.1, wsNeg x.2)
  wsOne := (wsOne, wsOne)
  wsImp_contrapose _ _ := Prod.ext (wsImp_contrapose _ _) (wsImp_contrapose _ _)
  wsImp_wsOne_swap _ _ _ := Prod.ext (wsImp_wsOne_swap _ _ _) (wsImp_wsOne_swap _ _ _)
  wsImp_wsOne_left _ := Prod.ext (wsImp_wsOne_left _) (wsImp_wsOne_left _)
  wsImp_self_wsImp _ _ := Prod.ext (wsImp_self_wsImp _ _) (wsImp_self_wsImp _ _)
  wsImp_decomp' _ _ := Prod.ext (wsImp_decomp' _ _) (wsImp_decomp' _ _)
  wsNeg_wsImp _ _ := Prod.ext (wsNeg_wsImp _ _) (wsNeg_wsImp _ _)
  wsNeg_wsNeg _ := Prod.ext (wsNeg_wsNeg _) (wsNeg_wsNeg _)
  posPart_wsImp_wsNeg' _ _ := Prod.ext (posPart_wsImp_wsNeg' _ _) (posPart_wsImp_wsNeg' _ _)
  wsSup_comm' _ _ := Prod.ext (wsSup_comm' _ _) (wsSup_comm' _ _)
  wsSup_assoc' _ _ _ := Prod.ext (wsSup_assoc' _ _ _) (wsSup_assoc' _ _ _)
  wsImp_wsSup' _ _ _ := Prod.ext (wsImp_wsSup' _ _ _) (wsImp_wsSup' _ _ _)

/-- Pointwise dependent product `WajsbergStarAlgebra` instance on `∀ i : ι, M i`. -/
instance Pi.instWajsbergStarAlgebra {ι : Type*} {M : ι → Type*}
    [∀ i, WajsbergStarAlgebra (M i)] : WajsbergStarAlgebra (∀ i, M i) where
  wsImp x y i := wsImp (x i) (y i)
  wsNeg x i := wsNeg (x i)
  wsOne _ := wsOne
  wsImp_contrapose _ _ := funext fun _ ↦ wsImp_contrapose _ _
  wsImp_wsOne_swap _ _ _ := funext fun _ ↦ wsImp_wsOne_swap _ _ _
  wsImp_wsOne_left _ := funext fun _ ↦ wsImp_wsOne_left _
  wsImp_self_wsImp _ _ := funext fun _ ↦ wsImp_self_wsImp _ _
  wsImp_decomp' _ _ := funext fun _ ↦ wsImp_decomp' _ _
  wsNeg_wsImp _ _ := funext fun _ ↦ wsNeg_wsImp _ _
  wsNeg_wsNeg _ := funext fun _ ↦ wsNeg_wsNeg _
  posPart_wsImp_wsNeg' _ _ := funext fun _ ↦ posPart_wsImp_wsNeg' _ _
  wsSup_comm' _ _ := funext fun _ ↦ wsSup_comm' _ _
  wsSup_assoc' _ _ _ := funext fun _ ↦ wsSup_assoc' _ _ _
  wsImp_wsSup' _ _ _ := funext fun _ ↦ wsImp_wsSup' _ _ _

/-- Universe-lifted `WajsbergStarAlgebra` instance on `ULift M`. -/
instance ULift.instWajsbergStarAlgebra {M : Type*} [WajsbergStarAlgebra M] :
    WajsbergStarAlgebra (ULift M) where
  wsImp x y := ULift.up (wsImp x.down y.down)
  wsNeg x := ULift.up (wsNeg x.down)
  wsOne := ULift.up wsOne
  wsImp_contrapose _ _ := congrArg ULift.up (wsImp_contrapose _ _)
  wsImp_wsOne_swap _ _ _ := congrArg ULift.up (wsImp_wsOne_swap _ _ _)
  wsImp_wsOne_left _ := congrArg ULift.up (wsImp_wsOne_left _)
  wsImp_self_wsImp _ _ := congrArg ULift.up (wsImp_self_wsImp _ _)
  wsImp_decomp' _ _ := congrArg ULift.up (wsImp_decomp' _ _)
  wsNeg_wsImp _ _ := congrArg ULift.up (wsNeg_wsImp _ _)
  wsNeg_wsNeg _ := congrArg ULift.up (wsNeg_wsNeg _)
  posPart_wsImp_wsNeg' _ _ := congrArg ULift.up (posPart_wsImp_wsNeg' _ _)
  wsSup_comm' _ _ := congrArg ULift.up (wsSup_comm' _ _)
  wsSup_assoc' _ _ _ := congrArg ULift.up (wsSup_assoc' _ _ _)
  wsImp_wsSup' _ _ _ := congrArg ULift.up (wsImp_wsSup' _ _ _)

namespace WajsbergStarAlgebra
section ProdSimp
variable {M₁ M₂ : Type*} [WajsbergStarAlgebra M₁] [WajsbergStarAlgebra M₂] (x y : M₁ × M₂)
@[simp, grind =] theorem prod_fst_wsImp : (wsImp x y).1 = wsImp x.1 y.1 := rfl

@[simp, grind =] theorem prod_snd_wsImp : (wsImp x y).2 = wsImp x.2 y.2 := rfl

@[simp, grind =] theorem prod_fst_wsNeg : (wsNeg x).1 = wsNeg x.1 := rfl

@[simp, grind =] theorem prod_snd_wsNeg : (wsNeg x).2 = wsNeg x.2 := rfl

@[simp, grind =] theorem prod_fst_wsOne : (wsOne : M₁ × M₂).1 = wsOne := rfl

@[simp, grind =] theorem prod_snd_wsOne : (wsOne : M₁ × M₂).2 = wsOne := rfl

@[simp, grind =] theorem prod_fst_wsZero : (wsZero : M₁ × M₂).1 = wsZero := rfl

@[simp, grind =] theorem prod_snd_wsZero : (wsZero : M₁ × M₂).2 = wsZero := rfl

@[simp, grind =] theorem prod_fst_posPart : (posPart x).1 = posPart x.1 := rfl

@[simp, grind =] theorem prod_snd_posPart : (posPart x).2 = posPart x.2 := rfl

@[simp, grind =] theorem prod_fst_negPart : (negPart x).1 = negPart x.1 := rfl

@[simp, grind =] theorem prod_snd_negPart : (negPart x).2 = negPart x.2 := rfl

@[simp, grind =] theorem prod_fst_wsSup : (wsSup x y).1 = wsSup x.1 y.1 := rfl

@[simp, grind =] theorem prod_snd_wsSup : (wsSup x y).2 = wsSup x.2 y.2 := rfl
end ProdSimp

section PiSimp
variable {ι : Type*} {F : ι → Type*} [∀ i, WajsbergStarAlgebra (F i)] (x y : ∀ i, F i) (i : ι)
@[simp, grind =] theorem pi_wsImp_apply : wsImp x y i = wsImp (x i) (y i) := rfl

@[simp, grind =] theorem pi_wsNeg_apply : wsNeg x i = wsNeg (x i) := rfl

@[simp] theorem pi_wsOne_apply : (wsOne : ∀ i, F i) i = wsOne := rfl

@[simp] theorem pi_wsZero_apply : (wsZero : ∀ i, F i) i = wsZero := rfl

@[simp, grind =] theorem pi_posPart_apply : posPart x i = posPart (x i) := rfl

@[simp, grind =] theorem pi_negPart_apply : negPart x i = negPart (x i) := rfl

@[simp, grind =] theorem pi_wsSup_apply : wsSup x y i = wsSup (x i) (y i) := rfl
end PiSimp

section ULiftSimp
variable {M : Type*} [WajsbergStarAlgebra M] (x y : ULift M)
@[simp, grind =] theorem ulift_down_wsImp : (wsImp x y).down = wsImp x.down y.down := rfl

@[simp, grind =] theorem ulift_down_wsNeg : (wsNeg x).down = wsNeg x.down := rfl

@[simp, grind =] theorem ulift_down_wsOne : (wsOne : ULift M).down = wsOne := rfl

@[simp, grind =] theorem ulift_down_wsZero : (wsZero : ULift M).down = wsZero := rfl

@[simp, grind =] theorem ulift_down_posPart : (posPart x).down = posPart x.down := rfl

@[simp, grind =] theorem ulift_down_negPart : (negPart x).down = negPart x.down := rfl

@[simp, grind =] theorem ulift_down_wsSup : (wsSup x y).down = wsSup x.down y.down := rfl

/-- Designation is preserved and reflected by `ULift.down`. -/
theorem ulift_isDesignated_iff : IsDesignated x ↔ IsDesignated x.down :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨c.down, congrArg ULift.down hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨ULift.up c, ULift.ext hc⟩⟩
end ULiftSimp
end WajsbergStarAlgebra

/-- Canonical universe-lifting homomorphism `M → ULift M`. -/
def WajsbergStarHom.uliftUp.{u, w} (M : Type u) [WajsbergStarAlgebra M] :
    WajsbergStarHom M (ULift.{w} M) := ⟨ULift.up, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩

@[simp, grind =] theorem WajsbergStarHom.uliftUp_apply.{u, w} {M : Type u}
    [WajsbergStarAlgebra M] (x : M) : WajsbergStarHom.uliftUp.{u, w} M x = ULift.up x := rfl
end AlgebraicConstructions

/-! ### Standard Real Model on `[-1, 1]` -/

section StandardRealModel

/-- Standard real Wajsberg* carrier `[-1, 1] ⊆ ℝ`. -/
abbrev StandardWajsbergStar : Type := Set.Icc (-1 : ℝ) 1

private abbrev U : Set ℝ := Set.Icc (-1 : ℝ) 1

private def rImp (x y : ℝ) : ℝ := max (-1) (min 1 (y - x))

private def rPos (x : ℝ) : ℝ := rImp (rImp x 1) 1

private def rNeg (x : ℝ) : ℝ := rImp (rImp x (-1)) (-1)

private def rSup (x y : ℝ) : ℝ :=
  rImp (rImp (rPos (rImp (rPos x) (rPos y))) (rNeg (-x)))
    (rImp (rNeg (rImp (rNeg y) (rNeg x))) (rNeg x))

private lemma rImp_mem (x y : ℝ) : rImp x y ∈ U :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma rImp_sub {x y : ℝ} (h1 : -1 ≤ y - x) (h2 : y - x ≤ 1) : rImp x y = y - x := by
  simp only [rImp, min_eq_right h2, max_eq_right h1]

private lemma rImp_one {x y : ℝ} (h : 1 ≤ y - x) : rImp x y = 1 := by
  simp only [rImp, min_eq_left h]; norm_num

private lemma rImp_neg_one {x y : ℝ} (h : y - x ≤ -1) : rImp x y = -1 := by
  simp only [rImp, min_eq_right (show y - x ≤ 1 by linarith), max_eq_left h]

private lemma rImp_zero_l {a : ℝ} (ha : a ∈ U) : rImp 0 a = a := by
  rw [rImp_sub (by linarith [ha.1]) (by linarith [ha.2]), sub_zero]

private lemma rImp_zero_r {a : ℝ} (ha : a ∈ U) : rImp a 0 = -a := by
  rw [rImp_sub (by linarith [ha.2]) (by linarith [ha.1]), zero_sub]

private lemma rImp_self (a : ℝ) : rImp a a = 0 := by
  rw [rImp_sub (by linarith) (by linarith), sub_self]

private lemma rImp_neg_eq (x y : ℝ) : -rImp x y = rImp y x := by
  simp only [rImp, max_def, min_def]; split_ifs <;> linarith

private lemma rPos_eq {x : ℝ} (hx : x ∈ U) : rPos x = max 0 x := by
  have ⟨h1, h2⟩ := hx; unfold rPos; simp only [rImp, max_def, min_def]; split_ifs <;> linarith

private lemma rNeg_eq {x : ℝ} (hx : x ∈ U) : rNeg x = min 0 x := by
  have ⟨h1, h2⟩ := hx; unfold rNeg; simp only [rImp, max_def, min_def]; split_ifs <;> linarith

private lemma rImp_swap {x y z : ℝ} (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U) :
    rImp (rImp x 1) (rImp (rImp y 1) z) = rImp (rImp y 1) (rImp (rImp x 1) z) := by
  have step (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      rImp a (rImp b z) = max (-1) (z - b - a) := by
    have hz2 := hz.2; simp only [rImp, max_def, min_def]; split_ifs <;> linarith
  have ha : 0 ≤ rImp x 1 := le_max_of_le_right (le_min (by norm_num) (by linarith [hx.2]))
  have hb : 0 ≤ rImp y 1 := le_max_of_le_right (le_min (by norm_num) (by linarith [hy.2]))
  rw [step _ _ ha hb, step _ _ hb ha]; congr 1; ring

private lemma rImp_decomp {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    rImp x y = rImp (rImp (rPos y) (rNeg x)) (rImp (rPos x) (rNeg y)) := by
  rw [rPos_eq hx, rPos_eq hy, rNeg_eq hx, rNeg_eq hy]
  rcases le_total x 0 with hx0 | hx0 <;> rcases le_total y 0 with hy0 | hy0
  · rw [max_eq_left hx0, max_eq_left hy0, min_eq_right hx0, min_eq_right hy0,
      rImp_zero_l hx, rImp_zero_l hy]
  · rw [max_eq_left hx0, max_eq_right hy0, min_eq_right hx0, min_eq_left hy0,
      rImp_self, rImp_zero_r (rImp_mem y x), rImp_neg_eq]
  · rw [max_eq_right hx0, max_eq_left hy0, min_eq_left hx0, min_eq_right hy0,
      rImp_self, rImp_zero_l (rImp_mem x y)]
  · rw [max_eq_right hx0, max_eq_right hy0, min_eq_left hx0, min_eq_left hy0,
      rImp_zero_r hy, rImp_zero_r hx]; simp only [rImp]; congr 2; ring

private lemma rImp_w8 {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    rPos (rImp x (rImp (-x) y)) = rImp (rPos x) (rImp (-rPos x) (rPos y)) := by
  rw [rPos_eq (rImp_mem _ _), rPos_eq hx, rPos_eq hy]; rcases le_total x 0 with hx0 | hx0
  · have hmy : max 0 y ∈ U := ⟨by linarith [le_max_left (0 : ℝ) y], max_le (by norm_num) hy.2⟩
    rw [max_eq_left hx0, neg_zero, rImp_zero_l hmy, rImp_zero_l hmy]
    rcases le_total (x + y) (-1) with hxy | hxy
    · rw [show rImp (-x) y = -1 from rImp_neg_one (by linarith),
        rImp_sub (by linarith [hx.1]) (by linarith [hx.1]),
        max_eq_left (by linarith [hx.1]), max_eq_left (by linarith [hx.1])]
    · have h1 : rImp (-x) y = y + x := by rw [rImp_sub (by linarith) (by linarith [hy.2])]; ring
      rw [h1, rImp_sub (by linarith [hy.1]) (by linarith [hy.2]), show y + x - x = y by ring]
  · rw [max_eq_right hx0]; rcases le_total y 0 with hy0 | hy0
    · have hnx : -x ∈ U := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have h1 : rImp (-x) y = y + x := by
        rw [rImp_sub (by linarith [hy.1]) (by linarith [hx.2])]; ring
      rw [max_eq_left hy0, rImp_zero_r hnx, neg_neg, rImp_self, h1,
        rImp_sub (by linarith [hy.1]) (by linarith [hy.2]), show y + x - x = y by ring,
        max_eq_left hy0]
    · rw [max_eq_right hy0]; refine max_eq_right ?_; rcases le_total (x + y) 1 with hxy | hxy
      · have h1 : rImp (-x) y = y + x := by rw [rImp_sub (by linarith) (by linarith)]; ring
        rw [h1, rImp_sub (by linarith [hy.1]) (by linarith [hy.2])]; linarith
      · rw [show rImp (-x) y = 1 from rImp_one (by linarith),
          rImp_sub (by linarith [hx.2]) (by linarith)]; linarith [hx.2]

private lemma rSup_eq {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) : rSup x y = max x y := by
  have hnx : -x ∈ U := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  unfold rSup; rw [rPos_eq hx, rPos_eq hy, rNeg_eq hx, rNeg_eq hy, rNeg_eq hnx]
  set px := max 0 x; set py := max 0 y; set nx := min 0 x; set ny := min 0 y
  have hpx : 0 ≤ px ∧ px ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) hx.2⟩
  have hpy : 0 ≤ py ∧ py ≤ 1 := ⟨le_max_left _ _, max_le (by norm_num) hy.2⟩
  have hnx' : -1 ≤ nx ∧ nx ≤ 0 := ⟨le_min (by norm_num) hx.1, min_le_left _ _⟩
  have hny' : -1 ≤ ny ∧ ny ≤ 0 := ⟨le_min (by norm_num) hy.1, min_le_left _ _⟩
  rw [rPos_eq (rImp_mem px py), rNeg_eq (rImp_mem ny nx),
    show rImp px py = py - px from rImp_sub (by linarith) (by linarith),
    show rImp ny nx = nx - ny from rImp_sub (by linarith) (by linarith)]
  have hmn : min 0 (-x) = -px := by simp only [px, min_def, max_def]; split_ifs <;> linarith
  have hA : -px - max 0 (py - px) = -max px py := by simp only [max_def]; split_ifs <;> linarith
  have hB : nx - min 0 (nx - ny) = max nx ny := by
    simp only [min_def, max_def]; split_ifs <;> linarith
  have hL : rImp (max 0 (py - px)) (-px) = -max px py := by
    have hge : 0 ≤ max px py := le_max_of_le_left hpx.1
    rw [rImp_sub (by rw [hA]; linarith [max_le hpx.2 hpy.2]) (by rw [hA]; linarith), hA]
  have hR : rImp (min 0 (nx - ny)) nx = max nx ny := by
    have hge : -1 ≤ max nx ny := le_max_of_le_left hnx'.1
    rw [rImp_sub (by rw [hB]; exact hge) (by rw [hB]; linarith [max_le hnx'.2 hny'.2]), hB]
  have hsum : max nx ny - -max px py = max x y := by
    simp only [nx, ny, px, py, max_def, min_def]; split_ifs <;> linarith
  rw [hmn, hL, hR, rImp_sub (by rw [hsum]; exact le_max_of_le_left hx.1)
    (by rw [hsum]; exact max_le hx.2 hy.2), hsum]

/-- Canonical `WajsbergStarAlgebra` instance on `Set.Icc (-1 : ℝ) 1` with
`wsImp x y = max (-1) (min 1 (y - x))`, `wsNeg x = -x`, and `wsOne = 1`. -/
instance StandardWajsbergStar.instWajsbergStarAlgebra :
    WajsbergStarAlgebra (Set.Icc (-1 : ℝ) 1) where
  wsImp x y := ⟨max (-1) (min 1 (y.val - x.val)),
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
  wsNeg x := ⟨-x.val, ⟨by linarith [x.property.2], by linarith [x.property.1]⟩⟩
  wsOne := ⟨1, ⟨by norm_num, le_rfl⟩⟩
  wsImp_contrapose x y := by
    refine Subtype.ext ?_; change rImp x.val y.val = rImp (-y.val) (-x.val)
    simp only [rImp]; congr 2; ring
  wsImp_wsOne_swap x y z := by exact Subtype.ext (rImp_swap x.property y.property z.property)
  wsImp_wsOne_left x := by
    refine Subtype.ext ?_; change rImp (rImp 1 x.val) 1 = 1
    exact rImp_one (by
      have : rImp 1 x.val ≤ 0 :=
        max_le (by norm_num) (min_le_of_right_le (by linarith [x.property.2]))
      linarith)
  wsImp_self_wsImp x y := by
    refine Subtype.ext ?_; change rImp (rImp y.val y.val) x.val =
      x.val; rw [rImp_self, rImp_zero_l x.property]
  wsImp_decomp' x y := by exact Subtype.ext (rImp_decomp x.property y.property)
  wsNeg_wsImp x y := by exact Subtype.ext (rImp_neg_eq x.val y.val)
  wsNeg_wsNeg x := by exact Subtype.ext (neg_neg x.val)
  posPart_wsImp_wsNeg' x y := by exact Subtype.ext (rImp_w8 x.property y.property)
  wsSup_comm' x y := by
    refine Subtype.ext ?_; change rSup x.val y.val = rSup y.val x.val
    rw [rSup_eq x.property y.property, rSup_eq y.property x.property, max_comm]
  wsSup_assoc' x y z := by
    refine Subtype.ext ?_; change rSup x.val (rSup y.val z.val) = rSup (rSup x.val y.val) z.val
    have hyz : max y.val z.val ∈ U :=
      ⟨le_max_of_le_left y.property.1, max_le y.property.2 z.property.2⟩
    have hxy : max x.val y.val ∈ U :=
      ⟨le_max_of_le_left x.property.1, max_le x.property.2 y.property.2⟩
    rw [rSup_eq y.property z.property, rSup_eq x.property hyz, rSup_eq x.property y.property,
      rSup_eq hxy z.property, max_assoc]
  wsImp_wsSup' x y z := by
    refine Subtype.ext ?_; change rImp x.val (rSup y.val z.val) =
      rSup (rImp x.val y.val) (rImp x.val z.val)
    rw [rSup_eq y.property z.property, rSup_eq (rImp_mem x.val y.val) (rImp_mem x.val z.val)]
    exact Monotone.map_max (f := rImp x.val) fun a b hab ↦
      max_le_max_left (-1) (min_le_min_left 1 (by linarith))

namespace StandardWajsbergStar
open WajsbergStarAlgebra hiding posPart_def negPart_def
variable (x y : Set.Icc (-1 : ℝ) 1)

@[simp, grind =] theorem val_wsImp : (wsImp x y).val = max (-1) (min 1 (y.val - x.val)) := rfl

@[simp, grind =] theorem val_wsNeg : (wsNeg x).val = -x.val := rfl

@[simp, grind =] theorem val_wsOne : (wsOne : Set.Icc (-1 : ℝ) 1).val = 1 := rfl

@[simp, grind =] theorem val_wsZero : (wsZero : Set.Icc (-1 : ℝ) 1).val = 0 := rImp_self 1

@[simp, grind =] theorem val_posPart : (posPart x).val = max 0 x.val := rPos_eq x.property

@[simp, grind =] theorem val_negPart : (negPart x).val = min 0 x.val := rNeg_eq x.property

@[simp, grind =] theorem val_wsSup : (wsSup x y).val = max x.val y.val :=
  rSup_eq x.property y.property

@[simp, grind =] theorem wsLe_iff_le : wsLe x y ↔ (x : ℝ) ≤ (y : ℝ) := by
  rw [wsLe_def, Subtype.ext_iff, val_wsSup, max_eq_right_iff]

/-- In `StandardWajsbergStar`, an element is designated iff its real value is non-negative. -/
@[simp, grind =] theorem isDesignated_iff_nonneg : IsDesignated x ↔ 0 ≤ (x : ℝ) :=
  ⟨fun ⟨c, hc⟩ ↦ hc ▸ (val_posPart c ▸ le_max_left 0 c.val),
    fun hx ↦ ⟨x, Subtype.ext (by rw [val_posPart, max_eq_right hx])⟩⟩

/-- Negative witness in `StandardWajsbergStar`: `¬1` (i.e. `-1`) is not designated. -/
theorem not_isDesignated_neg_one : ¬ IsDesignated (wsNeg (wsOne : Set.Icc (-1 : ℝ) 1)) := by
  rw [isDesignated_iff_nonneg, val_wsNeg, val_wsOne]; norm_num

/-- `StandardWajsbergStar` is nontrivial (`1 ≠ -1`). -/
theorem nontrivial : Nontrivial (Set.Icc (-1 : ℝ) 1) :=
  ⟨⟨wsOne, wsNeg wsOne, fun h ↦ by
    have hv := congrArg Subtype.val h; simp only [val_wsOne, val_wsNeg] at hv; norm_num at hv⟩⟩
end StandardWajsbergStar
end StandardRealModel

/-! ### Syntactic Terms and Semantic Consequence -/

section SyntacticTerms

/-- Propositional terms in the signature `(→, ¬, 1)` of Wajsberg* algebras over variables `V`. -/
inductive WajsbergStarTerm (V : Type*)
  /-- Propositional variable `v ∈ V`. -/
  | var : V → WajsbergStarTerm V
  /-- Constant `1`. -/
  | one : WajsbergStarTerm V
  /-- Unary negation `¬p`. -/
  | neg : WajsbergStarTerm V → WajsbergStarTerm V
  /-- Binary implication `p → q`. -/
  | imp : WajsbergStarTerm V → WajsbergStarTerm V → WajsbergStarTerm V
  deriving DecidableEq

namespace WajsbergStarTerm

section Defs
variable {V : Type*}
/-- Bottom constant term `⊥ := ¬1`. -/
def bot : WajsbergStarTerm V := .neg .one

theorem bot_def : (bot : WajsbergStarTerm V) = .neg .one := rfl

/-- Zero constant term `0 := 1 → 1`. -/
def zero : WajsbergStarTerm V := .imp .one .one

theorem zero_def : (zero : WajsbergStarTerm V) = .imp .one .one := rfl
section Ops
variable (p q : WajsbergStarTerm V)
/-- Syntactic positive part term `p⁺ := (p → 1) → 1`. -/
def posPart : WajsbergStarTerm V := (p.imp .one).imp .one

theorem posPart_def : posPart p = (p.imp .one).imp .one := rfl

/-- Syntactic negative part term `p⁻ := (p → ¬1) → ¬1`. -/
def negPart : WajsbergStarTerm V := (p.imp bot).imp bot

theorem negPart_def : negPart p = (p.imp bot).imp bot := rfl

/-- Syntactic join `(((p⁺ → q⁺)⁺) → (¬p)⁻) → ((q⁻ → p⁻)⁻ → p⁻)`. -/
def sup : WajsbergStarTerm V :=
  (((p.posPart.imp q.posPart).posPart).imp p.neg.negPart).imp
    (((q.negPart.imp p.negPart).negPart).imp p.negPart)

theorem sup_def : sup p q = (((p.posPart.imp q.posPart).posPart).imp p.neg.negPart).imp
    (((q.negPart.imp p.negPart).negPart).imp p.negPart) := rfl
end Ops
/-- Iterated syntactic negation `¬ⁿ p`. -/
def iterNeg : ℕ → WajsbergStarTerm V → WajsbergStarTerm V
  | 0, r => r
  | n + 1, r => .neg (iterNeg n r)

theorem iterNeg_def (n : ℕ) (p : WajsbergStarTerm V) :
    iterNeg n p = Nat.rec p (fun _ acc ↦ .neg acc) n := by
  induction n with | zero => rfl | succ _ ih => exact congrArg WajsbergStarTerm.neg ih

@[simp, grind =] theorem iterNeg_zero (p : WajsbergStarTerm V) : iterNeg 0 p = p := rfl

@[simp, grind =] theorem iterNeg_succ (n : ℕ) (p : WajsbergStarTerm V) :
    iterNeg (n + 1) p = .neg (iterNeg n p) := rfl

/-- Additivity of iterated negation: `¬^(m + n) p = ¬^m (¬^n p)`. -/
theorem iterNeg_add (m n : ℕ) (p : WajsbergStarTerm V) :
    iterNeg (m + n) p = iterNeg m (iterNeg n p) := by
  induction m with
  | zero => rw [Nat.zero_add, iterNeg_zero]
  | succ _ ih => rw [Nat.succ_add, iterNeg_succ, ih, iterNeg_succ]
end Defs

section EvalOps
variable {V α : Type*} (imp : α → α → α) (neg : α → α) (one : α) (v : V → α)
/-- Generic evaluation of a `WajsbergStarTerm V` using operations `(imp, neg, one)` on `α`. -/
def evalOps : WajsbergStarTerm V → α
  | .var x => v x | .one => one | .neg p => neg (evalOps p)
  | .imp p q => imp (evalOps p) (evalOps q)

@[simp, grind =] theorem evalOps_var (x : V) : evalOps imp neg one v (.var x) = v x := rfl

@[simp, grind =] theorem evalOps_one : evalOps imp neg one v .one = one := rfl

@[simp, grind =] theorem evalOps_neg (p : WajsbergStarTerm V) :
    evalOps imp neg one v (.neg p) = neg (evalOps imp neg one v p) := rfl

@[simp, grind =] theorem evalOps_imp (p q : WajsbergStarTerm V) :
    evalOps imp neg one v (.imp p q) =
      imp (evalOps imp neg one v p) (evalOps imp neg one v q) := rfl
end EvalOps

section Eval
open WajsbergStarAlgebra (wsImp wsNeg wsOne wsZero wsSup)
variable {V M : Type*} [WajsbergStarAlgebra M] (v : V → M)
/-- Evaluation of a `WajsbergStarTerm V` in a `WajsbergStarAlgebra M` under valuation `v`. -/
def eval (t : WajsbergStarTerm V) : M := evalOps wsImp wsNeg wsOne v t

theorem eval_def (t : WajsbergStarTerm V) : eval v t = evalOps wsImp wsNeg wsOne v t := rfl
section EvalSimp
variable (p q : WajsbergStarTerm V)
@[simp, grind =] theorem eval_var (x : V) : eval v (.var x) = v x := rfl

@[simp, grind =] theorem eval_one : eval v .one = wsOne := rfl

@[simp, grind =] theorem eval_neg : eval v (.neg p) = wsNeg (eval v p) := rfl

@[simp, grind =] theorem eval_imp : eval v (.imp p q) = wsImp (eval v p) (eval v q) := rfl

@[simp, grind =] theorem eval_bot : eval v (bot : WajsbergStarTerm V) = wsNeg wsOne := rfl

@[simp, grind =] theorem eval_zero : eval v (zero : WajsbergStarTerm V) = wsZero := rfl

@[simp, grind =] theorem eval_posPart : eval v p.posPart = WajsbergStarAlgebra.posPart (eval v p) :=
  rfl

@[simp, grind =] theorem eval_negPart : eval v p.negPart = WajsbergStarAlgebra.negPart (eval v p) :=
  rfl

@[simp, grind =] theorem eval_sup : eval v (p.sup q) = wsSup (eval v p) (eval v q) := rfl
end EvalSimp
/-- Evaluating two extra negations cancels by involution `(W*7)`. -/
theorem eval_iterNeg_add_two (n : ℕ) (p : WajsbergStarTerm V) :
    eval v (iterNeg (n + 2) p) = eval v (iterNeg n p) := by
  simp only [iterNeg_succ, eval_neg, WajsbergStarAlgebra.wsNeg_wsNeg]
end Eval

section BindMap
variable {V W U : Type*}
/-- Simultaneous substitution of terms `σ : V → WajsbergStarTerm W` into a term. -/
def bind (σ : V → WajsbergStarTerm W) : WajsbergStarTerm V → WajsbergStarTerm W
  | .var x => σ x | .one => .one | .neg p => .neg (bind σ p)
  | .imp p q => .imp (bind σ p) (bind σ q)
section BindSimp
variable (σ : V → WajsbergStarTerm W) (p q : WajsbergStarTerm V)
@[simp, grind =] theorem bind_var (x : V) : bind σ (.var x) = σ x := rfl

@[simp, grind =] theorem bind_one : bind σ .one = .one := rfl

@[simp, grind =] theorem bind_neg : bind σ (.neg p) = .neg (bind σ p) := rfl

@[simp, grind =] theorem bind_imp : bind σ (.imp p q) = .imp (bind σ p) (bind σ q) := rfl

@[simp, grind =] theorem bind_bot : bind σ bot = bot := rfl

@[simp, grind =] theorem bind_zero : bind σ zero = zero := rfl

@[simp, grind =] theorem bind_posPart : bind σ p.posPart = (bind σ p).posPart := rfl

@[simp, grind =] theorem bind_negPart : bind σ p.negPart = (bind σ p).negPart := rfl

@[simp, grind =] theorem bind_sup : bind σ (p.sup q) = (bind σ p).sup (bind σ q) := rfl
end BindSimp
@[simp, grind =] theorem bind_iterNeg (σ : V → WajsbergStarTerm W) (n : ℕ)
    (p : WajsbergStarTerm V) : bind σ (iterNeg n p) = iterNeg n (bind σ p) := by
  induction n with | zero => rfl | succ _ ih => simp [iterNeg_succ, ih]

@[simp, grind =] theorem bind_id (t : WajsbergStarTerm V) : bind .var t = t := by
  induction t with | var _ | one => rfl | neg _ ih => simp [ih] | imp _ _ h1 h2 => simp [h1, h2]

/-- Associativity of simultaneous substitution. -/
theorem bind_bind (τ : W → WajsbergStarTerm U) (σ : V → WajsbergStarTerm W)
    (t : WajsbergStarTerm V) : bind τ (bind σ t) = bind (fun x ↦ bind τ (σ x)) t := by
  induction t with | var _ | one => rfl | neg _ ih => simp [ih] | imp _ _ h1 h2 => simp [h1, h2]

/-- Variable renaming along `f : V → W`. -/
def map (f : V → W) (t : WajsbergStarTerm V) : WajsbergStarTerm W := bind (fun x ↦ .var (f x)) t

theorem map_def (f : V → W) (t : WajsbergStarTerm V) :
    map f t = bind (fun x ↦ .var (f x)) t := rfl
section MapSimp
variable (f : V → W) (p q : WajsbergStarTerm V)
@[simp, grind =] theorem map_var (x : V) : map f (.var x) = .var (f x) := rfl

@[simp, grind =] theorem map_one : map f .one = .one := rfl

@[simp, grind =] theorem map_neg : map f (.neg p) = .neg (map f p) := rfl

@[simp, grind =] theorem map_imp : map f (.imp p q) = .imp (map f p) (map f q) := rfl
end MapSimp
@[simp, grind =] theorem map_id (t : WajsbergStarTerm V) : map _root_.id t = t := bind_id t

/-- Functoriality of variable renaming. -/
theorem map_comp (g : W → U) (f : V → W) (t : WajsbergStarTerm V) :
    map (g ∘ f) t = map g (map f t) := by rw [map_def, map_def, map_def, bind_bind]; rfl
section EvalBindMap
variable {α : Type*} (imp : α → α → α) (neg : α → α) (one : α) (v : W → α)
@[simp, grind =] theorem evalOps_bind (σ : V → WajsbergStarTerm W) (t : WajsbergStarTerm V) :
    evalOps imp neg one v (bind σ t) =
      evalOps imp neg one (fun x ↦ evalOps imp neg one v (σ x)) t := by
  induction t with | var _ | one => rfl | neg _ ih => simp [ih] | imp _ _ h1 h2 => simp [h1, h2]

@[simp, grind =] theorem evalOps_map (f : V → W) (t : WajsbergStarTerm V) :
    evalOps imp neg one v (map f t) = evalOps imp neg one (v ∘ f) t :=
  evalOps_bind imp neg one v (fun x ↦ .var (f x)) t
end EvalBindMap
@[simp, grind =] theorem eval_bind {M : Type*} [WajsbergStarAlgebra M]
    (v : W → M) (σ : V → WajsbergStarTerm W) (t : WajsbergStarTerm V) :
    eval v (bind σ t) = eval (fun x ↦ eval v (σ x)) t := evalOps_bind _ _ _ v σ t

@[simp, grind =] theorem eval_map {M : Type*} [WajsbergStarAlgebra M]
    (v : W → M) (f : V → W) (t : WajsbergStarTerm V) :
    eval v (map f t) = eval (v ∘ f) t := evalOps_map _ _ _ v f t
end BindMap
end WajsbergStarTerm

/-- Wajsberg* homomorphisms commute with term evaluation. -/
theorem WajsbergStarHom.map_eval {V M₁ M₂ : Type*} [WajsbergStarAlgebra M₁]
    [WajsbergStarAlgebra M₂] (f : WajsbergStarHom M₁ M₂) (v : V → M₁)
    (t : WajsbergStarTerm V) :
    f (WajsbergStarTerm.eval v t) = WajsbergStarTerm.eval (fun x ↦ f (v x)) t := by
  induction t with
  | var _ => rfl | one => exact f.map_wsOne
  | neg _ ih => simp [ih] | imp _ _ h1 h2 => simp [h1, h2]

namespace WajsbergStarTerm
open WajsbergStarAlgebra (IsDesignated isDesignated_one isDesignated_zero isDesignated_posPart
  ulift_isDesignated_iff wsOne wsNeg)

/-- Semantic consequence `Γ ⊨_{𝕎*} φ` across all `WajsbergStarAlgebra` models `M : Type u`:
whenever every premise in `Γ` evaluates to a designated element (`c⁺`), so does `φ`. -/
def SemConsequence.{u, v} {V : Type v} (Γ : Set (WajsbergStarTerm V))
    (φ : WajsbergStarTerm V) : Prop :=
  ∀ (M : Type u) [WajsbergStarAlgebra M] (v : V → M),
    (∀ ψ ∈ Γ, IsDesignated (eval v ψ)) → IsDesignated (eval v φ)

theorem semConsequence_def.{u, v} {V : Type v} (Γ : Set (WajsbergStarTerm V))
    (φ : WajsbergStarTerm V) : SemConsequence.{u, v} Γ φ ↔
    ∀ (M : Type u) [WajsbergStarAlgebra M] (v : V → M),
      (∀ ψ ∈ Γ, IsDesignated (eval v ψ)) → IsDesignated (eval v φ) := Iff.rfl

namespace SemConsequence
section
universe u v w
variable {V : Type v} {Γ Δ : Set (WajsbergStarTerm V)} {φ : WajsbergStarTerm V}
/-- Monotonicity (weakening) of semantic consequence with respect to premises. -/
theorem mono (hsub : Γ ⊆ Δ) (h : SemConsequence.{u, v} Γ φ) : SemConsequence.{u, v} Δ φ :=
  fun M _ v hv ↦ h M v fun ψ hψ ↦ hv ψ (hsub hψ)

/-- Reflexivity: every member of `Γ` is a semantic consequence of `Γ`. -/
theorem of_mem (hφ : φ ∈ Γ) : SemConsequence.{u, v} Γ φ := fun _ _ _ hv ↦ hv φ hφ

/-- Transitivity (cut rule) of semantic consequence. -/
theorem cut (hΔ : ∀ ψ ∈ Δ, SemConsequence.{u, v} Γ ψ) (hφ : SemConsequence.{u, v} Δ φ) :
    SemConsequence.{u, v} Γ φ := fun M _ v hv ↦ hφ M v fun ψ hψ ↦ hΔ ψ hψ M v hv

/-- Structurality (substitution invariance) of semantic consequence. -/
theorem subst {W : Type w} (σ : V → WajsbergStarTerm W) (h : SemConsequence.{u, v} Γ φ) :
    SemConsequence.{u, w} ((bind σ) '' Γ) (bind σ φ) := by
  intro M _ v hv; rw [eval_bind]
  exact h M (fun x ↦ eval v (σ x)) fun ψ hψ ↦ by
    rw [← eval_bind]; exact hv (bind σ ψ) ⟨ψ, hψ, rfl⟩

/-- Downward universe transport of semantic consequence via `ULift`. -/
theorem down (h : SemConsequence.{max u w, v} Γ φ) : SemConsequence.{u, v} Γ φ := by
  intro M _ v hv; let f := WajsbergStarHom.uliftUp.{u, w} M
  have hu := h (ULift.{w} M) (fun x ↦ f (v x)) fun ψ hψ ↦ by
    rw [← f.map_eval v ψ, ulift_isDesignated_iff]; exact hv ψ hψ
  rw [← f.map_eval v φ, ulift_isDesignated_iff] at hu; exact hu

/-- Positive witness: `1` is semantically valid (`∅ ⊨_{𝕎*} 1`). -/
theorem empty_one : SemConsequence.{u, v} (∅ : Set (WajsbergStarTerm V)) .one :=
  fun _ _ _ _ ↦ isDesignated_one

/-- Positive witness: `0 = 1 → 1` is semantically valid (`∅ ⊨_{𝕎*} 0`). -/
theorem empty_zero : SemConsequence.{u, v} (∅ : Set (WajsbergStarTerm V)) .zero :=
  fun _ _ _ _ ↦ isDesignated_zero

/-- Positive witness: every syntactic positive part `p⁺` is semantically valid. -/
theorem empty_posPart (p : WajsbergStarTerm V) :
    SemConsequence.{u, v} (∅ : Set (WajsbergStarTerm V)) p.posPart :=
  fun _ _ v _ ↦ isDesignated_posPart (eval v p)

/-- Negative witness: `⊥ = ¬1` is not semantically valid in any universe `u`. -/
theorem not_empty_bot : ¬ SemConsequence.{u, v} (∅ : Set (WajsbergStarTerm V)) .bot := by
  intro h
  have h1 := h (ULift.{u} StandardWajsbergStar) (fun _ ↦ ULift.up wsOne)
    (fun _ hm ↦ False.elim hm)
  rw [eval_bot, ulift_isDesignated_iff] at h1
  exact StandardWajsbergStar.not_isDesignated_neg_one h1

/-- Negative witness: no propositional variable `x : V` is semantically valid in any universe. -/
theorem not_empty_var (x : V) :
    ¬ SemConsequence.{u, v} (∅ : Set (WajsbergStarTerm V)) (.var x) := by
  intro h
  have h1 := h (ULift.{u} StandardWajsbergStar) (fun _ ↦ ULift.up (wsNeg wsOne))
    (fun _ hm ↦ False.elim hm)
  rw [eval_var, ulift_isDesignated_iff] at h1
  exact StandardWajsbergStar.not_isDesignated_neg_one h1
end
end SemConsequence
end WajsbergStarTerm
end SyntacticTerms

/-! ### Nontrivial Witnesses -/

section Witnesses
open WajsbergStarAlgebra hiding posPart_def negPart_def

/-- Non-vacuity witness on `StandardWajsbergStar`: `1` is designated while `¬1` is not, witnessing
that `IsDesignated` is neither empty nor universal on a nontrivial `WajsbergStarAlgebra`. -/
theorem WajsbergStarAlgebra.exists_nontrivial :
    ∃ (M : Type) (_ : WajsbergStarAlgebra M) (_ : Nontrivial M) (x y : M),
      IsDesignated x ∧ ¬ IsDesignated y :=
  ⟨StandardWajsbergStar, inferInstance, StandardWajsbergStar.nontrivial, wsOne, wsNeg wsOne,
    isDesignated_one, StandardWajsbergStar.not_isDesignated_neg_one⟩

/-- Order non-vacuity witness on `StandardWajsbergStar`: `0 ≤ 1` holds while `1 ≤ 0` fails. -/
theorem WajsbergStarAlgebra.exists_nontrivial_wsLe :
    ∃ (M : Type) (_ : WajsbergStarAlgebra M) (_ : Nontrivial M) (x y : M),
      wsLe x y ∧ ¬ wsLe y x := by
  refine ⟨StandardWajsbergStar, inferInstance, StandardWajsbergStar.nontrivial,
    wsZero, wsOne, ?_, ?_⟩
  · rw [StandardWajsbergStar.wsLe_iff_le, StandardWajsbergStar.val_wsZero,
      StandardWajsbergStar.val_wsOne]; norm_num
  · rw [StandardWajsbergStar.wsLe_iff_le, StandardWajsbergStar.val_wsOne,
      StandardWajsbergStar.val_wsZero]; norm_num
end Witnesses

end WajsbergStarAlgebras
