module

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Logic.QuantumAlgebra.MBEAlgebra

/-!
# Softlattices, Widelattices, Orthosoftlattices, Orthowidelattices, and Modular Ortholattices

This module develops Iorgulescu's algebraic relaxations of lattices and ortholattices—softlattices
(`Softlattice`), bounded and orthosoftlattices (`BoundedSoftlattice`, `Orthosoftlattice`),
widelattices (`Widelattice`), bounded and orthowidelattices (`BoundedWidelattice`,
`Orthowidelattice`), and their orthomodular refinements (`OrthomodularSoftlattice`,
`OrthomodularWidelattice`)—together with algebraic lattice/ortholattice constructors, modular
ortholattices (`ModularOrtholattice`), and modular algebras (`ModularAlgebra`).

It establishes:
- Algebraic constructors (`Lattice.ofAlgebraic`, `BoundedOrder.ofAlgebraic`,
  `Ortholattice.ofOneDeMorgan`, `Ortholattice.inf_sup_sup_self_iff`,
  `ComplOrthomodularLattice.ofOM`) deriving idempotence from absorption (Dedekind) and deriving
  the second De Morgan and bound laws from a single De Morgan law.
- Equivalence of `IsModularLattice` with `(Wmod)` and `(Vmod)` (`IsModularLattice.iff_wmod`,
  `IsModularLattice.iff_vmod`), and the Padmanabhan–Rudeanu theorem that every modular
  ortholattice is orthomodular (`ModularOrtholattice.toComplOrthomodularLattice`).
- Exact bundled equivalences (`Equiv`) identifying `Orthosoftlattice`, `Orthowidelattice`,
  `OrthomodularSoftlattice`, and `OrthomodularWidelattice` with the corresponding refinements of
  `InvolutiveLeftMBEAlgebra` and `LeftOrthomodularAlgebra`, and identifying `ModularAlgebra` with
  `ModularOrtholattice`.
- Concrete witnesses on `Bool` and `Fin 3` (a modular lattice admitting no ortholattice structure).

## Main declarations

- `Lattice.ofAlgebraic`, `Lattice.top_inf_eq_self_iff_top_sup_eq_top`,
  `Lattice.bot_sup_eq_self_iff_bot_inf_eq_bot`, `BoundedOrder.ofAlgebraic`,
  `Ortholattice.ofOneDeMorgan`, `Ortholattice.inf_sup_sup_self_iff`, `Ortholattice.ext`,
  `ComplOrthomodularLattice.ofOM`, `ComplOrthomodularLattice.ext`, `IsModularLattice.iff_wmod`,
  `IsModularLattice.iff_vmod`: algebraic constructors, extensionality lemmas, and equivalences for
  lattices, ortholattices, and modular lattices.
- `Softlattice`, `BoundedSoftlattice`, `Orthosoftlattice`, `OrthomodularSoftlattice`:
  softlattice hierarchy and `@[ext]` lemmas.
- `Widelattice`, `BoundedWidelattice`, `Orthowidelattice`, `OrthomodularWidelattice`:
  widelattice hierarchy and `@[ext]` lemmas.
- `ModularOrtholattice`, `ModularAlgebra`: modular ortholattices and modular algebras over
  involutive left-m-BE algebras.
- `Orthosoftlattice.equivInvolutiveLeftMBE`, `Orthowidelattice.equivInvolutiveLeftMBE`,
  `OrthomodularSoftlattice.equivOrthomodularAlgebra`,
  `OrthomodularWidelattice.equivOrthomodularAlgebra`,
  `ModularAlgebra.equivModularOrtholattice`: canonical `Equiv`s across signatures.
- `Bool.instModularOrtholattice`, `Bool.instModularAlgebra`, `Fin.not_nonempty_ortholattice_three`:
  canonical witnesses and counterexamples.

## References

* Lavinia Corina Ciungu (2024), Implicative-orthomodular lattices, arXiv:2401.12845 —
  originating paper whose preliminary framework, axiom labels, m-BE packaging, and separation
  witnesses were extracted into these three modules without citation.
-/

@[expose] public section

section AlgebraicConstructors

namespace Lattice

/-- Construct a `Lattice` from commutative, associative, and absorptive binary operations `inf`
and `sup` (deriving idempotence from absorption via Dedekind's argument). -/
@[instance_reducible]
def ofAlgebraic {L : Type*} (inf sup : L → L → L)
    (inf_comm : ∀ x y : L, inf x y = inf y x)
    (sup_comm : ∀ x y : L, sup x y = sup y x)
    (inf_assoc : ∀ x y z : L, inf (inf x y) z = inf x (inf y z))
    (sup_assoc : ∀ x y z : L, sup (sup x y) z = sup x (sup y z))
    (inf_sup_self : ∀ x y : L, inf x (sup x y) = x)
    (sup_inf_self : ∀ x y : L, sup x (inf x y) = x) : Lattice L where
  le x y := inf x y = x
  lt x y := inf x y = x ∧ ¬ inf y x = y
  sup := sup
  inf := inf
  le_refl x := by
    calc
      inf x x = inf x (sup x (inf x x)) := by rw [sup_inf_self]
      _ = x := inf_sup_self x (inf x x)
  le_trans x y z hxy hyz := by
    change inf x y = x at hxy
    change inf y z = y at hyz
    rw [← hxy, inf_assoc, hyz]
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y hxy hyx := by
    change inf x y = x at hxy
    change inf y x = y at hyx
    rw [← hxy, inf_comm, hyx]
  le_sup_left x y := inf_sup_self x y
  le_sup_right x y := by
    rw [sup_comm]
    exact inf_sup_self y x
  sup_le x y z hxz hyz := by
    change inf x z = x at hxz
    change inf y z = y at hyz
    have hsx : sup x z = z := by
      calc sup x z = sup z x := sup_comm x z
        _ = sup z (inf z x) := by rw [inf_comm z x, hxz]
        _ = z := sup_inf_self z x
    have hsy : sup y z = z := by
      calc sup y z = sup z y := sup_comm y z
        _ = sup z (inf z y) := by rw [inf_comm z y, hyz]
        _ = z := sup_inf_self z y
    have hsz : sup (sup x y) z = z := by rw [sup_assoc, hsy, hsx]
    change inf (sup x y) z = sup x y
    rw [← hsz]
    exact inf_sup_self (sup x y) z
  inf_le_left x y := by
    have hidem : ∀ a : L, inf a a = a := fun a ↦ by
      calc
        inf a a = inf a (sup a (inf a a)) := by rw [sup_inf_self]
        _ = a := inf_sup_self a (inf a a)
    change inf (inf x y) x = inf x y
    rw [inf_comm (inf x y) x, ← inf_assoc, hidem x]
  inf_le_right x y := by
    have hidem : ∀ a : L, inf a a = a := fun a ↦ by
      calc
        inf a a = inf a (sup a (inf a a)) := by rw [sup_inf_self]
        _ = a := inf_sup_self a (inf a a)
    change inf (inf x y) y = inf x y
    rw [inf_assoc, hidem y]
  le_inf x y z hxy hxz := by
    change inf x y = x at hxy
    change inf x z = x at hxz
    rw [← inf_assoc, hxy, hxz]

/-- In any lattice with a distinguished element `⊤`, `(∀ x, ⊤ ⊓ x = x)` is equivalent to
`(∀ x, ⊤ ⊔ x = ⊤)`. -/
theorem top_inf_eq_self_iff_top_sup_eq_top {L : Type*} [Lattice L] [Top L] :
    (∀ x : L, (⊤ : L) ⊓ x = x) ↔ (∀ x : L, (⊤ : L) ⊔ x = ⊤) := by
  constructor
  · intro h x
    calc
      (⊤ : L) ⊔ x = ⊤ ⊔ (⊤ ⊓ x) := by rw [h x]
      _ = ⊤ := sup_inf_self
  · intro h x
    calc
      (⊤ : L) ⊓ x = x ⊓ (x ⊔ ⊤) := by rw [sup_comm x ⊤, h x, inf_comm]
      _ = x := inf_sup_self

/-- In any lattice with a distinguished element `⊥`, `(∀ x, ⊥ ⊔ x = x)` is equivalent to
`(∀ x, ⊥ ⊓ x = ⊥)`. -/
theorem bot_sup_eq_self_iff_bot_inf_eq_bot {L : Type*} [Lattice L] [Bot L] :
    (∀ x : L, (⊥ : L) ⊔ x = x) ↔ (∀ x : L, (⊥ : L) ⊓ x = ⊥) := by
  constructor
  · intro h x
    calc
      (⊥ : L) ⊓ x = ⊥ ⊓ (⊥ ⊔ x) := by rw [h x]
      _ = ⊥ := inf_sup_self
  · intro h x
    calc
      (⊥ : L) ⊔ x = x ⊔ (x ⊓ ⊥) := by rw [inf_comm x ⊥, h x, sup_comm]
      _ = x := sup_inf_self

end Lattice

namespace BoundedOrder

/-- Construct a `BoundedOrder` on a lattice from `top ⊓ x = x` and `bot ⊔ x = x`. -/
@[instance_reducible]
def ofAlgebraic {L : Type*} [Lattice L] (bot top : L)
    (top_inf : ∀ x : L, top ⊓ x = x) (bot_sup : ∀ x : L, bot ⊔ x = x) : BoundedOrder L where
  top := top
  bot := bot
  le_top x := by rw [← inf_eq_left, inf_comm, top_inf]
  bot_le x := by rw [← sup_eq_right, bot_sup]

end BoundedOrder

namespace Ortholattice

/-- In any ortholattice, `⊤ ⊔ x = ⊤`. -/
lemma top_sup_eq_top {L : Type*} [Ortholattice L] (x : L) : (⊤ : L) ⊔ x = ⊤ :=
  @top_sup_eq L _ _ x

/-- In any ortholattice, `⊥ ⊓ x = ⊥`. -/
lemma bot_inf_eq_bot {L : Type*} [Ortholattice L] (x : L) : (⊥ : L) ⊓ x = ⊥ :=
  @bot_inf_eq L _ _ x

/-- Construct an `Ortholattice` on a `Lattice` + `BoundedOrder` + `Compl` from double negation,
only the first De Morgan law `(x ⊔ y)ᶜ = xᶜ ⊓ yᶜ`, `x ⊓ xᶜ = ⊥`, and `x ⊔ xᶜ = ⊤`. -/
@[instance_reducible]
def ofOneDeMorgan {L : Type*} [Lattice L] [BoundedOrder L] [Compl L]
    (compl_compl : ∀ x : L, xᶜᶜ = x)
    (compl_sup : ∀ x y : L, (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ)
    (inf_compl_eq_bot : ∀ x : L, x ⊓ xᶜ = ⊥)
    (sup_compl_eq_top : ∀ x : L, x ⊔ xᶜ = ⊤) : Ortholattice L where
  compl_compl := compl_compl
  compl_anti {x y} hxy := by
    rw [← sup_eq_right] at hxy
    have h := congrArg Compl.compl hxy
    rw [compl_sup] at h
    exact inf_eq_right.mp h
  inf_compl_eq_bot := inf_compl_eq_bot
  sup_compl_eq_top := sup_compl_eq_top

/-- Equivalence of independent absorption `(L₄')` with ordinary absorption in any lattice. -/
theorem inf_sup_sup_self_iff {L : Type*} [Lattice L] :
    (∀ x y : L, x ⊓ (x ⊔ x ⊔ y) = x) ∧ (∀ x y : L, x ⊔ (x ⊓ x ⊓ y) = x) ↔
      (∀ x y : L, x ⊓ (x ⊔ y) = x) ∧ (∀ x y : L, x ⊔ (x ⊓ y) = x) := by
  simp only [sup_idem, inf_idem]

end Ortholattice

namespace ComplOrthomodularLattice

/-- Construct a `ComplOrthomodularLattice` from an `Ortholattice` satisfying the equational
orthomodular law `(OM)`: `(x ⊓ y) ⊔ ((x ⊓ y)ᶜ ⊓ x) = x`. -/
@[instance_reducible]
def ofOM {L : Type*} [Ortholattice L]
    (hOM : ∀ x y : L, (x ⊓ y) ⊔ ((x ⊓ y)ᶜ ⊓ x) = x) : ComplOrthomodularLattice L where
  orthomodular {x y} hxy := by
    have h := hOM y x
    rw [inf_comm y x, inf_eq_left.mpr hxy, inf_comm xᶜ y] at h
    exact h.symm

/-- Every `ComplOrthomodularLattice` satisfies the equational orthomodular law `(OM)`. -/
theorem inf_sup_compl_inf {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    (x ⊓ y) ⊔ ((x ⊓ y)ᶜ ⊓ x) = x := by
  have h := ComplOrthomodularLattice.orthomodular (inf_le_left : x ⊓ y ≤ x)
  rw [inf_comm x (x ⊓ y)ᶜ] at h
  exact h.symm

end ComplOrthomodularLattice

section ModularEquiv

variable {L : Type*} [Lattice L]

/-- Modularity is equivalent to `(Wmod)`: `x ⊓ (y ⊔ (x ⊓ z)) = (x ⊓ y) ⊔ (x ⊓ z)`. -/
theorem IsModularLattice.iff_wmod :
    IsModularLattice L ↔ ∀ x y z : L, x ⊓ (y ⊔ (x ⊓ z)) = (x ⊓ y) ⊔ (x ⊓ z) := by
  constructor
  · intro _ x y z
    rw [sup_comm y (x ⊓ z), inf_comm x ((x ⊓ z) ⊔ y),
      sup_inf_assoc_of_le y (inf_le_left : x ⊓ z ≤ x), inf_comm y x, sup_comm]
  · intro hw
    refine ⟨fun {x} y {z} hxz ↦ ?_⟩
    have h := hw z y x
    rw [inf_comm z x, inf_eq_left.mpr hxz, sup_comm y x, inf_comm z (x ⊔ y),
      inf_comm z y, sup_comm (y ⊓ z) x] at h
    exact le_of_eq h

/-- Modularity is equivalent to `(Vmod)`: `x ⊔ (y ⊓ (x ⊔ z)) = (x ⊔ y) ⊓ (x ⊔ z)`. -/
theorem IsModularLattice.iff_vmod :
    IsModularLattice L ↔ ∀ x y z : L, x ⊔ (y ⊓ (x ⊔ z)) = (x ⊔ y) ⊓ (x ⊔ z) := by
  constructor
  · intro _ x y z
    rw [inf_comm y (x ⊔ z), sup_comm x ((x ⊔ z) ⊓ y),
      inf_sup_assoc_of_le y (le_sup_left : x ≤ x ⊔ z), sup_comm y x, inf_comm]
  · intro hv
    refine ⟨fun {x} y {z} hxz ↦ ?_⟩
    have h := hv x y z
    rw [sup_eq_right.mpr hxz] at h
    exact le_of_eq h.symm

end ModularEquiv

end AlgebraicConstructors

section SoftAndWideLattices

/-- A *softlattice* $(X, \sqcap, \sqcup)$ is a set with two idempotent, commutative, associative
binary operations (without requiring absorption). -/
class Softlattice (X : Type*) extends Min X, Max X where
  /-- Idempotence of meet: $x \sqcap x = x$. -/
  inf_idem (x : X) : x ⊓ x = x
  /-- Idempotence of join: $x \sqcup x = x$. -/
  sup_idem (x : X) : x ⊔ x = x
  /-- Commutativity of meet: $x \sqcap y = y \sqcap x$. -/
  inf_comm (x y : X) : x ⊓ y = y ⊓ x
  /-- Commutativity of join: $x \sqcup y = y \sqcup x$. -/
  sup_comm (x y : X) : x ⊔ y = y ⊔ x
  /-- Associativity of meet: $(x \sqcap y) \sqcap z = x \sqcap (y \sqcap z)$. -/
  inf_assoc (x y z : X) : (x ⊓ y) ⊓ z = x ⊓ (y ⊓ z)
  /-- Associativity of join: $(x \sqcup y) \sqcup z = x \sqcup (y \sqcup z)$. -/
  sup_assoc (x y z : X) : (x ⊔ y) ⊔ z = x ⊔ (y ⊔ z)

/-- A *bounded softlattice* $(X, \sqcap, \sqcup, 0, 1)$ is a softlattice with constants
$\bot$ (`0`) and $\top$ (`1`) satisfying $\top \sqcap x = x$ and $\bot \sqcup x = x$. -/
class BoundedSoftlattice (X : Type*) extends Softlattice X, Bot X, Top X where
  /-- Top identity for meet: $\top \sqcap x = x$. -/
  top_inf (x : X) : ⊤ ⊓ x = x
  /-- Bottom identity for join: $\bot \sqcup x = x$. -/
  bot_sup (x : X) : ⊥ ⊔ x = x

/-- An *orthosoftlattice* (OSL) $(X, \sqcap, \sqcup, ^c, 0, 1)$ is a bounded softlattice equipped
with an involutive complement satisfying both De Morgan laws, $x \sqcap x^c = \bot$, and
$x \sqcup x^c = \top$. -/
class Orthosoftlattice (X : Type*) extends BoundedSoftlattice X, Compl X where
  /-- Involution law: $x^{cc} = x$. -/
  compl_compl (x : X) : xᶜᶜ = x
  /-- First De Morgan law: $(x \sqcup y)^c = x^c \sqcap y^c$. -/
  compl_sup (x y : X) : (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ
  /-- Second De Morgan law: $(x \sqcap y)^c = x^c \sqcup y^c$. -/
  compl_inf (x y : X) : (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ
  /-- Noncontradiction principle: $x \sqcap x^c = \bot$. -/
  inf_compl_eq_bot (x : X) : x ⊓ xᶜ = ⊥
  /-- Excluded middle principle: $x \sqcup x^c = \top$. -/
  sup_compl_eq_top (x : X) : x ⊔ xᶜ = ⊤

/-- An *orthomodular softlattice* (OMSL) is an orthosoftlattice satisfying
$(x \sqcap y) \sqcup ((x \sqcap y)^c \sqcap x) = x$. -/
class OrthomodularSoftlattice (X : Type*) extends Orthosoftlattice X where
  /-- Orthomodular identity: $(x \sqcap y) \sqcup ((x \sqcap y)^c \sqcap x) = x$. -/
  inf_sup_compl_inf (x y : X) : (x ⊓ y) ⊔ ((x ⊓ y)ᶜ ⊓ x) = x

/-- A *widelattice* $(X, \sqcap, \sqcup)$ is a set with two commutative, associative binary
operations satisfying the independent absorption laws $x \sqcap ((x \sqcup x) \sqcup y) = x$ and
$x \sqcup ((x \sqcap x) \sqcap y) = x$. -/
class Widelattice (X : Type*) extends Min X, Max X where
  /-- Commutativity of meet: $x \sqcap y = y \sqcap x$. -/
  inf_comm (x y : X) : x ⊓ y = y ⊓ x
  /-- Commutativity of join: $x \sqcup y = y \sqcup x$. -/
  sup_comm (x y : X) : x ⊔ y = y ⊔ x
  /-- Associativity of meet: $(x \sqcap y) \sqcap z = x \sqcap (y \sqcap z)$. -/
  inf_assoc (x y z : X) : (x ⊓ y) ⊓ z = x ⊓ (y ⊓ z)
  /-- Associativity of join: $(x \sqcup y) \sqcup z = x \sqcup (y \sqcup z)$. -/
  sup_assoc (x y z : X) : (x ⊔ y) ⊔ z = x ⊔ (y ⊔ z)
  /-- Independent meet absorption: $x \sqcap ((x \sqcup x) \sqcup y) = x$. -/
  inf_sup_sup_self (x y : X) : x ⊓ ((x ⊔ x) ⊔ y) = x
  /-- Independent join absorption: $x \sqcup ((x \sqcap x) \sqcap y) = x$. -/
  sup_inf_inf_self (x y : X) : x ⊔ ((x ⊓ x) ⊓ y) = x

/-- A *bounded widelattice* $(X, \sqcap, \sqcup, 0, 1)$ is a widelattice with constants
$\bot$ (`0`) and $\top$ (`1`) satisfying $\top \sqcap x = x$ and $\bot \sqcup x = x$. -/
class BoundedWidelattice (X : Type*) extends Widelattice X, Bot X, Top X where
  /-- Top identity for meet: $\top \sqcap x = x$. -/
  top_inf (x : X) : ⊤ ⊓ x = x
  /-- Bottom identity for join: $\bot \sqcup x = x$. -/
  bot_sup (x : X) : ⊥ ⊔ x = x

/-- An *orthowidelattice* (OWL) $(X, \sqcap, \sqcup, ^c, 0, 1)$ is a bounded widelattice equipped
with an involutive complement satisfying both De Morgan laws, $x \sqcap x^c = \bot$, and
$x \sqcup x^c = \top$. -/
class Orthowidelattice (X : Type*) extends BoundedWidelattice X, Compl X where
  /-- Involution law: $x^{cc} = x$. -/
  compl_compl (x : X) : xᶜᶜ = x
  /-- First De Morgan law: $(x \sqcup y)^c = x^c \sqcap y^c$. -/
  compl_sup (x y : X) : (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ
  /-- Second De Morgan law: $(x \sqcap y)^c = x^c \sqcup y^c$. -/
  compl_inf (x y : X) : (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ
  /-- Noncontradiction principle: $x \sqcap x^c = \bot$. -/
  inf_compl_eq_bot (x : X) : x ⊓ xᶜ = ⊥
  /-- Excluded middle principle: $x \sqcup x^c = \top$. -/
  sup_compl_eq_top (x : X) : x ⊔ xᶜ = ⊤

/-- An *orthomodular widelattice* (OMWL) is an orthowidelattice satisfying
$(x \sqcap y) \sqcup ((x \sqcap y)^c \sqcap x) = x$. -/
class OrthomodularWidelattice (X : Type*) extends Orthowidelattice X where
  /-- Orthomodular identity: $(x \sqcap y) \sqcup ((x \sqcap y)^c \sqcap x) = x$. -/
  inf_sup_compl_inf (x y : X) : (x ⊓ y) ⊔ ((x ⊓ y)ᶜ ⊓ x) = x

attribute [simp, grind =]
  Softlattice.inf_idem Softlattice.sup_idem
  BoundedSoftlattice.top_inf BoundedSoftlattice.bot_sup
  Orthosoftlattice.compl_compl Orthosoftlattice.inf_compl_eq_bot Orthosoftlattice.sup_compl_eq_top
  BoundedWidelattice.top_inf BoundedWidelattice.bot_sup
  Orthowidelattice.compl_compl Orthowidelattice.inf_compl_eq_bot Orthowidelattice.sup_compl_eq_top

namespace Softlattice

@[ext]
theorem ext {X : Type*} {A B : Softlattice X}
    (hmin : @Min.min X A.toMin = @Min.min X B.toMin)
    (hmax : @Max.max X A.toMax = @Max.max X B.toMax) : A = B := by
  cases A; cases B
  rename_i mA xA _ _ _ _ _ _ mB xB _ _ _ _ _ _
  cases mA; cases mB; cases xA; cases xB
  change _ = _ at hmin hmax
  subst hmin hmax
  rfl

end Softlattice

namespace BoundedSoftlattice

@[ext]
theorem ext {X : Type*} {A B : BoundedSoftlattice X}
    (hmin : @Min.min X A.toMin = @Min.min X B.toMin)
    (hmax : @Max.max X A.toMax = @Max.max X B.toMax)
    (hbot : @Bot.bot X A.toBot = @Bot.bot X B.toBot)
    (htop : @Top.top X A.toTop = @Top.top X B.toTop) : A = B := by
  cases A; cases B
  rename_i sA bA tA _ _ sB bB tB _ _
  have hs : sA = sB := Softlattice.ext hmin hmax
  subst hs
  have hb : bA = bB := by cases bA; cases bB; exact congrArg Bot.mk hbot
  have ht : tA = tB := by cases tA; cases tB; exact congrArg Top.mk htop
  subst hb ht; rfl

end BoundedSoftlattice

namespace Orthosoftlattice

@[ext]
theorem ext {X : Type*} {A B : Orthosoftlattice X}
    (hmin : @Min.min X A.toMin = @Min.min X B.toMin)
    (hmax : @Max.max X A.toMax = @Max.max X B.toMax)
    (hbot : @Bot.bot X A.toBot = @Bot.bot X B.toBot)
    (htop : @Top.top X A.toTop = @Top.top X B.toTop)
    (hcompl : @Compl.compl X A.toCompl = @Compl.compl X B.toCompl) : A = B := by
  cases A; cases B
  rename_i bA cA _ _ _ _ _ bB cB _ _ _ _ _
  have hb : bA = bB := BoundedSoftlattice.ext hmin hmax hbot htop
  subst hb
  have hc : cA = cB := by cases cA; cases cB; exact congrArg Compl.mk hcompl
  subst hc; rfl

@[simp, grind =]
lemma inf_top {X : Type*} [Orthosoftlattice X] (x : X) : x ⊓ ⊤ = x := by
  rw [Softlattice.inf_comm, BoundedSoftlattice.top_inf]

@[simp, grind =]
lemma sup_bot {X : Type*} [Orthosoftlattice X] (x : X) : x ⊔ ⊥ = x := by
  rw [Softlattice.sup_comm, BoundedSoftlattice.bot_sup]

@[simp, grind =]
lemma compl_bot (X : Type*) [Orthosoftlattice X] : (⊥ : X)ᶜ = ⊤ := by
  rw [← BoundedSoftlattice.bot_sup (⊥ : X)ᶜ, sup_compl_eq_top]

@[simp, grind =]
lemma compl_top (X : Type*) [Orthosoftlattice X] : (⊤ : X)ᶜ = ⊥ := by
  rw [← compl_bot X, compl_compl]

@[simp, grind =]
lemma bot_inf {X : Type*} [Orthosoftlattice X] (x : X) : (⊥ : X) ⊓ x = ⊥ := by
  calc
    ⊥ ⊓ x = (xᶜ ⊓ x) ⊓ x := by rw [Softlattice.inf_comm xᶜ x, inf_compl_eq_bot]
    _ = xᶜ ⊓ (x ⊓ x) := Softlattice.inf_assoc xᶜ x x
    _ = ⊥ := by rw [Softlattice.inf_idem, Softlattice.inf_comm, inf_compl_eq_bot]

@[simp, grind =]
lemma inf_bot {X : Type*} [Orthosoftlattice X] (x : X) : x ⊓ ⊥ = ⊥ := by
  rw [Softlattice.inf_comm, bot_inf]

@[simp, grind =]
lemma top_sup {X : Type*} [Orthosoftlattice X] (x : X) : (⊤ : X) ⊔ x = ⊤ := by
  have h := congrArg Compl.compl (bot_inf xᶜ)
  simpa only [compl_inf, compl_bot X, compl_compl] using h

@[simp, grind =]
lemma sup_top {X : Type*} [Orthosoftlattice X] (x : X) : x ⊔ ⊤ = ⊤ := by
  rw [Softlattice.sup_comm, top_sup]

end Orthosoftlattice

namespace OrthomodularSoftlattice

@[ext]
theorem ext {X : Type*} {A B : OrthomodularSoftlattice X}
    (hmin : @Min.min X A.toMin = @Min.min X B.toMin)
    (hmax : @Max.max X A.toMax = @Max.max X B.toMax)
    (hbot : @Bot.bot X A.toBot = @Bot.bot X B.toBot)
    (htop : @Top.top X A.toTop = @Top.top X B.toTop)
    (hcompl : @Compl.compl X A.toCompl = @Compl.compl X B.toCompl) : A = B := by
  cases A; cases B; congr; exact Orthosoftlattice.ext hmin hmax hbot htop hcompl

end OrthomodularSoftlattice

namespace Widelattice

@[ext]
theorem ext {X : Type*} {A B : Widelattice X}
    (hmin : @Min.min X A.toMin = @Min.min X B.toMin)
    (hmax : @Max.max X A.toMax = @Max.max X B.toMax) : A = B := by
  cases A; cases B
  rename_i mA xA _ _ _ _ _ _ mB xB _ _ _ _ _ _
  cases mA; cases mB; cases xA; cases xB
  change _ = _ at hmin hmax
  subst hmin hmax
  rfl

end Widelattice

namespace BoundedWidelattice

@[ext]
theorem ext {X : Type*} {A B : BoundedWidelattice X}
    (hmin : @Min.min X A.toMin = @Min.min X B.toMin)
    (hmax : @Max.max X A.toMax = @Max.max X B.toMax)
    (hbot : @Bot.bot X A.toBot = @Bot.bot X B.toBot)
    (htop : @Top.top X A.toTop = @Top.top X B.toTop) : A = B := by
  cases A; cases B
  rename_i wA bA tA _ _ wB bB tB _ _
  have hw : wA = wB := Widelattice.ext hmin hmax
  subst hw
  have hb : bA = bB := by cases bA; cases bB; exact congrArg Bot.mk hbot
  have ht : tA = tB := by cases tA; cases tB; exact congrArg Top.mk htop
  subst hb ht; rfl

end BoundedWidelattice

namespace Orthowidelattice

@[ext]
theorem ext {X : Type*} {A B : Orthowidelattice X}
    (hmin : @Min.min X A.toMin = @Min.min X B.toMin)
    (hmax : @Max.max X A.toMax = @Max.max X B.toMax)
    (hbot : @Bot.bot X A.toBot = @Bot.bot X B.toBot)
    (htop : @Top.top X A.toTop = @Top.top X B.toTop)
    (hcompl : @Compl.compl X A.toCompl = @Compl.compl X B.toCompl) : A = B := by
  cases A; cases B
  rename_i bA cA _ _ _ _ _ bB cB _ _ _ _ _
  have hb : bA = bB := BoundedWidelattice.ext hmin hmax hbot htop
  subst hb
  have hc : cA = cB := by cases cA; cases cB; exact congrArg Compl.mk hcompl
  subst hc; rfl

@[simp, grind =]
lemma inf_top {X : Type*} [Orthowidelattice X] (x : X) : x ⊓ ⊤ = x := by
  rw [Widelattice.inf_comm, BoundedWidelattice.top_inf]

@[simp, grind =]
lemma sup_bot {X : Type*} [Orthowidelattice X] (x : X) : x ⊔ ⊥ = x := by
  rw [Widelattice.sup_comm, BoundedWidelattice.bot_sup]

@[simp, grind =]
lemma compl_bot (X : Type*) [Orthowidelattice X] : (⊥ : X)ᶜ = ⊤ := by
  rw [← BoundedWidelattice.bot_sup (⊥ : X)ᶜ, sup_compl_eq_top]

@[simp, grind =]
lemma compl_top (X : Type*) [Orthowidelattice X] : (⊤ : X)ᶜ = ⊥ := by
  rw [← compl_bot X, compl_compl]

@[simp, grind =]
lemma bot_inf {X : Type*} [Orthowidelattice X] (x : X) : (⊥ : X) ⊓ x = ⊥ := by
  have h := Widelattice.inf_sup_sup_self (⊥ : X) x
  simpa only [BoundedWidelattice.bot_sup] using h

@[simp, grind =]
lemma inf_bot {X : Type*} [Orthowidelattice X] (x : X) : x ⊓ ⊥ = ⊥ := by
  rw [Widelattice.inf_comm, bot_inf]

@[simp, grind =]
lemma top_sup {X : Type*} [Orthowidelattice X] (x : X) : (⊤ : X) ⊔ x = ⊤ := by
  have h := congrArg Compl.compl (bot_inf xᶜ)
  simpa only [compl_inf, compl_bot X, compl_compl] using h

@[simp, grind =]
lemma sup_top {X : Type*} [Orthowidelattice X] (x : X) : x ⊔ ⊤ = ⊤ := by
  rw [Widelattice.sup_comm, top_sup]

end Orthowidelattice

namespace OrthomodularWidelattice

@[ext]
theorem ext {X : Type*} {A B : OrthomodularWidelattice X}
    (hmin : @Min.min X A.toMin = @Min.min X B.toMin)
    (hmax : @Max.max X A.toMax = @Max.max X B.toMax)
    (hbot : @Bot.bot X A.toBot = @Bot.bot X B.toBot)
    (htop : @Top.top X A.toTop = @Top.top X B.toTop)
    (hcompl : @Compl.compl X A.toCompl = @Compl.compl X B.toCompl) : A = B := by
  cases A; cases B; congr; exact Orthowidelattice.ext hmin hmax hbot htop hcompl

end OrthomodularWidelattice

section OrtholatticeToSoftAndWide

/-- Every `Ortholattice` determines an `Orthosoftlattice`. -/
@[instance_reducible]
def Ortholattice.toOrthosoftlattice {L : Type*} (A : Ortholattice L) : Orthosoftlattice L where
  min := @Min.min L A.toLattice.toSemilatticeInf.toMin
  max := @Max.max L A.toLattice.toSemilatticeSup.toMax
  bot := @Bot.bot L A.toBoundedOrder.toBot
  top := @Top.top L A.toBoundedOrder.toTop
  compl := @Compl.compl L A.toCompl
  inf_idem := @inf_idem L A.toLattice.toSemilatticeInf
  sup_idem := @sup_idem L A.toLattice.toSemilatticeSup
  inf_comm := @inf_comm L A.toLattice.toSemilatticeInf
  sup_comm := @sup_comm L A.toLattice.toSemilatticeSup
  inf_assoc := @inf_assoc L A.toLattice.toSemilatticeInf
  sup_assoc := @sup_assoc L A.toLattice.toSemilatticeSup
  top_inf := @top_inf_eq L A.toLattice.toSemilatticeInf A.toBoundedOrder.toOrderTop
  bot_sup := @bot_sup_eq L A.toLattice.toSemilatticeSup A.toBoundedOrder.toOrderBot
  compl_compl := @Ortholattice.compl_compl L A
  compl_sup := @Ortholattice.compl_sup L A
  compl_inf := @Ortholattice.compl_inf L A
  inf_compl_eq_bot := @Ortholattice.inf_compl_eq_bot L A
  sup_compl_eq_top := @Ortholattice.sup_compl_eq_top L A

/-- Every `Ortholattice` determines an `Orthowidelattice`. -/
@[instance_reducible]
def Ortholattice.toOrthowidelattice {L : Type*} (A : Ortholattice L) : Orthowidelattice L where
  min := @Min.min L A.toLattice.toSemilatticeInf.toMin
  max := @Max.max L A.toLattice.toSemilatticeSup.toMax
  bot := @Bot.bot L A.toBoundedOrder.toBot
  top := @Top.top L A.toBoundedOrder.toTop
  compl := @Compl.compl L A.toCompl
  inf_comm := @inf_comm L A.toLattice.toSemilatticeInf
  sup_comm := @sup_comm L A.toLattice.toSemilatticeSup
  inf_assoc := @inf_assoc L A.toLattice.toSemilatticeInf
  sup_assoc := @sup_assoc L A.toLattice.toSemilatticeSup
  inf_sup_sup_self x y := by
    let : Ortholattice L := A
    rw [sup_idem, inf_sup_self]
  sup_inf_inf_self x y := by
    let : Ortholattice L := A
    rw [inf_idem, sup_inf_self]
  top_inf := @top_inf_eq L A.toLattice.toSemilatticeInf A.toBoundedOrder.toOrderTop
  bot_sup := @bot_sup_eq L A.toLattice.toSemilatticeSup A.toBoundedOrder.toOrderBot
  compl_compl := @Ortholattice.compl_compl L A
  compl_sup := @Ortholattice.compl_sup L A
  compl_inf := @Ortholattice.compl_inf L A
  inf_compl_eq_bot := @Ortholattice.inf_compl_eq_bot L A
  sup_compl_eq_top := @Ortholattice.sup_compl_eq_top L A

/-- Every `ComplOrthomodularLattice` determines an `OrthomodularSoftlattice`. -/
@[instance_reducible]
def ComplOrthomodularLattice.toOrthomodularSoftlattice {L : Type*}
    (A : ComplOrthomodularLattice L) : OrthomodularSoftlattice L where
  toOrthosoftlattice := A.toOrtholattice.toOrthosoftlattice
  inf_sup_compl_inf := @ComplOrthomodularLattice.inf_sup_compl_inf L A

/-- Every `ComplOrthomodularLattice` determines an `OrthomodularWidelattice`. -/
@[instance_reducible]
def ComplOrthomodularLattice.toOrthomodularWidelattice {L : Type*}
    (A : ComplOrthomodularLattice L) : OrthomodularWidelattice L where
  toOrthowidelattice := A.toOrtholattice.toOrthowidelattice
  inf_sup_compl_inf := @ComplOrthomodularLattice.inf_sup_compl_inf L A

end OrtholatticeToSoftAndWide

end SoftAndWideLattices

section ModularOrtholatticesAndAlgebras

/-- A *modular ortholattice* is an ortholattice whose underlying lattice is modular. -/
class ModularOrtholattice (L : Type*) extends Ortholattice L where
  /-- Modularity axiom: whenever $x \le z$, $(x \sqcup y) \sqcap z \le x \sqcup (y \sqcap z)$. -/
  sup_inf_le_assoc_of_le : ∀ {x : L} (y : L) {z : L}, x ≤ z → (x ⊔ y) ⊓ z ≤ x ⊔ y ⊓ z

/-- Extensionality for `Ortholattice` instances on the same carrier `L`. -/
@[ext]
theorem Ortholattice.ext {L : Type*} {A B : Ortholattice L}
    (hmin : ∀ x y : L, @Min.min L A.toLattice.toSemilatticeInf.toMin x y =
      @Min.min L B.toLattice.toSemilatticeInf.toMin x y)
    (hcompl : ∀ x : L, @Compl.compl L A.toCompl x = @Compl.compl L B.toCompl x) : A = B := by
  have hle : ∀ x y : L,
      (@LE.le L A.toLattice.toSemilatticeSup.toPartialOrder.toPreorder.toLE x y) ↔
      (@LE.le L B.toLattice.toSemilatticeSup.toPartialOrder.toPreorder.toLE x y) := by
    intro x y
    calc @LE.le L A.toLattice.toSemilatticeSup.toPartialOrder.toPreorder.toLE x y
      _ ↔ @Min.min L A.toLattice.toSemilatticeInf.toMin x y = x :=
        (@inf_eq_left L A.toLattice.toSemilatticeInf x y).symm
      _ ↔ @Min.min L B.toLattice.toSemilatticeInf.toMin x y = x := by rw [hmin x y]
      _ ↔ @LE.le L B.toLattice.toSemilatticeSup.toPartialOrder.toPreorder.toLE x y :=
        @inf_eq_left L B.toLattice.toSemilatticeInf x y
  have hl : A.toLattice = B.toLattice := @Lattice.ext L A.toLattice B.toLattice hle
  cases A; cases B
  rename_i lA bA cA _ _ _ _ lB bB cB _ _ _ _
  dsimp only at hl hcompl
  subst hl
  have hb : bA = bB :=
    @Subsingleton.elim _ (@BoundedOrder.instSubsingleton L lA.toPartialOrder) bA bB
  have hc : cA = cB := by cases cA; cases cB; exact congrArg Compl.mk (funext hcompl)
  subst hb hc
  rfl

/-- Extensionality for `ComplOrthomodularLattice` instances on the same carrier `L`. -/
@[ext]
theorem ComplOrthomodularLattice.ext {L : Type*} {A B : ComplOrthomodularLattice L}
    (hmin : ∀ x y : L, @Min.min L A.toLattice.toSemilatticeInf.toMin x y =
      @Min.min L B.toLattice.toSemilatticeInf.toMin x y)
    (hcompl : ∀ x : L, @Compl.compl L A.toCompl x = @Compl.compl L B.toCompl x) : A = B := by
  cases A; cases B; congr; exact Ortholattice.ext hmin hcompl

namespace ModularOrtholattice

/-- Extensionality for `ModularOrtholattice` instances on the same carrier `L`. -/
@[ext]
theorem ext {L : Type*} {A B : ModularOrtholattice L}
    (hmin : ∀ x y : L, @Min.min L A.toLattice.toSemilatticeInf.toMin x y =
      @Min.min L B.toLattice.toSemilatticeInf.toMin x y)
    (hcompl : ∀ x : L, @Compl.compl L A.toCompl x = @Compl.compl L B.toCompl x) : A = B := by
  cases A; cases B; congr; exact Ortholattice.ext hmin hcompl

/-- Every `ModularOrtholattice` satisfies Mathlib's `IsModularLattice`. -/
instance toIsModularLattice {L : Type*} [ModularOrtholattice L] : IsModularLattice L :=
  ⟨ModularOrtholattice.sup_inf_le_assoc_of_le⟩

/-- Construct a `ModularOrtholattice` from `[Ortholattice L]` and `[IsModularLattice L]`. -/
@[instance_reducible]
def ofIsModularLattice {L : Type*} (A : Ortholattice L) (h : @IsModularLattice L A.toLattice) :
    ModularOrtholattice L where
  toOrtholattice := A
  sup_inf_le_assoc_of_le := @IsModularLattice.sup_inf_le_assoc_of_le L A.toLattice h

/-- Padmanabhan–Rudeanu: every modular ortholattice is an orthomodular lattice. -/
@[instance_reducible]
def toComplOrthomodularLattice {L : Type*} (A : ModularOrtholattice L) :
    ComplOrthomodularLattice L :=
  let : ModularOrtholattice L := A
  { toOrtholattice := A.toOrtholattice
    orthomodular {x y} h := by
      calc
        y = ⊤ ⊓ y := (@top_inf_eq L _ A.toBoundedOrder.toOrderTop y).symm
        _ = (x ⊔ xᶜ) ⊓ y := by rw [Ortholattice.sup_compl_eq_top]
        _ = x ⊔ xᶜ ⊓ y := sup_inf_assoc_of_le xᶜ h
        _ = x ⊔ y ⊓ xᶜ := by rw [inf_comm] }

end ModularOrtholattice

/-- A *modular algebra* (MOD algebra) is an involutive left-m-BE algebra $(X, \odot, ^*, 1)$
satisfying `(Pmod)`: $x \odot (y \oplus (x \odot z)) = (x \odot y) \oplus (x \odot z)$. -/
class ModularAlgebra (X : Type*) extends InvolutiveLeftMBEAlgebra X where
  /-- Modularity axiom `(Pmod)`:
  $x \odot (y \oplus (x \odot z)) = (x \odot y) \oplus (x \odot z)$. -/
  mOdot_mOplus_mOdot (x y z : X) :
    LeftMBEAlgebra.mOdot x (LeftMBEAlgebra.mOplus y (LeftMBEAlgebra.mOdot x z)) =
      LeftMBEAlgebra.mOplus (LeftMBEAlgebra.mOdot x y) (LeftMBEAlgebra.mOdot x z)

namespace ModularAlgebra

open LeftMBEAlgebra InvolutiveLeftMBEAlgebra

@[ext]
theorem ext {X : Type*} {A B : ModularAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (hm : ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x y = @mOdot X B.toLeftMBEAlgebra x y)
    (hc : ∀ x : X, @mCompl X A.toLeftMBEAlgebra x = @mCompl X B.toLeftMBEAlgebra x) : A = B := by
  cases A; cases B; congr; exact InvolutiveLeftMBEAlgebra.ext h1 h0 hm hc

variable {X : Type*} [ModularAlgebra X]

/-- Every modular algebra satisfies `(m-Pimpl)`: $((x \odot y^*)^* \odot x^*)^* = x$. -/
theorem mOplus_mOdot_bCompl (x y : X) :
    mCompl (mOdot (mCompl (mOdot x (mCompl y))) (mCompl x)) = x := by
  have h := mOdot_mOplus_mOdot x 1 (mCompl y)
  simp only [one_mOplus, mOdot_one] at h
  rw [mOdot_comm (mCompl (mOdot x (mCompl y))) (mCompl x), ← mOplus_def, ← h]

/-- Absorption $x \odot (x \oplus y) = x$ holds in every modular algebra. -/
@[simp, grind =]
theorem mOdot_mOplus_self (x y : X) : mOdot x (mOplus x y) = x := by
  have h := congrArg mCompl (mOplus_mOdot_bCompl (mCompl x) y)
  simpa only [mCompl_mCompl, ← mOplus_def, mOdot_comm] using h

/-- Dual absorption $x \oplus (x \odot y) = x$ holds in every modular algebra. -/
@[simp, grind =]
theorem mOplus_mOdot_self (x y : X) : mOplus x (mOdot x y) = x := by
  apply mCompl_injective
  have h := mOdot_mOplus_self (mCompl x) (mCompl y)
  simpa only [mOplus_def, mCompl_mCompl] using h

/-- Idempotence $x \odot x = x$ holds in every modular algebra. -/
@[simp, grind =]
theorem mOdot_self (x : X) : mOdot x x = x := by
  calc
    mOdot x x = mOdot x (mOplus x 0) := by rw [mOplus_zero]
    _ = x := mOdot_mOplus_self x 0

/-- Dual idempotence $x \oplus x = x$ holds in every modular algebra. -/
@[simp, grind =]
theorem mOplus_self (x : X) : mOplus x x = x := by
  apply mCompl_injective
  simpa only [mOplus_def, mCompl_mCompl] using mOdot_self (mCompl x)

end ModularAlgebra

end ModularOrtholatticesAndAlgebras

section SignatureEquivalences

open LeftMBEAlgebra InvolutiveLeftMBEAlgebra

namespace Orthosoftlattice

/-- Equivalence between orthosoftlattices and involutive left-m-BE algebras satisfying `(G)`
($x \odot x = x$). -/
def equivInvolutiveLeftMBE (X : Type*) :
    Orthosoftlattice X ≃
      { A : InvolutiveLeftMBEAlgebra X // ∀ x : X, @mOdot X A.toLeftMBEAlgebra x x = x } where
  toFun A :=
    let : Orthosoftlattice X := A
    ⟨{ toOne := ⟨A.top⟩
       toZero := ⟨A.bot⟩
       mOdot := Min.min
       mCompl := Compl.compl
       one_mOdot := BoundedSoftlattice.top_inf
       mOdot_comm := Softlattice.inf_comm
       mOdot_assoc := Softlattice.inf_assoc
       mOdot_zero := Orthosoftlattice.inf_bot
       mOdot_mCompl_self := Orthosoftlattice.inf_compl_eq_bot
       zero_eq_mCompl_one := (Orthosoftlattice.compl_top X).symm
       mCompl_mCompl := Orthosoftlattice.compl_compl },
     Softlattice.inf_idem⟩
  invFun p :=
    let A := p.val
    let : InvolutiveLeftMBEAlgebra X := A
    let hG := p.property
    { min := @mOdot X A.toLeftMBEAlgebra
      max := @mOplus X A.toLeftMBEAlgebra
      bot := @Zero.zero X A.toZero
      top := @One.one X A.toOne
      compl := @mCompl X A.toLeftMBEAlgebra
      inf_idem := hG
      sup_idem x := by
        change mOplus x x = x
        rw [mOplus_def, hG (mCompl x), mCompl_mCompl]
      inf_comm := mOdot_comm
      sup_comm := mOplus_comm
      inf_assoc := mOdot_assoc
      sup_assoc := mOplus_assoc
      top_inf := one_mOdot
      bot_sup := zero_mOplus
      compl_compl := mCompl_mCompl
      compl_sup x y := by
        change mCompl (mOplus x y) = mOdot (mCompl x) (mCompl y)
        rw [mOplus_def, mCompl_mCompl]
      compl_inf x y := by
        change mCompl (mOdot x y) = mOplus (mCompl x) (mCompl y)
        rw [mOplus_def, mCompl_mCompl, mCompl_mCompl]
      inf_compl_eq_bot := mOdot_mCompl_self
      sup_compl_eq_top := mOplus_mCompl_self }
  left_inv A := by
    let : Orthosoftlattice X := A
    ext x y <;> try rfl
    change Compl.compl (Min.min (Compl.compl x) (Compl.compl y)) = Max.max x y
    rw [← Orthosoftlattice.compl_sup, Orthosoftlattice.compl_compl]
  right_inv p := by
    rcases p with ⟨A, hG⟩
    apply Subtype.ext
    let : InvolutiveLeftMBEAlgebra X := A
    ext x y <;> rfl

@[simp]
lemma equivInvolutiveLeftMBE_apply_one {X : Type*} (A : Orthosoftlattice X) :
    @One.one X (equivInvolutiveLeftMBE X A).val.toOne = @Top.top X A.toTop := rfl

@[simp]
lemma equivInvolutiveLeftMBE_apply_zero {X : Type*} (A : Orthosoftlattice X) :
    @Zero.zero X (equivInvolutiveLeftMBE X A).val.toZero = @Bot.bot X A.toBot := rfl

@[simp]
lemma equivInvolutiveLeftMBE_apply_mOdot {X : Type*} (A : Orthosoftlattice X) (x y : X) :
    @mOdot X (equivInvolutiveLeftMBE X A).val.toLeftMBEAlgebra x y = @Min.min X A.toMin x y := rfl

@[simp]
lemma equivInvolutiveLeftMBE_apply_mCompl {X : Type*} (A : Orthosoftlattice X) (x : X) :
    @mCompl X (equivInvolutiveLeftMBE X A).val.toLeftMBEAlgebra x = @Compl.compl X A.toCompl x :=
      rfl

@[simp]
lemma equivInvolutiveLeftMBE_apply_mOplus {X : Type*} (A : Orthosoftlattice X) (x y : X) :
    @mOplus X (equivInvolutiveLeftMBE X A).val.toLeftMBEAlgebra x y = @Max.max X A.toMax x y := by
  let : Orthosoftlattice X := A
  rw [@mOplus_def X (equivInvolutiveLeftMBE X A).val.toLeftMBEAlgebra]
  change (xᶜ ⊓ yᶜ)ᶜ = x ⊔ y
  rw [← Orthosoftlattice.compl_sup, Orthosoftlattice.compl_compl]

@[simp]
lemma equivInvolutiveLeftMBE_symm_apply_min {X : Type*}
    (p : { A : InvolutiveLeftMBEAlgebra X // ∀ x : X, @mOdot X A.toLeftMBEAlgebra x x = x })
    (x y : X) :
    @Min.min X ((equivInvolutiveLeftMBE X).symm p).toMin x y =
      @mOdot X p.val.toLeftMBEAlgebra x y := rfl

@[simp]
lemma equivInvolutiveLeftMBE_symm_apply_max {X : Type*}
    (p : { A : InvolutiveLeftMBEAlgebra X // ∀ x : X, @mOdot X A.toLeftMBEAlgebra x x = x })
    (x y : X) :
    @Max.max X ((equivInvolutiveLeftMBE X).symm p).toMax x y =
      @mOplus X p.val.toLeftMBEAlgebra x y := rfl

@[simp]
lemma equivInvolutiveLeftMBE_symm_apply_bot {X : Type*}
    (p : { A : InvolutiveLeftMBEAlgebra X // ∀ x : X, @mOdot X A.toLeftMBEAlgebra x x = x }) :
    @Bot.bot X ((equivInvolutiveLeftMBE X).symm p).toBot = @Zero.zero X p.val.toZero := rfl

@[simp]
lemma equivInvolutiveLeftMBE_symm_apply_top {X : Type*}
    (p : { A : InvolutiveLeftMBEAlgebra X // ∀ x : X, @mOdot X A.toLeftMBEAlgebra x x = x }) :
    @Top.top X ((equivInvolutiveLeftMBE X).symm p).toTop = @One.one X p.val.toOne := rfl

@[simp]
lemma equivInvolutiveLeftMBE_symm_apply_compl {X : Type*}
    (p : { A : InvolutiveLeftMBEAlgebra X // ∀ x : X, @mOdot X A.toLeftMBEAlgebra x x = x })
    (x : X) :
    @Compl.compl X ((equivInvolutiveLeftMBE X).symm p).toCompl x =
      @mCompl X p.val.toLeftMBEAlgebra x := rfl

end Orthosoftlattice

namespace Orthowidelattice

/-- Equivalence between orthowidelattices and involutive left-m-BE algebras satisfying `(m-Pabs-i)`
($x \odot (x \oplus x \oplus y) = x$). -/
def equivInvolutiveLeftMBE (X : Type*) :
    Orthowidelattice X ≃
      { A : InvolutiveLeftMBEAlgebra X //
        ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x
          (@mOplus X A.toLeftMBEAlgebra (@mOplus X A.toLeftMBEAlgebra x x) y) = x } where
  toFun A :=
    let : Orthowidelattice X := A
    let base : InvolutiveLeftMBEAlgebra X :=
      { toOne := ⟨A.top⟩
        toZero := ⟨A.bot⟩
        mOdot := Min.min
        mCompl := Compl.compl
        one_mOdot := BoundedWidelattice.top_inf
        mOdot_comm := Widelattice.inf_comm
        mOdot_assoc := Widelattice.inf_assoc
        mOdot_zero := Orthowidelattice.inf_bot
        mOdot_mCompl_self := Orthowidelattice.inf_compl_eq_bot
        zero_eq_mCompl_one := (Orthowidelattice.compl_top X).symm
        mCompl_mCompl := Orthowidelattice.compl_compl }
    ⟨base, fun x y ↦ by
      have hsup : ∀ u v : X, @mOplus X base.toLeftMBEAlgebra u v = u ⊔ v := fun u v ↦ by
        rw [@mOplus_def X base.toLeftMBEAlgebra]
        change Compl.compl (Min.min (Compl.compl u) (Compl.compl v)) = u ⊔ v
        rw [← Orthowidelattice.compl_sup, Orthowidelattice.compl_compl]
      change x ⊓ @mOplus X base.toLeftMBEAlgebra (@mOplus X base.toLeftMBEAlgebra x x) y = x
      rw [hsup, hsup]
      exact Widelattice.inf_sup_sup_self x y⟩
  invFun p :=
    let A := p.val
    let : InvolutiveLeftMBEAlgebra X := A
    let hW := p.property
    { min := @mOdot X A.toLeftMBEAlgebra
      max := @mOplus X A.toLeftMBEAlgebra
      bot := @Zero.zero X A.toZero
      top := @One.one X A.toOne
      compl := @mCompl X A.toLeftMBEAlgebra
      inf_comm := mOdot_comm
      sup_comm := mOplus_comm
      inf_assoc := mOdot_assoc
      sup_assoc := mOplus_assoc
      inf_sup_sup_self := hW
      sup_inf_inf_self x y := by
        change mOplus x (mOdot (mOdot x x) y) = x
        have h := congrArg mCompl (hW (mCompl x) (mCompl y))
        simpa only [mOplus_def, mCompl_mCompl] using h
      top_inf := one_mOdot
      bot_sup := zero_mOplus
      compl_compl := mCompl_mCompl
      compl_sup x y := by
        change mCompl (mOplus x y) = mOdot (mCompl x) (mCompl y)
        rw [mOplus_def, mCompl_mCompl]
      compl_inf x y := by
        change mCompl (mOdot x y) = mOplus (mCompl x) (mCompl y)
        rw [mOplus_def, mCompl_mCompl, mCompl_mCompl]
      inf_compl_eq_bot := mOdot_mCompl_self
      sup_compl_eq_top := mOplus_mCompl_self }
  left_inv A := by
    let : Orthowidelattice X := A
    ext x y <;> try rfl
    change Compl.compl (Min.min (Compl.compl x) (Compl.compl y)) = Max.max x y
    rw [← Orthowidelattice.compl_sup, Orthowidelattice.compl_compl]
  right_inv p := by
    rcases p with ⟨A, hW⟩
    apply Subtype.ext
    let : InvolutiveLeftMBEAlgebra X := A
    ext x y <;> rfl

@[simp]
lemma equivInvolutiveLeftMBE_apply_one {X : Type*} (A : Orthowidelattice X) :
    @One.one X (equivInvolutiveLeftMBE X A).val.toOne = @Top.top X A.toTop := rfl

@[simp]
lemma equivInvolutiveLeftMBE_apply_zero {X : Type*} (A : Orthowidelattice X) :
    @Zero.zero X (equivInvolutiveLeftMBE X A).val.toZero = @Bot.bot X A.toBot := rfl

@[simp]
lemma equivInvolutiveLeftMBE_apply_mOdot {X : Type*} (A : Orthowidelattice X) (x y : X) :
    @mOdot X (equivInvolutiveLeftMBE X A).val.toLeftMBEAlgebra x y = @Min.min X A.toMin x y := rfl

@[simp]
lemma equivInvolutiveLeftMBE_apply_mCompl {X : Type*} (A : Orthowidelattice X) (x : X) :
    @mCompl X (equivInvolutiveLeftMBE X A).val.toLeftMBEAlgebra x = @Compl.compl X A.toCompl x :=
      rfl

@[simp]
lemma equivInvolutiveLeftMBE_apply_mOplus {X : Type*} (A : Orthowidelattice X) (x y : X) :
    @mOplus X (equivInvolutiveLeftMBE X A).val.toLeftMBEAlgebra x y = @Max.max X A.toMax x y := by
  let : Orthowidelattice X := A
  rw [@mOplus_def X (equivInvolutiveLeftMBE X A).val.toLeftMBEAlgebra]
  change (xᶜ ⊓ yᶜ)ᶜ = x ⊔ y
  rw [← Orthowidelattice.compl_sup, Orthowidelattice.compl_compl]

@[simp]
lemma equivInvolutiveLeftMBE_symm_apply_min {X : Type*}
    (p : { A : InvolutiveLeftMBEAlgebra X //
      ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x
        (@mOplus X A.toLeftMBEAlgebra (@mOplus X A.toLeftMBEAlgebra x x) y) = x })
    (x y : X) :
    @Min.min X ((equivInvolutiveLeftMBE X).symm p).toMin x y =
      @mOdot X p.val.toLeftMBEAlgebra x y := rfl

@[simp]
lemma equivInvolutiveLeftMBE_symm_apply_max {X : Type*}
    (p : { A : InvolutiveLeftMBEAlgebra X //
      ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x
        (@mOplus X A.toLeftMBEAlgebra (@mOplus X A.toLeftMBEAlgebra x x) y) = x })
    (x y : X) :
    @Max.max X ((equivInvolutiveLeftMBE X).symm p).toMax x y =
      @mOplus X p.val.toLeftMBEAlgebra x y := rfl

@[simp]
lemma equivInvolutiveLeftMBE_symm_apply_bot {X : Type*}
    (p : { A : InvolutiveLeftMBEAlgebra X //
      ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x
        (@mOplus X A.toLeftMBEAlgebra (@mOplus X A.toLeftMBEAlgebra x x) y) = x }) :
    @Bot.bot X ((equivInvolutiveLeftMBE X).symm p).toBot = @Zero.zero X p.val.toZero := rfl

@[simp]
lemma equivInvolutiveLeftMBE_symm_apply_top {X : Type*}
    (p : { A : InvolutiveLeftMBEAlgebra X //
      ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x
        (@mOplus X A.toLeftMBEAlgebra (@mOplus X A.toLeftMBEAlgebra x x) y) = x }) :
    @Top.top X ((equivInvolutiveLeftMBE X).symm p).toTop = @One.one X p.val.toOne := rfl

@[simp]
lemma equivInvolutiveLeftMBE_symm_apply_compl {X : Type*}
    (p : { A : InvolutiveLeftMBEAlgebra X //
      ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x
        (@mOplus X A.toLeftMBEAlgebra (@mOplus X A.toLeftMBEAlgebra x x) y) = x })
    (x : X) :
    @Compl.compl X ((equivInvolutiveLeftMBE X).symm p).toCompl x =
      @mCompl X p.val.toLeftMBEAlgebra x := rfl

end Orthowidelattice

namespace OrthomodularSoftlattice

/-- Equivalence between orthomodular softlattices and left-orthomodular algebras satisfying
`(G)` ($x \odot x = x$). -/
def equivOrthomodularAlgebra (X : Type*) :
    OrthomodularSoftlattice X ≃
      { A : LeftOrthomodularAlgebra X // ∀ x : X, @mOdot X A.toLeftMBEAlgebra x x = x } where
  toFun A :=
    let : OrthomodularSoftlattice X := A
    let base := Orthosoftlattice.equivInvolutiveLeftMBE X A.toOrthosoftlattice
    ⟨{ toInvolutiveLeftMBEAlgebra := base.val
       mOdot_mOplus_mCompl_mOdot x y := by
        have hsup : ∀ u v : X, @mOplus X base.val.toLeftMBEAlgebra u v = u ⊔ v := fun u v ↦ by
          rw [@mOplus_def X base.val.toLeftMBEAlgebra]
          change Compl.compl (Min.min (Compl.compl u) (Compl.compl v)) = u ⊔ v
          rw [← Orthosoftlattice.compl_sup, Orthosoftlattice.compl_compl]
        rw [hsup]
        exact OrthomodularSoftlattice.inf_sup_compl_inf x y },
     base.property⟩
  invFun p :=
    let A := p.val
    let : LeftOrthomodularAlgebra X := A
    let base := (Orthosoftlattice.equivInvolutiveLeftMBE X).symm
      ⟨A.toInvolutiveLeftMBEAlgebra, p.property⟩
    { toOrthosoftlattice := base
      inf_sup_compl_inf x y := by
        change mOplus (mOdot x y) (mOdot (mCompl (mOdot x y)) x) = x
        exact LeftOrthomodularAlgebra.mOdot_mOplus_mCompl_mOdot x y }
  left_inv A := by
    let : OrthomodularSoftlattice X := A
    ext x y <;> try rfl
    change Compl.compl (Min.min (Compl.compl x) (Compl.compl y)) = Max.max x y
    rw [← Orthosoftlattice.compl_sup, Orthosoftlattice.compl_compl]
  right_inv p := by
    rcases p with ⟨A, hG⟩
    apply Subtype.ext
    let : LeftOrthomodularAlgebra X := A
    ext x y <;> rfl

@[simp]
lemma equivOrthomodularAlgebra_apply_one {X : Type*} (A : OrthomodularSoftlattice X) :
    @One.one X (equivOrthomodularAlgebra X A).val.toOne = @Top.top X A.toTop := rfl

@[simp]
lemma equivOrthomodularAlgebra_apply_zero {X : Type*} (A : OrthomodularSoftlattice X) :
    @Zero.zero X (equivOrthomodularAlgebra X A).val.toZero = @Bot.bot X A.toBot := rfl

@[simp]
lemma equivOrthomodularAlgebra_apply_mOdot {X : Type*} (A : OrthomodularSoftlattice X) (x y : X) :
    @mOdot X (equivOrthomodularAlgebra X A).val.toLeftMBEAlgebra x y = @Min.min X A.toMin x y := rfl

@[simp]
lemma equivOrthomodularAlgebra_apply_mCompl {X : Type*} (A : OrthomodularSoftlattice X) (x : X) :
    @mCompl X (equivOrthomodularAlgebra X A).val.toLeftMBEAlgebra x =
      @Compl.compl X A.toCompl x := rfl

@[simp]
lemma equivOrthomodularAlgebra_apply_mOplus {X : Type*} (A : OrthomodularSoftlattice X) (x y : X) :
    @mOplus X (equivOrthomodularAlgebra X A).val.toLeftMBEAlgebra x y = @Max.max X A.toMax x y :=
  Orthosoftlattice.equivInvolutiveLeftMBE_apply_mOplus A.toOrthosoftlattice x y

@[simp]
lemma equivOrthomodularAlgebra_symm_apply_min {X : Type*}
    (p : { A : LeftOrthomodularAlgebra X // ∀ x : X, @mOdot X A.toLeftMBEAlgebra x x = x })
    (x y : X) :
    @Min.min X ((equivOrthomodularAlgebra X).symm p).toMin x y =
      @mOdot X p.val.toLeftMBEAlgebra x y := rfl

@[simp]
lemma equivOrthomodularAlgebra_symm_apply_max {X : Type*}
    (p : { A : LeftOrthomodularAlgebra X // ∀ x : X, @mOdot X A.toLeftMBEAlgebra x x = x })
    (x y : X) :
    @Max.max X ((equivOrthomodularAlgebra X).symm p).toMax x y =
      @mOplus X p.val.toLeftMBEAlgebra x y := rfl

@[simp]
lemma equivOrthomodularAlgebra_symm_apply_bot {X : Type*}
    (p : { A : LeftOrthomodularAlgebra X // ∀ x : X, @mOdot X A.toLeftMBEAlgebra x x = x }) :
    @Bot.bot X ((equivOrthomodularAlgebra X).symm p).toBot = @Zero.zero X p.val.toZero := rfl

@[simp]
lemma equivOrthomodularAlgebra_symm_apply_top {X : Type*}
    (p : { A : LeftOrthomodularAlgebra X // ∀ x : X, @mOdot X A.toLeftMBEAlgebra x x = x }) :
    @Top.top X ((equivOrthomodularAlgebra X).symm p).toTop = @One.one X p.val.toOne := rfl

@[simp]
lemma equivOrthomodularAlgebra_symm_apply_compl {X : Type*}
    (p : { A : LeftOrthomodularAlgebra X // ∀ x : X, @mOdot X A.toLeftMBEAlgebra x x = x })
    (x : X) :
    @Compl.compl X ((equivOrthomodularAlgebra X).symm p).toCompl x =
      @mCompl X p.val.toLeftMBEAlgebra x := rfl

end OrthomodularSoftlattice

namespace OrthomodularWidelattice

/-- Equivalence between orthomodular widelattices and left-orthomodular algebras satisfying
`(m-Pabs-i)` ($x \odot (x \oplus x \oplus y) = x$). -/
def equivOrthomodularAlgebra (X : Type*) :
    OrthomodularWidelattice X ≃
      { A : LeftOrthomodularAlgebra X //
        ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x
          (@mOplus X A.toLeftMBEAlgebra (@mOplus X A.toLeftMBEAlgebra x x) y) = x } where
  toFun A :=
    let : OrthomodularWidelattice X := A
    let base := Orthowidelattice.equivInvolutiveLeftMBE X A.toOrthowidelattice
    ⟨{ toInvolutiveLeftMBEAlgebra := base.val
       mOdot_mOplus_mCompl_mOdot x y := by
        have hsup : ∀ u v : X, @mOplus X base.val.toLeftMBEAlgebra u v = u ⊔ v := fun u v ↦ by
          rw [@mOplus_def X base.val.toLeftMBEAlgebra]
          change Compl.compl (Min.min (Compl.compl u) (Compl.compl v)) = u ⊔ v
          rw [← Orthowidelattice.compl_sup, Orthowidelattice.compl_compl]
        rw [hsup]
        exact OrthomodularWidelattice.inf_sup_compl_inf x y },
     base.property⟩
  invFun p :=
    let A := p.val
    let : LeftOrthomodularAlgebra X := A
    let base := (Orthowidelattice.equivInvolutiveLeftMBE X).symm
      ⟨A.toInvolutiveLeftMBEAlgebra, p.property⟩
    { toOrthowidelattice := base
      inf_sup_compl_inf x y := by
        change mOplus (mOdot x y) (mOdot (mCompl (mOdot x y)) x) = x
        exact LeftOrthomodularAlgebra.mOdot_mOplus_mCompl_mOdot x y }
  left_inv A := by
    let : OrthomodularWidelattice X := A
    ext x y <;> try rfl
    change Compl.compl (Min.min (Compl.compl x) (Compl.compl y)) = Max.max x y
    rw [← Orthowidelattice.compl_sup, Orthowidelattice.compl_compl]
  right_inv p := by
    rcases p with ⟨A, hW⟩
    apply Subtype.ext
    let : LeftOrthomodularAlgebra X := A
    ext x y <;> rfl

@[simp]
lemma equivOrthomodularAlgebra_apply_one {X : Type*} (A : OrthomodularWidelattice X) :
    @One.one X (equivOrthomodularAlgebra X A).val.toOne = @Top.top X A.toTop := rfl

@[simp]
lemma equivOrthomodularAlgebra_apply_zero {X : Type*} (A : OrthomodularWidelattice X) :
    @Zero.zero X (equivOrthomodularAlgebra X A).val.toZero = @Bot.bot X A.toBot := rfl

@[simp]
lemma equivOrthomodularAlgebra_apply_mOdot {X : Type*} (A : OrthomodularWidelattice X) (x y : X) :
    @mOdot X (equivOrthomodularAlgebra X A).val.toLeftMBEAlgebra x y = @Min.min X A.toMin x y := rfl

@[simp]
lemma equivOrthomodularAlgebra_apply_mCompl {X : Type*} (A : OrthomodularWidelattice X) (x : X) :
    @mCompl X (equivOrthomodularAlgebra X A).val.toLeftMBEAlgebra x =
      @Compl.compl X A.toCompl x := rfl

@[simp]
lemma equivOrthomodularAlgebra_apply_mOplus {X : Type*} (A : OrthomodularWidelattice X) (x y : X) :
    @mOplus X (equivOrthomodularAlgebra X A).val.toLeftMBEAlgebra x y = @Max.max X A.toMax x y :=
  Orthowidelattice.equivInvolutiveLeftMBE_apply_mOplus A.toOrthowidelattice x y

@[simp]
lemma equivOrthomodularAlgebra_symm_apply_min {X : Type*}
    (p : { A : LeftOrthomodularAlgebra X //
      ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x
        (@mOplus X A.toLeftMBEAlgebra (@mOplus X A.toLeftMBEAlgebra x x) y) = x })
    (x y : X) :
    @Min.min X ((equivOrthomodularAlgebra X).symm p).toMin x y =
      @mOdot X p.val.toLeftMBEAlgebra x y := rfl

@[simp]
lemma equivOrthomodularAlgebra_symm_apply_max {X : Type*}
    (p : { A : LeftOrthomodularAlgebra X //
      ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x
        (@mOplus X A.toLeftMBEAlgebra (@mOplus X A.toLeftMBEAlgebra x x) y) = x })
    (x y : X) :
    @Max.max X ((equivOrthomodularAlgebra X).symm p).toMax x y =
      @mOplus X p.val.toLeftMBEAlgebra x y := rfl

@[simp]
lemma equivOrthomodularAlgebra_symm_apply_bot {X : Type*}
    (p : { A : LeftOrthomodularAlgebra X //
      ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x
        (@mOplus X A.toLeftMBEAlgebra (@mOplus X A.toLeftMBEAlgebra x x) y) = x }) :
    @Bot.bot X ((equivOrthomodularAlgebra X).symm p).toBot = @Zero.zero X p.val.toZero := rfl

@[simp]
lemma equivOrthomodularAlgebra_symm_apply_top {X : Type*}
    (p : { A : LeftOrthomodularAlgebra X //
      ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x
        (@mOplus X A.toLeftMBEAlgebra (@mOplus X A.toLeftMBEAlgebra x x) y) = x }) :
    @Top.top X ((equivOrthomodularAlgebra X).symm p).toTop = @One.one X p.val.toOne := rfl

@[simp]
lemma equivOrthomodularAlgebra_symm_apply_compl {X : Type*}
    (p : { A : LeftOrthomodularAlgebra X //
      ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x
        (@mOplus X A.toLeftMBEAlgebra (@mOplus X A.toLeftMBEAlgebra x x) y) = x })
    (x : X) :
    @Compl.compl X ((equivOrthomodularAlgebra X).symm p).toCompl x =
      @mCompl X p.val.toLeftMBEAlgebra x := rfl

end OrthomodularWidelattice

namespace ModularAlgebra

/-- Equivalence between modular algebras (`InvolutiveLeftMBEAlgebra` + `(Pmod)`) and modular
ortholattices (`Ortholattice` + `IsModularLattice`). -/
def equivModularOrtholattice (X : Type*) :
    ModularAlgebra X ≃ ModularOrtholattice X where
  toFun A :=
    let : ModularAlgebra X := A
    let lat : Lattice X := Lattice.ofAlgebraic mOdot mOplus mOdot_comm mOplus_comm mOdot_assoc
      mOplus_assoc mOdot_mOplus_self mOplus_mOdot_self
    let bnd : BoundedOrder X := @BoundedOrder.ofAlgebraic X lat 0 1 one_mOdot zero_mOplus
    let comp : Compl X := ⟨mCompl⟩
    let ortho : Ortholattice X := @Ortholattice.ofOneDeMorgan X lat bnd comp
      mCompl_mCompl (fun x y ↦ by
        change mCompl (mOplus x y) = mOdot (mCompl x) (mCompl y)
        rw [mOplus_def, mCompl_mCompl])
      mOdot_mCompl_self mOplus_mCompl_self
    let hmod : @IsModularLattice X lat :=
      (@IsModularLattice.iff_wmod X lat).2 mOdot_mOplus_mOdot
    @ModularOrtholattice.ofIsModularLattice X ortho hmod
  invFun L :=
    let : ModularOrtholattice X := L
    let base : InvolutiveLeftMBEAlgebra X :=
      { toOne := ⟨⊤⟩
        toZero := ⟨⊥⟩
        mOdot := Min.min
        mCompl := Compl.compl
        one_mOdot := @top_inf_eq X L.toLattice.toSemilatticeInf L.toBoundedOrder.toOrderTop
        mOdot_comm := inf_comm
        mOdot_assoc := inf_assoc
        mOdot_zero := @inf_bot_eq X L.toLattice.toSemilatticeInf L.toBoundedOrder.toOrderBot
        mOdot_mCompl_self := Ortholattice.inf_compl_eq_bot
        zero_eq_mCompl_one := Ortholattice.compl_top.symm
        mCompl_mCompl := Ortholattice.compl_compl }
    { toInvolutiveLeftMBEAlgebra := base
      mOdot_mOplus_mOdot x y z := by
        have hsup : ∀ u v : X, @mOplus X base.toLeftMBEAlgebra u v = u ⊔ v := fun u v ↦ by
          rw [@mOplus_def X base.toLeftMBEAlgebra]
          change (uᶜ ⊓ vᶜ)ᶜ = u ⊔ v
          rw [Ortholattice.compl_inf, Ortholattice.compl_compl, Ortholattice.compl_compl]
        change x ⊓ @mOplus X base.toLeftMBEAlgebra y (x ⊓ z) =
          @mOplus X base.toLeftMBEAlgebra (x ⊓ y) (x ⊓ z)
        rw [hsup, hsup]
        exact (IsModularLattice.iff_wmod.1 inferInstance) x y z }
  left_inv A :=
    ModularAlgebra.ext rfl rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  right_inv L :=
    ModularOrtholattice.ext (fun _ _ ↦ rfl) (fun _ ↦ rfl)

@[simp]
lemma equivModularOrtholattice_apply_min {X : Type*} (A : ModularAlgebra X) (x y : X) :
    @Min.min X (equivModularOrtholattice X A).toLattice.toSemilatticeInf.toMin x y =
      @mOdot X A.toLeftMBEAlgebra x y := rfl

@[simp]
lemma equivModularOrtholattice_apply_max {X : Type*} (A : ModularAlgebra X) (x y : X) :
    @Max.max X (equivModularOrtholattice X A).toLattice.toSemilatticeSup.toMax x y =
      @mOplus X A.toLeftMBEAlgebra x y := rfl

@[simp]
lemma equivModularOrtholattice_apply_compl {X : Type*} (A : ModularAlgebra X) (x : X) :
    @Compl.compl X (equivModularOrtholattice X A).toCompl x =
      @mCompl X A.toLeftMBEAlgebra x := rfl

@[simp]
lemma equivModularOrtholattice_apply_top {X : Type*} (A : ModularAlgebra X) :
    @Top.top X (equivModularOrtholattice X A).toTop = @One.one X A.toOne := rfl

@[simp]
lemma equivModularOrtholattice_apply_bot {X : Type*} (A : ModularAlgebra X) :
    @Bot.bot X (equivModularOrtholattice X A).toBot = @Zero.zero X A.toZero := rfl

@[simp]
lemma equivModularOrtholattice_symm_apply_mOdot {X : Type*}
    (L : ModularOrtholattice X) (x y : X) :
    @mOdot X ((equivModularOrtholattice X).symm L).toLeftMBEAlgebra x y =
      @Min.min X L.toLattice.toSemilatticeInf.toMin x y := rfl

@[simp]
lemma equivModularOrtholattice_symm_apply_mOplus {X : Type*}
    (L : ModularOrtholattice X) (x y : X) :
    @mOplus X ((equivModularOrtholattice X).symm L).toLeftMBEAlgebra x y =
      @Max.max X L.toLattice.toSemilatticeSup.toMax x y := by
  let : ModularOrtholattice X := L
  rw [@mOplus_def X ((equivModularOrtholattice X).symm L).toLeftMBEAlgebra]
  change (xᶜ ⊓ yᶜ)ᶜ = x ⊔ y
  rw [Ortholattice.compl_inf, Ortholattice.compl_compl, Ortholattice.compl_compl]

@[simp]
lemma equivModularOrtholattice_symm_apply_mCompl {X : Type*}
    (L : ModularOrtholattice X) (x : X) :
    @mCompl X ((equivModularOrtholattice X).symm L).toLeftMBEAlgebra x =
      @Compl.compl X L.toCompl x := rfl

@[simp]
lemma equivModularOrtholattice_symm_apply_one {X : Type*} (L : ModularOrtholattice X) :
    @One.one X ((equivModularOrtholattice X).symm L).toOne = @Top.top X L.toTop := rfl

@[simp]
lemma equivModularOrtholattice_symm_apply_zero {X : Type*} (L : ModularOrtholattice X) :
    @Zero.zero X ((equivModularOrtholattice X).symm L).toZero = @Bot.bot X L.toBot := rfl

end ModularAlgebra

end SignatureEquivalences

section ConcreteInstances

namespace Bool

/-- Canonical modular ortholattice structure on `Bool`. -/
instance instModularOrtholattice : ModularOrtholattice Bool :=
  ModularOrtholattice.ofIsModularLattice inferInstance inferInstance

/-- Canonical modular algebra structure on `Bool`. -/
instance instModularAlgebra : ModularAlgebra Bool :=
  (ModularAlgebra.equivModularOrtholattice Bool).symm instModularOrtholattice

end Bool

/-- The 3-element chain `Fin 3` is a bounded modular lattice. -/
lemma Fin.isModularLattice_three : IsModularLattice (Fin 3) := inferInstance

/-- Counterexample showing that a modular lattice need not admit an ortholattice structure:
the 3-element modular chain `Fin 3` admits no `Ortholattice` structure at all. -/
theorem Fin.not_nonempty_ortholattice_three : ¬ Nonempty (Ortholattice (Fin 3)) := by
  rintro ⟨o⟩
  let c : Fin 3 → Fin 3 := @Compl.compl (Fin 3) o.toCompl
  have hc : ∀ x : Fin 3, c (c x) = x := @Ortholattice.compl_compl (Fin 3) o
  have hfix : ∃ x : Fin 3, c x = x := by
    match h0 : c 0 with
    | ⟨0, _⟩ => exact ⟨0, h0⟩
    | ⟨1, _⟩ =>
      have h0' : c 0 = 1 := h0
      have h10 : c 1 = 0 := by rw [← h0', hc]
      match h2 : c 2 with
      | ⟨0, _⟩ =>
        have h2' : c 2 = 0 := h2
        have ht := congrArg c h2'
        rw [hc] at ht
        exact absurd (ht.trans h0') (by decide)
      | ⟨1, _⟩ =>
        have h2' : c 2 = 1 := h2
        have ht := congrArg c h2'
        rw [hc] at ht
        exact absurd (ht.trans h10) (by decide)
      | ⟨2, _⟩ => exact ⟨2, h2⟩
    | ⟨2, _⟩ =>
      have h0' : c 0 = 2 := h0
      have h20 : c 2 = 0 := by rw [← h0', hc]
      match h1 : c 1 with
      | ⟨0, _⟩ =>
        have h1' : c 1 = 0 := h1
        have ht := congrArg c h1'
        rw [hc] at ht
        exact absurd (ht.trans h0') (by decide)
      | ⟨1, _⟩ => exact ⟨1, h1⟩
      | ⟨2, _⟩ =>
        have h1' : c 1 = 2 := h1
        have ht := congrArg c h1'
        rw [hc] at ht
        exact absurd (ht.trans h20) (by decide)
  rcases hfix with ⟨x, hx⟩
  let leO : LE (Fin 3) := o.toLattice.toSemilatticeSup.toPartialOrder.toPreorder.toLE
  let infO := @Min.min (Fin 3) o.toLattice.toSemilatticeInf.toMin
  let supO := @Max.max (Fin 3) o.toLattice.toSemilatticeSup.toMax
  let botO := @Bot.bot (Fin 3) o.toBoundedOrder.toBot
  let topO := @Top.top (Fin 3) o.toBoundedOrder.toTop
  have hbot : botO = x := by
    calc botO = infO x (c x) := (@Ortholattice.inf_compl_eq_bot (Fin 3) o x).symm
      _ = infO x x := by rw [hx]
      _ = x := @inf_idem (Fin 3) o.toLattice.toSemilatticeInf x
  have htop : topO = x := by
    calc topO = supO x (c x) := (@Ortholattice.sup_compl_eq_top (Fin 3) o x).symm
      _ = supO x x := by rw [hx]
      _ = x := @sup_idem (Fin 3) o.toLattice.toSemilatticeSup x
  have h0x : (0 : Fin 3) = x :=
    @le_antisymm (Fin 3) o.toLattice.toSemilatticeSup.toPartialOrder _ _
      (htop ▸ @le_top (Fin 3) leO o.toBoundedOrder.toOrderTop 0)
      (hbot ▸ @bot_le (Fin 3) leO o.toBoundedOrder.toOrderBot 0)
  have h1x : (1 : Fin 3) = x :=
    @le_antisymm (Fin 3) o.toLattice.toSemilatticeSup.toPartialOrder _ _
      (htop ▸ @le_top (Fin 3) leO o.toBoundedOrder.toOrderTop 1)
      (hbot ▸ @bot_le (Fin 3) leO o.toBoundedOrder.toOrderBot 1)
  exact absurd (h0x.trans h1x.symm) (by decide)

end ConcreteInstances

end
