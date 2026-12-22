module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Ortholattices, Orthomodular Lattices, Sasaki Operations, and Hilbert Subspaces

Experimental propositions of quantum-mechanical systems are modeled algebraically by closed linear
subspaces of a Hilbert space ordered by inclusion with orthogonal complementation as negation.
While general lattice distributivity fails as soon as two orthogonal pure states superpose, closed
subspaces satisfy Husimi's orthomodular law, restoring both Sasaki residuation and Foulis–Holland
distributivity across compatible observables.

This module develops ortholattices (`Ortholattice`), complementation-based orthomodular lattices
(`ComplOrthomodularLattice`), compatibility (`Ortholattice.Commutes`), Sasaki operations
(`Ortholattice.sasakiProj`, `Ortholattice.sasakiHook`), the equivalence between Husimi's
orthomodular law, Sasaki residuation, and compatibility symmetry (`Ortholattice.orthomodular_tfae`),
the six-element benzene ortholattice counterexample (`BenzeneO6`), Foulis–Holland distributivity
across compatible triples, and the orthomodular (generally non-distributive) lattice
`ClosedSubmodule 𝕜 E` of closed subspaces of a Hilbert space.

## Main declarations

- `Ortholattice`, `ComplOrthomodularLattice`: typeclasses of ortholattices and orthomodular
  lattices over `Compl`.
- `BooleanAlgebra.toOrtholattice`, `BooleanAlgebra.toComplOrthomodularLattice`: every Boolean
  algebra is an orthomodular lattice.
- `Ortholattice.Commutes`, `Ortholattice.sasakiProj`, `Ortholattice.sasakiHook`: compatibility,
  Sasaki projection, and Sasaki hook in an ortholattice.
- `Ortholattice.orthomodular_iff_sasaki_galois`, `Ortholattice.orthomodular_iff_commutes_symm`,
  `Ortholattice.sasaki_galois_iff_commutes_symm`, `Ortholattice.orthomodular_tfae`,
  `Ortholattice.gc_sasakiProj_sasakiHook`: characterizations of orthomodularity by Sasaki
  residuation and compatibility symmetry.
- `BenzeneO6`, `Ortholattice.not_orthomodular_benzeneO6`,
  `Ortholattice.not_sasaki_galois_benzeneO6`, `Ortholattice.not_commutes_symm_benzeneO6`: the
  six-element benzene ortholattice witnessing failure of orthomodularity.
- `Ortholattice.inf_sup_eq_of_commutes`, `Ortholattice.inf_sup_eq_of_commutes_left`,
  `Ortholattice.sup_inf_eq_of_commutes`, `Ortholattice.sup_inf_eq_of_commutes_left`: the four
  Foulis–Holland distributive laws.
- `ClosedSubmodule.instCompl`, `ClosedSubmodule.instOrthomodularLattice`,
  `ClosedSubmodule.toSubmodule_sup_inf_compl_of_le`,
  `ClosedSubmodule.exists_closedSubmodule_inf_sup_ne_of_orthonormal`,
  `ClosedSubmodule.not_distrib_closedSubmodule_euclideanFin2`: orthomodularity and
  non-distributivity of closed subspaces of Hilbert spaces.

## References

* Birkhoff & von Neumann (1936), The Logic of Quantum Mechanics, Ann. of Math. 37(4), 823-843 —
  missing classical reference for Hilbert-space closed-subspace quantum logic.
* Husimi (1937), Studies on the foundation of quantum mechanics I, Proc. Phys.-Math. Soc. Japan
  19, 766-789 — missing classical reference for the orthomodular law.
* Foulis (1962), A note on orthomodular lattices, Portugal. Math. 21, 65-72 / Holland (1963), A
  Radon-Nikodym theorem in dimension lattices, Trans. Amer. Math. Soc. 108, 66-87 — missing
  classical references for compatibility and Foulis-Holland distributivity.
* Kalmbach (1983), Orthomodular Lattices, Academic Press (and/or Beran 1985, Orthomodular
  Lattices: Algebraic Approach) — missing standard textbook reference for ortholattices, Sasaki
  operations, and the O_6 counterexample.
* Ivan Chajda, Davide Fazio, Helmut Länger, Antonio Ledda, Jan Paseka, *Implication in sharply
  paraorthomodular and relatively paraorthomodular posets*, arXiv:2301.09529 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

/-- An ortholattice is a bounded lattice equipped with an involutive, order-reversing
orthocomplementation `ᶜ` satisfying `x ⊓ xᶜ = ⊥` and `x ⊔ xᶜ = ⊤`. -/
class Ortholattice (L : Type*) extends Lattice L, BoundedOrder L, Compl L where
  /-- Orthocomplementation is involutive (`xᶜᶜ = x`). -/
  compl_compl (x : L) : xᶜᶜ = x
  /-- Orthocomplementation reverses the lattice order (`x ≤ y → yᶜ ≤ xᶜ`). -/
  compl_anti {x y : L} : x ≤ y → yᶜ ≤ xᶜ
  /-- Every element meets its orthocomplement in `⊥`. -/
  inf_compl_eq_bot (x : L) : x ⊓ xᶜ = ⊥
  /-- Every element joins its orthocomplement in `⊤`. -/
  sup_compl_eq_top (x : L) : x ⊔ xᶜ = ⊤

/-- A complementation-based orthomodular lattice is an ortholattice satisfying Husimi's orthomodular
law `x ≤ y → y = x ⊔ (y ⊓ xᶜ)`. -/
class ComplOrthomodularLattice (L : Type*) extends Ortholattice L where
  /-- Husimi's orthomodular law: `x ≤ y` implies `y = x ⊔ (y ⊓ xᶜ)`. -/
  orthomodular {x y : L} : x ≤ y → y = x ⊔ (y ⊓ xᶜ)

namespace BooleanAlgebra

/-- Every Boolean algebra is an ortholattice under Boolean complementation. -/
instance (priority := 100) toOrtholattice {L : Type*} [BooleanAlgebra L] :
    Ortholattice L where
  compl_compl := _root_.compl_compl
  compl_anti := compl_le_compl
  inf_compl_eq_bot _ := _root_.inf_compl_eq_bot
  sup_compl_eq_top _ := _root_.sup_compl_eq_top

/-- Every Boolean algebra is an orthomodular lattice by distributivity. -/
instance (priority := 100) toComplOrthomodularLattice
    {L : Type*} [BooleanAlgebra L] : ComplOrthomodularLattice L where
  __ := toOrtholattice
  orthomodular {_ _} h := by
    rw [sup_inf_left, _root_.sup_compl_eq_top, inf_top_eq, sup_eq_right.mpr h]

end BooleanAlgebra

namespace Ortholattice

section Basic

variable {L : Type*} [Ortholattice L]

attribute [simp] compl_compl inf_compl_eq_bot sup_compl_eq_top

/-- Left complement meet law `xᶜ ⊓ x = ⊥` in an ortholattice. -/
@[simp] theorem compl_inf_eq_bot (x : L) : xᶜ ⊓ x = ⊥ := by rw [inf_comm, inf_compl_eq_bot]

/-- Left complement join law `xᶜ ⊔ x = ⊤` in an ortholattice. -/
@[simp] theorem compl_sup_eq_top (x : L) : xᶜ ⊔ x = ⊤ := by rw [sup_comm, sup_compl_eq_top]

/-- Every element of an ortholattice is lattice-complemented by its orthocomplement. -/
theorem isCompl_compl (x : L) : IsCompl x xᶜ :=
  IsCompl.of_eq (inf_compl_eq_bot x) (sup_compl_eq_top x)

/-- Orthocomplementation on an ortholattice is involutive. -/
theorem compl_involutive : Function.Involutive (Compl.compl : L → L) := compl_compl

/-- Orthocomplementation on an ortholattice is injective. -/
theorem compl_injective : Function.Injective (Compl.compl : L → L) := compl_involutive.injective

/-- Orthocomplementation on an ortholattice is surjective. -/
theorem compl_surjective : Function.Surjective (Compl.compl : L → L) := compl_involutive.surjective

/-- Orthocomplementation is injective: `xᶜ = yᶜ ↔ x = y`. -/
@[simp] theorem compl_inj {x y : L} : xᶜ = yᶜ ↔ x = y := compl_injective.eq_iff

/-- The orthocomplement of `⊥` is `⊤`. -/
@[simp] theorem compl_bot : (⊥ : L)ᶜ = ⊤ :=
  eq_top_iff.mpr (by simpa only [compl_compl] using compl_anti (bot_le : (⊥ : L) ≤ ⊤ᶜ))

/-- The orthocomplement of `⊤` is `⊥`. -/
@[simp] theorem compl_top : (⊤ : L)ᶜ = ⊥ := by rw [← compl_bot, compl_compl]

/-- Characterization of `xᶜ = ⊤` as `x = ⊥`. -/
@[simp] theorem compl_eq_top {x : L} : xᶜ = ⊤ ↔ x = ⊥ := by rw [← compl_bot, compl_inj]

/-- Characterization of `xᶜ = ⊥` as `x = ⊤`. -/
@[simp] theorem compl_eq_bot {x : L} : xᶜ = ⊥ ↔ x = ⊤ := by rw [← compl_top, compl_inj]

/-- Order-reversing characterization of orthocomplementation: `xᶜ ≤ yᶜ ↔ y ≤ x`. -/
@[simp] theorem compl_le_compl_iff {x y : L} : xᶜ ≤ yᶜ ↔ y ≤ x :=
  ⟨fun h ↦ by simpa only [compl_compl] using compl_anti h, compl_anti⟩

/-- Galois symmetry of `≤` against orthocomplementation on the right. -/
theorem le_compl_iff_le_compl {x y : L} : x ≤ yᶜ ↔ y ≤ xᶜ := by
  rw [← compl_le_compl_iff, compl_compl]

/-- Galois symmetry of `≤` against orthocomplementation on the left. -/
theorem compl_le_iff_compl_le {x y : L} : xᶜ ≤ y ↔ yᶜ ≤ x := by
  rw [← compl_le_compl_iff, compl_compl]

/-- De Morgan's law for binary joins in an ortholattice: `(x ⊔ y)ᶜ = xᶜ ⊓ yᶜ`. -/
@[simp] theorem compl_sup (x y : L) : (x ⊔ y)ᶜ = xᶜ ⊓ yᶜ := by
  refine le_antisymm (le_inf (compl_anti le_sup_left) (compl_anti le_sup_right)) ?_
  rw [← compl_le_compl_iff, compl_compl]
  exact sup_le (le_compl_iff_le_compl.mp inf_le_left) (le_compl_iff_le_compl.mp inf_le_right)

/-- De Morgan's law for binary meets in an ortholattice: `(x ⊓ y)ᶜ = xᶜ ⊔ yᶜ`. -/
@[simp] theorem compl_inf (x y : L) : (x ⊓ y)ᶜ = xᶜ ⊔ yᶜ := by
  simpa only [compl_compl] using congrArg Compl.compl (compl_sup xᶜ yᶜ).symm

/-- On any ortholattice, Husimi's orthomodular law `x ≤ y → y = x ⊔ (y ⊓ xᶜ)` is equivalent to its
order-dual `x ≤ y → x = y ⊓ (x ⊔ yᶜ)`. -/
theorem orthomodular_iff_dual :
    (∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) ↔ (∀ ⦃x y : L⦄, x ≤ y → x = y ⊓ (x ⊔ yᶜ)) := by
  constructor
  · intro hom x y hxy
    have hc : xᶜ = yᶜ ⊔ (xᶜ ⊓ yᶜᶜ) := hom (compl_anti hxy)
    simpa only [compl_compl, compl_sup, compl_inf] using congrArg Compl.compl hc
  · intro hdual x y hxy
    have hc : yᶜ = xᶜ ⊓ (yᶜ ⊔ xᶜᶜ) := hdual (compl_anti hxy)
    simpa only [compl_compl, compl_sup, compl_inf] using congrArg Compl.compl hc

end Basic

end Ortholattice

namespace ComplOrthomodularLattice

/-- Dual orthomodular law in an orthomodular lattice: `x ≤ y` implies `x = y ⊓ (x ⊔ yᶜ)`. -/
theorem orthomodular_dual {L : Type*} [ComplOrthomodularLattice L] {x y : L} (h : x ≤ y) :
    x = y ⊓ (x ⊔ yᶜ) :=
  (Ortholattice.orthomodular_iff_dual.mp fun _ _ hxy ↦ orthomodular hxy) h

end ComplOrthomodularLattice

namespace Ortholattice

section SasakiAndCommutes

variable {L : Type*} [Ortholattice L]

/-- An element `x` commutes with (is compatible with) `y` in an ortholattice if
`x = (x ⊓ y) ⊔ (x ⊓ yᶜ)`. -/
def Commutes (x y : L) : Prop := x = (x ⊓ y) ⊔ (x ⊓ yᶜ)

/-- Definitional equality unfolding `Ortholattice.Commutes`. -/
lemma commutes_def (x y : L) : Commutes x y = (x = (x ⊓ y) ⊔ (x ⊓ yᶜ)) := rfl

/-- Characterization of compatibility `Ortholattice.Commutes x y`. -/
@[simp, grind =] lemma commutes_iff {x y : L} : Commutes x y ↔ x = (x ⊓ y) ⊔ (x ⊓ yᶜ) := Iff.rfl

/-- Every element of an ortholattice commutes with `⊥` on the right. -/
theorem Commutes.bot_right (x : L) : Commutes x ⊥ := by simp

/-- Every element of an ortholattice commutes with `⊤` on the right. -/
theorem Commutes.top_right (x : L) : Commutes x ⊤ := by simp

/-- Compatibility in an ortholattice is reflexive. -/
theorem Commutes.refl (x : L) : Commutes x x := by simp

/-- Reflexivity typeclass instance for `Ortholattice.Commutes`. -/
instance instReflCommutes : Std.Refl (Commutes (L := L)) := ⟨Commutes.refl⟩

/-- Whenever `x ≤ y` in an ortholattice, `x` commutes with `y`. -/
theorem Commutes.of_le {x y : L} (h : x ≤ y) : Commutes x y := by
  have hbot : x ⊓ yᶜ = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_right yᶜ h).trans (inf_compl_eq_bot y).le)
  rw [commutes_iff, inf_eq_left.mpr h, hbot, sup_bot_eq]

/-- Compatibility with `y` is invariant under replacing `y` by `yᶜ`. -/
theorem commutes_compl_right_iff {x y : L} : Commutes x yᶜ ↔ Commutes x y := by
  rw [commutes_iff, commutes_iff, compl_compl, sup_comm]

/-- If `x` commutes with `y` in an ortholattice, then `x` commutes with `yᶜ`. -/
theorem Commutes.compl_right {x y : L} (h : Commutes x y) : Commutes x yᶜ :=
  commutes_compl_right_iff.mpr h

/-- The Sasaki projection `φ_a(x) = a ⊓ (aᶜ ⊔ x)` onto `a` in an ortholattice. -/
def sasakiProj (a x : L) : L := a ⊓ (aᶜ ⊔ x)

/-- Definitional equality unfolding `Ortholattice.sasakiProj`. -/
lemma sasakiProj_def (a x : L) : sasakiProj a x = a ⊓ (aᶜ ⊔ x) := rfl

/-- The Sasaki projection of `⊥` is `⊥`. -/
@[simp, grind =] theorem sasakiProj_bot (a : L) : sasakiProj a ⊥ = ⊥ := by
  rw [sasakiProj_def, sup_bot_eq, inf_compl_eq_bot]

/-- The Sasaki projection of `⊤` onto `a` is `a`. -/
@[simp, grind =] theorem sasakiProj_top (a : L) : sasakiProj a ⊤ = a := by
  rw [sasakiProj_def, sup_top_eq, inf_top_eq]

/-- The Sasaki projection onto `⊥` is constantly `⊥`. -/
@[simp, grind =] theorem sasakiProj_bot_left (x : L) : sasakiProj ⊥ x = ⊥ := by
  rw [sasakiProj_def, bot_inf_eq]

/-- The Sasaki projection onto `⊤` is the identity. -/
@[simp, grind =] theorem sasakiProj_top_left (x : L) : sasakiProj ⊤ x = x := by
  rw [sasakiProj_def, compl_top, bot_sup_eq, top_inf_eq]

/-- The Sasaki projection of `a` onto itself is `a`. -/
@[simp, grind =] theorem sasakiProj_self (a : L) : sasakiProj a a = a := by
  rw [sasakiProj_def, compl_sup_eq_top, inf_top_eq]

/-- The Sasaki projection of `aᶜ` onto `a` is `⊥`. -/
@[simp, grind =] theorem sasakiProj_compl_self (a : L) : sasakiProj a aᶜ = ⊥ := by
  rw [sasakiProj_def, sup_idem, inf_compl_eq_bot]

/-- The Sasaki projection onto `a` always lies below `a`. -/
theorem sasakiProj_le (a x : L) : sasakiProj a x ≤ a := inf_le_left

/-- The Sasaki projection `sasakiProj a x` dominates the lattice meet `a ⊓ x`. -/
theorem inf_le_sasakiProj (a x : L) : a ⊓ x ≤ sasakiProj a x :=
  le_inf inf_le_left (inf_le_right.trans le_sup_right)

/-- For every `a` in an ortholattice, `sasakiProj a` is idempotent. -/
@[simp, grind =]
theorem sasakiProj_idem (a x : L) : sasakiProj a (sasakiProj a x) = sasakiProj a x :=
  le_antisymm (inf_le_inf_left a (sup_le le_sup_left inf_le_right))
    (le_inf inf_le_left le_sup_right)

/-- For every `a` in an ortholattice, `sasakiProj a` is monotone. -/
theorem sasakiProj_mono (a : L) : Monotone (sasakiProj a) :=
  fun _ _ hxy ↦ inf_le_inf_left a (sup_le_sup_left hxy aᶜ)

/-- The Sasaki hook (quantum implication) `a →_S b = aᶜ ⊔ (a ⊓ b)` in an ortholattice. -/
def sasakiHook (a b : L) : L := aᶜ ⊔ (a ⊓ b)

/-- Definitional equality unfolding `Ortholattice.sasakiHook`. -/
lemma sasakiHook_def (a b : L) : sasakiHook a b = aᶜ ⊔ (a ⊓ b) := rfl

/-- The Sasaki hook into `⊤` is `⊤`. -/
@[simp, grind =] theorem sasakiHook_top (a : L) : sasakiHook a ⊤ = ⊤ := by
  rw [sasakiHook_def, inf_top_eq, compl_sup_eq_top]

/-- The Sasaki hook into `⊥` is orthocomplementation `aᶜ`. -/
@[simp, grind =] theorem sasakiHook_bot (a : L) : sasakiHook a ⊥ = aᶜ := by
  rw [sasakiHook_def, inf_bot_eq, sup_bot_eq]

/-- Self-implication under the Sasaki hook equals `⊤`. -/
@[simp, grind =] theorem sasakiHook_self (a : L) : sasakiHook a a = ⊤ := by
  rw [sasakiHook_def, inf_idem, compl_sup_eq_top]

/-- The Sasaki hook `sasakiHook a aᶜ` equals `aᶜ`. -/
@[simp, grind =] theorem sasakiHook_compl_self (a : L) : sasakiHook a aᶜ = aᶜ := by
  rw [sasakiHook_def, inf_compl_eq_bot, sup_bot_eq]

/-- The Sasaki hook from `⊥` is constantly `⊤`. -/
@[simp, grind =] theorem sasakiHook_bot_left (b : L) : sasakiHook ⊥ b = ⊤ := by
  rw [sasakiHook_def, compl_bot, bot_inf_eq, top_sup_eq]

/-- The Sasaki hook from `⊤` is the identity. -/
@[simp, grind =] theorem sasakiHook_top_left (b : L) : sasakiHook ⊤ b = b := by
  rw [sasakiHook_def, compl_top, top_inf_eq, bot_sup_eq]

/-- For every `a` in an ortholattice, `sasakiHook a` is monotone. -/
theorem sasakiHook_mono (a : L) : Monotone (sasakiHook a) :=
  fun _ _ hxy ↦ sup_le_sup_left (inf_le_inf_left a hxy) aᶜ

/-- De Morgan duality between Sasaki projection and Sasaki hook: `(φ_a(bᶜ))ᶜ = a →_S b`. -/
@[simp, grind =]
theorem compl_sasakiProj_compl (a b : L) : (sasakiProj a bᶜ)ᶜ = sasakiHook a b := by
  rw [sasakiProj_def, sasakiHook_def, compl_inf, compl_sup, compl_compl, compl_compl]

/-- Dual De Morgan identity recovering Sasaki projection from Sasaki hook. -/
@[simp, grind =]
theorem compl_sasakiHook_compl (a b : L) : (sasakiHook a bᶜ)ᶜ = sasakiProj a b := by
  rw [← compl_sasakiProj_compl, compl_compl, compl_compl]

private lemma commutes_of_orthomodular_of_sasakiProj_eq
    (hom : ∀ ⦃u v : L⦄, u ≤ v → v = u ⊔ (v ⊓ uᶜ)) {x y : L}
    (hs : sasakiProj x y = x ⊓ y) : Commutes x y := by
  have h1 : x = (x ⊓ yᶜ) ⊔ (x ⊓ (x ⊓ yᶜ)ᶜ) := hom inf_le_left
  rw [compl_inf, compl_compl, ← sasakiProj_def, hs, sup_comm] at h1
  exact commutes_iff.mpr h1

private lemma sasakiProj_swap_eq_inf_of_orthomodular
    (hom : ∀ ⦃u v : L⦄, u ≤ v → v = u ⊔ (v ⊓ uᶜ)) {x y : L}
    (hxy : Commutes x y) : sasakiProj y x = y ⊓ x := by
  have hdual := orthomodular_iff_dual.mp hom
  have hsup : yᶜ ⊔ x = (x ⊓ y) ⊔ yᶜ := by
    conv_lhs => rw [commutes_iff.mp hxy]
    calc yᶜ ⊔ ((x ⊓ y) ⊔ (x ⊓ yᶜ))
      _ = (x ⊓ y) ⊔ (yᶜ ⊔ (x ⊓ yᶜ)) := by ac_rfl
      _ = (x ⊓ y) ⊔ yᶜ := by rw [sup_eq_left.mpr (inf_le_right : x ⊓ yᶜ ≤ yᶜ)]
  rw [sasakiProj_def, hsup, ← hdual (inf_le_right : x ⊓ y ≤ y), inf_comm]

/-- An ortholattice satisfies the orthomodular law if and only if for every `a`, the Sasaki
projection `sasakiProj a` is left adjoint to the Sasaki hook `sasakiHook a`. -/
theorem orthomodular_iff_sasaki_galois :
    (∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) ↔
      (∀ a x b : L, sasakiProj a x ≤ b ↔ x ≤ sasakiHook a b) := by
  constructor
  · intro hom a x b
    have hdual := orthomodular_iff_dual.mp hom
    constructor
    · intro hp
      have hdecomp : aᶜ ⊔ x = aᶜ ⊔ sasakiProj a x := by
        simpa only [sasakiProj_def, compl_compl, inf_comm] using hom (le_sup_left : aᶜ ≤ aᶜ ⊔ x)
      calc x
        _ ≤ aᶜ ⊔ x := le_sup_right
        _ = aᶜ ⊔ sasakiProj a x := hdecomp
        _ ≤ aᶜ ⊔ (a ⊓ b) := sup_le_sup_left (le_inf inf_le_left hp) aᶜ
        _ = sasakiHook a b := rfl
    · intro hh
      have hab : a ⊓ ((a ⊓ b) ⊔ aᶜ) = a ⊓ b := (hdual (inf_le_left : a ⊓ b ≤ a)).symm
      have hjoin : aᶜ ⊔ sasakiHook a b = (a ⊓ b) ⊔ aᶜ := by
        rw [sasakiHook_def]
        calc aᶜ ⊔ (aᶜ ⊔ (a ⊓ b))
          _ = (aᶜ ⊔ aᶜ) ⊔ (a ⊓ b) := by ac_rfl
          _ = (a ⊓ b) ⊔ aᶜ := by rw [sup_idem, sup_comm]
      calc sasakiProj a x
        _ ≤ sasakiProj a (sasakiHook a b) := sasakiProj_mono a hh
        _ = a ⊓ ((a ⊓ b) ⊔ aᶜ) := by rw [sasakiProj_def, hjoin]
        _ = a ⊓ b := hab
        _ ≤ b := inf_le_right
  · intro hgal x y hxy
    have hproj : sasakiProj xᶜ y ≤ y ⊓ xᶜ := by
      rw [sasakiProj_def, compl_compl, sup_eq_right.mpr hxy, inf_comm]
    have hy : y ≤ x ⊔ (y ⊓ xᶜ) := by
      have hhook := (hgal xᶜ y (y ⊓ xᶜ)).mp hproj
      rwa [sasakiHook_def, compl_compl,
        inf_eq_right.mpr (inf_le_right : y ⊓ xᶜ ≤ xᶜ)] at hhook
    exact le_antisymm hy (sup_le hxy inf_le_left)

/-- An ortholattice satisfies the orthomodular law if and only if compatibility `Commutes` is a
symmetric relation. -/
theorem orthomodular_iff_commutes_symm :
    (∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ)) ↔ Std.Symm (Commutes (L := L)) := by
  constructor
  · intro hom
    exact ⟨fun x y hxy ↦ commutes_of_orthomodular_of_sasakiProj_eq hom
      (sasakiProj_swap_eq_inf_of_orthomodular hom hxy)⟩
  · intro hsym x y hxy
    have hyx : Commutes y x := hsym.symm x y (Commutes.of_le hxy)
    rw [commutes_iff, inf_eq_right.mpr hxy] at hyx
    exact hyx

/-- On any ortholattice, Sasaki residuation holds if and only if compatibility is symmetric. -/
theorem sasaki_galois_iff_commutes_symm :
    (∀ a x b : L, sasakiProj a x ≤ b ↔ x ≤ sasakiHook a b) ↔ Std.Symm (Commutes (L := L)) :=
  orthomodular_iff_sasaki_galois.symm.trans orthomodular_iff_commutes_symm

variable (L) in
/-- Equivalence on any ortholattice `L` between (1) Husimi's orthomodular law, (2) the Sasaki
Galois connection `sasakiProj a ⊣ sasakiHook a`, and (3) symmetry of compatibility. -/
theorem orthomodular_tfae :
    List.TFAE
      [∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ),
       ∀ a x b : L, sasakiProj a x ≤ b ↔ x ≤ sasakiHook a b,
       Std.Symm (Commutes (L := L))] := by
  tfae_have 1 ↔ 2 := orthomodular_iff_sasaki_galois
  tfae_have 1 ↔ 3 := orthomodular_iff_commutes_symm
  tfae_finish

end SasakiAndCommutes

section OrthomodularConsequences

variable {L : Type*} [ComplOrthomodularLattice L]

/-- In an orthomodular lattice, `sasakiProj a` forms a Galois connection with `sasakiHook a`. -/
theorem gc_sasakiProj_sasakiHook (a : L) : GaloisConnection (sasakiProj a) (sasakiHook a) :=
  fun x b ↦
    (orthomodular_iff_sasaki_galois.mp fun _ _ h ↦ ComplOrthomodularLattice.orthomodular h) a x b

/-- Sasaki residuation equivalence in an orthomodular lattice. -/
theorem sasakiProj_le_iff {a x b : L} : sasakiProj a x ≤ b ↔ x ≤ sasakiHook a b :=
  gc_sasakiProj_sasakiHook a x b

/-- In an orthomodular lattice, Sasaki projections preserve binary joins. -/
theorem sasakiProj_sup (a x y : L) : sasakiProj a (x ⊔ y) = sasakiProj a x ⊔ sasakiProj a y :=
  (gc_sasakiProj_sasakiHook a).l_sup

/-- In an orthomodular lattice, Sasaki hooks preserve binary meets. -/
theorem sasakiHook_inf (a x y : L) : sasakiHook a (x ⊓ y) = sasakiHook a x ⊓ sasakiHook a y :=
  (gc_sasakiProj_sasakiHook a).u_inf

/-- Symmetry typeclass instance for `Ortholattice.Commutes` in an orthomodular lattice. -/
instance instSymmCommutes : Std.Symm (Commutes (L := L)) :=
  orthomodular_iff_commutes_symm.mp fun _ _ hxy ↦ ComplOrthomodularLattice.orthomodular hxy

/-- Compatibility is symmetric in every orthomodular lattice. -/
theorem Commutes.symm {x y : L} (h : Commutes x y) : Commutes y x := Std.Symm.symm x y h

/-- Symmetric equivalence for `Commutes` in an orthomodular lattice. -/
theorem commutes_comm {x y : L} : Commutes x y ↔ Commutes y x := ⟨Commutes.symm, Commutes.symm⟩

/-- Every element of an orthomodular lattice commutes with `⊥` on the left. -/
theorem Commutes.bot_left (x : L) : Commutes ⊥ x := (Commutes.bot_right x).symm

/-- Every element of an orthomodular lattice commutes with `⊤` on the left. -/
theorem Commutes.top_left (x : L) : Commutes ⊤ x := (Commutes.top_right x).symm

/-- If `x` commutes with `y` in an orthomodular lattice, then `xᶜ` commutes with `y`. -/
theorem Commutes.compl_left {x y : L} (h : Commutes x y) : Commutes xᶜ y :=
  h.symm.compl_right.symm

/-- Compatibility with `y` is invariant under replacing `x` by `xᶜ` in an orthomodular lattice. -/
theorem commutes_compl_left_iff {x y : L} : Commutes xᶜ y ↔ Commutes x y :=
  ⟨fun h ↦ by simpa only [compl_compl] using h.compl_left, Commutes.compl_left⟩

/-- In an orthomodular lattice, `x` commutes with `y` if and only if `sasakiProj x y = x ⊓ y`. -/
theorem commutes_iff_sasakiProj_eq_inf {x y : L} : Commutes x y ↔ sasakiProj x y = x ⊓ y :=
  ⟨fun h ↦ sasakiProj_swap_eq_inf_of_orthomodular
      (fun _ _ hxy ↦ ComplOrthomodularLattice.orthomodular hxy) h.symm,
    commutes_of_orthomodular_of_sasakiProj_eq
      fun _ _ hxy ↦ ComplOrthomodularLattice.orthomodular hxy⟩

/-- The commutant of `x` in an orthomodular lattice is closed under binary meets. -/
theorem Commutes.inf_right {x y z : L} (hxy : Commutes x y) (hxz : Commutes x z) :
    Commutes x (y ⊓ z) := by
  rw [commutes_iff_sasakiProj_eq_inf] at hxy hxz ⊢
  refine le_antisymm ?_ (inf_le_sasakiProj x (y ⊓ z))
  calc sasakiProj x (y ⊓ z)
    _ ≤ sasakiProj x y ⊓ sasakiProj x z :=
        le_inf (sasakiProj_mono x inf_le_left) (sasakiProj_mono x inf_le_right)
    _ = (x ⊓ y) ⊓ (x ⊓ z) := by rw [hxy, hxz]
    _ = x ⊓ (y ⊓ z) := by ac_rfl

/-- The commutant of `x` in an orthomodular lattice is closed under binary joins. -/
theorem Commutes.sup_right {x y z : L} (hxy : Commutes x y) (hxz : Commutes x z) :
    Commutes x (y ⊔ z) := by
  simpa only [compl_inf, compl_compl] using (hxy.compl_right.inf_right hxz.compl_right).compl_right

/-- Compatibility in the first argument is closed under binary meets in an orthomodular lattice. -/
theorem Commutes.inf_left {x y z : L} (hxz : Commutes x z) (hyz : Commutes y z) :
    Commutes (x ⊓ y) z := (hxz.symm.inf_right hyz.symm).symm

/-- Compatibility in the first argument is closed under binary joins in an orthomodular lattice. -/
theorem Commutes.sup_left {x y z : L} (hxz : Commutes x z) (hyz : Commutes y z) :
    Commutes (x ⊔ y) z := (hxz.symm.sup_right hyz.symm).symm

/-- First Foulis–Holland distributive identity: if `x` commutes with both `y` and `z`, then
`x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)`. -/
theorem inf_sup_eq_of_commutes {x y z : L} (hxy : Commutes x y) (hxz : Commutes x z) :
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  let u := (x ⊓ y) ⊔ (x ⊓ z)
  let v := x ⊓ (y ⊔ z)
  have huv : u ≤ v := sup_le (inf_le_inf_left x le_sup_left) (inf_le_inf_left x le_sup_right)
  have hy' : x ⊓ (xᶜ ⊔ yᶜ) = x ⊓ yᶜ :=
    sasakiProj_def x yᶜ ▸ commutes_iff_sasakiProj_eq_inf.mp hxy.compl_right
  have hz' : x ⊓ (xᶜ ⊔ zᶜ) = x ⊓ zᶜ :=
    sasakiProj_def x zᶜ ▸ commutes_iff_sasakiProj_eq_inf.mp hxz.compl_right
  have hvu : v ⊓ uᶜ = ⊥ :=
    calc v ⊓ uᶜ
      _ = (x ⊓ (y ⊔ z)) ⊓ ((xᶜ ⊔ yᶜ) ⊓ (xᶜ ⊔ zᶜ)) := by simp only [u, v, compl_sup, compl_inf]
      _ = (x ⊓ (xᶜ ⊔ yᶜ)) ⊓ ((xᶜ ⊔ zᶜ) ⊓ (y ⊔ z)) := by ac_rfl
      _ = (x ⊓ yᶜ) ⊓ ((xᶜ ⊔ zᶜ) ⊓ (y ⊔ z)) := by rw [hy']
      _ = (x ⊓ (xᶜ ⊔ zᶜ)) ⊓ (yᶜ ⊓ (y ⊔ z)) := by ac_rfl
      _ = x ⊓ ((y ⊔ z) ⊓ (yᶜ ⊓ zᶜ)) := by rw [hz']; ac_rfl
      _ = x ⊓ ((y ⊔ z) ⊓ (y ⊔ z)ᶜ) := by rw [compl_sup]
      _ = ⊥ := by rw [inf_compl_eq_bot, inf_bot_eq]
  calc x ⊓ (y ⊔ z)
    _ = u ⊔ (v ⊓ uᶜ) := ComplOrthomodularLattice.orthomodular huv
    _ = (x ⊓ y) ⊔ (x ⊓ z) := by rw [hvu, sup_bot_eq]

/-- Second Foulis–Holland distributive identity: if `x` commutes with both `y` and `z`, then
`y ⊓ (x ⊔ z) = (y ⊓ x) ⊔ (y ⊓ z)`. -/
theorem inf_sup_eq_of_commutes_left {x y z : L} (hxy : Commutes x y) (hxz : Commutes x z) :
    y ⊓ (x ⊔ z) = (y ⊓ x) ⊔ (y ⊓ z) := by
  let q := y ⊓ (x ⊔ z)
  have hq : Commutes q x := (hxy.inf_right ((Commutes.refl x).sup_right hxz)).symm
  have hqx : q ⊓ x = y ⊓ x := by
    change (y ⊓ (x ⊔ z)) ⊓ x = y ⊓ x
    rw [inf_assoc, inf_eq_right.mpr (le_sup_left : x ≤ x ⊔ z)]
  have hqxc : q ⊓ xᶜ ≤ y ⊓ z := by
    have hz' : xᶜ ⊓ (x ⊔ z) = xᶜ ⊓ z := by
      have hs := commutes_iff_sasakiProj_eq_inf.mp hxz.compl_left
      rwa [sasakiProj_def, compl_compl] at hs
    calc q ⊓ xᶜ
      _ = y ⊓ (xᶜ ⊓ (x ⊔ z)) := by change (y ⊓ (x ⊔ z)) ⊓ xᶜ = _; ac_rfl
      _ = y ⊓ (xᶜ ⊓ z) := by rw [hz']
      _ ≤ y ⊓ z := inf_le_inf_left y inf_le_right
  refine le_antisymm ?_ (sup_le (inf_le_inf_left y le_sup_left) (inf_le_inf_left y le_sup_right))
  calc q
    _ = (q ⊓ x) ⊔ (q ⊓ xᶜ) := commutes_iff.mp hq
    _ ≤ (y ⊓ x) ⊔ (y ⊓ z) := sup_le_sup (le_of_eq hqx) hqxc

/-- Third Foulis–Holland distributive identity: if `x` commutes with both `y` and `z`, then
`x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z)`. -/
theorem sup_inf_eq_of_commutes {x y z : L} (hxy : Commutes x y) (hxz : Commutes x z) :
    x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z) := by
  have hd := inf_sup_eq_of_commutes hxy.compl_left.compl_right hxz.compl_left.compl_right
  simpa only [compl_inf, compl_sup, compl_compl] using congrArg Compl.compl hd

/-- Fourth Foulis–Holland distributive identity: if `x` commutes with both `y` and `z`, then
`y ⊔ (x ⊓ z) = (y ⊔ x) ⊓ (y ⊔ z)`. -/
theorem sup_inf_eq_of_commutes_left {x y z : L} (hxy : Commutes x y) (hxz : Commutes x z) :
    y ⊔ (x ⊓ z) = (y ⊔ x) ⊓ (y ⊔ z) := by
  have hd := inf_sup_eq_of_commutes_left hxy.compl_left.compl_right hxz.compl_left.compl_right
  simpa only [compl_inf, compl_sup, compl_compl] using congrArg Compl.compl hd

end OrthomodularConsequences

end Ortholattice

/-- The six-element benzene ortholattice `O_6` consisting of two strict four-element chains
`bot < a < bCompl < top` and `bot < b < aCompl < top` glued at `bot` and `top`. -/
inductive BenzeneO6 : Type
  /-- Bottom element `⊥` of `O_6`. -/ | bot
  /-- Lower left element `a` of `O_6`. -/ | a
  /-- Lower right element `b` of `O_6`. -/ | b
  /-- Orthocomplement `b^\perp` lying strictly above `a`. -/ | bCompl
  /-- Orthocomplement `a^\perp` lying strictly above `b`. -/ | aCompl
  /-- Top element `⊤` of `O_6`. -/ | top
  deriving DecidableEq

namespace BenzeneO6

/-- Explicit six-element `Fintype` enumeration of `BenzeneO6`. -/
instance instFintype : Fintype BenzeneO6 where
  elems := ⟨([bot, a, b, bCompl, aCompl, top] : List BenzeneO6), by decide⟩
  complete x := by cases x <;> decide

/-- `BenzeneO6` is nontrivial (`bot ≠ top`). -/
instance instNontrivial : Nontrivial BenzeneO6 := ⟨⟨bot, top, by decide⟩⟩

/-- Boolean decision procedure for the partial order on `BenzeneO6`. -/
def leBool : BenzeneO6 → BenzeneO6 → Bool
  | .bot, _ => true
  | _, .top => true
  | .a, .a | .a, .bCompl | .bCompl, .bCompl => true
  | .b, .b | .b, .aCompl | .aCompl, .aCompl => true
  | _, _ => false

/-- `BenzeneO6` forms an ortholattice with chains `bot < a < bCompl < top` and
`bot < b < aCompl < top`. -/
instance instOrtholattice : Ortholattice BenzeneO6 where
  le x y := leBool x y = true
  lt x y := leBool x y = true ∧ ¬ leBool y x = true
  sup x y := if leBool x y then y else if leBool y x then x else .top
  inf x y := if leBool x y then x else if leBool y x then y else .bot
  top := .top
  bot := .bot
  compl
    | .bot => .top
    | .a => .aCompl
    | .b => .bCompl
    | .bCompl => .b
    | .aCompl => .a
    | .top => .bot
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl
  compl_compl x := by cases x <;> rfl
  compl_anti {x y} := by cases x <;> cases y <;> decide
  inf_compl_eq_bot x := by cases x <;> rfl
  sup_compl_eq_top x := by cases x <;> rfl

/-- Definitional equality characterizing `≤` on `BenzeneO6` via `BenzeneO6.leBool`. -/
lemma le_def (x y : BenzeneO6) : (x ≤ y) = (leBool x y = true) := rfl

/-- Order characterization on `BenzeneO6` via `BenzeneO6.leBool`. -/
@[simp, grind =]
lemma le_iff_leBool_eq_true {x y : BenzeneO6} : x ≤ y ↔ leBool x y = true := Iff.rfl

end BenzeneO6

namespace Ortholattice

/-- The six-element benzene ortholattice `BenzeneO6` violates Husimi's orthomodular law
(witnessed by `a ≤ bCompl` with `a ⊔ (bCompl ⊓ aᶜ) = a ≠ bCompl`). -/
theorem not_orthomodular_benzeneO6 :
    ¬ ∀ ⦃x y : BenzeneO6⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ) := by
  intro hom
  have hab : BenzeneO6.a ≤ BenzeneO6.bCompl := rfl
  have heq : BenzeneO6.bCompl = BenzeneO6.a ⊔ (BenzeneO6.bCompl ⊓ BenzeneO6.aᶜ) := hom hab
  nomatch heq

/-- Sasaki residuation fails in the six-element benzene ortholattice `BenzeneO6`. -/
theorem not_sasaki_galois_benzeneO6 :
    ¬ ∀ u x v : BenzeneO6, sasakiProj u x ≤ v ↔ x ≤ sasakiHook u v :=
  mt orthomodular_iff_sasaki_galois.mpr not_orthomodular_benzeneO6

/-- Compatibility `Commutes` is not symmetric on `BenzeneO6` (`Commutes a bCompl` holds while
`Commutes bCompl a` fails). -/
theorem not_commutes_symm_benzeneO6 : ¬ Std.Symm (Commutes (L := BenzeneO6)) :=
  mt orthomodular_iff_commutes_symm.mpr not_orthomodular_benzeneO6

end Ortholattice

namespace ClosedSubmodule

section InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Orthogonal complementation `K ↦ Kᗮ` equips `ClosedSubmodule 𝕜 E` with `Compl`. -/
instance instCompl : Compl (ClosedSubmodule 𝕜 E) := ⟨ClosedSubmodule.orthogonal⟩

/-- Definitional equality identifying `Kᶜ` with `Kᗮ` on `ClosedSubmodule 𝕜 E`. -/
lemma compl_def :
    (Compl.compl : ClosedSubmodule 𝕜 E → ClosedSubmodule 𝕜 E) = ClosedSubmodule.orthogonal :=
  rfl

/-- Orthocomplementation `Kᶜ` on `ClosedSubmodule 𝕜 E` equals the orthogonal complement `Kᗮ`. -/
@[simp, grind =] lemma compl_eq_orthogonal (K : ClosedSubmodule 𝕜 E) : Kᶜ = Kᗮ := rfl

/-- Underlying submodule of the orthogonal complement `Kᶜ` of a closed subspace `K`. -/
lemma toSubmodule_compl (K : ClosedSubmodule 𝕜 E) : Kᶜ.toSubmodule = K.toSubmoduleᗮ := rfl

/-- Membership in the orthogonal complement `Kᶜ` of a closed subspace `K`. -/
lemma mem_compl_iff {K : ClosedSubmodule 𝕜 E} {v : E} :
    v ∈ Kᶜ ↔ ∀ u ∈ K, inner 𝕜 u v = 0 := Iff.rfl

private def closedSpanSingleton (v : E) : ClosedSubmodule 𝕜 E where
  toSubmodule := 𝕜 ∙ v
  isClosed' := (𝕜 ∙ v).isClosed_of_finiteDimensional

private lemma inf_closedSpanSingleton_add_eq_bot_of_ortho {u w : E}
    (huw : inner 𝕜 w u = 0) (hww : inner 𝕜 w w = 1) :
    closedSpanSingleton (𝕜 := 𝕜) (u + w) ⊓ closedSpanSingleton (𝕜 := 𝕜) u = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rcases Submodule.mem_span_singleton.mp hv.1 with ⟨c, rfl⟩
  rcases Submodule.mem_span_singleton.mp hv.2 with ⟨d, hd⟩
  have h1 : inner 𝕜 w (c • (u + w)) = c := by
    rw [inner_smul_right, inner_add_right, huw, hww, zero_add, mul_one]
  have h2 : inner 𝕜 w (c • (u + w)) = 0 := by
    rw [← hd, inner_smul_right, huw, mul_zero]
  have hc : c = 0 := h1.symm.trans h2
  simp [hc]

/-- Whenever an inner product space `E` admits an orthonormal pair `e : Fin 2 → E`, the lattice
`ClosedSubmodule 𝕜 E` fails the distributive law `X ⊓ (Y ⊔ Z) = (X ⊓ Y) ⊔ (X ⊓ Z)`. -/
theorem exists_closedSubmodule_inf_sup_ne_of_orthonormal {e : Fin 2 → E} (he : Orthonormal 𝕜 e) :
    ∃ X Y Z : ClosedSubmodule 𝕜 E, X ⊓ (Y ⊔ Z) ≠ (X ⊓ Y) ⊔ (X ⊓ Z) := by
  have hite := orthonormal_iff_ite.mp he
  have h00 : inner 𝕜 (e 0) (e 0) = 1 := by simpa using hite 0 0
  have h11 : inner 𝕜 (e 1) (e 1) = 1 := by simpa using hite 1 1
  have h01 : inner 𝕜 (e 0) (e 1) = 0 := by simpa using hite 0 1
  have h10 : inner 𝕜 (e 1) (e 0) = 0 := by simpa using hite 1 0
  let X : ClosedSubmodule 𝕜 E := closedSpanSingleton (e 0 + e 1)
  let Y : ClosedSubmodule 𝕜 E := closedSpanSingleton (e 0)
  let Z : ClosedSubmodule 𝕜 E := closedSpanSingleton (e 1)
  refine ⟨X, Y, Z, ?_⟩
  have hXY : X ⊓ Y = ⊥ := inf_closedSpanSingleton_add_eq_bot_of_ortho h10 h11
  have hXZ : X ⊓ Z = ⊥ := by
    have hswap : closedSpanSingleton (𝕜 := 𝕜) (e 1 + e 0) = X := by simp only [X, add_comm]
    rw [← hswap]
    exact inf_closedSpanSingleton_add_eq_bot_of_ortho h01 h00
  have heX : e 0 + e 1 ∈ X := Submodule.mem_span_singleton_self (e 0 + e 1)
  have heY : e 0 ∈ Y ⊔ Z :=
    (le_sup_left : Y ≤ Y ⊔ Z) (Submodule.mem_span_singleton_self (e 0))
  have heZ : e 1 ∈ Y ⊔ Z :=
    (le_sup_right : Z ≤ Y ⊔ Z) (Submodule.mem_span_singleton_self (e 1))
  have heLHS : e 0 + e 1 ∈ X ⊓ (Y ⊔ Z) := ⟨heX, (Y ⊔ Z).add_mem heY heZ⟩
  have hne0 : e 0 + e 1 ≠ 0 := by
    intro h0
    have hin : inner 𝕜 (e 0) (e 0 + e 1) = 0 := by rw [h0, inner_zero_right]
    rw [inner_add_right, h00, h01, add_zero] at hin
    exact one_ne_zero hin
  intro hdist
  rw [hXY, hXZ, bot_sup_eq] at hdist
  rw [hdist, mem_bot] at heLHS
  exact hne0 heLHS

end InnerProductSpace

section HilbertSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- For closed subspaces `M ≤ N` of a complete inner product space, `N` decomposes algebraically
(without needing topological closure) as `M ⊔ (N ⊓ Mᗮ)`. -/
theorem toSubmodule_sup_inf_compl_of_le {M N : ClosedSubmodule 𝕜 E} (h : M ≤ N) :
    M.toSubmodule ⊔ (N.toSubmodule ⊓ M.toSubmoduleᗮ) = N.toSubmodule := by
  rw [inf_comm]
  exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection h

/-- The complete lattice `ClosedSubmodule 𝕜 E` of closed linear subspaces of a Hilbert space `E` is
an orthomodular lattice under orthogonal complementation `Kᶜ = Kᗮ`. -/
instance instOrthomodularLattice : ComplOrthomodularLattice (ClosedSubmodule 𝕜 E) where
  compl_compl K := K.orthogonal_orthogonal_eq
  compl_anti h := ClosedSubmodule.orthogonal_le h
  inf_compl_eq_bot K := K.inf_orthogonal_eq_bot
  sup_compl_eq_top K := by
    apply ClosedSubmodule.toSubmodule_injective
    rw [ClosedSubmodule.toSubmodule_sup, compl_eq_orthogonal,
      ClosedSubmodule.toSubmodule_orthogonal_eq,
      Submodule.sup_orthogonal_of_hasOrthogonalProjection]
    exact congrArg ClosedSubmodule.toSubmodule (ClosedSubmodule.closure_toSubmodule_eq (s := ⊤))
  orthomodular {M N} h := by
    symm
    apply ClosedSubmodule.toSubmodule_injective
    rw [ClosedSubmodule.toSubmodule_sup, ClosedSubmodule.toSubmodule_inf, compl_eq_orthogonal,
      ClosedSubmodule.toSubmodule_orthogonal_eq, toSubmodule_sup_inf_compl_of_le h]
    exact congrArg ClosedSubmodule.toSubmodule (ClosedSubmodule.closure_toSubmodule_eq (s := N))

end HilbertSpace

/-- Concrete witness on the real Hilbert plane `EuclideanSpace ℝ (Fin 2)` showing that its
orthomodular lattice of closed subspaces is not distributive. -/
theorem not_distrib_closedSubmodule_euclideanFin2 :
    ∃ X Y Z : ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)),
      X ⊓ (Y ⊔ Z) ≠ (X ⊓ Y) ⊔ (X ⊓ Z) :=
  exists_closedSubmodule_inf_sup_ne_of_orthonormal
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2))

end ClosedSubmodule
