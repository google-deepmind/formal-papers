module

public import PaperLib.Order.Lattice.InvolutionLattice
public import PaperLib.Order.Lattice.ZeroOneCongruence

/-!
# Involution Lattice Congruences, Orthomodular Lattices, and the Bruns–Harding Theorem

This module develops the congruence theory of involution lattices and bounded involution lattices,
together with orthomodular lattices and the Bruns–Harding theorem, re-exporting
`PaperLib.Order.Lattice.InvolutionLattice` and `PaperLib.Order.Lattice.ZeroOneCongruence`:

1. **Dual congruences and involution lattice congruences (`LatticeCon.invDual`, `InvLatticeCon`)**:
   - The involutive dual congruence operation $\theta \mapsto \theta'$ on $\mathrm{Con}(L)$ and its
     fixed-point characterization (`LatticeCon.invDual_eq_self_iff`).
   - The complete lattice `InvLatticeCon L` ($\mathrm{Con}_{\mathbb{I}}(L)$) of
     involution-preserving congruences, $0$- and $01$-separating congruences
     (`InvLatticeCon.IsZeroCon`, `InvLatticeCon.IsZeroOneCon`), and the identity
     $\mathrm{Con}_{\mathbb{I}01}(L) = \mathrm{Con}_{\mathbb{I}0}(L)$
     (`InvLatticeCon.isZeroOneCon_iff_isZeroCon`).
2. **Orthomodular lattices (`OrthomodularLattice`) and the Bruns–Harding theorem**:
   - Orthocomplementation $a \wedge a' = 0$, the orthomodular law $a \le b \implies b = a \vee
     (b \wedge a')$ and its dual, pseudo-Kleene regularity, paraorthomodularity, and the Boolean
     algebra equivalence under distributivity
     (`OrthomodularLattice.toBooleanAlgebraOfDistribLattice`,
     `BooleanAlgebra.toOrthomodularLattice`).
   - The Bruns–Harding theorem (`OrthomodularLattice.latticeCon_inv`) establishing that every
     lattice congruence on an orthomodular lattice preserves the involution, yielding the canonical
     order isomorphism $\mathrm{Con}_{\mathbb{I}}(L) \simeq_o \mathrm{Con}(L)$
     (`OrthomodularLattice.invLatticeConOrderIso`).

## Main declarations

- `LatticeCon.invDual`, `LatticeCon.invDual_invDual`, `LatticeCon.invDual_eq_self_iff`: dual lattice
  congruences on involution lattices.
- `InvLatticeCon`, `InvLatticeCon.instCompleteLattice`, `InvLatticeCon.IsZeroCon`,
  `InvLatticeCon.IsZeroOneCon`, `InvLatticeCon.isZeroOneCon_iff_isZeroCon`: complete lattice of
  involution lattice congruences and equality $\mathrm{Con}_{\mathbb{I}01}(L) =
  \mathrm{Con}_{\mathbb{I}0}(L)$.
- `OrthomodularLattice`, `OrthomodularLattice.toPseudoKleeneAlgebra`,
  `OrthomodularLattice.isParaorthomodular`, `OrthomodularLattice.toBooleanAlgebraOfDistribLattice`,
  `BooleanAlgebra.toOrthomodularLattice`: orthomodular lattices and their place in the involution
  lattice hierarchy.
- `OrthomodularLattice.latticeCon_inv`, `OrthomodularLattice.invLatticeConOfLatticeCon`,
  `OrthomodularLattice.invLatticeConOrderIso`: Bruns–Harding theorem and canonical order isomorphism
  $\mathrm{Con}_{\mathbb{I}}(L) \simeq_o \mathrm{Con}(L)$.

## References

* Ivan Chajda, Davide Fazio, Helmut Länger, Antonio Ledda, Jan Paseka, *Implication in sharply
  paraorthomodular and relatively paraorthomodular posets*, arXiv:2301.09529 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

section InvolutionLatticeCongruences

open InvolutionLattice

/-- The dual lattice congruence $\theta' = \{(x', y') \mid (x, y) \in \theta\}$ of a lattice
congruence $\theta \in \mathrm{Con}(L)$ on an involution lattice $L$. -/
def _root_.LatticeCon.invDual {L : Type*} [InvolutionLattice L] (c : LatticeCon L) :
    LatticeCon L where
  r x y := c.r (inv x) (inv y)
  iseqv := ⟨fun x ↦ c.refl (inv x), fun h ↦ c.symm h, fun h₁ h₂ ↦ c.trans h₁ h₂⟩
  inf h₁ h₂ := by rw [inv_inf, inv_inf]; exact c.sup h₁ h₂
  sup h₁ h₂ := by rw [inv_sup, inv_sup]; exact c.inf h₁ h₂

/-- Definitional characterization of the underlying relation of `LatticeCon.invDual`. -/
lemma _root_.LatticeCon.invDual_r {L : Type*} [InvolutionLattice L] (c : LatticeCon L)
    (x y : L) : c.invDual.r x y ↔ c.r (inv x) (inv y) := Iff.rfl

/-- Evaluation of `LatticeCon.invDual` on a pair of elements $x, y \in L$. -/
@[simp, grind =]
lemma _root_.LatticeCon.invDual_apply {L : Type*} [InvolutionLattice L] (c : LatticeCon L)
    (x y : L) : c.invDual x y ↔ c (inv x) (inv y) := Iff.rfl

/-- Taking the dual lattice congruence twice returns the original congruence
($\theta'' = \theta$). -/
@[simp, grind =]
theorem _root_.LatticeCon.invDual_invDual {L : Type*} [InvolutionLattice L] (c : LatticeCon L) :
    c.invDual.invDual = c := by ext x y; simp

/-- A lattice congruence $\theta \in \mathrm{Con}(L)$ on an involution lattice $L$ satisfies
$\theta' = \theta$ if and only if $\theta$ preserves the involution $\cdot'$. -/
theorem _root_.LatticeCon.invDual_eq_self_iff {L : Type*} [InvolutionLattice L]
    (c : LatticeCon L) :
    c.invDual = c ↔ ∀ ⦃x y : L⦄, c.r x y → c.r (inv x) (inv y) := by
  rw [LatticeCon.ext_iff]
  refine ⟨fun h _ _ hxy ↦ (h _ _).mpr hxy, fun h _ _ ↦ ?_⟩
  exact ⟨fun hxy ↦ by simpa using h hxy, fun hxy ↦ h hxy⟩

/-- An **involution lattice congruence** ($\theta \in \mathrm{Con}_{\mathbb{I}}(L)$) on an
involution lattice $L$ is a lattice congruence that preserves the involution operation. -/
structure InvLatticeCon (L : Type*) [InvolutionLattice L] extends LatticeCon L where
  /-- Compatibility of the congruence relation with the involution operation. -/
  inv' : ∀ {x y : L}, r x y → r (inv x) (inv y)

namespace InvLatticeCon

variable {L : Type*} [InvolutionLattice L]

/-- Coercion of an `InvLatticeCon` to its underlying binary relation on $L$. -/
instance instFunLike : FunLike (InvLatticeCon L) L (L → Prop) where
  coe c := c.r
  coe_injective := by
    rintro ⟨⟨⟨r₁, _⟩, _, _⟩, _⟩ ⟨⟨⟨r₂, _⟩, _, _⟩, _⟩ hr
    subst hr; rfl

/-- The underlying relation `c.r` of an `InvLatticeCon` coincides with its function coercion. -/
lemma r_eq_coe (c : InvLatticeCon L) : c.r = c := rfl

/-- Coercing `c.toLatticeCon` to a binary relation agrees with coercing `c`. -/
@[simp, grind =]
lemma coe_toLatticeCon (c : InvLatticeCon L) : (c.toLatticeCon : L → L → Prop) = c := rfl

/-- Two involution lattice congruences are equal iff they relate the same pairs of elements. -/
@[ext]
lemma ext {c₁ c₂ : InvLatticeCon L} (h : ∀ x y : L, c₁ x y ↔ c₂ x y) : c₁ = c₂ :=
  DFunLike.ext c₁ c₂ fun x ↦ funext fun y ↦ propext (h x y)

/-- The forgetful map `InvLatticeCon.toLatticeCon` is injective. -/
lemma toLatticeCon_injective :
    Function.Injective (InvLatticeCon.toLatticeCon : InvLatticeCon L → LatticeCon L) :=
  fun _ _ h ↦ ext fun x y ↦ LatticeCon.ext_iff.mp h x y

/-- Reflexivity of an involution lattice congruence. -/
@[refl, simp] lemma refl (c : InvLatticeCon L) (x : L) : c x x := c.iseqv.refl x

/-- Symmetry of an involution lattice congruence. -/
@[symm] lemma symm {c : InvLatticeCon L} {x y : L} (h : c x y) : c y x := c.iseqv.symm h

/-- Transitivity of an involution lattice congruence. -/
@[trans]
lemma trans {c : InvLatticeCon L} {x y z : L} (h₁ : c x y) (h₂ : c y z) : c x z :=
  c.iseqv.trans h₁ h₂

/-- Compatibility of an involution lattice congruence with meet. -/
lemma map_inf {c : InvLatticeCon L} {w x y z : L} (h₁ : c w x) (h₂ : c y z) :
    c (w ⊓ y) (x ⊓ z) := c.inf h₁ h₂

/-- Compatibility of an involution lattice congruence with join. -/
lemma map_sup {c : InvLatticeCon L} {w x y z : L} (h₁ : c w x) (h₂ : c y z) :
    c (w ⊔ y) (x ⊔ z) := c.sup h₁ h₂

/-- Compatibility of an involution lattice congruence with the involution operation. -/
lemma map_inv {c : InvLatticeCon L} {x y : L} (h : c x y) : c (inv x) (inv y) := c.inv' h

/-- An involution lattice congruence relates $x'$ and $y'$ if and only if it relates $x$ and $y$. -/
@[simp, grind =]
lemma inv_iff (c : InvLatticeCon L) {x y : L} : c (inv x) (inv y) ↔ c x y :=
  ⟨fun h ↦ by simpa using c.map_inv h, fun h ↦ c.map_inv h⟩

/-- An involution lattice congruence relates $x \wedge y$ and $x \vee y$ if and only if it relates
$x$ and $y$. -/
@[simp, grind =]
lemma inf_sup_iff (c : InvLatticeCon L) {x y : L} : c (x ⊓ y) (x ⊔ y) ↔ c x y :=
  c.toLatticeCon.r_inf_sup_iff

/-- Every `InvLatticeCon` is fixed by `LatticeCon.invDual`. -/
@[simp, grind =]
theorem toLatticeCon_invDual (c : InvLatticeCon L) :
    c.toLatticeCon.invDual = c.toLatticeCon :=
  (LatticeCon.invDual_eq_self_iff c.toLatticeCon).mpr fun _ _ h ↦ c.map_inv h

/-- Partial order on `InvLatticeCon` by inclusion of congruence relations. -/
instance instPartialOrder : PartialOrder (InvLatticeCon L) where
  le c₁ c₂ := ∀ ⦃x y : L⦄, c₁ x y → c₂ x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁ h₂ _ _ h := h₂ (h₁ h)
  le_antisymm _ _ h₁ h₂ := ext fun _ _ ↦ ⟨fun h ↦ h₁ h, fun h ↦ h₂ h⟩

/-- Characterization of the order on `InvLatticeCon` by pointwise implication of relations. -/
@[simp, grind =]
lemma le_def {c₁ c₂ : InvLatticeCon L} :
    c₁ ≤ c₂ ↔ ∀ ⦃x y : L⦄, c₁ x y → c₂ x y := Iff.rfl

/-- Bottom (diagonal) congruence $\Delta_L$ on an involution lattice $L$. -/
instance instBot : Bot (InvLatticeCon L) where
  bot :=
    { r := Eq
      iseqv := eq_equivalence
      inf := fun h₁ h₂ ↦ congrArg₂ (· ⊓ ·) h₁ h₂
      sup := fun h₁ h₂ ↦ congrArg₂ (· ⊔ ·) h₁ h₂
      inv' := fun h ↦ congrArg inv h }

/-- Evaluation of the diagonal involution lattice congruence $\bot$. -/
@[simp, grind =] lemma bot_apply (x y : L) : (⊥ : InvLatticeCon L) x y ↔ x = y := Iff.rfl

/-- Forgetting the involution compatibility of $\bot$ yields the bottom `LatticeCon`. -/
@[simp, grind =] lemma toLatticeCon_bot : (⊥ : InvLatticeCon L).toLatticeCon = ⊥ := rfl

/-- Top (universal) congruence $\nabla_L$ on an involution lattice $L$. -/
instance instTop : Top (InvLatticeCon L) where
  top :=
    { r := fun _ _ ↦ True
      iseqv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
      inf := fun _ _ ↦ trivial
      sup := fun _ _ ↦ trivial
      inv' := fun _ ↦ trivial }

/-- Evaluation of the universal involution lattice congruence $\top$. -/
@[simp, grind =] lemma top_apply (x y : L) : (⊤ : InvLatticeCon L) x y ↔ True := Iff.rfl

/-- Forgetting the involution compatibility of $\top$ yields the top `LatticeCon`. -/
@[simp, grind =] lemma toLatticeCon_top : (⊤ : InvLatticeCon L).toLatticeCon = ⊤ := rfl

/-- An involution lattice congruence equals $\top$ if and only if it relates all pairs. -/
lemma eq_top_iff {c : InvLatticeCon L} : c = ⊤ ↔ ∀ x y : L, c x y := by
  rw [InvLatticeCon.ext_iff]; simp

/-- On a nontrivial involution lattice, the bottom and top involution congruences are distinct. -/
lemma bot_ne_top [Nontrivial L] : (⊥ : InvLatticeCon L) ≠ ⊤ :=
  fun h ↦ LatticeCon.bot_ne_top (congrArg toLatticeCon h)

/-- A nontrivial involution lattice `L` has at least two distinct involution congruences. -/
instance instNontrivial [Nontrivial L] : Nontrivial (InvLatticeCon L) :=
  ⟨⟨⊥, ⊤, bot_ne_top⟩⟩

/-- Binary intersection of involution lattice congruences. -/
instance instInf : Min (InvLatticeCon L) where
  min c₁ c₂ :=
    { r := fun x y ↦ c₁ x y ∧ c₂ x y
      iseqv :=
        { refl := fun x ↦ ⟨c₁.refl x, c₂.refl x⟩
          symm := fun h ↦ ⟨c₁.symm h.1, c₂.symm h.2⟩
          trans := fun h₁ h₂ ↦ ⟨c₁.trans h₁.1 h₂.1, c₂.trans h₁.2 h₂.2⟩ }
      inf := fun h₁ h₂ ↦ ⟨c₁.map_inf h₁.1 h₂.1, c₂.map_inf h₁.2 h₂.2⟩
      sup := fun h₁ h₂ ↦ ⟨c₁.map_sup h₁.1 h₂.1, c₂.map_sup h₁.2 h₂.2⟩
      inv' := fun h ↦ ⟨c₁.map_inv h.1, c₂.map_inv h.2⟩ }

/-- Evaluation of the binary meet of two involution lattice congruences. -/
@[simp, grind =]
lemma inf_apply (c₁ c₂ : InvLatticeCon L) (x y : L) :
    (c₁ ⊓ c₂) x y ↔ c₁ x y ∧ c₂ x y := Iff.rfl

/-- Arbitrary intersection of involution lattice congruences. -/
instance instInfSet : InfSet (InvLatticeCon L) where
  sInf S :=
    { r := fun x y ↦ ∀ c ∈ S, c x y
      iseqv :=
        { refl := fun x c _ ↦ c.refl x
          symm := fun h c hc ↦ c.symm (h c hc)
          trans := fun h₁ h₂ c hc ↦ c.trans (h₁ c hc) (h₂ c hc) }
      inf := fun h₁ h₂ c hc ↦ c.map_inf (h₁ c hc) (h₂ c hc)
      sup := fun h₁ h₂ c hc ↦ c.map_sup (h₁ c hc) (h₂ c hc)
      inv' := fun h c hc ↦ c.map_inv (h c hc) }

/-- Evaluation of the infimum of a set of involution lattice congruences. -/
@[simp, grind =]
lemma sInf_apply (S : Set (InvLatticeCon L)) (x y : L) :
    sInf S x y ↔ ∀ c ∈ S, c x y := Iff.rfl

/-- `InvLatticeCon` ($\mathrm{Con}_{\mathbb{I}}(L)$) forms a complete lattice under inclusion. -/
instance instCompleteLattice : CompleteLattice (InvLatticeCon L) where
  __ := completeLatticeOfInf (InvLatticeCon L) fun _ ↦
    ⟨fun _ hc _ _ h ↦ h _ hc, fun _ h _ _ hxy _ hc ↦ h hc hxy⟩
  bot := ⊥
  bot_le c _ _ h := h ▸ c.refl _
  top := ⊤
  le_top _ _ _ _ := trivial
  inf := (· ⊓ ·)
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ _ _ h := ⟨h₁ h, h₂ h⟩

end InvLatticeCon

namespace InvLatticeCon

variable {L : Type*} [BoundedInvolutionLattice L]

/-- An involution lattice congruence $\theta \in \mathrm{Con}_{\mathbb{I}}(L)$ on a bounded
involution lattice $L$ is **$0$-separating** ($\theta \in \mathrm{Con}_{\mathbb{I}0}(L)$) if
$0/\theta = \{0\}$, i.e., $(0, x) \in \theta \implies x = 0$ for all $x \in L$. -/
def IsZeroCon (c : InvLatticeCon L) : Prop := c.toLatticeCon.IsZeroCon

/-- The underlying lattice congruence of `c` is $0$-separating if and only if `c` is. -/
lemma toLatticeCon_isZeroCon_iff (c : InvLatticeCon L) :
    c.toLatticeCon.IsZeroCon ↔ c.IsZeroCon := Iff.rfl

/-- Definitional unfolding of `InvLatticeCon.IsZeroCon`. -/
@[simp, grind =]
lemma isZeroCon_iff (c : InvLatticeCon L) :
    c.IsZeroCon ↔ ∀ x : L, c ⊥ x → x = ⊥ := Iff.rfl

/-- An involution lattice congruence $\theta \in \mathrm{Con}_{\mathbb{I}}(L)$ on a bounded
involution lattice $L$ is **$01$-separating** ($\theta \in \mathrm{Con}_{\mathbb{I}01}(L)$) if
$0/\theta = \{0\}$ and $1/\theta = \{1\}$. -/
def IsZeroOneCon (c : InvLatticeCon L) : Prop := c.toLatticeCon.IsZeroOneCon

/-- The underlying lattice congruence of `c` is $01$-separating if and only if `c` is. -/
lemma toLatticeCon_isZeroOneCon_iff (c : InvLatticeCon L) :
    c.toLatticeCon.IsZeroOneCon ↔ c.IsZeroOneCon := Iff.rfl

/-- Definitional unfolding of `InvLatticeCon.IsZeroOneCon`. -/
@[simp, grind =]
lemma isZeroOneCon_iff (c : InvLatticeCon L) :
    c.IsZeroOneCon ↔ (∀ x : L, c ⊥ x → x = ⊥) ∧ (∀ x : L, c ⊤ x → x = ⊤) := Iff.rfl

/-- The diagonal congruence $\Delta_L = \bot \in \mathrm{Con}_{\mathbb{I}}(L)$ is $0$-separating. -/
theorem isZeroCon_bot : (⊥ : InvLatticeCon L).IsZeroCon := LatticeCon.isZeroCon_bot

/-- For any bounded involution lattice $L$, $\mathrm{Con}_{\mathbb{I}01}(L) =
\mathrm{Con}_{\mathbb{I}0}(L)$: an involution lattice congruence separates $0$ and $1$ if and only
if it separates $0$. -/
theorem isZeroOneCon_iff_isZeroCon (c : InvLatticeCon L) :
    c.IsZeroOneCon ↔ c.IsZeroCon := by
  rw [isZeroOneCon_iff, isZeroCon_iff]
  refine ⟨fun h ↦ h.1, fun h0 ↦ ⟨h0, fun x hx ↦ ?_⟩⟩
  have hinv : c ⊥ (inv x) := by simpa using c.map_inv hx
  exact inv_eq_bot_iff.mp (h0 (inv x) hinv)

/-- The universal congruence $\nabla_L = \top \in \mathrm{Con}_{\mathbb{I}}(L)$ on a nontrivial
bounded involution lattice is not $0$-separating. -/
theorem not_isZeroCon_top [Nontrivial L] : ¬ (⊤ : InvLatticeCon L).IsZeroCon :=
  LatticeCon.not_isZeroCon_top

/-- Satisfiability witness for `InvLatticeCon.IsZeroCon` on a nontrivial carrier (`Bool`). -/
theorem exists_isZeroCon :
    ∃ (L : Type) (_ : Nontrivial L) (_ : BoundedInvolutionLattice L) (c : InvLatticeCon L),
      c.IsZeroCon :=
  ⟨Bool, inferInstance, inferInstance, ⊥, isZeroCon_bot⟩

/-- Non-tautology witness for `InvLatticeCon.IsZeroCon` on a nontrivial carrier (`Bool`). -/
theorem exists_not_isZeroCon :
    ∃ (L : Type) (_ : Nontrivial L) (_ : BoundedInvolutionLattice L) (c : InvLatticeCon L),
      ¬ c.IsZeroCon :=
  ⟨Bool, inferInstance, inferInstance, ⊤, not_isZeroCon_top⟩

end InvLatticeCon

end InvolutionLatticeCongruences

section OrthomodularLattices

open InvolutionLattice

/-- An **orthomodular lattice** is a bounded involution lattice in which every element $a$ has
orthocomplement $a'$ ($a \wedge a' = 0$, hence $a \vee a' = 1$) and the orthomodular law
$a \le b \implies b = a \vee (b \wedge a')$ holds for all $a, b \in L$. -/
class OrthomodularLattice (L : Type*) extends BoundedInvolutionLattice L where
  /-- Orthocomplementation: $a \wedge a' = 0$ for all $a \in L$. -/
  inf_inv_self : ∀ a : L, a ⊓ inv a = ⊥
  /-- Orthomodular law: $a \le b \implies b = a \vee (b \wedge a')$ for all $a, b \in L$. -/
  orthomodular : ∀ ⦃a b : L⦄, a ≤ b → b = a ⊔ (b ⊓ inv a)

attribute [simp, grind =] OrthomodularLattice.inf_inv_self

namespace OrthomodularLattice

variable {L : Type*} [OrthomodularLattice L]

/-- In an orthomodular lattice, $a' \wedge a = 0$ for every $a \in L$. -/
@[simp, grind =]
lemma inv_inf_self (a : L) : inv a ⊓ a = ⊥ := by rw [inf_comm, inf_inv_self]

/-- In an orthomodular lattice, $a \vee a' = 1$ for every $a \in L$. -/
@[simp, grind =]
theorem sup_inv_self (a : L) : a ⊔ inv a = ⊤ :=
  sup_inv_eq_top_iff_inf_inv_eq_bot.mpr (inf_inv_self a)

/-- In an orthomodular lattice, $a' \vee a = 1$ for every $a \in L$. -/
@[simp, grind =]
lemma inv_sup_self (a : L) : inv a ⊔ a = ⊤ := by rw [sup_comm, sup_inv_self]

/-- In an orthomodular lattice, $a'$ is a bounded lattice complement of $a$ for every $a \in L$. -/
theorem isCompl_inv (a : L) : IsCompl a (inv a) :=
  isCompl_inv_iff_inf_eq_bot.mpr (inf_inv_self a)

/-- Dual orthomodular law: $a \le b \implies a = b \wedge (a \vee b')$. -/
theorem orthomodular_dual {a b : L} (hab : a ≤ b) :
    a = b ⊓ (a ⊔ inv b) := by
  have hinv := congrArg inv (orthomodular (inv_antitone hab))
  simpa [inv_sup, inv_inf, inf_comm, sup_comm] using hinv

/- Safe global instance: every `OrthomodularLattice` satisfies condition $\textcircled{k}$ since
$a \wedge a' = 0 \le 1 = b \vee b'$, sharing the same `BoundedInvolutionLattice` base. -/
/-- Every orthomodular lattice is a pseudo-Kleene algebra. -/
instance toPseudoKleeneAlgebra : PseudoKleeneAlgebra L where
  kleene_cond _ _ := by simp only [inf_inv_self, sup_inv_self, bot_le]

variable (L) in
/-- Every orthomodular lattice is paraorthomodular. -/
theorem isParaorthomodular : IsParaorthomodular L := by
  intro a b hab hbot
  have hom := orthomodular hab
  rw [inf_comm, hbot, sup_bot_eq] at hom
  exact hom.symm

/-- Every orthomodular lattice whose underlying lattice satisfies the distributive law is a Boolean
algebra with complement $a'$. -/
@[instance_reducible]
def toBooleanAlgebraOfDistribLattice
    (h_distrib : ∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) :
    BooleanAlgebra L where
  __ := (inferInstance : Lattice L)
  __ := (inferInstance : BoundedOrder L)
  le_sup_inf := h_distrib
  compl := inv
  inf_compl_le_bot a := (inf_inv_self a).le
  top_le_sup_compl a := (sup_inv_self a).ge

/-- The complement field of `OrthomodularLattice.toBooleanAlgebraOfDistribLattice` is `inv`. -/
lemma toBooleanAlgebraOfDistribLattice_def
    (h_distrib : ∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) :
    (toBooleanAlgebraOfDistribLattice h_distrib).compl = inv := rfl

/-- Evaluation of the complement in `OrthomodularLattice.toBooleanAlgebraOfDistribLattice`. -/
@[simp]
lemma compl_toBooleanAlgebraOfDistribLattice
    (h_distrib : ∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ (y ⊓ z)) (a : L) :
    @Compl.compl L (toBooleanAlgebraOfDistribLattice h_distrib).toCompl a = inv a := rfl

/-- (**Bruns–Harding**) In an orthomodular lattice $L$, every lattice congruence
$\theta \in \mathrm{Con}(L)$ preserves the involution $\cdot'$: if $(x, y) \in \theta$, then
$(x', y') \in \theta$. -/
theorem latticeCon_inv (c : LatticeCon L) {x y : L} (hxy : c.r x y) :
    c.r (inv x) (inv y) := by
  have h_ord : ∀ {a b : L}, a ≤ b → c.r a b → c.r (inv b) (inv a) := by
    intro a b hab hab_c
    have h1 : c.r (a ⊓ inv a) (b ⊓ inv a) := c.inf hab_c (c.refl (inv a))
    rw [inf_inv_self] at h1
    have h2 : c.r (inv b ⊔ ⊥) (inv b ⊔ (b ⊓ inv a)) := c.sup (c.refl (inv b)) h1
    have hom : inv a = inv b ⊔ (inv a ⊓ inv (inv b)) := orthomodular (inv_antitone hab)
    rw [InvolutionLattice.inv_inv, inf_comm (inv a) b] at hom
    rwa [sup_bot_eq, ← hom] at h2
  have h_inv_ab := h_ord inf_le_sup (c.r_inf_sup_iff.mpr hxy)
  rw [inv_sup, inv_inf] at h_inv_ab
  exact c.r_inf_sup_iff.mp h_inv_ab

/-- Every lattice congruence on an orthomodular lattice $L$ is an involution lattice congruence. -/
def invLatticeConOfLatticeCon (c : LatticeCon L) : InvLatticeCon L where
  toLatticeCon := c
  inv' h := latticeCon_inv c h

/-- Forgetting involution compatibility after `invLatticeConOfLatticeCon` recovers `c`. -/
@[simp, grind =]
lemma toLatticeCon_invLatticeConOfLatticeCon (c : LatticeCon L) :
    (invLatticeConOfLatticeCon c).toLatticeCon = c := rfl

/-- Lifting the underlying lattice congruence of an `InvLatticeCon` recovers `c`. -/
@[simp, grind =]
lemma invLatticeConOfLatticeCon_toLatticeCon (c : InvLatticeCon L) :
    invLatticeConOfLatticeCon c.toLatticeCon = c := rfl

variable (L) in
/-- Canonical order isomorphism $\mathrm{Con}_{\mathbb{I}}(L) \simeq_o \mathrm{Con}(L)$ for an
orthomodular lattice $L$. -/
def invLatticeConOrderIso : InvLatticeCon L ≃o LatticeCon L where
  toFun := InvLatticeCon.toLatticeCon
  invFun := invLatticeConOfLatticeCon
  left_inv := invLatticeConOfLatticeCon_toLatticeCon
  right_inv := toLatticeCon_invLatticeConOfLatticeCon
  map_rel_iff' := Iff.rfl

variable (L) in
/-- The underlying function of `OrthomodularLattice.invLatticeConOrderIso` is
`InvLatticeCon.toLatticeCon`. -/
lemma invLatticeConOrderIso_def :
    (invLatticeConOrderIso L : InvLatticeCon L → LatticeCon L) = InvLatticeCon.toLatticeCon := rfl

/-- Evaluation of `OrthomodularLattice.invLatticeConOrderIso` on an involution congruence. -/
@[simp, grind =]
lemma invLatticeConOrderIso_apply (c : InvLatticeCon L) :
    invLatticeConOrderIso L c = c.toLatticeCon := rfl

/-- Evaluation of the inverse of `OrthomodularLattice.invLatticeConOrderIso` on a lattice
congruence. -/
@[simp, grind =]
lemma invLatticeConOrderIso_symm_apply (c : LatticeCon L) :
    (invLatticeConOrderIso L).symm c = invLatticeConOfLatticeCon c := rfl

end OrthomodularLattice

namespace BooleanAlgebra

/- Safe global instance: every `BooleanAlgebra` is an `OrthomodularLattice` with `inv a := aᶜ`,
sharing the exact same `BoundedInvolutionLattice` base as `BooleanAlgebra.toKleeneLattice`. -/
/-- Every `BooleanAlgebra` is canonically an `OrthomodularLattice` with $a' = a^c$. -/
instance toOrthomodularLattice {A : Type*} [BooleanAlgebra A] :
    OrthomodularLattice A where
  inf_inv_self _ := inf_compl_eq_bot
  orthomodular a b hab := by
    calc
      b = b ⊓ (a ⊔ aᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
      _ = (b ⊓ a) ⊔ (b ⊓ aᶜ) := inf_sup_left b a aᶜ
      _ = a ⊔ (b ⊓ aᶜ) := by rw [inf_eq_right.mpr hab]

end BooleanAlgebra

/-- Satisfiability witness for `OrthomodularLattice` on a nontrivial carrier (`Bool`). -/
theorem OrthomodularLattice.exists_nontrivial :
    ∃ (L : Type) (_ : Nontrivial L), Nonempty (OrthomodularLattice L) :=
  ⟨Bool, inferInstance, ⟨inferInstance⟩⟩

/-- Every element of `HexagonOrtholattice` is orthocomplemented ($x \wedge x' = 0$). -/
theorem HexagonOrtholattice.inf_inv_self (x : HexagonOrtholattice) :
    x ⊓ inv x = ⊥ := by cases x <;> rfl

/-- Non-tautology witness: on the nontrivial orthocomplemented `HexagonOrtholattice` ($O_6$),
the orthomodular law $x \le y \implies y = x \vee (y \wedge x')$ fails for $a < b$. -/
theorem HexagonOrtholattice.not_orthomodular :
    ∃ x y : HexagonOrtholattice, x ≤ y ∧ y ≠ x ⊔ (y ⊓ inv x) :=
  ⟨.a, .b, by decide, by decide⟩

end OrthomodularLattices
