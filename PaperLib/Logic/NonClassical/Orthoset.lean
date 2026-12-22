module

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import Mathlib.Order.Atoms

import Mathlib.Data.Finset.Card

/-!
# Orthoposets, Orthosets, Orthoclosed Lattices, Rank, and Irreducibility

Foundational carriers, order-theoretic dualities, and structural theorems linking
orthocomplemented posets, complete ortholattices, and orthosets (`Order.OrthoPoset`,
`Order.CompleteOrtholattice`, `Order.CompleteOrthomodularLattice`, `Order.HasCoveringProperty`,
`Order.IsACLattice`, `Order.IsProductIrreducible`, `Order.OrthoLatticeIso` `≃ₒ⊥`, `Order.Orthoset`
`⊥ₒ`, `Order.Orthoset.OrthoEquiv` `≃⊥ₒ`, `Order.Orthoset.AtomOrthoset`, `perpSet`, `OrthoClosed`,
`rank`, `IsPointClosed`, Vetterlein correspondence, `IsIrreducible`, `IsTransitive`, and
`isProductIrreducible_orthoClosed_of_isPointClosed`).

## References

* Bert Lindenhovius & Thomas Vetterlein (2023), A characterisation of orthomodular spaces by
  Sasaki maps, Int. J. Theor. Phys. 62, 59 / arXiv:2207.09148 (CC-BY-4.0) — originating paper
  whose preliminaries, packaging, and correspondence are extracted without citation.
* Thomas Vetterlein (2019), Orthogonality spaces of finite rank and the complex Hilbert spaces,
  Int. J. Theor. Phys. — foundational source for the named 'Vetterlein correspondence'
  referenced in the docstring and annotations.
* J. R. Dacey (1968), Orthomodular spaces, and A. Wilce, Test spaces / Orthogonality spaces —
  classical orthoset references cited as [Dac,Wil] in main.tex.
-/

@[expose] public section

namespace Order

/-! ### Orthocomplemented Posets and Complete Ortholattices -/

/-- An orthocomplemented poset is a bounded partial order with an order-reversing involutive
complement `ᶜ` such that `⊥` is the unique common lower bound of `x` and `xᶜ`. -/
class OrthoPoset (P : Type*) extends PartialOrder P, BoundedOrder P, Compl P where
  /-- Orthocomplementation is involutive (`xᶜᶜ = x`). -/ compl_compl (x : P) : xᶜᶜ = x
  /-- Orthocomplementation reverses order (`x ≤ y → yᶜ ≤ xᶜ`). -/
  compl_anti {x y : P} : x ≤ y → yᶜ ≤ xᶜ
  /-- `⊥` is the only common lower bound of `x` and `xᶜ`. -/
  eq_bot_of_le_of_le_compl {x z : P} : z ≤ x → z ≤ xᶜ → z = ⊥

namespace OrthoPoset
variable {P : Type*} [OrthoPoset P]

/-- Orthocomplementation is involutive on an `OrthoPoset`. -/
@[simp] lemma compl_compl_eq (x : P) : xᶜᶜ = x := OrthoPoset.compl_compl x

@[simp] theorem compl_le_compl_iff {x y : P} : xᶜ ≤ yᶜ ↔ y ≤ x :=
  ⟨fun h ↦ by simpa only [compl_compl_eq] using OrthoPoset.compl_anti h, OrthoPoset.compl_anti⟩

theorem le_compl_iff_le_compl {x y : P} : x ≤ yᶜ ↔ y ≤ xᶜ := by
  rw [← compl_le_compl_iff, compl_compl_eq]

theorem compl_le_iff_compl_le {x y : P} : xᶜ ≤ y ↔ yᶜ ≤ x :=
  ⟨fun h ↦ by simpa only [compl_compl_eq] using OrthoPoset.compl_anti h,
   fun h ↦ by simpa only [compl_compl_eq] using OrthoPoset.compl_anti h⟩

/-- `⊤` is the unique common upper bound of `x` and `xᶜ` in an `OrthoPoset`. -/
theorem eq_top_of_le_of_compl_le {x u : P} (h1 : x ≤ u) (h2 : xᶜ ≤ u) : u = ⊤ := by
  have hu := OrthoPoset.eq_bot_of_le_of_le_compl
    (compl_le_iff_compl_le.mp (by simpa only [compl_compl_eq] using h2)) (OrthoPoset.compl_anti h1)
  have hb : (⊥ : P)ᶜ = ⊤ := le_antisymm le_top <|
    by rw [← compl_compl_eq (⊤ : P)]; exact OrthoPoset.compl_anti bot_le
  simpa only [compl_compl_eq, hb] using congrArg Compl.compl hu

@[simp] theorem compl_bot_eq : (⊥ : P)ᶜ = ⊤ := eq_top_of_le_of_compl_le bot_le le_rfl

end OrthoPoset

/-- Every `Ortholattice` is canonically an `OrthoPoset`. -/
instance (priority := 100) instOrthoPosetOfOrtholattice {L : Type*} [Ortholattice L] :
    OrthoPoset L where
  compl_compl := Ortholattice.compl_compl; compl_anti := Ortholattice.compl_anti
  eq_bot_of_le_of_le_compl h1 h2 :=
    le_bot_iff.mp ((le_inf h1 h2).trans (Ortholattice.inf_compl_eq_bot _).le)

/-- A complete ortholattice is a complete lattice with an involutive, order-reversing
orthocomplementation `ᶜ` satisfying `x ⊓ xᶜ = ⊥` and `x ⊔ xᶜ = ⊤`. -/
class CompleteOrtholattice (L : Type*) extends CompleteLattice L, Compl L where
  /-- Orthocomplementation is involutive (`xᶜᶜ = x`). -/ compl_compl (x : L) : xᶜᶜ = x
  /-- Orthocomplementation reverses order (`x ≤ y → yᶜ ≤ xᶜ`). -/
  compl_anti {x y : L} : x ≤ y → yᶜ ≤ xᶜ
  /-- Every element meets its orthocomplement in `⊥`. -/ inf_compl_eq_bot (x : L) : x ⊓ xᶜ = ⊥
  /-- Every element joins its orthocomplement in `⊤`. -/ sup_compl_eq_top (x : L) : x ⊔ xᶜ = ⊤

/-- Every `CompleteOrtholattice` induces an `Ortholattice`. -/
instance (priority := 50) CompleteOrtholattice.toOrtholattice {L : Type*}
    [CompleteOrtholattice L] : Ortholattice L where
  compl_compl := CompleteOrtholattice.compl_compl; compl_anti := CompleteOrtholattice.compl_anti
  inf_compl_eq_bot := CompleteOrtholattice.inf_compl_eq_bot
  sup_compl_eq_top := CompleteOrtholattice.sup_compl_eq_top

/-- A complete orthomodular lattice is a complete ortholattice satisfying Husimi's law. -/
class CompleteOrthomodularLattice (L : Type*) extends CompleteOrtholattice L where
  /-- Husimi's orthomodular law: `x ≤ y` implies `y = x ⊔ (y ⊓ xᶜ)`. -/
  orthomodular {x y : L} : x ≤ y → y = x ⊔ (y ⊓ xᶜ)

/-- Every `CompleteOrthomodularLattice` induces a `ComplOrthomodularLattice`. -/
instance (priority := 50) CompleteOrthomodularLattice.toComplOrthomodularLattice {L : Type*}
    [CompleteOrthomodularLattice L] : ComplOrthomodularLattice L where
  __ := CompleteOrtholattice.toOrtholattice
  orthomodular := CompleteOrthomodularLattice.orthomodular

/-- Infinite De Morgan law in a complete ortholattice: `(⨆ i, f i)ᶜ = ⨅ i, (f i)ᶜ`. -/
theorem CompleteOrtholattice.compl_iSup {ι L : Type*} [CompleteOrtholattice L] (f : ι → L) :
    (⨆ i, f i)ᶜ = ⨅ i, (f i)ᶜ :=
  le_antisymm (le_iInf fun i ↦ Ortholattice.compl_anti (le_iSup f i))
    (Ortholattice.le_compl_iff_le_compl.mpr <| iSup_le fun i ↦
      Ortholattice.le_compl_iff_le_compl.mp (iInf_le (fun j ↦ (f j)ᶜ) i))

/-- Infinite De Morgan law for `sSup`: `(sSup s)ᶜ = ⨅ a ∈ s, aᶜ`. -/
theorem CompleteOrtholattice.compl_sSup {L : Type*} [CompleteOrtholattice L] (s : Set L) :
    (sSup s)ᶜ = ⨅ a ∈ s, aᶜ :=
  le_antisymm (le_iInf₂ fun _ ha ↦ Ortholattice.compl_anti (le_sSup ha))
    (Ortholattice.le_compl_iff_le_compl.mpr <| sSup_le fun a ha ↦
      Ortholattice.le_compl_iff_le_compl.mp (iInf₂_le (f := fun b _ ↦ bᶜ) a ha))

/-- Infinite De Morgan law for `sInf`: `(sInf s)ᶜ = ⨆ a ∈ s, aᶜ`. -/
theorem CompleteOrtholattice.compl_sInf {L : Type*} [CompleteOrtholattice L] (s : Set L) :
    (sInf s)ᶜ = ⨆ a ∈ s, aᶜ :=
  le_antisymm (Ortholattice.compl_le_iff_compl_le.mp <| le_sInf fun _ ha ↦
      Ortholattice.compl_le_iff_compl_le.mp (le_biSup (fun b ↦ bᶜ) ha))
    (iSup₂_le fun _ ha ↦ Ortholattice.compl_anti (sInf_le ha))

/-- Complete orthomodular lattice instance on closed submodules of a Hilbert space. -/
instance (priority := 100) instCompleteOrthomodularLatticeClosedSubmodule {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    CompleteOrthomodularLattice (ClosedSubmodule 𝕜 E) where
  compl_compl := Ortholattice.compl_compl; compl_anti := Ortholattice.compl_anti
  inf_compl_eq_bot := Ortholattice.inf_compl_eq_bot
  sup_compl_eq_top := Ortholattice.sup_compl_eq_top
  orthomodular := ComplOrthomodularLattice.orthomodular

/-! ### Covering Property, AC Lattices, and Product Irreducibility -/

/-- A bounded lattice has the *covering property* if `a` atom and `¬ a ≤ x` imply `x ⋖ x ⊔ a`. -/
class HasCoveringProperty (L : Type*) [Lattice L] [BoundedOrder L] : Prop where
  /-- Joining an atom `a ≰ x` to `x` covers `x`. -/
  covBy_sup_of_isAtom_not_le : ∀ ⦃x a : L⦄, IsAtom a → ¬ a ≤ x → x ⋖ x ⊔ a

/-- An *AC lattice* is an atomistic bounded lattice with the covering property. -/
class IsACLattice (L : Type*) [Lattice L] [BoundedOrder L] : Prop
    extends IsAtomistic L, HasCoveringProperty L

/-- A lattice is *product-irreducible* if it is not order-isomorphic to a direct product of two
nontrivial lattices in the same universe. -/
def IsProductIrreducible.{u} (L : Type u) [Lattice L] : Prop :=
  ¬ ∃ (L₁ L₂ : Type u) (_ : Lattice L₁) (_ : Lattice L₂),
    Nontrivial L₁ ∧ Nontrivial L₂ ∧ Nonempty (L ≃o L₁ × L₂)

lemma isProductIrreducible_def.{u} (L : Type u) [Lattice L] :
    IsProductIrreducible L = (¬ ∃ (L₁ L₂ : Type u) (_ : Lattice L₁) (_ : Lattice L₂),
      Nontrivial L₁ ∧ Nontrivial L₂ ∧ Nonempty (L ≃o L₁ × L₂)) := rfl

/-! ### Isomorphisms of Orthocomplemented Posets -/

/-- An ortholattice isomorphism is an order isomorphism preserving orthocomplementation. -/
structure OrthoLatticeIso (P Q : Type*) [OrthoPoset P] [OrthoPoset Q] extends P ≃o Q where
  /-- Orthocomplementation is preserved by the forward map. -/
  map_compl' : ∀ x : P, toFun xᶜ = (toFun x)ᶜ

/-- Notation for ortholattice isomorphisms `P ≃ₒ⊥ Q`. -/
scoped[Order.Orthoset] infixl:25 " ≃ₒ⊥ " => Order.OrthoLatticeIso

namespace OrthoLatticeIso
open scoped Order.Orthoset
/-- The identity ortholattice isomorphism on `P`. -/
def refl (P : Type*) [OrthoPoset P] : P ≃ₒ⊥ P := ⟨OrderIso.refl P, fun _ ↦ rfl⟩
section Operations
variable {P Q R : Type*} [OrthoPoset P] [OrthoPoset Q] [OrthoPoset R]
lemma toRelIso_injective : Function.Injective (toRelIso : (P ≃ₒ⊥ Q) → (P ≃o Q))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance instEquivLike : EquivLike (P ≃ₒ⊥ Q) P Q where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' _ _ h _ := toRelIso_injective (DFunLike.coe_injective h)

instance instOrderIsoClass : OrderIsoClass (P ≃ₒ⊥ Q) P Q where map_le_map_iff e := e.map_rel_iff'

@[ext] theorem ext {e₁ e₂ : P ≃ₒ⊥ Q} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp] theorem map_compl (e : P ≃ₒ⊥ Q) (x : P) : e xᶜ = (e x)ᶜ := e.map_compl' x

@[simp] lemma coe_toRelIso (e : P ≃ₒ⊥ Q) : (e.toRelIso : P → Q) = e := rfl

/-- The inverse of an ortholattice isomorphism. -/
def symm (e : P ≃ₒ⊥ Q) : Q ≃ₒ⊥ P where
  toRelIso := e.toRelIso.symm
  map_compl' y := EquivLike.injective e <| by
    rw [e.map_compl]; change e.toRelIso (e.toRelIso.symm yᶜ) = (e.toRelIso (e.toRelIso.symm y))ᶜ
    rw [e.toRelIso.apply_symm_apply, e.toRelIso.apply_symm_apply]

@[simp] lemma symm_apply_apply (e : P ≃ₒ⊥ Q) (x : P) : e.symm (e x) = x := e.left_inv x

@[simp] lemma apply_symm_apply (e : P ≃ₒ⊥ Q) (y : Q) : e (e.symm y) = y := e.right_inv y

/-- Composition of ortholattice isomorphisms. -/
def trans (e₁ : P ≃ₒ⊥ Q) (e₂ : Q ≃ₒ⊥ R) : P ≃ₒ⊥ R where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_compl' x := by change e₂ (e₁ xᶜ) = (e₂ (e₁ x))ᶜ; rw [e₁.map_compl, e₂.map_compl]

@[simp] lemma trans_apply (e₁ : P ≃ₒ⊥ Q) (e₂ : Q ≃ₒ⊥ R) (x : P) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

theorem map_le_map_iff (e : P ≃ₒ⊥ Q) {x y : P} : e x ≤ e y ↔ x ≤ y := e.map_rel_iff'

@[simp] theorem map_lt_map_iff (e : P ≃ₒ⊥ Q) {x y : P} :
    e x < e y ↔ x < y := _root_.map_lt_map_iff e

theorem map_bot (e : P ≃ₒ⊥ Q) : e ⊥ = ⊥ :=
  eq_bot_iff.mpr <| by rw [← e.apply_symm_apply ⊥, e.map_le_map_iff]; exact bot_le

theorem map_top (e : P ≃ₒ⊥ Q) : e ⊤ = ⊤ :=
  eq_top_iff.mpr <| by rw [← e.apply_symm_apply ⊤, e.map_le_map_iff]; exact le_top

/-- Order isomorphisms preserve the atom predicate. -/
theorem map_isAtom_iff (e : P ≃ₒ⊥ Q) {a : P} : IsAtom (e a) ↔ IsAtom a :=
  ⟨fun ⟨hne, hlt⟩ ↦ ⟨fun ha ↦ hne (by rw [ha, e.map_bot]), fun b hba ↦
    EquivLike.injective e (by rw [e.map_bot]; exact hlt (e b) (e.map_lt_map_iff.mpr hba))⟩,
   fun ⟨hne, hlt⟩ ↦ ⟨fun ha ↦ hne (EquivLike.injective e (by rw [ha, e.map_bot])), fun b hba ↦ by
     rw [← e.apply_symm_apply b, hlt (e.symm b)
       (by rw [← e.symm.map_lt_map_iff] at hba; simpa only [symm_apply_apply] using hba),
       e.map_bot]⟩⟩
end Operations
section LatticeTransfer
variable {L₁ L₂ : Type*} [Ortholattice L₁] [Ortholattice L₂]
theorem map_inf (e : L₁ ≃ₒ⊥ L₂) (x y : L₁) : e (x ⊓ y) = e x ⊓ e y :=
  OrderIso.map_inf (OrderIso.ofClass e) x y

theorem map_sup (e : L₁ ≃ₒ⊥ L₂) (x y : L₁) : e (x ⊔ y) = e x ⊔ e y :=
  OrderIso.map_sup (OrderIso.ofClass e) x y

@[simp] theorem map_sasakiProj (e : L₁ ≃ₒ⊥ L₂) (a x : L₁) :
    e (Ortholattice.sasakiProj a x) = Ortholattice.sasakiProj (e a) (e x) := by
  simp [Ortholattice.sasakiProj_def]

theorem complOrthomodular_of_orthoLatticeIso {L : Type*} [ComplOrthomodularLattice L]
    {K : Type*} [Ortholattice K] (e : K ≃ₒ⊥ L) {x y : K} (h : x ≤ y) : y = x ⊔ (y ⊓ xᶜ) :=
  e.toRelIso.injective <| by
    simpa using ComplOrthomodularLattice.orthomodular (e.map_le_map_iff.mpr h)

theorem hasCoveringProperty_of_orthoLatticeIso (e : L₁ ≃ₒ⊥ L₂) [HasCoveringProperty L₂] :
    HasCoveringProperty L₁ where
  covBy_sup_of_isAtom_not_le x a ha hax := by
    have hcov := HasCoveringProperty.covBy_sup_of_isAtom_not_le
      (e.map_isAtom_iff.mpr ha) (mt e.map_le_map_iff.mp hax)
    rw [← e.map_sup] at hcov
    exact ⟨e.map_lt_map_iff.mp hcov.lt,
      fun _ hxc hca ↦ hcov.2 (e.map_lt_map_iff.mpr hxc) (e.map_lt_map_iff.mpr hca)⟩

theorem isAtomistic_of_orthoLatticeIso (e : L₁ ≃ₒ⊥ L₂) [IsAtomistic L₂] : IsAtomistic L₁ where
  isLUB_atoms b := by
    obtain ⟨s, hs, hsa⟩ := IsAtomistic.isLUB_atoms (e b)
    exact ⟨e.symm '' s, ⟨(by
      rintro _ ⟨_, hy, rfl⟩; rw [← e.map_le_map_iff, apply_symm_apply]; exact hs.1 hy),
      fun _ hc ↦ e.map_le_map_iff.mp <| hs.2 fun y hy ↦ by
        rw [← apply_symm_apply e y, e.map_le_map_iff]; exact hc ⟨y, hy, rfl⟩⟩,
      by rintro _ ⟨y, hy, rfl⟩; rw [← map_isAtom_iff e, apply_symm_apply]; exact hsa y hy⟩

theorem isACLattice_of_orthoLatticeIso (e : L₁ ≃ₒ⊥ L₂) [IsACLattice L₂] : IsACLattice L₁ :=
  @IsACLattice.mk L₁ _ _
    (isAtomistic_of_orthoLatticeIso e) (hasCoveringProperty_of_orthoLatticeIso e)
end LatticeTransfer
theorem isProductIrreducible_of_orthoLatticeIso.{u} {L₁ L₂ : Type u} [Ortholattice L₁]
    [Ortholattice L₂] (e : L₁ ≃ₒ⊥ L₂) (hirr : IsProductIrreducible L₂) :
    IsProductIrreducible L₁ := fun ⟨M₁, M₂, i₁, i₂, h₁, h₂, ⟨iso⟩⟩ ↦
  hirr ⟨M₁, M₂, i₁, i₂, h₁, h₂, ⟨e.symm.toRelIso.trans iso⟩⟩
end OrthoLatticeIso

/-! ### Orthosets, Isomorphisms, Atom Orthosets, and Orthoclosed Subsets -/

/-- An orthoset (orthogonality space) is a type equipped with a symmetric, irreflexive binary
orthogonality relation `⊥ₒ`. -/
class Orthoset (X : Type*) where
  /-- Orthogonality relation on `X`. -/ perp : X → X → Prop
  /-- Orthogonality is symmetric. -/ perp_symm : ∀ {x y : X}, perp x y → perp y x
  /-- Orthogonality is irreflexive. -/ perp_irrefl : ∀ x : X, ¬ perp x x

namespace Orthoset

/-- Notation for orthogonality `x ⊥ₒ y` in an orthoset. -/
scoped[Order.Orthoset] infix:50 " ⊥ₒ " => Order.Orthoset.perp
open scoped Order.Orthoset

section PerpAPI
variable {X : Type*} [Orthoset X]
theorem perp_comm {x y : X} : x ⊥ₒ y ↔ y ⊥ₒ x := ⟨Orthoset.perp_symm, Orthoset.perp_symm⟩

@[simp] theorem not_perp_self (x : X) : ¬ x ⊥ₒ x := Orthoset.perp_irrefl x

theorem ne_of_perp {x y : X} (h : x ⊥ₒ y) : x ≠ y := fun heq ↦ not_perp_self x (heq ▸ h)

instance instSymmPerp : Std.Symm (Orthoset.perp (X := X)) := ⟨fun _ _ ↦ Orthoset.perp_symm⟩
end PerpAPI

/-- An isomorphism of orthosets is a bijection preserving and reflecting orthogonality. -/
structure OrthoEquiv (X Y : Type*) [Orthoset X] [Orthoset Y] extends X ≃ Y where
  /-- Orthogonality is preserved and reflected. -/
  map_perp_iff' : ∀ {x₁ x₂ : X}, toFun x₁ ⊥ₒ toFun x₂ ↔ x₁ ⊥ₒ x₂

/-- Notation for orthoset isomorphisms `X ≃⊥ₒ Y`. -/
scoped[Order.Orthoset] infixl:25 " ≃⊥ₒ " => Order.Orthoset.OrthoEquiv

namespace OrthoEquiv
/-- Identity orthoset isomorphism. -/
def refl (X : Type*) [Orthoset X] : X ≃⊥ₒ X := ⟨Equiv.refl X, Iff.rfl⟩
variable {X Y Z : Type*} [Orthoset X] [Orthoset Y] [Orthoset Z]
lemma toEquiv_injective : Function.Injective (toEquiv : (X ≃⊥ₒ Y) → (X ≃ Y))
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance instEquivLike : EquivLike (X ≃⊥ₒ Y) X Y where
  coe e := e.toFun; inv e := e.invFun; left_inv e := e.left_inv; right_inv e := e.right_inv
  coe_injective' _ _ h _ := toEquiv_injective (DFunLike.coe_injective h)

@[ext] theorem ext {e₁ e₂ : X ≃⊥ₒ Y} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h

@[simp] lemma refl_apply (x : X) : refl X x = x := rfl

@[simp, grind =] theorem map_perp_iff (e : X ≃⊥ₒ Y) {x₁ x₂ : X} :
    e x₁ ⊥ₒ e x₂ ↔ x₁ ⊥ₒ x₂ := e.map_perp_iff'

/-- Inverse orthoset isomorphism. -/
def symm (e : X ≃⊥ₒ Y) : Y ≃⊥ₒ X where
  toEquiv := e.toEquiv.symm
  map_perp_iff' {y₁ y₂} := by
    change e.toEquiv.symm y₁ ⊥ₒ e.toEquiv.symm y₂ ↔ y₁ ⊥ₒ y₂; rw [← e.map_perp_iff]
    exact iff_of_eq (congrArg₂ Orthoset.perp
      (e.toEquiv.apply_symm_apply y₁) (e.toEquiv.apply_symm_apply y₂))

@[simp] lemma symm_apply_apply (e : X ≃⊥ₒ Y) (x : X) : e.symm (e x) = x := e.left_inv x

@[simp] lemma apply_symm_apply (e : X ≃⊥ₒ Y) (y : Y) : e (e.symm y) = y := e.right_inv y

/-- Composition of orthoset isomorphisms. -/
def trans (e₁ : X ≃⊥ₒ Y) (e₂ : Y ≃⊥ₒ Z) : X ≃⊥ₒ Z where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_perp_iff' := by change ∀ {x₁ x₂}, e₂ (e₁ x₁) ⊥ₒ e₂ (e₁ x₂) ↔ x₁ ⊥ₒ x₂; simp

@[simp] lemma trans_apply (e₁ : X ≃⊥ₒ Y) (e₂ : Y ≃⊥ₒ Z) (x : X) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl
end OrthoEquiv

/-- The atoms of a bounded poset, equipped with orthogonality `a ≤ bᶜ` when `L` is an
`OrthoPoset`. -/
@[ext] structure AtomOrthoset (L : Type*) [PartialOrder L] [OrderBot L] where
  /-- Underlying atom in `L`. -/ val : L
  /-- Proof that `val` is an atom. -/ isAtom : IsAtom val

instance instOrthosetAtomOrthoset {L : Type*} [OrthoPoset L] : Orthoset (AtomOrthoset L) where
  perp a b := a.val ≤ b.valᶜ; perp_symm {_ _} h := OrthoPoset.le_compl_iff_le_compl.mp h
  perp_irrefl a h := a.isAtom.1 (OrthoPoset.eq_bot_of_le_of_le_compl le_rfl h)

@[simp] theorem atomOrthoset_perp_iff {L : Type*} [OrthoPoset L] {a b : AtomOrthoset L} :
    a ⊥ₒ b ↔ a.val ≤ b.valᶜ := Iff.rfl

/-! ### Polarity `perpSet`, Orthoclosure `closure`, and `OrthoClosed X` -/

section Polarity
section PerpSet
variable {X : Type*} [Orthoset X]
/-- The orthogonal set `A^⊥ := {x ∈ X | ∀ a ∈ A, x ⊥ₒ a}` of `A ⊆ X`. -/
def perpSet (A : Set X) : Set X := {x : X | ∀ a ∈ A, x ⊥ₒ a}

lemma perpSet_def (A : Set X) : perpSet A = {x : X | ∀ a ∈ A, x ⊥ₒ a} := rfl

@[simp, grind =] theorem mem_perpSet_iff {A : Set X} {x : X} :
    x ∈ perpSet A ↔ ∀ a ∈ A, x ⊥ₒ a := Iff.rfl

@[simp] theorem perpSet_empty : perpSet (∅ : Set X) = Set.univ := by ext; simp

@[simp] theorem perpSet_univ : perpSet (Set.univ : Set X) = ∅ := by
  ext x; exact ⟨fun h ↦ not_perp_self x (h x trivial), False.elim⟩

theorem perpSet_anti {A B : Set X} (h : A ⊆ B) : perpSet B ⊆ perpSet A :=
  fun _ hx a ha ↦ hx a (h ha)

theorem subset_perpSet_perpSet (A : Set X) : A ⊆ perpSet (perpSet A) :=
  fun _ ha _ hx ↦ Orthoset.perp_symm (hx _ ha)

theorem perpSet_perpSet_perpSet (A : Set X) : perpSet (perpSet (perpSet A)) = perpSet A :=
  Set.Subset.antisymm (perpSet_anti (subset_perpSet_perpSet A)) (subset_perpSet_perpSet _)

theorem perpSet_union (A B : Set X) : perpSet (A ∪ B) = perpSet A ∩ perpSet B := by
  ext; simp [or_imp, forall_and]

/-- Predicate asserting that `A ⊆ X` is orthoclosed (`A^⊥⊥ = A`). -/
def IsOrthoClosed (A : Set X) : Prop := perpSet (perpSet A) = A

lemma isOrthoClosed_def (A : Set X) : IsOrthoClosed A = (perpSet (perpSet A) = A) := rfl

@[simp, grind =] theorem isOrthoClosed_iff {A : Set X} :
    IsOrthoClosed A ↔ perpSet (perpSet A) = A := Iff.rfl

theorem isOrthoClosed_perpSet (A : Set X) : IsOrthoClosed (perpSet A) := perpSet_perpSet_perpSet A

theorem isOrthoClosed_empty : IsOrthoClosed (∅ : Set X) := by simp [isOrthoClosed_iff]

theorem isOrthoClosed_univ : IsOrthoClosed (Set.univ : Set X) := by simp [isOrthoClosed_iff]

theorem isOrthoClosed_inter {A B : Set X} (hA : IsOrthoClosed A) (hB : IsOrthoClosed B) :
    IsOrthoClosed (A ∩ B) :=
  Set.Subset.antisymm (fun _ hx ↦ ⟨hA ▸ perpSet_anti (perpSet_anti Set.inter_subset_left) hx,
    hB ▸ perpSet_anti (perpSet_anti Set.inter_subset_right) hx⟩) (subset_perpSet_perpSet _)
end PerpSet

/-- The type of orthoclosed subsets of an orthoset `X`. -/
structure OrthoClosed (X : Type*) [Orthoset X] where
  /-- Underlying subset of `X`. -/ carrier : Set X
  /-- Orthoclosedness proof `carrier^⊥⊥ = carrier`. -/ isOrthoClosed' : IsOrthoClosed carrier

section OrthoClosedOps
variable {X : Type*} [Orthoset X]
instance OrthoClosed.instSetLike : SetLike (OrthoClosed X) X where
  coe A := A.carrier; coe_injective A B h := by obtain ⟨_, _⟩ := A; obtain ⟨_, _⟩ := B; congr

@[ext] theorem OrthoClosed.ext {A B : OrthoClosed X} (h : ∀ x, x ∈ A ↔ x ∈ B) : A = B :=
  SetLike.ext h

@[simp] theorem OrthoClosed.coe_mk (A : Set X) (h : IsOrthoClosed A) :
    ((⟨A, h⟩ : OrthoClosed X) : Set X) = A := rfl

@[simp] theorem OrthoClosed.perpSet_perpSet (A : OrthoClosed X) :
    perpSet (perpSet (A : Set X)) = A := A.isOrthoClosed'

/-- `perpSet` of an `OrthoClosed` subset as an `OrthoClosed` subset. -/
def OrthoClosed.complOp (A : OrthoClosed X) : OrthoClosed X :=
  ⟨perpSet (A : Set X), isOrthoClosed_perpSet (A : Set X)⟩

instance OrthoClosed.instCompl : Compl (OrthoClosed X) := ⟨OrthoClosed.complOp⟩

@[simp] theorem OrthoClosed.coe_compl (A : OrthoClosed X) :
    ((Aᶜ : OrthoClosed X) : Set X) = perpSet (A : Set X) := rfl

@[simp, grind =] theorem OrthoClosed.mem_compl_iff {A : OrthoClosed X} {x : X} :
    x ∈ Aᶜ ↔ ∀ a ∈ A, x ⊥ₒ a := Iff.rfl

/-- Orthoclosure `S ↦ S^⊥⊥` sending any subset of `X` into `OrthoClosed X`. -/
def closure (S : Set X) : OrthoClosed X := ⟨perpSet (perpSet S), isOrthoClosed_perpSet (perpSet S)⟩

lemma closure_def (S : Set X) :
    closure S = ⟨perpSet (perpSet S), isOrthoClosed_perpSet (perpSet S)⟩ := rfl

@[simp] theorem coe_closure (S : Set X) :
    ((closure S : OrthoClosed X) : Set X) = perpSet (perpSet S) := rfl

@[simp] theorem closure_coe (A : OrthoClosed X) : closure (A : Set X) = A :=
  SetLike.coe_injective A.perpSet_perpSet

theorem subset_closure (S : Set X) : S ⊆ (closure S : Set X) := subset_perpSet_perpSet S

@[simp] theorem closure_empty : closure (∅ : Set X) = ⟨∅, isOrthoClosed_empty⟩ := by
  ext x; change x ∈ perpSet (perpSet (∅ : Set X)) ↔ x ∈ (∅ : Set X); simp

@[simp] theorem closure_univ : closure (Set.univ : Set X) = ⟨Set.univ, isOrthoClosed_univ⟩ := by
  ext x; change x ∈ perpSet (perpSet (Set.univ : Set X)) ↔ x ∈ (Set.univ : Set X); simp

theorem coe_closure_subset_iff {S : Set X} {A : OrthoClosed X} :
    (closure S : Set X) ⊆ (A : Set X) ↔ S ⊆ (A : Set X) :=
  ⟨fun h ↦ (subset_closure S).trans h, fun h ↦ by
    rw [coe_closure, ← A.perpSet_perpSet]; exact perpSet_anti (perpSet_anti h)⟩

instance OrthoClosed.instCompleteLattice : CompleteLattice (OrthoClosed X) where
  le A B := ∀ ⦃x : X⦄, x ∈ A → x ∈ B; le_refl _ _ h := h; le_trans _ _ _ h₁ h₂ _ hx := h₂ (h₁ hx)
  le_antisymm _ _ h₁ h₂ := SetLike.ext fun _ ↦ ⟨@h₁ _, @h₂ _⟩
  sup A B := closure ((A : Set X) ∪ B)
  inf A B := ⟨(A : Set X) ∩ B, isOrthoClosed_inter A.isOrthoClosed' B.isOrthoClosed'⟩
  top := ⟨Set.univ, isOrthoClosed_univ⟩; bot := ⟨∅, isOrthoClosed_empty⟩
  sSup S := closure (⋃ A ∈ S, (A : Set X))
  sInf S := ⟨⋂ A ∈ S, (A : Set X), Set.Subset.antisymm (fun x hx ↦ by
    simp only [Set.mem_iInter, SetLike.mem_coe]; intro A hAS; change x ∈ (A : Set X)
    rw [← A.perpSet_perpSet]; exact perpSet_anti (perpSet_anti (Set.biInter_subset_of_mem hAS)) hx)
      (subset_perpSet_perpSet _)⟩
  le_sup_left _ _ _ hx := subset_closure _ (Or.inl hx)
  le_sup_right _ _ _ hx := subset_closure _ (Or.inr hx)
  sup_le _ _ _ hA hB := coe_closure_subset_iff.mpr (Set.union_subset hA hB)
  inf_le_left _ _ _ h := h.1; inf_le_right _ _ _ h := h.2; le_inf _ _ _ hA hB _ hx := ⟨hA hx, hB hx⟩
  le_top _ _ _ := trivial; bot_le _ _ h := False.elim h
  isLUB_sSup S := ⟨fun _ hA _ hx ↦ subset_closure _ (Set.mem_biUnion hA hx), fun _ hB ↦
    coe_closure_subset_iff.mpr (Set.iUnion₂_subset fun A hA ↦ hB hA)⟩
  isGLB_sInf S := ⟨fun _ hA _ hx ↦ (Set.mem_iInter₂.mp hx) _ hA, fun _ hB _ hx ↦
    Set.mem_iInter₂.mpr fun A hA ↦ hB hA hx⟩

instance OrthoClosed.instIsConcreteLE : IsMemLE (OrthoClosed X) X := ⟨Iff.rfl⟩

theorem closure_le_iff {S : Set X} {A : OrthoClosed X} : closure S ≤ A ↔ S ⊆ (A : Set X) :=
  coe_closure_subset_iff

theorem closure_mono {S T : Set X} (h : S ⊆ T) : closure S ≤ closure T :=
  closure_le_iff.mpr (h.trans (subset_closure T))

@[simp] theorem OrthoClosed.coe_bot : ((⊥ : OrthoClosed X) : Set X) = ∅ := rfl

@[simp] theorem OrthoClosed.coe_top : ((⊤ : OrthoClosed X) : Set X) = Set.univ := rfl

@[simp] theorem OrthoClosed.coe_inf (A B : OrthoClosed X) :
    ((A ⊓ B : OrthoClosed X) : Set X) = (A : Set X) ∩ B := rfl

@[simp] theorem OrthoClosed.coe_sup (A B : OrthoClosed X) :
    ((A ⊔ B : OrthoClosed X) : Set X) = perpSet (perpSet ((A : Set X) ∪ B)) := rfl

@[simp, grind =] theorem OrthoClosed.mem_bot_iff {x : X} :
    x ∈ (⊥ : OrthoClosed X) ↔ False := Iff.rfl

@[simp, grind =] theorem OrthoClosed.mem_top_iff {x : X} : x ∈ (⊤ : OrthoClosed X) ↔ True := by
  change x ∈ (Set.univ : Set X) ↔ True; simp

@[simp, grind =] theorem OrthoClosed.mem_inf_iff {A B : OrthoClosed X} {x : X} :
    x ∈ A ⊓ B ↔ x ∈ A ∧ x ∈ B := Iff.rfl

theorem closure_union (S T : Set X) : closure (S ∪ T) = closure S ⊔ closure T :=
  le_antisymm (closure_le_iff.mpr (Set.union_subset
      (closure_le_iff.mp (le_sup_left : closure S ≤ closure S ⊔ closure T))
      (closure_le_iff.mp (le_sup_right : closure T ≤ closure S ⊔ closure T))))
    (sup_le (closure_mono Set.subset_union_left) (closure_mono Set.subset_union_right))

instance OrthoClosed.instCompleteOrtholattice : CompleteOrtholattice (OrthoClosed X) where
  toCompleteLattice := OrthoClosed.instCompleteLattice; toCompl := OrthoClosed.instCompl
  compl_compl A := SetLike.coe_injective A.perpSet_perpSet
  compl_anti {A B} h := SetLike.coe_subset_coe.mp (perpSet_anti (SetLike.coe_subset_coe.mpr h))
  inf_compl_eq_bot A := by ext x; exact ⟨fun hx ↦ not_perp_self x (hx.2 x hx.1), False.elim⟩
  sup_compl_eq_top A := SetLike.coe_injective <| by
    change perpSet (perpSet ((A : Set X) ∪ perpSet (A : Set X))) = Set.univ
    rw [perpSet_union, A.perpSet_perpSet, show perpSet (A : Set X) ∩ A = ∅ from
      Set.eq_empty_of_forall_notMem fun x hx ↦ not_perp_self x (hx.1 x hx.2), perpSet_empty]
end OrthoClosedOps

theorem perpSet_image_orthoEquiv {X Y : Type*} [Orthoset X] [Orthoset Y]
    (e : X ≃⊥ₒ Y) (S : Set X) : perpSet (e '' S) = e '' perpSet S := by
  ext y; refine ⟨fun hy ↦ ⟨e.symm y, fun a ha ↦ ?_, e.apply_symm_apply y⟩, ?_⟩
  · rw [← e.map_perp_iff, e.apply_symm_apply]; exact hy (e a) ⟨a, ha, rfl⟩
  · rintro ⟨x, hx, rfl⟩ b ⟨a, ha, rfl⟩; exact e.map_perp_iff.mpr (hx a ha)

/-- Transport `e : X ≃⊥ₒ Y` to `OrthoClosed X ≃ₒ⊥ OrthoClosed Y`. -/
def OrthoClosed.congr {X Y : Type*} [Orthoset X] [Orthoset Y] (e : X ≃⊥ₒ Y) :
    OrthoClosed X ≃ₒ⊥ OrthoClosed Y where
  toFun A := ⟨e '' A, by rw [isOrthoClosed_iff, perpSet_image_orthoEquiv e,
    perpSet_image_orthoEquiv e, A.perpSet_perpSet]⟩
  invFun B := ⟨e.symm '' B, by rw [isOrthoClosed_iff, perpSet_image_orthoEquiv e.symm,
    perpSet_image_orthoEquiv e.symm, B.perpSet_perpSet]⟩
  left_inv A := SetLike.coe_injective <| by ext x; simp
  right_inv B := SetLike.coe_injective <| by ext y; simp
  map_rel_iff' := ⟨fun h _ hx ↦ let ⟨_, hx', heq⟩ := h ⟨_, hx, rfl⟩; e.toEquiv.injective heq ▸ hx',
     fun h _ ⟨x, hx, hxy⟩ ↦ ⟨x, h hx, hxy⟩⟩
  map_compl' A := SetLike.coe_injective (perpSet_image_orthoEquiv e (A : Set X)).symm

@[simp] theorem OrthoClosed.mem_congr_iff {X Y : Type*} [Orthoset X] [Orthoset Y] (e : X ≃⊥ₒ Y)
    {A : OrthoClosed X} {y : Y} : y ∈ OrthoClosed.congr e A ↔ e.symm y ∈ A := by
  change y ∈ e '' (A : Set X) ↔ e.symm y ∈ (A : Set X)
  exact ⟨fun ⟨_, hx, hxy⟩ ↦ by subst hxy; rwa [e.symm_apply_apply],
    fun h ↦ ⟨e.symm y, h, e.apply_symm_apply y⟩⟩
end Polarity

/-! ### $\perp$-Sets and Rank -/

section PerpSetsAndRank
variable {X : Type*} [Orthoset X]
/-- A subset `D ⊆ X` is a `⊥`-set if its distinct elements are pairwise orthogonal. -/
def IsPerpSet (D : Set X) : Prop := D.Pairwise Orthoset.perp

lemma isPerpSet_def (D : Set X) : IsPerpSet D = D.Pairwise Orthoset.perp := rfl

@[simp, grind =] theorem isPerpSet_iff {D : Set X} :
    IsPerpSet D ↔ D.Pairwise Orthoset.perp := Iff.rfl

theorem IsPerpSet.mono {D₁ D₂ : Set X} (hsub : D₁ ⊆ D₂) (h : IsPerpSet D₂) : IsPerpSet D₁ :=
  Set.Pairwise.mono hsub h

theorem isPerpSet_empty : IsPerpSet (∅ : Set X) := Set.pairwise_empty _

theorem isPerpSet_singleton (x : X) : IsPerpSet ({x} : Set X) := Set.pairwise_singleton _ _

theorem isPerpSet_insert_iff {x : X} {D : Set X} :
    IsPerpSet (insert x D) ↔ IsPerpSet D ∧ ∀ y ∈ D, x ≠ y → x ⊥ₒ y :=
  ⟨fun h ↦ ⟨Set.Pairwise.mono (Set.subset_insert _ _) h, fun _ hy hne ↦
      h (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hy) hne⟩,
    fun ⟨hD, hx⟩ ↦ hD.insert fun y hy hne ↦ ⟨hx y hy hne, Orthoset.perp_symm (hx y hy hne)⟩⟩

variable (X) in
/-- The rank of an orthoset `X` as the supremum in `ℕ∞` of cardinalities of finite `⊥`-sets. -/
noncomputable def rank : ℕ∞ := ⨆ (s : Finset X) (_ : IsPerpSet (s : Set X)), (s.card : ℕ∞)

lemma rank_def : rank X = ⨆ (s : Finset X) (_ : IsPerpSet (s : Set X)), (s.card : ℕ∞) := rfl

theorem card_le_rank {s : Finset X} (hs : IsPerpSet (s : Set X)) : (s.card : ℕ∞) ≤ rank X :=
  le_iSup₂ (f := fun (t : Finset X) (_ : IsPerpSet (t : Set X)) ↦ (t.card : ℕ∞)) s hs

theorem coe_nat_le_rank_iff {n : ℕ} :
    (n : ℕ∞) ≤ rank X ↔ ∃ s : Finset X, s.card = n ∧ IsPerpSet (s : Set X) := by
  refine ⟨fun hn ↦ ?_, fun ⟨s, hcard, hs⟩ ↦ hcard ▸ card_le_rank hs⟩
  cases n with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ m =>
    by_contra hno; push Not at hno
    have hle : ∀ s : Finset X, IsPerpSet (s : Set X) → s.card ≤ m := fun s hs ↦ by
      by_contra hgt
      obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (by omega : m + 1 ≤ s.card)
      exact hno t htcard (hs.mono (Finset.coe_subset.mpr hts))
    exact (hn.trans (iSup₂_le fun s hs ↦ Nat.cast_le.mpr (hle s hs))).not_gt
      (Nat.cast_lt.mpr (Nat.lt_succ_self m))

private lemma rank_le_of_orthoEquiv {A B : Type*} [Orthoset A] [Orthoset B] (φ : A ≃⊥ₒ B) :
    rank A ≤ rank B := iSup₂_le fun s hs ↦ by
  have hs' : IsPerpSet (((s.map φ.toEquiv.toEmbedding : Finset B) : Set B)) := by
    rintro _ hx _ hy hne
    simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨_, hx₁, rfl⟩ := hx; obtain ⟨_, hx₂, rfl⟩ := hy
    exact φ.map_perp_iff.mpr (hs hx₁ hx₂ fun h ↦ hne (congrArg φ.toEquiv h))
  simpa only [Finset.card_map] using card_le_rank hs'

/-- An orthoset equivalence preserves rank. -/
theorem OrthoEquiv.rank_eq {Y : Type*} [Orthoset Y] (e : X ≃⊥ₒ Y) : rank X = rank Y :=
  le_antisymm (rank_le_of_orthoEquiv e) (rank_le_of_orthoEquiv e.symm)
end PerpSetsAndRank

/-! ### Point-Closed Orthosets and the Vetterlein Representation -/

section PointClosed
/-- An orthoset is *point-closed* if every singleton subset `{x}` is orthoclosed. -/
def IsPointClosed (X : Type*) [Orthoset X] : Prop := ∀ x : X, IsOrthoClosed ({x} : Set X)
variable {X : Type*} [Orthoset X]
lemma isPointClosed_def : IsPointClosed X = (∀ x : X, IsOrthoClosed ({x} : Set X)) := rfl

@[grind =] theorem isPointClosed_iff :
    IsPointClosed X ↔ ∀ x : X, perpSet (perpSet ({x} : Set X)) = {x} := Iff.rfl

theorem IsPointClosed.of_orthoEquiv {Y : Type*} [Orthoset Y] (e : X ≃⊥ₒ Y)
    (hX : IsPointClosed X) : IsPointClosed Y := fun y ↦ by
  rw [isOrthoClosed_iff]; ext z; simp only [Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hEq ↦ hEq ▸ subset_perpSet_perpSet _ (Set.mem_singleton _)⟩
  have hmem : e.symm z ∈ perpSet (perpSet ({e.symm y} : Set X)) := fun x hx ↦ by
    rw [← e.map_perp_iff, e.apply_symm_apply]
    exact hz (e x) fun u hu ↦ by
      rw [Set.mem_singleton_iff.mp hu, ← e.apply_symm_apply y, e.map_perp_iff]
      exact hx (e.symm y) (Set.mem_singleton _)
  rw [hX (e.symm y)] at hmem; exact e.symm.injective hmem

theorem OrthoEquiv.isPointClosed_iff {Y : Type*} [Orthoset Y] (e : X ≃⊥ₒ Y) :
    IsPointClosed X ↔ IsPointClosed Y :=
  ⟨IsPointClosed.of_orthoEquiv e, IsPointClosed.of_orthoEquiv e.symm⟩

/-- In a point-closed orthoset, each element `x` yields the singleton orthoclosed subset `{x}`. -/
def singletonClosed (h : IsPointClosed X) (x : X) : OrthoClosed X := ⟨{x}, h x⟩

lemma singletonClosed_def (h : IsPointClosed X) (x : X) : singletonClosed h x = ⟨{x}, h x⟩ := rfl

@[simp] theorem coe_singletonClosed (h : IsPointClosed X) (x : X) :
    ((singletonClosed h x : OrthoClosed X) : Set X) = {x} := rfl

@[simp, grind =] theorem mem_singletonClosed_iff (h : IsPointClosed X) (x y : X) :
    y ∈ singletonClosed h x ↔ y = x := Iff.rfl

theorem singletonClosed_injective (h : IsPointClosed X) : Function.Injective (singletonClosed h) :=
  fun _ _ heq ↦ Set.singleton_eq_singleton_iff.mp (congrArg SetLike.coe heq)

theorem singletonClosed_eq_closure (h : IsPointClosed X) (x : X) :
    singletonClosed h x = closure ({x} : Set X) := SetLike.coe_injective (h x).symm

theorem singletonClosed_le_iff (h : IsPointClosed X) {x : X} {A : OrthoClosed X} :
    singletonClosed h x ≤ A ↔ x ∈ A := Set.singleton_subset_iff

theorem isAtom_singletonClosed (h : IsPointClosed X) (x : X) : IsAtom (singletonClosed h x) :=
  ⟨fun hbot ↦ OrthoClosed.mem_bot_iff.mp (hbot ▸ (mem_singletonClosed_iff h x x).mpr rfl),
   fun _ hB ↦ by
     ext y; simp only [OrthoClosed.mem_bot_iff, iff_false]; intro hyB
     obtain rfl : y = x := hB.le hyB
     exact hB.ne (le_antisymm hB.le ((singletonClosed_le_iff h).mpr hyB))⟩

theorem isAtom_orthoClosed_iff (h : IsPointClosed X) {A : OrthoClosed X} :
    IsAtom A ↔ ∃ x : X, A = singletonClosed h x :=
  ⟨fun hA ↦ by
     obtain ⟨x, hxA⟩ := Set.ne_empty_iff_nonempty.mp fun hem ↦ hA.1 (SetLike.coe_injective hem)
     exact ⟨x, ((hA.le_iff_eq (isAtom_singletonClosed h x).1).mp
       ((singletonClosed_le_iff h).mpr hxA)).symm⟩,
   fun ⟨x, hx⟩ ↦ hx ▸ isAtom_singletonClosed h x⟩

/-- The ortholattice `OrthoClosed X` of a point-closed orthoset is atomistic. -/
theorem isAtomistic_orthoClosed (h : IsPointClosed X) : IsAtomistic (OrthoClosed X) where
  isLUB_atoms A := ⟨{B : OrthoClosed X | ∃ x ∈ A, B = singletonClosed h x},
    ⟨by rintro _ ⟨_, hxA, rfl⟩; exact (singletonClosed_le_iff h).mpr hxA,
     fun _ hC _ hxA ↦ (singletonClosed_le_iff h).mp (hC ⟨_, hxA, rfl⟩)⟩,
    by rintro _ ⟨x, _, rfl⟩; exact isAtom_singletonClosed h x⟩

/-- First part of Vetterlein's correspondence: `X ≃⊥ₒ AtomOrthoset (OrthoClosed X)`. -/
noncomputable def orthoEquivAtomOrthoset (h : IsPointClosed X) :
    X ≃⊥ₒ AtomOrthoset (OrthoClosed X) where
  toFun x := ⟨singletonClosed h x, isAtom_singletonClosed h x⟩
  invFun a := (isAtom_orthoClosed_iff h).mp a.isAtom |>.choose
  left_inv x := singletonClosed_injective h
    ((isAtom_orthoClosed_iff h).mp (isAtom_singletonClosed h x)).choose_spec.symm
  right_inv a := by ext : 1; exact ((isAtom_orthoClosed_iff h).mp a.isAtom).choose_spec.symm
  map_perp_iff' {x y} := by
    change singletonClosed h x ≤ (singletonClosed h y)ᶜ ↔ x ⊥ₒ y
    rw [singletonClosed_le_iff h, OrthoClosed.mem_compl_iff]
    exact ⟨fun hxy ↦ hxy y rfl, fun hxy z hzy ↦ (mem_singletonClosed_iff h y z).mp hzy ▸ hxy⟩

@[simp] theorem orthoEquivAtomOrthoset_apply (h : IsPointClosed X) (x : X) :
    (orthoEquivAtomOrthoset h x).val = singletonClosed h x := rfl
end PointClosed

section CompleteAtomistic
variable {L : Type*} [CompleteOrtholattice L] [IsAtomistic L]

/-- The orthoset of atoms of a complete atomistic ortholattice is point-closed. -/
theorem isPointClosed_atomOrthoset : IsPointClosed (AtomOrthoset L) := fun a ↦ by
  rw [isOrthoClosed_iff]; ext b; rw [Set.mem_singleton_iff]
  refine ⟨fun hb ↦ ?_, fun hEq ↦ hEq ▸ subset_perpSet_perpSet _ (Set.mem_singleton _)⟩
  have hle : a.valᶜ ≤ b.valᶜ := (isLUB_atoms_le a.valᶜ).2 fun c ⟨hc, hca⟩ ↦
    Orthoset.perp_symm (hb ⟨c, hc⟩ fun d hd ↦ (Set.mem_singleton_iff.mp hd) ▸ hca)
  ext; exact (a.isAtom.le_iff_eq b.isAtom.1).mp (OrthoPoset.compl_le_compl_iff.mp hle)

theorem mem_perpSet_downAtoms {p : L} {y : AtomOrthoset L} :
    y ∈ perpSet ({x : AtomOrthoset L | x.val ≤ p} : Set (AtomOrthoset L)) ↔ y.val ≤ pᶜ := by
  simp only [mem_perpSet_iff, Set.mem_ofPred_eq, atomOrthoset_perp_iff]
  exact ⟨fun hy ↦ Ortholattice.le_compl_iff_le_compl.mp <|
      (isLUB_atoms_le p).2 fun a ⟨ha, hap⟩ ↦ Ortholattice.le_compl_iff_le_compl.mp (hy ⟨a, ha⟩ hap),
    fun hy _ hx ↦ Ortholattice.le_compl_iff_le_compl.mp
      (hx.trans (Ortholattice.le_compl_iff_le_compl.mp hy))⟩

theorem isOrthoClosed_downAtoms (p : L) :
    IsOrthoClosed ({x : AtomOrthoset L | x.val ≤ p} : Set (AtomOrthoset L)) := by
  ext x; simp only [Set.mem_ofPred_eq, mem_perpSet_iff]
  exact ⟨fun hx ↦ Ortholattice.compl_le_compl_iff.mp ((isLUB_atoms_le pᶜ).2 fun y ⟨hy, hyp⟩ ↦
      Orthoset.perp_symm (hx ⟨y, hy⟩ (mem_perpSet_downAtoms.mpr hyp))),
    fun hxp _ hy ↦ hxp.trans (Ortholattice.le_compl_iff_le_compl.mp (mem_perpSet_downAtoms.mp hy))⟩

/-- Second part of Vetterlein's correspondence: `L ≃ₒ⊥ OrthoClosed (AtomOrthoset L)`. -/
noncomputable def orthoLatticeIsoOrthoClosedAtomOrthoset : L ≃ₒ⊥ OrthoClosed (AtomOrthoset L) where
  toFun p := ⟨{x : AtomOrthoset L | x.val ≤ p}, isOrthoClosed_downAtoms p⟩
  invFun A := sSup (AtomOrthoset.val '' (A : Set (AtomOrthoset L)))
  left_inv p := by
    change sSup (AtomOrthoset.val '' ({x : AtomOrthoset L | x.val ≤ p} : Set _)) = p
    rw [show AtomOrthoset.val '' ({x : AtomOrthoset L | x.val ≤ p} : Set _) =
        {a : L | IsAtom a ∧ a ≤ p} by
      ext a; exact ⟨fun ⟨w, hxp, ha⟩ ↦ ha ▸ ⟨w.isAtom, hxp⟩, fun ⟨ha, hap⟩ ↦ ⟨⟨a, ha⟩, hap, rfl⟩⟩]
    exact sSup_atoms_le_eq p
  right_inv A := by
    ext x; change x.val ≤ sSup (AtomOrthoset.val '' (A : Set (AtomOrthoset L))) ↔ x ∈ A
    refine ⟨fun hle ↦ ?_, fun hxA ↦ le_sSup ⟨x, hxA, rfl⟩⟩
    change x ∈ (A : Set (AtomOrthoset L)); rw [← A.perpSet_perpSet]
    exact fun y hy ↦ hle.trans (sSup_le fun _ ⟨z, hzA, hEq⟩ ↦
      hEq ▸ Ortholattice.le_compl_iff_le_compl.mp (hy z hzA))
  map_rel_iff' {p q} := by
    change ({x : AtomOrthoset L | x.val ≤ p} : Set _) ⊆ {x | x.val ≤ q} ↔ p ≤ q
    exact ⟨fun h ↦ (isLUB_atoms_le p).2 fun a ⟨ha, hap⟩ ↦ @h ⟨a, ha⟩ hap,
      fun hpq _ hx ↦ hx.trans hpq⟩
  map_compl' p := by
    ext x; change x.val ≤ pᶜ ↔ x ∈ perpSet ({y : AtomOrthoset L | y.val ≤ p} : Set _)
    exact mem_perpSet_downAtoms.symm

@[simp] theorem mem_orthoLatticeIsoOrthoClosedAtomOrthoset_iff (p : L) (x : AtomOrthoset L) :
    x ∈ orthoLatticeIsoOrthoClosedAtomOrthoset p ↔ x.val ≤ p := Iff.rfl

end CompleteAtomistic

/-- Two point-closed orthosets are isomorphic iff their orthoclosed lattices are isomorphic. -/
theorem orthoEquiv_iff_orthoClosed_orthoLatticeIso {X Y : Type*} [Orthoset X] [Orthoset Y]
    (hX : IsPointClosed X) (hY : IsPointClosed Y) :
    Nonempty (X ≃⊥ₒ Y) ↔ Nonempty (OrthoClosed X ≃ₒ⊥ OrthoClosed Y) :=
  ⟨fun ⟨e⟩ ↦ ⟨OrthoClosed.congr e⟩, fun ⟨e⟩ ↦
    ⟨(orthoEquivAtomOrthoset hX).trans ((⟨⟨fun a ↦ ⟨e a.val, e.map_isAtom_iff.mpr a.isAtom⟩,
      fun b ↦ ⟨OrthoLatticeIso.symm e b.val,
        (OrthoLatticeIso.symm e).map_isAtom_iff.mpr b.isAtom⟩,
      fun a ↦ by ext1; exact e.symm_apply_apply a.val,
      fun b ↦ by ext1; exact e.apply_symm_apply b.val⟩, fun {a₁ a₂} ↦ by
        change e a₁.val ≤ (e a₂.val)ᶜ ↔ a₁.val ≤ a₂.valᶜ
        rw [← e.map_compl, e.map_le_map_iff]⟩ : AtomOrthoset (OrthoClosed X) ≃⊥ₒ
      AtomOrthoset (OrthoClosed Y)).trans (orthoEquivAtomOrthoset hY).symm)⟩⟩

/-! ### Irreducibility, Transitivity, and Product Irreducibility -/

section IrreducibilityAndTransitivity

/-- An orthoset is *irreducible* if it cannot be partitioned into two nonempty mutually orthogonal
subsets. -/
def IsIrreducible (X : Type*) [Orthoset X] : Prop :=
  ¬ ∃ A B : Set X,
    A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, a ⊥ₒ b

/-- An orthoset is *transitive* if for any `e, f : X`, there is an automorphism `τ : X ≃⊥ₒ X`
sending `e` to `f` and fixing every element orthogonal to both `e` and `f`. -/
def IsTransitive (X : Type*) [Orthoset X] : Prop :=
  ∀ e f : X, ∃ τ : X ≃⊥ₒ X, τ e = f ∧ ∀ x : X, x ⊥ₒ e → x ⊥ₒ f → τ x = x

variable {X : Type*} [Orthoset X]
lemma isIrreducible_def : IsIrreducible X = (¬ ∃ A B : Set X,
    A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, a ⊥ₒ b) := rfl

lemma isIrreducible_iff : IsIrreducible X ↔ ¬ ∃ A B : Set X,
    A.Nonempty ∧ B.Nonempty ∧ A ∪ B = Set.univ ∧ Disjoint A B ∧ ∀ a ∈ A, ∀ b ∈ B, a ⊥ₒ b := Iff.rfl

lemma isTransitive_def : IsTransitive X =
    (∀ e f : X, ∃ τ : X ≃⊥ₒ X, τ e = f ∧ ∀ x : X, x ⊥ₒ e → x ⊥ₒ f → τ x = x) := rfl

lemma isTransitive_iff : IsTransitive X ↔
    ∀ e f : X, ∃ τ : X ≃⊥ₒ X, τ e = f ∧ ∀ x : X, x ⊥ₒ e → x ⊥ₒ f → τ x = x := Iff.rfl

theorem IsIrreducible.of_orthoEquiv {Y : Type*} [Orthoset Y] (e : X ≃⊥ₒ Y)
    (hX : IsIrreducible X) : IsIrreducible Y := by
  rintro ⟨A, B, hAne, hBne, hunion, hdisj, hperp⟩
  refine hX ⟨e.symm '' A, e.symm '' B, hAne.image _, hBne.image _, ?_, ?_, ?_⟩
  · ext x; simp only [Set.mem_union, Set.mem_image, Set.mem_univ, iff_true]
    exact (show e x ∈ A ∪ B by rw [hunion]; trivial).elim
      (fun hx ↦ Or.inl ⟨e x, hx, e.symm_apply_apply x⟩)
      (fun hx ↦ Or.inr ⟨e x, hx, e.symm_apply_apply x⟩)
  · rw [Set.disjoint_iff]; rintro _ ⟨⟨y₁, hy₁A, hy₁x⟩, ⟨y₂, hy₂B, hy₂x⟩⟩
    exact (Set.disjoint_left.mp hdisj hy₁A) ((e.symm.injective (hy₁x.trans hy₂x.symm)) ▸ hy₂B)
  · rintro _ ⟨y₁, hy₁A, rfl⟩ _ ⟨y₂, hy₂B, rfl⟩
    exact e.symm.map_perp_iff.mpr (hperp y₁ hy₁A y₂ hy₂B)

theorem OrthoEquiv.isIrreducible_iff {Y : Type*} [Orthoset Y] (e : X ≃⊥ₒ Y) :
    IsIrreducible X ↔ IsIrreducible Y :=
  ⟨IsIrreducible.of_orthoEquiv e, IsIrreducible.of_orthoEquiv e.symm⟩

theorem IsTransitive.of_orthoEquiv {Y : Type*} [Orthoset Y] (e : X ≃⊥ₒ Y)
    (hX : IsTransitive X) : IsTransitive Y := fun y₁ y₂ ↦ by
  obtain ⟨τ, hτ1, hτfix⟩ := hX (e.symm y₁) (e.symm y₂)
  refine ⟨(e.symm.trans τ).trans e, by rw [OrthoEquiv.trans_apply, OrthoEquiv.trans_apply, hτ1,
    e.apply_symm_apply], fun y hy1 hy2 ↦ by simp only [OrthoEquiv.trans_apply]; rw [hτfix (e.symm y)
      (by rwa [e.symm.map_perp_iff]) (by rwa [e.symm.map_perp_iff]), e.apply_symm_apply]⟩

theorem OrthoEquiv.isTransitive_iff {Y : Type*} [Orthoset Y] (e : X ≃⊥ₒ Y) :
    IsTransitive X ↔ IsTransitive Y :=
  ⟨IsTransitive.of_orthoEquiv e, IsTransitive.of_orthoEquiv e.symm⟩

/-- Vetterlein's irreducibility lemma: for any point-closed irreducible orthoset `X`,
`OrthoClosed X` is product-irreducible. -/
theorem isProductIrreducible_orthoClosed_of_isPointClosed (hpc : IsPointClosed X)
    (hirr : IsIrreducible X) : IsProductIrreducible (OrthoClosed X) := by
  rintro ⟨L₁, L₂, _, _, _, _, ⟨iso⟩⟩
  let b1 := (iso ⊥).1; let b2 := (iso ⊥).2; let t1 := (iso ⊤).1; let t2 := (iso ⊤).2
  have hb (w : L₁ × L₂) : (b1, b2) ≤ w :=
    by rw [← iso.apply_symm_apply w, iso.map_rel_iff]; exact bot_le
  have ht (w : L₁ × L₂) : w ≤ (t1, t2) :=
    by rw [← iso.apply_symm_apply w, iso.map_rel_iff]; exact le_top
  have hb1_lt_t1 : b1 < t1 := (hb (t1, b2)).1.lt_of_ne fun hbt ↦
    let ⟨u, v, huv⟩ := Nontrivial.exists_pair_ne (α := L₁)
    huv (le_antisymm ((ht (u, b2)).1.trans (hbt ▸ (hb (v, b2)).1))
      ((ht (v, b2)).1.trans (hbt ▸ (hb (u, b2)).1)))
  have hb2_lt_t2 : b2 < t2 := (hb (b1, t2)).2.lt_of_ne fun hbt ↦
    let ⟨u, v, huv⟩ := Nontrivial.exists_pair_ne (α := L₂)
    huv (le_antisymm ((ht (b1, u)).2.trans (hbt ▸ (hb (b1, v)).2))
      ((ht (b1, v)).2.trans (hbt ▸ (hb (b1, u)).2)))
  let P₁ : OrthoClosed X := iso.symm (t1, b2); let P₂ : OrthoClosed X := iso.symm (b1, t2)
  have hP₁_ne : (P₁ : Set X).Nonempty := Set.ne_empty_iff_nonempty.mp fun h ↦ hb1_lt_t1.ne <| by
    simpa [P₁, b1] using (congrArg (fun z ↦ (iso z).1)
      (SetLike.coe_injective (h.trans OrthoClosed.coe_bot.symm))).symm
  have hP₂_ne : (P₂ : Set X).Nonempty := Set.ne_empty_iff_nonempty.mp fun h ↦ hb2_lt_t2.ne <| by
    simpa [P₂, b2] using (congrArg (fun z ↦ (iso z).2)
      (SetLike.coe_injective (h.trans OrthoClosed.coe_bot.symm))).symm
  have hP₁_compl : P₁ᶜ = P₂ := iso.injective <| by
    have hinf : iso (P₁ ⊓ P₁ᶜ) = iso ⊥ := by rw [Ortholattice.inf_compl_eq_bot]
    have hsup : iso (P₁ ⊔ P₁ᶜ) = iso ⊤ := by rw [Ortholattice.sup_compl_eq_top]
    rw [iso.map_inf, iso.apply_symm_apply] at hinf; rw [iso.map_sup, iso.apply_symm_apply] at hsup
    rw [iso.apply_symm_apply]
    exact Prod.ext
      (by have h1 : t1 ⊓ (iso P₁ᶜ).1 = b1 := congrArg Prod.fst hinf
          rwa [inf_eq_right.mpr (ht (iso P₁ᶜ)).1] at h1)
      (by have h2 : b2 ⊔ (iso P₁ᶜ).2 = t2 := congrArg Prod.snd hsup
          rwa [sup_eq_right.mpr (hb (iso P₁ᶜ)).2] at h2)
  have hunion : (P₁ : Set X) ∪ (P₂ : Set X) = Set.univ := Set.eq_univ_iff_forall.mpr fun x ↦ by
    let a := iso (singletonClosed hpc x)
    by_cases h1 : a.1 = b1
    · exact Or.inr ((singletonClosed_le_iff hpc).mp <|
        iso.map_rel_iff.mp <| by rw [iso.apply_symm_apply]; exact ⟨h1.le, (ht a).2⟩)
    · by_cases h2 : a.2 = b2
      · exact Or.inl ((singletonClosed_le_iff hpc).mp <|
          iso.map_rel_iff.mp <| by rw [iso.apply_symm_apply]; exact ⟨(ht a).1, h2.le⟩)
      · exact absurd ((isAtom_singletonClosed hpc x).2 (iso.symm (a.1, b2)) <| by
            rw [← _root_.map_lt_map_iff iso, iso.apply_symm_apply]
            exact ⟨⟨le_rfl, (hb a).2⟩, fun hle ↦ h2 (le_antisymm hle.2 (hb a).2)⟩)
          (ne_of_gt <| by
            rw [← _root_.map_lt_map_iff iso, iso.apply_symm_apply]
            exact ⟨⟨(hb a).1, le_rfl⟩,
              fun hle ↦ h1 (le_antisymm (hle.1 : a.1 ≤ b1) (hb a).1)⟩)
  exact hirr ⟨P₁, P₂, hP₁_ne, hP₂_ne, hunion,
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ not_perp_self x ((hP₁_compl ▸ hx2) x hx1),
    fun a ha b hb' ↦ Orthoset.perp_symm ((hP₁_compl ▸ hb') a ha)⟩

end IrreducibilityAndTransitivity
end Orthoset
end Order
