module

public import PaperLib.Order.BooleanAlgebra.Quotient
public import PaperLib.Order.BooleanAlgebra.StoneDuality
public import PaperLib.Topology.Baire.BanachCategory

import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Baire.Lemmas

/-!
# $\sigma$-Boolean Algebras, $\sigma$-Ideals, Rasiowa–Sikorski, and $\sigma$-Stone Duality

This module develops countably complete Boolean algebras ($\sigma$-Boolean algebras), countable-join
preserving homomorphisms, $\sigma$-ideals and symmetric-difference quotients, the Rasiowa–Sikorski
ultrafilter lemma for countable families of joins, $\sigma$-Stone spaces and their restricted
Stone duality (`IsSigmaStoneSpace`), Baire null-sets and their meagreness in Stone spaces, and
concrete positive and separation witnesses on $\mathcal{P}(\mathbb{N})$ and the Cantor space
$\mathbf{2}^{\mathbb{N}}$.

## Main declarations

- `SigmaBooleanAlgebra`, `SigmaBooleanAlgebra.cinf`,
  `SigmaBooleanAlgebra.instOfCompleteBooleanAlgebra`,
  `SigmaBooleanAlgebra.inf_csup`, `SigmaBooleanAlgebra.sup_cinf`,
  `SigmaBooleanAlgebra.compl_csup`, `SigmaBooleanAlgebra.compl_cinf`:
  $\sigma$-Boolean algebras with countable joins and De Morgan countable meets, canonical bridge
  from `CompleteBooleanAlgebra`, and countable distributivity.
- `SigmaBooleanHomClass`, `SigmaBooleanHom`, `SigmaBooleanEquiv`, `OrderIso.map_csup`,
  `OrderIso.map_cinf`: morphisms and isomorphisms preserving countable joins and meets.
- `SigmaIdeal`, `SigmaIdeal.instSigmaBooleanAlgebraBooleanQuotient`,
  `SigmaIdeal.mkSigmaBooleanQuotient`, `SigmaIdeal.liftSigmaBooleanQuotient`: $\sigma$-ideals and
  $\sigma$-Boolean quotient algebras modulo symmetric difference.
- `BooleanAlgebra.exists_isUltrafilter_mem_of_ne_bot_of_countable_joins`,
  `SigmaBooleanAlgebra.exists_isUltrafilter_mem_of_ne_bot_of_countable`: the Rasiowa–Sikorski
  theorem for countable families of countable joins.
- `IsSigmaStoneSpace`, `TopologicalSpace.Clopens.instSigmaBooleanAlgebra`,
  `StoneSpectrum.instIsSigmaStoneSpace`, `StoneSpectrum.clopensSigmaBooleanEquiv`,
  `IsSigmaStoneSpace.of_stoneSpectrum`, `IsSigmaContinuous`: $\sigma$-Stone spaces and restricted
  Stone duality.
- `IsBasicNullSet`, `IsBaireNullSet`, `IsBaireNullSet.isMeagre`,
  `not_isBaireNullSet_of_isOpen_nonempty`: basic and Baire null-sets and their meagreness.
- `exists_nontrivial_sigmaBooleanAlgebra`, `exists_nontrivial_isSigmaStoneSpace`,
  `not_isSigmaStoneSpace_cantor`: nontrivial positive and separation witnesses.

## References

* Nick Bezhanishvili, Jim de Groot, Lawrence S. Moss, *Modal Measurable Logics via a Modal
  Loomis-Sikorski Representation Theorem*, arXiv:2606.31862 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped symmDiff

/-! ### $\sigma$-Boolean algebras and countable join/meet calculus -/

/-- A $\sigma$-Boolean algebra is a Boolean algebra equipped with countable joins
`csup : (ℕ → B) → B` (and derived De Morgan countable meets `cinf`). -/
class SigmaBooleanAlgebra (B : Type*) extends BooleanAlgebra B where
  /-- Countable join $\bigsqcup_{n \in \mathbb{N}} b_n$. -/
  csup : (ℕ → B) → B
  /-- Every term `b k` lies below `csup b`. -/
  le_csup (b : ℕ → B) (k : ℕ) : b k ≤ csup b
  /-- `csup b` is the least upper bound of `{b k | k : ℕ}`. -/
  csup_le {b : ℕ → B} {u : B} : (∀ k : ℕ, b k ≤ u) → csup b ≤ u

namespace SigmaBooleanAlgebra

section Basic

variable {B : Type*} [SigmaBooleanAlgebra B]

/-- Countable meet
$\bigsqcap_{n \in \mathbb{N}} b_n \coloneqq
(\bigsqcup_{n \in \mathbb{N}} b_n^{\mathrm{c}})^{\mathrm{c}}$. -/
def cinf (b : ℕ → B) : B := (csup fun n ↦ (b n)ᶜ)ᶜ

/-- Definitional unfolding of `SigmaBooleanAlgebra.cinf`. -/
lemma cinf_def (b : ℕ → B) : cinf b = (csup fun n ↦ (b n)ᶜ)ᶜ := rfl

/-- `cinf b` is bounded above by every term `b k`. -/
theorem cinf_le (b : ℕ → B) (k : ℕ) : cinf b ≤ b k := by
  rw [cinf_def, compl_le_iff_compl_le]
  exact le_csup (fun n ↦ (b n)ᶜ) k

/-- `cinf b` is the greatest lower bound of `{b k | k : ℕ}`. -/
theorem le_cinf {b : ℕ → B} {l : B} (h : ∀ k : ℕ, l ≤ b k) : l ≤ cinf b := by
  rw [cinf_def, le_compl_iff_le_compl]
  exact csup_le fun k ↦ compl_le_compl (h k)

/-- De Morgan law pushing complementation past a countable join. -/
@[simp, grind =]
theorem compl_csup (b : ℕ → B) : (csup b)ᶜ = cinf (fun n ↦ (b n)ᶜ) := by
  simp [cinf_def]

/-- De Morgan law pushing complementation past a countable meet. -/
@[simp, grind =]
theorem compl_cinf (b : ℕ → B) : (cinf b)ᶜ = csup (fun n ↦ (b n)ᶜ) :=
  compl_compl _

/-- De Morgan recovery of `csup` from `cinf`. -/
theorem compl_cinf_compl (b : ℕ → B) : (cinf fun n ↦ (b n)ᶜ)ᶜ = csup b := by
  simp

/-- Pointwise monotonicity of countable joins. -/
theorem csup_mono {a b : ℕ → B} (h : ∀ n : ℕ, a n ≤ b n) : csup a ≤ csup b :=
  csup_le fun k ↦ (h k).trans (le_csup b k)

/-- Pointwise monotonicity of countable meets. -/
theorem cinf_mono {a b : ℕ → B} (h : ∀ n : ℕ, a n ≤ b n) : cinf a ≤ cinf b :=
  le_cinf fun k ↦ (cinf_le a k).trans (h k)

/-- Congruence of `csup` under pointwise equality. -/
theorem csup_congr {a b : ℕ → B} (h : ∀ n : ℕ, a n = b n) : csup a = csup b :=
  le_antisymm (csup_mono fun n ↦ (h n).le) (csup_mono fun n ↦ (h n).ge)

/-- Congruence of `cinf` under pointwise equality. -/
theorem cinf_congr {a b : ℕ → B} (h : ∀ n : ℕ, a n = b n) : cinf a = cinf b :=
  le_antisymm (cinf_mono fun n ↦ (h n).le) (cinf_mono fun n ↦ (h n).ge)

/-- Constant countable join equals the constant value. -/
@[simp]
theorem csup_const (a : B) : csup (fun _ : ℕ ↦ a) = a :=
  le_antisymm (csup_le fun _ ↦ le_rfl) (le_csup (fun _ ↦ a) 0)

/-- Constant countable meet equals the constant value. -/
@[simp]
theorem cinf_const (a : B) : cinf (fun _ : ℕ ↦ a) = a :=
  le_antisymm (cinf_le (fun _ ↦ a) 0) (le_cinf fun _ ↦ le_rfl)

/-- Binary join represented as a countable join `(a, b, b, b, ...)`. -/
@[simp]
theorem csup_pair (a b : B) : csup (fun n : ℕ ↦ if n = 0 then a else b) = a ⊔ b := by
  refine le_antisymm (csup_le fun n ↦ ?_) (sup_le ?_ ?_)
  · split_ifs
    · exact le_sup_left
    · exact le_sup_right
  · exact le_csup (fun n : ℕ ↦ if n = 0 then a else b) 0
  · exact le_csup (fun n : ℕ ↦ if n = 0 then a else b) 1

/-- Infinite meet-over-join distributivity in any $\sigma$-Boolean algebra:
$a \sqcap \bigsqcup_{n \in \mathbb{N}} b_n = \bigsqcup_{n \in \mathbb{N}} (a \sqcap b_n)$. -/
theorem inf_csup (a : B) (b : ℕ → B) : a ⊓ csup b = csup (fun n ↦ a ⊓ b n) := by
  refine le_antisymm ?_ (csup_le fun n ↦ inf_le_inf_left a (le_csup b n))
  have h : csup b ≤ aᶜ ⊔ csup (fun k ↦ a ⊓ b k) := csup_le fun n ↦
    calc b n = b n ⊓ (a ⊔ aᶜ) := by simp
      _ = (b n ⊓ a) ⊔ (b n ⊓ aᶜ) := inf_sup_left _ _ _
      _ ≤ csup (fun k ↦ a ⊓ b k) ⊔ aᶜ :=
        sup_le_sup (by rw [inf_comm]; exact le_csup (fun k ↦ a ⊓ b k) n) inf_le_right
      _ = aᶜ ⊔ csup (fun k ↦ a ⊓ b k) := sup_comm _ _
  calc a ⊓ csup b ≤ a ⊓ (aᶜ ⊔ csup (fun k ↦ a ⊓ b k)) := inf_le_inf_left a h
    _ = (a ⊓ aᶜ) ⊔ (a ⊓ csup (fun k ↦ a ⊓ b k)) := inf_sup_left _ _ _
    _ ≤ csup (fun k ↦ a ⊓ b k) := by simp

/-- Right-handed infinite meet-over-join distributivity. -/
theorem csup_inf (b : ℕ → B) (a : B) : csup b ⊓ a = csup (fun n ↦ b n ⊓ a) := by
  simp only [inf_comm _ a, inf_csup]

/-- Infinite join-over-meet distributivity in any $\sigma$-Boolean algebra:
$a \sqcup \bigsqcap_{n \in \mathbb{N}} b_n = \bigsqcap_{n \in \mathbb{N}} (a \sqcup b_n)$. -/
theorem sup_cinf (a : B) (b : ℕ → B) : a ⊔ cinf b = cinf (fun n ↦ a ⊔ b n) := by
  apply compl_injective
  simp only [compl_sup, compl_cinf, inf_csup]

/-- Right-handed infinite join-over-meet distributivity. -/
theorem cinf_sup (b : ℕ → B) (a : B) : cinf b ⊔ a = cinf (fun n ↦ b n ⊔ a) := by
  simp only [sup_comm _ a, sup_cinf]

/-- Relative difference bound for countable joins:
$(\bigsqcup_{n \in \mathbb{N}} a_n) \setminus (\bigsqcup_{n \in \mathbb{N}} b_n) \le
\bigsqcup_{n \in \mathbb{N}} (a_n \setminus b_n)$. -/
theorem csup_sdiff_csup_le (a b : ℕ → B) : csup a \ csup b ≤ csup (fun n ↦ a n \ b n) := by
  rw [sdiff_le_iff]
  refine csup_le fun n ↦ ?_
  calc
    a n ≤ (a n \ b n) ⊔ b n := le_sdiff_sup
    _ ≤ csup (fun k ↦ a k \ b k) ⊔ csup b :=
      sup_le_sup (le_csup (fun k ↦ a k \ b k) n) (le_csup b n)
    _ = csup b ⊔ csup (fun k ↦ a k \ b k) := sup_comm _ _

/-- Symmetric difference bound for countable joins:
$(\bigsqcup_{n \in \mathbb{N}} a_n) \mathbin{\Delta} (\bigsqcup_{n \in \mathbb{N}} b_n) \le
\bigsqcup_{n \in \mathbb{N}} (a_n \mathbin{\Delta} b_n)$. -/
theorem csup_symmDiff_csup_le (a b : ℕ → B) :
    (csup a) ∆ (csup b) ≤ csup (fun n ↦ a n ∆ b n) := by
  rw [symmDiff_def]
  exact sup_le
    ((csup_sdiff_csup_le a b).trans (csup_mono fun _ ↦ le_sup_left))
    ((csup_sdiff_csup_le b a).trans (csup_mono fun _ ↦ le_sup_right))

/-- Countable join commutes with binary joins. -/
theorem csup_sup (a b : ℕ → B) : csup (fun n ↦ a n ⊔ b n) = csup a ⊔ csup b := by
  refine le_antisymm
    (csup_le fun n ↦ sup_le_sup (le_csup a n) (le_csup b n))
    (sup_le (csup_mono fun _ ↦ le_sup_left) (csup_mono fun _ ↦ le_sup_right))

/-- Countable meet commutes with binary meets. -/
theorem cinf_inf (a b : ℕ → B) : cinf (fun n ↦ a n ⊓ b n) = cinf a ⊓ cinf b := by
  apply compl_injective
  simp only [compl_cinf, compl_inf, csup_sup]

/-- Every complete Boolean algebra carries a canonical `SigmaBooleanAlgebra` instance with
`csup b = ⨆ n, b n`. -/
instance (priority := 100) instOfCompleteBooleanAlgebra {C : Type*} [CompleteBooleanAlgebra C] :
    SigmaBooleanAlgebra C where
  csup b := ⨆ n : ℕ, b n
  le_csup b k := le_iSup b k
  csup_le h := iSup_le h

/-- On a complete Boolean algebra, `SigmaBooleanAlgebra.csup` equals `iSup`. -/
@[simp, grind =]
theorem csup_eq_iSup {C : Type*} [CompleteBooleanAlgebra C] (b : ℕ → C) :
    csup b = ⨆ n : ℕ, b n := rfl

/-- On a complete Boolean algebra, `SigmaBooleanAlgebra.cinf` equals `iInf`. -/
@[simp, grind =]
theorem cinf_eq_iInf {C : Type*} [CompleteBooleanAlgebra C] (b : ℕ → C) :
    cinf b = ⨅ n : ℕ, b n := by
  rw [cinf_def, csup_eq_iSup, compl_iSup]
  simp only [compl_compl]

end Basic

end SigmaBooleanAlgebra

/-! ### $\sigma$-Boolean homomorphisms and order-isomorphism preservation -/

section Morphisms

/-- `SigmaBooleanHomClass F A B` asserts that `F` is a type of bounded lattice (hence Boolean)
homomorphisms preserving countable joins `SigmaBooleanAlgebra.csup`. -/
class SigmaBooleanHomClass (F A B : Type*) [SigmaBooleanAlgebra A] [SigmaBooleanAlgebra B]
    [FunLike F A B] : Prop extends BoundedLatticeHomClass F A B where
  /-- Preservation of countable joins. -/
  map_csup (f : F) (b : ℕ → A) :
    f (SigmaBooleanAlgebra.csup b) = SigmaBooleanAlgebra.csup (fun n ↦ f (b n))

export SigmaBooleanHomClass (map_csup)

attribute [simp, grind =] map_csup

/-- Any `SigmaBooleanHomClass` morphism preserves countable meets `SigmaBooleanAlgebra.cinf`. -/
@[simp, grind =]
theorem map_cinf {F A B : Type*} [SigmaBooleanAlgebra A] [SigmaBooleanAlgebra B] [FunLike F A B]
    [SigmaBooleanHomClass F A B] (f : F) (b : ℕ → A) :
    f (SigmaBooleanAlgebra.cinf b) = SigmaBooleanAlgebra.cinf (fun n ↦ f (b n)) := by
  rw [SigmaBooleanAlgebra.cinf_def, SigmaBooleanAlgebra.cinf_def, map_compl, map_csup]
  simp only [map_compl]

/-- Every order isomorphism `e : A ≃o B` between $\sigma$-Boolean algebras preserves countable
joins `SigmaBooleanAlgebra.csup`. -/
theorem OrderIso.map_csup {A B : Type*} [SigmaBooleanAlgebra A] [SigmaBooleanAlgebra B]
    (e : A ≃o B) (b : ℕ → A) :
    e (SigmaBooleanAlgebra.csup b) = SigmaBooleanAlgebra.csup (fun n ↦ e (b n)) := by
  refine le_antisymm ?_
    (SigmaBooleanAlgebra.csup_le fun k ↦ e.monotone (SigmaBooleanAlgebra.le_csup b k))
  rw [← e.apply_symm_apply (SigmaBooleanAlgebra.csup (fun n ↦ e (b n))), e.le_iff_le]
  refine SigmaBooleanAlgebra.csup_le fun k ↦ ?_
  rw [← e.le_iff_le, e.apply_symm_apply]
  exact SigmaBooleanAlgebra.le_csup (fun n ↦ e (b n)) k

/-- Every order isomorphism `e : A ≃o B` between $\sigma$-Boolean algebras preserves countable
meets `SigmaBooleanAlgebra.cinf`. -/
theorem OrderIso.map_cinf {A B : Type*} [SigmaBooleanAlgebra A] [SigmaBooleanAlgebra B]
    (e : A ≃o B) (b : ℕ → A) :
    e (SigmaBooleanAlgebra.cinf b) = SigmaBooleanAlgebra.cinf (fun n ↦ e (b n)) := by
  rw [SigmaBooleanAlgebra.cinf_def, SigmaBooleanAlgebra.cinf_def, map_compl, e.map_csup]
  simp only [map_compl]

/-- Bundled $\sigma$-Boolean algebra homomorphisms from `A` to `B`. -/
structure SigmaBooleanHom (A B : Type*) [SigmaBooleanAlgebra A] [SigmaBooleanAlgebra B]
    extends BoundedLatticeHom A B where
  /-- Preservation of countable joins. -/
  map_csup' : ∀ b : ℕ → A,
    toFun (SigmaBooleanAlgebra.csup b) = SigmaBooleanAlgebra.csup (fun n ↦ toFun (b n))

namespace SigmaBooleanHom

variable {A B C : Type*} [SigmaBooleanAlgebra A] [SigmaBooleanAlgebra B] [SigmaBooleanAlgebra C]

/-- `FunLike` instance for bundled $\sigma$-Boolean homomorphisms. -/
instance instFunLike : FunLike (SigmaBooleanHom A B) A B where
  coe f := f.toFun
  coe_injective f g h := by
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ := f
    obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ := g
    congr

/-- `SigmaBooleanHomClass` instance for `SigmaBooleanHom`. -/
instance instSigmaBooleanHomClass : SigmaBooleanHomClass (SigmaBooleanHom A B) A B where
  map_sup f := f.map_sup'
  map_inf f := f.map_inf'
  map_top f := f.map_top'
  map_bot f := f.map_bot'
  map_csup f := f.map_csup'

@[simp, grind =] lemma toFun_eq_coe (f : SigmaBooleanHom A B) : f.toFun = f := rfl

@[simp, grind =] lemma coe_toBoundedLatticeHom (f : SigmaBooleanHom A B) :
    ⇑f.toBoundedLatticeHom = f := rfl

@[simp, grind =] lemma coe_mk (f : BoundedLatticeHom A B) (hf) :
    ⇑(SigmaBooleanHom.mk f hf) = f := rfl

/-- Two $\sigma$-Boolean homomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {f g : SigmaBooleanHom A B} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

variable (A) in
/-- The identity $\sigma$-Boolean homomorphism on `A`. -/
protected def id : SigmaBooleanHom A A where
  toBoundedLatticeHom := BoundedLatticeHom.id A
  map_csup' _ := rfl

@[simp, grind =] lemma coe_id : ⇑(SigmaBooleanHom.id A) = _root_.id := rfl

@[simp, grind =] lemma id_apply (a : A) : SigmaBooleanHom.id A a = a := rfl

/-- Composition of $\sigma$-Boolean homomorphisms. -/
def comp (g : SigmaBooleanHom B C) (f : SigmaBooleanHom A B) : SigmaBooleanHom A C where
  toBoundedLatticeHom := g.toBoundedLatticeHom.comp f.toBoundedLatticeHom
  map_csup' b := by simp

@[simp, grind =] lemma coe_comp (g : SigmaBooleanHom B C) (f : SigmaBooleanHom A B) :
    ⇑(g.comp f) = g ∘ f := rfl

@[simp, grind =] lemma comp_apply (g : SigmaBooleanHom B C) (f : SigmaBooleanHom A B) (a : A) :
    g.comp f a = g (f a) := rfl

/-- Upgrade an order isomorphism `A ≃o B` between $\sigma$-Boolean algebras to a bundled
`SigmaBooleanHom`. -/
def ofOrderIso (e : A ≃o B) : SigmaBooleanHom A B where
  toBoundedLatticeHom := e.toBoundedLatticeHom
  map_csup' := e.map_csup

@[simp, grind =] lemma coe_ofOrderIso (e : A ≃o B) : ⇑(ofOrderIso e) = e := rfl

@[simp, grind =] lemma ofOrderIso_apply (e : A ≃o B) (a : A) : ofOrderIso e a = e a := rfl

end SigmaBooleanHom

/-- Bundled $\sigma$-Boolean algebra isomorphisms from `A` to `B`. -/
structure SigmaBooleanEquiv (A B : Type*) [SigmaBooleanAlgebra A] [SigmaBooleanAlgebra B]
    extends A ≃o B

namespace SigmaBooleanEquiv

variable {A B C : Type*} [SigmaBooleanAlgebra A] [SigmaBooleanAlgebra B] [SigmaBooleanAlgebra C]

lemma toRelIso_injective : Function.Injective (toRelIso : SigmaBooleanEquiv A B → (A ≃o B))
  | ⟨_⟩, ⟨_⟩, rfl => rfl

instance instFunLike : FunLike (SigmaBooleanEquiv A B) A B where
  coe e := e.toFun
  coe_injective := DFunLike.coe_injective.comp toRelIso_injective

instance instEquivLike : EquivLike (SigmaBooleanEquiv A B) A B where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' _ _ h _ := DFunLike.ext' h

instance instOrderIsoClass : OrderIsoClass (SigmaBooleanEquiv A B) A B where
  map_le_map_iff e := e.map_rel_iff'

instance instSigmaBooleanHomClass : SigmaBooleanHomClass (SigmaBooleanEquiv A B) A B where
  map_sup := map_sup
  map_inf := map_inf
  map_top := map_top
  map_bot := map_bot
  map_csup e := OrderIso.map_csup e.toRelIso

@[simp, grind =] lemma coe_toRelIso (e : SigmaBooleanEquiv A B) : ⇑e.toRelIso = e := rfl

@[simp, grind =] lemma coe_mk (e : A ≃o B) : ⇑(SigmaBooleanEquiv.mk e) = e := rfl

/-- Two $\sigma$-Boolean isomorphisms are equal if they agree pointwise. -/
@[ext] theorem ext {e₁ e₂ : SigmaBooleanEquiv A B} (h : ∀ a, e₁ a = e₂ a) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Reinterpret a $\sigma$-Boolean isomorphism as a `SigmaBooleanHom`. -/
def toSigmaBooleanHom (e : SigmaBooleanEquiv A B) : SigmaBooleanHom A B :=
  SigmaBooleanHom.ofOrderIso e.toRelIso

@[simp, grind =] lemma coe_toSigmaBooleanHom (e : SigmaBooleanEquiv A B) :
    ⇑e.toSigmaBooleanHom = e := rfl

@[simp, grind =] lemma toSigmaBooleanHom_apply (e : SigmaBooleanEquiv A B) (a : A) :
    e.toSigmaBooleanHom a = e a := rfl

/-- Inverse of a $\sigma$-Boolean isomorphism. -/
protected def symm (e : SigmaBooleanEquiv A B) : SigmaBooleanEquiv B A where
  toRelIso := e.toRelIso.symm

@[simp, grind =] lemma symm_apply_apply (e : SigmaBooleanEquiv A B) (a : A) : e.symm (e a) = a :=
  e.toRelIso.symm_apply_apply a

@[simp, grind =] lemma apply_symm_apply (e : SigmaBooleanEquiv A B) (b : B) : e (e.symm b) = b :=
  e.toRelIso.apply_symm_apply b

/-- Composition of $\sigma$-Boolean isomorphisms. -/
protected def trans (e₁ : SigmaBooleanEquiv A B) (e₂ : SigmaBooleanEquiv B C) :
    SigmaBooleanEquiv A C where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso

@[simp, grind =] lemma trans_apply (e₁ : SigmaBooleanEquiv A B) (e₂ : SigmaBooleanEquiv B C)
    (a : A) :
    e₁.trans e₂ a = e₂ (e₁ a) := rfl

end SigmaBooleanEquiv

end Morphisms

/-! ### $\sigma$-Ideals and $\sigma$-Boolean quotient algebras -/

section SigmaIdealsAndQuotients

/-- A $\sigma$-ideal of a $\sigma$-Boolean algebra `B` is an order ideal closed under countable
joins `SigmaBooleanAlgebra.csup`. -/
structure SigmaIdeal (B : Type*) [SigmaBooleanAlgebra B] extends Order.Ideal B where
  /-- Closure under countable joins. -/
  csup_mem' : ∀ b : ℕ → B, (∀ n : ℕ, b n ∈ carrier) → SigmaBooleanAlgebra.csup b ∈ carrier

namespace SigmaIdeal

variable {B C : Type*} [SigmaBooleanAlgebra B] [SigmaBooleanAlgebra C]

lemma toIdeal_injective : Function.Injective (toIdeal : SigmaIdeal B → Order.Ideal B)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- `SetLike` instance for $\sigma$-ideals. -/
instance instSetLike : SetLike (SigmaIdeal B) B where
  coe I := I.carrier
  coe_injective := SetLike.coe_injective.comp toIdeal_injective

@[simp, grind =] lemma mem_toIdeal {I : SigmaIdeal B} {a : B} : a ∈ I.toIdeal ↔ a ∈ I := Iff.rfl

/-- Two $\sigma$-ideals are equal if they contain the same elements. -/
@[ext] theorem ext {I J : SigmaIdeal B} (h : ∀ a : B, a ∈ I ↔ a ∈ J) : I = J :=
  SetLike.ext h

/-- Bottom belongs to every $\sigma$-ideal. -/
@[simp] theorem bot_mem (I : SigmaIdeal B) : (⊥ : B) ∈ I := I.toIdeal.bot_mem

/-- Downward closure of a $\sigma$-ideal. -/
theorem lower {I : SigmaIdeal B} {a b : B} (hab : a ≤ b) (hb : b ∈ I) : a ∈ I :=
  I.toIdeal.lower hab hb

/-- Binary join closure of a $\sigma$-ideal. -/
theorem sup_mem {I : SigmaIdeal B} {a b : B} (ha : a ∈ I) (hb : b ∈ I) : a ⊔ b ∈ I :=
  I.toIdeal.sup_mem ha hb

/-- Countable join closure of a $\sigma$-ideal. -/
theorem csup_mem (I : SigmaIdeal B) {b : ℕ → B} (hb : ∀ n : ℕ, b n ∈ I) :
    SigmaBooleanAlgebra.csup b ∈ I :=
  I.csup_mem' b hb

/-- Countable joins respect the symmetric-difference congruence `I.toIdeal.symmDiffSetoid`. -/
theorem symmDiffSetoid_csup (I : SigmaIdeal B) {a b : ℕ → B}
    (h : ∀ n : ℕ, I.toIdeal.symmDiffSetoid (a n) (b n)) :
    I.toIdeal.symmDiffSetoid (SigmaBooleanAlgebra.csup a) (SigmaBooleanAlgebra.csup b) :=
  I.lower (SigmaBooleanAlgebra.csup_symmDiff_csup_le a b) (I.csup_mem h)

/-- Canonical `SigmaBooleanAlgebra` structure on the symmetric-difference quotient
`I.toIdeal.BooleanQuotient` (`B / I`), with `[b_n]_I` joined to `[⨆_n b_n]_I`. -/
noncomputable instance instSigmaBooleanAlgebraBooleanQuotient (I : SigmaIdeal B) :
    SigmaBooleanAlgebra I.toIdeal.BooleanQuotient where
  __ := Order.Ideal.instBooleanAlgebraBooleanQuotient I.toIdeal
  csup q :=
    let toQ : I.toIdeal.BooleanQuotient → Quotient I.toIdeal.symmDiffSetoid := id
    I.toIdeal.mkBooleanQuotient (SigmaBooleanAlgebra.csup (fun n ↦ Quotient.out (toQ (q n))))
  le_csup q k := by
    dsimp only
    let toQ : I.toIdeal.BooleanQuotient → Quotient I.toIdeal.symmDiffSetoid := id
    have hq : I.toIdeal.mkBooleanQuotient (Quotient.out (toQ (q k))) = q k :=
      Quotient.out_eq (toQ (q k))
    rw [← hq, Order.Ideal.mkBooleanQuotient_le_iff,
      sdiff_eq_bot_iff.mpr
        (SigmaBooleanAlgebra.le_csup (fun n ↦ Quotient.out (toQ (q n))) k)]
    exact I.bot_mem
  csup_le {q u} hu := by
    dsimp only
    let toQ : I.toIdeal.BooleanQuotient → Quotient I.toIdeal.symmDiffSetoid := id
    let d : ℕ → B := fun n ↦ Quotient.out (toQ (q n)) \ Quotient.out (toQ u)
    have hu_out : I.toIdeal.mkBooleanQuotient (Quotient.out (toQ u)) = u :=
      Quotient.out_eq (toQ u)
    rw [← hu_out, Order.Ideal.mkBooleanQuotient_le_iff]
    refine I.toIdeal.lower (sdiff_le_iff.mpr (SigmaBooleanAlgebra.csup_le fun k ↦ ?_))
      (I.csup_mem (b := d) fun n ↦ ?_)
    · have hqk_out : I.toIdeal.mkBooleanQuotient (Quotient.out (toQ (q k))) = q k :=
        Quotient.out_eq (toQ (q k))
      have hk : I.toIdeal.mkBooleanQuotient (Quotient.out (toQ (q k))) ≤
          I.toIdeal.mkBooleanQuotient (Quotient.out (toQ u)) := by
        rw [hqk_out, hu_out]
        exact hu k
      rw [Order.Ideal.mkBooleanQuotient_le_iff] at hk
      calc
        Quotient.out (toQ (q k)) ≤ d k ⊔ Quotient.out (toQ u) := le_sdiff_sup
        _ ≤ SigmaBooleanAlgebra.csup d ⊔ Quotient.out (toQ u) :=
          sup_le_sup_right (SigmaBooleanAlgebra.le_csup d k) _
        _ = Quotient.out (toQ u) ⊔ SigmaBooleanAlgebra.csup d := sup_comm _ _
    · have hqn_out : I.toIdeal.mkBooleanQuotient (Quotient.out (toQ (q n))) = q n :=
        Quotient.out_eq (toQ (q n))
      have hn : I.toIdeal.mkBooleanQuotient (Quotient.out (toQ (q n))) ≤
          I.toIdeal.mkBooleanQuotient (Quotient.out (toQ u)) := by
        rw [hqn_out, hu_out]
        exact hu n
      exact Order.Ideal.mkBooleanQuotient_le_iff.mp hn

/-- Canonical surjective $\sigma$-Boolean homomorphism `B → B / I` modulo a $\sigma$-ideal `I`. -/
def mkSigmaBooleanQuotient (I : SigmaIdeal B) : SigmaBooleanHom B I.toIdeal.BooleanQuotient where
  toBoundedLatticeHom := I.toIdeal.mkBooleanQuotient
  map_csup' b := by
    let toQ : I.toIdeal.BooleanQuotient → Quotient I.toIdeal.symmDiffSetoid := id
    apply Quotient.sound
    exact I.symmDiffSetoid_csup fun n ↦
      Quotient.exact (Quotient.out_eq (toQ (I.toIdeal.mkBooleanQuotient (b n)))).symm

@[simp, grind =]
lemma coe_mkSigmaBooleanQuotient (I : SigmaIdeal B) :
    ⇑I.mkSigmaBooleanQuotient = I.toIdeal.mkBooleanQuotient := rfl

@[simp, grind =]
lemma mkSigmaBooleanQuotient_apply (I : SigmaIdeal B) (b : B) :
    I.mkSigmaBooleanQuotient b = I.toIdeal.mkBooleanQuotient b := rfl

/-- Universal descent of a $\sigma$-Boolean homomorphism `f : SigmaBooleanHom B C` vanishing on
a $\sigma$-ideal `I` to a $\sigma$-Boolean homomorphism `B / I → C`. -/
def liftSigmaBooleanQuotient (I : SigmaIdeal B) (f : SigmaBooleanHom B C)
    (hf : ∀ x ∈ I, f x = ⊥) : SigmaBooleanHom I.toIdeal.BooleanQuotient C where
  toBoundedLatticeHom := I.toIdeal.liftBooleanQuotient f.toBoundedLatticeHom hf
  map_csup' q := by
    let toQ : I.toIdeal.BooleanQuotient → Quotient I.toIdeal.symmDiffSetoid := id
    have hq : q = fun n ↦ I.mkSigmaBooleanQuotient (Quotient.out (toQ (q n))) :=
      funext fun n ↦ (Quotient.out_eq (toQ (q n))).symm
    conv_lhs => rw [hq]
    rw [← map_csup I.mkSigmaBooleanQuotient]
    change I.toIdeal.liftBooleanQuotient f.toBoundedLatticeHom hf
      (I.toIdeal.mkBooleanQuotient
        (SigmaBooleanAlgebra.csup (fun n ↦ Quotient.out (toQ (q n))))) =
      SigmaBooleanAlgebra.csup
        (fun n ↦ I.toIdeal.liftBooleanQuotient f.toBoundedLatticeHom hf (q n))
    rw [Order.Ideal.liftBooleanQuotient_mk]
    change f (SigmaBooleanAlgebra.csup (fun n ↦ Quotient.out (toQ (q n)))) =
      SigmaBooleanAlgebra.csup
        (fun n ↦ I.toIdeal.liftBooleanQuotient f.toBoundedLatticeHom hf (q n))
    rw [map_csup]
    refine SigmaBooleanAlgebra.csup_congr fun n ↦ ?_
    have hq_out : I.toIdeal.mkBooleanQuotient (Quotient.out (toQ (q n))) = q n :=
      Quotient.out_eq (toQ (q n))
    conv_rhs => rw [← hq_out]
    exact (Order.Ideal.liftBooleanQuotient_mk I.toIdeal f.toBoundedLatticeHom hf _).symm

@[simp, grind =]
lemma liftSigmaBooleanQuotient_mk (I : SigmaIdeal B) (f : SigmaBooleanHom B C)
    (hf : ∀ x ∈ I, f x = ⊥) (b : B) :
    I.liftSigmaBooleanQuotient f hf (I.toIdeal.mkBooleanQuotient b) = f b :=
  I.toIdeal.liftBooleanQuotient_mk f.toBoundedLatticeHom hf b

end SigmaIdeal

end SigmaIdealsAndQuotients

/-! ### Rasiowa–Sikorski theorem for countable families of countable joins -/

section RasiowaSikorski

/-- Rasiowa–Sikorski theorem in any Boolean algebra `B`: given `a ≠ ⊥` and countably many
supremum equations `u k = sup_{n : ℕ} s k n`, there exists a Boolean ultrafilter `U` containing `a`
that respects every supremum (`u k ∈ U → ∃ n, s k n ∈ U`). -/
theorem BooleanAlgebra.exists_isUltrafilter_mem_of_ne_bot_of_countable_joins
    {B : Type*} [BooleanAlgebra B] {a : B} (ha : a ≠ ⊥)
    (s : ℕ → ℕ → B) (u : ℕ → B)
    (_hle : ∀ k n : ℕ, s k n ≤ u k)
    (hlub : ∀ (k : ℕ) (w : B), (∀ n : ℕ, s k n ≤ w) → u k ≤ w) :
    ∃ U : StoneSpectrum B, a ∈ U ∧ ∀ k : ℕ, u k ∈ U → ∃ n : ℕ, s k n ∈ U := by
  classical
  have hstep : ∀ (k : ℕ) (d : B), d ≠ ⊥ → ∃ d' : B,
      d' ≤ d ∧ d' ≠ ⊥ ∧ (d' ≤ (u k)ᶜ ∨ ∃ n : ℕ, d' ≤ s k n) := by
    intro k d hd
    by_cases hle_compl : d ≤ (u k)ᶜ
    · exact ⟨d, le_rfl, hd, Or.inl hle_compl⟩
    · have hex : ∃ n : ℕ, d ⊓ s k n ≠ ⊥ := by
        by_contra hno
        push Not at hno
        have hub : ∀ n : ℕ, s k n ≤ dᶜ := fun n ↦
          le_compl_iff_disjoint_left.mpr (disjoint_iff.mpr (hno n))
        have huc : u k ≤ dᶜ := hlub k dᶜ hub
        exact hle_compl (le_compl_iff_le_compl.mpr huc)
      obtain ⟨n, hn⟩ := hex
      exact ⟨d ⊓ s k n, inf_le_left, hn, Or.inr ⟨n, inf_le_right⟩⟩
  let stepFn : ℕ → {d : B // d ≠ ⊥} → {d : B // d ≠ ⊥} := fun k d ↦
    let h := hstep k d.val d.property
    ⟨h.choose, h.choose_spec.2.1⟩
  let dseq : ℕ → {d : B // d ≠ ⊥} := Nat.rec ⟨a, ha⟩ stepFn
  have hd_anti : Antitone (fun k ↦ (dseq k).val) := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    exact (hstep k (dseq k).val (dseq k).property).choose_spec.1
  let F₀ : Order.PFilter B := Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {x : B | ∃ k : ℕ, (dseq k).val ≤ x})
      ⟨⊤, 0, @le_top B _ _⟩
      (fun x ⟨k₁, hx⟩ y ⟨k₂, hy⟩ ↦
        ⟨x ⊓ y, ⟨max k₁ k₂, le_inf
          ((hd_anti (le_max_left k₁ k₂)).trans hx)
          ((hd_anti (le_max_right k₁ k₂)).trans hy)⟩, inf_le_left, inf_le_right⟩)
      (fun hxy ⟨k, hx⟩ ↦ ⟨k, hx.trans hxy⟩)
  have hdisj : Disjoint (F₀ : Set B) (Order.Ideal.principal (⊥ : B) : Set B) := by
    rw [Set.disjoint_left]
    rintro x ⟨k, hkx⟩ hxbot
    exact (dseq k).property (le_bot_iff.mp (hkx.trans (Order.Ideal.mem_principal.mp hxbot)))
  obtain ⟨U₀, hU₀, hF₀U, -⟩ := DistribLattice.prime_filter_of_disjoint_filter_ideal hdisj
  refine ⟨⟨U₀, hU₀⟩, hF₀U ⟨0, le_rfl⟩, fun k huk ↦ ?_⟩
  have hmem_succ : (dseq (k + 1)).val ∈ (⟨U₀, hU₀⟩ : StoneSpectrum B) := hF₀U ⟨k + 1, le_rfl⟩
  rcases (hstep k (dseq k).val (dseq k).property).choose_spec.2.2 with hcompl | ⟨n, hn⟩
  · have huc_mem : (u k)ᶜ ∈ (⟨U₀, hU₀⟩ : StoneSpectrum B) :=
      StoneSpectrum.mem_of_le hcompl hmem_succ
    exact False.elim ((StoneSpectrum.compl_mem_iff.mp huc_mem) huk)
  · exact ⟨n, StoneSpectrum.mem_of_le hn hmem_succ⟩

/-- Rasiowa–Sikorski theorem specialized to a countable family of sequences in a
$\sigma$-Boolean algebra `B`. -/
theorem SigmaBooleanAlgebra.exists_isUltrafilter_mem_of_ne_bot_of_countable
    {B : Type*} [SigmaBooleanAlgebra B] {a : B} (ha : a ≠ ⊥) (s : ℕ → ℕ → B) :
    ∃ U : StoneSpectrum B, a ∈ U ∧
      ∀ k : ℕ, SigmaBooleanAlgebra.csup (s k) ∈ U → ∃ n : ℕ, s k n ∈ U :=
  BooleanAlgebra.exists_isUltrafilter_mem_of_ne_bot_of_countable_joins ha s
    (fun k ↦ SigmaBooleanAlgebra.csup (s k))
    (fun k n ↦ SigmaBooleanAlgebra.le_csup (s k) n)
    (fun _ _ h ↦ SigmaBooleanAlgebra.csup_le h)

end RasiowaSikorski

/-! ### $\sigma$-Stone spaces and restricted Stone duality -/

section SigmaStoneDuality

/-- A $\sigma$-Stone space (basically disconnected Stone space) is a compact Hausdorff totally
disconnected space in which the closure of every countable union of clopen subsets is clopen. -/
class IsSigmaStoneSpace (X : Type*) [TopologicalSpace X] : Prop
    extends CompactSpace X, T2Space X, TotallyDisconnectedSpace X where
  /-- Closure of a countable union of clopen sets is clopen. -/
  isClopen_closure_iUnion_clopens (a : ℕ → TopologicalSpace.Clopens X) :
    IsClopen (closure (⋃ n : ℕ, (a n : Set X)))

namespace TopologicalSpace.Clopens

variable {X : Type*} [TopologicalSpace X] [IsSigmaStoneSpace X]

/-- On a $\sigma$-Stone space `X`, `TopologicalSpace.Clopens X` carries a canonical
`SigmaBooleanAlgebra` instance with countable join $\bigsqcup_n a_n = \overline{\bigcup_n a_n}$. -/
instance instSigmaBooleanAlgebra : SigmaBooleanAlgebra (Clopens X) where
  csup a := ⟨closure (⋃ n : ℕ, (a n : Set X)), IsSigmaStoneSpace.isClopen_closure_iUnion_clopens a⟩
  le_csup _ k _ hx := subset_closure (Set.mem_iUnion.mpr ⟨k, hx⟩)
  csup_le {_ u} hu := u.isClopen.isClosed.closure_subset_iff.mpr <|
    Set.iUnion_subset fun k ↦ hu k

/-- Underlying set of a countable join of clopens in a $\sigma$-Stone space is the closure of the
union. -/
@[simp, grind =]
theorem coe_csup (a : ℕ → Clopens X) :
    ((SigmaBooleanAlgebra.csup a : Clopens X) : Set X) = closure (⋃ n : ℕ, (a n : Set X)) := rfl

/-- Underlying set of a countable meet of clopens in a $\sigma$-Stone space is the interior of the
intersection. -/
@[simp, grind =]
theorem coe_cinf (a : ℕ → Clopens X) :
    ((SigmaBooleanAlgebra.cinf a : Clopens X) : Set X) = interior (⋂ n : ℕ, (a n : Set X)) := by
  change (closure (⋃ n : ℕ, ((a n : Clopens X)ᶜ : Set X)))ᶜ = interior (⋂ n : ℕ, (a n : Set X))
  rw [← interior_compl, Set.compl_iUnion]
  simp only [compl_compl]

end TopologicalSpace.Clopens

namespace StoneSpectrum

variable {B : Type*} [SigmaBooleanAlgebra B]

/-- Fundamental topological-algebraic bridge on `StoneSpectrum B`: the closure of a countable union
of basic clopen sets $\widehat{b_n}$ equals the basic clopen set $\widehat{\bigsqcup_n b_n}$. -/
theorem closure_iUnion_basicSet_eq_basicSet_csup (b : ℕ → B) :
    closure (⋃ n : ℕ, basicSet (b n)) = basicSet (SigmaBooleanAlgebra.csup b) := by
  apply Set.Subset.antisymm
  · refine (isClosed_basicSet (SigmaBooleanAlgebra.csup b)).closure_subset_iff.mpr ?_
    exact Set.iUnion_subset fun n ↦ basicSet_subset_iff.mpr (SigmaBooleanAlgebra.le_csup b n)
  · intro U hU
    rw [mem_closure_iff]
    intro V hVo hUV
    obtain ⟨_, ⟨c, rfl⟩, hcU, hcV⟩ :=
      isTopologicalBasis_range_basicSet.exists_subset_of_mem_open hUV hVo
    have hsc_mem : SigmaBooleanAlgebra.csup b ⊓ c ∈ U := U.inf_mem_iff.mpr ⟨hU, hcU⟩
    have hsc_ne : SigmaBooleanAlgebra.csup b ⊓ c ≠ ⊥ := fun hbot ↦
      U.bot_notMem (hbot ▸ hsc_mem)
    rw [SigmaBooleanAlgebra.csup_inf] at hsc_ne
    have hex : ∃ n : ℕ, b n ⊓ c ≠ ⊥ := by
      by_contra hno
      push Not at hno
      exact hsc_ne (le_bot_iff.mp (SigmaBooleanAlgebra.csup_le fun n ↦ (hno n).le))
    obtain ⟨n, hn⟩ := hex
    have hnotle : ¬ (b n ⊓ c ≤ (⊥ : B)) := fun hle ↦ hn (le_bot_iff.mp hle)
    obtain ⟨P, hP, hPmem, -⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnotle
    refine ⟨⟨P, hP⟩, hcV (P.inf_mem_iff.mp hPmem).2, ?_⟩
    exact Set.mem_iUnion.mpr ⟨n, (P.inf_mem_iff.mp hPmem).1⟩

/-- The Stone spectrum of any $\sigma$-Boolean algebra is a $\sigma$-Stone space. -/
instance instIsSigmaStoneSpace : IsSigmaStoneSpace (StoneSpectrum B) where
  isClopen_closure_iUnion_clopens a := by
    let b : ℕ → B := fun n ↦ (clopensOrderIso B).symm (a n)
    have ha : ∀ n : ℕ, (a n : Set (StoneSpectrum B)) = basicSet (b n) := fun n ↦ by
      rw [← coe_basicClopen, ← clopensOrderIso_apply, OrderIso.apply_symm_apply]
    simp_rw [ha]
    rw [closure_iUnion_basicSet_eq_basicSet_csup]
    exact isClopen_basicSet (SigmaBooleanAlgebra.csup b)

variable (B) in
/-- Restricted Stone algebraic representation: for any $\sigma$-Boolean algebra `B`,
`StoneSpectrum.clopensOrderIso B` upgrades to a bundled `SigmaBooleanEquiv`. -/
noncomputable def clopensSigmaBooleanEquiv :
    B ≃o TopologicalSpace.Clopens (StoneSpectrum B) :=
  clopensOrderIso B

variable (B) in
/-- Bundled `SigmaBooleanEquiv` identifying `B` with
`TopologicalSpace.Clopens (StoneSpectrum B)`. -/
noncomputable def sigmaBooleanEquivClopens :
    SigmaBooleanEquiv B (TopologicalSpace.Clopens (StoneSpectrum B)) where
  toRelIso := clopensOrderIso B

@[simp, grind =]
lemma sigmaBooleanEquivClopens_apply (b : B) :
    sigmaBooleanEquivClopens B b = basicClopen b := rfl

end StoneSpectrum

/-- Transfer of `IsSigmaStoneSpace` along a homeomorphism `X ≃ₜ Y`. -/
theorem IsSigmaStoneSpace.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IsSigmaStoneSpace Y] (e : X ≃ₜ Y) : IsSigmaStoneSpace X := by
  have : CompactSpace Y := IsSigmaStoneSpace.toCompactSpace
  have : T2Space Y := IsSigmaStoneSpace.toT2Space
  have : TotallyDisconnectedSpace Y := IsSigmaStoneSpace.toTotallyDisconnectedSpace
  exact
    { toCompactSpace := Homeomorph.compactSpace e.symm
      toT2Space := Homeomorph.t2Space e.symm
      toTotallyDisconnectedSpace := Homeomorph.totallyDisconnectedSpace e.symm
      isClopen_closure_iUnion_clopens := fun a ↦ by
        let b : ℕ → TopologicalSpace.Clopens Y := fun n ↦
          ⟨e.symm ⁻¹' (a n : Set X), (a n).isClopen.preimage e.symm.continuous⟩
        have hpre : e ⁻¹' closure (⋃ n : ℕ, (b n : Set Y)) =
            closure (⋃ n : ℕ, (a n : Set X)) := by
          ext x
          have himg : (⋃ n : ℕ, (b n : Set Y)) = e '' (⋃ n : ℕ, (a n : Set X)) := by
            rw [Set.image_iUnion]
            refine Set.iUnion_congr fun n ↦ ?_
            exact (Homeomorph.image_eq_preimage_symm e (a n : Set X)).symm
          rw [Set.mem_preimage, himg, ← Homeomorph.image_closure, e.injective.mem_set_image]
        rw [← hpre]
        exact (IsSigmaStoneSpace.isClopen_closure_iUnion_clopens b).preimage e.continuous }

/-- Spatial $\sigma$-Stone characterization: a Stone space `X` is a $\sigma$-Stone space if its
Stone spectrum `StoneSpectrum (TopologicalSpace.Clopens X)` is a $\sigma$-Stone space. -/
theorem IsSigmaStoneSpace.of_stoneSpectrum {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TotallyDisconnectedSpace X]
    (h : IsSigmaStoneSpace (StoneSpectrum (TopologicalSpace.Clopens X))) :
    IsSigmaStoneSpace X :=
  @IsSigmaStoneSpace.of_homeomorph X (StoneSpectrum (TopologicalSpace.Clopens X)) _ _ h
    (StoneSpectrum.evalHomeomorph X)

/-- A continuous map $f : C(X, Y)$ between $\sigma$-Stone spaces is *$\sigma$-continuous* if the
clopen pullback $f^{-1} : \mathrm{Clopen}(Y) \to \mathrm{Clopen}(X)$ preserves countable joins. -/
def IsSigmaContinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [IsSigmaStoneSpace X] [IsSigmaStoneSpace Y] (f : C(X, Y)) : Prop :=
  ∀ a : ℕ → TopologicalSpace.Clopens Y,
    TopologicalSpace.Clopens.comap f (SigmaBooleanAlgebra.csup a) =
      SigmaBooleanAlgebra.csup (fun n ↦ TopologicalSpace.Clopens.comap f (a n))

/-- The identity map on any $\sigma$-Stone space is $\sigma$-continuous. -/
theorem isSigmaContinuous_id {X : Type*} [TopologicalSpace X] [IsSigmaStoneSpace X] :
    IsSigmaContinuous (ContinuousMap.id X) := fun _ ↦ by
  simp only [TopologicalSpace.Clopens.comap_id]

/-- Composition of $\sigma$-continuous maps between $\sigma$-Stone spaces is $\sigma$-continuous. -/
theorem IsSigmaContinuous.comp {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [IsSigmaStoneSpace X] [IsSigmaStoneSpace Y] [IsSigmaStoneSpace Z]
    {g : C(Y, Z)} {f : C(X, Y)} (hg : IsSigmaContinuous g) (hf : IsSigmaContinuous f) :
    IsSigmaContinuous (g.comp f) := by
  intro a
  rw [TopologicalSpace.Clopens.comap_comp, hg, hf]
  simp only [TopologicalSpace.Clopens.comap_comp]

/-- Contravariant morphism duality for $\sigma$-Boolean algebras and $\sigma$-Stone spaces:
`StoneSpectrum.comap h` is $\sigma$-continuous if and only if `h` preserves countable joins. -/
theorem isSigmaContinuous_comap_iff {A B : Type*} [SigmaBooleanAlgebra A] [SigmaBooleanAlgebra B]
    (h : BoundedLatticeHom A B) :
    IsSigmaContinuous (StoneSpectrum.comap h) ↔
      ∀ a : ℕ → A, h (SigmaBooleanAlgebra.csup a) = SigmaBooleanAlgebra.csup (fun n ↦ h (a n)) := by
  refine ⟨fun hcont a ↦ ?_, fun hcsup K ↦ ?_⟩
  · have h1 := hcont (fun n ↦ StoneSpectrum.basicClopen (a n))
    have h2 : SigmaBooleanAlgebra.csup (fun n ↦ StoneSpectrum.basicClopen (a n)) =
        StoneSpectrum.basicClopen (SigmaBooleanAlgebra.csup a) := by
      have hm := OrderIso.map_csup (StoneSpectrum.clopensOrderIso A) a
      simp only [StoneSpectrum.clopensOrderIso_apply] at hm
      exact hm.symm
    rw [h2, StoneSpectrum.clopens_comap_comap_basicClopen] at h1
    have h3 : (fun n ↦ TopologicalSpace.Clopens.comap (StoneSpectrum.comap h)
          (StoneSpectrum.basicClopen (a n))) =
        fun n ↦ StoneSpectrum.basicClopen (h (a n)) :=
      funext fun n ↦ StoneSpectrum.clopens_comap_comap_basicClopen h (a n)
    have h4 : SigmaBooleanAlgebra.csup (fun n ↦ StoneSpectrum.basicClopen (h (a n))) =
        StoneSpectrum.basicClopen (SigmaBooleanAlgebra.csup fun n ↦ h (a n)) := by
      have hm := OrderIso.map_csup (StoneSpectrum.clopensOrderIso B) (fun n ↦ h (a n))
      simp only [StoneSpectrum.clopensOrderIso_apply] at hm
      exact hm.symm
    rw [h3, h4] at h1
    exact StoneSpectrum.basicClopen_injective h1
  · let a : ℕ → A := fun n ↦ (StoneSpectrum.clopensOrderIso A).symm (K n)
    have hK : K = fun n ↦ StoneSpectrum.basicClopen (a n) := funext fun n ↦ by
      rw [← StoneSpectrum.clopensOrderIso_apply, OrderIso.apply_symm_apply]
    have h2 : SigmaBooleanAlgebra.csup (fun n ↦ StoneSpectrum.basicClopen (a n)) =
        StoneSpectrum.basicClopen (SigmaBooleanAlgebra.csup a) := by
      have hm := OrderIso.map_csup (StoneSpectrum.clopensOrderIso A) a
      simp only [StoneSpectrum.clopensOrderIso_apply] at hm
      exact hm.symm
    have h4 : SigmaBooleanAlgebra.csup (fun n ↦ StoneSpectrum.basicClopen (h (a n))) =
        StoneSpectrum.basicClopen (SigmaBooleanAlgebra.csup fun n ↦ h (a n)) := by
      have hm := OrderIso.map_csup (StoneSpectrum.clopensOrderIso B) (fun n ↦ h (a n))
      simp only [StoneSpectrum.clopensOrderIso_apply] at hm
      exact hm.symm
    rw [hK, h2, StoneSpectrum.clopens_comap_comap_basicClopen, hcsup, ← h4]
    simp

end SigmaStoneDuality

/-! ### Baire null-sets and meagreness in topological and Stone spaces -/

section BaireNullSets

variable {X : Type*} [TopologicalSpace X]

/-- A *basic null-set* in a topological space `X` is a countable intersection of clopen sets
whose interior is empty. -/
def IsBasicNullSet (s : Set X) : Prop :=
  ∃ a : ℕ → TopologicalSpace.Clopens X,
    s = (⋂ n : ℕ, (a n : Set X)) ∧ interior (⋂ n : ℕ, (a n : Set X)) = ∅

/-- A *Baire null-set* in a topological space `X` is a subset covered by countably many basic
null-sets. -/
def IsBaireNullSet (s : Set X) : Prop :=
  ∃ S : ℕ → Set X, (∀ n : ℕ, IsBasicNullSet (S n)) ∧ s ⊆ ⋃ n : ℕ, S n

/-- Every basic null-set is a Baire null-set. -/
theorem IsBasicNullSet.isBaireNullSet {s : Set X} (hs : IsBasicNullSet s) : IsBaireNullSet s :=
  ⟨fun _ ↦ s, fun _ ↦ hs, fun _ hx ↦ Set.mem_iUnion.mpr ⟨0, hx⟩⟩

/-- The empty set is a Baire null-set in every topological space. -/
@[simp]
theorem isBaireNullSet_empty : IsBaireNullSet (∅ : Set X) :=
  ⟨fun _ ↦ ∅, fun _ ↦ ⟨fun _ ↦ ⊥, by ext x; simp, by
    rw [Set.iInter_const, TopologicalSpace.Clopens.coe_bot, interior_empty]⟩, Set.empty_subset _⟩

/-- Every subset of a Baire null-set is a Baire null-set. -/
theorem IsBaireNullSet.mono {s t : Set X} (hst : s ⊆ t) (ht : IsBaireNullSet t) :
    IsBaireNullSet s := by
  obtain ⟨S, hS, htS⟩ := ht
  exact ⟨S, hS, hst.trans htS⟩

/-- Countable unions of Baire null-sets are Baire null-sets. -/
theorem isBaireNullSet_iUnion {S : ℕ → Set X} (hS : ∀ n : ℕ, IsBaireNullSet (S n)) :
    IsBaireNullSet (⋃ n : ℕ, S n) := by
  choose T hT_basic hST using hS
  refine ⟨fun k ↦ T (Nat.unpair k).1 (Nat.unpair k).2,
    fun k ↦ hT_basic _ _, Set.iUnion_subset fun n x hx ↦ ?_⟩
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (hST n hx)
  refine Set.mem_iUnion.mpr ⟨Nat.pair n m, ?_⟩
  simpa only [Nat.unpair_pair] using hm

/-- Finite unions of Baire null-sets are Baire null-sets. -/
theorem isBaireNullSet_union {s t : Set X} (hs : IsBaireNullSet s) (ht : IsBaireNullSet t) :
    IsBaireNullSet (s ∪ t) := by
  have heq : s ∪ t = ⋃ n : ℕ, if n = 0 then s else t := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro (hx | hx)
      · exact ⟨0, by simp [hx]⟩
      · exact ⟨1, by simp [hx]⟩
    · rintro ⟨n, hn⟩
      split_ifs at hn <;> simp [hn]
  rw [heq]
  refine isBaireNullSet_iUnion fun n ↦ ?_
  split_ifs <;> assumption

/-- Every basic null-set is nowhere dense. -/
theorem IsBasicNullSet.isNowhereDense {s : Set X} (hs : IsBasicNullSet s) : IsNowhereDense s := by
  obtain ⟨a, rfl, hint⟩ := hs
  have hcl : IsClosed (⋂ n : ℕ, (a n : Set X)) :=
    @isClosed_iInter X ℕ _ _ fun n ↦ (a n).isClopen.isClosed
  rw [IsNowhereDense, hcl.closure_eq, hint]

/-- Every Baire null-set is meagre. -/
theorem IsBaireNullSet.isMeagre {s : Set X} (hs : IsBaireNullSet s) : IsMeagre s := by
  obtain ⟨S, hS, hsS⟩ := hs
  refine IsMeagre.mono hsS ?_
  rw [isMeagre_iff_countable_union_isNowhereDense]
  refine ⟨Set.range S, ?_, Set.countable_range S, Set.Subset.rfl⟩
  rintro _ ⟨n, rfl⟩
  exact (hS n).isNowhereDense

/-- In a Baire space (in particular, any compact Hausdorff Stone space), no nonempty open set is a
Baire null-set. -/
theorem not_isBaireNullSet_of_isOpen_nonempty [BaireSpace X] {U : Set X}
    (hUo : IsOpen U) (hUne : U.Nonempty) : ¬ IsBaireNullSet U := fun hU ↦
  not_isMeagre_of_isOpen hUo hUne hU.isMeagre

end BaireNullSets

/-! ### Nontrivial positive and separation witnesses -/

section Witnesses

/-- Positive witness: `Set ℕ` is a nontrivial $\sigma$-Boolean algebra. -/
theorem exists_nontrivial_sigmaBooleanAlgebra :
    ∃ (B : Type) (_ : SigmaBooleanAlgebra B), Nontrivial B :=
  ⟨Set ℕ, inferInstance, inferInstance⟩

/-- Positive spatial witness: the Stone–Čech compactification `StoneSpectrum (Set ℕ)` is a
nontrivial $\sigma$-Stone space. -/
theorem exists_nontrivial_isSigmaStoneSpace :
    ∃ (X : Type) (_ : TopologicalSpace X), IsSigmaStoneSpace X ∧ Nontrivial X := by
  have hne : Nonempty (StoneSpectrum (Set ℕ)) :=
    StoneSpectrum.nonempty_iff_nontrivial.mpr inferInstance
  obtain ⟨U₀⟩ := hne
  have hnotle : ¬ (({0} : Set ℕ) ≤ ({1} : Set ℕ)) := fun h ↦ by
    have : (0 : ℕ) ∈ ({1} : Set ℕ) := h rfl
    simp at this
  obtain ⟨P₁, hP₁, h0P₁, h1P₁⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnotle
  have hnotle₂ : ¬ (({1} : Set ℕ) ≤ ({0} : Set ℕ)) := fun h ↦ by
    have : (1 : ℕ) ∈ ({0} : Set ℕ) := h rfl
    simp at this
  obtain ⟨P₂, hP₂, h1P₂, h0P₂⟩ := Order.PFilter.exists_isPrime_mem_notMem_of_not_le hnotle₂
  refine ⟨StoneSpectrum (Set ℕ), inferInstance, inferInstance,
    ⟨⟨⟨P₁, hP₁⟩, ⟨P₂, hP₂⟩, fun heq ↦ h0P₂ ?_⟩⟩⟩
  have hmem : ({0} : Set ℕ) ∈ (⟨P₁, hP₁⟩ : StoneSpectrum (Set ℕ)) := h0P₁
  rw [heq] at hmem
  exact hmem

/-- Separation witness: the Cantor space `ℕ → Bool` is a compact Hausdorff totally disconnected
Stone space that fails `IsSigmaStoneSpace`. -/
theorem not_isSigmaStoneSpace_cantor : ¬ IsSigmaStoneSpace (ℕ → Bool) := by
  intro hsig
  let a : ℕ → TopologicalSpace.Clopens (ℕ → Bool) := fun n ↦
    ⟨((fun f : ℕ → Bool ↦ f (2 * n + 1)) ⁻¹' {true}) ∩
        (⋂ k ∈ Finset.range (n + 1), (fun f : ℕ → Bool ↦ f (2 * k)) ⁻¹' {false}),
      IsClopen.inter
        ((isClopen_discrete ({true} : Set Bool)).preimage (continuous_apply (2 * n + 1)))
        (isClopen_biInter_finset fun k _ ↦
          (isClopen_discrete ({false} : Set Bool)).preimage (continuous_apply (2 * k)))⟩
  let U : Set (ℕ → Bool) := ⋃ n : ℕ, (a n : Set (ℕ → Bool))
  have hcl : IsClopen (closure U) := hsig.isClopen_closure_iUnion_clopens a
  let z : ℕ → Bool := fun _ ↦ false
  have hz_cl : z ∈ closure U := by
    rw [mem_closure_iff]
    intro W hWo hzW
    rw [isOpen_pi_iff] at hWo
    obtain ⟨s, u, hu, hsu⟩ := hWo z hzW
    let N : ℕ := s.sup id + 1
    let g : ℕ → Bool := fun i ↦ decide (i = 2 * N + 1)
    have hgW : g ∈ W := by
      refine hsu (Set.mem_pi.mpr fun i hi ↦ ?_)
      have hne : i ≠ 2 * N + 1 := by
        have hle : i ≤ s.sup id := Finset.le_sup (f := id) hi
        omega
      have hgi : g i = z i := by simp [g, z, hne]
      rw [hgi]
      exact (hu i hi).2
    have hgU : g ∈ U := by
      refine Set.mem_iUnion.mpr ⟨N, ?_⟩
      refine ⟨by simp [g], Set.mem_iInter₂.mpr fun k _ ↦ ?_⟩
      have hne : 2 * k ≠ 2 * N + 1 := by omega
      simp [g, hne]
    exact ⟨g, hgW, hgU⟩
  have hnhds : closure U ∈ nhds z := hcl.isOpen.mem_nhds hz_cl
  rw [nhds_pi, Filter.mem_pi] at hnhds
  obtain ⟨s, hs_fin, t, ht_nhds, hst⟩ := hnhds
  let sf : Finset ℕ := hs_fin.toFinset
  let M : ℕ := sf.sup id + 1
  let g : ℕ → Bool := fun i ↦ decide (i = 2 * M)
  have hg_cl : g ∈ closure U := by
    refine hst (Set.mem_pi.mpr fun i hi ↦ ?_)
    have hne : i ≠ 2 * M := by
      have hle : i ≤ sf.sup id := Finset.le_sup (f := id) (hs_fin.mem_toFinset.mpr hi)
      omega
    have hgi : g i = z i := by simp [g, z, hne]
    rw [hgi]
    exact mem_of_mem_nhds (ht_nhds i)
  let V : Set (ℕ → Bool) :=
    ((fun h : ℕ → Bool ↦ h (2 * M)) ⁻¹' {true}) ∩
      (⋂ n ∈ Finset.range M, (fun h : ℕ → Bool ↦ h (2 * n + 1)) ⁻¹' {false})
  have hVo : IsOpen V := by
    refine IsOpen.inter
      ((isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply (2 * M))) ?_
    exact isOpen_biInter_finset fun n _ ↦
      (isOpen_discrete ({false} : Set Bool)).preimage (continuous_apply (2 * n + 1))
  have hgV : g ∈ V := by
    refine ⟨by simp [g], Set.mem_iInter₂.mpr fun n hn ↦ ?_⟩
    rw [Finset.mem_range] at hn
    have hne : 2 * n + 1 ≠ 2 * M := by omega
    simp [g, hne]
  rw [mem_closure_iff] at hg_cl
  obtain ⟨h, hhV, hhU⟩ := hg_cl V hVo hgV
  obtain ⟨n, hhn⟩ := Set.mem_iUnion.mp hhU
  rcases hhn with ⟨hh_odd, hh_even⟩
  rcases hhV with ⟨hh_2M, hh_lt⟩
  by_cases hMn : M ≤ n
  · have hM_mem : M ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    have hfalse : h (2 * M) = false := Set.mem_iInter₂.mp hh_even M hM_mem
    exact Bool.false_ne_true (hfalse.symm.trans (Set.mem_preimage.mp hh_2M))
  · push Not at hMn
    have hn_mem : n ∈ Finset.range M := Finset.mem_range.mpr hMn
    have hfalse : h (2 * n + 1) = false := Set.mem_iInter₂.mp hh_lt n hn_mem
    exact Bool.false_ne_true (hfalse.symm.trans (Set.mem_preimage.mp hh_odd))

end Witnesses

