module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.FunLike.Basic

import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

/-!
# Poset-Valued Relational Structures, Morphisms, and Cores

This module develops the general theory of relational structures whose relations take values in an
arbitrary partially ordered set `P`, specializing at `P = Bool` to classical relational structures
and at discrete partial orders to full-homomorphism structures, together with their homomorphisms,
induced substructure embeddings, isomorphisms, homomorphic equivalence, finite signatures and
digraph correspondence, and the existence and uniqueness up to isomorphism of cores of finite
structures under standard Lean axioms.

## Main definitions

* `PaperLib.RelStruct`: a `P`-valued relational structure of signature `ar : ι → ℕ` on domain `V`.
* `PaperLib.RelStruct.Hom`, `PaperLib.RelStruct.Embed`, `PaperLib.RelStruct.Iso`,
  `PaperLib.RelStruct.HomEquiv`: order-preserving homomorphisms, induced embeddings, isomorphisms,
  and homomorphic equivalence.
* `PaperLib.RelStruct.induce`, `PaperLib.RelStruct.deleteVertex`, `PaperLib.RelStruct.mapVal`,
  `PaperLib.RelStruct.mapSig`: induced substructures, single-vertex deletion, poset transport, and
  signature reindexing.
* `PaperLib.FinSignature`, `PaperLib.FinRelStruct`: finite signatures and finite structures on
  `Fin numVerts`, with `FinRelStruct.ofDigraph` and `FinRelStruct.toDigraph`.
* `PaperLib.RelStruct.IsCore`: core structures (every endomorphism is bijective).

## Main results

* `PaperLib.RelStruct.Hom.toEmbedOfRetract`: a homomorphism admitting a retraction is an induced
  substructure embedding.
* `PaperLib.RelStruct.hom_mapVal_iff`: order embeddings `P ↪o P'` preserve and reflect homomorphism
  existence.
* `PaperLib.RelStruct.Hom.toIsoOfBijective`: on a finite vertex domain, every bijective endomorphism
  is an automorphism.
* `PaperLib.RelStruct.exists_core_induce`, `PaperLib.RelStruct.IsCore.iso_of_homEquiv`,
  `PaperLib.FinRelStruct.exists_core`: every finite poset-valued relational structure admits an
  induced core substructure unique up to isomorphism within its homomorphic equivalence class.
* `PaperLib.RelStruct.isCore_mapVal_iff`: order embeddings preserve and reflect coreness.

## References

* P. Hell and J. Nešetřil, *Graphs and Homomorphisms*, Oxford Lecture Series in Mathematics and
  Its Applications, vol. 28, Oxford University Press, 2004, ISBN 978-0-19-852817-3.
* T. Feder and M. Y. Vardi, *The computational structure of monotone monadic SNP and constraint
  satisfaction: A study through Datalog and group theory*, SIAM Journal on Computing 28(1):57--104,
  1998, doi:10.1137/S0097539794266766.
* Alexey Barsukov, Mamadou Moustapha Kanté, *Generalisations of Matrix Partitions : Complexity
  and Obstructions*, arXiv:2107.13809 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Function

/-! ### 1. Poset-Valued Relational Structures and Morphisms -/

/-- A `P`-valued relational structure of signature `ar : ι → ℕ` on vertex domain `V`, interpreting
each relation symbol `r : ι` as a tuple-labelling map `(Fin (ar r) → V) → P`. -/
@[ext]
structure RelStruct {ι : Type*} (ar : ι → ℕ) (P : Type*) (V : Type*) where
  /-- Interpretation of relation symbol `r` on `ar r`-tuples of vertices. -/
  interp (r : ι) : (Fin (ar r) → V) → P

namespace RelStruct

section Morphisms

variable {ι : Type*} {ar : ι → ℕ} {P : Type*} [PartialOrder P] {V W U : Type*}

/-- A homomorphism `G → H` of `P`-valued relational structures is a vertex map `f : V → W`
satisfying `G.interp r t ≤ H.interp r (f ∘ t)` for every symbol `r` and tuple `t`. -/
@[ext]
structure Hom (G : RelStruct ar P V) (H : RelStruct ar P W) where
  /-- Underlying map on vertices. -/
  toFun : V → W
  /-- Order-monotonicity of relation labels along `toFun`. -/
  map_rel' : ∀ (r : ι) (t : Fin (ar r) → V), G.interp r t ≤ H.interp r (toFun ∘ t)

namespace Hom

instance instFunLike {G : RelStruct ar P V} {H : RelStruct ar P W} : FunLike (G.Hom H) V W where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Pointwise extensionality for `RelStruct.Hom`. -/
theorem ext' {G : RelStruct ar P V} {H : RelStruct ar P W} {f g : G.Hom H}
    (h : ∀ v, f v = g v) : f = g :=
  DFunLike.ext f g h

@[simp] theorem coe_mk {G : RelStruct ar P V} {H : RelStruct ar P W} (f : V → W)
    (hf : ∀ r t, G.interp r t ≤ H.interp r (f ∘ t)) :
    ((⟨f, hf⟩ : G.Hom H) : V → W) = f := rfl

@[simp] theorem toFun_eq_coe {G : RelStruct ar P V} {H : RelStruct ar P W} (f : G.Hom H) :
    f.toFun = f := rfl

/-- Homomorphism monotonicity of relation labels. -/
theorem map_rel {G : RelStruct ar P V} {H : RelStruct ar P W} (f : G.Hom H) (r : ι)
    (t : Fin (ar r) → V) : G.interp r t ≤ H.interp r (f ∘ t) :=
  f.map_rel' r t

/-- The identity homomorphism on `G`. -/
@[expose] def id (G : RelStruct ar P V) : G.Hom G where
  toFun := _root_.id
  map_rel' _ _ := le_rfl

@[simp] theorem id_apply (G : RelStruct ar P V) (v : V) : Hom.id G v = v := rfl

/-- Composition of relational homomorphisms. -/
@[expose] def comp {G : RelStruct ar P V} {H : RelStruct ar P W} {K : RelStruct ar P U}
    (g : H.Hom K) (f : G.Hom H) : G.Hom K where
  toFun := g ∘ f
  map_rel' r t := (f.map_rel r t).trans (g.map_rel r (f ∘ t))

@[simp] theorem comp_apply {G : RelStruct ar P V} {H : RelStruct ar P W} {K : RelStruct ar P U}
    (g : H.Hom K) (f : G.Hom H) (v : V) : g.comp f v = g (f v) := rfl

@[simp] theorem comp_id {G : RelStruct ar P V} {H : RelStruct ar P W} (f : G.Hom H) :
    f.comp (Hom.id G) = f := rfl

@[simp] theorem id_comp {G : RelStruct ar P V} {H : RelStruct ar P W} (f : G.Hom H) :
    (Hom.id H).comp f = f := rfl

/-- Associativity of homomorphism composition. -/
theorem comp_assoc {Z : Type*} {G : RelStruct ar P V} {H : RelStruct ar P W}
    {K : RelStruct ar P U} {L : RelStruct ar P Z}
    (h : K.Hom L) (g : H.Hom K) (f : G.Hom H) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Iterate an endomorphism `m` times. -/
def iterate {G : RelStruct ar P V} (f : G.Hom G) : ℕ → G.Hom G
  | 0 => Hom.id G
  | m + 1 => f.comp (iterate f m)

@[simp] theorem coe_iterate {G : RelStruct ar P V} (f : G.Hom G) (m : ℕ) :
    (f.iterate m : V → V) = (f : V → V)^[m] := by
  induction m with
  | zero => rfl
  | succ m ih => ext v; simp [iterate, Function.iterate_succ_apply', ih]

end Hom

/-- Boolean specialization of relational homomorphism preservation (`true`-tuple preservation). -/
theorem hom_bool_iff {G : RelStruct ar Bool V} {H : RelStruct ar Bool W} (f : V → W) :
    (∀ r t, G.interp r t ≤ H.interp r (f ∘ t)) ↔
      ∀ r t, G.interp r t = true → H.interp r (f ∘ t) = true := by
  simp [Bool.le_iff_imp]

/-- Boolean homomorphisms preserve `true` tuple labels. -/
theorem Hom.map_bool {G : RelStruct ar Bool V} {H : RelStruct ar Bool W} (f : G.Hom H)
    {r : ι} {t : Fin (ar r) → V} (ht : G.interp r t = true) :
    H.interp r (f ∘ t) = true := by
  have h := f.map_rel r t
  rw [ht] at h
  cases hv : H.interp r (f ∘ t)
  · exact absurd (hv ▸ h) (by decide)
  · rfl

/-- An induced substructure embedding `G ↪ H` is an injective vertex map preserving exact relation
labels (`H.interp r (e ∘ t) = G.interp r t`). -/
@[ext]
structure Embed (G : RelStruct ar P V) (H : RelStruct ar P W) extends G.Hom H where
  /-- Injectivity of the underlying vertex map. -/
  inj' : Injective toFun
  /-- Exact preservation of relation labels. -/
  map_eq' : ∀ (r : ι) (t : Fin (ar r) → V), H.interp r (toFun ∘ t) = G.interp r t

namespace Embed

instance instFunLike {G : RelStruct ar P V} {H : RelStruct ar P W} : FunLike (G.Embed H) V W where
  coe e := e.toFun
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- Constructor for `RelStruct.Embed` deriving monotonicity from exact label preservation. -/
@[expose] def mk' {G : RelStruct ar P V} {H : RelStruct ar P W} (f : V → W) (hinj : Injective f)
    (heq : ∀ r t, H.interp r (f ∘ t) = G.interp r t) : G.Embed H where
  toFun := f
  map_rel' r t := (heq r t).ge
  inj' := hinj
  map_eq' := heq

@[simp] theorem coe_mk' {G : RelStruct ar P V} {H : RelStruct ar P W} (f : V → W)
    (hinj : Injective f) (heq : ∀ r t, H.interp r (f ∘ t) = G.interp r t) :
    (mk' f hinj heq : V → W) = f := rfl

@[simp] theorem coe_toHom {G : RelStruct ar P V} {H : RelStruct ar P W} (e : G.Embed H) :
    (e.toHom : V → W) = e := rfl

/-- Injectivity of an induced embedding. -/
theorem injective {G : RelStruct ar P V} {H : RelStruct ar P W} (e : G.Embed H) : Injective e :=
  e.inj'

@[simp] theorem map_interp {G : RelStruct ar P V} {H : RelStruct ar P W} (e : G.Embed H)
    (r : ι) (t : Fin (ar r) → V) : H.interp r (e ∘ t) = G.interp r t :=
  e.map_eq' r t

/-- The identity embedding on `G`. -/
@[expose] def id (G : RelStruct ar P V) : G.Embed G :=
  mk' _root_.id injective_id fun _ _ ↦ rfl

@[simp] theorem id_apply (G : RelStruct ar P V) (v : V) : Embed.id G v = v := rfl

/-- Composition of induced embeddings. -/
@[expose] def comp {G : RelStruct ar P V} {H : RelStruct ar P W} {K : RelStruct ar P U}
    (g : H.Embed K) (f : G.Embed H) : G.Embed K :=
  mk' (g ∘ f) (g.injective.comp f.injective) fun r t ↦ by
    change K.interp r (g ∘ (f ∘ t)) = G.interp r t
    rw [g.map_interp, f.map_interp]

@[simp] theorem comp_apply {G : RelStruct ar P V} {H : RelStruct ar P W} {K : RelStruct ar P U}
    (g : H.Embed K) (f : G.Embed H) (v : V) : g.comp f v = g (f v) := rfl

end Embed

/-- A homomorphism admitting a left-inverse homomorphism (retraction) is automatically an induced
substructure embedding. -/
def Hom.toEmbedOfRetract {G : RelStruct ar P V} {H : RelStruct ar P W}
    (i : G.Hom H) (r : H.Hom G) (hri : ∀ v, r (i v) = v) : G.Embed H :=
  Embed.mk' i (fun _ _ h ↦ by simpa [hri] using congrArg r h) fun rel t ↦
    le_antisymm
      (by
        have hcomp : (fun x ↦ r (i (t x))) = t := funext fun x ↦ hri (t x)
        simpa [Function.comp_def, hcomp] using r.map_rel rel (i ∘ t))
      (i.map_rel rel t)

/-- Over any discrete partial order (`a ≤ b → a = b`), every injective homomorphism is an induced
substructure embedding. -/
def Embed.ofInjectiveHomOfDiscrete (hdisc : ∀ {a b : P}, a ≤ b → a = b)
    {G : RelStruct ar P V} {H : RelStruct ar P W} (f : G.Hom H) (hf : Injective f) :
    G.Embed H :=
  Embed.mk' f hf fun r t ↦ (hdisc (f.map_rel r t)).symm

end Morphisms

section IsoAPI

variable {ι : Type*} {ar : ι → ℕ} {P : Type*} {V W U : Type*}

/-- An isomorphism between two `P`-valued relational structures is a bijection preserving all
relation labels identically. -/
@[ext]
structure Iso (G : RelStruct ar P V) (H : RelStruct ar P W) where
  /-- Underlying bijection on vertices. -/
  toEquiv : V ≃ W
  /-- Exact preservation of relation labels. -/
  map_rel' : ∀ (r : ι) (t : Fin (ar r) → V), G.interp r t = H.interp r (toEquiv ∘ t)

namespace Iso

instance instEquivLike {G : RelStruct ar P V} {H : RelStruct ar P W} :
    EquivLike (G.Iso H) V W where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

@[simp] theorem map_interp {G : RelStruct ar P V} {H : RelStruct ar P W} (e : G.Iso H)
    (r : ι) (t : Fin (ar r) → V) : H.interp r (e ∘ t) = G.interp r t :=
  (e.map_rel' r t).symm

/-- The identity isomorphism on `G`. -/
@[expose] def refl (G : RelStruct ar P V) : G.Iso G where
  toEquiv := Equiv.refl V
  map_rel' _ _ := rfl

@[simp] theorem refl_apply (G : RelStruct ar P V) (v : V) : Iso.refl G v = v := rfl

/-- Inverse of a relational isomorphism. -/
@[expose] def symm {G : RelStruct ar P V} {H : RelStruct ar P W} (e : G.Iso H) : H.Iso G where
  toEquiv := e.toEquiv.symm
  map_rel' r t := by
    have heq : (e.toEquiv ∘ (e.toEquiv.symm ∘ t)) = t :=
      funext fun _ ↦ e.toEquiv.apply_symm_apply _
    conv_lhs => rw [← heq]
    exact e.map_interp r (e.toEquiv.symm ∘ t)

@[simp] theorem symm_apply_apply {G : RelStruct ar P V} {H : RelStruct ar P W} (e : G.Iso H)
    (v : V) : e.symm (e v) = v :=
  e.toEquiv.symm_apply_apply v

@[simp] theorem apply_symm_apply {G : RelStruct ar P V} {H : RelStruct ar P W} (e : G.Iso H)
    (w : W) : e (e.symm w) = w :=
  e.toEquiv.apply_symm_apply w

/-- Composition of relational isomorphisms. -/
@[expose] def trans {G : RelStruct ar P V} {H : RelStruct ar P W} {K : RelStruct ar P U}
    (e₁ : G.Iso H) (e₂ : H.Iso K) : G.Iso K where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_rel' r t := by
    change G.interp r t = K.interp r (e₂ ∘ (e₁ ∘ t))
    rw [e₂.map_interp, e₁.map_interp]

@[simp] theorem trans_apply {G : RelStruct ar P V} {H : RelStruct ar P W} {K : RelStruct ar P U}
    (e₁ : G.Iso H) (e₂ : H.Iso K) (v : V) : e₁.trans e₂ v = e₂ (e₁ v) := rfl

/-- Forget an isomorphism to an induced embedding. -/
@[expose] def toEmbed [PartialOrder P] {G : RelStruct ar P V} {H : RelStruct ar P W}
    (e : G.Iso H) : G.Embed H :=
  Embed.mk' e e.toEquiv.injective e.map_interp

/-- Forget an isomorphism to a homomorphism. -/
@[expose] def toHom [PartialOrder P] {G : RelStruct ar P V} {H : RelStruct ar P W} (e : G.Iso H) :
    G.Hom H :=
  e.toEmbed.toHom

@[simp] theorem coe_toEmbed [PartialOrder P] {G : RelStruct ar P V} {H : RelStruct ar P W}
    (e : G.Iso H) : (e.toEmbed : V → W) = e := rfl

@[simp] theorem coe_toHom [PartialOrder P] {G : RelStruct ar P V} {H : RelStruct ar P W}
    (e : G.Iso H) : (e.toHom : V → W) = e := rfl

/-- Precomposition with an isomorphism induces a bijection on homomorphisms. -/
def homEquivLeft [PartialOrder P] {G : RelStruct ar P V} {H : RelStruct ar P W}
    {K : RelStruct ar P U} (e : G.Iso H) : G.Hom K ≃ H.Hom K where
  toFun f := f.comp e.symm.toHom
  invFun g := g.comp e.toHom
  left_inv f := by ext v; simp
  right_inv g := by ext w; simp

/-- Postcomposition with an isomorphism induces a bijection on homomorphisms. -/
def homEquivRight [PartialOrder P] {G : RelStruct ar P V} {H : RelStruct ar P W}
    {K : RelStruct ar P U} (e : H.Iso K) : G.Hom H ≃ G.Hom K where
  toFun f := e.toHom.comp f
  invFun g := e.symm.toHom.comp g
  left_inv f := by ext v; simp
  right_inv g := by ext v; simp

end Iso

/-- Isomorphic source structures admit the same homomorphisms into any target structure. -/
theorem hom_iff_of_iso_left [PartialOrder P] {G : RelStruct ar P V} {H : RelStruct ar P W}
    {K : RelStruct ar P U} (e : G.Iso H) : Nonempty (G.Hom K) ↔ Nonempty (H.Hom K) :=
  e.homEquivLeft.nonempty_congr

/-- Homomorphism existence into isomorphic target structures is equivalent. -/
theorem hom_iff_of_iso_right [PartialOrder P] {G : RelStruct ar P V} {H : RelStruct ar P W}
    {K : RelStruct ar P U} (e : H.Iso K) : Nonempty (G.Hom H) ↔ Nonempty (G.Hom K) :=
  e.homEquivRight.nonempty_congr

end IsoAPI

section HomEquiv

variable {ι : Type*} {ar : ι → ℕ} {P : Type*} [PartialOrder P] {V W U : Type*}

/-- Homomorphic equivalence (`G ↔s H`): mutual existence of homomorphisms `G → H` and `H → G`. -/
@[expose] def HomEquiv (G : RelStruct ar P V) (H : RelStruct ar P W) : Prop :=
  Nonempty (G.Hom H) ∧ Nonempty (H.Hom G)

/-- Reflexivity of `RelStruct.HomEquiv`. -/
theorem HomEquiv.refl (G : RelStruct ar P V) : G.HomEquiv G :=
  ⟨⟨Hom.id G⟩, ⟨Hom.id G⟩⟩

@[simp] theorem homEquiv_self (G : RelStruct ar P V) : G.HomEquiv G :=
  HomEquiv.refl G

/-- Symmetry of `RelStruct.HomEquiv`. -/
theorem HomEquiv.symm {G : RelStruct ar P V} {H : RelStruct ar P W} (h : G.HomEquiv H) :
    H.HomEquiv G :=
  ⟨h.2, h.1⟩

/-- Symmetry equivalence for `RelStruct.HomEquiv`. -/
theorem homEquiv_comm {G : RelStruct ar P V} {H : RelStruct ar P W} :
    G.HomEquiv H ↔ H.HomEquiv G :=
  ⟨HomEquiv.symm, HomEquiv.symm⟩

/-- Transitivity of `RelStruct.HomEquiv`. -/
theorem HomEquiv.trans {G : RelStruct ar P V} {H : RelStruct ar P W} {K : RelStruct ar P U}
    (h₁ : G.HomEquiv H) (h₂ : H.HomEquiv K) : G.HomEquiv K :=
  ⟨let ⟨f₁⟩ := h₁.1; let ⟨f₂⟩ := h₂.1; ⟨f₂.comp f₁⟩,
   let ⟨g₁⟩ := h₁.2; let ⟨g₂⟩ := h₂.2; ⟨g₁.comp g₂⟩⟩

/-- Isomorphic structures are homomorphically equivalent. -/
theorem Iso.homEquiv {G : RelStruct ar P V} {H : RelStruct ar P W} (e : G.Iso H) :
    G.HomEquiv H :=
  ⟨⟨e.toHom⟩, ⟨e.symm.toHom⟩⟩

end HomEquiv

/-! ### 2. Induced Substructures, Vertex Deletion, and Transport -/

section SubstructuresAndTransport

variable {ι ι' : Type*} {ar : ι → ℕ} {P P' P'' : Type*} {V W : Type*}

/-- Substructure of `G` induced on a vertex subset `S : Set V`. -/
@[expose] def induce (G : RelStruct ar P V) (S : Set V) : RelStruct ar P S where
  interp r t := G.interp r (Subtype.val ∘ t)

@[simp] theorem induce_interp (G : RelStruct ar P V) (S : Set V) (r : ι)
    (t : Fin (ar r) → S) : (G.induce S).interp r t = G.interp r (Subtype.val ∘ t) := rfl

/-- Canonical induced embedding `G.induce S ↪ G`. -/
@[expose] def induceEmbed [PartialOrder P] (G : RelStruct ar P V) (S : Set V) :
    (G.induce S).Embed G :=
  Embed.mk' Subtype.val Subtype.val_injective fun _ _ ↦ rfl

/-- Canonical inclusion homomorphism `G.induce S → G`. -/
@[expose] def induceHom [PartialOrder P] (G : RelStruct ar P V) (S : Set V) :
    (G.induce S).Hom G :=
  (G.induceEmbed S).toHom

@[simp] theorem coe_induceEmbed [PartialOrder P] (G : RelStruct ar P V) (S : Set V) :
    (G.induceEmbed S : S → V) = Subtype.val := rfl

@[simp] theorem coe_induceHom [PartialOrder P] (G : RelStruct ar P V) (S : Set V) :
    (G.induceHom S : S → V) = Subtype.val := rfl

/-- Subset inclusion `S ⊆ T` induces an embedding `G.induce S ↪ G.induce T`. -/
def embedInduceOfSubset [PartialOrder P] (G : RelStruct ar P V) {S T : Set V} (hST : S ⊆ T) :
    (G.induce S).Embed (G.induce T) :=
  Embed.mk' (Set.inclusion hST) (Set.inclusion_injective hST) fun _ _ ↦ rfl

/-- The substructure of `G` obtained by deleting a single vertex `v`. -/
@[expose] def deleteVertex (G : RelStruct ar P V) (v : V) : RelStruct ar P {x : V // x ≠ v} :=
  G.induce {x | x ≠ v}

@[simp] theorem deleteVertex_interp (G : RelStruct ar P V) (v : V) (r : ι)
    (t : Fin (ar r) → {x : V // x ≠ v}) :
    (G.deleteVertex v).interp r t = G.interp r (Subtype.val ∘ t) := rfl

/-- Canonical induced embedding `G.deleteVertex v ↪ G`. -/
def deleteVertexEmbed [PartialOrder P] (G : RelStruct ar P V) (v : V) :
    (G.deleteVertex v).Embed G :=
  G.induceEmbed {x | x ≠ v}

/-- Transport a relational structure along a map `f : P → P'` on tuple labels. -/
@[expose] def mapVal (f : P → P') (G : RelStruct ar P V) : RelStruct ar P' V where
  interp r t := f (G.interp r t)

@[simp] theorem mapVal_interp (f : P → P') (G : RelStruct ar P V) (r : ι)
    (t : Fin (ar r) → V) : (G.mapVal f).interp r t = f (G.interp r t) := rfl

@[simp] theorem mapVal_comp (f : P → P') (g : P' → P'') (G : RelStruct ar P V) :
    (G.mapVal f).mapVal g = G.mapVal (g ∘ f) := rfl

@[simp] theorem mapVal_induce (f : P → P') (G : RelStruct ar P V) (S : Set V) :
    (G.induce S).mapVal f = (G.mapVal f).induce S := rfl

/-- Push a homomorphism forward along a monotone map `e : P →o P'`. -/
@[expose] def Hom.mapVal [PartialOrder P] [PartialOrder P'] (e : P →o P')
    {G : RelStruct ar P V} {H : RelStruct ar P W} (f : G.Hom H) :
    (G.mapVal e).Hom (H.mapVal e) where
  toFun := f
  map_rel' r t := e.monotone (f.map_rel r t)

@[simp] theorem Hom.coe_mapVal [PartialOrder P] [PartialOrder P'] (e : P →o P')
    {G : RelStruct ar P V} {H : RelStruct ar P W} (f : G.Hom H) :
    (f.mapVal e : V → W) = f := rfl

/-- An order embedding `e : P ↪o P'` induces a bijection between `G.Hom H` and
`(G.mapVal e).Hom (H.mapVal e)`. -/
def homEquivMapVal [PartialOrder P] [PartialOrder P'] (e : P ↪o P')
    (G : RelStruct ar P V) (H : RelStruct ar P W) :
    G.Hom H ≃ (G.mapVal e).Hom (H.mapVal e) where
  toFun f := f.mapVal e.toOrderHom
  invFun g := ⟨g, fun r t ↦ e.map_rel_iff.mp (g.map_rel r t)⟩
  left_inv f := by ext; rfl
  right_inv g := by ext; rfl

/-- Order embeddings preserve and reflect homomorphism existence under `mapVal`. -/
theorem hom_mapVal_iff [PartialOrder P] [PartialOrder P'] (e : P ↪o P')
    {G : RelStruct ar P V} {H : RelStruct ar P W} :
    Nonempty ((G.mapVal e).Hom (H.mapVal e)) ↔ Nonempty (G.Hom H) :=
  (homEquivMapVal e G H).symm.nonempty_congr

/-- Order embeddings induce bijections on induced substructure embeddings. -/
def embedEquivMapVal [PartialOrder P] [PartialOrder P'] (e : P ↪o P')
    (G : RelStruct ar P V) (H : RelStruct ar P W) :
    G.Embed H ≃ (G.mapVal e).Embed (H.mapVal e) where
  toFun f := Embed.mk' f f.injective fun r t ↦ by simp
  invFun g := Embed.mk' g g.injective fun r t ↦ e.injective (g.map_interp r t)
  left_inv f := by ext; rfl
  right_inv g := by ext; rfl

/-- Injective value maps induce bijections on relational isomorphisms. -/
def isoEquivMapValOfInjective {f : P → P'} (hf : Injective f)
    (G : RelStruct ar P V) (H : RelStruct ar P W) :
    G.Iso H ≃ (G.mapVal f).Iso (H.mapVal f) where
  toFun e := ⟨e.toEquiv, fun r t ↦ congrArg f (e.map_rel' r t)⟩
  invFun e := ⟨e.toEquiv, fun r t ↦ hf (e.map_rel' r t)⟩
  left_inv e := by ext; rfl
  right_inv e := by ext; rfl

/-- Reindex relation symbols of a structure along `f : ι' → ι`. -/
@[expose] def mapSig (f : ι' → ι) (G : RelStruct ar P V) : RelStruct (ar ∘ f) P V where
  interp r' t := G.interp (f r') t

@[simp] theorem mapSig_interp (f : ι' → ι) (G : RelStruct ar P V) (r' : ι')
    (t : Fin (ar (f r')) → V) : (G.mapSig f).interp r' t = G.interp (f r') t := rfl

/-- Signature reindexing preserves homomorphisms. -/
def Hom.mapSig [PartialOrder P] (f : ι' → ι) {G : RelStruct ar P V} {H : RelStruct ar P W}
    (h : G.Hom H) : (G.mapSig f).Hom (H.mapSig f) where
  toFun := h
  map_rel' r' t := h.map_rel (f r') t

/-- Surjective signature reindexing preserves and reflects homomorphism existence. -/
theorem hom_mapSig_iff_of_surjective [PartialOrder P] {f : ι' → ι} (hf : Surjective f)
    {G : RelStruct ar P V} {H : RelStruct ar P W} :
    Nonempty ((G.mapSig f).Hom (H.mapSig f)) ↔ Nonempty (G.Hom H) := by
  refine ⟨fun ⟨h⟩ ↦ ⟨⟨h, fun r t ↦ ?_⟩⟩, fun ⟨h⟩ ↦ ⟨h.mapSig f⟩⟩
  obtain ⟨r', rfl⟩ := hf r
  exact h.map_rel r' t

end SubstructuresAndTransport

/-! ### 3. Cores and Uniqueness up to Isomorphism -/

section Cores

variable {ι : Type*} {ar : ι → ℕ} {P : Type*} [PartialOrder P] {V W V₁ V₂ : Type*}

/-- A relational structure `C` is a **core** if every endomorphism `f : C.Hom C` is bijective. -/
@[expose] def IsCore (C : RelStruct ar P V) : Prop :=
  ∀ f : C.Hom C, Bijective f

/-- Characterization of `RelStruct.IsCore`. -/
theorem isCore_iff {C : RelStruct ar P V} : C.IsCore ↔ ∀ f : C.Hom C, Bijective f := .rfl

/-- Isomorphisms transfer `RelStruct.IsCore`. -/
theorem IsCore.of_iso {C₁ : RelStruct ar P V} {C₂ : RelStruct ar P W} (e : C₁.Iso C₂)
    (h : C₁.IsCore) : C₂.IsCore := fun f ↦ by
  let f₁ : C₁.Hom C₁ := (e.symm.toHom.comp f).comp e.toHom
  have hcomp : (f : W → W) = e ∘ f₁ ∘ e.symm := by ext w; simp [f₁]
  rw [hcomp]
  exact e.toEquiv.bijective.comp ((h f₁).comp e.symm.toEquiv.bijective)

/-- Relational isomorphisms preserve and reflect coreness. -/
theorem Iso.isCore_iff {C₁ : RelStruct ar P V} {C₂ : RelStruct ar P W} (e : C₁.Iso C₂) :
    C₁.IsCore ↔ C₂.IsCore :=
  ⟨IsCore.of_iso e, IsCore.of_iso e.symm⟩

/-- On a finite vertex domain, every bijective endomorphism of a `P`-valued relational structure is
an automorphism (via its finite order in `Equiv.Perm V`). -/
noncomputable def Hom.toIsoOfBijective [Finite V] {C : RelStruct ar P V} (f : C.Hom C)
    (hf : Bijective f) : C.Iso C where
  toEquiv := Equiv.ofBijective f hf
  map_rel' r t := by
    classical
    have : Finite (Equiv.Perm V) := Finite.of_injective _ DFunLike.coe_injective
    let e : Equiv.Perm V := Equiv.ofBijective f hf
    let n : ℕ := orderOf e
    have hn_pos : 0 < n := orderOf_pos e
    have hpow : ∀ k (v : V), (e ^ k) v = (f : V → V)^[k] v := fun k v ↦ by
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]; rfl
    have hinv : ∀ v : V, (f : V → V)^[n - 1] (f v) = v := fun v ↦ by
      have he : e ^ (n - 1) * e = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hn_pos]
        exact pow_orderOf_eq_one e
      calc (f : V → V)^[n - 1] (f v) = (e ^ (n - 1)) (e v) := (hpow (n - 1) (e v)).symm
        _ = (e ^ (n - 1) * e) v := rfl
        _ = (1 : Equiv.Perm V) v := by rw [he]
        _ = v := rfl
    have hcomp : ((f.iterate (n - 1) : C.Hom C) : V → V) ∘ (f ∘ t) = t := by
      ext i; simp only [Function.comp_apply, Hom.coe_iterate]; exact hinv (t i)
    have hback := (f.iterate (n - 1)).map_rel r (f ∘ t)
    rw [hcomp] at hback
    exact le_antisymm (f.map_rel r t) hback

@[simp] theorem Hom.coe_toIsoOfBijective [Finite V] {C : RelStruct ar P V} (f : C.Hom C)
    (hf : Bijective f) : (f.toIsoOfBijective hf : V → V) = f := by
  ext; rfl

/-- On a finite vertex domain, `C.IsCore` holds iff every endomorphism upgrades to an automorphism.
-/
theorem isCore_iff_forall_iso [Finite V] {C : RelStruct ar P V} :
    C.IsCore ↔ ∀ f : C.Hom C, ∃ e : C.Iso C, (e : V → V) = f :=
  ⟨fun h f ↦ ⟨f.toIsoOfBijective (h f), rfl⟩,
   fun h f ↦ let ⟨e, he⟩ := h f; he ▸ e.toEquiv.bijective⟩

/-- On a finite vertex domain, `C.IsCore` holds iff every endomorphism is injective. -/
theorem isCore_iff_forall_injective [Finite V] {C : RelStruct ar P V} :
    C.IsCore ↔ ∀ f : C.Hom C, Injective f :=
  ⟨fun h f ↦ (h f).injective, fun h f ↦ Finite.injective_iff_bijective.mp (h f)⟩

/-- On a finite vertex domain, `C.IsCore` holds iff every endomorphism is surjective. -/
theorem isCore_iff_forall_surjective [Finite V] {C : RelStruct ar P V} :
    C.IsCore ↔ ∀ f : C.Hom C, Surjective f :=
  ⟨fun h f ↦ (h f).surjective, fun h f ↦ Finite.surjective_iff_bijective.mp (h f)⟩

/-- Given a homomorphism `i : C → G` from a finite core `C` and any homomorphism `r₀ : G → C`,
there exists a retraction `r : G → C` with `r (i v) = v` for all `v`. -/
theorem IsCore.exists_retract_of_hom [Finite V] {C : RelStruct ar P V} (hC : C.IsCore)
    {G : RelStruct ar P W} (i : C.Hom G) (r₀ : G.Hom C) :
    ∃ r : G.Hom C, ∀ v : V, r (i v) = v := by
  let e : C.Iso C := (r₀.comp i).toIsoOfBijective (hC (r₀.comp i))
  exact ⟨e.symm.toHom.comp r₀, fun v ↦ e.symm_apply_apply v⟩

/-- Every homomorphism from a finite core `C` into a homomorphically equivalent structure `G` is an
induced substructure embedding. -/
noncomputable def IsCore.embedOfHom [Finite V] {C : RelStruct ar P V} (hC : C.IsCore)
    {G : RelStruct ar P W} (i : C.Hom G) (hGC : Nonempty (G.Hom C)) : C.Embed G :=
  let hret := hC.exists_retract_of_hom i (Classical.choice hGC)
  i.toEmbedOfRetract hret.choose hret.choose_spec

/-- Every relational structure on a finite vertex domain admits an induced core substructure
homomorphically equivalent to `G` and embedding into `G`. -/
theorem exists_core_induce [Finite V] (G : RelStruct ar P V) :
    ∃ S : Set V, (G.induce S).IsCore ∧ G.HomEquiv (G.induce S) ∧
      Nonempty ((G.induce S).Embed G) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let hasRetractOfCard (n : ℕ) : Prop :=
    ∃ S : Finset V, S.card = n ∧ Nonempty (G.Hom (G.induce (S : Set V)))
  have hex : ∃ n : ℕ, hasRetractOfCard n :=
    ⟨Finset.univ.card, Finset.univ, rfl, ⟨⟨fun v ↦ ⟨v, Finset.mem_univ v⟩, fun _ _ ↦ le_rfl⟩⟩⟩
  obtain ⟨S, hScard, ⟨hGS⟩⟩ := Nat.find_spec hex
  refine ⟨(S : Set V), ?_, ⟨⟨hGS⟩, ⟨G.induceHom (S : Set V)⟩⟩, ⟨G.induceEmbed (S : Set V)⟩⟩
  rw [isCore_iff_forall_surjective]
  intro f
  by_contra hnsurj
  rw [Surjective] at hnsurj
  push Not at hnsurj
  obtain ⟨y, hy⟩ := hnsurj
  let T : Finset V := Finset.univ.image fun x : (S : Set V) ↦ (f x).val
  have hTsub : T ⊆ S := fun z hz ↦ by
    rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
    exact Finset.mem_coe.mp (f x).property
  have hyT : y.val ∉ T := fun hmem ↦ by
    rcases Finset.mem_image.mp hmem with ⟨x, _, hfx⟩
    exact hy x (Subtype.ext hfx)
  have hTssub : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
    ⟨hTsub, fun heq ↦ hyT (heq.symm ▸ Finset.mem_coe.mp y.property)⟩
  have hTlt : T.card < Nat.find hex := (Finset.card_lt_card hTssub).trans_eq hScard
  let fT : (G.induce (S : Set V)).Hom (G.induce (T : Set V)) :=
    { toFun := fun x ↦ ⟨(f x).val,
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ x))⟩
      map_rel' := fun r t ↦ f.map_rel r t }
  exact Nat.not_lt_of_ge (Nat.find_min' hex ⟨T, rfl, ⟨fT.comp hGS⟩⟩) hTlt

/-- Given cores `C₁` and `C₂` with `V₁` finite and mutual homomorphisms `f : C₁ → C₂` and
`g : C₂ → C₁`, `f` upgrades to an isomorphism `C₁ ≅ C₂`. -/
noncomputable def IsCore.isoOfHomOfHom [Finite V₁]
    {C₁ : RelStruct ar P V₁} {C₂ : RelStruct ar P V₂}
    (h₁ : C₁.IsCore) (h₂ : C₂.IsCore) (f : C₁.Hom C₂) (g : C₂.Hom C₁) : C₁.Iso C₂ :=
  let hgf_bij : Bijective (g.comp f) := h₁ (g.comp f)
  let hfg_bij : Bijective (f.comp g) := h₂ (f.comp g)
  let hf_bij : Bijective f :=
    ⟨Injective.of_comp hgf_bij.injective, Surjective.of_comp hfg_bij.surjective⟩
  let iso₁ := (g.comp f).toIsoOfBijective hgf_bij
  { toEquiv := Equiv.ofBijective f hf_bij
    map_rel' := fun r t ↦ le_antisymm (f.map_rel r t) <| by
      have hiso : C₁.interp r (g ∘ (f ∘ t)) = C₁.interp r t := iso₁.map_interp r t
      exact (g.map_rel r (f ∘ t)).trans hiso.le }

@[simp] theorem IsCore.coe_isoOfHomOfHom [Finite V₁]
    {C₁ : RelStruct ar P V₁} {C₂ : RelStruct ar P V₂}
    (h₁ : C₁.IsCore) (h₂ : C₂.IsCore) (f : C₁.Hom C₂) (g : C₂.Hom C₁) :
    (h₁.isoOfHomOfHom h₂ f g : V₁ → V₂) = f := by
  ext; rfl

/-- Any two homomorphically equivalent cores (with `V₁` finite) are isomorphic. -/
theorem IsCore.iso_of_homEquiv [Finite V₁] {C₁ : RelStruct ar P V₁} {C₂ : RelStruct ar P V₂}
    (h₁ : C₁.IsCore) (h₂ : C₂.IsCore) (heq : C₁.HomEquiv C₂) : Nonempty (C₁.Iso C₂) :=
  let ⟨f⟩ := heq.1; let ⟨g⟩ := heq.2; ⟨h₁.isoOfHomOfHom h₂ f g⟩

/-- Order embeddings `P ↪o P'` preserve and reflect coreness under `mapVal`. -/
theorem isCore_mapVal_iff {P' : Type*} [PartialOrder P'] (e : P ↪o P') {C : RelStruct ar P V} :
    (C.mapVal e).IsCore ↔ C.IsCore :=
  ⟨fun h f ↦ h (homEquivMapVal e C C f), fun h g ↦ h ((homEquivMapVal e C C).symm g)⟩

end Cores

end RelStruct

/-! ### 4. Finite Signatures, Finite Relational Structures, and Digraph Bridge -/

/-- A finite relational signature specifying `numRels` relation symbols with prescribed arities. -/
@[ext]
structure FinSignature where
  /-- Number of relation symbols in the signature. -/
  numRels : ℕ
  /-- Arity of each relation symbol. -/
  arity : Fin numRels → ℕ

namespace FinSignature

/-- The signature of directed graphs (one binary relation symbol). -/
abbrev dirGraphSig : FinSignature where
  numRels := 1
  arity _ := 2

@[simp] theorem dirGraphSig_numRels : dirGraphSig.numRels = 1 := rfl

@[simp] theorem dirGraphSig_arity (i : Fin dirGraphSig.numRels) : dirGraphSig.arity i = 2 := rfl

/-- The single-relation signature `{R}` of prescribed arity `k`. -/
abbrev singleRelSig (k : ℕ) : FinSignature where
  numRels := 1
  arity _ := k

@[simp] theorem singleRelSig_numRels (k : ℕ) : (singleRelSig k).numRels = 1 := rfl

@[simp] theorem singleRelSig_arity (k : ℕ) (i : Fin (singleRelSig k).numRels) :
    (singleRelSig k).arity i = k := rfl

/-- Construct a `FinSignature` from an explicit list of arities. -/
@[expose] def ofList (L : List ℕ) : FinSignature where
  numRels := L.length
  arity i := L[i]

@[simp] theorem ofList_numRels (L : List ℕ) : (ofList L).numRels = L.length := rfl

@[simp] theorem ofList_arity (L : List ℕ) (i : Fin (ofList L).numRels) :
    (ofList L).arity i = L[i] := rfl

end FinSignature

/-- A finite `P`-valued relational structure of signature `σ` on vertex set `Fin numVerts`. -/
@[ext]
structure FinRelStruct (σ : FinSignature) (P : Type*) where
  /-- Number of vertices of the structure. -/
  numVerts : ℕ
  /-- Underlying `RelStruct` on `Fin numVerts`. -/
  struct : RelStruct σ.arity P (Fin numVerts)

namespace FinRelStruct

/-- View a decidable finite digraph on `Fin n` as a Boolean `FinRelStruct` over `dirGraphSig`. -/
@[expose] def ofDigraph {n : ℕ} (D : _root_.Digraph (Fin n)) [DecidableRel D.Adj] :
    FinRelStruct FinSignature.dirGraphSig Bool where
  numVerts := n
  struct := { interp := fun _ t ↦ decide (D.Adj (t 0) (t 1)) }

@[simp] theorem ofDigraph_numVerts {n : ℕ} (D : _root_.Digraph (Fin n)) [DecidableRel D.Adj] :
    (ofDigraph D).numVerts = n := rfl

/-- Extract the underlying digraph on `Fin G.numVerts` from a Boolean structure over `dirGraphSig`.
-/
@[expose] def toDigraph (G : FinRelStruct FinSignature.dirGraphSig Bool) :
    _root_.Digraph (Fin G.numVerts) where
  Adj u v := G.struct.interp 0 ![u, v] = true

@[simp] theorem toDigraph_adj (G : FinRelStruct FinSignature.dirGraphSig Bool)
    (u v : Fin G.numVerts) : G.toDigraph.Adj u v ↔ G.struct.interp 0 ![u, v] = true := .rfl

instance instDecidableRelToDigraphAdj (G : FinRelStruct FinSignature.dirGraphSig Bool) :
    DecidableRel G.toDigraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (G.struct.interp 0 ![u, v] = true))

@[simp] theorem toDigraph_ofDigraph {n : ℕ} (D : _root_.Digraph (Fin n)) [DecidableRel D.Adj] :
    (ofDigraph D).toDigraph = D := by
  ext u v; simp [toDigraph, ofDigraph]

@[simp] theorem ofDigraph_toDigraph (G : FinRelStruct FinSignature.dirGraphSig Bool) :
    ofDigraph G.toDigraph = G := by
  rcases G with ⟨n, s⟩
  refine FinRelStruct.ext rfl (heq_of_eq ?_)
  ext r t
  obtain rfl : r = 0 := Fin.eq_zero r
  have ht : s.interp 0 ![t 0, t 1] = s.interp 0 t :=
    congrArg (s.interp 0) (by ext i; fin_cases i <;> rfl)
  dsimp [ofDigraph, toDigraph]
  cases h : s.interp 0 t <;> simp [ht, h]

/-- Homomorphisms `ofDigraph D → ofDigraph E` correspond bijectively to `D.Adj →r E.Adj`. -/
def homEquivDigraph {n m : ℕ} (D : _root_.Digraph (Fin n)) (E : _root_.Digraph (Fin m))
    [DecidableRel D.Adj] [DecidableRel E.Adj] :
    (ofDigraph D).struct.Hom (ofDigraph E).struct ≃ (D.Adj →r E.Adj) where
  toFun f :=
    { toFun := f
      map_rel' := fun {a b} hab ↦ by
        have h0 : (ofDigraph D).struct.interp 0 ![a, b] = true := by simp [ofDigraph, hab]
        have h := f.map_bool h0
        have hcomp : (f ∘ ![a, b]) = ![f a, f b] := by ext i; fin_cases i <;> rfl
        rw [hcomp] at h
        simpa [ofDigraph] using h }
  invFun f :=
    { toFun := f
      map_rel' := fun _ t ↦ by
        rw [Bool.le_iff_imp]
        simp only [ofDigraph, decide_eq_true_eq]
        exact f.map_rel }
  left_inv f := by ext; rfl
  right_inv _ := rfl

/-- Transport a `FinRelStruct` along a map `f : P → P'` on label values. -/
@[expose] def mapVal {σ : FinSignature} {P P' : Type*} (f : P → P') (G : FinRelStruct σ P) :
    FinRelStruct σ P' where
  numVerts := G.numVerts
  struct := G.struct.mapVal f

@[simp] theorem mapVal_numVerts {σ : FinSignature} {P P' : Type*} (f : P → P')
    (G : FinRelStruct σ P) : (G.mapVal f).numVerts = G.numVerts := rfl

@[simp] theorem mapVal_struct {σ : FinSignature} {P P' : Type*} (f : P → P')
    (G : FinRelStruct σ P) : (G.mapVal f).struct = G.struct.mapVal f := rfl

/-- Every finite `P`-valued relational structure `G` admits a core `C` with
`C.numVerts ≤ G.numVerts`, homomorphically equivalent to `G` and embedding into `G`, unique up to
isomorphism among all homomorphically equivalent cores. -/
theorem exists_core {σ : FinSignature} {P : Type*} [PartialOrder P] (G : FinRelStruct σ P) :
    ∃ C : FinRelStruct σ P, C.struct.IsCore ∧ G.struct.HomEquiv C.struct ∧
      Nonempty (C.struct.Embed G.struct) ∧ C.numVerts ≤ G.numVerts ∧
      ∀ C' : FinRelStruct σ P, C'.struct.IsCore → G.struct.HomEquiv C'.struct →
        Nonempty (C.struct.Iso C'.struct) := by
  classical
  obtain ⟨S, hcore, heq, ⟨hemb⟩⟩ := G.struct.exists_core_induce
  let _ : Fintype S := Fintype.ofFinite S
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let C : FinRelStruct σ P :=
    ⟨Fintype.card S, ⟨fun r t ↦ (G.struct.induce S).interp r (e.symm ∘ t)⟩⟩
  let iso : (G.struct.induce S).Iso C.struct :=
    { toEquiv := e
      map_rel' := fun r t ↦ by
        have hcomp : e.symm ∘ (e ∘ t) = t := funext fun i ↦ e.symm_apply_apply (t i)
        simp [C, hcomp] }
  have hCcore : C.struct.IsCore := iso.isCore_iff.mp hcore
  have hCG : G.struct.HomEquiv C.struct := heq.trans iso.homEquiv
  have hle : C.numVerts ≤ G.numVerts := by
    simpa [C] using Fintype.card_le_of_injective (Subtype.val : S → Fin G.numVerts)
      Subtype.coe_injective
  exact ⟨C, hCcore, hCG, ⟨hemb.comp iso.symm.toEmbed⟩, hle,
    fun C' hC' hGC' ↦ hCcore.iso_of_homEquiv hC' (hCG.symm.trans hGC')⟩

/-- Homomorphically equivalent finite cores are isomorphic and have equal vertex counts. -/
theorem core_iso_of_homEquiv {σ : FinSignature} {P : Type*} [PartialOrder P]
    {C₁ C₂ : FinRelStruct σ P} (h₁ : C₁.struct.IsCore) (h₂ : C₂.struct.IsCore)
    (heq : C₁.struct.HomEquiv C₂.struct) :
    Nonempty (C₁.struct.Iso C₂.struct) ∧ C₁.numVerts = C₂.numVerts := by
  obtain ⟨iso⟩ := h₁.iso_of_homEquiv h₂ heq
  exact ⟨⟨iso⟩, by simpa using Fintype.card_congr iso.toEquiv⟩

-- Private non-vacuity check: the directed 3-cycle is a core while a looped 2-vertex digraph is not.
private theorem core_and_noncore_sanity :
    (∃ C : FinRelStruct FinSignature.dirGraphSig Bool, C.numVerts = 3 ∧ C.struct.IsCore) ∧
      ∃ G : FinRelStruct FinSignature.dirGraphSig Bool, G.numVerts = 2 ∧ ¬ G.struct.IsCore := by
  let C3 : FinRelStruct FinSignature.dirGraphSig Bool :=
    ⟨3, ⟨fun _ t ↦ decide ((t 0 = 0 ∧ t 1 = 1) ∨ (t 0 = 1 ∧ t 1 = 2) ∨ (t 0 = 2 ∧ t 1 = 0))⟩⟩
  let G2 : FinRelStruct FinSignature.dirGraphSig Bool :=
    ⟨2, ⟨fun _ t ↦ decide ((t 0 = 0 ∧ t 1 = 0) ∨ (t 0 = 0 ∧ t 1 = 1))⟩⟩
  refine ⟨⟨C3, rfl, fun f ↦ ?_⟩, ⟨G2, rfl, fun hcore ↦ ?_⟩⟩
  · have h01 : (f 0 = 0 ∧ f 1 = 1) ∨ (f 0 = 1 ∧ f 1 = 2) ∨ (f 0 = 2 ∧ f 1 = 0) := by
      simpa [C3] using f.map_bool (r := 0) (t := ![0, 1]) (by decide)
    have h12 : (f 1 = 0 ∧ f 2 = 1) ∨ (f 1 = 1 ∧ f 2 = 2) ∨ (f 1 = 2 ∧ f 2 = 0) := by
      simpa [C3] using f.map_bool (r := 0) (t := ![1, 2]) (by decide)
    have h20 : (f 2 = 0 ∧ f 0 = 1) ∨ (f 2 = 1 ∧ f 0 = 2) ∨ (f 2 = 2 ∧ f 0 = 0) := by
      simpa [C3] using f.map_bool (r := 0) (t := ![2, 0]) (by decide)
    have hne01 : f 0 ≠ f 1 := by
      rcases h01 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> intro e <;> rw [a, b] at e <;>
        exact absurd e (by decide)
    have hne12 : f 1 ≠ f 2 := by
      rcases h12 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> intro e <;> rw [a, b] at e <;>
        exact absurd e (by decide)
    have hne20 : f 2 ≠ f 0 := by
      rcases h20 with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> intro e <;> rw [a, b] at e <;>
        exact absurd e (by decide)
    refine Finite.injective_iff_bijective.mp fun x y hxy ↦ ?_
    fin_cases x <;> fin_cases y <;>
      first | rfl | exact absurd hxy hne01 | exact absurd hxy.symm hne01
            | exact absurd hxy hne12 | exact absurd hxy.symm hne12
            | exact absurd hxy hne20 | exact absurd hxy.symm hne20
  · let collapse : G2.struct.Hom G2.struct :=
      ⟨fun _ ↦ 0, fun r _ ↦ by
        obtain rfl := Fin.eq_zero r
        rw [Bool.le_iff_imp]; intro _; simp [G2]⟩
    have h01 : (0 : Fin 2) = 1 := (hcore collapse).injective rfl
    exact absurd h01 (by decide)

end FinRelStruct

end PaperLib
