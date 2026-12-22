/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Enriched.LocallyPreordered
public import Mathlib.CategoryTheory.Category.RelCat
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
public import Mathlib.Order.UpperLower.CompleteLattice

/-!
# Boolean Distributors Between Preorders

A *Boolean distributor* (also called a monotone relation, weakening relation, or profunctor enriched
over the two-element truth-value quantale $\mathbf{2} = \{\bot < \top\}$) from a preorder $P$ to a
preorder $Q$ is a relation $d : P \to Q \to \mathrm{Prop}$ that is contravariant (downward-closed)
in $P$ and covariant (upward-closed) in $Q$: whenever $p_1 \le p_2$ in $P$, $q_1 \le q_2$ in $Q$,
and $d(p_2, q_1)$ holds, $d(p_1, q_2)$ also holds.

This module constructs the quantale-enriched compact closed category `Preord.Distributor`,
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Category structure**: objects are bundled preorders (`Preord.{u}`), identity distributors are
   the order relations $(1_P)(p, p') \iff p \le p'$, and relational composition is existential
   witness quantification $(d_1 \gg d_2)(p, r) \iff \exists q,\, d_1(p, q) \land d_2(q, r)$.
2. **Complete-lattice hom-sets and order characterizations**: pointwise implication equips each
   hom-set $P \longrightarrow Q$ with a complete lattice structure in which relational composition
   preserves arbitrary joins in both arguments, together with canonical order-isomorphisms to
   monotone maps $(P^{\mathrm{op}} \times Q) \to_{\mathrm{o}} \mathrm{Bool}$ and lower sets
   $\mathrm{LowerSet}(P \times Q^{\mathrm{op}})$.
3. **Unit object, principal distributors, and separating/coseparating properties**: principal upper
   and lower distributors detect matrix entries $d(p_0, q_0)$ by pre- and post-composition, making
   the singleton preorder simultaneously a separator and a coseparator.
4. **Symmetric monoidal and compact closed structure**: Cartesian product of preorders defines a
   symmetric monoidal structure in which every object $P$ is dualizable with dual $P^{\mathrm{op}}$,
   yielding contravariant transposition, compact-closed sliding identities, rank-one outer products,
   and the canonical join decomposition of arbitrary covectors on $P^{\mathrm{op}} \otimes Q$.
5. **Discrete preorder embedding and non-discrete benchmark**: equipping sets with equality gives a
   full and faithful embedding $\mathrm{RelCat} \hookrightarrow \mathrm{Distributor}$, while the
   natural order on $\mathbb{N}$ witnesses non-discrete identity arrows.

## Main definitions

* `Preord.Distributor`, `Preord.Distributor.of`, `Preord.Distributor.Hom`,
  `Preord.Distributor.instCategory`: category of preorders and Boolean distributors.
* `Preord.Distributor.instCompleteLattice`, `Preord.Distributor.instLocallyPreordered`,
  `Preord.Distributor.homOrderIsoOrderHomBool`, `Preord.Distributor.homOrderIsoLowerSet`:
  complete-lattice enrichment and monotone-map / lower-set order characterizations.
* `Preord.Distributor.unitObj`, `Preord.Distributor.principalUpper`,
  `Preord.Distributor.principalLower`: unit object and principal upper/lower distributors.
* `Preord.Distributor.instMonoidalCategory`, `Preord.Distributor.instBraidedCategory`,
  `Preord.Distributor.instSymmetricCategory`, `Preord.Distributor.dualObj`,
  `Preord.Distributor.coeval`, `Preord.Distributor.eval`,
  `Preord.Distributor.instExactPairingDualObj`, `Preord.Distributor.instRigidCategory`:
  symmetric monoidal and compact closed rigid structure.
* `Preord.Distributor.opHom`, `Preord.Distributor.transpose`,
  `Preord.Distributor.transposeOrderIso`, `Preord.Distributor.covecOfVec`,
  `Preord.Distributor.rankOneCovec`: contravariant mate, curried transpose, and outer products.
* `Preord.Distributor.DiscretePreord`, `Preord.Distributor.relCatToDistributor`: full and faithful
  embedding of `RelCat` via discrete preorders.

## Main results

* `Preord.Distributor.iSup_comp`, `Preord.Distributor.comp_iSup`, `Preord.Distributor.bot_comp`,
  `Preord.Distributor.comp_bot`: quantale bilinearity of relational composition over joins.
* `Preord.Distributor.isSeparator_unitObj`, `Preord.Distributor.isCoseparator_unitObj`: the
  singleton preorder `unitObj` is both a separator and a coseparator.
* `Preord.Distributor.transpose_comp_left`, `Preord.Distributor.transpose_comp_right`,
  `Preord.Distributor.transpose_comp_rankOneCovec`, `Preord.Distributor.eq_iSup_rankOneCovec`:
  compact-closed sliding laws, pairing formula, and canonical rank-one join decomposition.
* `Preord.Distributor.instFullRelCatToDistributor`,
  `Preord.Distributor.instFaithfulRelCatToDistributor`,
  `Preord.Distributor.id_nat_rel_zero_one_and_ne`: fullness, faithfulness, and non-discrete witness.

## References

* J. Bénabou, *Distributors at Work*, lecture notes, TU Darmstadt, 2000.
* I. Stubbe, *Categorical structures enriched in a quantaloid: categories, distributors and
  functors*, Theory Appl. Categ. **14** (2005), 1–45, doi:10.70930/tac/3d34lf7w.
* [G. M. Kelly, *Basic concepts of enriched category theory*][kelly2005],
  Repr. Theory Appl. Categ. **10** (2005), Ch. 1–2.
* [F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*][borceux-vol1],
  Encyclopedia of Mathematics **50**, Cambridge University Press, 1994, ISBN 0-521-44178-1,
  Ch. 4 and Ch. 7.
* [F. Borceux, *Handbook of Categorical Algebra: Volume 2*][borceux-vol2],
  Encyclopedia of Mathematics **51**, Cambridge University Press, 1994, ISBN 0-521-44179-X,
  Ch. 6.
* G. M. Kelly and M. L. Laplaza, *Coherence for compact closed categories*,
  J. Pure Appl. Algebra **19** (1980), 193–213, doi:10.1016/0022-4049(80)90101-2.
* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley],
  2nd ed., Cambridge University Press, 2002, ISBN 0-521-78451-4, doi:10.1017/CBO9780511809088,
  Ch. 1–2.
* Vincent Abbott, Gioele Zardini, *Diagrammatic Negative Information*, arXiv:2404.03224 (2024)
  (source licensed under CC BY 4.0).

## Tags

Boolean distributor, monotone relation, quantaloid, compact closed category, preorder, profunctor
-/

public section

universe u

open CategoryTheory MonoidalCategory BraidedCategory

namespace PaperLib.Preord.Distributor

/-- Type of curried binary relations `P → Q → Prop` between preorders `P` and `Q`. -/
@[expose] def Relation (P Q : Type u) : Type u := P → Q → Prop

end PaperLib.Preord.Distributor

namespace Preord

/-! ### 1. Carrier and Category Structure -/

/-- Object type of the category of Boolean distributors between preorders, defined as a type synonym
for `Preord.{u}` so that its distributor `Category` instance remains distinct from the monotone-map
category structure on `Preord.{u}`. -/
@[expose] def Distributor : Type (u + 1) := Preord.{u}

namespace Distributor

/-- Bundle a preordered type `(P, ≤)` as an object of `Preord.Distributor`. -/
@[expose, instance_reducible]
def of (P : Type u) [Preorder P] : Distributor.{u} := Preord.of P

/-- Coerce an object of `Preord.Distributor` to its underlying carrier type. -/
instance instCoeSort : CoeSort Distributor.{u} (Type u) where
  coe P := Preord.carrier P

/-- Inherited `Preorder` instance on the underlying carrier of an object of `Preord.Distributor`. -/
instance instPreorder (P : Distributor.{u}) : Preorder P :=
  Preord.str P

/-- Underlying carrier equality for `Distributor.of P` (untagged to avoid type rewriting). -/
theorem coe_of (P : Type u) [Preorder P] : (of P : Type u) = P := rfl

/-- Default inhabitant of `Preord.Distributor`, given by `PUnit`. -/
instance instInhabited : Inhabited Distributor.{u} :=
  ⟨of PUnit.{u + 1}⟩

/-- A Boolean distributor (monotone relation $P^{\mathrm{op}} \times Q \to \mathbf{2}$) from `P` to
`Q`, consisting of a binary relation `rel : PaperLib.Preord.Distributor.Relation P Q`
(definitionally `P → Q → Prop`) that is downward-closed in `P` and upward-closed in `Q`. -/
@[ext]
structure Hom (P Q : Distributor.{u}) : Type u where
  /-- The underlying binary relation of the distributor. -/
  rel : PaperLib.Preord.Distributor.Relation P Q
  /-- Contravariance in the source preorder `P` and covariance in the target preorder `Q`. -/
  mono : ∀ ⦃p₁ p₂ : P⦄ ⦃q₁ q₂ : Q⦄, p₁ ≤ p₂ → q₁ ≤ q₂ → rel p₂ q₁ → rel p₁ q₂

/-- A Boolean distributor is contravariant (downward-closed) in its source argument. -/
theorem Hom.mono_left {P Q : Distributor.{u}} (d : Hom P Q) {p₁ p₂ : P} {q : Q}
    (hp : p₁ ≤ p₂) (h : d.rel p₂ q) : d.rel p₁ q :=
  d.mono hp le_rfl h

/-- A Boolean distributor is covariant (upward-closed) in its target argument. -/
theorem Hom.mono_right {P Q : Distributor.{u}} (d : Hom P Q) {p : P} {q₁ q₂ : Q}
    (hq : q₁ ≤ q₂) (h : d.rel p q₁) : d.rel p q₂ :=
  d.mono le_rfl hq h

/-- Category structure on `Preord.Distributor` in which identity morphisms are order relations
`p ≤ p'` and composition is existential relational composition. -/
instance instCategory : Category.{u, u + 1} Distributor.{u} where
  Hom P Q := Hom P Q
  id _ := { rel := fun p p' ↦ p ≤ p', mono := fun _ _ _ _ hp hq h ↦ hp.trans (h.trans hq) }
  comp d₁ d₂ :=
    { rel := fun p r ↦ ∃ q, d₁.rel p q ∧ d₂.rel q r
      mono := fun _ _ _ _ hp hr ⟨q, h₁, h₂⟩ ↦ ⟨q, d₁.mono_left hp h₁, d₂.mono_right hr h₂⟩ }
  id_comp d := Hom.ext <| funext fun p ↦ funext fun _ ↦ propext
    ⟨fun ⟨_, hp, hd⟩ ↦ d.mono_left hp hd, fun hd ↦ ⟨p, le_rfl, hd⟩⟩
  comp_id d := Hom.ext <| funext fun _ ↦ funext fun q ↦ propext
    ⟨fun ⟨_, hd, hq⟩ ↦ d.mono_right hq hd, fun hd ↦ ⟨q, hd, le_rfl⟩⟩
  assoc _ _ _ := Hom.ext <| funext fun _ ↦ funext fun _ ↦ propext
    ⟨fun ⟨r, ⟨q, h₁, h₂⟩, h₃⟩ ↦ ⟨q, h₁, r, h₂, h₃⟩,
      fun ⟨q, h₁, r, h₂, h₃⟩ ↦ ⟨r, ⟨q, h₁, h₂⟩, h₃⟩⟩

/-- Two distributors `P ⟶ Q` are equal if and only if they relate the same pairs. -/
@[ext]
theorem hom_ext {P Q : Distributor.{u}} {d₁ d₂ : P ⟶ Q}
    (h : ∀ (p : P) (q : Q), d₁.rel p q ↔ d₂.rel p q) : d₁ = d₂ :=
  Hom.ext <| funext fun p ↦ funext fun q ↦ propext (h p q)

/-- The identity distributor relates `p` and `p'` iff `p ≤ p'`. -/
@[simp, grind =]
theorem id_rel (P : Distributor.{u}) (p p' : P) :
    (𝟙 P : P ⟶ P).rel p p' ↔ p ≤ p' := Iff.rfl

/-- Composite `d₁ ≫ d₂` relates `p` and `r` iff an intermediate witness `q : Q` exists. -/
@[simp, grind =]
theorem comp_rel {P Q R : Distributor.{u}} (d₁ : P ⟶ Q) (d₂ : Q ⟶ R) (p : P) (r : R) :
    (d₁ ≫ d₂).rel p r ↔ ∃ q : Q, d₁.rel p q ∧ d₂.rel q r := Iff.rfl

/-! ### 2. Quantale Hom-Set Complete Lattices and Order Isomorphisms -/

/-- Pointwise implication equips each distributor hom-set `P ⟶ Q` with a complete lattice structure
whose joins and meets are computed pointwise on relations. -/
instance instCompleteLattice {P Q : Distributor.{u}} : CompleteLattice (P ⟶ Q) where
  le d₁ d₂ := ∀ (p : P) (q : Q), d₁.rel p q → d₂.rel p q
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ p q h := h₂₃ p q (h₁₂ p q h)
  le_antisymm _ _ h₁₂ h₂₁ := hom_ext fun p q ↦ ⟨h₁₂ p q, h₂₁ p q⟩
  sup d₁ d₂ :=
    { rel := fun p q ↦ d₁.rel p q ∨ d₂.rel p q
      mono := fun _ _ _ _ hp hq h ↦ h.imp (d₁.mono hp hq) (d₂.mono hp hq) }
  le_sup_left _ _ _ _ := Or.inl
  le_sup_right _ _ _ _ := Or.inr
  sup_le _ _ _ h₁ h₂ p q h := h.elim (h₁ p q) (h₂ p q)
  inf d₁ d₂ :=
    { rel := fun p q ↦ d₁.rel p q ∧ d₂.rel p q
      mono := fun _ _ _ _ hp hq h ↦ ⟨d₁.mono hp hq h.1, d₂.mono hp hq h.2⟩ }
  inf_le_left _ _ _ _ h := h.1
  inf_le_right _ _ _ _ h := h.2
  le_inf _ _ _ h₁ h₂ p q h := ⟨h₁ p q h, h₂ p q h⟩
  sSup S :=
    { rel := fun p q ↦ ∃ d ∈ S, d.rel p q
      mono := fun _ _ _ _ hp hq ⟨d, hdS, hd⟩ ↦ ⟨d, hdS, d.mono hp hq hd⟩ }
  isLUB_sSup _ :=
    ⟨fun d hdS _ _ hd ↦ ⟨d, hdS, hd⟩, fun _ hu p q ⟨d, hdS, hd⟩ ↦ hu hdS p q hd⟩
  sInf S :=
    { rel := fun p q ↦ ∀ d ∈ S, d.rel p q
      mono := fun _ _ _ _ hp hq h d hdS ↦ d.mono hp hq (h d hdS) }
  isGLB_sInf _ :=
    ⟨fun d hdS _ _ h ↦ h d hdS, fun _ hl p q hl' d hdS ↦ hl hdS p q hl'⟩
  top := { rel := fun _ _ ↦ True, mono := fun _ _ _ _ _ _ _ ↦ trivial }
  le_top _ _ _ _ := trivial
  bot := { rel := fun _ _ ↦ False, mono := fun _ _ _ _ _ _ h ↦ False.elim h }
  bot_le _ _ _ h := False.elim h

/-- Order on Boolean distributors `P ⟶ Q` is pointwise implication. -/
theorem le_iff {P Q : Distributor.{u}} {d₁ d₂ : P ⟶ Q} :
    d₁ ≤ d₂ ↔ ∀ (p : P) (q : Q), d₁.rel p q → d₂.rel p q := Iff.rfl

/-- The bottom distributor relates no pair `(p, q)`. -/
@[simp, grind =] theorem bot_rel (P Q : Distributor.{u}) (p : P) (q : Q) :
    (⊥ : P ⟶ Q).rel p q ↔ False := Iff.rfl

/-- The top distributor relates every pair `(p, q)`. -/
@[simp, grind =] theorem top_rel (P Q : Distributor.{u}) (p : P) (q : Q) :
    (⊤ : P ⟶ Q).rel p q ↔ True := Iff.rfl

/-- Pointwise relation formula for the binary join `d₁ ⊔ d₂`. -/
@[simp, grind =] theorem sup_rel {P Q : Distributor.{u}} (d₁ d₂ : P ⟶ Q) (p : P) (q : Q) :
    (d₁ ⊔ d₂).rel p q ↔ d₁.rel p q ∨ d₂.rel p q := Iff.rfl

/-- Pointwise relation formula for the binary meet `d₁ ⊓ d₂`. -/
@[simp, grind =] theorem inf_rel {P Q : Distributor.{u}} (d₁ d₂ : P ⟶ Q) (p : P) (q : Q) :
    (d₁ ⊓ d₂).rel p q ↔ d₁.rel p q ∧ d₂.rel p q := Iff.rfl

/-- Pointwise relation formula for `sSup S`. -/
@[simp, grind =] theorem sSup_rel {P Q : Distributor.{u}} (S : Set (P ⟶ Q)) (p : P) (q : Q) :
    (sSup S).rel p q ↔ ∃ d ∈ S, d.rel p q := Iff.rfl

/-- Pointwise relation formula for `sInf S`. -/
@[simp, grind =] theorem sInf_rel {P Q : Distributor.{u}} (S : Set (P ⟶ Q)) (p : P) (q : Q) :
    (sInf S).rel p q ↔ ∀ d ∈ S, d.rel p q := Iff.rfl

/-- Pointwise relation formula for the indexed join `⨆ i, f i`. -/
@[simp, grind =]
theorem iSup_rel {ι : Sort*} {P Q : Distributor.{u}} (f : ι → (P ⟶ Q)) (p : P) (q : Q) :
    (⨆ i, f i).rel p q ↔ ∃ i, (f i).rel p q := by
  change (sSup (Set.range f)).rel p q ↔ _; simp

/-- Pointwise relation formula for the indexed meet `⨅ i, f i`. -/
@[simp, grind =]
theorem iInf_rel {ι : Sort*} {P Q : Distributor.{u}} (f : ι → (P ⟶ Q)) (p : P) (q : Q) :
    (⨅ i, f i).rel p q ↔ ∀ i, (f i).rel p q := by
  change (sInf (Set.range f)).rel p q ↔ _; simp

/-- Relational composition of distributors is monotone in its left argument. -/
theorem comp_mono_left {P Q R : Distributor.{u}} {d₁ d₂ : P ⟶ Q} (h : d₁ ≤ d₂) (e : Q ⟶ R) :
    d₁ ≫ e ≤ d₂ ≫ e := fun p _ ⟨q, h₁, h₂⟩ ↦ ⟨q, h p q h₁, h₂⟩

/-- Relational composition of distributors is monotone in its right argument. -/
theorem comp_mono_right {P Q R : Distributor.{u}} (d : P ⟶ Q) {e₁ e₂ : Q ⟶ R} (h : e₁ ≤ e₂) :
    d ≫ e₁ ≤ d ≫ e₂ := fun _ r ⟨q, h₁, h₂⟩ ↦ ⟨q, h₁, h q r h₂⟩

/-- Relational composition of distributors is monotone in both arguments simultaneously. -/
theorem comp_mono {P Q R : Distributor.{u}} {d₁ d₂ : P ⟶ Q} {e₁ e₂ : Q ⟶ R}
    (hd : d₁ ≤ d₂) (he : e₁ ≤ e₂) : d₁ ≫ e₁ ≤ d₂ ≫ e₂ :=
  fun p r ⟨q, h₁, h₂⟩ ↦ ⟨q, hd p q h₁, he q r h₂⟩

/-- Relational composition distributes over indexed joins in its left argument. -/
theorem iSup_comp {ι : Sort*} {P Q R : Distributor.{u}} (f : ι → (P ⟶ Q)) (g : Q ⟶ R) :
    (⨆ i, f i) ≫ g = ⨆ i, (f i ≫ g) := by
  ext p r; simp only [comp_rel, iSup_rel]
  exact ⟨fun ⟨q, ⟨i, hfi⟩, hg⟩ ↦ ⟨i, q, hfi, hg⟩, fun ⟨i, q, hfi, hg⟩ ↦ ⟨q, ⟨i, hfi⟩, hg⟩⟩

/-- Relational composition distributes over indexed joins in its right argument. -/
theorem comp_iSup {ι : Sort*} {P Q R : Distributor.{u}} (f : P ⟶ Q) (g : ι → (Q ⟶ R)) :
    f ≫ (⨆ i, g i) = ⨆ i, (f ≫ g i) := by
  ext p r; simp only [comp_rel, iSup_rel]
  exact ⟨fun ⟨q, hf, i, hgi⟩ ↦ ⟨i, q, hf, hgi⟩, fun ⟨i, q, hf, hgi⟩ ↦ ⟨q, hf, i, hgi⟩⟩

/-- Composing with the empty distributor on the left yields the empty distributor. -/
@[simp, grind =] theorem bot_comp {P Q R : Distributor.{u}} (g : Q ⟶ R) : (⊥ : P ⟶ Q) ≫ g = ⊥ := by
  ext _ _; simp

/-- Composing with the empty distributor on the right yields the empty distributor. -/
@[simp, grind =] theorem comp_bot {P Q R : Distributor.{u}} (f : P ⟶ Q) : f ≫ (⊥ : Q ⟶ R) = ⊥ := by
  ext _ _; simp

/-- Canonical order isomorphism identifying Boolean distributors `P ⟶ Q` with monotone maps
`(Pᵒᵈ × Q) →o Bool` via classical characteristic functions. -/
@[expose] noncomputable def homOrderIsoOrderHomBool (P Q : Distributor.{u}) :
    (P ⟶ Q) ≃o ((Pᵒᵈ × Q) →o Bool) where
  toFun d :=
    { toFun := fun pq ↦ @decide (d.rel (OrderDual.ofDual pq.1 : P) pq.2) (Classical.propDecidable _)
      monotone' := fun {pq₁ pq₂} hpq ↦ Bool.le_iff_imp.mpr fun h ↦
        @decide_eq_true _ (Classical.propDecidable _)
          (d.mono (p₁ := (OrderDual.ofDual pq₂.1 : P)) (p₂ := (OrderDual.ofDual pq₁.1 : P))
            hpq.1 hpq.2 (@of_decide_eq_true _ (Classical.propDecidable _) h)) }
  invFun f :=
    { rel := fun p q ↦ f (OrderDual.toDual p, q) = true
      mono := fun {p₁ p₂ q₁ q₂} hp hq h ↦
        have hle : (OrderDual.toDual p₂, q₁) ≤ (OrderDual.toDual p₁, q₂) := ⟨hp, hq⟩
        Bool.eq_true_of_true_le (h ▸ f.monotone hle) }
  left_inv d := hom_ext fun p q ↦
    iff_of_eq (@decide_eq_true_eq (d.rel p q) (Classical.propDecidable _))
  right_inv f := OrderHom.ext _ _ <| funext fun ⟨p, q⟩ ↦
    match h : f (p, q) with
    | true => @decide_eq_true _ (Classical.propDecidable _) h
    | false => @decide_eq_false _ (Classical.propDecidable _) (Bool.eq_false_iff.mp h)
  map_rel_iff' :=
    ⟨fun h p q hd ↦
      @of_decide_eq_true _ (Classical.propDecidable _)
        ((Bool.le_iff_imp.mp (h (OrderDual.toDual p, q)))
          (@decide_eq_true _ (Classical.propDecidable _) hd)),
     fun h pq ↦ Bool.le_iff_imp.mpr fun hd ↦
      @decide_eq_true _ (Classical.propDecidable _)
        (h (OrderDual.ofDual pq.1 : P) pq.2 (@of_decide_eq_true _ (Classical.propDecidable _) hd))⟩

/-- Evaluation criterion for `homOrderIsoOrderHomBool P Q d pq = true`. -/
@[simp, grind =] theorem homOrderIsoOrderHomBool_apply_eq_true_iff (P Q : Distributor.{u})
    (d : P ⟶ Q) (pq : Pᵒᵈ × Q) :
    homOrderIsoOrderHomBool P Q d pq = true ↔ d.rel (OrderDual.ofDual pq.1 : P) pq.2 :=
  iff_of_eq <|
    @decide_eq_true_eq (d.rel (OrderDual.ofDual pq.1 : P) pq.2) (Classical.propDecidable _)

/-- Relation characterization for the inverse `(homOrderIsoOrderHomBool P Q).symm f`. -/
@[simp, grind =] theorem homOrderIsoOrderHomBool_symm_rel (P Q : Distributor.{u})
    (f : (Pᵒᵈ × Q) →o Bool) (p : P) (q : Q) :
    ((homOrderIsoOrderHomBool P Q).symm f).rel p q ↔ f (OrderDual.toDual p, q) = true := Iff.rfl

/-- Canonical computable order isomorphism identifying Boolean distributors `P ⟶ Q` with lower sets
in `P × Qᵒᵈ` ordered by inclusion. -/
@[expose] def homOrderIsoLowerSet (P Q : Distributor.{u}) : (P ⟶ Q) ≃o LowerSet (P × Qᵒᵈ) where
  toFun d :=
    ⟨{ pq : P × Qᵒᵈ | d.rel pq.1 (OrderDual.ofDual pq.2 : Q) },
      fun {_ _} hpq h ↦ d.mono hpq.1 hpq.2 h⟩
  invFun L :=
    { rel := fun p q ↦ (p, OrderDual.toDual q) ∈ L
      mono := fun {_ _ _ _} hp hq h ↦ L.lower ⟨hp, hq⟩ h }
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' :=
    ⟨fun h p q hd ↦ @h (p, OrderDual.toDual q) hd,
     fun h pq hd ↦ h pq.1 (OrderDual.ofDual pq.2 : Q) hd⟩

/-- Membership characterization for `homOrderIsoLowerSet P Q d`. -/
@[simp, grind =]
theorem mem_homOrderIsoLowerSet_iff (P Q : Distributor.{u}) (d : P ⟶ Q) (pq : P × Qᵒᵈ) :
    pq ∈ homOrderIsoLowerSet P Q d ↔ d.rel pq.1 (OrderDual.ofDual pq.2 : Q) := Iff.rfl

/-- Relation characterization for the inverse `(homOrderIsoLowerSet P Q).symm L`. -/
@[simp, grind =]
theorem homOrderIsoLowerSet_symm_rel (P Q : Distributor.{u}) (L : LowerSet (P × Qᵒᵈ))
    (p : P) (q : Q) :
    ((homOrderIsoLowerSet P Q).symm L).rel p q ↔ (p, OrderDual.toDual q) ∈ L := Iff.rfl

/-! ### 3. Unit Object, Principal Vectors/Covectors, and Separating Properties -/

/-- The singleton preorder `PUnit.{u + 1}` viewed as the unit object of `Preord.Distributor`. -/
abbrev unitObj : Distributor.{u} := of PUnit.{u + 1}

/-- The principal upper-set vector `unitObj ⟶ P` generated by `p₀ : P`, relating `*` to `p`
precisely when `p₀ ≤ p`. -/
@[expose] def principalUpper {P : Distributor.{u}} (p₀ : P) : unitObj ⟶ P where
  rel _ p := p₀ ≤ p
  mono _ _ _ _ _ hq h := h.trans hq

/-- The principal lower-set covector `Q ⟶ unitObj` generated by `q₀ : Q`, relating `q` to `*`
precisely when `q ≤ q₀`. -/
@[expose] def principalLower {Q : Distributor.{u}} (q₀ : Q) : Q ⟶ unitObj where
  rel q _ := q ≤ q₀
  mono _ _ _ _ hp _ h := hp.trans h

/-- Relation characterization of `principalUpper p₀`. -/
@[simp, grind =] theorem principalUpper_rel {P : Distributor.{u}} (p₀ : P) (u : unitObj) (p : P) :
    (principalUpper p₀).rel u p ↔ p₀ ≤ p := Iff.rfl

/-- Relation characterization of `principalLower q₀`. -/
@[simp, grind =] theorem principalLower_rel {Q : Distributor.{u}} (q₀ : Q) (q : Q) (u : unitObj) :
    (principalLower q₀).rel q u ↔ q ≤ q₀ := Iff.rfl

/-- Precomposing a distributor `d : P ⟶ Q` with `principalUpper p₀` evaluates `d` at `p₀` via the
co-Yoneda lemma for Boolean distributors. -/
@[simp high, grind =]
theorem principalUpper_comp_rel {P Q : Distributor.{u}} (p₀ : P) (d : P ⟶ Q)
    (u : unitObj) (q₀ : Q) : (principalUpper p₀ ≫ d).rel u q₀ ↔ d.rel p₀ q₀ :=
  ⟨fun ⟨_, hp, hd⟩ ↦ d.mono_left hp hd, fun hd ↦ ⟨p₀, le_rfl, hd⟩⟩

/-- Postcomposing a distributor `d : P ⟶ Q` with `principalLower q₀` evaluates `d` at `q₀` via the
Yoneda lemma for Boolean distributors. -/
@[simp high, grind =]
theorem comp_principalLower_rel {P Q : Distributor.{u}} (d : P ⟶ Q) (q₀ : Q)
    (p₀ : P) (u : unitObj) : (d ≫ principalLower q₀).rel p₀ u ↔ d.rel p₀ q₀ :=
  ⟨fun ⟨_, hd, hq⟩ ↦ d.mono_right hq hd, fun hd ↦ ⟨q₀, hd, le_rfl⟩⟩

/-- Sandwiching `d : P ⟶ Q` between `principalUpper p₀` and `principalLower q₀` extracts the
individual truth value `d.rel p₀ q₀`. -/
@[grind =]
theorem principalUpper_comp_comp_principalLower_rel {P Q : Distributor.{u}} (p₀ : P) (d : P ⟶ Q)
    (q₀ : Q) (u v : unitObj) : (principalUpper p₀ ≫ d ≫ principalLower q₀).rel u v ↔ d.rel p₀ q₀ :=
  by simp

/-- The singleton preorder `unitObj` is a separator in `Preord.Distributor`. -/
theorem isSeparator_unitObj : IsSeparator unitObj.{u} := by
  rw [isSeparator_def]; intro P Q d₁ d₂ h; ext p q
  simpa using iff_of_eq (congrArg (fun e ↦ Hom.rel e PUnit.unit q) (h (principalUpper p)))

/-- The singleton preorder `unitObj` is a coseparator in `Preord.Distributor`. -/
theorem isCoseparator_unitObj : IsCoseparator unitObj.{u} := by
  rw [isCoseparator_def]; intro P Q d₁ d₂ h; ext p q
  simpa using iff_of_eq (congrArg (fun e ↦ Hom.rel e p PUnit.unit) (h (principalLower q)))

/-! ### 4. Symmetric Monoidal and Compact Closed Structure -/

/-- Underlying monoidal data on `Preord.Distributor`, given by Cartesian product of preorders on
objects and componentwise conjunction on relations. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct Distributor.{u} where
  tensorObj P Q := of (P × Q)
  whiskerLeft _ {_ _} g :=
    { rel := fun pq₁ pq₂ ↦ pq₁.1 ≤ pq₂.1 ∧ g.rel pq₁.2 pq₂.2
      mono := fun _ _ _ _ hpq₁ hpq₂ h ↦
        ⟨hpq₁.1.trans (h.1.trans hpq₂.1), g.mono hpq₁.2 hpq₂.2 h.2⟩ }
  whiskerRight {_ _} f _ :=
    { rel := fun pq₁ pq₂ ↦ f.rel pq₁.1 pq₂.1 ∧ pq₁.2 ≤ pq₂.2
      mono := fun _ _ _ _ hpq₁ hpq₂ h ↦
        ⟨f.mono hpq₁.1 hpq₂.1 h.1, hpq₁.2.trans (h.2.trans hpq₂.2)⟩ }
  tensorHom f g :=
    { rel := fun pq₁ pq₂ ↦ f.rel pq₁.1 pq₂.1 ∧ g.rel pq₁.2 pq₂.2
      mono := fun _ _ _ _ hpq₁ hpq₂ h ↦
        ⟨f.mono hpq₁.1 hpq₂.1 h.1, g.mono hpq₁.2 hpq₂.2 h.2⟩ }
  tensorUnit := unitObj
  associator _ _ _ :=
    { hom := { rel := fun x y ↦ x.1.1 ≤ y.1 ∧ x.1.2 ≤ y.2.1 ∧ x.2 ≤ y.2.2
               mono := fun _ _ _ _ hx hy ⟨h₁, h₂, h₃⟩ ↦
                 ⟨hx.1.1.trans (h₁.trans hy.1), hx.1.2.trans (h₂.trans hy.2.1),
                   hx.2.trans (h₃.trans hy.2.2)⟩ }
      inv := { rel := fun x y ↦ x.1 ≤ y.1.1 ∧ x.2.1 ≤ y.1.2 ∧ x.2.2 ≤ y.2
               mono := fun _ _ _ _ hx hy ⟨h₁, h₂, h₃⟩ ↦
                 ⟨hx.1.trans (h₁.trans hy.1.1), hx.2.1.trans (h₂.trans hy.1.2),
                   hx.2.2.trans (h₃.trans hy.2)⟩ }
      hom_inv_id := hom_ext fun x _ ↦
        ⟨fun ⟨_, ⟨h₁, h₂, h₃⟩, g₁, g₂, g₃⟩ ↦ ⟨⟨h₁.trans g₁, h₂.trans g₂⟩, h₃.trans g₃⟩,
          fun ⟨⟨h₁, h₂⟩, h₃⟩ ↦ ⟨(x.1.1, (x.1.2, x.2)), ⟨le_rfl, le_rfl, le_rfl⟩, h₁, h₂, h₃⟩⟩
      inv_hom_id := hom_ext fun x _ ↦
        ⟨fun ⟨_, ⟨h₁, h₂, h₃⟩, g₁, g₂, g₃⟩ ↦ ⟨h₁.trans g₁, ⟨h₂.trans g₂, h₃.trans g₃⟩⟩,
          fun ⟨h₁, h₂, h₃⟩ ↦ ⟨((x.1, x.2.1), x.2.2), ⟨le_rfl, le_rfl, le_rfl⟩, h₁, h₂, h₃⟩⟩ }
  leftUnitor _ :=
    { hom := { rel := fun up p ↦ up.2 ≤ p
               mono := fun _ _ _ _ hup hp h ↦ hup.2.trans (h.trans hp) }
      inv := { rel := fun p up ↦ p ≤ up.2
               mono := fun _ _ _ _ hp hup h ↦ hp.trans (h.trans hup.2) }
      hom_inv_id := hom_ext fun up₁ _ ↦
        ⟨fun ⟨_, h₁, h₂⟩ ↦ ⟨trivial, h₁.trans h₂⟩, fun ⟨_, h⟩ ↦ ⟨up₁.2, le_rfl, h⟩⟩
      inv_hom_id := hom_ext fun p₁ _ ↦
        ⟨fun ⟨_, h₁, h₂⟩ ↦ h₁.trans h₂, fun h ↦ ⟨(PUnit.unit, p₁), le_rfl, h⟩⟩ }
  rightUnitor _ :=
    { hom := { rel := fun pu p ↦ pu.1 ≤ p
               mono := fun _ _ _ _ hpu hp h ↦ hpu.1.trans (h.trans hp) }
      inv := { rel := fun p pu ↦ p ≤ pu.1
               mono := fun _ _ _ _ hp hpu h ↦ hp.trans (h.trans hpu.1) }
      hom_inv_id := hom_ext fun pu₁ _ ↦
        ⟨fun ⟨_, h₁, h₂⟩ ↦ ⟨h₁.trans h₂, trivial⟩, fun ⟨h, _⟩ ↦ ⟨pu₁.1, le_rfl, h⟩⟩
      inv_hom_id := hom_ext fun p₁ _ ↦
        ⟨fun ⟨_, h₁, h₂⟩ ↦ h₁.trans h₂, fun h ↦ ⟨(p₁, PUnit.unit), le_rfl, h⟩⟩ }

/-- Definitional formula for the tensor product of objects in `Preord.Distributor`. -/
theorem tensorObj_def (P Q : Distributor.{u}) : P ⊗ Q = of (P × Q) := rfl

/-- Definitional formula for the monoidal unit in `Preord.Distributor`. -/
theorem tensorUnit_def : (𝟙_ Distributor.{u}) = unitObj := rfl

/-- Relation characterization of the tensor product `f ⊗ₘ g`. -/
@[simp, grind =]
theorem tensorHom_rel {P₁ Q₁ P₂ Q₂ : Distributor.{u}} (f : P₁ ⟶ Q₁) (g : P₂ ⟶ Q₂)
    (pq₁ : (P₁ ⊗ P₂ : Distributor.{u})) (pq₂ : (Q₁ ⊗ Q₂ : Distributor.{u})) :
    (f ⊗ₘ g).rel pq₁ pq₂ ↔ f.rel pq₁.1 pq₂.1 ∧ g.rel pq₁.2 pq₂.2 := Iff.rfl

/-- Relation characterization of left whiskering `P ◁ g`. -/
@[simp, grind =]
theorem whiskerLeft_rel (P : Distributor.{u}) {Q₁ Q₂ : Distributor.{u}} (g : Q₁ ⟶ Q₂)
    (pq₁ : (P ⊗ Q₁ : Distributor.{u})) (pq₂ : (P ⊗ Q₂ : Distributor.{u})) :
    (P ◁ g).rel pq₁ pq₂ ↔ pq₁.1 ≤ pq₂.1 ∧ g.rel pq₁.2 pq₂.2 := Iff.rfl

/-- Relation characterization of right whiskering `f ▷ Q`. -/
@[simp, grind =]
theorem whiskerRight_rel {P₁ P₂ : Distributor.{u}} (f : P₁ ⟶ P₂) (Q : Distributor.{u})
    (pq₁ : (P₁ ⊗ Q : Distributor.{u})) (pq₂ : (P₂ ⊗ Q : Distributor.{u})) :
    (f ▷ Q).rel pq₁ pq₂ ↔ f.rel pq₁.1 pq₂.1 ∧ pq₁.2 ≤ pq₂.2 := Iff.rfl

/-- Relation characterization of `(α_ P Q R).hom`. -/
@[simp, grind =]
theorem associator_hom_rel (P Q R : Distributor.{u})
    (x : ((P ⊗ Q) ⊗ R : Distributor.{u})) (y : (P ⊗ (Q ⊗ R) : Distributor.{u})) :
    (α_ P Q R).hom.rel x y ↔ x.1.1 ≤ y.1 ∧ x.1.2 ≤ y.2.1 ∧ x.2 ≤ y.2.2 := Iff.rfl

/-- Relation characterization of `(α_ P Q R).inv`. -/
@[simp, grind =]
theorem associator_inv_rel (P Q R : Distributor.{u})
    (x : (P ⊗ (Q ⊗ R) : Distributor.{u})) (y : ((P ⊗ Q) ⊗ R : Distributor.{u})) :
    (α_ P Q R).inv.rel x y ↔ x.1 ≤ y.1.1 ∧ x.2.1 ≤ y.1.2 ∧ x.2.2 ≤ y.2 := Iff.rfl

/-- Relation characterization of `(λ_ P).hom`. -/
@[simp, grind =] theorem leftUnitor_hom_rel (P : Distributor.{u})
    (up : (unitObj ⊗ P : Distributor.{u})) (p : P) : (λ_ P).hom.rel up p ↔ up.2 ≤ p := Iff.rfl

/-- Relation characterization of `(λ_ P).inv`. -/
@[simp, grind =] theorem leftUnitor_inv_rel (P : Distributor.{u}) (p : P)
    (up : (unitObj ⊗ P : Distributor.{u})) : (λ_ P).inv.rel p up ↔ p ≤ up.2 := Iff.rfl

/-- Relation characterization of `(ρ_ P).hom`. -/
@[simp, grind =] theorem rightUnitor_hom_rel (P : Distributor.{u})
    (pu : (P ⊗ unitObj : Distributor.{u})) (p : P) : (ρ_ P).hom.rel pu p ↔ pu.1 ≤ p := Iff.rfl

/-- Relation characterization of `(ρ_ P).inv`. -/
@[simp, grind =] theorem rightUnitor_inv_rel (P : Distributor.{u}) (p : P)
    (pu : (P ⊗ unitObj : Distributor.{u})) : (ρ_ P).inv.rel p pu ↔ p ≤ pu.1 := Iff.rfl

/-- Monoidal category structure on `Preord.Distributor`. -/
instance instMonoidalCategory : MonoidalCategory Distributor.{u} where
  tensorHom_def f g := hom_ext fun pq₁ pq₂ ↦
    ⟨fun ⟨hf, hg⟩ ↦ ⟨(pq₂.1, pq₁.2), ⟨hf, le_rfl⟩, le_rfl, hg⟩,
      fun ⟨_, ⟨hf, h₂⟩, h₁, hg⟩ ↦ ⟨f.mono_right h₁ hf, g.mono_left h₂ hg⟩⟩
  id_tensorHom_id _ _ := hom_ext fun _ _ ↦ Iff.rfl
  tensorHom_comp_tensorHom _ _ _ _ := hom_ext fun _ _ ↦
    ⟨fun ⟨q, ⟨hf₁, hf₂⟩, hg₁, hg₂⟩ ↦ ⟨⟨q.1, hf₁, hg₁⟩, q.2, hf₂, hg₂⟩,
      fun ⟨⟨q₁, hf₁, hg₁⟩, q₂, hf₂, hg₂⟩ ↦ ⟨(q₁, q₂), ⟨hf₁, hf₂⟩, hg₁, hg₂⟩⟩
  whiskerLeft_id _ _ := hom_ext fun _ _ ↦ Iff.rfl
  id_whiskerRight _ _ := hom_ext fun _ _ ↦ Iff.rfl
  associator_naturality f₁ f₂ f₃ := hom_ext fun x z ↦
    ⟨fun ⟨_, ⟨⟨hf₁, hf₂⟩, hf₃⟩, h₁, h₂, h₃⟩ ↦
        ⟨(x.1.1, (x.1.2, x.2)), ⟨le_rfl, le_rfl, le_rfl⟩,
          f₁.mono_right h₁ hf₁, f₂.mono_right h₂ hf₂, f₃.mono_right h₃ hf₃⟩,
      fun ⟨_, ⟨h₁, h₂, h₃⟩, hf₁, hf₂, hf₃⟩ ↦
        ⟨((z.1, z.2.1), z.2.2), ⟨⟨f₁.mono_left h₁ hf₁, f₂.mono_left h₂ hf₂⟩, f₃.mono_left h₃ hf₃⟩,
          le_rfl, le_rfl, le_rfl⟩⟩
  leftUnitor_naturality f := hom_ext fun up y ↦
    ⟨fun ⟨_, ⟨_, hf⟩, hq⟩ ↦ ⟨up.2, le_rfl, f.mono_right hq hf⟩,
      fun ⟨_, hx, hf⟩ ↦ ⟨(PUnit.unit, y), ⟨trivial, f.mono_left hx hf⟩, le_rfl⟩⟩
  rightUnitor_naturality f := hom_ext fun pu y ↦
    ⟨fun ⟨_, ⟨hf, _⟩, hq⟩ ↦ ⟨pu.1, le_rfl, f.mono_right hq hf⟩,
      fun ⟨_, hx, hf⟩ ↦ ⟨(y, PUnit.unit), ⟨f.mono_left hx hf, trivial⟩, le_rfl⟩⟩
  pentagon W X Y Z := hom_ext fun a d ↦ by
    simp only [comp_rel, whiskerRight_rel, associator_hom_rel, whiskerLeft_rel]
    exact ⟨fun ⟨b, ⟨⟨h₁, h₂, h₃⟩, h₄⟩, c, ⟨g₁, g₂, g₃⟩, k₁, k₂, k₃, k₄⟩ ↦
        ⟨((a.1.1.1, a.1.1.2), (a.1.2, a.2)), ⟨⟨le_rfl, le_rfl⟩, le_rfl, le_rfl⟩,
          h₁.trans (g₁.trans k₁), h₂.trans (g₂.1.trans k₂),
          h₃.trans (g₂.2.trans k₃), h₄.trans (g₃.trans k₄)⟩,
      fun ⟨m, ⟨h₁, h₂, h₃⟩, g₁, g₂, g₃⟩ ↦
        ⟨((a.1.1.1, (a.1.1.2, a.1.2)), a.2), ⟨⟨le_rfl, le_rfl, le_rfl⟩, le_rfl⟩,
          (a.1.1.1, ((a.1.1.2, a.1.2), a.2)), ⟨le_rfl, ⟨le_rfl, le_rfl⟩, le_rfl⟩,
          h₁.1.trans g₁, h₁.2.trans g₂, h₂.trans g₃.1, h₃.trans g₃.2⟩⟩
  triangle X Y := hom_ext fun x _ ↦
    ⟨fun ⟨_, ⟨h₁, _, h₃⟩, g₁, g₂⟩ ↦ ⟨h₁.trans g₁, h₃.trans g₂⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨(x.1.1, (PUnit.unit, x.2)), ⟨le_rfl, trivial, le_rfl⟩, h₁, h₂⟩⟩

/-- Braided monoidal structure on `Preord.Distributor` given by swapping product coordinates. -/
instance instBraidedCategory : BraidedCategory Distributor.{u} where
  braiding _ _ :=
    { hom := { rel := fun pq qp ↦ pq.1 ≤ qp.2 ∧ pq.2 ≤ qp.1
               mono := fun _ _ _ _ hpq hqp ⟨h₁, h₂⟩ ↦
                 ⟨hpq.1.trans (h₁.trans hqp.2), hpq.2.trans (h₂.trans hqp.1)⟩ }
      inv := { rel := fun qp pq ↦ qp.2 ≤ pq.1 ∧ qp.1 ≤ pq.2
               mono := fun _ _ _ _ hqp hpq ⟨h₁, h₂⟩ ↦
                 ⟨hqp.2.trans (h₁.trans hpq.1), hqp.1.trans (h₂.trans hpq.2)⟩ }
      hom_inv_id := hom_ext fun pq₁ _ ↦
        ⟨fun ⟨_, ⟨h₁, h₂⟩, g₁, g₂⟩ ↦ ⟨h₁.trans g₁, h₂.trans g₂⟩,
          fun ⟨h₁, h₂⟩ ↦ ⟨(pq₁.2, pq₁.1), ⟨le_rfl, le_rfl⟩, h₁, h₂⟩⟩
      inv_hom_id := hom_ext fun qp₁ _ ↦
        ⟨fun ⟨_, ⟨h₁, h₂⟩, g₁, g₂⟩ ↦ ⟨h₂.trans g₂, h₁.trans g₁⟩,
          fun ⟨h₁, h₂⟩ ↦ ⟨(qp₁.2, qp₁.1), ⟨le_rfl, le_rfl⟩, h₂, h₁⟩⟩ }
  braiding_naturality_right _ {_ _} f := hom_ext fun x z ↦
    ⟨fun ⟨_, ⟨hx, hf⟩, h₁, h₂⟩ ↦ ⟨(x.2, x.1), ⟨le_rfl, le_rfl⟩, f.mono_right h₂ hf, hx.trans h₁⟩,
      fun ⟨_, ⟨h₁, h₂⟩, hf, hx⟩ ↦ ⟨(z.2, z.1), ⟨h₁.trans hx, f.mono_left h₂ hf⟩, le_rfl, le_rfl⟩⟩
  braiding_naturality_left f _ := hom_ext fun x z ↦
    ⟨fun ⟨_, ⟨hf, hz⟩, h₁, h₂⟩ ↦ ⟨(x.2, x.1), ⟨le_rfl, le_rfl⟩, hz.trans h₂, f.mono_right h₁ hf⟩,
      fun ⟨_, ⟨h₁, h₂⟩, hz, hf⟩ ↦ ⟨(z.2, z.1), ⟨f.mono_left h₁ hf, h₂.trans hz⟩, le_rfl, le_rfl⟩⟩
  hexagon_forward X Y Z := hom_ext fun a d ↦ by
    simp only [comp_rel, associator_hom_rel, whiskerRight_rel, whiskerLeft_rel]
    exact ⟨fun ⟨b, ⟨h₁, h₂, h₃⟩, c, ⟨g₁, g₂⟩, k₁, k₂, k₃⟩ ↦
        ⟨((a.1.2, a.1.1), a.2), ⟨⟨le_rfl, le_rfl⟩, le_rfl⟩,
          (a.1.2, (a.1.1, a.2)), ⟨le_rfl, le_rfl, le_rfl⟩,
          h₂.trans (g₂.1.trans k₁), h₁.trans (g₁.trans k₃), h₃.trans (g₂.2.trans k₂)⟩,
      fun ⟨m, ⟨⟨h₁, h₂⟩, h₃⟩, n, ⟨g₁, g₂, g₃⟩, k₁, k₂, k₃⟩ ↦
        ⟨(a.1.1, (a.1.2, a.2)), ⟨le_rfl, le_rfl, le_rfl⟩,
          ((a.1.2, a.2), a.1.1), ⟨le_rfl, le_rfl, le_rfl⟩,
          h₂.trans (g₁.trans k₁), h₃.trans (g₃.trans k₃), h₁.trans (g₂.trans k₂)⟩⟩
  hexagon_reverse X Y Z := hom_ext fun a d ↦ by
    simp only [comp_rel, associator_inv_rel, whiskerLeft_rel, whiskerRight_rel]
    exact ⟨fun ⟨b, ⟨h₁, h₂, h₃⟩, c, ⟨g₁, g₂⟩, k₁, k₂, k₃⟩ ↦
        ⟨(a.1, (a.2.2, a.2.1)), ⟨le_rfl, le_rfl, le_rfl⟩,
          ((a.1, a.2.2), a.2.1), ⟨le_rfl, le_rfl, le_rfl⟩,
          ⟨h₁.trans (g₁.1.trans k₂), h₃.trans (g₂.trans k₁)⟩, h₂.trans (g₁.2.trans k₃)⟩,
      fun ⟨m, ⟨h₁, h₂, h₃⟩, n, ⟨g₁, g₂, g₃⟩, ⟨k₁, k₂⟩, k₃⟩ ↦
        ⟨((a.1, a.2.1), a.2.2), ⟨le_rfl, le_rfl, le_rfl⟩,
          (a.2.2, (a.1, a.2.1)), ⟨⟨le_rfl, le_rfl⟩, le_rfl⟩,
          h₃.trans (g₂.trans k₂), h₁.trans (g₁.trans k₁), h₂.trans (g₃.trans k₃)⟩⟩

/-- Relation characterization of the forward braiding `(β_ P Q).hom`. -/
@[simp, grind =]
theorem braiding_hom_rel (P Q : Distributor.{u})
    (pq : (P ⊗ Q : Distributor.{u})) (qp : (Q ⊗ P : Distributor.{u})) :
    (β_ P Q).hom.rel pq qp ↔ pq.1 ≤ qp.2 ∧ pq.2 ≤ qp.1 := Iff.rfl

/-- Relation characterization of the inverse braiding `(β_ P Q).inv`. -/
@[simp, grind =]
theorem braiding_inv_rel (P Q : Distributor.{u})
    (qp : (Q ⊗ P : Distributor.{u})) (pq : (P ⊗ Q : Distributor.{u})) :
    (β_ P Q).inv.rel qp pq ↔ qp.2 ≤ pq.1 ∧ qp.1 ≤ pq.2 := Iff.rfl

/-- Symmetric monoidal structure on `Preord.Distributor`. -/
instance instSymmetricCategory : SymmetricCategory Distributor.{u} where
  symmetry _ _ := hom_ext fun pq₁ _ ↦
    ⟨fun ⟨_, ⟨h₁, h₂⟩, g₁, g₂⟩ ↦ ⟨h₁.trans g₂, h₂.trans g₁⟩,
      fun ⟨h₁, h₂⟩ ↦ ⟨(pq₁.2, pq₁.1), ⟨le_rfl, le_rfl⟩, h₂, h₁⟩⟩

/-- Dual object of a preorder `P` in `Preord.Distributor`, given by its opposite preorder `Pᵒᵈ`. -/
@[expose, instance_reducible]
def dualObj (P : Distributor.{u}) : Distributor.{u} := of Pᵒᵈ

/-- Definitional formula for `dualObj P`. -/
theorem dualObj_def (P : Distributor.{u}) : dualObj P = of Pᵒᵈ := rfl

/-- Coevaluation distributor `unitObj ⟶ dualObj P ⊗ P` witnessing the order relation on `P`. -/
@[expose] def coeval (P : Distributor.{u}) : unitObj ⟶ dualObj P ⊗ P where
  rel _ pq := (OrderDual.ofDual pq.1 : P) ≤ pq.2
  mono {_ _ pq₁ pq₂} _ hpq h := by
    have h₁ : (OrderDual.ofDual pq₂.1 : P) ≤ (OrderDual.ofDual pq₁.1 : P) := hpq.1
    exact h₁.trans (h.trans hpq.2)

/-- Evaluation distributor `P ⊗ dualObj P ⟶ unitObj` witnessing the order relation on `P`. -/
@[expose] def eval (P : Distributor.{u}) : P ⊗ dualObj P ⟶ unitObj where
  rel pq _ := pq.1 ≤ (OrderDual.ofDual pq.2 : P)
  mono {pq₁ pq₂ _ _} hpq _ h := by
    have h₂ : (OrderDual.ofDual pq₂.2 : P) ≤ (OrderDual.ofDual pq₁.2 : P) := hpq.2
    exact hpq.1.trans (h.trans h₂)

/-- Relation characterization of the coevaluation distributor `coeval P`. -/
@[simp, grind =]
theorem coeval_rel (P : Distributor.{u}) (u : unitObj)
    (pq : (dualObj P ⊗ P : Distributor.{u})) :
    (coeval P).rel u pq ↔ (OrderDual.ofDual pq.1 : P) ≤ pq.2 := Iff.rfl

/-- Relation characterization of the evaluation distributor `eval P`. -/
@[simp, grind =]
theorem eval_rel (P : Distributor.{u}) (pq : (P ⊗ dualObj P : Distributor.{u}))
    (u : unitObj) :
    (eval P).rel pq u ↔ pq.1 ≤ (OrderDual.ofDual pq.2 : P) := Iff.rfl

/-- Exact pairing between `dualObj P` and `P` in `Preord.Distributor`. -/
instance instExactPairingDualObj (P : Distributor.{u}) : ExactPairing (dualObj P) P where
  coevaluation' := coeval P
  evaluation' := eval P
  coevaluation_evaluation' := hom_ext fun pu up ↦ by
    simp only [comp_rel, whiskerLeft_rel, coeval_rel, associator_inv_rel, whiskerRight_rel,
      eval_rel, rightUnitor_hom_rel, leftUnitor_inv_rel]
    constructor
    · rintro ⟨b, ⟨h₁, h₂⟩, c, ⟨g₁, g₂, g₃⟩, k₁, k₂⟩
      have hg₂ : (OrderDual.ofDual c.1.2 : P) ≤ (OrderDual.ofDual b.2.1 : P) := g₂
      exact ⟨pu.1, le_rfl, h₁.trans (g₁.trans (k₁.trans (hg₂.trans (h₂.trans (g₃.trans k₂)))))⟩
    · rintro ⟨p, h₁, h₂⟩
      exact ⟨(pu.1, (OrderDual.toDual pu.1, pu.1)), ⟨le_rfl, le_rfl⟩,
        ((pu.1, OrderDual.toDual pu.1), pu.1), ⟨le_rfl, le_rfl, le_rfl⟩, le_rfl, h₁.trans h₂⟩
  evaluation_coevaluation' := hom_ext fun uq qu ↦ by
    simp only [comp_rel, whiskerRight_rel, coeval_rel, associator_hom_rel, whiskerLeft_rel,
      eval_rel, leftUnitor_hom_rel, rightUnitor_inv_rel]
    constructor
    · rintro ⟨b, ⟨h₁, h₂⟩, c, ⟨g₁, g₂, g₃⟩, k₁, k₂⟩
      have hk₁ : (OrderDual.ofDual qu.1 : P) ≤ (OrderDual.ofDual c.1 : P) := k₁
      have hg₁ : (OrderDual.ofDual c.1 : P) ≤ (OrderDual.ofDual b.1.1 : P) := g₁
      have hg₃ : (OrderDual.ofDual c.2.2 : P) ≤ (OrderDual.ofDual b.2 : P) := g₃
      have hh₂ : (OrderDual.ofDual b.2 : P) ≤ (OrderDual.ofDual uq.2 : P) := h₂
      refine ⟨qu.1, ?_, le_rfl⟩
      change (OrderDual.ofDual qu.1 : P) ≤ (OrderDual.ofDual uq.2 : P)
      exact hk₁.trans (hg₁.trans (h₁.trans (g₂.trans (k₂.trans (hg₃.trans hh₂)))))
    · rintro ⟨q, h₁, h₂⟩
      have hh₂ : (OrderDual.ofDual qu.1 : P) ≤ (OrderDual.ofDual q : P) := h₂
      have hh₁ : (OrderDual.ofDual q : P) ≤ (OrderDual.ofDual uq.2 : P) := h₁
      exact ⟨((qu.1, (OrderDual.ofDual qu.1 : P)), uq.2), ⟨le_rfl, le_rfl⟩,
        (qu.1, ((OrderDual.ofDual qu.1 : P), uq.2)), ⟨le_rfl, le_rfl, le_rfl⟩,
        le_rfl, hh₂.trans hh₁⟩

/-- Identification of the categorical coevaluation `η_ (dualObj P) P` with `coeval P`. -/
@[simp, grind =]
theorem coevaluation_dualObj (P : Distributor.{u}) : η_ (dualObj P) P = coeval P := rfl

/-- Identification of the categorical evaluation `ε_ (dualObj P) P` with `eval P`. -/
@[simp, grind =]
theorem evaluation_dualObj (P : Distributor.{u}) : ε_ (dualObj P) P = eval P := rfl

/-- Every preorder `P` has `dualObj P` as its left dual in `Preord.Distributor`. -/
instance instHasLeftDual (P : Distributor.{u}) : HasLeftDual P where
  leftDual := dualObj P

/-- Every preorder `P` has a right dual in `Preord.Distributor` via the symmetric braiding. -/
instance instHasRightDual (P : Distributor.{u}) : HasRightDual P :=
  BraidedCategory.hasRightDualOfHasLeftDual (X := P)

/-- `Preord.Distributor` is left rigid. -/
instance instLeftRigidCategory : LeftRigidCategory Distributor.{u} where

/-- `Preord.Distributor` is right rigid. -/
instance instRightRigidCategory : RightRigidCategory Distributor.{u} where

/-- `Preord.Distributor` is a rigid (hence compact closed, as it is symmetric) monoidal category. -/
instance instRigidCategory : RigidCategory Distributor.{u} where

/-- Contravariant transpose / mate `dualObj Q ⟶ dualObj P` of a distributor `d : P ⟶ Q`, swapping
arguments across order duality. -/
@[expose] def opHom {P Q : Distributor.{u}} (d : P ⟶ Q) : dualObj Q ⟶ dualObj P where
  rel q p := d.rel (OrderDual.ofDual p : P) (OrderDual.ofDual q : Q)
  mono {_ _ _ _} hq hp h := d.mono hp hq h

/-- Relation characterization of the contravariant mate `opHom d`. -/
@[simp, grind =]
theorem opHom_rel {P Q : Distributor.{u}} (d : P ⟶ Q) (q : dualObj Q) (p : dualObj P) :
    (opHom d).rel q p ↔ d.rel (OrderDual.ofDual p : P) (OrderDual.ofDual q : Q) := Iff.rfl

/-- Taking the contravariant mate preserves identity distributors. -/
@[simp, grind =] theorem opHom_id (P : Distributor.{u}) : opHom (𝟙 P) = 𝟙 (dualObj P) :=
  hom_ext fun _ _ ↦ Iff.rfl

/-- Taking the contravariant mate reverses distributor composition. -/
@[simp, grind =] theorem opHom_comp {P Q R : Distributor.{u}} (d₁ : P ⟶ Q) (d₂ : Q ⟶ R) :
    opHom (d₁ ≫ d₂) = opHom d₂ ≫ opHom d₁ :=
  hom_ext fun _ _ ↦
    ⟨fun ⟨q, h₁, h₂⟩ ↦ ⟨OrderDual.toDual q, h₂, h₁⟩,
      fun ⟨q, h₂, h₁⟩ ↦ ⟨(OrderDual.ofDual q : Q), h₁, h₂⟩⟩

/-- Curried compact-closed transpose `unitObj ⟶ dualObj P ⊗ Q` of a distributor `d : P ⟶ Q`. -/
@[expose] def transpose {P Q : Distributor.{u}} (d : P ⟶ Q) : unitObj ⟶ dualObj P ⊗ Q :=
  coeval P ≫ (dualObj P ◁ d)

/-- Definitional formula for `transpose d`. -/
theorem transpose_def {P Q : Distributor.{u}} (d : P ⟶ Q) :
    transpose d = coeval P ≫ (dualObj P ◁ d) := rfl

/-- Relation characterization of the curried transpose `transpose d`. -/
@[simp, grind =]
theorem transpose_rel {P Q : Distributor.{u}} (d : P ⟶ Q) (u : unitObj)
    (pq : (dualObj P ⊗ Q : Distributor.{u})) :
    (transpose d).rel u pq ↔ d.rel (OrderDual.ofDual pq.1 : P) pq.2 := by
  simp only [transpose_def, comp_rel, coeval_rel, whiskerLeft_rel]
  refine ⟨fun ⟨x, hx₁, hx₂, hd⟩ ↦ ?_,
    fun hd ↦ ⟨(pq.1, (OrderDual.ofDual pq.1 : P)), le_rfl, le_rfl, hd⟩⟩
  have hx₂' : (OrderDual.ofDual pq.1 : P) ≤ (OrderDual.ofDual x.1 : P) := hx₂
  exact d.mono_left (hx₂'.trans hx₁) hd

/-- Curried transposition defines an order isomorphism `(P ⟶ Q) ≃o (unitObj ⟶ dualObj P ⊗ Q)`. -/
@[expose] def transposeOrderIso (P Q : Distributor.{u}) :
    (P ⟶ Q) ≃o (unitObj ⟶ dualObj P ⊗ Q) where
  toFun := transpose
  invFun f :=
    { rel := fun p q ↦ f.rel PUnit.unit (OrderDual.toDual p, q)
      mono := fun {_ _ _ _} hp hq h ↦ f.mono le_rfl ⟨hp, hq⟩ h }
  left_inv d := hom_ext fun p q ↦ transpose_rel d PUnit.unit (OrderDual.toDual p, q)
  right_inv _ := hom_ext fun u pq ↦ by cases u; exact transpose_rel _ PUnit.unit pq
  map_rel_iff' {d₁ d₂} :=
    ⟨fun h p q hd ↦
      (transpose_rel d₂ PUnit.unit (OrderDual.toDual p, q)).mp
        (h PUnit.unit (OrderDual.toDual p, q)
          ((transpose_rel d₁ PUnit.unit (OrderDual.toDual p, q)).mpr hd)),
     fun h u pq hd ↦
      (transpose_rel d₂ u pq).mpr
        (h (OrderDual.ofDual pq.1 : P) pq.2 ((transpose_rel d₁ u pq).mp hd))⟩

/-- Forward action of `transposeOrderIso P Q` is `transpose`. -/
@[simp, grind =] theorem transposeOrderIso_apply (P Q : Distributor.{u}) (d : P ⟶ Q) :
    transposeOrderIso P Q d = transpose d := rfl

/-- Relation characterization of `(transposeOrderIso P Q).symm f`. -/
@[simp, grind =]
theorem transposeOrderIso_symm_rel (P Q : Distributor.{u}) (f : unitObj ⟶ dualObj P ⊗ Q)
    (p : P) (q : Q) :
    ((transposeOrderIso P Q).symm f).rel p q ↔ f.rel PUnit.unit (OrderDual.toDual p, q) := Iff.rfl

/-- Compact-closed left-sliding law: transposing `e ≫ k` slides `e` onto the `dualObj` leg as
`opHom e`. -/
theorem transpose_comp_left {P Q R : Distributor.{u}} (e : P ⟶ R) (k : R ⟶ Q) :
    transpose (e ≫ k) = transpose k ≫ (opHom e ⊗ₘ 𝟙 Q) := by
  ext u pq
  simp only [transpose_rel, comp_rel, tensorHom_rel, opHom_rel, id_rel]
  exact ⟨fun ⟨r, he, hk⟩ ↦ ⟨(OrderDual.toDual r, pq.2), hk, he, le_rfl⟩,
    fun ⟨rq, hk, he, hq⟩ ↦ ⟨(OrderDual.ofDual rq.1 : R), he, k.mono_right hq hk⟩⟩

/-- Compact-closed right-sliding law: transposing `h ≫ g` slides `g` onto the covariant leg. -/
theorem transpose_comp_right {P Q R : Distributor.{u}} (h : P ⟶ R) (g : R ⟶ Q) :
    transpose (h ≫ g) = transpose h ≫ (𝟙 (dualObj P) ⊗ₘ g) := by
  ext u pq
  simp only [transpose_rel, comp_rel, tensorHom_rel, id_rel]
  exact ⟨fun ⟨r, hh, hg⟩ ↦ ⟨(pq.1, r), hh, le_rfl, hg⟩,
    fun ⟨pr, hh, hp, hg⟩ ↦ by
      have hp' : (OrderDual.ofDual pq.1 : P) ≤ (OrderDual.ofDual pr.1 : P) := hp
      exact ⟨pr.2, h.mono_left hp' hh, hg⟩⟩

/-- Covector `dualObj P ⟶ unitObj` associated to a vector `f : unitObj ⟶ P` via the evaluation
cap and symmetric braiding. -/
@[expose] def covecOfVec {P : Distributor.{u}} (f : unitObj ⟶ P) : dualObj P ⟶ unitObj :=
  (ρ_ (dualObj P)).inv ≫ (dualObj P ◁ f) ≫ (β_ (dualObj P) P).hom ≫ eval P

/-- Definitional formula for `covecOfVec f`. -/
theorem covecOfVec_def {P : Distributor.{u}} (f : unitObj ⟶ P) :
    covecOfVec f = (ρ_ (dualObj P)).inv ≫ (dualObj P ◁ f) ≫ (β_ (dualObj P) P).hom ≫ eval P := rfl

/-- Relation characterization of `covecOfVec f`. -/
@[simp, grind =]
theorem covecOfVec_rel {P : Distributor.{u}} (f : unitObj ⟶ P) (p : dualObj P) (u : unitObj) :
    (covecOfVec f).rel p u ↔ f.rel PUnit.unit (OrderDual.ofDual p : P) := by
  simp only [covecOfVec_def, comp_rel, rightUnitor_inv_rel, whiskerLeft_rel, braiding_hom_rel,
    eval_rel]
  constructor
  · rintro ⟨x₁, hx₁, x₂, ⟨hx₂, hf⟩, x₃, ⟨hb₁, hb₂⟩, hev⟩
    cases x₁.2
    have hb₁' : (OrderDual.ofDual x₃.2 : P) ≤ (OrderDual.ofDual x₂.1 : P) := hb₁
    have hx₂' : (OrderDual.ofDual x₂.1 : P) ≤ (OrderDual.ofDual x₁.1 : P) := hx₂
    have hx₁' : (OrderDual.ofDual x₁.1 : P) ≤ (OrderDual.ofDual p : P) := hx₁
    exact f.mono_right (hb₂.trans (hev.trans (hb₁'.trans (hx₂'.trans hx₁')))) hf
  · intro hf
    exact ⟨(p, PUnit.unit), le_rfl, (p, (OrderDual.ofDual p : P)), ⟨le_rfl, hf⟩,
      ((OrderDual.ofDual p : P), p), ⟨le_rfl, le_rfl⟩, le_rfl⟩

/-- Rank-one outer-product covector `dualObj P ⊗ Q ⟶ unitObj` built from a vector `f : unitObj ⟶ P`
and a covector `r : Q ⟶ unitObj`. -/
@[expose] def rankOneCovec {P Q : Distributor.{u}} (f : unitObj ⟶ P) (r : Q ⟶ unitObj) :
    dualObj P ⊗ Q ⟶ unitObj :=
  (covecOfVec f ⊗ₘ r) ≫ (λ_ unitObj).hom

/-- Definitional formula for `rankOneCovec f r`. -/
theorem rankOneCovec_def {P Q : Distributor.{u}} (f : unitObj ⟶ P) (r : Q ⟶ unitObj) :
    rankOneCovec f r = (covecOfVec f ⊗ₘ r) ≫ (λ_ unitObj).hom := rfl

/-- Relation characterization of the rank-one outer-product covector `rankOneCovec f r`. -/
@[simp, grind =]
theorem rankOneCovec_rel {P Q : Distributor.{u}} (f : unitObj ⟶ P) (r : Q ⟶ unitObj)
    (pq : (dualObj P ⊗ Q : Distributor.{u})) (u : unitObj) :
    (rankOneCovec f r).rel pq u ↔
      f.rel PUnit.unit (OrderDual.ofDual pq.1 : P) ∧ r.rel pq.2 PUnit.unit := by
  simp only [rankOneCovec_def, comp_rel, tensorHom_rel, covecOfVec_rel, leftUnitor_hom_rel]
  exact ⟨fun ⟨uu, ⟨hf, hr⟩, _⟩ ↦ by cases uu.2; exact ⟨hf, hr⟩,
    fun ⟨hf, hr⟩ ↦ ⟨(PUnit.unit, PUnit.unit), ⟨hf, hr⟩, trivial⟩⟩

/-- Pairing the curried transpose `transpose m` against a rank-one covector `rankOneCovec f r`
computes the composite scalar `f ≫ m ≫ r`. -/
theorem transpose_comp_rankOneCovec {P Q : Distributor.{u}} (m : P ⟶ Q)
    (f : unitObj ⟶ P) (r : Q ⟶ unitObj) :
    transpose m ≫ rankOneCovec f r = f ≫ m ≫ r := by
  ext u v; cases u; cases v
  simp only [comp_rel, transpose_rel, rankOneCovec_rel]
  exact ⟨fun ⟨pq, hm, hf, hr⟩ ↦ ⟨(OrderDual.ofDual pq.1 : P), hf, pq.2, hm, hr⟩,
    fun ⟨p, hf, q, hm, hr⟩ ↦ ⟨(OrderDual.toDual p, q), hm, hf, hr⟩⟩

/-- Every covector `n : dualObj P ⊗ Q ⟶ unitObj` decomposes canonically as the join of principal
rank-one covectors `rankOneCovec (principalUpper p) (principalLower q)` indexed by the pairs
`(p, q)` satisfying `n.rel (toDual p, q) *`. -/
theorem eq_iSup_rankOneCovec {P Q : Distributor.{u}} (n : dualObj P ⊗ Q ⟶ unitObj) :
    n = ⨆ (pq : { x : P × Q // n.rel (OrderDual.toDual x.1, x.2) PUnit.unit }),
      rankOneCovec (principalUpper pq.val.1) (principalLower pq.val.2) := by
  ext xy u; cases u
  simp only [iSup_rel, rankOneCovec_rel, principalUpper_rel, principalLower_rel]
  refine ⟨fun hn ↦ ⟨⟨((OrderDual.ofDual xy.1 : P), xy.2), hn⟩, le_rfl, le_rfl⟩, ?_⟩
  rintro ⟨⟨⟨p, q⟩, hpq⟩, hp, hq⟩
  have hp' : xy.1 ≤ OrderDual.toDual p := hp
  exact n.mono_left ⟨hp', hq⟩ hpq

/-! ### 5. Discrete Preorder Embedding and Non-Discrete Benchmark -/

/-- Type wrapper equipping `α` with the discrete partial order `x ≤ y ↔ x = y`. -/
@[ext]
structure DiscretePreord (α : Type u) : Type u where
  /-- Wrap an element of `α` in the discrete partial order. -/
  of ::
  /-- Underlying element of `α`. -/
  as : α

/-- Canonical bijection between `α` and `DiscretePreord α`. -/
@[expose] def DiscretePreord.equiv (α : Type u) : α ≃ DiscretePreord α where
  toFun := DiscretePreord.of
  invFun := DiscretePreord.as
  left_inv _ := rfl
  right_inv _ := rfl

/-- Discrete partial order on `DiscretePreord α` given by equality. -/
instance DiscretePreord.instPartialOrder {α : Type u} :
    PartialOrder (DiscretePreord α) where
  le x y := x = y
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

/-- Order in `DiscretePreord α` is equality. -/
@[simp, grind =]
theorem DiscretePreord.le_iff {α : Type u} {x y : DiscretePreord α} :
    x ≤ y ↔ x = y := Iff.rfl

/-- Full and faithful embedding of the category `RelCat` of types and binary relations into
`Preord.Distributor` via discrete preorders. -/
@[expose, instance_reducible]
def relCatToDistributor : RelCat.{u} ⥤ Distributor.{u} where
  obj X := of (DiscretePreord (@id (Type u) X))
  map r :=
    { rel := fun x y ↦ (x.as, y.as) ∈ r.rel
      mono := by rintro _ _ _ _ rfl rfl h; exact h }
  map_id X := hom_ext fun x y ↦ by
    change (x.as, y.as) ∈ (𝟙 X : X ⟶ X).rel ↔ x = y
    rw [RelCat.Hom.rel_id_apply₂, DiscretePreord.ext_iff]
  map_comp r s := hom_ext fun x z ↦ by
    change (x.as, z.as) ∈ (r ≫ s).rel ↔ _
    rw [RelCat.Hom.rel_comp_apply₂]
    exact ⟨fun ⟨y, hr, hs⟩ ↦ ⟨⟨y⟩, hr, hs⟩, fun ⟨y, hr, hs⟩ ↦ ⟨y.as, hr, hs⟩⟩

/-- Object action of `relCatToDistributor`. -/
theorem relCatToDistributor_obj (X : Type u) :
    relCatToDistributor.obj (X : RelCat.{u}) = of (DiscretePreord X) := rfl

/-- Relation characterization of `relCatToDistributor.map r`. -/
@[simp, grind =]
theorem relCatToDistributor_map_rel {X Y : RelCat.{u}} (r : X ⟶ Y)
    (x : relCatToDistributor.obj X) (y : relCatToDistributor.obj Y) :
    (relCatToDistributor.map r).rel x y ↔ (x.as, y.as) ∈ r.rel := Iff.rfl

/-- `relCatToDistributor` is full: every distributor between discrete preorders is an arbitrary
binary relation. -/
instance instFullRelCatToDistributor : relCatToDistributor.{u}.Full where
  map_surjective {X Y} d :=
    ⟨RelCat.Hom.ofRel
        { xy | d.rel (DiscretePreord.of (α := @id (Type u) X) xy.1)
            (DiscretePreord.of (α := @id (Type u) Y) xy.2) },
      hom_ext fun _ _ ↦ Iff.rfl⟩

/-- `relCatToDistributor` is faithful. -/
instance instFaithfulRelCatToDistributor : relCatToDistributor.{u}.Faithful where
  map_injective {X Y _ _} h := by
    apply RelCat.Hom.ext
    ext ⟨x, y⟩
    exact iff_of_eq (congrArg
      (fun d ↦ Hom.rel d (DiscretePreord.of (α := @id (Type u) X) x)
        (DiscretePreord.of (α := @id (Type u) Y) y)) h)

/-- On `Distributor.of ℕ`, the identity distributor relates `0` to `1` since `0 ≤ 1`. -/
theorem id_nat_rel_zero_one : Hom.rel (𝟙 (of ℕ)) (0 : ℕ) (1 : ℕ) :=
  Nat.zero_le 1

/-- On `Distributor.of ℕ`, the identity distributor does not relate `1` to `0`. -/
theorem not_id_nat_rel_one_zero : ¬ Hom.rel (𝟙 (of ℕ)) (1 : ℕ) (0 : ℕ) :=
  Nat.not_succ_le_zero 0

/-- Non-discrete benchmark on `Distributor.of ℕ`: `(𝟙 (of ℕ)).rel 0 1` holds even though `0 ≠ 1`,
separating general preorders in `Preord.Distributor` from discrete objects in the image of
`relCatToDistributor`. -/
theorem id_nat_rel_zero_one_and_ne : Hom.rel (𝟙 (of ℕ)) (0 : ℕ) (1 : ℕ) ∧ (0 : ℕ) ≠ 1 :=
  ⟨Nat.zero_le 1, Nat.zero_ne_one⟩

/-- `Preord.Distributor` is locally preordered by pointwise implication on distributors, with
composition monotone in both arguments. -/
instance instLocallyPreordered : LocallyPreordered Distributor.{u} where
  comp_mono_left := comp_mono_left
  comp_mono_right := comp_mono_right

end Distributor

end Preord
