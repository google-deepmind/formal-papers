module

public import PaperLib.Algebra.PseudoMVAlgebra.Representation.GoodCone
public import Mathlib.GroupTheory.OreLocalization.Basic

import PaperLib.Algebra.Order.RepresentableLatticeGroup

/-!
# Universal Unital $\ell$-Group and Dvurečenskij's Representation Theorem

This module defines bundled unital $\ell$-group homomorphisms (`UnitalLatticeAddMonoidHom`),
constructs Dvurečenskij's universal unital $\ell$-group
`(PseudoMVAlgebra.UniversalGroup M, PseudoMVAlgebra.universalUnit M)` of an arbitrary (not
necessarily commutative) Georgescu–Iorgulescu pseudo MV-algebra `M` as the additive Ore
localization of its positive-cone good-sequence monoid `PseudoMVAlgebra.GoodSeq M`, proves
Dvurečenskij's representation theorem (`PseudoMVAlgebra.universalUnitIntervalEquiv`) identifying
every pseudo MV-algebra `M` canonically with $\Gamma(\mathrm{UniversalGroup}(M), u_M)$, and
establishes the universal extension of pseudo MV-algebra homomorphisms $M \to \Gamma(H, v)$ to
unital $\ell$-group homomorphisms.

## Main declarations

- `UnitalLatticeAddMonoidHom`, `UnitalLatticeAddMonoidHom.equivUnitalLGroupHom`,
  `UnitalOrderAddMonoidIso`: bundled homomorphisms and isomorphisms of unital additive
  $\ell$-groups $(G, u) \to (H, v)$, together with the canonical bridge equivalence identifying
  `UnitalLatticeAddMonoidHom` with `UnitalLGroupHom` on commutative $\ell$-groups.
- `PseudoMVAlgebra.GoodSeq.instAddOreSetTop`, `PseudoMVAlgebra.UniversalGroup`,
  `PseudoMVAlgebra.UniversalGroup.diff`, `PseudoMVAlgebra.UniversalGroup.ofGoodSeq`: left Ore
  localization of `GoodSeq M` equipped with its induced `AddGroup`, `Lattice`, `AddLeftMono`, and
  `AddRightMono` instances, together with the injective lattice-preserving positive-cone embedding
  `GoodSeq M →+ UniversalGroup M`.
- `PseudoMVAlgebra.universalUnit`, `PseudoMVAlgebra.isStrongOrderUnit_universalUnit`,
  `PseudoMVAlgebra.universalUnitIntervalEquiv`: distinguished strong order unit
  $u_M = \iota(\mathrm{single}(1))$ and canonical isomorphism
  $M \simeq_{\mathrm{pMV}} \Gamma(\mathrm{UniversalGroup}(M), u_M)$ translating
  `PseudoMVAlgebra.IsPartialAddDefined` to group addition in `UniversalGroup M`.
- `PseudoMVAlgebra.UniversalGroup.liftUnitalHom`,
  `PseudoMVAlgebra.UniversalGroup.liftUnitalHom_unique`: universal lifting and uniqueness of any
  `PseudoMVHom M (UnitIntervalPseudoMV H v)` to
  `UnitalLatticeAddMonoidHom (UniversalGroup M) H (universalUnit M) v`.

## References

* Jean B. Nganou, *MV-frames*, arXiv:2405.03604 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section UnitalLatticeMorphisms

/-- Bundled homomorphism of unital additive $\ell$-groups `(G, u) → (H, v)`, extending
`LatticeAddMonoidHom G H` with preservation of the distinguished order units (`f u = v`). -/
structure UnitalLatticeAddMonoidHom (G H : Type*) [AddZeroClass G] [Lattice G]
    [AddZeroClass H] [Lattice H] (u : G) (v : H) extends LatticeAddMonoidHom G H where
  /-- Preservation of the distinguished order unit. -/
  map_unit' : toFun u = v

/-- Underlying `LatticeAddMonoidHom` of a `UnitalLatticeAddMonoidHom`. -/
add_decl_doc UnitalLatticeAddMonoidHom.toLatticeAddMonoidHom

namespace UnitalLatticeAddMonoidHom

section Basic

variable {G H K : Type*} [AddZeroClass G] [Lattice G] [AddZeroClass H] [Lattice H]
  [AddZeroClass K] [Lattice K] {u : G} {v : H} {w : K}

/-- `FunLike` instance for `UnitalLatticeAddMonoidHom`. -/
instance instFunLike : FunLike (UnitalLatticeAddMonoidHom G H u v) G H where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `AddMonoidHomClass` instance for `UnitalLatticeAddMonoidHom`. -/
instance instAddMonoidHomClass : AddMonoidHomClass (UnitalLatticeAddMonoidHom G H u v) G H where
  map_add f := f.map_add'
  map_zero f := f.map_zero'

/-- `SupHomClass` instance for `UnitalLatticeAddMonoidHom`. -/
instance instSupHomClass : SupHomClass (UnitalLatticeAddMonoidHom G H u v) G H where
  map_sup f := f.map_sup'

/-- `InfHomClass` instance for `UnitalLatticeAddMonoidHom`. -/
instance instInfHomClass : InfHomClass (UnitalLatticeAddMonoidHom G H u v) G H where
  map_inf f := f.map_inf'

/-- `LatticeHomClass` instance for `UnitalLatticeAddMonoidHom`. -/
instance instLatticeHomClass : LatticeHomClass (UnitalLatticeAddMonoidHom G H u v) G H where

/-- `OrderHomClass` instance for `UnitalLatticeAddMonoidHom`. -/
instance instOrderHomClass : OrderHomClass (UnitalLatticeAddMonoidHom G H u v) G H :=
  SupHomClass.toOrderHomClass

/-- Extensionality for `UnitalLatticeAddMonoidHom`. -/
@[ext] theorem ext {f g : UnitalLatticeAddMonoidHom G H u v} (h : ∀ x : G, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Evaluation of the underlying `LatticeAddMonoidHom` agrees with evaluation of `f`. -/
@[simp, grind =] lemma toLatticeAddMonoidHom_apply (f : UnitalLatticeAddMonoidHom G H u v) (x : G) :
    f.toLatticeAddMonoidHom x = f x := rfl

/-- Evaluation of a `UnitalLatticeAddMonoidHom` constructed via `mk`. -/
@[simp, grind =] lemma mk_apply (f : LatticeAddMonoidHom G H) (hu : f u = v) (x : G) :
    (UnitalLatticeAddMonoidHom.mk f hu) x = f x := rfl

/-- Any `UnitalLatticeAddMonoidHom` maps the domain unit `u` to the codomain unit `v`. -/
@[simp, grind =] theorem map_unit (f : UnitalLatticeAddMonoidHom G H u v) : f u = v := f.map_unit'

variable (G u) in
/-- Identity `UnitalLatticeAddMonoidHom` on `(G, u)`. -/
def id : UnitalLatticeAddMonoidHom G G u u := ⟨LatticeAddMonoidHom.id G, rfl⟩

/-- Evaluation of `UnitalLatticeAddMonoidHom.id G u` at `x`. -/
@[simp, grind =] lemma id_apply (x : G) : UnitalLatticeAddMonoidHom.id G u x = x := rfl

/-- Definitional coercion of `UnitalLatticeAddMonoidHom.id G u` to the identity function. -/
lemma id_def : ⇑(UnitalLatticeAddMonoidHom.id G u) = _root_.id := rfl

/-- Composition of `UnitalLatticeAddMonoidHom`s. -/
def comp (g : UnitalLatticeAddMonoidHom H K v w) (f : UnitalLatticeAddMonoidHom G H u v) :
    UnitalLatticeAddMonoidHom G K u w :=
  ⟨g.toLatticeAddMonoidHom.comp f.toLatticeAddMonoidHom,
   (congrArg g f.map_unit).trans g.map_unit⟩

/-- Evaluation of the composite `g.comp f` at `x`. -/
@[simp, grind =] lemma comp_apply (g : UnitalLatticeAddMonoidHom H K v w)
    (f : UnitalLatticeAddMonoidHom G H u v) (x : G) : (g.comp f) x = g (f x) := rfl

/-- Definitional coercion of `g.comp f` to function composition `g ∘ f`. -/
lemma comp_def (g : UnitalLatticeAddMonoidHom H K v w)
    (f : UnitalLatticeAddMonoidHom G H u v) : ⇑(g.comp f) = g ∘ f := rfl

/-- Left identity law for composition of `UnitalLatticeAddMonoidHom`s. -/
@[simp, grind =] lemma id_comp (f : UnitalLatticeAddMonoidHom G H u v) :
    (UnitalLatticeAddMonoidHom.id H v).comp f = f := ext fun _ ↦ rfl

/-- Right identity law for composition of `UnitalLatticeAddMonoidHom`s. -/
@[simp, grind =] lemma comp_id (f : UnitalLatticeAddMonoidHom G H u v) :
    f.comp (UnitalLatticeAddMonoidHom.id G u) = f := ext fun _ ↦ rfl

/-- Associativity of composition of `UnitalLatticeAddMonoidHom`s. -/
lemma comp_assoc {L : Type*} [AddZeroClass L] [Lattice L] {z : L}
    (h : UnitalLatticeAddMonoidHom K L w z) (g : UnitalLatticeAddMonoidHom H K v w)
    (f : UnitalLatticeAddMonoidHom G H u v) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

end Basic

section CommBridge

variable {G H : Type*} [AddCommGroup G] [Lattice G] [AddCommGroup H] [Lattice H] {u : G} {v : H}

/-- Canonical equivalence identifying `UnitalLatticeAddMonoidHom G H u v` with
`UnitalLGroupHom G H u v` (`PaperLib.Logic.NonClassical.MVAlgebra`) on commutative
$\ell$-groups. -/
def equivUnitalLGroupHom :
    UnitalLatticeAddMonoidHom G H u v ≃ UnitalLGroupHom G H u v where
  toFun f :=
    { toAddMonoidHom := f.toAddMonoidHom
      map_sup' := f.map_sup'
      map_inf' := f.map_inf'
      map_unit' := f.map_unit' }
  invFun φ :=
    { toLatticeAddMonoidHom :=
        { toAddMonoidHom := φ.toAddMonoidHom
          map_sup' := φ.map_sup'
          map_inf' := φ.map_inf' }
      map_unit' := φ.map_unit' }
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := UnitalLGroupHom.ext fun _ ↦ rfl

/-- `equivUnitalLGroupHom` preserves the underlying function of `f`. -/
lemma equivUnitalLGroupHom_def (f : UnitalLatticeAddMonoidHom G H u v) :
    ⇑(equivUnitalLGroupHom f) = ⇑f := rfl

/-- Evaluation of `equivUnitalLGroupHom f` at `x`. -/
@[simp, grind =] lemma equivUnitalLGroupHom_apply (f : UnitalLatticeAddMonoidHom G H u v) (x : G) :
    equivUnitalLGroupHom f x = f x := rfl

/-- Evaluation of `equivUnitalLGroupHom.symm φ` at `x`. -/
@[simp, grind =] lemma equivUnitalLGroupHom_symm_apply (φ : UnitalLGroupHom G H u v) (x : G) :
    equivUnitalLGroupHom.symm φ x = φ x := rfl

end CommBridge

end UnitalLatticeAddMonoidHom

/-- Bundled isomorphism of unital additive $\ell$-groups `(G, u) ≃ (H, v)`, extending `G ≃+o H`
(`OrderAddMonoidIso G H`) with preservation of the distinguished order units (`e u = v`). -/
structure UnitalOrderAddMonoidIso (G H : Type*) [AddZeroClass G] [Lattice G]
    [AddZeroClass H] [Lattice H] (u : G) (v : H) extends G ≃+o H where
  /-- Preservation of the distinguished order unit. -/
  map_unit' : toFun u = v

/-- Underlying `OrderAddMonoidIso` of a `UnitalOrderAddMonoidIso`. -/
add_decl_doc UnitalOrderAddMonoidIso.toOrderAddMonoidIso

namespace UnitalOrderAddMonoidIso

variable {G H K : Type*} [AddZeroClass G] [Lattice G] [AddZeroClass H] [Lattice H]
  [AddZeroClass K] [Lattice K] {u : G} {v : H} {w : K}

/-- `EquivLike` instance for `UnitalOrderAddMonoidIso`. -/
instance instEquivLike : EquivLike (UnitalOrderAddMonoidIso G H u v) G H where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h

/-- `AddEquivClass` instance for `UnitalOrderAddMonoidIso`. -/
instance instAddEquivClass : AddEquivClass (UnitalOrderAddMonoidIso G H u v) G H where
  map_add e := e.map_add'

/-- `OrderIsoClass` instance for `UnitalOrderAddMonoidIso`. -/
instance instOrderIsoClass : OrderIsoClass (UnitalOrderAddMonoidIso G H u v) G H where
  map_le_map_iff e := e.map_le_map_iff'

/-- `LatticeHomClass` instance for `UnitalOrderAddMonoidIso`. -/
instance instLatticeHomClass : LatticeHomClass (UnitalOrderAddMonoidIso G H u v) G H where
  map_sup e := map_sup e.toOrderAddMonoidIso
  map_inf e := map_inf e.toOrderAddMonoidIso

/-- Extensionality for `UnitalOrderAddMonoidIso`. -/
@[ext] theorem ext {e₁ e₂ : UnitalOrderAddMonoidIso G H u v} (h : ∀ x : G, e₁ x = e₂ x) :
    e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

/-- Evaluation of the underlying `OrderAddMonoidIso` agrees with evaluation of `e`. -/
@[simp, grind =] lemma toOrderAddMonoidIso_apply (e : UnitalOrderAddMonoidIso G H u v) (x : G) :
    e.toOrderAddMonoidIso x = e x := rfl

/-- Evaluation of a `UnitalOrderAddMonoidIso` constructed via `mk`. -/
@[simp, grind =] lemma mk_apply (e : G ≃+o H) (hu : e u = v) (x : G) :
    (UnitalOrderAddMonoidIso.mk e hu) x = e x := rfl

/-- Any `UnitalOrderAddMonoidIso` maps the domain unit `u` to the codomain unit `v`. -/
@[simp, grind =] theorem map_unit (e : UnitalOrderAddMonoidIso G H u v) : e u = v := e.map_unit'

/-- Underlying `UnitalLatticeAddMonoidHom` of a `UnitalOrderAddMonoidIso`. -/
def toUnitalLatticeAddMonoidHom (e : UnitalOrderAddMonoidIso G H u v) :
    UnitalLatticeAddMonoidHom G H u v :=
  ⟨e.toOrderAddMonoidIso.toLatticeAddMonoidHom, e.map_unit⟩

/-- Evaluation of `e.toUnitalLatticeAddMonoidHom` agrees with evaluation of `e`. -/
@[simp, grind =] lemma toUnitalLatticeAddMonoidHom_apply (e : UnitalOrderAddMonoidIso G H u v)
    (x : G) : e.toUnitalLatticeAddMonoidHom x = e x := rfl

/-- Definitional coercion of `e.toUnitalLatticeAddMonoidHom` to `⇑e`. -/
lemma toUnitalLatticeAddMonoidHom_def (e : UnitalOrderAddMonoidIso G H u v) :
    ⇑e.toUnitalLatticeAddMonoidHom = ⇑e := rfl

variable (G u) in
/-- Identity `UnitalOrderAddMonoidIso` on `(G, u)`. -/
@[refl] def refl : UnitalOrderAddMonoidIso G G u u := ⟨OrderAddMonoidIso.refl G, rfl⟩

/-- Evaluation of `UnitalOrderAddMonoidIso.refl G u` at `x`. -/
@[simp, grind =] lemma refl_apply (x : G) : UnitalOrderAddMonoidIso.refl G u x = x := rfl

/-- Definitional coercion of `UnitalOrderAddMonoidIso.refl G u` to the identity function. -/
lemma refl_def : ⇑(UnitalOrderAddMonoidIso.refl G u) = _root_.id := rfl

/-- Inverse of a `UnitalOrderAddMonoidIso`. -/
@[symm] def symm (e : UnitalOrderAddMonoidIso G H u v) : UnitalOrderAddMonoidIso H G v u :=
  ⟨e.toOrderAddMonoidIso.symm,
   (congrArg e.toOrderAddMonoidIso.symm e.map_unit.symm).trans
     (e.toOrderAddMonoidIso.symm_apply_apply u)⟩

/-- Left inverse law for `UnitalOrderAddMonoidIso.symm`. -/
@[simp, grind =] lemma symm_apply_apply (e : UnitalOrderAddMonoidIso G H u v) (x : G) :
    e.symm (e x) = x := e.left_inv x

/-- Right inverse law for `UnitalOrderAddMonoidIso.symm`. -/
@[simp, grind =] lemma apply_symm_apply (e : UnitalOrderAddMonoidIso G H u v) (y : H) :
    e (e.symm y) = y := e.right_inv y

/-- Involution law for `UnitalOrderAddMonoidIso.symm`. -/
@[simp] lemma symm_symm (e : UnitalOrderAddMonoidIso G H u v) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Definitional coercion of `e.symm` to `e.invFun`. -/
lemma symm_def (e : UnitalOrderAddMonoidIso G H u v) : ⇑e.symm = e.invFun := rfl

/-- The inverse isomorphism `e.symm` sends the codomain unit `v` back to `u`. -/
lemma symm_unit (e : UnitalOrderAddMonoidIso G H u v) : e.symm v = u :=
  e.symm.map_unit

/-- Composition of `UnitalOrderAddMonoidIso`s. -/
@[trans] def trans (e₁ : UnitalOrderAddMonoidIso G H u v) (e₂ : UnitalOrderAddMonoidIso H K v w) :
    UnitalOrderAddMonoidIso G K u w :=
  ⟨e₁.toOrderAddMonoidIso.trans e₂.toOrderAddMonoidIso,
   (congrArg e₂ e₁.map_unit).trans e₂.map_unit⟩

/-- Evaluation of the composite isomorphism `e₁.trans e₂` at `x`. -/
@[simp, grind =] lemma trans_apply (e₁ : UnitalOrderAddMonoidIso G H u v)
    (e₂ : UnitalOrderAddMonoidIso H K v w) (x : G) : (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Definitional coercion of `e₁.trans e₂` to function composition `e₂ ∘ e₁`. -/
lemma trans_def (e₁ : UnitalOrderAddMonoidIso G H u v)
    (e₂ : UnitalOrderAddMonoidIso H K v w) : ⇑(e₁.trans e₂) = e₂ ∘ e₁ := rfl

/-- Upgrade a bijective `UnitalLatticeAddMonoidHom` to a `UnitalOrderAddMonoidIso`. -/
noncomputable def ofBijective (f : UnitalLatticeAddMonoidHom G H u v) (hf : Function.Bijective f) :
    UnitalOrderAddMonoidIso G H u v :=
  ⟨f.toLatticeAddMonoidHom.toOrderAddMonoidIso hf, f.map_unit⟩

/-- Evaluation of `ofBijective f hf` at `x`. -/
@[simp, grind =] lemma ofBijective_apply (f : UnitalLatticeAddMonoidHom G H u v)
    (hf : Function.Bijective f) (x : G) : ofBijective f hf x = f x := rfl

/-- Definitional coercion of `ofBijective f hf` to `⇑f`. -/
lemma ofBijective_def (f : UnitalLatticeAddMonoidHom G H u v) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = ⇑f := rfl

end UnitalOrderAddMonoidIso

end UnitalLatticeMorphisms

section UniversalGroupAddGroup

namespace PseudoMVAlgebra

namespace GoodSeq

/-- Left Ore set instance on `⊤ : AddSubmonoid (GoodSeq M)`, using right cancellation and right
subtraction from `r ⊔ s`. -/
noncomputable instance instAddOreSetTop {M : Type*} [PseudoMVAlgebra M] :
    AddOreLocalization.AddOreSet (⊤ : AddSubmonoid (GoodSeq M)) where
  ore_right_cancel r₁ r₂ s h := ⟨0, by rw [add_right_cancel (b := s.val) h]⟩
  oreMin r s := GoodSeq.subR (r ⊔ s.val) s.val
  oreSubtra r s := ⟨GoodSeq.subR (r ⊔ s.val) r, trivial⟩
  ore_eq r s :=
    (GoodSeq.subR_add_of_le le_sup_left).trans (GoodSeq.subR_add_of_le le_sup_right).symm

end GoodSeq

/- Explicit universe `u` records that `UniversalGroup M` lives in the same universe `Type u` as
`M`. -/
/-- Dvurečenskij's universal additive $\ell$-group associated to a pseudo MV-algebra `M`, defined
as a dedicated 1-field wrapper around the additive Ore localization of `GoodSeq M` at `⊤`. -/
structure UniversalGroup.{u} (M : Type u) [PseudoMVAlgebra M] : Type u where
  /-- Construct an element of `UniversalGroup M` from the underlying Ore localization. -/
  ofRaw ::
  /-- Underlying element of `AddOreLocalization (⊤ : AddSubmonoid (GoodSeq M)) (GoodSeq M)`. -/
  raw : AddOreLocalization (⊤ : AddSubmonoid (GoodSeq M)) (GoodSeq M)

namespace UniversalGroup

variable {M : Type*} [PseudoMVAlgebra M]

/-- Extracting `raw` from `ofRaw q` recovers `q`. -/
@[simp]
lemma raw_ofRaw (q : AddOreLocalization (⊤ : AddSubmonoid (GoodSeq M)) (GoodSeq M)) :
    (ofRaw q).raw = q := rfl

/-- Extensionality for `UniversalGroup M`: equality reduces to equality of `raw` Ore fractions. -/
@[ext]
lemma ext {g₁ g₂ : UniversalGroup M} (h : g₁.raw = g₂.raw) : g₁ = g₂ := by
  cases g₁; cases g₂; subst h; rfl

/-- Formal left difference `-s + r` (`r -ₒ s`) in `UniversalGroup M` for `r, s : GoodSeq M`. -/
noncomputable def diff (r s : GoodSeq M) : UniversalGroup M :=
  ⟨AddOreLocalization.oreSub (S := (⊤ : AddSubmonoid (GoodSeq M))) r ⟨s, trivial⟩⟩

/-- Underlying Ore fraction of `diff r s`. -/
@[simp, grind =]
lemma raw_diff (r s : GoodSeq M) :
    (diff r s).raw =
      AddOreLocalization.oreSub (S := (⊤ : AddSubmonoid (GoodSeq M))) r ⟨s, trivial⟩ :=
  rfl

/-- Definitional unfolding of `diff r s`. -/
lemma diff_def (r s : GoodSeq M) :
    diff r s = ⟨AddOreLocalization.oreSub (S := (⊤ : AddSubmonoid (GoodSeq M))) r ⟨s, trivial⟩⟩ :=
  rfl

/-- Difference induction principle for `UniversalGroup M`. -/
@[elab_as_elim, induction_eliminator]
theorem ind {motive : UniversalGroup M → Prop}
    (h : ∀ r s : GoodSeq M, motive (diff r s)) : ∀ g : UniversalGroup M, motive g :=
  fun ⟨q⟩ ↦ AddOreLocalization.ind (fun r s ↦ h r s.val) q

/-- Left expansion invariance of formal differences: `diff r s = diff (t + r) (t + s)`. -/
lemma diff_expand_left (r s t : GoodSeq M) :
    diff r s = diff (t + r) (t + s) :=
  ext (AddOreLocalization.expand' (S := (⊤ : AddSubmonoid (GoodSeq M))) r ⟨s, trivial⟩ ⟨t, trivial⟩)

/-- Equality criterion for formal differences after aligning denominators to `s₁ ⊔ s₂`. -/
lemma diff_eq_diff_iff {r₁ s₁ r₂ s₂ : GoodSeq M} :
    diff r₁ s₁ = diff r₂ s₂ ↔
      GoodSeq.subR (s₁ ⊔ s₂) s₁ + r₁ = GoodSeq.subR (s₁ ⊔ s₂) s₂ + r₂ := by
  rw [UniversalGroup.ext_iff, raw_diff, raw_diff, AddOreLocalization.oreSub_eq_iff]
  set u₀ := GoodSeq.subR (s₁ ⊔ s₂) s₂
  set v₀ := GoodSeq.subR (s₁ ⊔ s₂) s₁
  have hs₀ : u₀ + s₂ = v₀ + s₁ :=
    (GoodSeq.subR_add_of_le le_sup_right).trans (GoodSeq.subR_add_of_le le_sup_left).symm
  refine ⟨?_, fun h ↦ ⟨⟨u₀, trivial⟩, v₀, h.symm, hs₀⟩⟩
  rintro ⟨⟨u, _⟩, v, hrv, hsv⟩
  simp only [AddSubmonoid.vadd_def, vadd_eq_add] at hrv hsv
  set w₁ := v₀ + s₁
  set w₂ := v + s₁
  set a := GoodSeq.subR (w₁ ⊔ w₂) w₁
  set b := GoodSeq.subR (w₁ ⊔ w₂) w₂
  have hab : a + w₁ = b + w₂ :=
    (GoodSeq.subR_add_of_le le_sup_left).trans (GoodSeq.subR_add_of_le le_sup_right).symm
  have hav : a + v₀ = b + v :=
    add_right_cancel (b := s₁) (by rw [add_assoc, add_assoc]; exact hab)
  have hau : a + u₀ = b + u :=
    add_right_cancel (b := s₂) (by
      calc (a + u₀) + s₂ = a + (u₀ + s₂) := add_assoc a u₀ s₂
        _ = a + w₁ := by rw [hs₀]
        _ = b + w₂ := hab
        _ = b + (u + s₂) := by rw [hsv]
        _ = (b + u) + s₂ := (add_assoc b u s₂).symm)
  refine add_left_cancel (a := a) ?_
  calc a + (v₀ + r₁)
      = (a + v₀) + r₁ := (add_assoc a v₀ r₁).symm
    _ = (b + v) + r₁ := by rw [hav]
    _ = b + (v + r₁) := add_assoc b v r₁
    _ = b + (u + r₂) := by rw [← hrv]
    _ = (b + u) + r₂ := (add_assoc b u r₂).symm
    _ = (a + u₀) + r₂ := by rw [← hau]
    _ = a + (u₀ + r₂) := add_assoc a u₀ r₂

/-- Zero element of `UniversalGroup M`. -/
noncomputable instance instZero : Zero (UniversalGroup M) := ⟨⟨0⟩⟩

/-- Addition on `UniversalGroup M`. -/
noncomputable instance instAdd : Add (UniversalGroup M) := ⟨fun g₁ g₂ ↦ ⟨g₁.raw + g₂.raw⟩⟩

/-- Negation on `UniversalGroup M`, sending `-s + r` to `-r + s`. -/
noncomputable instance instNeg : Neg (UniversalGroup M) where
  neg g :=
    AddOreLocalization.liftExpand (fun r s ↦ diff s.val r)
      (fun r t s _ ↦ diff_expand_left s.val r t) g.raw

/-- Subtraction on `UniversalGroup M`. -/
noncomputable instance instSub : Sub (UniversalGroup M) := ⟨fun g₁ g₂ ↦ g₁ + -g₂⟩

/-- Underlying Ore fraction of `0 : UniversalGroup M`. -/
@[simp, grind =] lemma raw_zero : (0 : UniversalGroup M).raw = 0 := rfl

/-- Underlying Ore fraction of a sum `g₁ + g₂` in `UniversalGroup M`. -/
@[simp, grind =] lemma raw_add (g₁ g₂ : UniversalGroup M) : (g₁ + g₂).raw = g₁.raw + g₂.raw := rfl

/-- Negation swaps the components of a formal difference: `-(diff r s) = diff s r`. -/
@[simp, grind =]
lemma neg_diff (r s : GoodSeq M) : -(diff r s) = diff s r := rfl

/-- The diagonal formal difference `diff r r` vanishes. -/
@[simp]
lemma diff_self (r : GoodSeq M) : diff r r = 0 :=
  ext (AddOreLocalization.sub_eq_zero' (S := (⊤ : AddSubmonoid (GoodSeq M))) trivial)

/-- The formal difference `diff 0 0` equals `0`. -/
lemma diff_zero_zero : diff (0 : GoodSeq M) 0 = 0 := diff_self 0

/-- Adding a positive-cone element `diff d 0` on the right adds `d` to the numerator. -/
lemma add_diff_zero (r s d : GoodSeq M) :
    diff r s + diff d 0 = diff (r + d) s :=
  ext (AddOreLocalization.add_sub_zero (S := (⊤ : AddSubmonoid (GoodSeq M)))
    (p := r) (r := d) (s := ⟨s, trivial⟩))

/-- Additive group structure on `UniversalGroup M`. -/
noncomputable instance instAddGroup : AddGroup (UniversalGroup M) where
  add := (· + ·)
  zero := 0
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := rfl
  add_assoc g₁ g₂ g₃ := ext (add_assoc g₁.raw g₂.raw g₃.raw)
  zero_add g := ext (zero_add g.raw)
  add_zero g := ext (add_zero g.raw)
  neg_add_cancel g := by
    induction g with | h r s =>
    exact ext (AddOreLocalization.add_neg (S := (⊤ : AddSubmonoid (GoodSeq M)))
      ⟨s, trivial⟩ ⟨r, trivial⟩)
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl

end UniversalGroup

end PseudoMVAlgebra

end UniversalGroupAddGroup

section UniversalGroupLattice

namespace PseudoMVAlgebra

namespace UniversalGroup

variable {M : Type*} [PseudoMVAlgebra M]

private lemma common_align {r₁ s₁ r₂ s₂ u v : GoodSeq M} (huv : u + s₁ = v + s₂) :
    (GoodSeq.subR (s₁ ⊔ s₂) s₁ + r₁ ≤ GoodSeq.subR (s₁ ⊔ s₂) s₂ + r₂ ↔ u + r₁ ≤ v + r₂) ∧
    diff ((GoodSeq.subR (s₁ ⊔ s₂) s₁ + r₁) ⊔ (GoodSeq.subR (s₁ ⊔ s₂) s₂ + r₂)) (s₁ ⊔ s₂) =
      diff ((u + r₁) ⊔ (v + r₂)) (u + s₁) ∧
    diff ((GoodSeq.subR (s₁ ⊔ s₂) s₁ + r₁) ⊓ (GoodSeq.subR (s₁ ⊔ s₂) s₂ + r₂)) (s₁ ⊔ s₂) =
      diff ((u + r₁) ⊓ (v + r₂)) (u + s₁) := by
  set u₀ := GoodSeq.subR (s₁ ⊔ s₂) s₁
  set v₀ := GoodSeq.subR (s₁ ⊔ s₂) s₂
  have hs₀ : u₀ + s₁ = s₁ ⊔ s₂ := GoodSeq.subR_add_of_le le_sup_left
  have ht₀ : v₀ + s₂ = s₁ ⊔ s₂ := GoodSeq.subR_add_of_le le_sup_right
  set w₁ := s₁ ⊔ s₂
  set w₂ := u + s₁
  set a := GoodSeq.subR (w₁ ⊔ w₂) w₁
  set b := GoodSeq.subR (w₁ ⊔ w₂) w₂
  have hab : a + w₁ = b + w₂ :=
    (GoodSeq.subR_add_of_le le_sup_left).trans (GoodSeq.subR_add_of_le le_sup_right).symm
  have hau : a + u₀ = b + u :=
    add_right_cancel (b := s₁) (by rw [add_assoc, hs₀, add_assoc]; exact hab)
  have hav : a + v₀ = b + v :=
    add_right_cancel (b := s₂) (by rw [add_assoc, ht₀, add_assoc, ← huv]; exact hab)
  have h1 : a + (u₀ + r₁) = b + (u + r₁) := by rw [← add_assoc, hau, add_assoc]
  have h2 : a + (v₀ + r₂) = b + (v + r₂) := by rw [← add_assoc, hav, add_assoc]
  refine ⟨?_, ?_, ?_⟩
  · rw [← GoodSeq.add_le_add_iff_left a, h1, h2, GoodSeq.add_le_add_iff_left b]
  · calc diff ((u₀ + r₁) ⊔ (v₀ + r₂)) w₁
        = diff (a + ((u₀ + r₁) ⊔ (v₀ + r₂))) (a + w₁) := diff_expand_left _ _ a
      _ = diff ((b + (u + r₁)) ⊔ (b + (v + r₂))) (b + w₂) := by
          rw [GoodSeq.add_sup, h1, h2, hab]
      _ = diff (b + ((u + r₁) ⊔ (v + r₂))) (b + w₂) := by rw [GoodSeq.add_sup]
      _ = diff ((u + r₁) ⊔ (v + r₂)) w₂ := (diff_expand_left _ _ b).symm
  · calc diff ((u₀ + r₁) ⊓ (v₀ + r₂)) w₁
        = diff (a + ((u₀ + r₁) ⊓ (v₀ + r₂))) (a + w₁) := diff_expand_left _ _ a
      _ = diff ((b + (u + r₁)) ⊓ (b + (v + r₂))) (b + w₂) := by
          rw [GoodSeq.add_inf, h1, h2, hab]
      _ = diff (b + ((u + r₁) ⊓ (v + r₂))) (b + w₂) := by rw [GoodSeq.add_inf]
      _ = diff ((u + r₁) ⊓ (v + r₂)) w₂ := (diff_expand_left _ _ b).symm

private lemma exists_common_denom₂ (g₁ g₂ : UniversalGroup M) :
    ∃ s a₁ a₂ : GoodSeq M, g₁ = diff a₁ s ∧ g₂ = diff a₂ s := by
  induction g₁ with | h r₁ s₁ =>
  induction g₂ with | h r₂ s₂ =>
  refine ⟨s₁ ⊔ s₂, GoodSeq.subR (s₁ ⊔ s₂) s₁ + r₁, GoodSeq.subR (s₁ ⊔ s₂) s₂ + r₂, ?_, ?_⟩
  · have h := diff_expand_left r₁ s₁ (GoodSeq.subR (s₁ ⊔ s₂) s₁)
    rwa [GoodSeq.subR_add_of_le le_sup_left] at h
  · have h := diff_expand_left r₂ s₂ (GoodSeq.subR (s₁ ⊔ s₂) s₂)
    rwa [GoodSeq.subR_add_of_le le_sup_right] at h

private lemma exists_common_denom₃ (g₁ g₂ g₃ : UniversalGroup M) :
    ∃ s a₁ a₂ a₃ : GoodSeq M, g₁ = diff a₁ s ∧ g₂ = diff a₂ s ∧ g₃ = diff a₃ s := by
  induction g₁ with | h r₁ s₁ =>
  induction g₂ with | h r₂ s₂ =>
  induction g₃ with | h r₃ s₃ =>
  set w := s₁ ⊔ s₂ ⊔ s₃
  refine ⟨w, GoodSeq.subR w s₁ + r₁, GoodSeq.subR w s₂ + r₂, GoodSeq.subR w s₃ + r₃, ?_, ?_, ?_⟩
  · have h := diff_expand_left r₁ s₁ (GoodSeq.subR w s₁)
    rwa [GoodSeq.subR_add_of_le (le_sup_left.trans le_sup_left)] at h
  · have h := diff_expand_left r₂ s₂ (GoodSeq.subR w s₂)
    rwa [GoodSeq.subR_add_of_le (le_sup_right.trans le_sup_left)] at h
  · have h := diff_expand_left r₃ s₃ (GoodSeq.subR w s₃)
    rwa [GoodSeq.subR_add_of_le le_sup_right] at h

private lemma lift_expand_align (r₁ t₁ s₁ r₂ t₂ s₂ : GoodSeq M) :
    (GoodSeq.subR (s₁ ⊔ s₂) s₁ + r₁ ≤ GoodSeq.subR (s₁ ⊔ s₂) s₂ + r₂ ↔
      GoodSeq.subR ((t₁ + s₁) ⊔ (t₂ + s₂)) (t₁ + s₁) + (t₁ + r₁) ≤
        GoodSeq.subR ((t₁ + s₁) ⊔ (t₂ + s₂)) (t₂ + s₂) + (t₂ + r₂)) ∧
    diff ((GoodSeq.subR (s₁ ⊔ s₂) s₁ + r₁) ⊔ (GoodSeq.subR (s₁ ⊔ s₂) s₂ + r₂)) (s₁ ⊔ s₂) =
      diff ((GoodSeq.subR ((t₁ + s₁) ⊔ (t₂ + s₂)) (t₁ + s₁) + (t₁ + r₁)) ⊔
        (GoodSeq.subR ((t₁ + s₁) ⊔ (t₂ + s₂)) (t₂ + s₂) + (t₂ + r₂)))
        ((t₁ + s₁) ⊔ (t₂ + s₂)) ∧
    diff ((GoodSeq.subR (s₁ ⊔ s₂) s₁ + r₁) ⊓ (GoodSeq.subR (s₁ ⊔ s₂) s₂ + r₂)) (s₁ ⊔ s₂) =
      diff ((GoodSeq.subR ((t₁ + s₁) ⊔ (t₂ + s₂)) (t₁ + s₁) + (t₁ + r₁)) ⊓
        (GoodSeq.subR ((t₁ + s₁) ⊔ (t₂ + s₂)) (t₂ + s₂) + (t₂ + r₂)))
        ((t₁ + s₁) ⊔ (t₂ + s₂)) := by
  set w := (t₁ + s₁) ⊔ (t₂ + s₂)
  set p := GoodSeq.subR w (t₁ + s₁)
  set q := GoodSeq.subR w (t₂ + s₂)
  have hw : p + (t₁ + s₁) = q + (t₂ + s₂) :=
    (GoodSeq.subR_add_of_le le_sup_left).trans (GoodSeq.subR_add_of_le le_sup_right).symm
  have hpq : (p + t₁) + s₁ = (q + t₂) + s₂ := by rwa [add_assoc, add_assoc]
  obtain ⟨hL1, hL2, hL3⟩ := common_align (r₁ := r₁) (r₂ := r₂) hpq
  obtain ⟨hR1, hR2, hR3⟩ := common_align (r₁ := t₁ + r₁) (r₂ := t₂ + r₂) hw
  exact ⟨by rw [hL1, hR1, add_assoc, add_assoc],
    by rw [hL2, hR2, add_assoc, add_assoc, add_assoc],
    by rw [hL3, hR3, add_assoc, add_assoc, add_assoc]⟩

private lemma lift_le_eq (r₁ t₁ : GoodSeq M) (s₁ : ↥(⊤ : AddSubmonoid (GoodSeq M)))
    (_ : t₁ + s₁.val ∈ (⊤ : AddSubmonoid (GoodSeq M)))
    (r₂ t₂ : GoodSeq M) (s₂ : ↥(⊤ : AddSubmonoid (GoodSeq M)))
    (_ : t₂ + s₂.val ∈ (⊤ : AddSubmonoid (GoodSeq M))) :
    (GoodSeq.subR (s₁.val ⊔ s₂.val) s₁.val + r₁ ≤ GoodSeq.subR (s₁.val ⊔ s₂.val) s₂.val + r₂) =
      (GoodSeq.subR ((t₁ + s₁.val) ⊔ (t₂ + s₂.val)) (t₁ + s₁.val) + (t₁ +ᵥ r₁) ≤
        GoodSeq.subR ((t₁ + s₁.val) ⊔ (t₂ + s₂.val)) (t₂ + s₂.val) + (t₂ +ᵥ r₂)) :=
  propext (by simpa only [vadd_eq_add] using (lift_expand_align r₁ t₁ s₁.val r₂ t₂ s₂.val).1)

private lemma lift_sup_eq (r₁ t₁ : GoodSeq M) (s₁ : ↥(⊤ : AddSubmonoid (GoodSeq M)))
    (_ : t₁ + s₁.val ∈ (⊤ : AddSubmonoid (GoodSeq M)))
    (r₂ t₂ : GoodSeq M) (s₂ : ↥(⊤ : AddSubmonoid (GoodSeq M)))
    (_ : t₂ + s₂.val ∈ (⊤ : AddSubmonoid (GoodSeq M))) :
    diff ((GoodSeq.subR (s₁.val ⊔ s₂.val) s₁.val +
        r₁) ⊔ (GoodSeq.subR (s₁.val ⊔ s₂.val) s₂.val + r₂))
        (s₁.val ⊔ s₂.val) =
      diff ((GoodSeq.subR ((t₁ + s₁.val) ⊔ (t₂ + s₂.val)) (t₁ + s₁.val) + (t₁ +ᵥ r₁)) ⊔
        (GoodSeq.subR ((t₁ + s₁.val) ⊔ (t₂ + s₂.val)) (t₂ + s₂.val) + (t₂ +ᵥ r₂)))
        ((t₁ + s₁.val) ⊔ (t₂ + s₂.val)) := by
  simpa only [vadd_eq_add] using (lift_expand_align r₁ t₁ s₁.val r₂ t₂ s₂.val).2.1

private lemma lift_inf_eq (r₁ t₁ : GoodSeq M) (s₁ : ↥(⊤ : AddSubmonoid (GoodSeq M)))
    (_ : t₁ + s₁.val ∈ (⊤ : AddSubmonoid (GoodSeq M)))
    (r₂ t₂ : GoodSeq M) (s₂ : ↥(⊤ : AddSubmonoid (GoodSeq M)))
    (_ : t₂ + s₂.val ∈ (⊤ : AddSubmonoid (GoodSeq M))) :
    diff ((GoodSeq.subR (s₁.val ⊔ s₂.val) s₁.val +
        r₁) ⊓ (GoodSeq.subR (s₁.val ⊔ s₂.val) s₂.val + r₂))
        (s₁.val ⊔ s₂.val) =
      diff ((GoodSeq.subR ((t₁ + s₁.val) ⊔ (t₂ + s₂.val)) (t₁ + s₁.val) + (t₁ +ᵥ r₁)) ⊓
        (GoodSeq.subR ((t₁ + s₁.val) ⊔ (t₂ + s₂.val)) (t₂ + s₂.val) + (t₂ +ᵥ r₂)))
        ((t₁ + s₁.val) ⊔ (t₂ + s₂.val)) := by
  simpa only [vadd_eq_add] using (lift_expand_align r₁ t₁ s₁.val r₂ t₂ s₂.val).2.2

/-- Induced `LE` instance on `UniversalGroup M`. -/
noncomputable instance instLE : LE (UniversalGroup M) where
  le g₁ g₂ :=
    AddOreLocalization.lift₂Expand
      (fun r₁ s₁ r₂ s₂ ↦
        GoodSeq.subR (s₁.val ⊔ s₂.val) s₁.val + r₁ ≤ GoodSeq.subR (s₁.val ⊔ s₂.val) s₂.val + r₂)
      (by exact lift_le_eq) g₁.raw g₂.raw

/-- Induced `Max` instance on `UniversalGroup M`. -/
noncomputable instance instMax : Max (UniversalGroup M) where
  max g₁ g₂ :=
    AddOreLocalization.lift₂Expand
      (fun r₁ s₁ r₂ s₂ ↦
        diff ((GoodSeq.subR (s₁.val ⊔ s₂.val) s₁.val +
            r₁) ⊔ (GoodSeq.subR (s₁.val ⊔ s₂.val) s₂.val + r₂))
          (s₁.val ⊔ s₂.val))
      (by exact lift_sup_eq) g₁.raw g₂.raw

/-- Induced `Min` instance on `UniversalGroup M`. -/
noncomputable instance instMin : Min (UniversalGroup M) where
  min g₁ g₂ :=
    AddOreLocalization.lift₂Expand
      (fun r₁ s₁ r₂ s₂ ↦
        diff ((GoodSeq.subR (s₁.val ⊔ s₂.val) s₁.val +
            r₁) ⊓ (GoodSeq.subR (s₁.val ⊔ s₂.val) s₂.val + r₂))
          (s₁.val ⊔ s₂.val))
      (by exact lift_inf_eq) g₁.raw g₂.raw

/-- Order criterion for formal differences after aligning denominators to `s₁ ⊔ s₂`. -/
lemma diff_le_diff_iff {r₁ s₁ r₂ s₂ : GoodSeq M} :
    diff r₁ s₁ ≤ diff r₂ s₂ ↔
      GoodSeq.subR (s₁ ⊔ s₂) s₁ + r₁ ≤ GoodSeq.subR (s₁ ⊔ s₂) s₂ + r₂ := Iff.rfl

/-- Join formula for formal differences after aligning denominators to `s₁ ⊔ s₂`. -/
lemma diff_sup_diff (r₁ s₁ r₂ s₂ : GoodSeq M) :
    diff r₁ s₁ ⊔ diff r₂ s₂ =
      diff ((GoodSeq.subR (s₁ ⊔ s₂) s₁ + r₁) ⊔ (GoodSeq.subR (s₁ ⊔ s₂) s₂ + r₂))
        (s₁ ⊔ s₂) := rfl

/-- Meet formula for formal differences after aligning denominators to `s₁ ⊔ s₂`. -/
lemma diff_inf_diff (r₁ s₁ r₂ s₂ : GoodSeq M) :
    diff r₁ s₁ ⊓ diff r₂ s₂ =
      diff ((GoodSeq.subR (s₁ ⊔ s₂) s₁ + r₁) ⊓ (GoodSeq.subR (s₁ ⊔ s₂) s₂ + r₂))
        (s₁ ⊔ s₂) := rfl

/-- Order comparison for formal differences sharing a common denominator `s`. -/
@[simp]
lemma diff_le_diff_same {r₁ r₂ : GoodSeq M} (s : GoodSeq M) :
    diff r₁ s ≤ diff r₂ s ↔ r₁ ≤ r₂ := by
  rw [diff_le_diff_iff, sup_idem]
  have h0 : GoodSeq.subR s s = 0 := by simpa using GoodSeq.subR_add_self 0 s
  rw [h0, zero_add, zero_add]

/-- Binary join of formal differences sharing a common denominator `s`. -/
@[simp]
lemma diff_sup_diff_same (r₁ r₂ s : GoodSeq M) :
    diff r₁ s ⊔ diff r₂ s = diff (r₁ ⊔ r₂) s := by
  rw [diff_sup_diff, sup_idem]
  have h0 : GoodSeq.subR s s = 0 := by simpa using GoodSeq.subR_add_self 0 s
  rw [h0, zero_add, zero_add]

/-- Binary meet of formal differences sharing a common denominator `s`. -/
@[simp]
lemma diff_inf_diff_same (r₁ r₂ s : GoodSeq M) :
    diff r₁ s ⊓ diff r₂ s = diff (r₁ ⊓ r₂) s := by
  rw [diff_inf_diff, sup_idem]
  have h0 : GoodSeq.subR s s = 0 := by simpa using GoodSeq.subR_add_self 0 s
  rw [h0, zero_add, zero_add]

/-- Induced lattice structure on `UniversalGroup M`. -/
noncomputable instance instLattice : Lattice (UniversalGroup M) where
  le := (· ≤ ·)
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_refl g := by
    induction g with | h r s => exact (diff_le_diff_same s).mpr le_rfl
  le_trans g₁ g₂ g₃ h12 h23 := by
    obtain ⟨s, a₁, a₂, a₃, rfl, rfl, rfl⟩ := exists_common_denom₃ g₁ g₂ g₃
    rw [diff_le_diff_same] at h12 h23 ⊢
    exact h12.trans h23
  le_antisymm g₁ g₂ h12 h21 := by
    obtain ⟨s, a₁, a₂, rfl, rfl⟩ := exists_common_denom₂ g₁ g₂
    rw [diff_le_diff_same] at h12 h21
    rw [le_antisymm h12 h21]
  le_sup_left g₁ g₂ := by
    obtain ⟨s, a₁, a₂, rfl, rfl⟩ := exists_common_denom₂ g₁ g₂
    rw [diff_sup_diff_same, diff_le_diff_same]
    exact le_sup_left
  le_sup_right g₁ g₂ := by
    obtain ⟨s, a₁, a₂, rfl, rfl⟩ := exists_common_denom₂ g₁ g₂
    rw [diff_sup_diff_same, diff_le_diff_same]
    exact le_sup_right
  sup_le g₁ g₂ g₃ h13 h23 := by
    obtain ⟨s, a₁, a₂, a₃, rfl, rfl, rfl⟩ := exists_common_denom₃ g₁ g₂ g₃
    rw [diff_sup_diff_same, diff_le_diff_same]
    exact sup_le ((diff_le_diff_same s).mp h13) ((diff_le_diff_same s).mp h23)
  inf_le_left g₁ g₂ := by
    obtain ⟨s, a₁, a₂, rfl, rfl⟩ := exists_common_denom₂ g₁ g₂
    rw [diff_inf_diff_same, diff_le_diff_same]
    exact inf_le_left
  inf_le_right g₁ g₂ := by
    obtain ⟨s, a₁, a₂, rfl, rfl⟩ := exists_common_denom₂ g₁ g₂
    rw [diff_inf_diff_same, diff_le_diff_same]
    exact inf_le_right
  le_inf g₃ g₁ g₂ h31 h32 := by
    obtain ⟨s, a₁, a₂, a₃, rfl, rfl, rfl⟩ := exists_common_denom₃ g₁ g₂ g₃
    rw [diff_inf_diff_same, diff_le_diff_same]
    exact le_inf ((diff_le_diff_same s).mp h31) ((diff_le_diff_same s).mp h32)

end UniversalGroup

end PseudoMVAlgebra

end UniversalGroupLattice

section UniversalGroupOrdered

namespace PseudoMVAlgebra

namespace UniversalGroup

variable {M : Type*} [PseudoMVAlgebra M]

/-- Order characterization in `UniversalGroup M`: `g₁ ≤ g₂` iff `g₂ = g₁ + diff d 0` for some
good sequence `d`. -/
lemma le_iff_exists_diff_zero {g₁ g₂ : UniversalGroup M} :
    g₁ ≤ g₂ ↔ ∃ d : GoodSeq M, g₂ = g₁ + diff d 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · induction g₁ with | h r₁ s₁ =>
    induction g₂ with | h r₂ s₂ =>
    set w := s₁ ⊔ s₂
    have he₁ : diff r₁ s₁ = diff (GoodSeq.subR w s₁ + r₁) w := by
      have h' := diff_expand_left r₁ s₁ (GoodSeq.subR w s₁)
      rwa [GoodSeq.subR_add_of_le le_sup_left] at h'
    have he₂ : diff r₂ s₂ = diff (GoodSeq.subR w s₂ + r₂) w := by
      have h' := diff_expand_left r₂ s₂ (GoodSeq.subR w s₂)
      rwa [GoodSeq.subR_add_of_le le_sup_right] at h'
    rw [he₁, he₂] at h ⊢
    obtain ⟨d, hd⟩ := (GoodSeq.le_iff_exists_add_right _ _).mp ((diff_le_diff_same w).mp h)
    exact ⟨d, by rw [← hd, add_diff_zero]⟩
  · rintro ⟨d, rfl⟩
    induction g₁ with | h r s =>
    rw [add_diff_zero, diff_le_diff_same]
    exact GoodSeq.le_add_right_goodSeq r d

/-- Left translation monotonicity on `UniversalGroup M`. -/
noncomputable instance instAddLeftMono : AddLeftMono (UniversalGroup M) where
  elim c g₁ g₂ h := by
    obtain ⟨d, rfl⟩ := le_iff_exists_diff_zero.mp h
    exact le_iff_exists_diff_zero.mpr ⟨d, (add_assoc c g₁ (diff d 0)).symm⟩

private lemma conj_diff_zero_exists (g : UniversalGroup M) (d : GoodSeq M) :
    ∃ e : GoodSeq M, g + diff d 0 - g = diff e 0 := by
  induction g with | h r s =>
  have hre : ∃ e₁ : GoodSeq M, diff r 0 + diff d 0 - diff r 0 = diff e₁ 0 := by
    obtain ⟨e₁, he₁⟩ := (GoodSeq.le_iff_exists_add_left r (r + d)).mp
      (GoodSeq.le_add_right_goodSeq r d)
    refine ⟨e₁, ?_⟩
    rw [add_diff_zero, sub_eq_add_neg, neg_diff, ← he₁]
    have hchar := AddOreLocalization.oreSub_add_char (S := (⊤ : AddSubmonoid (GoodSeq M)))
      (e₁ + r) 0 ⟨0, trivial⟩ ⟨r, trivial⟩ e₁ ⟨0, trivial⟩
      (zero_add (e₁ + r))
    have h00 : (⟨0, trivial⟩ + ⟨0, trivial⟩ : ↥(⊤ : AddSubmonoid (GoodSeq M))) = ⟨0, trivial⟩ :=
      Subtype.ext (zero_add 0)
    rw [add_zero, h00] at hchar
    exact ext hchar
  obtain ⟨e₁, he₁⟩ := hre
  have hdecomp : diff r s = diff 0 s + diff r 0 := by
    symm
    exact (add_diff_zero 0 s r).trans (by rw [zero_add])
  have hs_conj : diff 0 s + diff e₁ 0 - diff 0 s = diff (GoodSeq.subL (e₁ + s) s) 0 := by
    set e₂ := GoodSeq.subL (e₁ + s) s
    have he₂ : s + e₂ = e₁ + s := GoodSeq.add_subL_of_le (GoodSeq.le_add_left_goodSeq e₁ s)
    rw [add_diff_zero, zero_add, sub_eq_add_neg, neg_diff, add_diff_zero, ← he₂]
    calc diff (s + e₂) s = diff (s + e₂) (s + 0) := by rw [add_zero]
      _ = diff e₂ 0 := (diff_expand_left e₂ 0 s).symm
  refine ⟨GoodSeq.subL (e₁ + s) s, ?_⟩
  calc diff r s + diff d 0 - diff r s
      = diff 0 s + (diff r 0 + diff d 0 - diff r 0) - diff 0 s := by
        rw [hdecomp]; simp [sub_eq_add_neg, add_assoc]
    _ = diff 0 s + diff e₁ 0 - diff 0 s := by rw [he₁]
    _ = diff (GoodSeq.subL (e₁ + s) s) 0 := hs_conj

/-- Right translation monotonicity on `UniversalGroup M`. -/
noncomputable instance instAddRightMono : AddRightMono (UniversalGroup M) where
  elim c g₁ g₂ h := by
    obtain ⟨d, rfl⟩ := le_iff_exists_diff_zero.mp h
    obtain ⟨e, he⟩ := conj_diff_zero_exists (-c) d
    refine le_iff_exists_diff_zero.mpr ⟨e, ?_⟩
    calc g₁ + diff d 0 + c
        = (g₁ + c) + (-c + diff d 0 - -c) := by simp [sub_eq_add_neg, add_assoc]
      _ = (g₁ + c) + diff e 0 := by rw [he]

end UniversalGroup

end PseudoMVAlgebra

end UniversalGroupOrdered

section UniversalUnitAndRepresentation

namespace PseudoMVAlgebra

namespace UniversalGroup

variable {M : Type*} [PseudoMVAlgebra M]

/-- Canonical positive-cone additive monoid embedding `GoodSeq M →+ UniversalGroup M`
(`a ↦ diff a 0`). -/
noncomputable def ofGoodSeq : GoodSeq M →+ UniversalGroup M where
  toFun a := diff a 0
  map_zero' := diff_zero_zero
  map_add' a b := (add_diff_zero a 0 b).symm

/-- Evaluation of `ofGoodSeq` at a good sequence `a`. -/
@[grind =]
lemma ofGoodSeq_apply (a : GoodSeq M) : ofGoodSeq a = diff a 0 := rfl

/-- Definitional coercion of `ofGoodSeq` to `fun a ↦ diff a 0`. -/
lemma ofGoodSeq_def : ⇑(ofGoodSeq : GoodSeq M →+ UniversalGroup M) = fun a ↦ diff a 0 := rfl

/-- Expression of a formal difference as `-ofGoodSeq s + ofGoodSeq r`. -/
lemma diff_eq_neg_ofGoodSeq_add (r s : GoodSeq M) :
    diff r s = -ofGoodSeq s + ofGoodSeq r := by
  symm
  rw [ofGoodSeq_apply, ofGoodSeq_apply, neg_diff]
  exact (add_diff_zero 0 s r).trans (by rw [zero_add])

/-- `ofGoodSeq` is an order embedding: `ofGoodSeq a ≤ ofGoodSeq b ↔ a ≤ b`. -/
@[simp]
lemma ofGoodSeq_le_ofGoodSeq {a b : GoodSeq M} :
    ofGoodSeq a ≤ ofGoodSeq b ↔ a ≤ b :=
  diff_le_diff_same 0

/-- The positive-cone embedding `ofGoodSeq : GoodSeq M →+ UniversalGroup M` is injective. -/
theorem ofGoodSeq_injective : Function.Injective (ofGoodSeq : GoodSeq M →+ UniversalGroup M) :=
  fun _ _ h ↦ le_antisymm (ofGoodSeq_le_ofGoodSeq.mp h.le) (ofGoodSeq_le_ofGoodSeq.mp h.ge)

/-- Every image `ofGoodSeq a` lies in the positive cone (`0 ≤ ofGoodSeq a`). -/
lemma ofGoodSeq_nonneg (a : GoodSeq M) : 0 ≤ ofGoodSeq a := by
  rw [← map_zero ofGoodSeq, ofGoodSeq_le_ofGoodSeq]
  exact a.nonneg

/-- `ofGoodSeq` preserves binary joins. -/
@[simp]
lemma ofGoodSeq_sup (a b : GoodSeq M) :
    ofGoodSeq (a ⊔ b) = ofGoodSeq a ⊔ ofGoodSeq b :=
  (diff_sup_diff_same a b 0).symm

/-- `ofGoodSeq` preserves binary meets. -/
@[simp]
lemma ofGoodSeq_inf (a b : GoodSeq M) :
    ofGoodSeq (a ⊓ b) = ofGoodSeq a ⊓ ofGoodSeq b :=
  (diff_inf_diff_same a b 0).symm

/-- An element of `UniversalGroup M` is nonnegative if and only if it belongs to the image of
`ofGoodSeq`. -/
theorem nonneg_iff_exists_ofGoodSeq {g : UniversalGroup M} :
    0 ≤ g ↔ ∃ a : GoodSeq M, ofGoodSeq a = g := by
  simp only [le_iff_exists_diff_zero, zero_add, ofGoodSeq_apply, eq_comm]

end UniversalGroup

/-- Distinguished strong order unit `u_M = ofGoodSeq (GoodSeq.single 1)` of
`UniversalGroup M`. -/
noncomputable def universalUnit (M : Type*) [PseudoMVAlgebra M] : UniversalGroup M :=
  UniversalGroup.ofGoodSeq (GoodSeq.single (1 : M))

/-- Definitional unfolding of `universalUnit M`. -/
lemma universalUnit_def (M : Type*) [PseudoMVAlgebra M] :
    universalUnit M = UniversalGroup.ofGoodSeq (GoodSeq.single (1 : M)) := rfl

/-- `universalUnit M` is nonnegative in `UniversalGroup M`. -/
theorem universalUnit_nonneg (M : Type*) [PseudoMVAlgebra M] :
    0 ≤ universalUnit M :=
  UniversalGroup.ofGoodSeq_nonneg (GoodSeq.single (1 : M))

/-- `Fact (0 ≤ universalUnit M)` instance equipping
`UnitIntervalPseudoMV (UniversalGroup M) (universalUnit M)` with its `PseudoMVAlgebra`
structure. -/
instance instFactUniversalUnitNonneg (M : Type*) [PseudoMVAlgebra M] :
    Fact (0 ≤ universalUnit M) :=
  ⟨universalUnit_nonneg M⟩

/-- `universalUnit M` is a strong order unit of `UniversalGroup M`. -/
theorem isStrongOrderUnit_universalUnit (M : Type*) [PseudoMVAlgebra M] :
    Order.IsStrongOrderUnit (universalUnit M) := by
  rw [Order.isStrongOrderUnit_iff_nonneg]
  refine ⟨universalUnit_nonneg M, fun g hg ↦ ?_⟩
  obtain ⟨a, rfl⟩ := UniversalGroup.nonneg_iff_exists_ofGoodSeq.mp hg
  obtain ⟨n, hn⟩ := GoodSeq.exists_le_nsmul_single_one a
  refine ⟨n, ?_⟩
  rw [universalUnit_def, ← map_nsmul, UniversalGroup.ofGoodSeq_le_ofGoodSeq]
  exact hn

private lemma single_add_inf_single_one {M : Type*} [PseudoMVAlgebra M] (x y : M) :
    (GoodSeq.single x + GoodSeq.single y) ⊓ GoodSeq.single 1 = GoodSeq.single (x + y) := by
  rw [GoodSeq.single_add_single]
  ext i
  cases i with
  | zero =>
    rw [GoodSeq.inf_apply, GoodSeq.cons_apply, GoodSeq.carrySeq_zero, GoodSeq.single_zero,
      GoodSeq.single_zero, GoodSeq.single_zero,
      (isGoodPair_iff_add_eq_left _ _).mp (isGoodPair_add_pCarry x y),
      inf_eq_left.mpr (le_one _)]
  | succ k =>
    rw [GoodSeq.inf_apply, GoodSeq.single_succ, GoodSeq.single_succ,
      inf_eq_right.mpr (zero_le _)]

/-- **Dvurečenskij's Representation Theorem**: every Georgescu–Iorgulescu pseudo MV-algebra `M`
is canonically isomorphic to the unit-interval pseudo MV-algebra
`UnitIntervalPseudoMV (UniversalGroup M) (universalUnit M)` via `x ↦ ofGoodSeq (single x)`. -/
noncomputable def universalUnitIntervalEquiv (M : Type*) [PseudoMVAlgebra M] :
    PseudoMVEquiv M (UnitIntervalPseudoMV (UniversalGroup M) (universalUnit M)) where
  toFun x :=
    ⟨UniversalGroup.ofGoodSeq (GoodSeq.single x),
     UniversalGroup.ofGoodSeq_nonneg (GoodSeq.single x),
     by rw [universalUnit_def, UniversalGroup.ofGoodSeq_le_ofGoodSeq, GoodSeq.single_le_single];
        exact le_one x⟩
  invFun y :=
    (Classical.choose (UniversalGroup.nonneg_iff_exists_ofGoodSeq.mp y.val_nonneg)) 0
  left_inv x := by
    dsimp only
    have hspec := Classical.choose_spec
      (UniversalGroup.nonneg_iff_exists_ofGoodSeq.mp
        (UniversalGroup.ofGoodSeq_nonneg (GoodSeq.single x)))
    have heq := UniversalGroup.ofGoodSeq_injective hspec
    rw [heq, GoodSeq.single_zero]
  right_inv y := by
    apply UnitIntervalPseudoMV.ext
    dsimp only
    set a := Classical.choose (UniversalGroup.nonneg_iff_exists_ofGoodSeq.mp y.val_nonneg)
    have ha : UniversalGroup.ofGoodSeq a = y.val :=
      Classical.choose_spec (UniversalGroup.nonneg_iff_exists_ofGoodSeq.mp y.val_nonneg)
    have hle : a ≤ GoodSeq.single 1 := by
      rw [← UniversalGroup.ofGoodSeq_le_ofGoodSeq, ha, ← universalUnit_def]
      exact y.val_le_unit
    rw [← GoodSeq.le_single_one_iff.mp hle, ha]
  map_add' x y := by
    apply UnitIntervalPseudoMV.ext
    dsimp only [UnitIntervalPseudoMV.val_add]
    rw [← map_add UniversalGroup.ofGoodSeq, universalUnit_def, ← UniversalGroup.ofGoodSeq_inf,
      single_add_inf_single_one]
  map_pNegL' x := by
    apply UnitIntervalPseudoMV.ext
    dsimp only [UnitIntervalPseudoMV.val_pNegL]
    rw [eq_sub_iff_add_eq, ← map_add UniversalGroup.ofGoodSeq,
      GoodSeq.single_add_single_of_isPartialAddDefined (isPartialAddDefined_pNegL_left x),
      pNegL_add_self, universalUnit_def]
  map_pNegR' x := by
    apply UnitIntervalPseudoMV.ext
    dsimp only [UnitIntervalPseudoMV.val_pNegR]
    rw [eq_neg_add_iff_add_eq, ← map_add UniversalGroup.ofGoodSeq,
      GoodSeq.single_add_single_of_isPartialAddDefined (isPartialAddDefined_pNegR_right x),
      add_pNegR_self, universalUnit_def]

/-- Underlying group element of `universalUnitIntervalEquiv M x`. -/
@[simp, grind =]
lemma val_universalUnitIntervalEquiv_apply {M : Type*} [PseudoMVAlgebra M] (x : M) :
    (universalUnitIntervalEquiv M x).val = UniversalGroup.ofGoodSeq (GoodSeq.single x) := rfl

/-- Definitional formula for `universalUnitIntervalEquiv M x`. -/
lemma universalUnitIntervalEquiv_def {M : Type*} [PseudoMVAlgebra M] (x : M) :
    universalUnitIntervalEquiv M x =
      ⟨UniversalGroup.ofGoodSeq (GoodSeq.single x),
       (universalUnitIntervalEquiv M x).val_nonneg,
       (universalUnitIntervalEquiv M x).val_le_unit⟩ := rfl

/-- Inverse evaluation of `universalUnitIntervalEquiv M` on `ofGoodSeq (GoodSeq.single x)`. -/
@[simp, grind =]
lemma universalUnitIntervalEquiv_symm_ofGoodSeq_single {M : Type*} [PseudoMVAlgebra M]
    (x : M) (h0 : 0 ≤ UniversalGroup.ofGoodSeq (GoodSeq.single x))
    (h1 : UniversalGroup.ofGoodSeq (GoodSeq.single x) ≤ universalUnit M) :
    (universalUnitIntervalEquiv M).symm ⟨UniversalGroup.ofGoodSeq (GoodSeq.single x), h0, h1⟩ =
      x :=
  (universalUnitIntervalEquiv M).symm_apply_apply x

/-- Partial addition `IsPartialAddDefined x y` in `M` corresponds to the group sum in
`UniversalGroup M` being bounded above by `universalUnit M`. -/
theorem isPartialAddDefined_iff_universalUnitIntervalEquiv {M : Type*} [PseudoMVAlgebra M]
    (x y : M) :
    IsPartialAddDefined x y ↔
      (universalUnitIntervalEquiv M x).val + (universalUnitIntervalEquiv M y).val ≤
        universalUnit M := by
  rw [← (universalUnitIntervalEquiv M).isPartialAddDefined_map_iff x y,
    UnitIntervalPseudoMV.isPartialAddDefined_iff_add_le]

/-- When `IsPartialAddDefined x y` holds in `M`, `universalUnitIntervalEquiv M (x + y)` evaluates
to the exact group sum in `UniversalGroup M`. -/
theorem val_universalUnitIntervalEquiv_add_of_isPartialAddDefined {M : Type*} [PseudoMVAlgebra M]
    {x y : M} (h : IsPartialAddDefined x y) :
    (universalUnitIntervalEquiv M (x + y)).val =
      (universalUnitIntervalEquiv M x).val + (universalUnitIntervalEquiv M y).val := by
  rw [map_add, UnitIntervalPseudoMV.val_add_of_isPartialAddDefined
    (h.map (universalUnitIntervalEquiv M))]

end PseudoMVAlgebra

end UniversalUnitAndRepresentation

section UniversalMorphismLift

namespace PseudoMVAlgebra

namespace UniversalGroup

variable {M : Type*} [PseudoMVAlgebra M]
  {H : Type*} [AddGroup H] [Lattice H] [AddLeftMono H] [AddRightMono H]
  {v : H} [Fact (0 ≤ v)]

private lemma sum_range_eq_of_eq_zero_ge (φ : PseudoMVHom M (UnitIntervalPseudoMV H v))
    (a : GoodSeq M) {m n : ℕ} (hmn : m ≤ n) (hm : ∀ i : ℕ, m ≤ i → a i = 0) :
    ((List.range n).map fun i ↦ (φ (a i)).val).sum =
      ((List.range m).map fun i ↦ (φ (a i)).val).sum := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, hm (m + k) (by omega), map_zero, UnitIntervalPseudoMV.val_zero,
      add_zero, ih]

private lemma sum_range_cons (φ : PseudoMVHom M (UnitIntervalPseudoMV H v)) :
    ∀ (n : ℕ) (x : M) (a : GoodSeq M),
      ((List.range n).map fun i ↦ (φ (GoodSeq.cons x a i)).val).sum +
          (φ (GoodSeq.carrySeq x a n)).val =
        (φ x).val + ((List.range n).map fun i ↦ (φ (a i)).val).sum
  | 0, x, _ => by simp
  | n + 1, x, a => by
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, add_assoc]
    have hstep : (φ (GoodSeq.cons x a n)).val + (φ (GoodSeq.carrySeq x a (n + 1))).val =
        (φ (GoodSeq.carrySeq x a n)).val + (φ (a n)).val := by
      rw [GoodSeq.cons_apply, GoodSeq.carrySeq_succ, map_add, map_pCarry]
      exact UnitIntervalPseudoMV.val_add_add_val_pCarry _ _
    rw [hstep, ← add_assoc, sum_range_cons φ n x a, add_assoc]

/-- Positive-cone evaluation homomorphism `GoodSeq M →+ H` induced by
`φ : PseudoMVHom M (UnitIntervalPseudoMV H v)`. -/
noncomputable def evalGoodSeq (φ : PseudoMVHom M (UnitIntervalPseudoMV H v)) :
    GoodSeq M →+ H where
  toFun a :=
    ((List.range (Classical.choose a.exists_eq_zero_ge)).map fun i ↦ (φ (a i)).val).sum
  map_zero' := by
    have h := sum_range_eq_of_eq_zero_ge φ 0 (m := 0)
      (n := Classical.choose (0 : GoodSeq M).exists_eq_zero_ge) (Nat.zero_le _) (fun _ _ ↦ rfl)
    exact h.trans (by simp)
  map_add' a b := by
    have heval : ∀ {c : GoodSeq M} {n : ℕ}, (∀ i : ℕ, n ≤ i → c i = 0) →
        ((List.range (Classical.choose c.exists_eq_zero_ge)).map fun i ↦ (φ (c i)).val).sum =
          ((List.range n).map fun i ↦ (φ (c i)).val).sum := fun {c n} hn ↦ by
      let N := Classical.choose c.exists_eq_zero_ge
      have hN := Classical.choose_spec c.exists_eq_zero_ge
      rcases le_total N n with hle | hle
      · exact (sum_range_eq_of_eq_zero_ge φ c hle hN).symm
      · exact sum_range_eq_of_eq_zero_ge φ c hle hn
    have hcons : ∀ (x : M) (c : GoodSeq M),
        ((List.range (Classical.choose (GoodSeq.cons x c).exists_eq_zero_ge)).map
          fun i ↦ (φ (GoodSeq.cons x c i)).val).sum =
          (φ x).val +
            ((List.range (Classical.choose c.exists_eq_zero_ge)).map fun i ↦ (φ (c i)).val).sum :=
      fun x c ↦ by
        obtain ⟨n, hn⟩ := c.exists_eq_zero_ge
        have hxn : ∀ i : ℕ, n + 1 ≤ i → GoodSeq.cons x c i = 0 :=
          fun _ hi ↦ GoodSeq.cons_apply_eq_zero_of_eq_zero_ge x hn hi
        have hc_end : GoodSeq.carrySeq x c (n + 1) = 0 :=
          GoodSeq.carrySeq_eq_zero_of_eq_zero_ge x hn le_rfl
        rw [heval hxn, heval hn]
        have hs := sum_range_cons φ (n + 1) x c
        rw [hc_end, map_zero, UnitIntervalPseudoMV.val_zero, add_zero,
          sum_range_eq_of_eq_zero_ge φ c (Nat.le_succ n) hn] at hs
        exact hs
    obtain ⟨na, hna⟩ := a.exists_eq_zero_ge
    have ha : a = GoodSeq.consList ((List.range na).map a) 0 := by
      rw [← GoodSeq.add_eq_consList_of_eq_zero_ge 0 hna, GoodSeq.add_zero_goodSeq]
    have hlist : ∀ l : List M,
        ((List.range (Classical.choose (GoodSeq.consList l 0 + b).exists_eq_zero_ge)).map
          fun i ↦ (φ ((GoodSeq.consList l 0 + b) i)).val).sum =
          ((List.range (Classical.choose (GoodSeq.consList l 0).exists_eq_zero_ge)).map
            fun i ↦ (φ (GoodSeq.consList l 0 i)).val).sum +
            ((List.range (Classical.choose b.exists_eq_zero_ge)).map fun i ↦ (φ (b i)).val).sum :=
      fun l ↦ by
        induction l with
        | nil =>
          simp only [GoodSeq.consList_nil, zero_add]
          rw [heval (c := 0) (n := 0) fun _ _ ↦ rfl]
          simp
        | cons x l ih =>
          rw [GoodSeq.consList_cons, GoodSeq.cons_eq_single_add, add_assoc,
            ← GoodSeq.cons_eq_single_add, hcons, ih,
            ← GoodSeq.cons_eq_single_add x (GoodSeq.consList l 0), hcons, add_assoc]
    have hres := hlist ((List.range na).map a)
    rwa [← ha] at hres

/-- Definitional unfolding of `evalGoodSeq φ a`. -/
lemma evalGoodSeq_def (φ : PseudoMVHom M (UnitIntervalPseudoMV H v)) (a : GoodSeq M) :
    evalGoodSeq φ a =
      ((List.range (Classical.choose a.exists_eq_zero_ge)).map fun i ↦ (φ (a i)).val).sum := rfl

/-- Evaluation of `evalGoodSeq φ a` as a finite sum using any support bound `n` for `a`. -/
lemma evalGoodSeq_eq_sum_of_eq_zero_ge (φ : PseudoMVHom M (UnitIntervalPseudoMV H v))
    {a : GoodSeq M} {n : ℕ} (hn : ∀ i : ℕ, n ≤ i → a i = 0) :
    evalGoodSeq φ a = ((List.range n).map fun i ↦ (φ (a i)).val).sum := by
  rw [evalGoodSeq_def]
  let N := Classical.choose a.exists_eq_zero_ge
  have hN := Classical.choose_spec a.exists_eq_zero_ge
  rcases le_total N n with hle | hle
  · exact (sum_range_eq_of_eq_zero_ge φ a hle hN).symm
  · exact sum_range_eq_of_eq_zero_ge φ a hle hn

/-- On a single-element good sequence, `evalGoodSeq φ (GoodSeq.single x) = (φ x).val`. -/
@[simp, grind =]
lemma evalGoodSeq_single (φ : PseudoMVHom M (UnitIntervalPseudoMV H v)) (x : M) :
    evalGoodSeq φ (GoodSeq.single x) = (φ x).val := by
  rw [evalGoodSeq_eq_sum_of_eq_zero_ge φ (n := 1)
    fun | 0, h => absurd h (by omega) | _ + 1, _ => rfl]
  simp

/-- `evalGoodSeq φ` takes values in the positive cone of `H`. -/
lemma evalGoodSeq_nonneg (φ : PseudoMVHom M (UnitIntervalPseudoMV H v)) (a : GoodSeq M) :
    0 ≤ evalGoodSeq φ a := by
  rw [evalGoodSeq_def]
  refine List.sum_nonneg ?_
  intro y hy
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hy
  exact (φ (a i)).val_nonneg

/-- `evalGoodSeq φ` preserves orthogonality of good sequences. -/
lemma evalGoodSeq_inf_eq_zero (φ : PseudoMVHom M (UnitIntervalPseudoMV H v))
    {a b : GoodSeq M} (hab : a ⊓ b = 0) :
    evalGoodSeq φ a ⊓ evalGoodSeq φ b = 0 := by
  rw [evalGoodSeq_def φ a, evalGoodSeq_def φ b]
  refine List.sum_inf_sum_eq_zero ?_ ?_ ?_
  · intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact (φ (a i)).val_nonneg
  · intro y hy
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact (φ (b j)).val_nonneg
  · intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    have hij : a i ⊓ b j = 0 :=
      le_antisymm
        ((inf_le_inf (a.antitone (Nat.zero_le i)) (b.antitone (Nat.zero_le j))).trans_eq
          (DFunLike.congr_fun hab 0))
        (zero_le _)
    rw [← UnitIntervalPseudoMV.val_inf, ← map_inf, hij, map_zero, UnitIntervalPseudoMV.val_zero]

/-- Universal unital $\ell$-group homomorphism
`UnitalLatticeAddMonoidHom (UniversalGroup M) H (universalUnit M) v` extending any
`φ : PseudoMVHom M (UnitIntervalPseudoMV H v)`. -/
noncomputable def liftUnitalHom (φ : PseudoMVHom M (UnitIntervalPseudoMV H v)) :
    UnitalLatticeAddMonoidHom (UniversalGroup M) H (universalUnit M) v :=
  let fS : ↥(⊤ : AddSubmonoid (GoodSeq M)) →+ AddUnits H :=
    { toFun s := ⟨evalGoodSeq φ s.val, -(evalGoodSeq φ s.val), add_neg_cancel _, neg_add_cancel _⟩
      map_zero' := AddUnits.ext (map_zero (evalGoodSeq φ))
      map_add' s₁ s₂ := AddUnits.ext (map_add (evalGoodSeq φ) s₁.val s₂.val) }
  let rawHom : AddOreLocalization (⊤ : AddSubmonoid (GoodSeq M)) (GoodSeq M) →+ H :=
    AddOreLocalization.universalAddHom (evalGoodSeq φ) fS (fun _ ↦ rfl)
  let grpHom : UniversalGroup M →+ H :=
    { toFun g := rawHom g.raw
      map_zero' := map_zero rawHom
      map_add' g₁ g₂ := map_add rawHom g₁.raw g₂.raw }
  have h_ofGoodSeq : ∀ a : GoodSeq M, grpHom (ofGoodSeq a) = evalGoodSeq φ a := fun a ↦
    AddOreLocalization.universalAddHom_commutes (evalGoodSeq φ) fS (fun _ ↦ rfl)
  { toLatticeAddMonoidHom := LatticeAddMonoidHom.ofMapPosPart grpHom fun g ↦ by
      obtain ⟨a, ha⟩ := nonneg_iff_exists_ofGoodSeq.mp (posPart_nonneg g)
      obtain ⟨b, hb⟩ := nonneg_iff_exists_ofGoodSeq.mp (negPart_nonneg g)
      have hab : a ⊓ b = 0 := ofGoodSeq_injective <| by
        rw [ofGoodSeq_inf, ha, hb, posPart_inf_negPart_eq_zero, map_zero]
      have horth : grpHom g⁺ ⊓ grpHom g⁻ = 0 := by
        rw [← ha, ← hb, h_ofGoodSeq, h_ofGoodSeq]
        exact evalGoodSeq_inf_eq_zero φ hab
      have hsub : grpHom g = grpHom g⁺ - grpHom g⁻ := by
        rw [← map_sub, posPart_sub_negPart]
      exact eq_posPart_of_inf_eq_zero_of_eq_sub horth hsub
    map_unit' :=
      (LatticeAddMonoidHom.ofMapPosPart_apply grpHom _ (universalUnit M)).trans <| by
        rw [universalUnit_def, h_ofGoodSeq, evalGoodSeq_single, map_one,
          UnitIntervalPseudoMV.val_one] }

/-- Evaluation of `liftUnitalHom φ` on the positive cone recovers `evalGoodSeq φ`. -/
@[simp, grind =]
lemma liftUnitalHom_ofGoodSeq (φ : PseudoMVHom M (UnitIntervalPseudoMV H v)) (a : GoodSeq M) :
    liftUnitalHom φ (ofGoodSeq a) = evalGoodSeq φ a := by
  let fS : ↥(⊤ : AddSubmonoid (GoodSeq M)) →+ AddUnits H :=
    { toFun s := ⟨evalGoodSeq φ s.val, -(evalGoodSeq φ s.val), add_neg_cancel _, neg_add_cancel _⟩
      map_zero' := AddUnits.ext (map_zero (evalGoodSeq φ))
      map_add' s₁ s₂ := AddUnits.ext (map_add (evalGoodSeq φ) s₁.val s₂.val) }
  exact AddOreLocalization.universalAddHom_commutes (evalGoodSeq φ) fS (fun _ ↦ rfl)

/-- Universal lifting compatibility: `liftUnitalHom φ` agrees with `φ` along the canonical
unit-interval embedding `universalUnitIntervalEquiv M`. -/
theorem liftUnitalHom_universalUnitIntervalEquiv (φ : PseudoMVHom M (UnitIntervalPseudoMV H v))
    (x : M) :
    liftUnitalHom φ (universalUnitIntervalEquiv M x).val = (φ x).val := by
  rw [val_universalUnitIntervalEquiv_apply, liftUnitalHom_ofGoodSeq, evalGoodSeq_single]

/-- Definitional formula for the underlying function of `liftUnitalHom φ`. -/
lemma liftUnitalHom_def (φ : PseudoMVHom M (UnitIntervalPseudoMV H v)) :
    ⇑(liftUnitalHom φ) = fun g ↦
      AddOreLocalization.universalAddHom (evalGoodSeq φ)
        { toFun s := ⟨evalGoodSeq φ s.val, -(evalGoodSeq φ s.val),
            add_neg_cancel _, neg_add_cancel _⟩
          map_zero' := AddUnits.ext (map_zero (evalGoodSeq φ))
          map_add' s₁ s₂ := AddUnits.ext (map_add (evalGoodSeq φ) s₁.val s₂.val) }
        (fun _ ↦ rfl) g.raw := rfl

/-- Uniqueness in the universal property of `(UniversalGroup M, universalUnit M)`: any unital
$\ell$-group homomorphism agreeing with `φ` on the image of `M` equals `liftUnitalHom φ`. -/
theorem liftUnitalHom_unique (φ : PseudoMVHom M (UnitIntervalPseudoMV H v))
    {ψ : UnitalLatticeAddMonoidHom (UniversalGroup M) H (universalUnit M) v}
    (hψ : ∀ x : M, ψ (universalUnitIntervalEquiv M x).val = (φ x).val) :
    ψ = liftUnitalHom φ := by
  have hgood : ∀ a : GoodSeq M, ψ (ofGoodSeq a) = evalGoodSeq φ a := fun a ↦ by
    obtain ⟨n, hn⟩ := a.exists_eq_zero_ge
    have ha : a = GoodSeq.consList ((List.range n).map a) 0 := by
      rw [← GoodSeq.add_eq_consList_of_eq_zero_ge 0 hn, GoodSeq.add_zero_goodSeq]
    have hlist : ∀ l : List M,
        ψ (ofGoodSeq (GoodSeq.consList l 0)) = evalGoodSeq φ (GoodSeq.consList l 0) := fun l ↦ by
      induction l with
      | nil => simp [GoodSeq.consList_nil]
      | cons x l ih =>
        rw [GoodSeq.consList_cons, GoodSeq.cons_eq_single_add, map_add, map_add, map_add,
          ← val_universalUnitIntervalEquiv_apply, hψ x, ih, evalGoodSeq_single]
    have hres := hlist ((List.range n).map a)
    rwa [← ha] at hres
  ext g
  induction g with | h r s =>
  rw [diff_eq_neg_ofGoodSeq_add, map_add, map_neg, map_add, map_neg, hgood s, hgood r,
    liftUnitalHom_ofGoodSeq, liftUnitalHom_ofGoodSeq]

end UniversalGroup

end PseudoMVAlgebra

end UniversalMorphismLift
