module

public import PaperLib.Data.W.Iso
public import Mathlib.SetTheory.ZFC.Basic

/-!
# Relational Bisimulation, Extensional Collapse to Isomorphism, and ZFC Quotients for `WType`

This module develops relational bisimulation `WType.Bisim` on well-founded trees `WType β` at full
universe generality `{α : Type u} {β : α → Type v}`, establishes its collapse to unique tree
isomorphism `WType.Iso` on hereditarily extensional trees, and identifies the bisimulation quotient
of `WType (id : Type u → Type u)` with the cumulative ZFC universe `ZFSet.{u}`:

- `WType.Bisim` and `WType.bisimSetoid`: back-and-forth child bisimulation relation, projection and
  constructor characterizations (`WType.bisim_iff`, `WType.bisim_mk_iff`), and reflexivity,
  symmetry, and transitivity;
- `WType.Iso.bisim`, `WType.IsExtensional.nonempty_iso_of_bisim`,
  `WType.IsExtensional.bisim_iff_nonempty_iso`, and `WType.IsExtensional.pliftBisimEquivIso`:
  tree isomorphisms always induce bisimulations, and for hereditarily extensional trees bisimulation
  is equivalent to nonemptiness (and `PLift`-equivalent to the subsingleton type) of `WType.Iso`;
- `WType.finStar1`, `WType.finStar2`, `WType.bisim_finStar1_finStar2`, and
  `WType.not_nonempty_iso_finStar1_finStar2`: concrete sharpness witness (`{∅}` vs `{∅, ∅}`)
  showing that bisimulation strictly coarsens `WType.Iso` in the absence of extensionality;
- `WType.bisim_iff_psetEquiv` and `WType.quotientBisimEquivZFSet`: exact correspondence between
  `WType.Bisim` and `PSet.Equiv` under `WType.equivPSet`, inducing the canonical equivalence
  `Quotient (bisimSetoid (id : Type u → Type u)) ≃ ZFSet.{u}`.

## Main declarations

- `WType.Bisim`, `WType.bisim_iff`, `WType.bisim_mk_iff`, `WType.Bisim.refl`, `WType.Bisim.symm`,
  `WType.Bisim.trans`, `WType.bisimSetoid`: relational bisimulation equivalence relation on
  `WType β`.
- `WType.Iso.bisim`, `WType.IsExtensional.nonempty_iso_of_bisim`,
  `WType.IsExtensional.bisim_iff_nonempty_iso`, `WType.IsExtensional.pliftBisimEquivIso`: collapse
  of bisimulation to unique tree isomorphism on hereditarily extensional trees.
- `WType.finStar1`, `WType.finStar2`, `WType.bisim_finStar1_finStar2`,
  `WType.not_nonempty_iso_finStar1_finStar2`: multiplicity-collapse sharpness witness.
- `WType.bisim_iff_psetEquiv`, `WType.quotientBisimEquivZFSet`: equivalence with ZFC pre-set
  extensionality and the cumulative ZFC set hierarchy `ZFSet.{u}`.

## References

* Håkon Robbestad Gylterud, *From Multisets to Sets in Homotopy Type Theory*, arXiv:1612.05468
  (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u v

namespace WType

section BisimRelation

variable {α : Type u} {β : α → Type v}

/-- Relational bisimulation on `WType β`: two well-founded trees `⟨a, f⟩` and `⟨b, g⟩` are
bisimilar if every immediate child of `⟨a, f⟩` is bisimilar to some immediate child of `⟨b, g⟩` and
conversely. Root labels `a, b` and branching cardinalities need not coincide. -/
def Bisim : WType β → WType β → Prop
  | ⟨a, f⟩, ⟨b, g⟩ =>
    (∀ i : β a, ∃ j : β b, Bisim (f i) (g j)) ∧
    (∀ j : β b, ∃ i : β a, Bisim (f i) (g j))

/-- Characterization of `WType.Bisim` in terms of `WType.head` and `WType.child`. -/
theorem bisim_iff {x y : WType β} :
    Bisim x y ↔
      (∀ i : β x.head, ∃ j : β y.head, Bisim (x.child i) (y.child j)) ∧
      (∀ j : β y.head, ∃ i : β x.head, Bisim (x.child i) (y.child j)) := by
  cases x
  cases y
  rfl

@[simp, grind =]
lemma bisim_mk_iff (a : α) (f : β a → WType β) (b : α) (g : β b → WType β) :
    Bisim (WType.mk a f) (WType.mk b g) ↔
      (∀ i : β a, ∃ j : β b, Bisim (f i) (g j)) ∧
      (∀ j : β b, ∃ i : β a, Bisim (f i) (g j)) :=
  Iff.rfl

/-- Reflexivity of relational bisimulation on `WType β`. -/
@[refl]
protected theorem Bisim.refl : ∀ x : WType β, Bisim x x
  | ⟨_, f⟩ => ⟨fun i ↦ ⟨i, Bisim.refl (f i)⟩, fun i ↦ ⟨i, Bisim.refl (f i)⟩⟩

/-- Symmetry of relational bisimulation on `WType β`. -/
@[symm]
protected theorem Bisim.symm : ∀ {x y : WType β}, Bisim x y → Bisim y x
  | ⟨_, _⟩, ⟨_, _⟩, ⟨h₁, h₂⟩ =>
    ⟨fun j ↦ let ⟨i, hij⟩ := h₂ j; ⟨i, hij.symm⟩,
     fun i ↦ let ⟨j, hij⟩ := h₁ i; ⟨j, hij.symm⟩⟩

/-- Transitivity of relational bisimulation on `WType β`. -/
@[trans]
protected theorem Bisim.trans : ∀ {x y z : WType β}, Bisim x y → Bisim y z → Bisim x z
  | ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨hxy₁, hxy₂⟩, ⟨hyz₁, hyz₂⟩ =>
    ⟨fun i ↦
      let ⟨j, hij⟩ := hxy₁ i
      let ⟨k, hjk⟩ := hyz₁ j
      ⟨k, hij.trans hjk⟩,
     fun k ↦
      let ⟨j, hjk⟩ := hyz₂ k
      let ⟨i, hij⟩ := hxy₂ j
      ⟨i, hij.trans hjk⟩⟩

variable (β) in
/-- Setoid on `WType β` induced by relational bisimulation `WType.Bisim`. -/
def bisimSetoid : Setoid (WType β) where
  r := Bisim
  iseqv := ⟨Bisim.refl, Bisim.symm, Bisim.trans⟩

@[simp, grind =]
lemma bisimSetoid_rel_iff {x y : WType β} :
    (bisimSetoid β).r x y ↔ Bisim x y :=
  Iff.rfl

end BisimRelation

section BisimAndIso

variable {α : Type u} {β : α → Type v}

/-- Every tree isomorphism `p : Iso x y` induces a relational bisimulation `Bisim x y`. -/
theorem Iso.bisim {x y : WType β} (p : Iso x y) : Bisim x y := by
  induction x generalizing y with
  | mk a f ih =>
    refine bisim_iff.mpr ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · exact ⟨p.indexEquiv i, ih i (p.childIso i)⟩
    · exact ⟨p.symm.indexEquiv j, ih (p.symm.indexEquiv j) (p.symm.childIso j).symm⟩

/-- On hereditarily extensional `W`-trees, relational bisimulation implies the existence of a tree
isomorphism. -/
theorem IsExtensional.nonempty_iso_of_bisim {x y : WType β}
    (hx : IsExtensional x) (hy : IsExtensional y) (h : Bisim x y) :
    Nonempty (Iso x y) := by
  induction x generalizing y with
  | mk a f ih =>
    obtain ⟨hcex, hfx⟩ := (isExtensional_iff (WType.mk a f)).mp hx
    obtain ⟨hcey, hgy⟩ := (isExtensional_iff y).mp hy
    obtain ⟨h₁, h₂⟩ := bisim_iff.mp h
    have hinj_x := (isChildEmbedding_iff_forall_iso_imp_eq hfx).mp hcex
    have hinj_y := (isChildEmbedding_iff_forall_iso_imp_eq hgy).mp hcey
    have hiso : ∀ (i : β a) (j : β y.head), Bisim (f i) (y.child j) →
        Nonempty (Iso (f i) (y.child j)) :=
      fun i j hbij ↦ ih i (hfx i) (hgy j) hbij
    have huniq_left : ∀ {i₁ i₂ : β a} {j : β y.head},
        Bisim (f i₁) (y.child j) → Bisim (f i₂) (y.child j) → i₁ = i₂ := by
      intro i₁ i₂ j hb₁ hb₂
      obtain ⟨p₁⟩ := hiso i₁ j hb₁
      obtain ⟨p₂⟩ := hiso i₂ j hb₂
      exact hinj_x i₁ i₂ ⟨p₁.trans p₂.symm⟩
    have huniq_right : ∀ {i : β a} {j₁ j₂ : β y.head},
        Bisim (f i) (y.child j₁) → Bisim (f i) (y.child j₂) → j₁ = j₂ := by
      intro i j₁ j₂ hb₁ hb₂
      obtain ⟨p₁⟩ := hiso i j₁ hb₁
      obtain ⟨p₂⟩ := hiso i j₂ hb₂
      exact hinj_y j₁ j₂ ⟨p₁.symm.trans p₂⟩
    classical
    let e : β a ≃ β y.head :=
      { toFun := fun i ↦ (h₁ i).choose
        invFun := fun j ↦ (h₂ j).choose
        left_inv := fun i ↦ huniq_left (h₂ (h₁ i).choose).choose_spec (h₁ i).choose_spec
        right_inv := fun j ↦ huniq_right (h₁ (h₂ j).choose).choose_spec (h₂ j).choose_spec }
    exact ⟨Iso.mkIso e (fun i ↦ (hiso i (e i) (h₁ i).choose_spec).some)⟩

/-- Between hereditarily extensional `W`-trees, relational bisimulation holds if and only if the
tree isomorphism type `Iso x y` is nonempty. -/
theorem IsExtensional.bisim_iff_nonempty_iso {x y : WType β}
    (hx : IsExtensional x) (hy : IsExtensional y) :
    Bisim x y ↔ Nonempty (Iso x y) :=
  ⟨hx.nonempty_iso_of_bisim hy, fun ⟨p⟩ ↦ p.bisim⟩

/-- Between hereditarily extensional `W`-trees, `PLift (Bisim x y)` is canonically equivalent to
the subsingleton tree isomorphism type `Iso x y`. -/
noncomputable def IsExtensional.pliftBisimEquivIso {x y : WType β}
    (hx : IsExtensional x) (hy : IsExtensional y) :
    PLift (Bisim x y) ≃ Iso x y where
  toFun h := (hx.nonempty_iso_of_bisim hy h.down).some
  invFun p := PLift.up p.bisim
  left_inv h := Subsingleton.elim _ h
  right_inv p := @Subsingleton.elim _ (hx.subsingleton_iso hy) _ p

@[simp, grind =]
lemma IsExtensional.pliftBisimEquivIso_symm_apply {x y : WType β}
    (hx : IsExtensional x) (hy : IsExtensional y) (p : Iso x y) :
    (hx.pliftBisimEquivIso hy).symm p = PLift.up p.bisim :=
  rfl

/-- Height-`1` unary tree `WType.mk 1 (fun _ ↦ finLeaf)` in `WType Fin` (representing `{∅}`). -/
def finStar1 : WType Fin :=
  WType.mk 1 (Function.const _ finLeaf)

/-- Definitional characterization of `WType.finStar1`. -/
lemma finStar1_def : finStar1 = WType.mk 1 (Function.const _ finLeaf) :=
  rfl

/-- Height-`1` binary duplicate-leaf tree `WType.mk 2 (fun _ ↦ finLeaf)` in `WType Fin`
(representing the multiset `{∅, ∅}`). -/
def finStar2 : WType Fin :=
  WType.mk 2 (Function.const _ finLeaf)

/-- Definitional characterization of `WType.finStar2`. -/
lemma finStar2_def : finStar2 = WType.mk 2 (Function.const _ finLeaf) :=
  rfl

/-- Duplicate children collapse under relational bisimulation: `finStar1` (`{∅}`) and `finStar2`
(`{∅, ∅}`) are bisimilar. -/
theorem bisim_finStar1_finStar2 : Bisim finStar1 finStar2 :=
  (bisim_mk_iff 1 (Function.const _ finLeaf) 2 (Function.const _ finLeaf)).mpr
    ⟨fun _ ↦ ⟨0, Bisim.refl finLeaf⟩, fun _ ↦ ⟨0, Bisim.refl finLeaf⟩⟩

/-- Without hereditary extensionality (`finStar2` has duplicate leaves), bisimilarity does not imply
tree isomorphism: `Iso finStar1 finStar2` is empty. -/
theorem not_nonempty_iso_finStar1_finStar2 : ¬ Nonempty (Iso finStar1 finStar2) := by
  rintro ⟨p⟩
  have hcard : Fintype.card (Fin 1) = Fintype.card (Fin 2) :=
    Fintype.card_congr p.indexEquiv
  simp at hcard

end BisimAndIso

section ZFC

/-- Under the canonical identification `WType.equivPSet : WType (id : Type u → Type u) ≃ PSet.{u}`,
relational bisimulation `WType.Bisim` coincides with pre-set extensional equivalence
`PSet.Equiv`. -/
theorem bisim_iff_psetEquiv (x y : WType (id : Type u → Type u)) :
    Bisim x y ↔ PSet.Equiv (equivPSet x) (equivPSet y) := by
  induction x generalizing y with
  | mk α f ih =>
    rcases y with ⟨γ, g⟩
    rw [bisim_mk_iff, equivPSet_mk, equivPSet_mk, PSet.equiv_iff]
    exact ⟨fun ⟨h₁, h₂⟩ ↦
        ⟨fun i ↦ let ⟨j, hij⟩ := h₁ i; ⟨j, (ih i (g j)).mp hij⟩,
         fun j ↦ let ⟨i, hij⟩ := h₂ j; ⟨i, (ih i (g j)).mp hij⟩⟩,
      fun ⟨h₁, h₂⟩ ↦
        ⟨fun i ↦ let ⟨j, hij⟩ := h₁ i; ⟨j, (ih i (g j)).mpr hij⟩,
         fun j ↦ let ⟨i, hij⟩ := h₂ j; ⟨i, (ih i (g j)).mpr hij⟩⟩⟩

/-- Inverse transfer of `PSet.Equiv` along `WType.equivPSet.symm`. -/
theorem bisim_equivPSet_symm_iff (p q : PSet.{u}) :
    Bisim (equivPSet.symm p) (equivPSet.symm q) ↔ PSet.Equiv p q := by
  rw [bisim_iff_psetEquiv, equivPSet.apply_symm_apply, equivPSet.apply_symm_apply]

/-- Canonical equivalence between the relational bisimulation quotient of
`WType (id : Type u → Type u)` and the ZFC set universe `ZFSet.{u}`. -/
def quotientBisimEquivZFSet :
    Quotient (bisimSetoid (id : Type u → Type u)) ≃ ZFSet.{u} where
  toFun := Quotient.lift (fun x ↦ ZFSet.mk (equivPSet x))
    (fun x y h ↦ ZFSet.sound ((bisim_iff_psetEquiv x y).mp h))
  invFun := Quotient.lift (fun p ↦ Quotient.mk (bisimSetoid (id : Type u → Type u))
      (equivPSet.symm p))
    (fun p q h ↦ Quotient.sound ((bisim_equivPSet_symm_iff p q).mpr h))
  left_inv := Quotient.ind fun x ↦ by
    change Quotient.mk (bisimSetoid (id : Type u → Type u)) (equivPSet.symm (equivPSet x)) =
      Quotient.mk (bisimSetoid (id : Type u → Type u)) x
    rw [equivPSet.symm_apply_apply]
  right_inv := Quotient.ind fun p ↦ by
    change ZFSet.mk (equivPSet (equivPSet.symm p)) = ZFSet.mk p
    rw [equivPSet.apply_symm_apply]

@[simp, grind =]
lemma quotientBisimEquivZFSet_mk (x : WType (id : Type u → Type u)) :
    quotientBisimEquivZFSet (Quotient.mk (bisimSetoid (id : Type u → Type u)) x) =
      ZFSet.mk (equivPSet x) :=
  rfl

@[simp, grind =]
lemma quotientBisimEquivZFSet_symm_mk (p : PSet.{u}) :
    quotientBisimEquivZFSet.symm (ZFSet.mk p) =
      Quotient.mk (bisimSetoid (id : Type u → Type u)) (equivPSet.symm p) :=
  rfl

end ZFC

end WType
