module

public import PaperLib.Algebra.Loop.InnerMapping
public import PaperLib.Algebra.Loop.Parastrophe
public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
public import Mathlib.GroupTheory.GroupAction.Primitive

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.Fintype.Card

/-!
# Subquasigroups, Multiplication Groups, Isotopies, and Simplicity

Subquasigroups of a quasigroup (including empty subquasigroups via `IsSubquasigroup₀`, bridged
to nonempty `IsSubquasigroup` from `PaperLib.Algebra.Loop.Parastrophe`), Wall's bound on proper
subquasigroups, the quasigroup multiplication and inner multiplication groups, the bridge between
quasigroups and Latin squares with isotopy and explicit `Isotope` carriers, quasigroup congruences,
Phillips--Smith's two-transitivity criterion for simplicity, the order-$4$ subquasigroup
characterization of non-simplicity, and finite `[Nontrivial]` separating witnesses.

## Main declarations

- `Quasigroup.IsSubquasigroup₀`, `Quasigroup.IsSubquasigroup.isSubquasigroup₀`,
  `Quasigroup.Subquasigroup`, `Quasigroup.Subquasigroup.ofIsSubquasigroup`,
  `Quasigroup.Subquasigroup.isSubquasigroup_of_nonempty`,
  `Quasigroup.Subquasigroup.subquasigroupClosure`, `Quasigroup.Subquasigroup.instQuasigroup`,
  `Quasigroup.isSubquasigroup₀_of_finite_mul_mem`, `Quasigroup.Subquasigroup.ofFiniteMulMem`:
  subquasigroups, bridges with `Parastrophe`, complete lattice structure, closure, and finite
  multiplicative closure.
- `Quasigroup.Subquasigroup.two_mul_ncard_le`, `Quasigroup.Subquasigroup.ncard_le_half`,
  `Quasigroup.Subquasigroup.two_mul_card_le`, `Quasigroup.Subquasigroup.card_le_half`: Wall's
  cardinality bound on proper subquasigroups.
- `Quasigroup.mulGroup`, `Quasigroup.innerMulGroup`, `Quasigroup.instIsPretransitiveMulGroup`,
  `Quasigroup.mulGroup_eq_loop_mulGroup`: quasigroup multiplication and inner multiplication groups.
- `Quasigroup.toLatinSquare`, `Quasigroup.ofLatinSquare`, `Quasigroup.Isotopism`,
  `Quasigroup.Isotopic`, `Quasigroup.isotopic_iff_latinSquare`, `Quasigroup.isotopicMap`,
  `Quasigroup.Isotope`: Latin square and isotopy bridge.
- `Quasigroup.Congruence`, `Quasigroup.Congruence.ofMulFinite`, `Quasigroup.IsSimple`,
  `Quasigroup.Congruence.isBlock_mulGroup`, `Quasigroup.isSimple_of_isMultiplyPretransitive`,
  `Quasigroup.exists_subquasigroup_card_four_iff_not_isSimple`: congruences, Phillips--Smith
  simplicity, and the order-$4$ characterization.
- `Quasigroup.exists_proper_subquasigroup_commLoop6`, `Quasigroup.SimpleQuasigroup4`,
  `Quasigroup.not_isSimple_multiplicative_zmod4`: finite `[Nontrivial]` separating witnesses.

## References

* V. A. Artamonov, Sucheta Chakrabarti, Sharwan K. Tiwari, V. T. Markov, *Algebraic Properties
  of Subquasigroups and Construction of Cryptographically Suitable Finite Quasigroups*,
  arXiv:2112.05516 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Quasigroup

section SubquasigroupPred

variable {Q : Type*} [Quasigroup Q]

/-- A subset `S` of a quasigroup `Q` is closed as a subquasigroup (permitting the empty set,
unlike `Quasigroup.IsSubquasigroup`) if it is closed under multiplication, left division, and
right division. -/
@[expose] def IsSubquasigroup₀ (S : Set Q) : Prop :=
  (∀ ⦃x y : Q⦄, x ∈ S → y ∈ S → x * y ∈ S) ∧
  (∀ ⦃x y : Q⦄, x ∈ S → y ∈ S → ldiv x y ∈ S) ∧
  (∀ ⦃x y : Q⦄, x ∈ S → y ∈ S → rdiv x y ∈ S)

/-- Definitional unfolding of `Quasigroup.IsSubquasigroup₀`. -/
theorem isSubquasigroup₀_def (S : Set Q) :
    IsSubquasigroup₀ S ↔
      (∀ ⦃x y : Q⦄, x ∈ S → y ∈ S → x * y ∈ S) ∧
      (∀ ⦃x y : Q⦄, x ∈ S → y ∈ S → ldiv x y ∈ S) ∧
      (∀ ⦃x y : Q⦄, x ∈ S → y ∈ S → rdiv x y ∈ S) := Iff.rfl

/-- Characterization of `Quasigroup.IsSubquasigroup₀` by closure under `*`, `ldiv`, and `rdiv`. -/
@[simp, grind =]
theorem isSubquasigroup₀_iff {S : Set Q} :
    IsSubquasigroup₀ S ↔
      (∀ ⦃x y : Q⦄, x ∈ S → y ∈ S → x * y ∈ S) ∧
      (∀ ⦃x y : Q⦄, x ∈ S → y ∈ S → ldiv x y ∈ S) ∧
      (∀ ⦃x y : Q⦄, x ∈ S → y ∈ S → rdiv x y ∈ S) := Iff.rfl

/-- A `IsSubquasigroup₀` subset is closed under multiplication. -/
theorem IsSubquasigroup₀.mul_mem {S : Set Q} (hS : IsSubquasigroup₀ S) {x y : Q}
    (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S := hS.1 hx hy

/-- A `IsSubquasigroup₀` subset is closed under left division. -/
theorem IsSubquasigroup₀.ldiv_mem {S : Set Q} (hS : IsSubquasigroup₀ S) {x y : Q}
    (hx : x ∈ S) (hy : y ∈ S) : ldiv x y ∈ S := hS.2.1 hx hy

/-- A `IsSubquasigroup₀` subset is closed under right division. -/
theorem IsSubquasigroup₀.rdiv_mem {S : Set Q} (hS : IsSubquasigroup₀ S) {x y : Q}
    (hx : x ∈ S) (hy : y ∈ S) : rdiv x y ∈ S := hS.2.2 hx hy

/-- The empty subset of a quasigroup satisfies `Quasigroup.IsSubquasigroup₀`. -/
theorem isSubquasigroup₀_empty : IsSubquasigroup₀ (∅ : Set Q) :=
  ⟨fun _ _ hx ↦ hx.elim, fun _ _ hx ↦ hx.elim, fun _ _ hx ↦ hx.elim⟩

/-- The whole carrier `Set.univ` of a quasigroup satisfies `Quasigroup.IsSubquasigroup₀`. -/
theorem isSubquasigroup₀_univ : IsSubquasigroup₀ (Set.univ : Set Q) :=
  ⟨fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- The intersection of two `IsSubquasigroup₀` subsets satisfies `Quasigroup.IsSubquasigroup₀`. -/
theorem IsSubquasigroup₀.inter {S T : Set Q} (hS : IsSubquasigroup₀ S) (hT : IsSubquasigroup₀ T) :
    IsSubquasigroup₀ (S ∩ T) :=
  ⟨fun _ _ hx hy ↦ ⟨hS.mul_mem hx.1 hy.1, hT.mul_mem hx.2 hy.2⟩,
   fun _ _ hx hy ↦ ⟨hS.ldiv_mem hx.1 hy.1, hT.ldiv_mem hx.2 hy.2⟩,
   fun _ _ hx hy ↦ ⟨hS.rdiv_mem hx.1 hy.1, hT.rdiv_mem hx.2 hy.2⟩⟩

/-- In a finite quasigroup, any subset closed under multiplication is automatically closed under
both divisions and hence satisfies `Quasigroup.IsSubquasigroup₀`. -/
theorem isSubquasigroup₀_of_finite_mul_mem [Finite Q] {H : Set Q}
    (hmul : ∀ ⦃x y : Q⦄, x ∈ H → y ∈ H → x * y ∈ H) : IsSubquasigroup₀ H := by
  refine ⟨hmul, ?_, ?_⟩
  · intro x y hx hy
    let f : H → H := fun z ↦ ⟨x * z.val, hmul hx z.property⟩
    have hf_inj : Function.Injective f := fun z₁ z₂ hz ↦
      Subtype.ext (mul_left_cancel (congrArg Subtype.val hz))
    obtain ⟨z, hz⟩ := (Finite.injective_iff_bijective.mp hf_inj).2 ⟨y, hy⟩
    rw [ldiv_eq_iff.mpr (congrArg Subtype.val hz)]
    exact z.property
  · intro x y hx hy
    let g : H → H := fun z ↦ ⟨z.val * y, hmul z.property hy⟩
    have hg_inj : Function.Injective g := fun z₁ z₂ hz ↦
      Subtype.ext (mul_right_cancel (congrArg Subtype.val hz))
    obtain ⟨z, hz⟩ := (Finite.injective_iff_bijective.mp hg_inj).2 ⟨x, hx⟩
    rw [rdiv_eq_iff.mpr (congrArg Subtype.val hz)]
    exact z.property

/-- Every nonempty subquasigroup `Quasigroup.IsSubquasigroup Q S` satisfies `IsSubquasigroup₀ S`. -/
theorem IsSubquasigroup.isSubquasigroup₀ {S : Set Q} (hS : IsSubquasigroup Q S) :
    IsSubquasigroup₀ S := hS.2

/-- Nonempty subquasigroups `Quasigroup.IsSubquasigroup Q S` are nonempty `IsSubquasigroup₀`
sets. -/
theorem isSubquasigroup_iff_nonempty_and_isSubquasigroup₀ {S : Set Q} :
    IsSubquasigroup Q S ↔ S.Nonempty ∧ IsSubquasigroup₀ S := Iff.rfl

/-- Any nonempty subset satisfying `Quasigroup.IsSubquasigroup₀` is a nonempty subquasigroup
`Quasigroup.IsSubquasigroup Q S`. -/
theorem IsSubquasigroup₀.isSubquasigroup {S : Set Q} (hS : IsSubquasigroup₀ S) (hne : S.Nonempty) :
    IsSubquasigroup Q S := ⟨hne, hS⟩

end SubquasigroupPred

/-! ### Bundled `Subquasigroup` Lattice, Closure, and Wall's Bound -/

/-- A bundled subquasigroup of a quasigroup `Q`, closed under `*`, `ldiv`, and `rdiv`. -/
structure Subquasigroup (Q : Type*) [Quasigroup Q] where
  /-- The underlying carrier set of the subquasigroup. -/
  carrier : Set Q
  /-- Closure under multiplication. -/
  mul_mem' : ∀ ⦃x y : Q⦄, x ∈ carrier → y ∈ carrier → x * y ∈ carrier
  /-- Closure under left division. -/
  ldiv_mem' : ∀ ⦃x y : Q⦄, x ∈ carrier → y ∈ carrier → Quasigroup.ldiv x y ∈ carrier
  /-- Closure under right division. -/
  rdiv_mem' : ∀ ⦃x y : Q⦄, x ∈ carrier → y ∈ carrier → Quasigroup.rdiv x y ∈ carrier

namespace Subquasigroup

section Lattice

variable {Q : Type*} [Quasigroup Q]

instance : SetLike (Subquasigroup Q) Q where
  coe := Subquasigroup.carrier
  coe_injective p q h := by cases p; cases q; congr

instance : PartialOrder (Subquasigroup Q) := .ofSetLike (Subquasigroup Q)

/-- Two subquasigroups are equal if and only if they have the same elements. -/
@[ext]
theorem ext {S T : Subquasigroup Q} (h : ∀ x, x ∈ S ↔ x ∈ T) : S = T := SetLike.ext h

/-- A subquasigroup is closed under multiplication. -/
protected theorem mul_mem (W : Subquasigroup Q) {x y : Q} (hx : x ∈ W) (hy : y ∈ W) :
    x * y ∈ W := W.mul_mem' hx hy

/-- A subquasigroup is closed under left division. -/
protected theorem ldiv_mem (W : Subquasigroup Q) {x y : Q} (hx : x ∈ W) (hy : y ∈ W) :
    Quasigroup.ldiv x y ∈ W := W.ldiv_mem' hx hy

/-- A subquasigroup is closed under right division. -/
protected theorem rdiv_mem (W : Subquasigroup Q) {x y : Q} (hx : x ∈ W) (hy : y ∈ W) :
    Quasigroup.rdiv x y ∈ W := W.rdiv_mem' hx hy

/-- The underlying set of a `Subquasigroup Q` satisfies `Quasigroup.IsSubquasigroup₀`. -/
theorem isSubquasigroup₀ (W : Subquasigroup Q) : Quasigroup.IsSubquasigroup₀ (W : Set Q) :=
  ⟨W.mul_mem', W.ldiv_mem', W.rdiv_mem'⟩

/-- Bundle a set satisfying `Quasigroup.IsSubquasigroup₀` as a `Subquasigroup Q`. -/
@[expose] def ofIsSubquasigroup₀ {S : Set Q} (hS : Quasigroup.IsSubquasigroup₀ S) :
    Subquasigroup Q where
  carrier := S
  mul_mem' := hS.1
  ldiv_mem' := hS.2.1
  rdiv_mem' := hS.2.2

@[simp]
theorem mem_ofIsSubquasigroup₀ {S : Set Q} (hS : Quasigroup.IsSubquasigroup₀ S) {x : Q} :
    x ∈ ofIsSubquasigroup₀ hS ↔ x ∈ S := Iff.rfl

@[simp, norm_cast]
theorem coe_ofIsSubquasigroup₀ {S : Set Q} (hS : Quasigroup.IsSubquasigroup₀ S) :
    (ofIsSubquasigroup₀ hS : Set Q) = S := rfl

/-- Bundle a nonempty subquasigroup `Quasigroup.IsSubquasigroup Q S` as a `Subquasigroup Q`. -/
@[expose] def ofIsSubquasigroup {S : Set Q} (hS : Quasigroup.IsSubquasigroup Q S) :
    Subquasigroup Q :=
  ofIsSubquasigroup₀ hS.isSubquasigroup₀

@[simp]
theorem mem_ofIsSubquasigroup {S : Set Q} (hS : Quasigroup.IsSubquasigroup Q S) {x : Q} :
    x ∈ ofIsSubquasigroup hS ↔ x ∈ S := Iff.rfl

@[simp, norm_cast]
theorem coe_ofIsSubquasigroup {S : Set Q} (hS : Quasigroup.IsSubquasigroup Q S) :
    (ofIsSubquasigroup hS : Set Q) = S := rfl

/-- Bundle a multiplication-closed subset of a finite quasigroup as a `Subquasigroup Q`. -/
@[expose] def ofFiniteMulMem [Finite Q] {H : Set Q}
    (hmul : ∀ ⦃x y : Q⦄, x ∈ H → y ∈ H → x * y ∈ H) : Subquasigroup Q :=
  ofIsSubquasigroup₀ (Quasigroup.isSubquasigroup₀_of_finite_mul_mem hmul)

@[simp, norm_cast]
theorem coe_ofFiniteMulMem [Finite Q] {H : Set Q}
    (hmul : ∀ ⦃x y : Q⦄, x ∈ H → y ∈ H → x * y ∈ H) :
    (ofFiniteMulMem hmul : Set Q) = H := rfl

/-- A subquasigroup is nonempty if its underlying carrier set is nonempty. -/
@[expose] protected def Nonempty (W : Subquasigroup Q) : Prop := (W : Set Q).Nonempty

/-- Characterization of `W.Nonempty` by nonemptiness of its carrier set. -/
@[simp, grind =]
theorem nonempty_iff {W : Subquasigroup Q} : W.Nonempty ↔ (W : Set Q).Nonempty := Iff.rfl

/-- Any nonempty `W : Subquasigroup Q` satisfies `Quasigroup.IsSubquasigroup Q (W : Set Q)`. -/
theorem isSubquasigroup_of_nonempty {W : Subquasigroup Q} (hW : W.Nonempty) :
    Quasigroup.IsSubquasigroup Q (W : Set Q) :=
  ⟨hW, W.isSubquasigroup₀⟩

/-- `ofIsSubquasigroup hS` is always nonempty. -/
theorem ofIsSubquasigroup_nonempty {S : Set Q} (hS : Quasigroup.IsSubquasigroup Q S) :
    (ofIsSubquasigroup hS).Nonempty := hS.1

instance : Bot (Subquasigroup Q) := ⟨ofIsSubquasigroup₀ Quasigroup.isSubquasigroup₀_empty⟩

instance : Top (Subquasigroup Q) := ⟨ofIsSubquasigroup₀ Quasigroup.isSubquasigroup₀_univ⟩

instance : Inhabited (Subquasigroup Q) := ⟨⊥⟩

@[simp, norm_cast]
theorem coe_bot : ((⊥ : Subquasigroup Q) : Set Q) = ∅ := rfl

@[simp, norm_cast]
theorem coe_top : ((⊤ : Subquasigroup Q) : Set Q) = Set.univ := rfl

@[simp]
theorem notMem_bot (x : Q) : x ∉ (⊥ : Subquasigroup Q) := Set.notMem_empty x

@[simp]
theorem mem_top (x : Q) : x ∈ (⊤ : Subquasigroup Q) := Set.mem_univ x

/-- A subquasigroup is nonempty if and only if it is not `⊥`. -/
theorem nonempty_iff_ne_bot {W : Subquasigroup Q} : W.Nonempty ↔ W ≠ ⊥ := by
  refine ⟨fun ⟨x, hx⟩ h ↦ ?_, fun h ↦ ?_⟩
  · subst h; exact notMem_bot x hx
  · by_contra hne
    rw [nonempty_iff, Set.not_nonempty_iff_eq_empty] at hne
    exact h (SetLike.coe_injective (hne.trans coe_bot.symm))

instance : Min (Subquasigroup Q) :=
  ⟨fun S T ↦ ofIsSubquasigroup₀ (S.isSubquasigroup₀.inter T.isSubquasigroup₀)⟩

@[simp, norm_cast]
theorem coe_inf (S T : Subquasigroup Q) :
    ((S ⊓ T : Subquasigroup Q) : Set Q) = (S : Set Q) ∩ T := rfl

@[simp]
theorem mem_inf {S T : Subquasigroup Q} {x : Q} : x ∈ S ⊓ T ↔ x ∈ S ∧ x ∈ T := Iff.rfl

instance : InfSet (Subquasigroup Q) where
  sInf s :=
    { carrier := ⋂ W ∈ s, (W : Set Q)
      mul_mem' := fun {_ _} hx hy ↦ Set.mem_biInter fun W hW ↦
        W.mul_mem (Set.mem_iInter₂.mp hx W hW) (Set.mem_iInter₂.mp hy W hW)
      ldiv_mem' := fun {_ _} hx hy ↦ Set.mem_biInter fun W hW ↦
        W.ldiv_mem (Set.mem_iInter₂.mp hx W hW) (Set.mem_iInter₂.mp hy W hW)
      rdiv_mem' := fun {_ _} hx hy ↦ Set.mem_biInter fun W hW ↦
        W.rdiv_mem (Set.mem_iInter₂.mp hx W hW) (Set.mem_iInter₂.mp hy W hW) }

@[simp, norm_cast]
theorem coe_sInf (s : Set (Subquasigroup Q)) :
    ((sInf s : Subquasigroup Q) : Set Q) = ⋂ W ∈ s, (W : Set Q) := rfl

@[simp]
theorem mem_sInf {s : Set (Subquasigroup Q)} {x : Q} :
    x ∈ sInf s ↔ ∀ W ∈ s, x ∈ W := Set.mem_iInter₂

instance : CompleteLattice (Subquasigroup Q) :=
  { completeLatticeOfInf (Subquasigroup Q) fun _ ↦
      IsGLB.of_image SetLike.coe_subset_coe isGLB_biInf with
    le := (· ≤ ·)
    lt := (· < ·)
    bot := ⊥
    bot_le := fun _ _ hx ↦ (notMem_bot _ hx).elim
    top := ⊤
    le_top := fun _ x _ ↦ mem_top x
    inf := (· ⊓ ·)
    sInf := InfSet.sInf
    le_inf := fun _ _ _ ha hb _ hx ↦ ⟨ha hx, hb hx⟩
    inf_le_left := fun _ _ _ ↦ And.left
    inf_le_right := fun _ _ _ ↦ And.right }

/-- The subquasigroup generated by a subset `S : Set Q`. -/
@[expose] def subquasigroupClosure (S : Set Q) : Subquasigroup Q :=
  sInf {W : Subquasigroup Q | S ⊆ W}

/-- Definitional unfolding of `Subquasigroup.subquasigroupClosure`. -/
theorem subquasigroupClosure_def (S : Set Q) :
    subquasigroupClosure S = sInf {W : Subquasigroup Q | S ⊆ W} := rfl

/-- Any subset `S` is contained in `subquasigroupClosure S`. -/
theorem subset_subquasigroupClosure (S : Set Q) : S ⊆ subquasigroupClosure S :=
  fun _ hx ↦ mem_sInf.mpr fun _ hW ↦ hW hx

/-- `subquasigroupClosure S` is the least subquasigroup containing `S`. -/
theorem subquasigroupClosure_minimal {S : Set Q} {W : Subquasigroup Q} (hSW : S ⊆ W) :
    subquasigroupClosure S ≤ W := sInf_le hSW

/-- Characterization of `subquasigroupClosure S ≤ W` by `S ⊆ W`. -/
@[simp]
theorem subquasigroupClosure_le {S : Set Q} {W : Subquasigroup Q} :
    subquasigroupClosure S ≤ W ↔ S ⊆ W :=
  ⟨fun h ↦ (subset_subquasigroupClosure S).trans h, subquasigroupClosure_minimal⟩

/-- If `a * a = a`, the subquasigroup generated by `{a}` is `{a}`. -/
theorem subquasigroupClosure_singleton {a : Q} (ha : a * a = a) :
    (subquasigroupClosure ({a} : Set Q) : Set Q) = {a} := by
  have hsingle : Quasigroup.IsSubquasigroup₀ ({a} : Set Q) :=
    ⟨by rintro x y rfl rfl; exact ha,
     by rintro x y rfl rfl; exact Quasigroup.ldiv_eq_iff.mpr ha,
     by rintro x y rfl rfl; exact Quasigroup.rdiv_eq_iff.mpr ha⟩
  exact Set.Subset.antisymm (subquasigroupClosure_minimal (W := ofIsSubquasigroup₀ hsingle)
    Set.Subset.rfl) (subset_subquasigroupClosure _)

/-- The closure of `{a}` equals `{a}` if and only if `a` is idempotent. -/
theorem coe_subquasigroupClosure_singleton_iff {a : Q} :
    (subquasigroupClosure ({a} : Set Q) : Set Q) = {a} ↔ a * a = a := by
  refine ⟨fun h ↦ ?_, subquasigroupClosure_singleton⟩
  have ha : a ∈ subquasigroupClosure ({a} : Set Q) :=
    subset_subquasigroupClosure ({a} : Set Q) rfl
  have haa : a * a ∈ subquasigroupClosure ({a} : Set Q) :=
    (subquasigroupClosure ({a} : Set Q)).mul_mem ha ha
  rw [← SetLike.mem_coe, h, Set.mem_singleton_iff] at haa
  exact haa

/-- The carrier of `subquasigroupClosure S` is `Set.univ` if and only if
`subquasigroupClosure S = ⊤`. -/
@[simp]
theorem coe_subquasigroupClosure_eq_univ_iff {S : Set Q} :
    (subquasigroupClosure S : Set Q) = Set.univ ↔ subquasigroupClosure S = ⊤ := by
  rw [← coe_top (Q := Q), SetLike.coe_set_eq]

/-- Every subquasigroup `W` of a quasigroup `Q` inherits a canonical `Quasigroup` structure. -/
instance instQuasigroup (W : Subquasigroup Q) : Quasigroup W where
  mul x y := ⟨x.val * y.val, W.mul_mem x.property y.property⟩
  ldiv x y := ⟨Quasigroup.ldiv x.val y.val, W.ldiv_mem x.property y.property⟩
  rdiv x y := ⟨Quasigroup.rdiv x.val y.val, W.rdiv_mem x.property y.property⟩
  mul_ldiv_cancel x y := Subtype.ext (Quasigroup.mul_ldiv_cancel x.val y.val)
  ldiv_mul_cancel x y := Subtype.ext (Quasigroup.ldiv_mul_cancel x.val y.val)
  rdiv_mul_cancel x y := Subtype.ext (Quasigroup.rdiv_mul_cancel x.val y.val)
  mul_rdiv_cancel x y := Subtype.ext (Quasigroup.mul_rdiv_cancel x.val y.val)

/-- The `Quasigroup` structure on `Subquasigroup.ofIsSubquasigroup hS` coincides with
`hS.quasigroup` from `PaperLib.Algebra.Loop.Parastrophe`. -/
theorem instQuasigroup_ofIsSubquasigroup_eq {S : Set Q} (hS : Quasigroup.IsSubquasigroup Q S) :
    (instQuasigroup (ofIsSubquasigroup hS) : Quasigroup S) = hS.quasigroup := rfl

@[simp]
theorem coe_mul {W : Subquasigroup Q} (x y : W) : ((x * y : W) : Q) = x.val * y.val := rfl

@[simp]
theorem coe_ldiv {W : Subquasigroup Q} (x y : W) :
    ((Quasigroup.ldiv x y : W) : Q) = Quasigroup.ldiv x.val y.val := rfl

@[simp]
theorem coe_rdiv {W : Subquasigroup Q} (x y : W) :
    ((Quasigroup.rdiv x y : W) : Q) = Quasigroup.rdiv x.val y.val := rfl

end Lattice

section WallBound

variable {Q : Type*} [Quasigroup Q]

/-- Wall's (1957) bound: every proper subquasigroup `W` of a finite quasigroup `Q` has
`2 * |W| ≤ |Q|`. -/
theorem two_mul_ncard_le [Finite Q] {W : Subquasigroup Q} (hW : W ≠ ⊤) :
    2 * (W : Set Q).ncard ≤ Nat.card Q := by
  have hne : (W : Set Q) ≠ Set.univ := fun h ↦
    hW (SetLike.coe_injective (h.trans coe_top.symm))
  obtain ⟨b, hb⟩ : ∃ b : Q, b ∉ W := by
    by_contra h
    push Not at h
    exact hne (Set.eq_univ_iff_forall.mpr h)
  let bW : Set Q := (fun w ↦ b * w) '' (W : Set Q)
  have hdisj : Disjoint (W : Set Q) bW := by
    rw [Set.disjoint_left]
    rintro x hx ⟨w, hw, rfl⟩
    exact hb (Quasigroup.mul_rdiv_cancel b w ▸ W.rdiv_mem hx hw)
  have hcard_bW : bW.ncard = (W : Set Q).ncard :=
    Set.ncard_image_of_injective (W : Set Q) (Quasigroup.leftMulPerm b).injective
  have hunion : ((W : Set Q) ∪ bW).ncard = 2 * (W : Set Q).ncard := by
    rw [Set.ncard_union_eq hdisj, hcard_bW, two_mul]
  calc
    2 * (W : Set Q).ncard = ((W : Set Q) ∪ bW).ncard := hunion.symm
    _ ≤ (Set.univ : Set Q).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = Nat.card Q := Set.ncard_univ Q

/-- Wall's (1957) bound in division form: `|W| ≤ |Q| / 2` for every proper subquasigroup `W`
of a finite quasigroup `Q`. -/
theorem ncard_le_half [Finite Q] {W : Subquasigroup Q} (hW : W ≠ ⊤) :
    (W : Set Q).ncard ≤ Nat.card Q / 2 :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact two_mul_ncard_le hW)

/-- Wall's (1957) bound in `Fintype.card` form. -/
theorem two_mul_card_le [Fintype Q] (W : Subquasigroup Q) [Fintype W] (hW : W ≠ ⊤) :
    2 * Fintype.card W ≤ Fintype.card Q := by
  have h1 : Fintype.card W = (W : Set Q).ncard := Set.fintypeCard_eq_ncard (W : Set Q)
  rw [h1, ← Nat.card_eq_fintype_card]
  exact two_mul_ncard_le hW

/-- Wall's (1957) bound in `Fintype.card` division form. -/
theorem card_le_half [Fintype Q] (W : Subquasigroup Q) [Fintype W] (hW : W ≠ ⊤) :
    Fintype.card W ≤ Fintype.card Q / 2 :=
  (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact two_mul_card_le W hW)

end WallBound

end Subquasigroup

/-! ### Quasigroup Multiplication Group and Inner Multiplication Group -/

section MulGroup

/-- The multiplication group `Mlt(Q)` of a quasigroup `Q`, generated inside `Equiv.Perm Q` by
all left and right multiplication permutations. -/
@[expose] def mulGroup (Q : Type*) [Quasigroup Q] : Subgroup (Equiv.Perm Q) :=
  Subgroup.closure (Set.range leftMulPerm ∪ Set.range rightMulPerm)

/-- Definitional unfolding of `Quasigroup.mulGroup`. -/
theorem mulGroup_def (Q : Type*) [Quasigroup Q] :
    mulGroup Q = Subgroup.closure (Set.range leftMulPerm ∪ Set.range rightMulPerm) := rfl

/-- Every left multiplication permutation lies in `Quasigroup.mulGroup Q`. -/
theorem leftMulPerm_mem_mulGroup {Q : Type*} [Quasigroup Q] (x : Q) :
    leftMulPerm x ∈ mulGroup Q := Subgroup.subset_closure (Or.inl ⟨x, rfl⟩)

/-- Every right multiplication permutation lies in `Quasigroup.mulGroup Q`. -/
theorem rightMulPerm_mem_mulGroup {Q : Type*} [Quasigroup Q] (x : Q) :
    rightMulPerm x ∈ mulGroup Q := Subgroup.subset_closure (Or.inr ⟨x, rfl⟩)

/-- For any loop `L`, `Quasigroup.mulGroup L` coincides with `Loop.mulGroup L`. -/
theorem mulGroup_eq_loop_mulGroup (L : Type*) [Loop L] :
    Quasigroup.mulGroup L = Loop.mulGroup L := rfl

/-- The multiplication group `Quasigroup.mulGroup Q` acts pretransitively on `Q`. -/
instance instIsPretransitiveMulGroup (Q : Type*) [Quasigroup Q] :
    MulAction.IsPretransitive (mulGroup Q) Q where
  exists_smul_eq a b :=
    ⟨⟨rightMulPerm (ldiv a b), rightMulPerm_mem_mulGroup (ldiv a b)⟩, mul_ldiv_cancel a b⟩

/-- The inner multiplication group of a quasigroup `Q`, generated by quotients
`L_x L_y⁻¹` and `R_x R_y⁻¹` of left and right multiplication permutations. -/
@[expose] def innerMulGroup (Q : Type*) [Quasigroup Q] : Subgroup (Equiv.Perm Q) :=
  Subgroup.closure {g : Equiv.Perm Q |
    (∃ x y : Q, g = leftMulPerm x * (leftMulPerm y)⁻¹) ∨
    (∃ x y : Q, g = rightMulPerm x * (rightMulPerm y)⁻¹)}

/-- Definitional unfolding of `Quasigroup.innerMulGroup`. -/
theorem innerMulGroup_def (Q : Type*) [Quasigroup Q] :
    innerMulGroup Q = Subgroup.closure {g : Equiv.Perm Q |
      (∃ x y : Q, g = leftMulPerm x * (leftMulPerm y)⁻¹) ∨
      (∃ x y : Q, g = rightMulPerm x * (rightMulPerm y)⁻¹)} := rfl

/-- `Quasigroup.innerMulGroup Q` is a subgroup of `Quasigroup.mulGroup Q`. -/
theorem innerMulGroup_le_mulGroup (Q : Type*) [Quasigroup Q] :
    innerMulGroup Q ≤ mulGroup Q := by
  refine (Subgroup.closure_le _).mpr ?_
  rintro g (⟨x, y, rfl⟩ | ⟨x, y, rfl⟩)
  · exact mul_mem (leftMulPerm_mem_mulGroup x) (inv_mem (leftMulPerm_mem_mulGroup y))
  · exact mul_mem (rightMulPerm_mem_mulGroup x) (inv_mem (rightMulPerm_mem_mulGroup y))

/-- Every `leftMulPerm x * (leftMulPerm y)⁻¹` lies in `Quasigroup.innerMulGroup Q`. -/
theorem leftMulPerm_mul_inv_mem_innerMulGroup {Q : Type*} [Quasigroup Q] (x y : Q) :
    leftMulPerm x * (leftMulPerm y)⁻¹ ∈ innerMulGroup Q :=
  Subgroup.subset_closure (Or.inl ⟨x, y, rfl⟩)

/-- Every `rightMulPerm x * (rightMulPerm y)⁻¹` lies in `Quasigroup.innerMulGroup Q`. -/
theorem rightMulPerm_mul_inv_mem_innerMulGroup {Q : Type*} [Quasigroup Q] (x y : Q) :
    rightMulPerm x * (rightMulPerm y)⁻¹ ∈ innerMulGroup Q :=
  Subgroup.subset_closure (Or.inr ⟨x, y, rfl⟩)

end MulGroup

/-! ### Latin Square and Isotopy Bridge -/

section Isotopy

/-- The multiplication table of a quasigroup `Q` packaged as a `LatinSquare Q`. -/
@[expose] def toLatinSquare (Q : Type*) [Quasigroup Q] : LatinSquare Q where
  toFun x y := x * y
  row_bijective x := (leftMulPerm x).bijective
  col_bijective y := (rightMulPerm y).bijective

/-- Definitional unfolding of `Quasigroup.toLatinSquare`. -/
theorem toLatinSquare_def (Q : Type*) [Quasigroup Q] :
    toLatinSquare Q =
      ⟨fun x y ↦ x * y, fun x ↦ (leftMulPerm x).bijective,
        fun y ↦ (rightMulPerm y).bijective⟩ := rfl

/-- Evaluating `Quasigroup.toLatinSquare Q` at `(x, y)` returns `x * y`. -/
@[simp, grind =]
theorem toLatinSquare_apply (Q : Type*) [Quasigroup Q] (x y : Q) :
    toLatinSquare Q x y = x * y := rfl

/-- Left division in `Quasigroup.toLatinSquare Q` agrees with `Quasigroup.ldiv`. -/
@[simp, grind =]
theorem toLatinSquare_ldiv (Q : Type*) [Quasigroup Q] (x y : Q) :
    (toLatinSquare Q).ldiv x y = ldiv x y :=
  LatinSquare.ldiv_eq_iff.mpr (mul_ldiv_cancel x y)

/-- Right division in `Quasigroup.toLatinSquare Q` agrees with `Quasigroup.rdiv`. -/
@[simp, grind =]
theorem toLatinSquare_rdiv (Q : Type*) [Quasigroup Q] (x y : Q) :
    (toLatinSquare Q).rdiv x y = rdiv x y :=
  LatinSquare.rdiv_eq_iff.mpr (rdiv_mul_cancel x y)

/-- The multiplication table of a loop `L` is reduced at `1`. -/
theorem toLatinSquare_isReducedAt_one (L : Type*) [Loop L] :
    (toLatinSquare L).IsReducedAt (1 : L) := ⟨one_mul, mul_one⟩

/-- Equip the carrier `α` of a `LatinSquare α` with a `Quasigroup α` structure. -/
@[expose, instance_reducible]
noncomputable def ofLatinSquare {α : Type*} (L : LatinSquare α) : Quasigroup α where
  mul := L
  ldiv := L.ldiv
  rdiv := L.rdiv
  mul_ldiv_cancel := L.apply_ldiv
  ldiv_mul_cancel := L.ldiv_apply
  rdiv_mul_cancel := L.apply_rdiv
  mul_rdiv_cancel := L.rdiv_apply

/-- An isotopism between quasigroups `Q₁` and `Q₂` is a triple of bijections
`(rowEquiv, colEquiv, symEquiv)` satisfying `symEquiv (x * y) = rowEquiv x * colEquiv y`. -/
@[ext]
structure Isotopism (Q₁ Q₂ : Type*) [Quasigroup Q₁] [Quasigroup Q₂] where
  /-- Bijection on left factors (rows). -/
  rowEquiv : Q₁ ≃ Q₂
  /-- Bijection on right factors (columns). -/
  colEquiv : Q₁ ≃ Q₂
  /-- Bijection on products (symbols). -/
  symEquiv : Q₁ ≃ Q₂
  /-- Intertwining compatibility `symEquiv (x * y) = rowEquiv x * colEquiv y`. -/
  map_apply : ∀ x y : Q₁, symEquiv (x * y) = rowEquiv x * colEquiv y

namespace Isotopism

/-- Identity isotopism on a quasigroup `Q`. -/
@[expose] def refl (Q : Type*) [Quasigroup Q] : Isotopism Q Q :=
  ⟨Equiv.refl Q, Equiv.refl Q, Equiv.refl Q, fun _ _ ↦ rfl⟩

/-- Inverse of an isotopism between quasigroups. -/
@[expose] def symm {Q₁ Q₂ : Type*} [Quasigroup Q₁] [Quasigroup Q₂] (φ : Isotopism Q₁ Q₂) :
    Isotopism Q₂ Q₁ where
  rowEquiv := φ.rowEquiv.symm
  colEquiv := φ.colEquiv.symm
  symEquiv := φ.symEquiv.symm
  map_apply x y := by
    rw [Equiv.symm_apply_eq, φ.map_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- Composition of isotopisms between quasigroups. -/
@[expose] def trans {Q₁ Q₂ Q₃ : Type*} [Quasigroup Q₁] [Quasigroup Q₂] [Quasigroup Q₃]
    (φ : Isotopism Q₁ Q₂) (ψ : Isotopism Q₂ Q₃) : Isotopism Q₁ Q₃ :=
  ⟨φ.rowEquiv.trans ψ.rowEquiv, φ.colEquiv.trans ψ.colEquiv, φ.symEquiv.trans ψ.symEquiv,
    fun x y ↦ by simp only [Equiv.trans_apply, φ.map_apply, ψ.map_apply]⟩

/-- Equivalence between quasigroup isotopisms `Isotopism Q₁ Q₂` and Latin square isotopisms
`LatinSquare.Isotopism (toLatinSquare Q₁) (toLatinSquare Q₂)`. -/
@[expose] def toLatinSquareEquiv {Q₁ Q₂ : Type*} [Quasigroup Q₁] [Quasigroup Q₂] :
    Isotopism Q₁ Q₂ ≃ LatinSquare.Isotopism (toLatinSquare Q₁) (toLatinSquare Q₂) where
  toFun φ := ⟨φ.rowEquiv, φ.colEquiv, φ.symEquiv, φ.map_apply⟩
  invFun ψ := ⟨ψ.rowEquiv, ψ.colEquiv, ψ.symEquiv, ψ.map_apply⟩
  left_inv φ := by cases φ; rfl
  right_inv ψ := by cases ψ; rfl

end Isotopism

/-- Two quasigroups `Q₁` and `Q₂` are isotopic when there exists an isotopism between them. -/
def Isotopic (Q₁ Q₂ : Type*) [Quasigroup Q₁] [Quasigroup Q₂] : Prop :=
  Nonempty (Isotopism Q₁ Q₂)

/-- Characterization of `Quasigroup.Isotopic Q₁ Q₂` by nonemptiness of `Isotopism Q₁ Q₂`. -/
@[simp, grind =]
theorem isotopic_iff {Q₁ Q₂ : Type*} [Quasigroup Q₁] [Quasigroup Q₂] :
    Isotopic Q₁ Q₂ ↔ Nonempty (Isotopism Q₁ Q₂) := Iff.rfl

/-- Quasigroup isotopy is reflexive. -/
theorem Isotopic.refl (Q : Type*) [Quasigroup Q] : Isotopic Q Q := ⟨Isotopism.refl Q⟩

/-- Quasigroup isotopy is symmetric. -/
theorem Isotopic.symm {Q₁ Q₂ : Type*} [Quasigroup Q₁] [Quasigroup Q₂]
    (h : Isotopic Q₁ Q₂) : Isotopic Q₂ Q₁ := h.map Isotopism.symm

/-- Quasigroup isotopy is transitive. -/
theorem Isotopic.trans {Q₁ Q₂ Q₃ : Type*} [Quasigroup Q₁] [Quasigroup Q₂] [Quasigroup Q₃]
    (h₁₂ : Isotopic Q₁ Q₂) (h₂₃ : Isotopic Q₂ Q₃) : Isotopic Q₁ Q₃ :=
  Nonempty.map2 Isotopism.trans h₁₂ h₂₃

/-- Two quasigroups are isotopic if and only if their multiplication Latin squares are isotopic. -/
theorem isotopic_iff_latinSquare {Q₁ Q₂ : Type*} [Quasigroup Q₁] [Quasigroup Q₂] :
    Isotopic Q₁ Q₂ ↔ (toLatinSquare Q₁).Isotopic (toLatinSquare Q₂) :=
  Equiv.nonempty_congr Isotopism.toLatinSquareEquiv

/-- The principal/general isotope quasigroup structure on `Q` induced by permutations
`(π₁, π₂, π)`, with multiplication `x * y = π (π₁.symm x * π₂.symm y)`. -/
@[expose, instance_reducible]
def isotopicMap (Q : Type*) [Quasigroup Q] (π₁ π₂ π : Equiv.Perm Q) : Quasigroup Q where
  mul x y := π (π₁.symm x * π₂.symm y)
  ldiv x z := π₂ (ldiv (π₁.symm x) (π.symm z))
  rdiv z y := π₁ (rdiv (π.symm z) (π₂.symm y))
  mul_ldiv_cancel x z := by
    change π (π₁.symm x * π₂.symm (π₂ (ldiv (π₁.symm x) (π.symm z)))) = z
    simp only [Equiv.symm_apply_apply, mul_ldiv_cancel, Equiv.apply_symm_apply]
  ldiv_mul_cancel x y := by
    change π₂ (ldiv (π₁.symm x) (π.symm (π (π₁.symm x * π₂.symm y)))) = y
    simp only [Equiv.symm_apply_apply, ldiv_mul_cancel, Equiv.apply_symm_apply]
  rdiv_mul_cancel z y := by
    change π (π₁.symm (π₁ (rdiv (π.symm z) (π₂.symm y))) * π₂.symm y) = z
    simp only [Equiv.symm_apply_apply, rdiv_mul_cancel, Equiv.apply_symm_apply]
  mul_rdiv_cancel x y := by
    change π₁ (rdiv (π.symm (π (π₁.symm x * π₂.symm y))) (π₂.symm y)) = x
    simp only [Equiv.symm_apply_apply, mul_rdiv_cancel, Equiv.apply_symm_apply]

/-- The Latin square of `isotopicMap Q π₁ π₂ π` equals `(toLatinSquare Q).isotopicMap π₁ π₂ π`. -/
theorem toLatinSquare_isotopicMap (Q : Type*) [Quasigroup Q] (π₁ π₂ π : Equiv.Perm Q) :
    @toLatinSquare Q (isotopicMap Q π₁ π₂ π) = (toLatinSquare Q).isotopicMap π₁ π₂ π := rfl

/-- Type wrapper carrying the isotopic quasigroup operation `x * y = π (π₁.symm x * π₂.symm y)`
on `Q` without typeclass synthesis conflict with `[Quasigroup Q]`. -/
@[ext]
structure Isotope (Q : Type*) [Quasigroup Q] (π₁ π₂ π : Equiv.Perm Q) where
  /-- Underlying element of `Q`. -/
  val : Q

namespace Isotope

/-- Canonical bijection between `Isotope Q π₁ π₂ π` and `Q`. -/
@[expose] def equiv (Q : Type*) [Quasigroup Q] (π₁ π₂ π : Equiv.Perm Q) :
    Isotope Q π₁ π₂ π ≃ Q where
  toFun := Isotope.val
  invFun := Isotope.mk
  left_inv _ := rfl
  right_inv _ := rfl

section Ops

variable {Q : Type*} [Quasigroup Q] {π₁ π₂ π : Equiv.Perm Q}

@[simp]
theorem val_mk (x : Q) : (⟨x⟩ : Isotope Q π₁ π₂ π).val = x := rfl

@[simp, grind =]
theorem equiv_apply (x : Isotope Q π₁ π₂ π) : equiv Q π₁ π₂ π x = x.val := rfl

@[simp, grind =]
theorem equiv_symm_apply (x : Q) : (equiv Q π₁ π₂ π).symm x = ⟨x⟩ := rfl

instance instNontrivial [Nontrivial Q] : Nontrivial (Isotope Q π₁ π₂ π) :=
  (equiv Q π₁ π₂ π).symm.injective.nontrivial

instance instQuasigroup : Quasigroup (Isotope Q π₁ π₂ π) where
  mul x y := ⟨π (π₁.symm x.val * π₂.symm y.val)⟩
  ldiv x z := ⟨π₂ (ldiv (π₁.symm x.val) (π.symm z.val))⟩
  rdiv z y := ⟨π₁ (rdiv (π.symm z.val) (π₂.symm y.val))⟩
  mul_ldiv_cancel x z := Isotope.ext (by
    change π (π₁.symm x.val * π₂.symm (π₂ (ldiv (π₁.symm x.val) (π.symm z.val)))) = z.val
    simp only [Equiv.symm_apply_apply, mul_ldiv_cancel, Equiv.apply_symm_apply])
  ldiv_mul_cancel x y := Isotope.ext (by
    change π₂ (ldiv (π₁.symm x.val) (π.symm (π (π₁.symm x.val * π₂.symm y.val)))) = y.val
    simp only [Equiv.symm_apply_apply, ldiv_mul_cancel, Equiv.apply_symm_apply])
  rdiv_mul_cancel z y := Isotope.ext (by
    change π (π₁.symm (π₁ (rdiv (π.symm z.val) (π₂.symm y.val))) * π₂.symm y.val) = z.val
    simp only [Equiv.symm_apply_apply, rdiv_mul_cancel, Equiv.apply_symm_apply])
  mul_rdiv_cancel x y := Isotope.ext (by
    change π₁ (rdiv (π.symm (π (π₁.symm x.val * π₂.symm y.val))) (π₂.symm y.val)) = x.val
    simp only [Equiv.symm_apply_apply, mul_rdiv_cancel, Equiv.apply_symm_apply])

@[simp, grind =]
theorem mul_val (x y : Isotope Q π₁ π₂ π) :
    (x * y).val = π (π₁.symm x.val * π₂.symm y.val) := rfl

@[simp, grind =]
theorem ldiv_val (x z : Isotope Q π₁ π₂ π) :
    (ldiv x z).val = π₂ (ldiv (π₁.symm x.val) (π.symm z.val)) := rfl

@[simp, grind =]
theorem rdiv_val (z y : Isotope Q π₁ π₂ π) :
    (rdiv z y).val = π₁ (rdiv (π.symm z.val) (π₂.symm y.val)) := rfl

/-- The Latin square table of `Isotope Q π₁ π₂ π` agrees entrywise with
`(toLatinSquare Q).isotopicMap π₁ π₂ π`. -/
theorem toLatinSquare_eq_isotopicMap (x y : Isotope Q π₁ π₂ π) :
    (toLatinSquare (Isotope Q π₁ π₂ π) x y).val =
      (toLatinSquare Q).isotopicMap π₁ π₂ π x.val y.val := rfl

end Ops

/-- Canonical isotopism from `Q` to `Isotope Q π₁ π₂ π`. -/
@[expose] def isotopism (Q : Type*) [Quasigroup Q] (π₁ π₂ π : Equiv.Perm Q) :
    Isotopism Q (Isotope Q π₁ π₂ π) where
  rowEquiv := π₁.trans (equiv Q π₁ π₂ π).symm
  colEquiv := π₂.trans (equiv Q π₁ π₂ π).symm
  symEquiv := π.trans (equiv Q π₁ π₂ π).symm
  map_apply x y := Isotope.ext (by
    change π (x * y) = π (π₁.symm (π₁ x) * π₂.symm (π₂ y))
    simp only [Equiv.symm_apply_apply])

/-- Every `Isotope Q π₁ π₂ π` is isotopic to `Q`. -/
theorem isotopic (Q : Type*) [Quasigroup Q] (π₁ π₂ π : Equiv.Perm Q) :
    Isotopic Q (Isotope Q π₁ π₂ π) := ⟨isotopism Q π₁ π₂ π⟩

end Isotope

end Isotopy

/-! ### Quasigroup Congruences, Phillips--Smith Prop. 1, and Order-4 Characterization -/

/-- A congruence on a quasigroup `Q`: an equivalence relation compatible with multiplication,
left division, and right division. -/
structure Congruence (Q : Type*) [Quasigroup Q] extends Setoid Q where
  /-- Compatibility with multiplication. -/
  mul_equiv' : ∀ {x₁ x₂ y₁ y₂ : Q}, r x₁ x₂ → r y₁ y₂ → r (x₁ * y₁) (x₂ * y₂)
  /-- Compatibility with left division. -/
  ldiv_equiv' : ∀ {x₁ x₂ y₁ y₂ : Q}, r x₁ x₂ → r y₁ y₂ → r (ldiv x₁ y₁) (ldiv x₂ y₂)
  /-- Compatibility with right division. -/
  rdiv_equiv' : ∀ {x₁ x₂ y₁ y₂ : Q}, r x₁ x₂ → r y₁ y₂ → r (rdiv x₁ y₁) (rdiv x₂ y₂)

namespace Congruence

section Basic

variable {Q : Type*} [Quasigroup Q]

instance : FunLike (Congruence Q) Q (Q → Prop) where
  coe c := c.r
  coe_injective c₁ c₂ h := by
    cases c₁ with
    | mk s₁ _ _ _ =>
      cases c₂ with
      | mk s₂ _ _ _ =>
        congr
        exact Setoid.ext fun x y ↦ iff_of_eq (congrFun (congrFun h x) y)

/-- Two congruences are equal if and only if they relate the same pairs of elements. -/
@[ext]
theorem ext {c₁ c₂ : Congruence Q} (h : ∀ x y : Q, c₁ x y ↔ c₂ x y) : c₁ = c₂ :=
  DFunLike.ext' (funext fun x ↦ funext fun y ↦ propext (h x y))

/-- Reflexivity of a quasigroup congruence. -/
protected theorem refl (c : Congruence Q) (x : Q) : c x x := c.iseqv.refl x

/-- Symmetry of a quasigroup congruence. -/
protected theorem symm (c : Congruence Q) {x y : Q} (h : c x y) : c y x := c.iseqv.symm h

/-- Transitivity of a quasigroup congruence. -/
protected theorem trans (c : Congruence Q) {x y z : Q} (hxy : c x y) (hyz : c y z) : c x z :=
  c.iseqv.trans hxy hyz

/-- Compatibility of a congruence with multiplication. -/
protected theorem mul_equiv (c : Congruence Q) {x₁ x₂ y₁ y₂ : Q}
    (hx : c x₁ x₂) (hy : c y₁ y₂) : c (x₁ * y₁) (x₂ * y₂) := c.mul_equiv' hx hy

/-- Compatibility of a congruence with left division. -/
protected theorem ldiv_equiv (c : Congruence Q) {x₁ x₂ y₁ y₂ : Q}
    (hx : c x₁ x₂) (hy : c y₁ y₂) : c (ldiv x₁ y₁) (ldiv x₂ y₂) := c.ldiv_equiv' hx hy

/-- Compatibility of a congruence with right division. -/
protected theorem rdiv_equiv (c : Congruence Q) {x₁ x₂ y₁ y₂ : Q}
    (hx : c x₁ x₂) (hy : c y₁ y₂) : c (rdiv x₁ y₁) (rdiv x₂ y₂) := c.rdiv_equiv' hx hy

instance : PartialOrder (Congruence Q) where
  le c₁ c₂ := ∀ ⦃x y : Q⦄, c₁ x y → c₂ x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h₁₂ h₂₃ _ _ h := h₂₃ (h₁₂ h)
  le_antisymm _ _ h₁₂ h₂₁ := ext fun _ _ ↦ ⟨@h₁₂ _ _, @h₂₁ _ _⟩

instance : Bot (Congruence Q) where
  bot :=
    { r := (· = ·)
      iseqv := eq_equivalence
      mul_equiv' := fun hx hy ↦ congrArg₂ (· * ·) hx hy
      ldiv_equiv' := fun hx hy ↦ congrArg₂ ldiv hx hy
      rdiv_equiv' := fun hx hy ↦ congrArg₂ rdiv hx hy }

instance : Top (Congruence Q) where
  top :=
    { r := fun _ _ ↦ True
      iseqv := ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
      mul_equiv' := fun _ _ ↦ trivial
      ldiv_equiv' := fun _ _ ↦ trivial
      rdiv_equiv' := fun _ _ ↦ trivial }

instance : Inhabited (Congruence Q) := ⟨⊥⟩

@[simp]
theorem bot_apply (x y : Q) : (⊥ : Congruence Q) x y ↔ x = y := Iff.rfl

@[simp]
theorem top_apply (x y : Q) : (⊤ : Congruence Q) x y ↔ True := Iff.rfl

instance : Min (Congruence Q) where
  min c₁ c₂ :=
    { r := fun x y ↦ c₁ x y ∧ c₂ x y
      iseqv := ⟨fun x ↦ ⟨c₁.refl x, c₂.refl x⟩,
        fun h ↦ ⟨c₁.symm h.1, c₂.symm h.2⟩,
        fun h₁ h₂ ↦ ⟨c₁.trans h₁.1 h₂.1, c₂.trans h₁.2 h₂.2⟩⟩
      mul_equiv' := fun hx hy ↦ ⟨c₁.mul_equiv hx.1 hy.1, c₂.mul_equiv hx.2 hy.2⟩
      ldiv_equiv' := fun hx hy ↦ ⟨c₁.ldiv_equiv hx.1 hy.1, c₂.ldiv_equiv hx.2 hy.2⟩
      rdiv_equiv' := fun hx hy ↦ ⟨c₁.rdiv_equiv hx.1 hy.1, c₂.rdiv_equiv hx.2 hy.2⟩ }

@[simp]
theorem inf_apply (c₁ c₂ : Congruence Q) (x y : Q) :
    (c₁ ⊓ c₂) x y ↔ c₁ x y ∧ c₂ x y := Iff.rfl

instance : InfSet (Congruence Q) where
  sInf S :=
    { r := fun x y ↦ ∀ c ∈ S, c x y
      iseqv := ⟨fun x c _ ↦ c.refl x, fun h c hc ↦ c.symm (h c hc),
        fun h₁ h₂ c hc ↦ c.trans (h₁ c hc) (h₂ c hc)⟩
      mul_equiv' := fun hx hy c hc ↦ c.mul_equiv (hx c hc) (hy c hc)
      ldiv_equiv' := fun hx hy c hc ↦ c.ldiv_equiv (hx c hc) (hy c hc)
      rdiv_equiv' := fun hx hy c hc ↦ c.rdiv_equiv (hx c hc) (hy c hc) }

@[simp]
theorem sInf_apply (S : Set (Congruence Q)) (x y : Q) :
    (sInf S) x y ↔ ∀ c ∈ S, c x y := Iff.rfl

instance : CompleteLattice (Congruence Q) :=
  { completeLatticeOfInf (Congruence Q) (fun _ ↦
      ⟨fun c hc _ _ h ↦ h c hc, fun _ hc _ _ h _ hd ↦ hc hd h⟩) with
    le := (· ≤ ·)
    lt := (· < ·)
    bot := ⊥
    bot_le := fun c _ _ h ↦ h ▸ c.refl _
    top := ⊤
    le_top := fun _ _ _ _ ↦ trivial
    inf := (· ⊓ ·)
    sInf := InfSet.sInf
    le_inf := fun _ _ _ ha hb _ _ h ↦ ⟨ha h, hb h⟩
    inf_le_left := fun _ _ _ _ h ↦ h.1
    inf_le_right := fun _ _ _ _ h ↦ h.2 }

/-- On a finite quasigroup, any equivalence relation compatible with multiplication is
automatically compatible with `ldiv` and `rdiv`, and hence defines a `Congruence Q`. -/
@[expose] def ofMulFinite [Finite Q] (s : Setoid Q)
    (hmul : ∀ {x₁ x₂ y₁ y₂ : Q}, s.r x₁ x₂ → s.r y₁ y₂ → s.r (x₁ * y₁) (x₂ * y₂)) :
    Congruence Q where
  toSetoid := s
  mul_equiv' := hmul
  ldiv_equiv' := by
    have hfin : Finite (_root_.Quotient s) :=
      Finite.of_surjective (_root_.Quotient.mk s) _root_.Quotient.mk_surjective
    have hcancel : ∀ a x y : Q, s.r (a * x) (a * y) → s.r x y := by
      intro a x y haxy
      let f : _root_.Quotient s → _root_.Quotient s :=
        _root_.Quotient.lift (fun z ↦ _root_.Quotient.mk s (a * z))
          (fun _ _ h ↦ _root_.Quotient.sound (hmul (s.refl a) h))
      have hf_surj : Function.Surjective f := fun q ↦ _root_.Quotient.inductionOn q fun z ↦
        ⟨_root_.Quotient.mk s (ldiv a z), by
          change _root_.Quotient.mk s (a * ldiv a z) = _root_.Quotient.mk s z
          rw [mul_ldiv_cancel]⟩
      exact _root_.Quotient.exact
        ((Finite.surjective_iff_bijective.mp hf_surj).1 (_root_.Quotient.sound haxy))
    intro x₁ x₂ y₁ y₂ hx hy
    apply hcancel x₂
    have h1 : s.r (x₂ * ldiv x₁ y₁) (x₁ * ldiv x₁ y₁) := hmul (s.symm hx) (s.refl _)
    rw [mul_ldiv_cancel] at h1
    have h2 : s.r y₁ (x₂ * ldiv x₂ y₂) := by rw [mul_ldiv_cancel]; exact hy
    exact s.trans h1 h2
  rdiv_equiv' := by
    have hfin : Finite (_root_.Quotient s) :=
      Finite.of_surjective (_root_.Quotient.mk s) _root_.Quotient.mk_surjective
    have hcancel : ∀ b x y : Q, s.r (x * b) (y * b) → s.r x y := by
      intro b x y hxyb
      let g : _root_.Quotient s → _root_.Quotient s :=
        _root_.Quotient.lift (fun z ↦ _root_.Quotient.mk s (z * b))
          (fun _ _ h ↦ _root_.Quotient.sound (hmul h (s.refl b)))
      have hg_surj : Function.Surjective g := fun q ↦ _root_.Quotient.inductionOn q fun z ↦
        ⟨_root_.Quotient.mk s (rdiv z b), by
          change _root_.Quotient.mk s (rdiv z b * b) = _root_.Quotient.mk s z
          rw [rdiv_mul_cancel]⟩
      exact _root_.Quotient.exact
        ((Finite.surjective_iff_bijective.mp hg_surj).1 (_root_.Quotient.sound hxyb))
    intro x₁ x₂ y₁ y₂ hx hy
    apply hcancel y₂
    have h1 : s.r (rdiv x₁ y₁ * y₂) (rdiv x₁ y₁ * y₁) := hmul (s.refl _) (s.symm hy)
    rw [rdiv_mul_cancel] at h1
    have h2 : s.r x₁ (rdiv x₂ y₂ * y₂) := by rw [rdiv_mul_cancel]; exact hx
    exact s.trans h1 h2

private theorem mulGroup_preserves (c : Congruence Q) :
    ∀ g ∈ mulGroup Q, (∀ x y : Q, c x y → c (g x) (g y)) ∧
      (∀ x y : Q, c x y → c (g⁻¹ x) (g⁻¹ y)) := by
  intro g hg
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · rintro _ (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact ⟨fun _ _ h ↦ c.mul_equiv (c.refl z) h, fun _ _ h ↦ c.ldiv_equiv (c.refl z) h⟩
    · exact ⟨fun _ _ h ↦ c.mul_equiv h (c.refl z), fun _ _ h ↦ c.rdiv_equiv h (c.refl z)⟩
  · exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩
  · rintro g₁ g₂ _ _ ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩
    exact ⟨fun x y h ↦ h₁ _ _ (h₂ x y h), fun x y h ↦ h₂' _ _ (h₁' x y h)⟩
  · rintro g _ ⟨h, h'⟩
    exact ⟨h', h⟩

private theorem smul_class_eq (c : Congruence Q) (a : Q) (g : mulGroup Q) :
    g • {x : Q | c a x} = {y : Q | c (g • a) y} := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  have h1 := (mulGroup_preserves c g.val g.property).1 a (g.val⁻¹ y)
  have h2 := (mulGroup_preserves c g.val g.property).2 (g.val a) y
  change c a (g.val⁻¹ y) ↔ c (g.val a) y
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1' := h1 h
    have hinv : g.val (g.val⁻¹ y) = y := g.val.apply_symm_apply y
    rwa [hinv] at h1'
  · have h2' := h2 h
    have hinv : g.val⁻¹ (g.val a) = a := g.val.symm_apply_apply a
    rwa [hinv] at h2'

/-- Phillips--Smith (1999), Proposition 1 (block part): every congruence class `{x | c a x}` is
a block for the action of `Quasigroup.mulGroup Q` on `Q`. -/
theorem isBlock_mulGroup (c : Congruence Q) (a : Q) :
    MulAction.IsBlock (mulGroup Q) {x : Q | c a x} := by
  rw [MulAction.isBlock_iff_smul_eq_smul_or_disjoint]
  intro g₁ g₂
  rw [smul_class_eq c a g₁, smul_class_eq c a g₂]
  by_cases h : c (g₁ • a) (g₂ • a)
  · left
    ext y
    exact ⟨fun hy ↦ c.trans (c.symm h) hy, fun hy ↦ c.trans h hy⟩
  · right
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    exact h (c.trans hy₁ (c.symm hy₂))

/-- The quotient of a quasigroup `Q` by a congruence `c` carries a canonical `Quasigroup`
structure. -/
@[expose, instance_reducible]
def quotientQuasigroup (c : Congruence Q) : Quasigroup (_root_.Quotient c.toSetoid) where
  mul := _root_.Quotient.lift₂ (fun x y ↦ _root_.Quotient.mk c.toSetoid (x * y))
    (fun _ _ _ _ hx hy ↦ _root_.Quotient.sound (c.mul_equiv hx hy))
  ldiv := _root_.Quotient.lift₂ (fun x y ↦ _root_.Quotient.mk c.toSetoid (ldiv x y))
    (fun _ _ _ _ hx hy ↦ _root_.Quotient.sound (c.ldiv_equiv hx hy))
  rdiv := _root_.Quotient.lift₂ (fun x y ↦ _root_.Quotient.mk c.toSetoid (rdiv x y))
    (fun _ _ _ _ hx hy ↦ _root_.Quotient.sound (c.rdiv_equiv hx hy))
  mul_ldiv_cancel := _root_.Quotient.ind₂ fun x y ↦
    congrArg (_root_.Quotient.mk c.toSetoid) (mul_ldiv_cancel x y)
  ldiv_mul_cancel := _root_.Quotient.ind₂ fun x y ↦
    congrArg (_root_.Quotient.mk c.toSetoid) (ldiv_mul_cancel x y)
  rdiv_mul_cancel := _root_.Quotient.ind₂ fun x y ↦
    congrArg (_root_.Quotient.mk c.toSetoid) (rdiv_mul_cancel x y)
  mul_rdiv_cancel := _root_.Quotient.ind₂ fun x y ↦
    congrArg (_root_.Quotient.mk c.toSetoid) (mul_rdiv_cancel x y)

end Basic

end Congruence

/-- A quasigroup `Q` is simple if it is nontrivial and has no congruences other than `⊥` and
`⊤`. -/
@[expose] def IsSimple (Q : Type*) [Quasigroup Q] : Prop :=
  Nontrivial Q ∧ ∀ c : Congruence Q, c = ⊥ ∨ c = ⊤

/-- Definitional unfolding of `Quasigroup.IsSimple`. -/
theorem isSimple_def (Q : Type*) [Quasigroup Q] :
    IsSimple Q ↔ Nontrivial Q ∧ ∀ c : Congruence Q, c = ⊥ ∨ c = ⊤ := Iff.rfl

/-- Characterization of `Quasigroup.IsSimple Q`. -/
@[simp, grind =]
theorem isSimple_iff (Q : Type*) [Quasigroup Q] :
    IsSimple Q ↔ Nontrivial Q ∧ ∀ c : Congruence Q, c = ⊥ ∨ c = ⊤ := Iff.rfl

/-- Phillips--Smith (1999), Proposition 1: if `Quasigroup.mulGroup Q` acts $2$-transitively on a
nontrivial quasigroup `Q`, then `Q` is simple. -/
theorem isSimple_of_isMultiplyPretransitive {Q : Type*} [Quasigroup Q] [Nontrivial Q]
    (h2 : MulAction.IsMultiplyPretransitive (mulGroup Q) Q 2) : IsSimple Q := by
  have hprim : MulAction.IsPreprimitive (mulGroup Q) Q :=
    MulAction.isPreprimitive_of_is_two_pretransitive h2
  refine ⟨inferInstance, fun c ↦ ?_⟩
  by_cases hc : c = ⊥
  · exact Or.inl hc
  · right
    have hex : ∃ a b : Q, a ≠ b ∧ c a b := by
      by_contra h
      push Not at h
      apply hc
      ext x y
      exact ⟨fun hxy ↦ by by_contra hne; exact h x y hne hxy, fun hxy ↦ hxy ▸ c.refl x⟩
    obtain ⟨a, b, hab, hcab⟩ := hex
    have hblock : MulAction.IsBlock (mulGroup Q) {x : Q | c a x} :=
      Congruence.isBlock_mulGroup c a
    rcases hblock.subsingleton_or_eq_univ with hsub | huniv
    · exact (hab (hsub (c.refl a) hcab)).elim
    · ext x y
      simp only [Congruence.top_apply, iff_true]
      have hax : c a x := by rw [Set.ext_iff] at huniv; exact (huniv x).mpr trivial
      have hay : c a y := by rw [Set.ext_iff] at huniv; exact (huniv y).mpr trivial
      exact c.trans (c.symm hax) hay

section OrderFour

variable {Q : Type*} [Quasigroup Q]

private lemma card_class_eq_two_of_ne [Fintype Q] (hQ : Fintype.card Q = 4)
    {c : Congruence Q} (hbot : c ≠ ⊥) (htop : c ≠ ⊤) (a : Q) :
    ({x : Q | c a x} : Set Q).ncard = 2 := by
  let B : Set Q := {x : Q | c a x}
  have hB : MulAction.IsBlock (mulGroup Q) B := Congruence.isBlock_mulGroup c a
  have hne : B.Nonempty := ⟨a, c.refl a⟩
  have hdvd : B.ncard ∣ 4 := by
    simpa only [Nat.card_eq_fintype_card, hQ] using hB.ncard_dvd_card hne
  have hpos : 0 < B.ncard := (Set.ncard_pos).mpr hne
  have hne1 : B.ncard ≠ 1 := by
    intro h1
    have hsub : B.Subsingleton := Set.ncard_le_one_iff_subsingleton.mp h1.le
    apply hbot
    ext x y
    refine ⟨fun hxy ↦ ?_, fun hxy ↦ hxy ▸ c.refl x⟩
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (mulGroup Q) a x
    have hsmul : g • B = {z : Q | c (g • a) z} := Congruence.smul_class_eq c a g
    have hcard_g : (g • B).ncard = 1 := by
      rw [← Set.image_smul, Set.ncard_image_of_injective B (MulAction.injective g), h1]
    have hsub_g : (g • B).Subsingleton := Set.ncard_le_one_iff_subsingleton.mp hcard_g.le
    rw [hsmul] at hsub_g
    exact hsub_g (c.refl (g • a)) hxy
  have hne4 : B.ncard ≠ 4 := by
    intro h4
    have huniv : B = Set.univ := Set.eq_of_subset_of_ncard_le (Set.subset_univ B)
      (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hQ, h4])
    apply htop
    ext x y
    simp only [Congruence.top_apply, iff_true]
    have hax : c a x := by rw [Set.ext_iff] at huniv; exact (huniv x).mpr trivial
    have hay : c a y := by rw [Set.ext_iff] at huniv; exact (huniv y).mpr trivial
    exact c.trans (c.symm hax) hay
  have hle : B.ncard ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  have hne3 : B.ncard ≠ 3 := fun h3 ↦ by rw [h3] at hdvd; exact absurd hdvd (by decide)
  change B.ncard = 2
  omega

/-- In a quasigroup `Q` of order `4`, every subquasigroup `W` with `1 < |W| < 4` has cardinality
`2` and is an equivalence class of a nontrivial proper congruence `c : Congruence Q`. -/
theorem Congruence.exists_congruence_of_subquasigroup_card_two [Fintype Q]
    (hQ : Fintype.card Q = 4) {W : Subquasigroup Q}
    (hW1 : 1 < (W : Set Q).ncard) (hW4 : (W : Set Q).ncard < 4) :
    ∃ c : Congruence Q, c ≠ ⊥ ∧ c ≠ ⊤ ∧
      (∀ a ∈ W, (W : Set Q) = {x : Q | c a x}) ∧ (W : Set Q).ncard = 2 := by
  have hne_top : W ≠ ⊤ := by
    intro h
    rw [h, Subquasigroup.coe_top, Set.ncard_univ, Nat.card_eq_fintype_card, hQ] at hW4
    omega
  have hle2 : (W : Set Q).ncard ≤ 2 := by
    have h2 := Subquasigroup.two_mul_ncard_le hne_top
    rw [Nat.card_eq_fintype_card, hQ] at h2
    omega
  have hcard2 : (W : Set Q).ncard = 2 := by omega
  have hcompl_mul : ∀ x y : Q, x ∉ W → y ∉ W → x * y ∈ W := by
    intro x y hx hy
    let xW : Set Q := (leftMulPerm x) '' (W : Set Q)
    have hxW_sub : xW ⊆ (W : Set Q)ᶜ := by
      rintro z ⟨w, hw, rfl⟩ hxw
      exact hx (mul_rdiv_cancel x w ▸ W.rdiv_mem hxw hw)
    have hxW_card : xW.ncard = 2 := by
      rw [Set.ncard_image_of_injective (W : Set Q) (leftMulPerm x).injective, hcard2]
    have hcompl_card : (W : Set Q)ᶜ.ncard = 2 := by
      have hsum := Set.ncard_add_ncard_compl (W : Set Q)
      rw [Nat.card_eq_fintype_card, hQ, hcard2] at hsum
      omega
    have hxW_eq : xW = (W : Set Q)ᶜ :=
      Set.eq_of_subset_of_ncard_le hxW_sub (by rw [hxW_card, hcompl_card])
    by_contra hxy
    have hmem : x * y ∈ xW := hxW_eq ▸ hxy
    rcases hmem with ⟨w, hw, hxw⟩
    exact hy (mul_left_cancel hxw ▸ hw)
  let s : Setoid Q :=
    { r := fun x y ↦ (x ∈ W ∧ y ∈ W) ∨ (x ∉ W ∧ y ∉ W)
      iseqv :=
        { refl := fun x ↦ by by_cases hx : x ∈ W <;> [exact Or.inl ⟨hx, hx⟩; exact Or.inr ⟨hx, hx⟩]
          symm := fun h ↦ h.elim (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)
            (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩)
          trans := fun h₁ h₂ ↦ by
            rcases h₁ with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> rcases h₂ with ⟨hy', hz⟩ | ⟨hy', hz⟩
            · exact Or.inl ⟨hx, hz⟩
            · exact (hy' hy).elim
            · exact (hy hy').elim
            · exact Or.inr ⟨hx, hz⟩ } }
  have hmul : ∀ {x₁ x₂ y₁ y₂ : Q}, s.r x₁ x₂ → s.r y₁ y₂ → s.r (x₁ * y₁) (x₂ * y₂) := by
    intro x₁ x₂ y₁ y₂ hx hy
    rcases hx with ⟨hx₁, hx₂⟩ | ⟨hx₁, hx₂⟩ <;> rcases hy with ⟨hy₁, hy₂⟩ | ⟨hy₁, hy₂⟩
    · exact Or.inl ⟨W.mul_mem hx₁ hy₁, W.mul_mem hx₂ hy₂⟩
    · refine Or.inr ⟨fun h ↦ hy₁ (ldiv_mul_cancel x₁ y₁ ▸ W.ldiv_mem hx₁ h),
        fun h ↦ hy₂ (ldiv_mul_cancel x₂ y₂ ▸ W.ldiv_mem hx₂ h)⟩
    · refine Or.inr ⟨fun h ↦ hx₁ (mul_rdiv_cancel x₁ y₁ ▸ W.rdiv_mem h hy₁),
        fun h ↦ hx₂ (mul_rdiv_cancel x₂ y₂ ▸ W.rdiv_mem h hy₂)⟩
    · exact Or.inl ⟨hcompl_mul x₁ y₁ hx₁ hy₁, hcompl_mul x₂ y₂ hx₂ hy₂⟩
  let c : Congruence Q := Congruence.ofMulFinite s hmul
  have hW_nt : (W : Set Q).Nontrivial := by
    by_contra h
    rw [Set.not_nontrivial_iff] at h
    have hle1 := Set.ncard_le_one_iff_subsingleton.mpr h
    omega
  obtain ⟨a₀, ha₀, b₀, hb₀, hab₀⟩ := hW_nt
  have hc_bot : c ≠ ⊥ := by
    intro h
    have hEq : c a₀ b₀ := Or.inl ⟨ha₀, hb₀⟩
    rw [h, Congruence.bot_apply] at hEq
    exact hab₀ hEq
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Q, u₀ ∉ W := by
    by_contra h
    push Not at h
    exact hne_top (Subquasigroup.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ h x⟩)
  have hc_top : c ≠ ⊤ := by
    intro h
    have htriv : c a₀ u₀ := by rw [h]; trivial
    rcases htriv with ⟨_, hu⟩ | ⟨ha, _⟩
    · exact hu₀ hu
    · exact ha ha₀
  refine ⟨c, hc_bot, hc_top, fun a ha ↦ ?_, hcard2⟩
  ext x
  change x ∈ W ↔ (a ∈ W ∧ x ∈ W) ∨ (a ∉ W ∧ x ∉ W)
  exact ⟨fun hx ↦ Or.inl ⟨ha, hx⟩, fun h ↦ h.elim (fun p ↦ p.2) (fun p ↦ (p.1 ha).elim)⟩

/-- If an order-4 quasigroup `Q` has a subquasigroup `W` with `1 < |W| < 4`, then `Q` is not
simple. -/
theorem not_isSimple_of_subquasigroup_card_four [Fintype Q] (hQ : Fintype.card Q = 4)
    {W : Subquasigroup Q} (hW1 : 1 < (W : Set Q).ncard) (hW4 : (W : Set Q).ncard < 4) :
    ¬ IsSimple Q := by
  intro ⟨_, hsimp⟩
  obtain ⟨c, hbot, htop, _⟩ :=
    Congruence.exists_congruence_of_subquasigroup_card_two hQ hW1 hW4
  exact (hsimp c).elim hbot htop

private lemma exists_idempotent_of_two_elems {R : Type*} [Quasigroup R] {q₁ q₂ : R}
    (hne : q₁ ≠ q₂) (hcov : ∀ q : R, q = q₁ ∨ q = q₂) :
    q₁ * q₁ = q₁ ∨ q₂ * q₂ = q₂ := by
  by_cases h1 : q₁ * q₁ = q₁
  · exact Or.inl h1
  · have h11 : q₁ * q₁ = q₂ := (hcov (q₁ * q₁)).resolve_left h1
    have h12 : q₁ * q₂ ≠ q₂ := fun h ↦ hne (mul_left_cancel (h11.trans h.symm))
    have h12_eq : q₁ * q₂ = q₁ := (hcov (q₁ * q₂)).resolve_right h12
    have h22 : q₂ * q₂ ≠ q₁ := fun h ↦ hne.symm (mul_right_cancel (x := q₂) (h.trans h12_eq.symm))
    exact Or.inr ((hcov (q₂ * q₂)).resolve_left h22)

/-- Conversely, every non-simple quasigroup `Q` of order `4` admits a nontrivial proper congruence
`c` and a `c`-class `W` forming a subquasigroup of cardinality `2`. -/
theorem exists_subquasigroup_of_not_isSimple_card_four [Fintype Q] (hQ : Fintype.card Q = 4)
    (hS : ¬ IsSimple Q) :
    ∃ (c : Congruence Q) (W : Subquasigroup Q),
      c ≠ ⊥ ∧ c ≠ ⊤ ∧ (∀ a ∈ W, (W : Set Q) = {x : Q | c a x}) ∧
        1 < (W : Set Q).ncard ∧ (W : Set Q).ncard < 4 := by
  have hnt : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨c, hbot, htop⟩ : ∃ c : Congruence Q, c ≠ ⊥ ∧ c ≠ ⊤ := by
    by_contra h
    push Not at h
    apply hS
    refine ⟨hnt, fun c ↦ ?_⟩
    by_cases hc : c = ⊥
    · exact Or.inl hc
    · exact Or.inr (h c hc)
  obtain ⟨a⟩ := hnt.to_nonempty
  obtain ⟨b, hab⟩ : ∃ b : Q, ¬ c a b := by
    by_contra h
    push Not at h
    apply htop
    ext x y
    simp only [Congruence.top_apply, iff_true]
    exact c.trans (c.symm (h x)) (h y)
  have hBa : ({x : Q | c a x} : Set Q).ncard = 2 := card_class_eq_two_of_ne hQ hbot htop a
  have hBb : ({x : Q | c b x} : Set Q).ncard = 2 := card_class_eq_two_of_ne hQ hbot htop b
  have hdisj : Disjoint ({x : Q | c a x} : Set Q) {x : Q | c b x} := by
    rw [Set.disjoint_left]
    intro x hax hbx
    exact hab (c.trans hax (c.symm hbx))
  have hunion : ({x : Q | c a x} ∪ {x : Q | c b x} : Set Q) = Set.univ :=
    Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
      (by rw [Set.ncard_union_eq hdisj, hBa, hBb, Set.ncard_univ, Nat.card_eq_fintype_card, hQ])
  let q₁ : _root_.Quotient c.toSetoid := _root_.Quotient.mk c.toSetoid a
  let q₂ : _root_.Quotient c.toSetoid := _root_.Quotient.mk c.toSetoid b
  have hqne : q₁ ≠ q₂ := fun h ↦ hab (_root_.Quotient.exact h)
  have hqcov : ∀ q : _root_.Quotient c.toSetoid, q = q₁ ∨ q = q₂ := fun q ↦
    _root_.Quotient.inductionOn q fun z ↦ by
      have hz : z ∈ ({x : Q | c a x} ∪ {x : Q | c b x} : Set Q) := hunion ▸ trivial
      exact hz.elim (fun h ↦ Or.inl (_root_.Quotient.sound (c.symm h)))
        (fun h ↦ Or.inr (_root_.Quotient.sound (c.symm h)))
  have hidemp : ∃ x₀ : Q, c (x₀ * x₀) x₀ := by
    rcases @exists_idempotent_of_two_elems _ (Congruence.quotientQuasigroup c) q₁ q₂ hqne hqcov
      with h1 | h2
    · exact ⟨a, _root_.Quotient.exact h1⟩
    · exact ⟨b, _root_.Quotient.exact h2⟩
  obtain ⟨x₀, hx₀⟩ := hidemp
  have hmul : ∀ ⦃x y : Q⦄, x ∈ ({z : Q | c x₀ z} : Set Q) →
      y ∈ ({z : Q | c x₀ z} : Set Q) → x * y ∈ ({z : Q | c x₀ z} : Set Q) :=
    fun _ _ hx hy ↦ c.trans (c.symm hx₀) (c.mul_equiv hx hy)
  let W : Subquasigroup Q := Subquasigroup.ofFiniteMulMem hmul
  have hWcard : (W : Set Q).ncard = 2 := card_class_eq_two_of_ne hQ hbot htop x₀
  refine ⟨c, W, hbot, htop, fun u hu ↦ ?_, by omega, by omega⟩
  ext z
  exact ⟨fun hz ↦ c.trans (c.symm hu) hz, fun hz ↦ c.trans hu hz⟩

/-- Fixed-`W` characterization in order `4`: a subquasigroup `W` of an order-`4` quasigroup `Q`
satisfies `1 < |W| < 4` if and only if `W` is a nonempty class of a nontrivial proper congruence
`c : Congruence Q`. -/
theorem congruence_class_iff_subquasigroup_card_four [Fintype Q] (hQ : Fintype.card Q = 4)
    (W : Subquasigroup Q) :
    (∃ (c : Congruence Q) (a : Q), c ≠ ⊥ ∧ c ≠ ⊤ ∧ a ∈ W ∧ (W : Set Q) = {x : Q | c a x}) ↔
      1 < (W : Set Q).ncard ∧ (W : Set Q).ncard < 4 := by
  constructor
  · rintro ⟨c, a, hbot, htop, _, hW⟩
    have hcard : (W : Set Q).ncard = 2 := by
      rw [hW]; exact card_class_eq_two_of_ne hQ hbot htop a
    omega
  · rintro ⟨hW1, hW4⟩
    obtain ⟨c, hbot, htop, hcW, _⟩ :=
      Congruence.exists_congruence_of_subquasigroup_card_two hQ hW1 hW4
    obtain ⟨a, ha⟩ : (W : Set Q).Nonempty := (Set.ncard_pos).mp (by omega)
    exact ⟨c, a, hbot, htop, ha, hcW a ha⟩

/-- Order-`4` characterization of simplicity: a quasigroup `Q` of order `4` is not simple if and
only if it possesses a subquasigroup `W` with `1 < |W| < 4` (equivalently `|W| = 2`). -/
theorem exists_subquasigroup_card_four_iff_not_isSimple [Fintype Q] (hQ : Fintype.card Q = 4) :
    (∃ W : Subquasigroup Q, 1 < (W : Set Q).ncard ∧ (W : Set Q).ncard < 4) ↔ ¬ IsSimple Q := by
  constructor
  · rintro ⟨W, hW1, hW4⟩
    exact not_isSimple_of_subquasigroup_card_four hQ hW1 hW4
  · intro hS
    obtain ⟨_, W, _, _, _, hW1, hW4⟩ :=
      exists_subquasigroup_of_not_isSimple_card_four hQ hS
    exact ⟨W, hW1, hW4⟩

end OrderFour

/-! ### `[Nontrivial]` Separating Witnesses -/

section Witnesses

/-- `Loop.CommLoop6` has a nonempty proper subquasigroup `{0, 1}` of order `2`. -/
theorem exists_proper_subquasigroup_commLoop6 :
    ∃ W : Subquasigroup Loop.CommLoop6,
      W.Nonempty ∧ W ≠ ⊤ ∧ (W : Set Loop.CommLoop6).ncard = 2 := by
  have : Finite Loop.CommLoop6 :=
    Finite.of_equiv (Fin 6) ⟨Loop.CommLoop6.mk, Loop.CommLoop6.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
  let H : Set Loop.CommLoop6 := {⟨0⟩, ⟨1⟩}
  have hmul : ∀ ⦃x y : Loop.CommLoop6⦄, x ∈ H → y ∈ H → x * y ∈ H := by
    intro ⟨x⟩ ⟨y⟩ hx hy
    rcases hx with hx0 | hx1 <;> rcases hy with hy0 | hy1
    · rw [hx0, hy0]; left; decide
    · rw [hx0, hy1]; right; decide
    · rw [hx1, hy0]; right; decide
    · rw [hx1, hy1]; left; decide
  let W : Subquasigroup Loop.CommLoop6 := Subquasigroup.ofFiniteMulMem hmul
  have hne : W.Nonempty := ⟨⟨0⟩, by change (⟨0⟩ : Loop.CommLoop6) ∈ H; exact Or.inl rfl⟩
  have hcard : (W : Set Loop.CommLoop6).ncard = 2 := by
    rw [Subquasigroup.coe_ofFiniteMulMem]
    exact Set.ncard_pair (by decide)
  have hntop : W ≠ ⊤ := by
    intro h
    have h2 : (⟨2⟩ : Loop.CommLoop6) ∈ H := by
      have : (⟨2⟩ : Loop.CommLoop6) ∈ W := by rw [h]; exact Subquasigroup.mem_top _
      exact this
    rcases h2 with h20 | h21
    · exact absurd h20 (by decide)
    · exact absurd h21 (by decide)
  exact ⟨W, hne, hntop, hcard⟩

/-- A `4`-element simple idempotent quasigroup on `Bool × Bool`, modeling the affine
idempotent quasigroup `x * y = α x + (1 + α) y` over `GF(4)`. -/
@[ext]
structure SimpleQuasigroup4 where
  /-- First Boolean coordinate over `F₂`. -/
  a : Bool
  /-- Second Boolean coordinate over `F₂`. -/
  b : Bool
  deriving DecidableEq

namespace SimpleQuasigroup4

instance : Fintype SimpleQuasigroup4 :=
  Fintype.ofEquiv (Bool × Bool)
    ⟨fun p ↦ ⟨p.1, p.2⟩, fun x ↦ (x.a, x.b), fun _ ↦ rfl, fun _ ↦ rfl⟩

instance : Nontrivial SimpleQuasigroup4 := ⟨⟨⟨false, false⟩, ⟨true, false⟩, by decide⟩⟩

/-- Order-`4` Fintype cardinality of `SimpleQuasigroup4`. -/
theorem card_eq_four : Fintype.card SimpleQuasigroup4 = 4 :=
  (Fintype.card_congr ⟨fun x ↦ (x.a, x.b), fun p ↦ ⟨p.1, p.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (by decide)

instance : Quasigroup SimpleQuasigroup4 where
  mul x y := ⟨xor x.b (xor y.a y.b), xor (xor x.a x.b) y.a⟩
  ldiv x z := ⟨xor (xor x.a x.b) z.b, xor x.a (xor z.a z.b)⟩
  rdiv z y := ⟨xor (xor z.a z.b) y.b, xor z.a (xor y.a y.b)⟩
  mul_ldiv_cancel x z := by
    rcases x with ⟨xa, xb⟩; rcases z with ⟨za, zb⟩
    cases xa <;> cases xb <;> cases za <;> cases zb <;> decide
  ldiv_mul_cancel x y := by
    rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩
    cases xa <;> cases xb <;> cases ya <;> cases yb <;> decide
  rdiv_mul_cancel z y := by
    rcases z with ⟨za, zb⟩; rcases y with ⟨ya, yb⟩
    cases za <;> cases zb <;> cases ya <;> cases yb <;> decide
  mul_rdiv_cancel x y := by
    rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩
    cases xa <;> cases xb <;> cases ya <;> cases yb <;> decide

/-- Every element of `SimpleQuasigroup4` is idempotent, and `x * y` is distinct from `x` and `y`
whenever `x ≠ y`. -/
theorem mul_ne_of_ne {x y : SimpleQuasigroup4} (hxy : x ≠ y) : x * y ≠ x ∧ x * y ≠ y := by
  rcases x with ⟨xa, xb⟩; rcases y with ⟨ya, yb⟩
  cases xa <;> cases xb <;> cases ya <;> cases yb <;> first
    | exact absurd rfl hxy
    | exact ⟨by decide, by decide⟩

/-- `SimpleQuasigroup4` is a simple quasigroup of order `4`. -/
theorem isSimple : IsSimple SimpleQuasigroup4 := by
  by_contra hns
  obtain ⟨W, hW1, hW4⟩ :=
    (exists_subquasigroup_card_four_iff_not_isSimple card_eq_four).mpr hns
  obtain ⟨x, hx, y, hy, hxy⟩ : (W : Set SimpleQuasigroup4).Nontrivial := by
    by_contra h
    rw [Set.not_nontrivial_iff] at h
    have hle := Set.ncard_le_one_iff_subsingleton.mpr h
    omega
  have hne : x * y ≠ x ∧ x * y ≠ y := mul_ne_of_ne hxy
  have h3 : ({x, y, x * y} : Set SimpleQuasigroup4) ⊆ W := by
    rintro z (rfl | rfl | rfl)
    · exact hx
    · exact hy
    · exact W.mul_mem hx hy
  have hcard3 : ({x, y, x * y} : Set SimpleQuasigroup4).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxy, hne.1.symm]), Set.ncard_pair hne.2.symm]
  have hge3 : 3 ≤ (W : Set SimpleQuasigroup4).ncard := hcard3 ▸ Set.ncard_le_ncard h3
  have hne_top : W ≠ ⊤ := by
    intro h
    rw [h, Subquasigroup.coe_top, Set.ncard_univ, Nat.card_eq_fintype_card, card_eq_four] at hW4
    omega
  have hle2 : (W : Set SimpleQuasigroup4).ncard ≤ 2 := by
    have h2 := Subquasigroup.two_mul_ncard_le hne_top
    rw [Nat.card_eq_fintype_card, card_eq_four] at h2
    omega
  omega

end SimpleQuasigroup4

/-- The order-`4` cyclic group `Multiplicative (ZMod 4)` has a subquasigroup of order `2` and is
therefore not simple. -/
theorem not_isSimple_multiplicative_zmod4 : ¬ IsSimple (Multiplicative (ZMod 4)) := by
  have hQ : Fintype.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Fintype.card_congr Multiplicative.toAdd, ZMod.card]
  let Wset : Set (Multiplicative (ZMod 4)) := {Multiplicative.ofAdd 0, Multiplicative.ofAdd 2}
  have hmul : ∀ ⦃x y : Multiplicative (ZMod 4)⦄, x ∈ Wset → y ∈ Wset → x * y ∈ Wset := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp only [Wset, Set.mem_insert_iff,
      Set.mem_singleton_iff, ← ofAdd_add]
    · left; decide
    · right; decide
    · right; decide
    · left; decide
  let W : Subquasigroup (Multiplicative (ZMod 4)) := Subquasigroup.ofFiniteMulMem hmul
  have hne : (Multiplicative.ofAdd (0 : ZMod 4)) ≠ Multiplicative.ofAdd 2 := by decide
  have hcard : (W : Set (Multiplicative (ZMod 4))).ncard = 2 := by
    rw [Subquasigroup.coe_ofFiniteMulMem]
    exact Set.ncard_pair hne
  exact not_isSimple_of_subquasigroup_card_four hQ (by rw [hcard]; omega) (by rw [hcard]; omega)

end Witnesses

end Quasigroup
