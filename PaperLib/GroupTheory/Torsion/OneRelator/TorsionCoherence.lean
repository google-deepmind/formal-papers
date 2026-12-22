module

public import PaperLib.GroupTheory.OneRelator.Coherence
public import PaperLib.Meta.Megatheorem
public import Mathlib.GroupTheory.OrderOfElement

import PaperLib.GroupTheory.OneRelator.Homology
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.PresentedGroup

/-!
# Coherence of One-Relator Groups with Torsion (Louder–Wilton / Wise)

This module states the Louder–Wilton (2020) and Wise (2020) theorem asserting that every
one-relator group containing a nonidentity element of finite order is coherent
(`PaperLib.Group.isCoherent_of_isOneRelatorGroup_of_isOfFinOrder`), derives unconditional coherence
for arbitrary proper-power one-relator presentations `PresentedGroup {p ^ m}` (`m ≥ 2`), and
provides base cases (cyclic and trivial-relator one-relator groups) together with the
$F_2 \times F_2$ sharpness witness under standard Lean axioms.

## Main results

- `PaperLib.Group.isCoherent_of_isOneRelatorGroup_of_isOfFinOrder`: Louder–Wilton (2020) /
  Wise (2020) theorem that every one-relator group with a nonidentity element of finite order is
  coherent (`megatheorem`).
- `PaperLib.Group.isCoherent_of_isOneRelatorGroup_of_exists_torsion` and
  `PaperLib.PresentedGroup.isCoherent_of_singleton_pow`: existential torsion and proper-power
  corollaries (`@[megatheorem_corollary]`).
- `PaperLib.PresentedGroup.isCyclic_of_unit`,
  `PaperLib.PresentedGroup.isCoherent_singleton_unit_pow`, and
  `PaperLib.PresentedGroup.isCoherent_singleton_one`: cyclic and free base cases proved under
  standard Lean axioms.
- `PaperLib.Group.exists_isFinitelyPresented_not_isCoherent`: universe-polymorphic sharpness
  witness via `ULift (FreeGroup Bool × FreeGroup Bool)` proved under standard Lean axioms.

## Implementation notes

The proof of coherence for one-relator groups with torsion requires deep geometric group theory
not yet available in Mathlib or TauCeti (nonpositive immersions and reduced $w$-cycles of
staggered $2$-complexes in Louder–Wilton 2020, or quasiconvex hierarchies and special cube
complexes in Wise 2020), so the main theorem is declared as a `megatheorem` over canonical
`Group.IsOneRelatorGroup` and `Group.IsCoherent` carriers. Arbitrary (possibly infinite) generating
sets reduce to the finitely generated case by splitting off the free factor on generators absent
from the relator and applying the Kurosh subgroup theorem.

## References

- L. Louder and H. Wilton, *One-relator groups with torsion are coherent*, Math. Res. Lett. 27
  (2020), no. 5, 1499–1511. DOI: `10.4310/MRL.2020.v27.n5.a9`.
- D. T. Wise, *Coherence, local indicability and nonpositive immersions*, J. Inst. Math. Jussieu
  21 (2022), no. 2, 659–674 (published online 2020). DOI: `10.1017/S1474748020000237`.
- F. J. Grunewald, *On some groups which cannot be finitely presented*, J. London Math. Soc. (2)
  17 (1978), no. 3, 427–436. DOI: `10.1112/jlms/s2-17.3.427`.
- R. C. Lyndon and P. E. Schupp, *Combinatorial Group Theory*, Classics in Mathematics, Springer,
  2001. DOI: `10.1007/978-3-642-61896-3`.
* Robert D. Gray, Nik Ruškuc, *On groups of units of special and one-relator inverse monoids*,
  arXiv:2103.02995 (2023) (source licensed under CC BY 4.0).
-/

namespace PaperLib

public section

universe u

section MegatheoremAndCorollaries

/-- **Louder–Wilton / Wise Torsion Coherence Theorem** (L. Louder and H. Wilton, *One-relator
groups with torsion are coherent*, Math. Res. Lett. 27 (2020), no. 5, 1499–1511,
DOI: `10.4310/MRL.2020.v27.n5.a9`; D. T. Wise, *Coherence, local indicability and nonpositive
immersions*, J. Inst. Math. Jussieu 21 (2022), no. 2, 659–674, published online 2020,
DOI: `10.1017/S1474748020000237`): every one-relator group containing a nonidentity element of
finite order is coherent.

Justification for `megatheorem`: both published proofs rely on substantial geometric group theory
absent from Mathlib and TauCeti (nonpositive immersions for staggered $2$-complexes or quasiconvex
hierarchies and special cube complexes, well over 5,000 LOC of missing machinery). For an arbitrary
alphabet, splitting off the free factor on generators outside the finite support of the relator
reduces coherence to the finitely generated case via the Kurosh subgroup theorem. -/
megatheorem Group.isCoherent_of_isOneRelatorGroup_of_isOfFinOrder {G : Type u} [Group G]
    [_root_.Group.IsOneRelatorGroup G] {g : G} (hg : g ≠ 1) (htors : IsOfFinOrder g) :
    _root_.Group.IsCoherent G

/-- Any existential witness of a nonidentity torsion element in a one-relator group `G` implies
that `G` is coherent. -/
@[megatheorem_corollary]
theorem Group.isCoherent_of_isOneRelatorGroup_of_exists_torsion {G : Type u} [Group G]
    [_root_.Group.IsOneRelatorGroup G] (htors : ∃ g : G, g ≠ 1 ∧ IsOfFinOrder g) :
    _root_.Group.IsCoherent G :=
  let ⟨_, hg, hfin⟩ := htors
  PaperLib.Group.isCoherent_of_isOneRelatorGroup_of_isOfFinOrder hg hfin

/-- For every alphabet `α : Type u`, word `p : FreeGroup α`, and `m ≥ 2`, the proper-power
one-relator group `PresentedGroup ({p ^ m} : Set (FreeGroup α))` is coherent. -/
@[megatheorem_corollary]
theorem PresentedGroup.isCoherent_of_singleton_pow {α : Type u} (p : FreeGroup α) {m : ℕ}
    (hm : 2 ≤ m) :
    _root_.Group.IsCoherent (PresentedGroup ({p ^ m} : Set (FreeGroup α))) := by
  by_cases hp : p = 1
  · subst hp
    rw [one_pow]
    let e := _root_.PresentedGroup.equivOfNormalClosureEq (α := α)
      (S := ({1} : Set (FreeGroup α))) (T := (∅ : Set (FreeGroup α)))
      (by rw [Subgroup.normalClosure_eq_bot_iff.mpr Set.Subset.rfl,
        Subgroup.normalClosure_empty])
    exact (_root_.Group.isCoherent_congr (e.trans (_root_.PresentedGroup.emptyRelatorsEquiv α))).mpr
      (_root_.Group.isCoherent_freeGroup α)
  · have : _root_.Group.IsOneRelatorGroup (PresentedGroup ({p ^ m} : Set (FreeGroup α))) :=
      _root_.Group.isOneRelatorGroup_presentedGroup_singleton (p ^ m)
    have hord : orderOf (_root_.PresentedGroup.mk ({p ^ m} : Set (FreeGroup α)) p) = m :=
      _root_.PresentedGroup.orderOf_mk_pow_eq hp (by omega : 1 ≤ m)
    have hne : _root_.PresentedGroup.mk ({p ^ m} : Set (FreeGroup α)) p ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hord
      omega
    have hfin : IsOfFinOrder (_root_.PresentedGroup.mk ({p ^ m} : Set (FreeGroup α)) p) :=
      _root_.PresentedGroup.isOfFinOrder_mk_pow_of_pos p (by omega : 1 ≤ m)
    exact PaperLib.Group.isCoherent_of_isOneRelatorGroup_of_isOfFinOrder hne hfin

end MegatheoremAndCorollaries

section BaseCasesAndSharpness

/-- Every group presentation on a singleton alphabet `Unit` defines a cyclic group. -/
theorem PresentedGroup.isCyclic_of_unit (R : Set (FreeGroup Unit)) :
    IsCyclic (PresentedGroup R) := by
  refine ⟨⟨_root_.PresentedGroup.of (), fun x ↦ ?_⟩⟩
  obtain ⟨w, rfl⟩ := _root_.PresentedGroup.mk_surjective R x
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0, by simp⟩
  | of u => cases u; exact ⟨1, by simp [_root_.PresentedGroup.of]⟩
  | inv_of u => cases u; exact ⟨-1, by simp [_root_.PresentedGroup.of]⟩
  | mul u v ihu ihv =>
    rcases ihu with ⟨a, ha⟩
    rcases ihv with ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    dsimp only at ha hb ⊢
    rw [map_mul, ← ha, ← hb, zpow_add]

/-- Unconditional cyclic base case under standard Lean axioms: every one-generator proper-power
presentation `PresentedGroup {(FreeGroup.of () : FreeGroup Unit) ^ m}` is coherent. -/
theorem PresentedGroup.isCoherent_singleton_unit_pow (m : ℕ) :
    _root_.Group.IsCoherent
      (PresentedGroup ({(FreeGroup.of () : FreeGroup Unit) ^ m} : Set (FreeGroup Unit))) := by
  have : IsCyclic
      (PresentedGroup ({(FreeGroup.of () : FreeGroup Unit) ^ m} : Set (FreeGroup Unit))) :=
    PaperLib.PresentedGroup.isCyclic_of_unit _
  exact _root_.Group.isCoherent_of_isCyclic

/-- Unconditional free base case under standard Lean axioms: `PresentedGroup {1}` is isomorphic to
`FreeGroup α` and hence coherent for every alphabet `α : Type u`. -/
theorem PresentedGroup.isCoherent_singleton_one (α : Type u) :
    _root_.Group.IsCoherent (PresentedGroup ({(1 : FreeGroup α)} : Set (FreeGroup α))) := by
  let e := _root_.PresentedGroup.equivOfNormalClosureEq (α := α)
    (S := ({1} : Set (FreeGroup α))) (T := (∅ : Set (FreeGroup α)))
    (by rw [Subgroup.normalClosure_eq_bot_iff.mpr Set.Subset.rfl, Subgroup.normalClosure_empty])
  exact (_root_.Group.isCoherent_congr (e.trans (_root_.PresentedGroup.emptyRelatorsEquiv α))).mpr
    (_root_.Group.isCoherent_freeGroup α)

/-- Sharpness witness under standard Lean axioms: finite presentability alone (outside the class of
one-relator groups) does not imply coherence, witnessed in every universe `u` by
`ULift.{u} (FreeGroup Bool × FreeGroup Bool)`. -/
theorem Group.exists_isFinitelyPresented_not_isCoherent :
    ∃ (G : Type u) (_ : Group G),
      Nontrivial G ∧ _root_.Group.IsFinitelyPresented G ∧ ¬ _root_.Group.IsCoherent G := by
  refine ⟨ULift.{u} (FreeGroup Bool × FreeGroup Bool), inferInstance, inferInstance, ?_, ?_⟩
  · have : _root_.Group.IsFinitelyPresented (FreeGroup Bool × FreeGroup Bool) :=
      _root_.Group.isFinitelyPresented_freeGroup_bool_prod
    exact _root_.Group.IsFinitelyPresented.equiv MulEquiv.ulift.symm
  · intro hcoh
    exact _root_.Group.not_isCoherent_freeGroup_bool_prod
      ((_root_.Group.isCoherent_congr MulEquiv.ulift).mp hcoh)

end BaseCasesAndSharpness

end

/-- Non-vacuity witness under standard Lean axioms: the two-generator proper-power one-relator
group `⟨a, b | (a * b) ^ 2 = 1⟩` simultaneously satisfies every hypothesis of
`PaperLib.Group.isCoherent_of_isOneRelatorGroup_of_isOfFinOrder`. -/
example :
    let p : FreeGroup Bool := FreeGroup.of true * FreeGroup.of false
    let G := PresentedGroup ({p ^ 2} : Set (FreeGroup Bool))
    _root_.Group.IsOneRelatorGroup G ∧ ∃ g : G, g ≠ 1 ∧ IsOfFinOrder g := by
  intro p G
  refine ⟨_root_.Group.isOneRelatorGroup_presentedGroup_singleton (p ^ 2),
    _root_.PresentedGroup.mk ({p ^ 2} : Set (FreeGroup Bool)) p, ?_, ?_⟩
  · have hp : p ≠ 1 := by
      intro h
      have hw : p.toWord = [] := by rw [h, FreeGroup.toWord_one]
      have hp_word : p.toWord = [(true, true), (false, true)] := by
        dsimp [p]
        decide
      rw [hp_word] at hw
      cases hw
    have hord : orderOf (_root_.PresentedGroup.mk ({p ^ 2} : Set (FreeGroup Bool)) p) = 2 :=
      _root_.PresentedGroup.orderOf_mk_pow_eq hp (by omega)
    intro h1
    rw [h1, orderOf_one] at hord
    omega
  · exact _root_.PresentedGroup.isOfFinOrder_mk_pow_of_pos p (by omega)

end PaperLib
