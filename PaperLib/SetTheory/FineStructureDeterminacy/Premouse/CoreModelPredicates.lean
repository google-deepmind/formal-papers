module

public import PaperLib.SetTheory.FineStructureDeterminacy.CombinatorialPrinciples
public import PaperLib.SetTheory.FineStructureDeterminacy.Premouse.IterationTree

/-!
# Set-Theoretic Forcing Preorders, Names, and Generic Extensions

Foundations (under standard Lean axioms) for set-theoretic forcing preorders, forcing names,
generic filters and generic extensions $W[G]$, and strongly inaccessible cumulative stage bounds:
1. **Forcing preorders, names, and inaccessible stage bounds (`ZFSet`)**:
   `ZFSet.IsZFForcingPoset` (with trivial one-element witness `ZFSet.isZFForcingPoset_trivial`),
   $\in$-recursive valuation `ZFSet.nameVal`, canonical check names `ZFSet.checkName` with
   `ZFSet.nameVal_checkName`, and the strongly inaccessible von Neumann stage cardinality bound
   `ZFSet.card_vonNeumann_lt_of_isInaccessible` ($|V_\alpha| < \Omega$ for $\alpha < \Omega$).
2. **Generic filters and generic extensions (`ZFClass`)**: `ZFClass.IsGenericFilter`,
   `ZFClass.genericExtension`, and its membership characterization
   `ZFClass.mem_genericExtension_iff`.

## Main declarations
* `ZFSet.IsZFForcingPoset`, `ZFSet.isZFForcingPoset_trivial`, `ZFSet.rank_lt_of_pair_mem`,
  `ZFSet.nameVal`, `ZFSet.mem_nameVal_iff`, `ZFSet.checkName`, `ZFSet.nameVal_checkName`,
  `ZFSet.card_vonNeumann_lt_of_isInaccessible`.
* `ZFClass.IsGenericFilter`, `ZFClass.genericExtension`, `ZFClass.mem_genericExtension_iff`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Order Ordinal

namespace ZFSet

/-- Predicate asserting that `(pSet, leSet, one)` is a set-theoretic forcing preorder with greatest
element `one ∈ pSet`. -/
def IsZFForcingPoset (pSet leSet one : ZFSet.{u}) : Prop :=
  one ∈ pSet ∧
  leSet ⊆ pSet.prod pSet ∧
  (∀ p ∈ pSet, pair p p ∈ leSet) ∧
  (∀ p ∈ pSet, ∀ q ∈ pSet, ∀ r ∈ pSet, pair p q ∈ leSet → pair q r ∈ leSet → pair p r ∈ leSet) ∧
  (∀ p ∈ pSet, pair p one ∈ leSet)

/-- Positive witness: the one-element forcing poset `({∅}, {⟨∅, ∅⟩}, ∅)`. -/
theorem isZFForcingPoset_trivial :
    IsZFForcingPoset ({∅} : ZFSet.{u}) {pair ∅ ∅} ∅ := by
  refine ⟨mem_singleton.mpr rfl, fun z hz ↦ ?_, fun p hp ↦ ?_, fun p hp q hq r hr _ _ ↦ ?_,
    fun p hp ↦ ?_⟩
  · rw [mem_singleton.mp hz]; exact pair_mem_prod.mpr ⟨mem_singleton.mpr rfl, mem_singleton.mpr rfl⟩
  · rw [mem_singleton.mp hp]; exact mem_singleton.mpr rfl
  · rw [mem_singleton.mp hp, mem_singleton.mp hr]; exact mem_singleton.mpr rfl
  · rw [mem_singleton.mp hp]; exact mem_singleton.mpr rfl

/-- Rank strictly decreases from a set containing a Kuratowski pair to its first coordinate. -/
theorem rank_lt_of_pair_mem {σ p τ : ZFSet.{u}} (h : pair σ p ∈ τ) : σ.rank < τ.rank :=
  (rank_lt_of_mem (mem_singleton.mpr rfl)).trans <|
    (rank_lt_of_mem (by rw [pair]; exact mem_insert _ _)).trans (rank_lt_of_mem h)

/-- Standard $\in$-recursive valuation $\mathrm{val}_G(\tau) = \{\mathrm{val}_G(\sigma) \mid
\exists p \in G,\; \langle \sigma, p \rangle \in \tau\}$ of a set-theoretic forcing name $\tau$. -/
noncomputable def nameVal (G : Set ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))) fun τ ih ↦
    ZFSet.iUnion fun z : τ ↦ by
      classical
      exact if h : ∃ σ : ZFSet.{u}, ∃ p ∈ G, pair σ p = z.val then
        {ih (Classical.choose h)
          (rank_lt_of_pair_mem ((Classical.choose_spec h).choose_spec.2 ▸ z.property))}
      else ∅

/-- Unfolding characterization of membership in `ZFSet.nameVal G τ`. -/
theorem mem_nameVal_iff {G : Set ZFSet.{u}} {τ y : ZFSet.{u}} :
    y ∈ nameVal G τ ↔ ∃ σ : ZFSet.{u}, ∃ p ∈ G, pair σ p ∈ τ ∧ nameVal G σ = y := by
  classical
  conv_lhs => rw [nameVal, WellFounded.fix_eq]
  simp only [mem_iUnion]
  refine ⟨fun ⟨⟨z, hz⟩, hy⟩ ↦ ?_, fun ⟨σ, p, hpG, hmem, hy⟩ ↦ ?_⟩
  · split_ifs at hy with h
    · have hspec := Classical.choose_spec h
      have hEq : pair (Classical.choose h) hspec.choose = z := hspec.choose_spec.2
      exact ⟨Classical.choose h, hspec.choose, hspec.choose_spec.1, hEq.symm ▸ hz,
        (mem_singleton.mp hy).symm⟩
    · exact (notMem_empty _ hy).elim
  · refine ⟨⟨pair σ p, hmem⟩, ?_⟩
    have hex : ∃ σ' : ZFSet.{u}, ∃ p' ∈ G, pair σ' p' = pair σ p := ⟨σ, p, hpG, rfl⟩
    simp only [hex, ↓reduceDIte, mem_singleton]
    have hσEq : Classical.choose hex = σ :=
      (pair_injective (Classical.choose_spec hex).choose_spec.2).1
    rw [hσEq]; exact hy.symm

/-- Canonical check name $\check{x} = \{\langle \check{y}, \mathbf{1} \rangle \mid y \in x\}$
embedding ground-model sets into $\mathbb{P}$-names. -/
noncomputable def checkName (one : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} :=
  WellFounded.fix (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))) fun x ih ↦
    ZFSet.iUnion fun y : x ↦ {pair (ih y.val (rank_lt_of_mem y.property)) one}

/-- Under standard Lean axioms, valuation identity: $\mathrm{val}_G(\check{x}) = x$ whenever
$\mathbf{1} \in G$. -/
theorem nameVal_checkName {G : Set ZFSet.{u}} {one : ZFSet.{u}} (hone : one ∈ G)
    (x : ZFSet.{u}) : nameVal G (checkName one x) = x := by
  induction x using (InvImage.wf ZFSet.rank (wellFounded_lt (α := Ordinal.{u}))).induction with
  | h x ih =>
    ext z
    rw [mem_nameVal_iff]
    conv_lhs => arg 1; intro σ; rw [checkName, WellFounded.fix_eq]
    simp only [mem_iUnion, mem_singleton]
    refine ⟨fun ⟨σ, _, _, ⟨⟨y, hy⟩, hEq⟩, hval⟩ ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨hσ, _⟩ := pair_injective hEq
      have h1 : nameVal G σ = y := hσ ▸ ih y (rank_lt_of_mem hy)
      exact (hval.symm.trans h1) ▸ hy
    · refine ⟨checkName one z, one, hone, ⟨⟨z, hz⟩, rfl⟩, ih z (rank_lt_of_mem hz)⟩

/-- Under standard Lean axioms, cardinality bound for strongly inaccessible cumulative stages: if
$\Omega$ is strongly
inaccessible and $\alpha < \Omega$, then $|V_\alpha| < \Omega$. -/
theorem card_vonNeumann_lt_of_isInaccessible {Ω : Cardinal.{u}} (hΩ : Ω.IsInaccessible)
    {α : Ordinal.{u}} (hα : α < Ω.ord) : (vonNeumann α).card < Ω := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [vonNeumann_zero, card_empty]
    exact Cardinal.aleph0_pos.trans hΩ.aleph0_lt
  | add_one β ih =>
    rw [vonNeumann_add_one, card_powerset]
    exact hΩ.isStrongLimit.isStrongPrelimit (ih ((lt_add_one β).trans hα))
  | limit o ho ih =>
    rw [vonNeumann_of_isSuccPrelimit ho.isSuccPrelimit]
    let toO (a : o.ToType) : Ordinal.{u} := ((Ordinal.ToType.mk (o := o)).symm a).val
    have htoO_lt (a : o.ToType) : toO a < o := ((Ordinal.ToType.mk (o := o)).symm a).property
    have hcard_o : #o.ToType < Ω := by
      rw [Cardinal.mk_toType]; exact Cardinal.lt_ord.mp hα
    have hle : (ZFSet.iUnion fun a : Set.Iio o ↦ vonNeumann a.val).card ≤
        Cardinal.sum fun a : o.ToType ↦ (vonNeumann (toO a)).card := by
      apply Cardinal.lift_le.{u + 1, u}.mp
      rw [← cardinalMk_coe_sort, Cardinal.lift_sum]
      let f : (Σ a : o.ToType, ULift.{u + 1} (Shrink.{u} (vonNeumann (toO a)))) →
          (ZFSet.iUnion fun a : Set.Iio o ↦ vonNeumann a.val) :=
        fun ⟨a, z⟩ ↦ ⟨((equivShrink.{u} (vonNeumann (toO a))).symm z.down).val,
          mem_iUnion.mpr ⟨⟨toO a, htoO_lt a⟩,
            ((equivShrink.{u} (vonNeumann (toO a))).symm z.down).property⟩⟩
      have hsurj : Function.Surjective f := fun ⟨x, hx⟩ ↦ by
        obtain ⟨⟨β, hβ⟩, hxβ⟩ := mem_iUnion.mp hx
        let a : o.ToType := Ordinal.ToType.mk ⟨β, hβ⟩
        have hEq : toO a = β := by simp [toO, a]
        refine ⟨⟨a, ULift.up (equivShrink.{u} (vonNeumann (toO a)) ⟨x, hEq.symm ▸ hxβ⟩)⟩, ?_⟩
        ext; simp [f]
      calc #(ZFSet.iUnion fun a : Set.Iio o ↦ vonNeumann a.val)
          ≤ #(Σ a : o.ToType, ULift.{u + 1} (Shrink.{u} (vonNeumann (toO a)))) :=
            Cardinal.mk_le_of_surjective hsurj
        _ = Cardinal.sum fun a : o.ToType ↦
              Cardinal.lift.{u + 1} (vonNeumann (toO a)).card := by
            rw [Cardinal.mk_sigma]
            refine congrArg Cardinal.sum (funext fun a ↦ ?_)
            rw [← ZFSet.cardinalMk_coe_sort]
            exact Cardinal.mk_congr (Equiv.ulift.trans (equivShrink.{u} _).symm)
    refine hle.trans_lt ?_
    have hsup : (⨆ a : o.ToType, (vonNeumann (toO a)).card) < Ω :=
      Cardinal.iSup_lt_of_lt_cof_ord (hΩ.isRegular.cof_ord.symm ▸ hcard_o)
        fun a ↦ ih (toO a) (htoO_lt a) ((htoO_lt a).trans hα)
    calc (Cardinal.sum fun a : o.ToType ↦ (vonNeumann (toO a)).card)
        ≤ Cardinal.sum fun _ : o.ToType ↦ (⨆ a : o.ToType, (vonNeumann (toO a)).card) :=
          Cardinal.sum_le_sum _ _ fun a ↦ le_ciSup Cardinal.bddAbove_of_small a
      _ = #o.ToType * (⨆ a : o.ToType, (vonNeumann (toO a)).card) := by
          rw [Cardinal.sum_const, Cardinal.lift_id, Cardinal.lift_id]
      _ < Ω := Cardinal.mul_lt_of_lt hΩ.aleph0_lt.le hcard_o hsup

end ZFSet

namespace ZFClass

/-- `W`-generic filter `G ⊆ pSet` for a forcing preorder `(pSet, leSet, one)` in `W`. -/
def IsGenericFilter (W : ZFClass.{u}) (pSet leSet one : ZFSet.{u}) (G : Set ZFSet.{u}) : Prop :=
  (∀ p ∈ G, p ∈ pSet) ∧ one ∈ G ∧
  (∀ p ∈ G, ∀ q ∈ pSet, ZFSet.pair p q ∈ leSet → q ∈ G) ∧
  (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, ZFSet.pair r p ∈ leSet ∧ ZFSet.pair r q ∈ leSet) ∧
  ∀ D ∈ W, D ⊆ pSet → (∀ p ∈ pSet, ∃ d ∈ D, ZFSet.pair d p ∈ leSet) → ∃ d ∈ G, d ∈ D

/-- Generic extension $W[G] = \{\mathrm{val}_G(\tau) \mid \tau \in W\}$ of a transitive ground
class `W` by a filter `G`. -/
def genericExtension (W : ZFClass.{u}) (G : Set ZFSet.{u}) : ZFClass.{u} :=
  {y : ZFSet.{u} | ∃ τ ∈ W, ZFSet.nameVal G τ = y}

@[simp, grind =] theorem mem_genericExtension_iff {W : ZFClass.{u}} {G : Set ZFSet.{u}}
    {y : ZFSet.{u}} :
    y ∈ W.genericExtension G ↔ ∃ τ ∈ W, ZFSet.nameVal G τ = y := Iff.rfl

end ZFClass
