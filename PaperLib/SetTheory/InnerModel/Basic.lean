module

public import PaperLib.SetTheory.InnerModel.Defs

import PaperLib.SetTheory.InnerModel.HereditarilyCard

/-!
# Inner Models of Set Theory and Inaccessible Rank Universes

Zermelo–Fraenkel theory of class closure operations, relativized $\mathrm{ZF}$ schemata, inner
models, and von Neumann rank universes over `ZFSet.{u}` and `ZFClass.{u}`:
1. **Class closures, relativized $\mathrm{ZF}$ schemata, and inner models**:
   `ZFClass.IsRudimentaryClosed`, `ZFClass.IsSupertransitive`, `ZFClass.IsAlmostUniversal`,
   `ZFClass.SatisfiesComprehension`, `ZFClass.SatisfiesPowerset`, `ZFClass.SatisfiesReplacement`,
   `ZFClass.IsZFModel`, and `ZFClass.IsInnerModel`, with `BoundedFormula` and `ZFSet.IsOrdinal`
   equivalences.
2. **Closure calculus, almost-universality criterion, rank slices, and cumulative filtrations**:
   derived rudimentary closures, `ZFClass.IsAlmostUniversal.satisfiesPowerset`,
   `ZFClass.IsAlmostUniversal.satisfiesReplacement`, `ZFClass.isZFModel_of_isAlmostUniversal`,
   `ZFClass.isInnerModel_iff`, proper-classness `ZFClass.IsInnerModel.notCMem_univ`, rank-slice
   intersections, and `ZFClass.isTransitiveClass_and_isAlmostUniversal_of_filtration`.
3. **Universal inner model $V$, inaccessible universes $V_{\mathrm{ord}(\kappa)}$, and rank
   counterexamples**: inner-model axioms on `Set.univ`, stage properties of `ZFSet.vonNeumann`,
   `ZFSet.choice` closure, strongly inaccessible models `ZFSet.vonNeumann κ.ord` separating
   `IsZFModel` from `IsInnerModel`, and sharp counterexamples at $V_1$, $V_\omega$, and
   $V_{\omega + \omega}$.

## Main declarations
* `ZFClass.IsRudimentaryClosed`, `ZFClass.IsSupertransitive`, `ZFClass.IsAlmostUniversal`,
  `ZFClass.SatisfiesComprehension`, `ZFClass.SatisfiesPowerset`, `ZFClass.SatisfiesReplacement`,
  `ZFClass.IsZFModel`, `ZFClass.IsInnerModel`, `ZFClass.satisfiesComprehension_iff_boundedFormula`,
  `ZFClass.satisfiesReplacement_iff_boundedFormula`,
  `ZFClass.forall_toZFSet_mem_iff_forall_isOrdinal_mem`,
  `ZFClass.isInnerModel_iff_forall_isOrdinal`.
* `ZFClass.IsRudimentaryClosed.singleton_mem`, `ZFClass.IsRudimentaryClosed.union_mem`,
  `ZFClass.IsRudimentaryClosed.inter_mem`, `ZFClass.IsRudimentaryClosed.insert_mem`,
  `ZFClass.IsRudimentaryClosed.pair_mem`, `ZFClass.IsRudimentaryClosed.succ_mem`,
  `ZFClass.IsRudimentaryClosed.natCast_toZFSet_mem`, `ZFClass.IsRudimentaryClosed.mem_of_mem_omega`,
  `ZFClass.IsAlmostUniversal.satisfiesPowerset`, `ZFClass.IsAlmostUniversal.satisfiesReplacement`,
  `ZFClass.isZFModel_of_isAlmostUniversal`, `ZFClass.isInnerModel_iff`,
  `ZFClass.IsInnerModel.notCMem_univ`, `ZFClass.IsInnerModel.rank_toZFSet_mem`,
  `ZFClass.inter_vonNeumann_cmem_univ`, `ZFClass.IsTransitiveClass.isTransitive_sep_vonNeumann`,
  `ZFClass.iUnion_inter_vonNeumann`,
  `ZFClass.isTransitiveClass_and_isAlmostUniversal_of_filtration`.
* `ZFClass.isSupertransitive_univ`, `ZFClass.isAlmostUniversal_univ`,
  `ZFClass.isRudimentaryClosed_univ`, `ZFClass.satisfiesComprehension_univ`,
  `ZFClass.satisfiesPowerset_univ`, `ZFClass.satisfiesReplacement_univ`, `ZFClass.isZFModel_univ`,
  `ZFClass.isInnerModel_univ`, `ZFClass.vonNeumann_cmem_univ`,
  `ZFClass.isSupertransitive_vonNeumann`, `ZFClass.satisfiesComprehension_vonNeumann`,
  `ZFClass.satisfiesPowerset_vonNeumann_of_isSuccLimit`,
  `ZFClass.isRudimentaryClosed_vonNeumann_of_omega0_lt_of_isSuccLimit`,
  `ZFClass.satisfiesReplacement_vonNeumann_of_isRegular_of_isStrongLimit`,
  `ZFClass.satisfiesReplacement_vonNeumann_of_isInaccessible`,
  `ZFClass.isZFModel_vonNeumann_of_isInaccessible`, `ZFSet.prod_mem_vonNeumann_of_isSuccLimit`,
  `ZFSet.toZFSet_mem_vonNeumann_iff`, `ZFSet.self_toZFSet_notMem_vonNeumann`,
  `ZFSet.ord_toZFSet_notMem_vonNeumann`, `ZFClass.not_isAlmostUniversal_vonNeumann`,
  `ZFClass.not_isInnerModel_vonNeumann`, `ZFClass.exists_isZFModel_not_isInnerModel`,
  `ZFSet.choice_mem_vonNeumann_of_isSuccLimit`, `ZFSet.choice_mem_vonNeumann_of_isInaccessible`.
* `ZFClass.not_isSupertransitive_three_toZFSet`, `ZFClass.not_satisfiesComprehension_three_toZFSet`,
  `ZFClass.not_satisfiesPowerset_vonNeumann_one`, `ZFSet.omega_notMem_vonNeumann_omega0`,
  `ZFClass.satisfiesPowerset_vonNeumann_omega0`, `ZFClass.satisfiesReplacement_vonNeumann_omega0`,
  `ZFClass.not_isRudimentaryClosed_vonNeumann_omega0`, `ZFClass.not_isZFModel_vonNeumann_omega0`,
  `ZFClass.isRudimentaryClosed_vonNeumann_omega0_add_omega0`,
  `ZFClass.satisfiesPowerset_vonNeumann_omega0_add_omega0`,
  `ZFClass.not_satisfiesReplacement_vonNeumann_omega0_add_omega0`,
  `ZFClass.not_isZFModel_vonNeumann_omega0_add_omega0`.
-/

@[expose] public section

universe u

/-! ### Ordinal membership and choice closure in von Neumann stages -/

namespace ZFSet

private lemma prod_subset_powerset_powerset_union (x y : ZFSet.{u}) :
    prod x y ⊆ (x ∪ y).powerset.powerset := by
  intro z hz; obtain ⟨a, hax, b, hby, rfl⟩ := mem_prod.mp hz
  refine mem_powerset.mpr fun w hw ↦ mem_powerset.mpr fun t htw ↦ ?_
  rw [pair, mem_insert_iff, mem_singleton] at hw; rcases hw with rfl | rfl
  · exact mem_union.mpr (Or.inl (mem_singleton.mp htw ▸ hax))
  · exact (mem_insert_iff.mp htw).elim (fun h ↦ mem_union.mpr (Or.inl (h ▸ hax)))
      fun h ↦ mem_union.mpr (Or.inr (mem_singleton.mp h ▸ hby))

/-- Closure of `ZFSet.vonNeumann o` under Cartesian products at any limit ordinal `o`. -/
theorem prod_mem_vonNeumann_of_isSuccLimit {o : Ordinal.{u}} (ho : Order.IsSuccLimit o)
    {x y : ZFSet.{u}} (hx : x ∈ vonNeumann o) (hy : y ∈ vonNeumann o) :
    prod x y ∈ vonNeumann o := by
  refine mem_vonNeumann_of_subset (prod_subset_powerset_powerset_union x y) ?_
  rw [mem_vonNeumann, rank_powerset, rank_powerset, rank_union]
  exact ho.succ_lt (ho.succ_lt (max_lt (mem_vonNeumann.mp hx) (mem_vonNeumann.mp hy)))

/-- A von Neumann ordinal `α.toZFSet` belongs to `ZFSet.vonNeumann o` if and only if `α < o`. -/
@[simp] theorem toZFSet_mem_vonNeumann_iff {α o : Ordinal.{u}} :
    α.toZFSet ∈ vonNeumann o ↔ α < o := by rw [mem_vonNeumann, Ordinal.rank_toZFSet]

/-- For every ordinal `o`, `o.toZFSet` does not belong to `ZFSet.vonNeumann o`. -/
theorem self_toZFSet_notMem_vonNeumann (o : Ordinal.{u}) : o.toZFSet ∉ vonNeumann o := by simp

/-- For every cardinal `κ`, `κ.ord.toZFSet` does not belong to `ZFSet.vonNeumann κ.ord`. -/
theorem ord_toZFSet_notMem_vonNeumann (κ : Cardinal.{u}) : κ.ord.toZFSet ∉ vonNeumann κ.ord := by
  simp

/-- `ZFSet.omega` does not belong to `ZFSet.vonNeumann Ordinal.omega0`. -/
theorem omega_notMem_vonNeumann_omega0 : (omega : ZFSet.{u}) ∉ vonNeumann Ordinal.omega0 := by
  simp [mem_vonNeumann]

/-- At any limit ordinal `o`, `ZFSet.vonNeumann o` is closed under set-theoretic choice graphs
`ZFSet.choice x` for families `x ∈ ZFSet.vonNeumann o` satisfying `∅ ∉ x`. -/
theorem choice_mem_vonNeumann_of_isSuccLimit {o : Ordinal.{u}} (ho : Order.IsSuccLimit o)
    {x : ZFSet.{u}} (hx : x ∈ vonNeumann o) (h0 : ∅ ∉ x) : choice x ∈ vonNeumann o :=
  mem_vonNeumann_of_subset (choice_isFunc x h0).1 (prod_mem_vonNeumann_of_isSuccLimit ho hx
    (mem_vonNeumann.mpr ((rank_sUnion_le x).trans_lt (mem_vonNeumann.mp hx))))

/-- For any strongly inaccessible cardinal `κ`, `ZFSet.vonNeumann κ.ord` is closed under
`ZFSet.choice` on families `x ∈ ZFSet.vonNeumann κ.ord` satisfying `∅ ∉ x`. -/
theorem choice_mem_vonNeumann_of_isInaccessible {κ : Cardinal.{u}} (hκ : κ.IsInaccessible)
    {x : ZFSet.{u}} (hx : x ∈ vonNeumann κ.ord) (h0 : ∅ ∉ x) : choice x ∈ vonNeumann κ.ord :=
  choice_mem_vonNeumann_of_isSuccLimit (Cardinal.isSuccLimit_ord hκ.aleph0_lt.le) hx h0

end ZFSet

/-! ### Class closure properties, relativized $\mathrm{ZF}$ schemata, and inner models -/

namespace ZFClass

open FirstOrder FirstOrder.Language

section Defs

variable {M : ZFClass.{u}}

/-- A class `M : ZFClass.{u}` is *rudimentarily closed* if it contains `∅` and `ZFSet.omega` and
is closed under unordered pairs, unary unions, set differences, and Cartesian products. -/
def IsRudimentaryClosed (M : ZFClass.{u}) : Prop :=
  ∅ ∈ M ∧ ZFSet.omega ∈ M ∧ (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ({x, y} : ZFSet.{u}) ∈ M) ∧
    (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ZFSet.sUnion x ∈ M) ∧
    (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → x \ y ∈ M) ∧
    (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ZFSet.prod x y ∈ M)

theorem isRudimentaryClosed_def (M : ZFClass.{u}) :
    M.IsRudimentaryClosed = (∅ ∈ M ∧ ZFSet.omega ∈ M ∧
      (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ({x, y} : ZFSet.{u}) ∈ M) ∧
      (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ZFSet.sUnion x ∈ M) ∧
      (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → x \ y ∈ M) ∧
      (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ZFSet.prod x y ∈ M)) := rfl

@[grind =] theorem isRudimentaryClosed_iff :
    M.IsRudimentaryClosed ↔ ∅ ∈ M ∧ ZFSet.omega ∈ M ∧
      (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ({x, y} : ZFSet.{u}) ∈ M) ∧
      (∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ZFSet.sUnion x ∈ M) ∧
      (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → x \ y ∈ M) ∧
      (∀ ⦃x y : ZFSet.{u}⦄, x ∈ M → y ∈ M → ZFSet.prod x y ∈ M) := Iff.rfl

/-- Every rudimentarily closed class contains `∅`. -/
theorem IsRudimentaryClosed.empty_mem (hM : M.IsRudimentaryClosed) : (∅ : ZFSet.{u}) ∈ M := hM.1

/-- Every rudimentarily closed class contains `ZFSet.omega`. -/
theorem IsRudimentaryClosed.omega_mem (hM : M.IsRudimentaryClosed) : ZFSet.omega ∈ M := hM.2.1

/-- Every rudimentarily closed class is closed under unordered pairs `{x, y}`. -/
theorem IsRudimentaryClosed.upair_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : ({x, y} : ZFSet.{u}) ∈ M := hM.2.2.1 hx hy

/-- Every rudimentarily closed class is closed under unary unions `ZFSet.sUnion x`. -/
theorem IsRudimentaryClosed.sUnion_mem (hM : M.IsRudimentaryClosed) {x : ZFSet.{u}}
    (hx : x ∈ M) : ZFSet.sUnion x ∈ M := hM.2.2.2.1 hx

/-- Every rudimentarily closed class is closed under set differences `x \ y`. -/
theorem IsRudimentaryClosed.sdiff_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : x \ y ∈ M := hM.2.2.2.2.1 hx hy

/-- Every rudimentarily closed class is closed under Cartesian products `ZFSet.prod x y`. -/
theorem IsRudimentaryClosed.prod_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : ZFSet.prod x y ∈ M := hM.2.2.2.2.2 hx hy

/-- A class `M : ZFClass.{u}` is *supertransitive* if `M` is transitive and closed downward under
arbitrary ambient subsets (`x ∈ M` and `y ⊆ x` imply `y ∈ M`). -/
def IsSupertransitive (M : ZFClass.{u}) : Prop :=
  M.IsTransitiveClass ∧ ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ∀ ⦃y : ZFSet.{u}⦄, y ⊆ x → y ∈ M

theorem isSupertransitive_def (M : ZFClass.{u}) : M.IsSupertransitive =
    (M.IsTransitiveClass ∧ ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ∀ ⦃y : ZFSet.{u}⦄, y ⊆ x → y ∈ M) := rfl

@[grind =] theorem isSupertransitive_iff : M.IsSupertransitive ↔
    M.IsTransitiveClass ∧ ∀ ⦃x : ZFSet.{u}⦄, x ∈ M → ∀ ⦃y : ZFSet.{u}⦄, y ⊆ x → y ∈ M := Iff.rfl

/-- Every supertransitive class is a transitive class. -/
theorem IsSupertransitive.isTransitiveClass (hM : M.IsSupertransitive) : M.IsTransitiveClass := hM.1

/-- A supertransitive class contains every ambient subset `y ⊆ x` of any `x ∈ M`. -/
theorem IsSupertransitive.mem_of_subset (hM : M.IsSupertransitive) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hyx : y ⊆ x) : y ∈ M := hM.2 hx hyx

/-- Powerset characterization of `ZFClass.IsSupertransitive`: `M` is supertransitive if and only
if `M` is transitive and `(x.powerset : ZFClass.{u}) ⊆ M` for every `x ∈ M`. -/
theorem isSupertransitive_iff_powerset_subset :
    M.IsSupertransitive ↔ M.IsTransitiveClass ∧ ∀ x ∈ M, (x.powerset : ZFClass.{u}) ⊆ M :=
  and_congr_right' (forall₂_congr fun _ _ ↦
    ⟨fun h _ hy ↦ h (ZFSet.mem_powerset.mp hy), fun h _ hy ↦ h (ZFSet.mem_powerset.mpr hy)⟩)

/-- A class `M : ZFClass.{u}` is *almost universal* if every ambient set `a : ZFSet.{u}` with
`(a : ZFClass.{u}) ⊆ M` is contained in some set `b ∈ M`. -/
def IsAlmostUniversal (M : ZFClass.{u}) : Prop :=
  ∀ a : ZFSet.{u}, (a : ZFClass.{u}) ⊆ M → ∃ b ∈ M, a ⊆ b

theorem isAlmostUniversal_def (M : ZFClass.{u}) :
    M.IsAlmostUniversal = ∀ a : ZFSet.{u}, (a : ZFClass.{u}) ⊆ M → ∃ b ∈ M, a ⊆ b := rfl

@[grind =] theorem isAlmostUniversal_iff :
    M.IsAlmostUniversal ↔ ∀ a : ZFSet.{u}, (a : ZFClass.{u}) ⊆ M → ∃ b ∈ M, a ⊆ b := Iff.rfl

/-- In an almost-universal class `M`, every set `a` with `(a : ZFClass.{u}) ⊆ M` is contained in
some set `b ∈ M`. -/
theorem IsAlmostUniversal.exists_superset (hM : M.IsAlmostUniversal) {a : ZFSet.{u}}
    (ha : (a : ZFClass.{u}) ⊆ M) : ∃ b ∈ M, a ⊆ b := hM a ha

/-- Every almost-universal class is nonempty. -/
theorem IsAlmostUniversal.nonempty (hM : M.IsAlmostUniversal) : M.Nonempty :=
  let ⟨b, hb, _⟩ := hM ∅ (by simp); ⟨b, hb⟩

/-- A class `M : ZFClass.{u}` satisfies *relativized Comprehension* if for every `x ∈ M` and every
`φ : Language.set.Formula (M ⊕ Fin 1)`, `{z ∈ x | z ∈ M ∧ (M, ∈) ⊨ φ[id, z]} ∈ M`. -/
def SatisfiesComprehension (M : ZFClass.{u}) : Prop :=
  ∀ x ∈ M, ∀ φ : Language.set.Formula (M ⊕ Fin 1),
    x.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize (Sum.elim id ![⟨z, hz⟩])) ∈ M

theorem satisfiesComprehension_def (M : ZFClass.{u}) :
    M.SatisfiesComprehension = ∀ x ∈ M, ∀ φ : Language.set.Formula (M ⊕ Fin 1),
      x.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize (Sum.elim id ![⟨z, hz⟩])) ∈ M := rfl

@[grind =] theorem satisfiesComprehension_iff :
    M.SatisfiesComprehension ↔ ∀ x ∈ M, ∀ φ : Language.set.Formula (M ⊕ Fin 1),
      x.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize (Sum.elim id ![⟨z, hz⟩])) ∈ M := Iff.rfl

private lemma realize_relabel_id_iff {n : ℕ}
    (φ : Language.set.Formula (M ⊕ Fin n)) (xs : Fin n → M) :
    (BoundedFormula.relabel (id : M ⊕ Fin n → M ⊕ Fin n) φ).Realize id xs ↔
      φ.Realize (Sum.elim id xs) := by
  rw [BoundedFormula.realize_relabel, Formula.Realize, Fin.castAdd_zero, Fin.cast_refl,
    Function.comp_id, Function.comp_id]
  exact iff_of_eq (congrArg (BoundedFormula.Realize φ (Sum.elim id xs))
    (Subsingleton.elim _ default))

/-- Equivalence between the `Formula (M ⊕ Fin 1)` and `BoundedFormula M 1` formulations of
`ZFClass.SatisfiesComprehension`. -/
theorem satisfiesComprehension_iff_boundedFormula :
    M.SatisfiesComprehension ↔ ∀ x ∈ M, ∀ φ : Language.set.BoundedFormula M 1,
      x.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize id ![⟨z, hz⟩]) ∈ M := by
  refine ⟨fun h x hx φ ↦ ?_, fun h x hx φ ↦ ?_⟩
  · convert h x hx φ.toFormula using 2 with z
    simp only [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
  · convert h x hx (BoundedFormula.relabel (id : M ⊕ Fin 1 → M ⊕ Fin 1) φ) using 2 with z
    simp only [realize_relabel_id_iff]

/-- Comprehension projection: separation of `x ∈ M` by a `Formula (M ⊕ Fin 1)` belongs to `M`. -/
theorem SatisfiesComprehension.sep_mem (hM : M.SatisfiesComprehension) {x : ZFSet.{u}}
    (hx : x ∈ M) (φ : Language.set.Formula (M ⊕ Fin 1)) :
    x.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize (Sum.elim id ![⟨z, hz⟩])) ∈ M := hM x hx φ

/-- Comprehension projection: separation of `x ∈ M` by a `BoundedFormula M 1` belongs to `M`. -/
theorem SatisfiesComprehension.sep_boundedFormula_mem (hM : M.SatisfiesComprehension)
    {x : ZFSet.{u}} (hx : x ∈ M) (φ : Language.set.BoundedFormula M 1) :
    x.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize id ![⟨z, hz⟩]) ∈ M :=
  satisfiesComprehension_iff_boundedFormula.mp hM x hx φ

/-- A class `M : ZFClass.{u}` satisfies *relativized Power Set* if `x.powerset.sep (· ∈ M) ∈ M`
for every `x ∈ M`. -/
def SatisfiesPowerset (M : ZFClass.{u}) : Prop := ∀ x ∈ M, x.powerset.sep (· ∈ M) ∈ M

theorem satisfiesPowerset_def (M : ZFClass.{u}) :
    M.SatisfiesPowerset = ∀ x ∈ M, x.powerset.sep (· ∈ M) ∈ M := rfl

@[grind =] theorem satisfiesPowerset_iff :
    M.SatisfiesPowerset ↔ ∀ x ∈ M, x.powerset.sep (· ∈ M) ∈ M := Iff.rfl

/-- Power-set projection: `x.powerset.sep (· ∈ M) ∈ M` for every `x ∈ M`. -/
theorem SatisfiesPowerset.powerset_sep_mem (hM : M.SatisfiesPowerset) {x : ZFSet.{u}}
    (hx : x ∈ M) : x.powerset.sep (· ∈ M) ∈ M := hM x hx

/-- A class `M : ZFClass.{u}` satisfies *relativized Replacement* if every single-valued
$\mathcal{L}_{\in}$-formula `ψ` on `x ∩ M` in `(M, ∈)` has its exact image as a set `y ∈ M`. -/
def SatisfiesReplacement (M : ZFClass.{u}) : Prop :=
  ∀ x ∈ M, ∀ ψ : Language.set.Formula (M ⊕ Fin 2),
    (∀ a : M, a.val ∈ x → ∃! b : M, ψ.Realize (Sum.elim id ![a, b])) →
    ∃ y ∈ M, ∀ z : ZFSet.{u}, z ∈ y ↔
      ∃ hz : z ∈ M, ∃ a : M, a.val ∈ x ∧ ψ.Realize (Sum.elim id ![a, ⟨z, hz⟩])

theorem satisfiesReplacement_def (M : ZFClass.{u}) :
    M.SatisfiesReplacement = ∀ x ∈ M, ∀ ψ : Language.set.Formula (M ⊕ Fin 2),
      (∀ a : M, a.val ∈ x → ∃! b : M, ψ.Realize (Sum.elim id ![a, b])) →
      ∃ y ∈ M, ∀ z : ZFSet.{u}, z ∈ y ↔
        ∃ hz : z ∈ M, ∃ a : M, a.val ∈ x ∧ ψ.Realize (Sum.elim id ![a, ⟨z, hz⟩]) := rfl

@[grind =] theorem satisfiesReplacement_iff :
    M.SatisfiesReplacement ↔ ∀ x ∈ M, ∀ ψ : Language.set.Formula (M ⊕ Fin 2),
      (∀ a : M, a.val ∈ x → ∃! b : M, ψ.Realize (Sum.elim id ![a, b])) →
      ∃ y ∈ M, ∀ z : ZFSet.{u}, z ∈ y ↔
        ∃ hz : z ∈ M, ∃ a : M, a.val ∈ x ∧ ψ.Realize (Sum.elim id ![a, ⟨z, hz⟩]) := Iff.rfl

/-- Equivalence between the `Formula (M ⊕ Fin 2)` and `BoundedFormula M 2` formulations of
`ZFClass.SatisfiesReplacement`. -/
theorem satisfiesReplacement_iff_boundedFormula :
    M.SatisfiesReplacement ↔ ∀ x ∈ M, ∀ ψ : Language.set.BoundedFormula M 2,
      (∀ a : M, a.val ∈ x → ∃! b : M, ψ.Realize id ![a, b]) →
      ∃ y ∈ M, ∀ z : ZFSet.{u}, z ∈ y ↔
        ∃ hz : z ∈ M, ∃ a : M, a.val ∈ x ∧ ψ.Realize id ![a, ⟨z, hz⟩] := by
  refine ⟨fun h x hx ψ huniq ↦ ?_, fun h x hx ψ huniq ↦ ?_⟩
  · convert h x hx ψ.toFormula ?_ using 4 with y _ z
    · simp only [BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
    · exact fun a ha ↦ by simpa only [BoundedFormula.realize_toFormula, Sum.elim_comp_inl,
        Sum.elim_comp_inr] using huniq a ha
  · convert h x hx (BoundedFormula.relabel (id : M ⊕ Fin 2 → M ⊕ Fin 2) ψ) ?_ using 4 with y _ z
    · simp only [realize_relabel_id_iff]
    · exact fun a ha ↦ by simpa only [realize_relabel_id_iff] using huniq a ha

/-- A class `M : ZFClass.{u}` is a *transitive $\mathrm{ZF}$-model class* if `M` is transitive,
rudimentarily closed, and satisfies relativized Power Set, Comprehension, and Replacement. -/
def IsZFModel (M : ZFClass.{u}) : Prop :=
  M.IsTransitiveClass ∧ M.IsRudimentaryClosed ∧ M.SatisfiesPowerset ∧
    M.SatisfiesComprehension ∧ M.SatisfiesReplacement

theorem isZFModel_def (M : ZFClass.{u}) : M.IsZFModel =
    (M.IsTransitiveClass ∧ M.IsRudimentaryClosed ∧ M.SatisfiesPowerset ∧
      M.SatisfiesComprehension ∧ M.SatisfiesReplacement) := rfl

@[grind =] theorem isZFModel_iff : M.IsZFModel ↔
    M.IsTransitiveClass ∧ M.IsRudimentaryClosed ∧ M.SatisfiesPowerset ∧
      M.SatisfiesComprehension ∧ M.SatisfiesReplacement := Iff.rfl

/-- Every transitive $\mathrm{ZF}$-model class is transitive. -/
theorem IsZFModel.isTransitiveClass (hM : M.IsZFModel) : M.IsTransitiveClass := hM.1

/-- Every transitive $\mathrm{ZF}$-model class is rudimentarily closed. -/
theorem IsZFModel.isRudimentaryClosed (hM : M.IsZFModel) : M.IsRudimentaryClosed := hM.2.1

/-- Every transitive $\mathrm{ZF}$-model class satisfies relativized Power Set. -/
theorem IsZFModel.satisfiesPowerset (hM : M.IsZFModel) : M.SatisfiesPowerset := hM.2.2.1

/-- Every transitive $\mathrm{ZF}$-model class satisfies relativized Comprehension. -/
theorem IsZFModel.satisfiesComprehension (hM : M.IsZFModel) : M.SatisfiesComprehension :=
  hM.2.2.2.1

/-- Every transitive $\mathrm{ZF}$-model class satisfies relativized Replacement. -/
theorem IsZFModel.satisfiesReplacement (hM : M.IsZFModel) : M.SatisfiesReplacement := hM.2.2.2.2

/-- A class `M : ZFClass.{u}` is an *inner model of $\mathrm{ZF}$* if `M` is a transitive
$\mathrm{ZF}$-model class that is almost universal and contains every `α.toZFSet`. -/
def IsInnerModel (M : ZFClass.{u}) : Prop :=
  M.IsZFModel ∧ M.IsAlmostUniversal ∧ ∀ α : Ordinal.{u}, α.toZFSet ∈ M

theorem isInnerModel_def (M : ZFClass.{u}) :
    M.IsInnerModel = (M.IsZFModel ∧ M.IsAlmostUniversal ∧ ∀ α : Ordinal.{u}, α.toZFSet ∈ M) := rfl

/-- Unfolding equivalence for `ZFClass.IsInnerModel` in terms of `ZFClass.IsZFModel`,
`ZFClass.IsAlmostUniversal`, and ordinal containment. -/
@[grind =] theorem isInnerModel_iff_isZFModel :
    M.IsInnerModel ↔ M.IsZFModel ∧ M.IsAlmostUniversal ∧ ∀ α : Ordinal.{u}, α.toZFSet ∈ M := Iff.rfl

/-- Every inner model of $\mathrm{ZF}$ is a transitive $\mathrm{ZF}$-model class. -/
theorem IsInnerModel.isZFModel (hM : M.IsInnerModel) : M.IsZFModel := hM.1

/-- Every inner model of $\mathrm{ZF}$ is a transitive class. -/
theorem IsInnerModel.isTransitiveClass (hM : M.IsInnerModel) : M.IsTransitiveClass :=
  hM.isZFModel.isTransitiveClass

/-- Every inner model of $\mathrm{ZF}$ is rudimentarily closed. -/
theorem IsInnerModel.isRudimentaryClosed (hM : M.IsInnerModel) : M.IsRudimentaryClosed :=
  hM.isZFModel.isRudimentaryClosed

/-- Every inner model of $\mathrm{ZF}$ satisfies relativized Power Set. -/
theorem IsInnerModel.satisfiesPowerset (hM : M.IsInnerModel) : M.SatisfiesPowerset :=
  hM.isZFModel.satisfiesPowerset

/-- Every inner model of $\mathrm{ZF}$ satisfies relativized Comprehension. -/
theorem IsInnerModel.satisfiesComprehension (hM : M.IsInnerModel) : M.SatisfiesComprehension :=
  hM.isZFModel.satisfiesComprehension

/-- Every inner model of $\mathrm{ZF}$ satisfies relativized Replacement. -/
theorem IsInnerModel.satisfiesReplacement (hM : M.IsInnerModel) : M.SatisfiesReplacement :=
  hM.isZFModel.satisfiesReplacement

/-- Every inner model of $\mathrm{ZF}$ is almost universal. -/
theorem IsInnerModel.isAlmostUniversal (hM : M.IsInnerModel) : M.IsAlmostUniversal := hM.2.1

/-- Every inner model of $\mathrm{ZF}$ contains every von Neumann ordinal `α.toZFSet`. -/
theorem IsInnerModel.toZFSet_mem (hM : M.IsInnerModel) (α : Ordinal.{u}) : α.toZFSet ∈ M :=
  hM.2.2 α

/-- Containing `α.toZFSet` for all `α` is equivalent to containing all `ZFSet.IsOrdinal` sets. -/
theorem forall_toZFSet_mem_iff_forall_isOrdinal_mem :
    (∀ α : Ordinal.{u}, α.toZFSet ∈ M) ↔ ∀ x : ZFSet.{u}, x.IsOrdinal → x ∈ M :=
  ⟨fun h _ hx ↦ hx.toZFSet_rank_eq ▸ h _, fun h α ↦ h α.toZFSet (ZFSet.isOrdinal_toZFSet α)⟩

/-- Every inner model contains all ZFC sets satisfying `ZFSet.IsOrdinal`. -/
theorem IsInnerModel.mem_of_isOrdinal (hM : M.IsInnerModel) {x : ZFSet.{u}} (hx : x.IsOrdinal) :
    x ∈ M := forall_toZFSet_mem_iff_forall_isOrdinal_mem.mp hM.toZFSet_mem x hx

/-- Reformulation of `ZFClass.IsInnerModel` using `ZFSet.IsOrdinal` instead of `Ordinal.toZFSet`. -/
theorem isInnerModel_iff_forall_isOrdinal :
    M.IsInnerModel ↔ M.IsZFModel ∧ M.IsAlmostUniversal ∧ ∀ x : ZFSet.{u}, x.IsOrdinal → x ∈ M := by
  rw [isInnerModel_iff_isZFModel, forall_toZFSet_mem_iff_forall_isOrdinal_mem]

end Defs

/-! ### Rudimentary closure calculus and the almost-universality criterion -/

section ClosureCalculus

variable {M : ZFClass.{u}}

/-- Every rudimentarily closed class is closed under singletons `{x}`. -/
theorem IsRudimentaryClosed.singleton_mem (hM : M.IsRudimentaryClosed) {x : ZFSet.{u}}
    (hx : x ∈ M) : ({x} : ZFSet.{u}) ∈ M :=
  (show ({x, x} : ZFSet.{u}) = {x} by ext; simp) ▸ hM.upair_mem hx hx

/-- Every rudimentarily closed class is closed under binary unions `x ∪ y`. -/
theorem IsRudimentaryClosed.union_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : x ∪ y ∈ M :=
  ZFSet.sUnion_pair x y ▸ hM.sUnion_mem (hM.upair_mem hx hy)

/-- Every rudimentarily closed class is closed under binary intersections `x ∩ y`. -/
theorem IsRudimentaryClosed.inter_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : x ∩ y ∈ M :=
  (show x \ (x \ y) = x ∩ y by ext; simp; tauto) ▸ hM.sdiff_mem hx (hM.sdiff_mem hx hy)

/-- Every rudimentarily closed class is closed under `insert x y`. -/
theorem IsRudimentaryClosed.insert_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : insert x y ∈ M :=
  ZFSet.insert_eq x y ▸ hM.union_mem (hM.singleton_mem hx) hy

/-- Every rudimentarily closed class is closed under Kuratowski ordered pairs `ZFSet.pair x y`. -/
theorem IsRudimentaryClosed.pair_mem (hM : M.IsRudimentaryClosed) {x y : ZFSet.{u}}
    (hx : x ∈ M) (hy : y ∈ M) : ZFSet.pair x y ∈ M :=
  hM.upair_mem (hM.singleton_mem hx) (hM.upair_mem hx hy)

/-- Every rudimentarily closed class is closed under ordinal successors `insert x x`. -/
theorem IsRudimentaryClosed.succ_mem (hM : M.IsRudimentaryClosed) {x : ZFSet.{u}}
    (hx : x ∈ M) : insert x x ∈ M := hM.insert_mem hx hx

/-- Every rudimentarily closed class contains every finite ordinal `(n : Ordinal.{u}).toZFSet`. -/
theorem IsRudimentaryClosed.natCast_toZFSet_mem (hM : M.IsRudimentaryClosed) :
    ∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ M
  | 0 => by simpa using hM.empty_mem
  | n + 1 => by
    rw [Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
    exact hM.succ_mem (hM.natCast_toZFSet_mem n)

/-- Every rudimentarily closed class contains every element of `ZFSet.omega`. -/
theorem IsRudimentaryClosed.mem_of_mem_omega (hM : M.IsRudimentaryClosed) {z : ZFSet.{u}}
    (hz : z ∈ ZFSet.omega) : z ∈ M := by
  rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff] at hz
  obtain ⟨o, ho, rfl⟩ := hz; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho
  exact hM.natCast_toZFSet_mem n

/-- Every rudimentarily closed class is closed under `Fin m`-indexed `ZFSet.range` families. -/
theorem IsRudimentaryClosed.range_fin_mem (hM : M.IsRudimentaryClosed) :
    ∀ {m : ℕ} {g : Fin m → ZFSet.{u}}, (∀ i, g i ∈ M) → ZFSet.range g ∈ M
  | 0, g, _ => (show ZFSet.range g = ∅ by ext; simp) ▸ hM.empty_mem
  | m + 1, g, hg =>
    (show ZFSet.range g = insert (g 0) (ZFSet.range fun i : Fin m ↦ g i.succ) by
      ext z; simp [Fin.exists_fin_succ, eq_comm]) ▸
      hM.insert_mem (hg 0) (hM.range_fin_mem fun i ↦ hg i.succ)

/-- Every supertransitive class satisfies relativized Comprehension. -/
theorem IsSupertransitive.satisfiesComprehension (hM : M.IsSupertransitive) :
    M.SatisfiesComprehension := fun _ hx _ ↦ hM.mem_of_subset hx ZFSet.sep_subset

/-- In a supertransitive class `M`, `x.powerset.sep (· ∈ M) = x.powerset` for every `x ∈ M`. -/
theorem IsSupertransitive.powerset_sep_eq (hM : M.IsSupertransitive) {x : ZFSet.{u}}
    (hx : x ∈ M) : x.powerset.sep (· ∈ M) = x.powerset := by
  ext y; simp only [ZFSet.mem_sep, ZFSet.mem_powerset, and_iff_left_iff_imp]
  exact hM.mem_of_subset hx

/-- **Almost-Universality Criterion for Power Set**: every transitive, almost-universal class
satisfying relativized Comprehension also satisfies relativized Power Set. -/
theorem IsAlmostUniversal.satisfiesPowerset (hM : M.IsTransitiveClass)
    (halm : M.IsAlmostUniversal) (hcomp : M.SatisfiesComprehension) : M.SatisfiesPowerset := by
  intro x hx
  obtain ⟨b, hb, hab⟩ := halm (x.powerset.sep (· ∈ M)) fun y hy ↦ (ZFSet.mem_sep.mp hy).2
  let φ : Language.set.BoundedFormula M 1 := BoundedFormula.bdAll (Term.var (Sum.inr 0))
    ((Term.var (Sum.inr 1)).bdMem (Term.var (Sum.inl ⟨x, hx⟩)))
  have hsep := hcomp.sep_boundedFormula_mem hb φ
  suffices h_eq :
      x.powerset.sep (· ∈ M) = b.sep (fun y ↦ ∃ hy : y ∈ M, φ.Realize id ![⟨y, hy⟩]) by
    rwa [h_eq]
  ext y
  simp only [φ, ZFSet.mem_sep, ZFSet.mem_powerset, BoundedFormula.realize_bdAll,
    Term.realize_bdMem, relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, id_eq]
  exact ⟨fun ⟨hyx, hyM⟩ ↦
      ⟨hab (ZFSet.mem_sep.mpr ⟨ZFSet.mem_powerset.mpr hyx, hyM⟩), hyM, fun _ huy ↦ hyx huy⟩,
    fun ⟨_, hyM, hsub⟩ ↦ ⟨fun z hzy ↦ hsub ⟨z, hM.mem_of_mem hyM hzy⟩ hzy, hyM⟩⟩

/-- **Almost-Universality Criterion for Replacement**: every almost-universal class satisfying
relativized Comprehension also satisfies relativized Replacement. -/
theorem IsAlmostUniversal.satisfiesReplacement (halm : M.IsAlmostUniversal)
    (hcomp : M.SatisfiesComprehension) : M.SatisfiesReplacement := by
  classical
  intro x hx ψ huniq
  let f : x → ZFSet.{u} := fun u ↦
    if hu : u.val ∈ M then (Classical.choose (huniq ⟨u.val, hu⟩ u.property)).val else x
  have hfM : (ZFSet.range f : ZFClass.{u}) ⊆ M := by
    intro z hz; obtain ⟨u, rfl⟩ := ZFSet.mem_range.mp hz; dsimp only [f]
    split_ifs with hu; exacts [(Classical.choose (huniq ⟨u.val, hu⟩ u.property)).property, hx]
  obtain ⟨b, hb, hsub⟩ := halm (ZFSet.range f) hfM
  let g : M ⊕ Fin 2 → (M ⊕ Fin 1) ⊕ Fin 1 :=
    Sum.elim (Sum.inl ∘ Sum.inl) ![Sum.inr 0, Sum.inl (Sum.inr 0)]
  let θ : Language.set.BoundedFormula (M ⊕ Fin 1) 1 :=
    ((Term.var (Sum.inr 0)).bdMem (Term.var (Sum.inl (Sum.inl ⟨x, hx⟩)))) ⊓
      BoundedFormula.relabel g ψ
  let φ : Language.set.Formula (M ⊕ Fin 1) := θ.ex
  have hθ : ∀ v : M, φ.Realize (Sum.elim id ![v]) ↔
      ∃ a : M, a.val ∈ x ∧ ψ.Realize (Sum.elim id ![a, v]) := by
    intro v; rw [Formula.Realize, BoundedFormula.realize_ex]; refine exists_congr fun a ↦ ?_
    rw [show Fin.snoc (default : Fin 0 → M) a = ![a] from funext (Fin.forall_fin_one.mpr rfl)]
    simp only [θ, BoundedFormula.realize_inf, Term.realize_bdMem, relMap_memSymb,
      Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_var, Sum.elim_inr, Sum.elim_inl,
      BoundedFormula.realize_relabel, Fin.castAdd_zero, Fin.cast_refl, Function.comp_id]
    refine and_congr_right' ?_
    rw [show (![a] ∘ Fin.natAdd 1 : Fin 0 → M) = default from Subsingleton.elim _ _,
      ← Formula.Realize]
    refine iff_of_eq (congrArg ψ.Realize (funext fun t ↦ ?_))
    rcases t with m | i; · rfl
    exact match i with | 0 => rfl | 1 => rfl
  refine ⟨b.sep (fun z ↦ ∃ hz : z ∈ M, φ.Realize (Sum.elim id ![⟨z, hz⟩])),
    hcomp b hb φ, fun z ↦ ?_⟩
  rw [ZFSet.mem_sep]; refine ⟨fun ⟨_, hz, h⟩ ↦ ⟨hz, (hθ ⟨z, hz⟩).mp h⟩, ?_⟩
  rintro ⟨hz, a, hax, hψ⟩
  have hchoose := (Classical.choose_spec (huniq a hax)).2 ⟨z, hz⟩ hψ
  refine ⟨hsub (ZFSet.mem_range.mpr ⟨⟨a.val, hax⟩, ?_⟩), hz, (hθ ⟨z, hz⟩).mpr ⟨a, hax, hψ⟩⟩
  dsimp only [f]; split_ifs with h; exacts [congrArg Subtype.val hchoose.symm, (h a.property).elim]

/-- **Almost-Universality Criterion for $\mathrm{ZF}$ Models**: every transitive, rudimentarily
closed, almost-universal class satisfying relativized Comprehension is a $\mathrm{ZF}$-model. -/
theorem isZFModel_of_isAlmostUniversal (hM : M.IsTransitiveClass)
    (hrud : M.IsRudimentaryClosed) (halm : M.IsAlmostUniversal)
    (hcomp : M.SatisfiesComprehension) : M.IsZFModel :=
  ⟨hM, hrud, halm.satisfiesPowerset hM hcomp, hcomp, halm.satisfiesReplacement hcomp⟩

/-- **Almost-Universality Criterion for Inner Models**: `M.IsInnerModel` holds if and only if `M`
is transitive, rudimentarily closed, almost universal, satisfies relativized Comprehension, and
contains every von Neumann ordinal `α.toZFSet`. -/
theorem isInnerModel_iff :
    M.IsInnerModel ↔ M.IsTransitiveClass ∧ M.IsRudimentaryClosed ∧ M.IsAlmostUniversal ∧
      M.SatisfiesComprehension ∧ ∀ α : Ordinal.{u}, α.toZFSet ∈ M :=
  ⟨fun h ↦ ⟨h.isTransitiveClass, h.isRudimentaryClosed, h.isAlmostUniversal,
      h.satisfiesComprehension, h.toZFSet_mem⟩,
    fun ⟨hM, hrud, halm, hcomp, hord⟩ ↦
      ⟨isZFModel_of_isAlmostUniversal hM hrud halm hcomp, halm, hord⟩⟩

end ClosureCalculus

/-! ### Proper-classness, rank slices, and the cumulative-filtration criterion -/

section ProperClassAndFiltration

/-- Any class containing all von Neumann ordinals is a proper class (not set-sized in `V`). -/
theorem notCMem_univ_of_forall_toZFSet_mem {M : ZFClass.{u}}
    (hord : ∀ α : Ordinal.{u}, α.toZFSet ∈ M) : M ᶜ∉ (.univ : ZFClass.{u}) := by
  intro hset; obtain ⟨s, hs⟩ := cmem_univ.mp hset
  refine ZFSet.isOrdinal_notCMem_univ (cmem_univ.mpr ⟨s.sep ZFSet.IsOrdinal, ?_⟩)
  ext x; simp only [SetLike.mem_coe, ZFSet.mem_sep, Set.mem_ofPred_eq, and_iff_right_iff_imp]
  intro hx; have hxM : x ∈ M := forall_toZFSet_mem_iff_forall_isOrdinal_mem.mp hord x hx
  rwa [← hs] at hxM

/-- Every inner model of $\mathrm{ZF}$ is a proper class (not set-sized in `V`). -/
theorem IsInnerModel.notCMem_univ {M : ZFClass.{u}} (hM : M.IsInnerModel) :
    M ᶜ∉ (.univ : ZFClass.{u}) := notCMem_univ_of_forall_toZFSet_mem hM.toZFSet_mem

/-- Every inner model `M` contains the von Neumann rank `x.rank.toZFSet` of every set `x`. -/
theorem IsInnerModel.rank_toZFSet_mem {M : ZFClass.{u}} (hM : M.IsInnerModel)
    {x : ZFSet.{u}} : x.rank.toZFSet ∈ M := hM.toZFSet_mem x.rank

/-- Coercion of `(ZFSet.vonNeumann α).sep (· ∈ M)` equals `M ∩ ZFSet.vonNeumann α`. -/
theorem coe_sep_vonNeumann (M : ZFClass.{u}) (α : Ordinal.{u}) :
    (((ZFSet.vonNeumann α).sep (· ∈ M) : ZFSet.{u}) : ZFClass.{u}) =
      M ∩ (ZFSet.vonNeumann α : ZFClass.{u}) := by ext x; simp [and_comm]

/-- For every class `M` and ordinal `α`, `M ∩ ZFSet.vonNeumann α` is set-sized in `V`. -/
theorem inter_vonNeumann_cmem_univ (M : ZFClass.{u}) (α : Ordinal.{u}) :
    (M ∩ (ZFSet.vonNeumann α : ZFClass.{u})) ᶜ∈ (.univ : ZFClass.{u}) :=
  cmem_univ.mpr ⟨(ZFSet.vonNeumann α).sep (· ∈ M), coe_sep_vonNeumann M α⟩

/-- If `M` is a transitive class, `(ZFSet.vonNeumann α).sep (· ∈ M)` is a transitive ZFC set. -/
theorem IsTransitiveClass.isTransitive_sep_vonNeumann {M : ZFClass.{u}}
    (hM : M.IsTransitiveClass) (α : Ordinal.{u}) :
    ((ZFSet.vonNeumann α).sep (· ∈ M)).IsTransitive := fun _ hx _ hyx ↦ by
  rw [ZFSet.mem_sep] at hx ⊢
  exact ⟨(ZFSet.isTransitive_vonNeumann α).mem_trans hyx hx.1, hM.mem_of_mem hx.2 hyx⟩

/-- Every class `M` equals the union across all ordinals `α` of `M ∩ ZFSet.vonNeumann α`. -/
theorem iUnion_inter_vonNeumann (M : ZFClass.{u}) :
    (⋃ α : Ordinal.{u}, M ∩ (ZFSet.vonNeumann α : ZFClass.{u})) = M := by
  rw [← Set.inter_iUnion, ZFSet.iUnion_vonNeumann, Set.inter_univ]

/-- Any class exhausted by an ordinal-indexed union of transitive sets is a transitive class. -/
theorem isTransitiveClass_of_filtration {W : Ordinal.{u} → ZFSet.{u}} {M : ZFClass.{u}}
    (htrans : ∀ α, (W α).IsTransitive) (hunion : (⋃ α, (W α : ZFClass.{u})) = M) :
    M.IsTransitiveClass :=
  hunion ▸ isTransitiveClass_iUnion fun α ↦ isTransitiveClass_coe_iff.mpr (htrans α)

/-- Any class exhausted by a monotone ordinal-indexed hierarchy `(W α)` with `W α ∈ M` for every
`α` is almost universal. -/
theorem isAlmostUniversal_of_filtration {W : Ordinal.{u} → ZFSet.{u}} {M : ZFClass.{u}}
    (hmono : Monotone W) (hunion : (⋃ α, (W α : ZFClass.{u})) = M)
    (hmem : ∀ α, W α ∈ M) : M.IsAlmostUniversal := by
  classical
  intro a ha
  have hex : ∀ i : Shrink.{u} a, ∃ α : Ordinal.{u}, ((equivShrink.{u} a).symm i).val ∈ W α := by
    intro i; have hiM : ((equivShrink.{u} a).symm i).val ∈ M :=
        ha ((equivShrink.{u} a).symm i).property
    rwa [← hunion, Set.mem_iUnion] at hiM
  let γ : Shrink.{u} a → Ordinal.{u} := fun i ↦ Classical.choose (hex i)
  refine ⟨W (⨆ i, γ i), hmem _, fun z hza ↦ ?_⟩
  let i : Shrink.{u} a := equivShrink.{u} a ⟨z, hza⟩
  have hzi : ((equivShrink.{u} a).symm i).val ∈ W (γ i) := Classical.choose_spec (hex i)
  rw [Equiv.symm_apply_apply] at hzi; exact hmono (Ordinal.le_iSup γ i) hzi

/-- **Cumulative-Filtration Criterion**: if `(W α)` is a monotone ordinal-indexed hierarchy of
transitive sets with `M = ⋃ α, W α` and `W α ∈ M` for all `α`, then `M` is transitive and almost
universal. -/
theorem isTransitiveClass_and_isAlmostUniversal_of_filtration
    {W : Ordinal.{u} → ZFSet.{u}} {M : ZFClass.{u}}
    (hmono : Monotone W) (htrans : ∀ α, (W α).IsTransitive)
    (hunion : (⋃ α, (W α : ZFClass.{u})) = M) (hmem : ∀ α, W α ∈ M) :
    M.IsTransitiveClass ∧ M.IsAlmostUniversal :=
  ⟨isTransitiveClass_of_filtration htrans hunion, isAlmostUniversal_of_filtration hmono hunion hmem⟩

end ProperClassAndFiltration

/-! ### Universal inner model $V$ and inaccessible rank universes $V_{\mathrm{ord}(\kappa)}$ -/

section UnivAndInaccessible

/-- The ambient universe `Set.univ : ZFClass.{u}` is supertransitive. -/
@[simp] theorem isSupertransitive_univ : IsSupertransitive (Set.univ : ZFClass.{u}) :=
  ⟨isTransitiveClass_univ, fun _ _ _ _ ↦ trivial⟩

/-- The ambient universe `Set.univ : ZFClass.{u}` is almost universal. -/
@[simp] theorem isAlmostUniversal_univ : IsAlmostUniversal (Set.univ : ZFClass.{u}) :=
  fun a _ ↦ ⟨a, trivial, fun _ hz ↦ hz⟩

/-- The ambient universe `Set.univ : ZFClass.{u}` is rudimentarily closed. -/
@[simp] theorem isRudimentaryClosed_univ : IsRudimentaryClosed (Set.univ : ZFClass.{u}) :=
  ⟨trivial, trivial, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ trivial⟩

/-- The ambient universe `Set.univ : ZFClass.{u}` satisfies relativized Comprehension. -/
@[simp] theorem satisfiesComprehension_univ : SatisfiesComprehension (Set.univ : ZFClass.{u}) :=
  isSupertransitive_univ.satisfiesComprehension

/-- The ambient universe `Set.univ : ZFClass.{u}` satisfies relativized Power Set. -/
@[simp] theorem satisfiesPowerset_univ : SatisfiesPowerset (Set.univ : ZFClass.{u}) :=
  isAlmostUniversal_univ.satisfiesPowerset isTransitiveClass_univ satisfiesComprehension_univ

/-- The ambient universe `Set.univ : ZFClass.{u}` satisfies relativized Replacement. -/
@[simp] theorem satisfiesReplacement_univ : SatisfiesReplacement (Set.univ : ZFClass.{u}) :=
  isAlmostUniversal_univ.satisfiesReplacement satisfiesComprehension_univ

/-- The ambient universe `Set.univ : ZFClass.{u}` is a transitive $\mathrm{ZF}$-model class. -/
@[simp] theorem isZFModel_univ : IsZFModel (Set.univ : ZFClass.{u}) :=
  isZFModel_of_isAlmostUniversal isTransitiveClass_univ isRudimentaryClosed_univ
    isAlmostUniversal_univ satisfiesComprehension_univ

/-- The ambient universe `Set.univ : ZFClass.{u}` is an inner model of $\mathrm{ZF}$. -/
@[simp] theorem isInnerModel_univ : IsInnerModel (Set.univ : ZFClass.{u}) :=
  ⟨isZFModel_univ, isAlmostUniversal_univ, fun _ ↦ trivial⟩

/-- For every ordinal `o`, `(ZFSet.vonNeumann o : ZFClass.{u})` is set-sized in `V`. -/
theorem vonNeumann_cmem_univ (o : Ordinal.{u}) :
    (ZFSet.vonNeumann o : ZFClass.{u}) ᶜ∈ (.univ : ZFClass.{u}) :=
  cmem_univ.mpr ⟨ZFSet.vonNeumann o, rfl⟩

/-- For every ordinal `o`, `(ZFSet.vonNeumann o : ZFClass.{u})` is supertransitive. -/
@[simp] theorem isSupertransitive_vonNeumann (o : Ordinal.{u}) :
    IsSupertransitive (ZFSet.vonNeumann o : ZFClass.{u}) :=
  ⟨isTransitiveClass_coe_iff.mpr (ZFSet.isTransitive_vonNeumann o),
    fun _ hx _ hyx ↦ ZFSet.mem_vonNeumann_of_subset hyx hx⟩

/-- For every ordinal `o`, `(ZFSet.vonNeumann o : ZFClass.{u})` satisfies Comprehension. -/
@[simp] theorem satisfiesComprehension_vonNeumann (o : Ordinal.{u}) :
    SatisfiesComprehension (ZFSet.vonNeumann o : ZFClass.{u}) :=
  (isSupertransitive_vonNeumann o).satisfiesComprehension

/-- At any limit ordinal `o`, `(ZFSet.vonNeumann o : ZFClass.{u})` satisfies Power Set. -/
theorem satisfiesPowerset_vonNeumann_of_isSuccLimit {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) :
    SatisfiesPowerset (ZFSet.vonNeumann o : ZFClass.{u}) := fun x hx ↦ by
  rw [(isSupertransitive_vonNeumann o).powerset_sep_eq hx]
  exact ZFSet.mem_vonNeumann.mpr
    (ZFSet.rank_powerset x ▸ ho.succ_lt (ZFSet.mem_vonNeumann.mp hx))

/-- At any limit ordinal `o > ω`, `(ZFSet.vonNeumann o : ZFClass.{u})` is rudimentarily closed. -/
theorem isRudimentaryClosed_vonNeumann_of_omega0_lt_of_isSuccLimit {o : Ordinal.{u}}
    (hω : Ordinal.omega0 < o) (ho : Order.IsSuccLimit o) :
    IsRudimentaryClosed (ZFSet.vonNeumann o : ZFClass.{u}) := by
  refine ⟨ZFSet.mem_vonNeumann.mpr (by simpa using Ordinal.omega0_pos.trans hω),
    ZFSet.mem_vonNeumann.mpr (by simpa using hω), ?_,
    fun x hx ↦ ZFSet.mem_vonNeumann.mpr ((ZFSet.rank_sUnion_le x).trans_lt
      (ZFSet.mem_vonNeumann.mp hx)),
    fun _ _ hx _ ↦ ZFSet.mem_vonNeumann_of_subset (fun _ hz ↦ (ZFSet.mem_sdiff.mp hz).1) hx,
    fun _ _ hx hy ↦ ZFSet.prod_mem_vonNeumann_of_isSuccLimit ho hx hy⟩
  intro x y hx hy; rw [SetLike.mem_coe, ZFSet.mem_vonNeumann, ZFSet.rank_pair]
  exact max_lt (ho.succ_lt (ZFSet.mem_vonNeumann.mp hx)) (ho.succ_lt (ZFSet.mem_vonNeumann.mp hy))

/-- Whenever `κ` is a regular strong limit cardinal, `(ZFSet.vonNeumann κ.ord : ZFClass.{u})`
satisfies relativized Replacement. -/
theorem satisfiesReplacement_vonNeumann_of_isRegular_of_isStrongLimit {κ : Cardinal.{u}}
    (hreg : κ.IsRegular) (hlim : κ.IsStrongLimit) :
    SatisfiesReplacement (ZFSet.vonNeumann κ.ord : ZFClass.{u}) := by
  classical
  have hH : ZFSet.hereditarilyLT κ = ZFSet.vonNeumann κ.ord :=
    ZFSet.hereditarilyLT_eq_vonNeumann_of_isRegular_of_isStrongLimit hreg hlim
  let M : ZFClass.{u} := (ZFSet.vonNeumann κ.ord : ZFClass.{u})
  intro x hx ψ huniq
  have hx_card : x.card < κ := (ZFSet.mem_hereditarilyLT_iff.mp (hH.symm ▸ hx)).2.card_lt
  have huM : ∀ u : x, u.val ∈ M :=
      fun u ↦ (ZFSet.isTransitive_vonNeumann κ.ord).mem_trans u.property hx
  let F : x → M := fun u ↦ Classical.choose (huniq ⟨u.val, huM u⟩ u.property)
  have hyH : ZFSet.range (fun u : x ↦ (F u).val) ∈ ZFSet.hereditarilyLT κ :=
    ZFSet.range_mem_hereditarilyLT hreg hx_card fun u ↦ hH.symm ▸ (F u).property
  refine ⟨ZFSet.range (fun u : x ↦ (F u).val), hH ▸ hyH, fun z ↦ ?_⟩
  rw [ZFSet.mem_range]
  refine ⟨fun ⟨u, hfu⟩ ↦ hfu ▸
    ⟨(F u).property, ⟨u.val, huM u⟩, u.property, (Classical.choose_spec
        (huniq ⟨u.val, huM u⟩ u.property)).1⟩, ?_⟩
  rintro ⟨hz, a, hax, hψ⟩
  have hchoose := (Classical.choose_spec (huniq ⟨a.val, huM ⟨a.val, hax⟩⟩ hax)).2 ⟨z, hz⟩ hψ
  exact ⟨⟨a.val, hax⟩, congrArg Subtype.val hchoose.symm⟩

/-- If `κ` is strongly inaccessible, `(ZFSet.vonNeumann κ.ord : ZFClass.{u})` satisfies
relativized Replacement. -/
theorem satisfiesReplacement_vonNeumann_of_isInaccessible {κ : Cardinal.{u}}
    (hκ : κ.IsInaccessible) : SatisfiesReplacement (ZFSet.vonNeumann κ.ord : ZFClass.{u}) :=
  satisfiesReplacement_vonNeumann_of_isRegular_of_isStrongLimit hκ.isRegular hκ.isStrongLimit

/-- If `κ` is strongly inaccessible, `(ZFSet.vonNeumann κ.ord : ZFClass.{u})` is a transitive
$\mathrm{ZF}$-model class. -/
theorem isZFModel_vonNeumann_of_isInaccessible {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    IsZFModel (ZFSet.vonNeumann κ.ord : ZFClass.{u}) :=
  have hω : Ordinal.omega0 < κ.ord := Cardinal.ord_aleph0 ▸ Cardinal.ord_strictMono hκ.aleph0_lt
  have hlim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.aleph0_lt.le
  ⟨(isSupertransitive_vonNeumann κ.ord).isTransitiveClass,
    isRudimentaryClosed_vonNeumann_of_omega0_lt_of_isSuccLimit hω hlim,
    satisfiesPowerset_vonNeumann_of_isSuccLimit hlim, satisfiesComprehension_vonNeumann κ.ord,
    satisfiesReplacement_vonNeumann_of_isInaccessible hκ⟩

/-- No von Neumann stage `(ZFSet.vonNeumann o : ZFClass.{u})` is almost universal. -/
@[simp] theorem not_isAlmostUniversal_vonNeumann (o : Ordinal.{u}) :
    ¬ IsAlmostUniversal (ZFSet.vonNeumann o : ZFClass.{u}) := by
  intro halm; obtain ⟨b, hb, hsub⟩ := halm (ZFSet.vonNeumann o) fun _ hz ↦ hz
  exact ((ZFSet.rank_vonNeumann o ▸ ZFSet.rank_mono hsub).trans_lt
    (ZFSet.mem_vonNeumann.mp hb)).false

/-- No von Neumann stage `(ZFSet.vonNeumann o : ZFClass.{u})` is an inner model of $\mathrm{ZF}$. -/
@[simp] theorem not_isInnerModel_vonNeumann (o : Ordinal.{u}) :
    ¬ IsInnerModel (ZFSet.vonNeumann o : ZFClass.{u}) :=
  fun h ↦ ZFSet.self_toZFSet_notMem_vonNeumann o (h.toZFSet_mem o)

/-- Unconditional witness in `ZFClass.{u + 1}` separating `ZFClass.IsZFModel` from
`ZFClass.IsInnerModel` via `Cardinal.IsInaccessible.univ.{u, u + 1}`. -/
theorem exists_isZFModel_not_isInnerModel :
    ∃ M : ZFClass.{u + 1}, M.IsZFModel ∧ ¬ M.IsInnerModel :=
  ⟨(ZFSet.vonNeumann (Cardinal.univ.{u, u + 1}).ord : ZFClass.{u + 1}),
    isZFModel_vonNeumann_of_isInaccessible Cardinal.IsInaccessible.univ.{u, u + 1},
    not_isInnerModel_vonNeumann _⟩

end UnivAndInaccessible

/-! ### Sharp rank counterexamples: finite stages, $V_\omega$, and $V_{\omega + \omega}$ -/

section Counterexamples

/-- The transitive class `((3 : Ordinal.{u}).toZFSet : ZFClass.{u})` is not supertransitive. -/
theorem not_isSupertransitive_three_toZFSet :
    ¬ IsSupertransitive (((3 : Ordinal.{u}).toZFSet : ZFSet.{u}) : ZFClass.{u}) := by
  intro hsup
  have h2 : (2 : Ordinal.{u}).toZFSet ∈ (3 : Ordinal.{u}).toZFSet :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast (by omega : 2 < 3))
  have hsub : ({{∅}} : ZFSet.{u}) ⊆ (2 : Ordinal.{u}).toZFSet := fun z hz ↦ by
    rw [ZFSet.mem_singleton] at hz; subst hz
    rw [← show (1 : Ordinal.{u}).toZFSet = {∅} by simpa using Ordinal.toZFSet_add_one 0]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast (by omega : 1 < 2))
  exact ZFSet.not_isTransitive_singleton_singleton_empty
    (((ZFSet.isOrdinal_toZFSet 3).mem (hsup.mem_of_subset h2 hsub)).isTransitive)

/-- The transitive class `((3 : Ordinal.{u}).toZFSet : ZFClass.{u})` fails Comprehension. -/
theorem not_satisfiesComprehension_three_toZFSet :
    ¬ SatisfiesComprehension (((3 : Ordinal.{u}).toZFSet : ZFSet.{u}) : ZFClass.{u}) := by
  intro hcomp
  let M : ZFClass.{u} := (((3 : Ordinal.{u}).toZFSet : ZFSet.{u}) : ZFClass.{u})
  have h1_eq : (1 : Ordinal.{u}).toZFSet = {∅} := by simpa using Ordinal.toZFSet_add_one 0
  have h1M : ({∅} : ZFSet.{u}) ∈ M :=
    h1_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast (by omega : 1 < 3))
  have h2M : (2 : Ordinal.{u}).toZFSet ∈ M :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast (by omega : 2 < 3))
  let φ : Language.set.BoundedFormula M 1 :=
    (Term.var (Sum.inr 0)).bdEqual (Term.var (Sum.inl ⟨{∅}, h1M⟩))
  have hsep := hcomp.sep_boundedFormula_mem h2M φ
  have heq : ((2 : Ordinal.{u}).toZFSet).sep
      (fun z ↦ ∃ hz : z ∈ M, φ.Realize id ![⟨z, hz⟩]) = {{∅}} := by
    ext z; simp only [φ, ZFSet.mem_sep, ZFSet.mem_singleton, BoundedFormula.realize_bdEqual,
      Term.realize_var, Sum.elim_inr, Sum.elim_inl, Matrix.cons_val_zero, id_eq, Subtype.ext_iff]
    refine ⟨fun ⟨_, _, hz⟩ ↦ hz, ?_⟩; rintro rfl; refine ⟨?_, h1M, rfl⟩
    rw [← h1_eq]; exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast (by omega : 1 < 2))
  exact ZFSet.not_isTransitive_singleton_singleton_empty
    (((ZFSet.isOrdinal_toZFSet 3).mem (heq ▸ hsep)).isTransitive)

/-- Stage `(ZFSet.vonNeumann 1 : ZFClass.{u})` is supertransitive yet fails Power Set. -/
theorem not_satisfiesPowerset_vonNeumann_one :
    ¬ SatisfiesPowerset (ZFSet.vonNeumann (1 : Ordinal.{u}) : ZFClass.{u}) := by
  intro hpow
  have h0 : (∅ : ZFSet.{u}) ∈ ZFSet.vonNeumann (1 : Ordinal.{u}) :=
    ZFSet.mem_vonNeumann.mpr (by simp)
  have hmem := hpow ∅ h0
  rw [(isSupertransitive_vonNeumann 1).powerset_sep_eq h0, SetLike.mem_coe, ZFSet.mem_vonNeumann,
    ZFSet.rank_powerset, ZFSet.rank_empty] at hmem
  exact ((Order.succ_eq_add_one (0 : Ordinal.{u})).trans (zero_add 1) ▸ hmem).false

/-- Stage `(ZFSet.vonNeumann Ordinal.omega0 : ZFClass.{u})` ($V_\omega$) satisfies Power Set. -/
theorem satisfiesPowerset_vonNeumann_omega0 :
    SatisfiesPowerset (ZFSet.vonNeumann Ordinal.omega0 : ZFClass.{u}) :=
  satisfiesPowerset_vonNeumann_of_isSuccLimit Ordinal.isSuccLimit_omega0

/-- Stage `(ZFSet.vonNeumann Ordinal.omega0 : ZFClass.{u})` ($V_\omega$) satisfies Replacement. -/
theorem satisfiesReplacement_vonNeumann_omega0 :
    SatisfiesReplacement (ZFSet.vonNeumann Ordinal.omega0 : ZFClass.{u}) :=
  Cardinal.ord_aleph0 ▸ satisfiesReplacement_vonNeumann_of_isRegular_of_isStrongLimit
    Cardinal.isRegular_aleph0 Cardinal.isStrongLimit_aleph0

/-- Stage `(ZFSet.vonNeumann Ordinal.omega0 : ZFClass.{u})` ($V_\omega$) is not rudimentarily
closed because `ZFSet.omega ∉ ZFSet.vonNeumann Ordinal.omega0`. -/
theorem not_isRudimentaryClosed_vonNeumann_omega0 :
    ¬ IsRudimentaryClosed (ZFSet.vonNeumann Ordinal.omega0 : ZFClass.{u}) :=
  fun h ↦ ZFSet.omega_notMem_vonNeumann_omega0 h.omega_mem

/-- Stage `(ZFSet.vonNeumann Ordinal.omega0 : ZFClass.{u})` ($V_\omega$) is not a $\mathrm{ZF}$
model. -/
theorem not_isZFModel_vonNeumann_omega0 :
    ¬ IsZFModel (ZFSet.vonNeumann Ordinal.omega0 : ZFClass.{u}) :=
  fun h ↦ not_isRudimentaryClosed_vonNeumann_omega0 h.isRudimentaryClosed

/-- Stage `(ZFSet.vonNeumann (Ordinal.omega0 + Ordinal.omega0) : ZFClass.{u})` ($V_{\omega +
\omega}$) is rudimentarily closed. -/
theorem isRudimentaryClosed_vonNeumann_omega0_add_omega0 :
    IsRudimentaryClosed (ZFSet.vonNeumann (Ordinal.omega0 + Ordinal.omega0) : ZFClass.{u}) :=
  isRudimentaryClosed_vonNeumann_of_omega0_lt_of_isSuccLimit
    (lt_add_of_pos_right _ Ordinal.omega0_pos)
    (Ordinal.isSuccLimit_add Ordinal.omega0 Ordinal.isSuccLimit_omega0)

/-- Stage `(ZFSet.vonNeumann (Ordinal.omega0 + Ordinal.omega0) : ZFClass.{u})` ($V_{\omega +
\omega}$) satisfies relativized Power Set. -/
theorem satisfiesPowerset_vonNeumann_omega0_add_omega0 :
    SatisfiesPowerset (ZFSet.vonNeumann (Ordinal.omega0 + Ordinal.omega0) : ZFClass.{u}) :=
  satisfiesPowerset_vonNeumann_of_isSuccLimit
    (Ordinal.isSuccLimit_add Ordinal.omega0 Ordinal.isSuccLimit_omega0)

private def isSuccFormula {M : ZFClass.{u}} {n : ℕ}
    (u w : Language.set.Term (M ⊕ Fin n)) : Language.set.BoundedFormula M n :=
  (((Term.var (Sum.inr (Fin.last n))).bdMem (w.liftAt 1 n)).iff
    (((Term.var (Sum.inr (Fin.last n))).bdMem (u.liftAt 1 n)) ⊔
      ((Term.var (Sum.inr (Fin.last n))).bdEqual (u.liftAt 1 n)))).all

private lemma realize_isSuccFormula {M : ZFClass.{u}} (hM : M.IsTransitiveClass) {n : ℕ}
    (u w : Language.set.Term (M ⊕ Fin n)) (xs : Fin n → M) :
    (isSuccFormula u w).Realize id xs ↔ (w.realize (Sum.elim id xs)).val =
      insert (u.realize (Sum.elim id xs)).val (u.realize (Sum.elim id xs)).val := by
  simp only [isSuccFormula, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, Term.realize_bdMem, BoundedFormula.realize_bdEqual,
    relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_liftAt_one_self,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last, Subtype.ext_iff]
  refine ⟨fun h ↦ ?_, fun h _ ↦ by simp [h, or_comm]⟩
  ext z; rw [ZFSet.mem_insert_iff]
  refine ⟨fun hzw ↦ ((h ⟨z, hM.mem_of_mem (w.realize
      (Sum.elim id xs)).property hzw⟩).mp hzw).symm, ?_⟩
  rintro (rfl | hzu)
  exacts [(h (u.realize (Sum.elim id xs))).mpr (Or.inr rfl),
    (h ⟨z, hM.mem_of_mem (u.realize (Sum.elim id xs)).property hzu⟩).mpr (Or.inl hzu)]

private def rungRelFormula {M : ZFClass.{u}} {n : ℕ} (cω : M)
    (f k z : Language.set.Term (M ⊕ Fin n)) : Language.set.BoundedFormula M n :=
  (z.bdMem (Term.var (Sum.inl cω))).not ⊓
    ((isUpairFormula (k.liftAt 1 n) (z.liftAt 1 n) (Term.var (Sum.inr (Fin.last n)))) ⊓
      (Term.var (Sum.inr (Fin.last n))).bdMem (f.liftAt 1 n)).ex

private lemma realize_rungRelFormula {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    (hrud : M.IsRudimentaryClosed) {n : ℕ} (cω : M)
    (f k z : Language.set.Term (M ⊕ Fin n)) (xs : Fin n → M) :
    (rungRelFormula cω f k z).Realize id xs ↔ (z.realize (Sum.elim id xs)).val ∉ cω.val ∧
      ({(k.realize (Sum.elim id xs)).val, (z.realize (Sum.elim id xs)).val} : ZFSet.{u}) ∈
        (f.realize (Sum.elim id xs)).val := by
  simp only [rungRelFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_ex, realize_isUpairFormula hM, Term.realize_bdMem, relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, Term.realize_liftAt_one_self,
    Term.realize_var, Sum.elim_inl, Sum.elim_inr, id_eq, Fin.snoc_last]
  refine and_congr_right' ⟨fun ⟨_, hp, hpf⟩ ↦ hp ▸ hpf, fun hmem ↦ ?_⟩
  exact ⟨⟨_, hrud.upair_mem (k.realize (Sum.elim id xs)).property (z.realize
      (Sum.elim id xs)).property⟩,
    rfl, hmem⟩

private def addOmegaGraphFormula {M : ZFClass.{u}} (c₀ cω : M) :
    Language.set.BoundedFormula M 2 :=
  let vr {k : ℕ} (i : Fin k) : Language.set.Term (M ⊕ Fin k) := Term.var (Sum.inr i)
  let a₇ := vr (0 : Fin 2).castSucc.castSucc.castSucc.castSucc.castSucc
  let f₇ := vr (Fin.last 2).castSucc.castSucc.castSucc.castSucc
  let k₇ := vr (Fin.last 3).castSucc.castSucc.castSucc; let z₇ := vr (Fin.last 4).castSucc.castSucc
  let k'₇ := vr (Fin.last 5).castSucc; let z'₇ := vr (Fin.last 6)
  let a₆ := vr (0 : Fin 2).castSucc.castSucc.castSucc.castSucc
  let f₆ := vr (Fin.last 2).castSucc.castSucc.castSucc; let k₆ := vr (Fin.last 3).castSucc.castSucc
  let z₁₆ := vr (Fin.last 4).castSucc; let z₂₆ := vr (Fin.last 5)
  (((rungRelFormula cω (vr (Fin.last 2)) (Term.var (Sum.inl c₀)) (Term.var (Sum.inl cω)) ⊓
    (((((k₇.bdMem a₇) ⊓ rungRelFormula cω f₇ k₇ z₇) ⊓ isSuccFormula k₇ k'₇) ⊓
      isSuccFormula z₇ z'₇).imp (rungRelFormula cω f₇ k'₇ z'₇)).all.all.all.all) ⊓
    (((((k₆.bdMem a₆) ⊔ k₆.bdEqual a₆) ⊓ rungRelFormula cω f₆ k₆ z₁₆) ⊓
      rungRelFormula cω f₆ k₆ z₂₆).imp (z₁₆.bdEqual z₂₆)).all.all.all) ⊓
    rungRelFormula cω (vr (Fin.last 2)) (vr (0 : Fin 2).castSucc) (vr (1 : Fin 2).castSucc)).ex

private def IsOmegaAddRung (M : ZFClass.{u}) (a b f : ZFSet.{u}) : Prop :=
  (ZFSet.omega.{u} ∉ ZFSet.omega.{u} ∧ ({∅, ZFSet.omega} : ZFSet.{u}) ∈ f) ∧
    (∀ k z k' z' : M, (((k.val ∈ a ∧ (z.val ∉ ZFSet.omega ∧ ({k.val, z.val} : ZFSet.{u}) ∈ f)) ∧
      k'.val = insert k.val k.val) ∧ z'.val = insert z.val z.val) →
      z'.val ∉ ZFSet.omega ∧ ({k'.val, z'.val} : ZFSet.{u}) ∈ f) ∧
    (∀ k z₁ z₂ : M, ((((k.val ∈ a ∨ k.val = a) ∧ (z₁.val ∉ ZFSet.omega ∧
        ({k.val, z₁.val} : ZFSet.{u}) ∈ f)) ∧
      (z₂.val ∉ ZFSet.omega ∧ ({k.val, z₂.val} : ZFSet.{u}) ∈ f)) → z₁.val = z₂.val)) ∧
    (b ∉ ZFSet.omega ∧ ({a, b} : ZFSet.{u}) ∈ f)

private lemma realize_addOmegaGraphFormula {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    (hrud : M.IsRudimentaryClosed) (a b : M) :
    (addOmegaGraphFormula ⟨∅, hrud.empty_mem⟩ ⟨ZFSet.omega, hrud.omega_mem⟩).Realize
      id ![a, b] ↔ ∃ f : M, IsOmegaAddRung M a.val b.val f.val := by
  simp only [addOmegaGraphFormula, IsOmegaAddRung, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, realize_rungRelFormula hM hrud, realize_isSuccFormula hM,
    Term.realize_bdMem, BoundedFormula.realize_bdEqual, relMap_memSymb, Term.realize_var,
    Sum.elim_inl, Sum.elim_inr, id_eq, Subtype.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.snoc_last, Fin.snoc_castSucc, and_assoc]

private lemma omega0_add_nat_toZFSet_notMem_omega (n : ℕ) :
    (Ordinal.omega0 + (n : Ordinal.{u})).toZFSet ∉ (ZFSet.omega : ZFSet.{u}) := fun hmem ↦
  (le_self_add : Ordinal.omega0 ≤ Ordinal.omega0 + (n : Ordinal.{u})).not_gt
    (by simpa using ZFSet.rank_lt_of_mem hmem)

private lemma omega0_add_nat_toZFSet_mem_of_isRudimentaryClosed {M : ZFClass.{u}}
    (hrud : M.IsRudimentaryClosed) : ∀ n : ℕ, (Ordinal.omega0 + (n : Ordinal.{u})).toZFSet ∈ M
  | 0 => by simpa [← ZFSet.omega_eq_toZFSet_omega0] using hrud.omega_mem
  | n + 1 => by
    rw [Nat.cast_add, Nat.cast_one, ← add_assoc, Ordinal.toZFSet_add_one]
    exact hrud.succ_mem (omega0_add_nat_toZFSet_mem_of_isRudimentaryClosed hrud n)

private noncomputable def omegaAddRungSet (n : ℕ) : ZFSet.{u} :=
  ZFSet.range fun j : Fin (n + 1) ↦
    ({(j.val : Ordinal.{u}).toZFSet, (Ordinal.omega0 + (j.val : Ordinal.{u})).toZFSet} : ZFSet.{u})

private lemma upair_mem_omegaAddRungSet_inv {n : ℕ} {k z : ZFSet.{u}}
    (hk : k ∈ ZFSet.omega) (hz : z ∉ ZFSet.omega)
    (hmem : ({k, z} : ZFSet.{u}) ∈ omegaAddRungSet n) :
    ∃ j : Fin (n + 1),
      k = (j.val : Ordinal.{u}).toZFSet ∧ z = (Ordinal.omega0 + (j.val : Ordinal.{u})).toZFSet := by
  obtain ⟨j, hj⟩ := ZFSet.mem_range.mp hmem
  have hk_in : k ∈ ({(j.val : Ordinal.{u}).toZFSet,
      (Ordinal.omega0 + (j.val : Ordinal.{u})).toZFSet} : ZFSet.{u}) := hj ▸ ZFSet.mem_insert k {z}
  have hz_in : z ∈ ({(j.val : Ordinal.{u}).toZFSet,
      (Ordinal.omega0 + (j.val : Ordinal.{u})).toZFSet} : ZFSet.{u}) :=
    hj ▸ ZFSet.mem_insert_of_mem k (ZFSet.mem_singleton.mpr rfl)
  rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hk_in hz_in
  have hj_omega : (j.val : Ordinal.{u}).toZFSet ∈ (ZFSet.omega : ZFSet.{u}) :=
    ZFSet.omega_eq_toZFSet_omega0 ▸
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 j.val)
  exact ⟨j, hk_in.resolve_right fun h ↦ omega0_add_nat_toZFSet_notMem_omega j.val (h ▸ hk),
    hz_in.resolve_left fun h ↦ hz (h ▸ hj_omega)⟩

private lemma isOmegaAddRung_omegaAddRungSet {M : ZFClass.{u}} (n : ℕ) :
    IsOmegaAddRung M ((n : Ordinal.{u}).toZFSet)
      ((Ordinal.omega0 + (n : Ordinal.{u})).toZFSet) (omegaAddRungSet n) := by
  refine ⟨⟨ZFSet.mem_irrefl _, ZFSet.mem_range.mpr ⟨0, by simp [ZFSet.omega_eq_toZFSet_omega0]⟩⟩,
    ?_, ?_, ⟨omega0_add_nat_toZFSet_notMem_omega n, ZFSet.mem_range.mpr ⟨Fin.last n, rfl⟩⟩⟩
  · rintro k z k' z' ⟨⟨⟨hk_lt, hz_not, hkz⟩, hk'⟩, hz'⟩
    have hk_omega : k.val ∈ (ZFSet.omega : ZFSet.{u}) := ZFSet.omega_eq_toZFSet_omega0 ▸
      (ZFSet.isOrdinal_toZFSet _).mem_trans hk_lt
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n))
    obtain ⟨j, hkj, hzj⟩ := upair_mem_omegaAddRungSet_inv hk_omega hz_not hkz
    have hjn : j.val < n := by
      exact_mod_cast (Ordinal.toZFSet_mem_toZFSet_iff.mp (hkj ▸ hk_lt) :
        (j.val : Ordinal.{u}) < (n : Ordinal.{u}))
    let j' : Fin (n + 1) := ⟨j.val + 1, Nat.succ_lt_succ hjn⟩
    have hk'_eq : k'.val = (j'.val : Ordinal.{u}).toZFSet := by
      dsimp only [j']; rw [hk', hkj, Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
    have hz'_eq : z'.val = (Ordinal.omega0 + (j'.val : Ordinal.{u})).toZFSet := by
      dsimp only [j']
      rw [hz', hzj, Nat.cast_add, Nat.cast_one, ← add_assoc, Ordinal.toZFSet_add_one]
    exact ⟨hz'_eq ▸ omega0_add_nat_toZFSet_notMem_omega j'.val,
      ZFSet.mem_range.mpr ⟨j', by rw [hk'_eq, hz'_eq]⟩⟩
  · rintro k z₁ z₂ ⟨⟨hk_le, hz₁_not, hkz₁⟩, hz₂_not, hkz₂⟩
    have hk_omega : k.val ∈ (ZFSet.omega : ZFSet.{u}) := by
      rw [ZFSet.omega_eq_toZFSet_omega0]
      exact hk_le.elim
        (fun h ↦ (ZFSet.isOrdinal_toZFSet _).mem_trans h
          (Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)))
        fun h ↦ h ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    obtain ⟨j₁, hkj₁, hzj₁⟩ := upair_mem_omegaAddRungSet_inv hk_omega hz₁_not hkz₁
    obtain ⟨j₂, hkj₂, hzj₂⟩ := upair_mem_omegaAddRungSet_inv hk_omega hz₂_not hkz₂
    rw [hzj₁, hzj₂, Ordinal.toZFSet_injective (hkj₁.symm.trans hkj₂)]

private lemma eq_omega0_add_of_isOmegaAddRung {M : ZFClass.{u}} (hrud : M.IsRudimentaryClosed)
    {n : ℕ} {b f : ZFSet.{u}}
    (hrung : IsOmegaAddRung M ((n : Ordinal.{u}).toZFSet) b f) (hbM : b ∈ M) :
    b = (Ordinal.omega0 + (n : Ordinal.{u})).toZFSet := by
  have hall : ∀ m : ℕ, m ≤ n →
      ({(m : Ordinal.{u}).toZFSet, (Ordinal.omega0 + (m : Ordinal.{u})).toZFSet} : ZFSet.{u}) ∈
        f := by
    intro m hm; induction m with
    | zero => simpa [← ZFSet.omega_eq_toZFSet_omega0] using hrung.1.2
    | succ m ih =>
      have hmn : m < n := Nat.lt_of_succ_le hm
      let kM : M := ⟨(m : Ordinal.{u}).toZFSet, hrud.natCast_toZFSet_mem m⟩
      let zM : M := ⟨(Ordinal.omega0 + (m : Ordinal.{u})).toZFSet,
        omega0_add_nat_toZFSet_mem_of_isRudimentaryClosed hrud m⟩
      have hstep := hrung.2.1 kM zM ⟨insert kM.val kM.val, hrud.succ_mem kM.property⟩
        ⟨insert zM.val zM.val, hrud.succ_mem zM.property⟩
        ⟨⟨⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast hmn),
          omega0_add_nat_toZFSet_notMem_omega m, ih (Nat.le_of_lt hmn)⟩, rfl⟩, rfl⟩
      simpa [kM, zM, Nat.cast_add, Nat.cast_one, ← add_assoc] using hstep.2
  exact hrung.2.2.1 ⟨(n : Ordinal.{u}).toZFSet, hrud.natCast_toZFSet_mem n⟩ ⟨b, hbM⟩
    ⟨(Ordinal.omega0 + (n : Ordinal.{u})).toZFSet,
      omega0_add_nat_toZFSet_mem_of_isRudimentaryClosed hrud n⟩
    ⟨⟨Or.inr rfl, hrung.2.2.2⟩, omega0_add_nat_toZFSet_notMem_omega n, hall n le_rfl⟩

/-- Stage `(ZFSet.vonNeumann (Ordinal.omega0 + Ordinal.omega0) : ZFClass.{u})` ($V_{\omega +
\omega}$) fails relativized Replacement because the definable bijection `n ↦ ω + n` on `ω` has
unbounded image in $V_{\omega + \omega}$. -/
theorem not_satisfiesReplacement_vonNeumann_omega0_add_omega0 :
    ¬ SatisfiesReplacement (ZFSet.vonNeumann (Ordinal.omega0 + Ordinal.omega0) : ZFClass.{u}) := by
  intro hrep
  let M : ZFClass.{u} := (ZFSet.vonNeumann (Ordinal.omega0 + Ordinal.omega0) : ZFClass.{u})
  have hM : M.IsTransitiveClass :=
    (isSupertransitive_vonNeumann (Ordinal.omega0 + Ordinal.omega0)).isTransitiveClass
  have hrud : M.IsRudimentaryClosed := isRudimentaryClosed_vonNeumann_omega0_add_omega0
  let ψ : Language.set.BoundedFormula M 2 :=
    addOmegaGraphFormula ⟨∅, hrud.empty_mem⟩ ⟨ZFSet.omega, hrud.omega_mem⟩
  have hfM_all : ∀ n : ℕ, omegaAddRungSet.{u} n ∈ M := fun n ↦
    hrud.range_fin_mem fun j ↦ hrud.upair_mem (hrud.natCast_toZFSet_mem j.val)
      (omega0_add_nat_toZFSet_mem_of_isRudimentaryClosed hrud j.val)
  have huniq : ∀ a : M, a.val ∈ ZFSet.omega → ∃! b : M, ψ.Realize id ![a, b] := by
    intro a ha; rw [ZFSet.omega_eq_toZFSet_omega0, Ordinal.mem_toZFSet_iff] at ha
    obtain ⟨o, ho, ha_eq⟩ := ha; obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho
    refine ⟨⟨(Ordinal.omega0 + (n : Ordinal.{u})).toZFSet,
      omega0_add_nat_toZFSet_mem_of_isRudimentaryClosed hrud n⟩, ?_, fun b hb ↦ ?_⟩
    · dsimp only [ψ]; rw [realize_addOmegaGraphFormula hM hrud, ← ha_eq]
      exact ⟨⟨omegaAddRungSet n, hfM_all n⟩, isOmegaAddRung_omegaAddRungSet n⟩
    · dsimp only [ψ] at hb; rw [realize_addOmegaGraphFormula hM hrud, ← ha_eq] at hb
      obtain ⟨f, hf⟩ := hb; exact Subtype.ext (eq_omega0_add_of_isOmegaAddRung hrud hf b.property)
  obtain ⟨y, hyM, hy⟩ :=
    satisfiesReplacement_iff_boundedFormula.mp hrep ZFSet.omega hrud.omega_mem ψ huniq
  have hall : ∀ n : ℕ, Ordinal.omega0 + (n : Ordinal.{u}) < y.rank := fun n ↦ by
    have hmem_y : (Ordinal.omega0 + (n : Ordinal.{u})).toZFSet ∈ y := by
      refine (hy _).mpr ⟨omega0_add_nat_toZFSet_mem_of_isRudimentaryClosed hrud n,
        ⟨(n : Ordinal.{u}).toZFSet, hrud.natCast_toZFSet_mem n⟩,
        ZFSet.omega_eq_toZFSet_omega0 ▸
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n), ?_⟩
      dsimp only [ψ]; rw [realize_addOmegaGraphFormula hM hrud]
      exact ⟨⟨omegaAddRungSet n, hfM_all n⟩, isOmegaAddRung_omegaAddRungSet n⟩
    simpa using ZFSet.rank_lt_of_mem hmem_y
  have hy_lt : y.rank < Ordinal.omega0 + Ordinal.omega0 := ZFSet.mem_vonNeumann.mp hyM
  have hle : Ordinal.omega0 ≤ y.rank := by simpa using (hall 0).le
  have hsub : y.rank - Ordinal.omega0 < Ordinal.omega0 := by
    have h1 := Ordinal.add_sub_cancel_of_le hle; rwa [← h1, add_lt_add_iff_left] at hy_lt
  obtain ⟨m, hm⟩ := Ordinal.lt_omega0.mp hsub
  have heq : y.rank = Ordinal.omega0 + (m : Ordinal.{u}) := by
    rw [← hm, Ordinal.add_sub_cancel_of_le hle]
  exact (heq ▸ hall m).false

/-- Stage `(ZFSet.vonNeumann (Ordinal.omega0 + Ordinal.omega0) : ZFClass.{u})` ($V_{\omega +
\omega}$) is not a transitive $\mathrm{ZF}$-model class. -/
theorem not_isZFModel_vonNeumann_omega0_add_omega0 :
    ¬ IsZFModel (ZFSet.vonNeumann (Ordinal.omega0 + Ordinal.omega0) : ZFClass.{u}) :=
  fun h ↦ not_satisfiesReplacement_vonNeumann_omega0_add_omega0 h.satisfiesReplacement

end Counterexamples

end ZFClass
