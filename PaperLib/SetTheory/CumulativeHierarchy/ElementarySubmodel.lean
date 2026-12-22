module

public import PaperLib.SetTheory.CumulativeHierarchy.Hereditarily
public import PaperLib.SetTheory.CumulativeHierarchy.Reflection
public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.Basic

/-!
# Elementary Submodels of $H(\Theta)$: Definability, Closures, and Disjoint Families

This module develops Soukup's combinatorics of elementary submodels $\mathcal{E} \prec H(\Theta)$
(`ZFSet.IsElementarySubmodel ℰ (H_ Θ)`) on genuine ZFC sets `ZFSet.{u}` in the relational
first-order language `FirstOrder.Language.setTheory` ($\mathcal{L}_\in$).

We establish:
1. **Elementary submodels of ZFC sets**: the induced substructure `ZFSet.submodelSubstructure`,
   `ZFSet.IsElementarySubmodel`, bundled `IsElementarySubmodel.toElementarySubstructure`, and
   cardinality-preserving extraction `ZFSet.ofElementarySubstructure`.
2. **Composable first-order definability and reflection**: atomic `Set.Definable` lemmas, Boolean
   and quantifier closure (`definable_exists`, `definable_forall`, bounded quantifiers
   `definable_ball_mem`, `definable_bex_mem`), witness reflection (`exists_mem_of_definable₁`),
   unique-element closure (`mem_of_definable₁_singleton`, `mem_of_definable_unique`), and
   first-order Separation (`sep_mem_of_definable`).
3. **Closure properties of `IsElementarySubmodel ℰ (H_ Θ)` (`ℵ₀ ≤ Θ`)**: closure under `∅`, `{a}`,
   `{a, b}`, `insert`, Kuratowski pairs and their projections, `∪`, `∩`, `\`, `⋃₀`, finite ordinals,
   `ℵ₀ ≤ ℰ.card`, all finite subsets of `ℰ` (`mem_of_subset_of_card_lt_aleph0`), and definable
   set-builder families (`sep_subset_mem`, `sep_disjoint_mem`, `sdiffExtFamily`, `posExtDomFamily`,
   and pair-filtered subfamilies).
4. **ZFC bijections and Soukup's Big-Set Theorem**: `ZFSet.IsZFBijection.toEquiv`,
   `X.card.ord.toZFSet ∈ ℰ`, existence of bijections in `ℰ`, `ℰ.card < X.card ∧
   (X ∩ ℰ).card = ℰ.card` whenever `ℰ.card.ord.toZFSet ⊆ ℰ`, `X ∈ ℰ`, and `X \ ℰ ≠ ∅`, plus
   bounded-cardinality and countable subset absorption.
5. **Maximal pairwise disjoint subfamilies**: `ZFSet.IsPairwiseDisjointZFSet`,
   `ZFSet.IsMaximalPairwiseDisjoint`, Zorn/reflection existence in `ℰ`, and Soukup's cardinality
   lower bound for maximal pairwise disjoint subfamilies of families of countable sets.

## Main declarations

* `ZFSet.submodelSubstructure`, `ZFSet.IsElementarySubmodel`,
  `ZFSet.IsElementarySubmodel.toElementarySubstructure`, `ZFSet.ofElementarySubstructure`,
  `ZFSet.lift_card_ofElementarySubstructure`, `ZFSet.card_ofElementarySubstructure_eq`,
  `ZFSet.isElementarySubmodel_self`, `ZFSet.not_isElementarySubmodel_empty_of_ne_empty`.
* `ZFSet.definable_of_iff`, `ZFSet.definable_mem`, `ZFSet.definable_eq`, `ZFSet.definable_coe_eq`,
  `ZFSet.definable_eq_const`, `ZFSet.definable_coe_eq_const`, `ZFSet.definable_and`,
  `ZFSet.definable_or`, `ZFSet.definable_not`, `ZFSet.definable_imp`, `ZFSet.definable_iff`,
  `ZFSet.definable_exists`, `ZFSet.definable_forall`, `ZFSet.definable_mem_const`,
  `ZFSet.definable_ball_mem`, `ZFSet.definable_bex_mem`, `ZFSet.definable_isOrdinal`,
  `ZFSet.IsElementarySubmodel.exists_mem_of_definable₁`,
  `ZFSet.IsElementarySubmodel.mem_of_definable₁_singleton`,
  `ZFSet.IsElementarySubmodel.mem_of_definable_unique`,
  `ZFSet.IsElementarySubmodel.sep_mem_of_definable`.
* `ZFSet.instIsTransitiveClassHereditarilyLt`, `ZFSet.IsElementarySubmodel.empty_mem`,
  `ZFSet.IsElementarySubmodel.singleton_mem`, `ZFSet.IsElementarySubmodel.upair_mem`,
  `ZFSet.IsElementarySubmodel.insert_mem`, `ZFSet.IsElementarySubmodel.kuratowskiPair_mem`,
  `ZFSet.IsElementarySubmodel.fst_mem_of_kuratowskiPair_mem`,
  `ZFSet.IsElementarySubmodel.snd_mem_of_kuratowskiPair_mem`,
  `ZFSet.IsElementarySubmodel.union_mem`, `ZFSet.IsElementarySubmodel.inter_mem`,
  `ZFSet.IsElementarySubmodel.sdiff_mem`, `ZFSet.IsElementarySubmodel.sUnion_mem`,
  `ZFSet.IsElementarySubmodel.nat_toZFSet_mem`, `ZFSet.IsElementarySubmodel.aleph0_le_card`,
  `ZFSet.IsElementarySubmodel.mem_of_subset_of_card_lt_aleph0`,
  `ZFSet.IsElementarySubmodel.sep_mem_of_finite_subset`, `ZFSet.sdiffExtFamily`,
  `ZFSet.posExtDomFamily`, `ZFSet.IsElementarySubmodel.sep_subset_mem`,
  `ZFSet.IsElementarySubmodel.sep_disjoint_mem`, `ZFSet.IsElementarySubmodel.sdiffExtFamily_mem`,
  `ZFSet.IsElementarySubmodel.posExtDomFamily_mem`,
  `ZFSet.IsElementarySubmodel.sep_pairs_fst_mem_mem`,
  `ZFSet.IsElementarySubmodel.sep_pairs_fst_notMem_mem`,
  `ZFSet.not_isElementarySubmodel_singleton_empty`.
* `ZFSet.IsZFBijection.toEquiv`, `ZFSet.IsZFBijection.pair_toEquiv_mem`,
  `ZFSet.ord_card_toZFSet_mem_hereditarilyLt`,
  `ZFSet.exists_isZFBijection_mem_hereditarilyLt`,
  `ZFSet.IsElementarySubmodel.ord_card_toZFSet_mem`,
  `ZFSet.IsElementarySubmodel.exists_isZFBijection_mem`,
  `ZFSet.IsElementarySubmodel.mem_of_isZFBijection_mem`,
  `ZFSet.IsElementarySubmodel.card_lt_and_card_inter_eq_of_sdiff_ne_empty`,
  `ZFSet.IsElementarySubmodel.subset_of_mem_of_card_le`,
  `ZFSet.IsElementarySubmodel.subset_of_mem_of_card_le_aleph0`.
* `ZFSet.IsPairwiseDisjointZFSet`, `ZFSet.IsMaximalPairwiseDisjoint`,
  `ZFSet.exists_isMaximalPairwiseDisjoint`,
  `ZFSet.IsElementarySubmodel.exists_isMaximalPairwiseDisjoint_mem`,
  `ZFSet.IsElementarySubmodel.card_lt_and_card_inter_eq_of_isMaximalPairwiseDisjoint`.

## References

* Nathan Bowler, Attila Joó, *Circuit-partition of infinite matroids*, arXiv:2406.12811 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace ZFSet

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Cardinal

/-! ### 1. Elementary submodels of ZFC sets -/

section SubmodelBasics

/-- The `Language.setTheory`-substructure of `M.toSubstructure` with carrier `{x ∈ M | x ∈ ℰ}`. -/
def submodelSubstructure (M ℰ : ZFSet.{u}) :
    Language.setTheory.Substructure M.toSubstructure where
  carrier := {x : M.toSubstructure | (x : ZFSet.{u}) ∈ ℰ}
  fun_mem {_} f := isEmptyElim f

/-- Definitional unfolding of `ZFSet.submodelSubstructure`. -/
theorem submodelSubstructure_def (M ℰ : ZFSet.{u}) :
    submodelSubstructure M ℰ =
      ⟨{x : M.toSubstructure | (x : ZFSet.{u}) ∈ ℰ}, fun {_} f ↦ isEmptyElim f⟩ := rfl

@[simp, grind =]
theorem mem_submodelSubstructure_iff {M ℰ : ZFSet.{u}} {x : M.toSubstructure} :
    x ∈ submodelSubstructure M ℰ ↔ (x : ZFSet.{u}) ∈ ℰ := Iff.rfl

@[simp]
theorem coe_submodelSubstructure (M ℰ : ZFSet.{u}) :
    (submodelSubstructure M ℰ : Set M.toSubstructure) =
      {x : M.toSubstructure | (x : ZFSet.{u}) ∈ ℰ} := rfl

/-- `ℰ` is an elementary submodel of `M` ($\mathcal{E} \prec M$) if `ℰ ⊆ M` and
`submodelSubstructure M ℰ` is an elementary substructure of `M.toSubstructure`. -/
def IsElementarySubmodel (ℰ M : ZFSet.{u}) : Prop :=
  ℰ ⊆ M ∧ (submodelSubstructure M ℰ).IsElementary

/-- Definitional unfolding of `ZFSet.IsElementarySubmodel`. -/
theorem isElementarySubmodel_def (ℰ M : ZFSet.{u}) :
    IsElementarySubmodel ℰ M = (ℰ ⊆ M ∧ (submodelSubstructure M ℰ).IsElementary) := rfl

@[simp, grind =]
theorem isElementarySubmodel_iff {ℰ M : ZFSet.{u}} :
    IsElementarySubmodel ℰ M ↔ ℰ ⊆ M ∧ (submodelSubstructure M ℰ).IsElementary := Iff.rfl

/-- An elementary submodel `ℰ` of `M` is a subset of `M`. -/
theorem IsElementarySubmodel.subset {ℰ M : ZFSet.{u}} (h : IsElementarySubmodel ℰ M) :
    ℰ ⊆ M := h.1

/-- An elementary submodel `ℰ` of `M` yields an elementary substructure of `M.toSubstructure`. -/
theorem IsElementarySubmodel.isElementary {ℰ M : ZFSet.{u}} (h : IsElementarySubmodel ℰ M) :
    (submodelSubstructure M ℰ).IsElementary := h.2

/-- Bundles `submodelSubstructure M ℰ` as an `ElementarySubstructure` of `M.toSubstructure`. -/
def IsElementarySubmodel.toElementarySubstructure {ℰ M : ZFSet.{u}}
    (h : IsElementarySubmodel ℰ M) :
    Language.setTheory.ElementarySubstructure M.toSubstructure := ⟨submodelSubstructure M ℰ, h.2⟩

/-- Definitional characterization of `ZFSet.IsElementarySubmodel.toElementarySubstructure`. -/
theorem IsElementarySubmodel.toElementarySubstructure_def {ℰ M : ZFSet.{u}}
    (h : IsElementarySubmodel ℰ M) :
    h.toElementarySubstructure = ⟨submodelSubstructure M ℰ, h.2⟩ := rfl

@[simp]
theorem IsElementarySubmodel.coe_toElementarySubstructure {ℰ M : ZFSet.{u}}
    (h : IsElementarySubmodel ℰ M) :
    (h.toElementarySubstructure : Language.setTheory.Substructure M.toSubstructure) =
      submodelSubstructure M ℰ := rfl

/-- Every ZFC set `M` is an elementary submodel of itself. -/
theorem isElementarySubmodel_self (M : ZFSet.{u}) : IsElementarySubmodel M M := by
  refine ⟨le_rfl, ?_⟩
  have htop : submodelSubstructure M M = ⊤ :=
    Substructure.ext fun x ↦ by simp [mem_toSubstructure_iff.mp x.property]
  exact htop ▸ (⊤ : Language.setTheory.ElementarySubstructure M.toSubstructure).isElementary

/-- Every elementary submodel of a nonempty ZFC set is nonempty. -/
theorem IsElementarySubmodel.ne_empty {ℰ M : ZFSet.{u}} (h : IsElementarySubmodel ℰ M)
    (hM : M ≠ ∅) : ℰ ≠ ∅ := by
  obtain ⟨m, hm⟩ := (eq_empty_or_nonempty M).resolve_left hM
  have : Nonempty M.toSubstructure := ⟨⟨m, mem_toSubstructure_iff.mpr hm⟩⟩
  obtain ⟨⟨z, _⟩, hzE⟩ := (inferInstance : Nonempty h.toElementarySubstructure)
  intro hℰ; have hzℰ : z ∈ ℰ := hzE; exact notMem_empty z (hℰ ▸ hzℰ)

/-- The empty set is never an elementary submodel of a nonempty ZFC set. -/
theorem not_isElementarySubmodel_empty_of_ne_empty {M : ZFSet.{u}} (hM : M ≠ ∅) :
    ¬ IsElementarySubmodel ∅ M := fun h ↦ h.ne_empty hM rfl

/-- Extracts the underlying ZFC set from an elementary substructure of `M.toSubstructure`. -/
noncomputable def ofElementarySubstructure {M : ZFSet.{u}}
    (S : Language.setTheory.ElementarySubstructure M.toSubstructure) : ZFSet.{u} :=
  M.sep fun x ↦ ∃ hx : x ∈ M.toSubstructure, ⟨x, hx⟩ ∈ S

/-- Definitional unfolding of `ZFSet.ofElementarySubstructure`. -/
theorem ofElementarySubstructure_def {M : ZFSet.{u}}
    (S : Language.setTheory.ElementarySubstructure M.toSubstructure) :
    ofElementarySubstructure S =
      M.sep fun x ↦ ∃ hx : x ∈ M.toSubstructure, ⟨x, hx⟩ ∈ S := rfl

@[simp, grind =]
theorem mem_ofElementarySubstructure_iff {M : ZFSet.{u}}
    (S : Language.setTheory.ElementarySubstructure M.toSubstructure) {x : ZFSet.{u}} :
    x ∈ ofElementarySubstructure S ↔ ∃ hx : x ∈ M.toSubstructure, ⟨x, hx⟩ ∈ S := by
  rw [ofElementarySubstructure_def, mem_sep]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨mem_toSubstructure_iff.mp h.1, h⟩⟩

@[simp]
theorem submodelSubstructure_ofElementarySubstructure {M : ZFSet.{u}}
    (S : Language.setTheory.ElementarySubstructure M.toSubstructure) :
    submodelSubstructure M (ofElementarySubstructure S) = S.toSubstructure :=
  Substructure.ext fun x ↦ by
    rw [mem_submodelSubstructure_iff, mem_ofElementarySubstructure_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨x.property, hx⟩⟩

/-- `ofElementarySubstructure S` is an elementary submodel of `M`. -/
theorem isElementarySubmodel_ofElementarySubstructure {M : ZFSet.{u}}
    (S : Language.setTheory.ElementarySubstructure M.toSubstructure) :
    IsElementarySubmodel (ofElementarySubstructure S) M :=
  ⟨ofElementarySubstructure_def S ▸ sep_subset,
    submodelSubstructure_ofElementarySubstructure S ▸ S.isElementary⟩

/-- The lifted cardinality of `ofElementarySubstructure S` equals `#S`. -/
theorem lift_card_ofElementarySubstructure {M : ZFSet.{u}}
    (S : Language.setTheory.ElementarySubstructure M.toSubstructure) :
    Cardinal.lift.{u + 1, u} (ofElementarySubstructure S).card = #S := by
  rw [← ZFSet.cardinalMk_coe_sort]
  exact Cardinal.mk_congr
    { toFun := fun x ↦ ⟨⟨x.val, ((mem_ofElementarySubstructure_iff S).mp x.property).1⟩,
        ((mem_ofElementarySubstructure_iff S).mp x.property).2⟩
      invFun := fun y ↦ ⟨y.val.val,
          (mem_ofElementarySubstructure_iff S).mpr ⟨y.val.property, y.property⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl) }

/-- If `#S = Cardinal.lift.{u + 1, u} μ`, then `(ofElementarySubstructure S).card = μ`. -/
theorem card_ofElementarySubstructure_eq {M : ZFSet.{u}}
    (S : Language.setTheory.ElementarySubstructure M.toSubstructure) {μ : Cardinal.{u}}
    (hcard : #S = Cardinal.lift.{u + 1, u} μ) : (ofElementarySubstructure S).card = μ :=
  Cardinal.lift_inj.{u, u + 1}.mp ((lift_card_ofElementarySubstructure S).trans hcard)

end SubmodelBasics

/-! ### 2. Composable first-order definability and reflection -/

section DefinabilityAPI

variable {M : ZFSet.{u}} {A : Set M.toSubstructure}

/-- Definability is preserved under pointwise logical equivalence of predicates. -/
theorem definable_of_iff {α : Type*} {P Q : (α → M.toSubstructure) → Prop}
    (hiff : ∀ v, P v ↔ Q v) (hP : A.Definable Language.setTheory {v | P v}) :
    A.Definable Language.setTheory {v | Q v} := by
  convert hP using 1; ext v; exact (hiff v).symm

/-- Atomic membership `(v i : ZFSet.{u}) ∈ (v j : ZFSet.{u})` is definable over any `A`. -/
theorem definable_mem {α : Type*} (i j : α) :
    A.Definable Language.setTheory
      {v : α → M.toSubstructure | (v i : ZFSet.{u}) ∈ (v j : ZFSet.{u})} := by
  refine Set.Definable.mono ?_ (Set.empty_subset A); rw [Set.empty_definable_iff]
  exact ⟨setTheory.memSymb.formula₂ (Term.var i) (Term.var j),
    Set.ext fun v ↦ by simp [Formula.realize_rel₂, relMap_substructure_memSymb]⟩

/-- Atomic equality `v i = v j` is definable over any `A`. -/
theorem definable_eq {α : Type*} (i j : α) :
    A.Definable Language.setTheory {v : α → M.toSubstructure | v i = v j} := by
  refine Set.Definable.mono ?_ (Set.empty_subset A); rw [Set.empty_definable_iff]
  exact ⟨(Term.var i).equal (Term.var j), Set.ext fun v ↦ by simp [Formula.realize_equal]⟩

/-- Coerced equality `(v i : ZFSet.{u}) = (v j : ZFSet.{u})` is definable over any `A`. -/
theorem definable_coe_eq {α : Type*} (i j : α) :
    A.Definable Language.setTheory
      {v : α → M.toSubstructure | (v i : ZFSet.{u}) = (v j : ZFSet.{u})} :=
  definable_of_iff (fun _ ↦ Subtype.ext_iff) (definable_eq i j)

/-- Equality `v i = c` with a parameter `c ∈ A` is definable over `A`. -/
theorem definable_eq_const {α : Type*} (i : α) {c : M.toSubstructure} (hc : c ∈ A) :
    A.Definable Language.setTheory {v : α → M.toSubstructure | v i = c} :=
  ⟨(Term.var i).equal (Language.setTheory.con (⟨c, hc⟩ : A)).term,
    Set.ext fun v ↦ by simp [Formula.realize_equal, coe_con]⟩

/-- Coerced equality `(v i : ZFSet.{u}) = c` with `c ∈ ℰ` (`c ∈ M`) is definable over `ℰ`. -/
theorem definable_coe_eq_const {ℰ : ZFSet.{u}} {α : Type*} (i : α) {c : ZFSet.{u}}
    (hcM : c ∈ M) (hcℰ : c ∈ ℰ) :
    (submodelSubstructure M ℰ : Set M.toSubstructure).Definable Language.setTheory
      {v : α → M.toSubstructure | (v i : ZFSet.{u}) = c} :=
  definable_of_iff (fun _ ↦ Subtype.ext_iff)
    (definable_eq_const i (c := ⟨c, mem_toSubstructure_iff.mpr hcM⟩) hcℰ)

/-- Conjunction preserves `Language.setTheory`-definability on `M.toSubstructure`. -/
theorem definable_and {α : Type*} {P Q : (α → M.toSubstructure) → Prop}
    (hP : A.Definable Language.setTheory {v | P v})
    (hQ : A.Definable Language.setTheory {v | Q v}) :
    A.Definable Language.setTheory {v | P v ∧ Q v} := hP.inter hQ

/-- Disjunction preserves `Language.setTheory`-definability on `M.toSubstructure`. -/
theorem definable_or {α : Type*} {P Q : (α → M.toSubstructure) → Prop}
    (hP : A.Definable Language.setTheory {v | P v})
    (hQ : A.Definable Language.setTheory {v | Q v}) :
    A.Definable Language.setTheory {v | P v ∨ Q v} := hP.union hQ

/-- Negation preserves `Language.setTheory`-definability on `M.toSubstructure`. -/
theorem definable_not {α : Type*} {P : (α → M.toSubstructure) → Prop}
    (hP : A.Definable Language.setTheory {v | P v}) :
    A.Definable Language.setTheory {v | ¬ P v} := hP.compl

/-- Implication preserves `Language.setTheory`-definability on `M.toSubstructure`. -/
theorem definable_imp {α : Type*} {P Q : (α → M.toSubstructure) → Prop}
    (hP : A.Definable Language.setTheory {v | P v})
    (hQ : A.Definable Language.setTheory {v | Q v}) :
    A.Definable Language.setTheory {v | P v → Q v} :=
  definable_of_iff (fun _ ↦ imp_iff_not_or.symm) (definable_or (definable_not hP) hQ)

/-- Equivalence preserves `Language.setTheory`-definability on `M.toSubstructure`. -/
theorem definable_iff {α : Type*} {P Q : (α → M.toSubstructure) → Prop}
    (hP : A.Definable Language.setTheory {v | P v})
    (hQ : A.Definable Language.setTheory {v | Q v}) :
    A.Definable Language.setTheory {v | P v ↔ Q v} :=
  definable_of_iff (fun _ ↦ iff_iff_implies_and_implies.symm)
    (definable_and (definable_imp hP hQ) (definable_imp hQ hP))

/-- Existential quantification over `M.toSubstructure` preserves definability on finite tuples. -/
theorem definable_exists {k : ℕ} {S : Set (Fin (k + 1) → M.toSubstructure)}
    (hS : A.Definable Language.setTheory S) :
    A.Definable Language.setTheory
      {v : Fin k → M.toSubstructure | ∃ w : M.toSubstructure, Fin.snoc v w ∈ S} := by
  have himg := hS.image_comp (Fin.castSucc : Fin k → Fin (k + 1))
  convert himg using 1; ext v; simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨Fin.snoc v w, hw, funext fun i ↦ by simp⟩,
    fun ⟨g, hg, hgv⟩ ↦ ⟨g (Fin.last k), ?_⟩⟩
  have hsnoc : Fin.snoc v (g (Fin.last k)) = g := funext <| Fin.lastCases (by simp) fun j ↦ by
    rw [Fin.snoc_castSucc]; exact (congrFun hgv j).symm
  rwa [hsnoc]

/-- Universal quantification over `M.toSubstructure` preserves definability on finite tuples. -/
theorem definable_forall {k : ℕ} {S : Set (Fin (k + 1) → M.toSubstructure)}
    (hS : A.Definable Language.setTheory S) :
    A.Definable Language.setTheory
      {v : Fin k → M.toSubstructure | ∀ w : M.toSubstructure, Fin.snoc v w ∈ S} :=
  definable_of_iff (fun _ ↦ by simp) (definable_not (definable_exists (definable_not hS)))

/-- Membership in a parameter `c ∈ ℰ` (`c ∈ M`) is definable over `submodelSubstructure M ℰ`. -/
theorem definable_mem_const {ℰ : ZFSet.{u}} {k : ℕ} (i : Fin k) {c : ZFSet.{u}}
    (hcM : c ∈ M) (hcℰ : c ∈ ℰ) :
    (submodelSubstructure M ℰ : Set M.toSubstructure).Definable Language.setTheory
      {v : Fin k → M.toSubstructure | (v i : ZFSet.{u}) ∈ c} := by
  refine definable_of_iff (fun v ↦ ?_) (definable_exists (definable_and
    (definable_coe_eq_const (Fin.last k) hcM hcℰ) (definable_mem (Fin.castSucc i) (Fin.last k))))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨_, hw, hvw⟩ ↦ hw ▸ hvw, fun h ↦ ⟨⟨c, mem_toSubstructure_iff.mpr hcM⟩, rfl, h⟩⟩

/-- **Witness reflection**: every nonempty unary set `D` definable over `ℰ ≺ M` meets `ℰ`. -/
theorem IsElementarySubmodel.exists_mem_of_definable₁ {ℰ : ZFSet.{u}}
    (hℰ : IsElementarySubmodel ℰ M) {D : Set M.toSubstructure}
    (hD : (submodelSubstructure M ℰ : Set M.toSubstructure).Definable₁ Language.setTheory D)
    (hne : D.Nonempty) : ∃ z ∈ ℰ, ∃ hz : z ∈ M.toSubstructure, ⟨z, hz⟩ ∈ D := by
  obtain ⟨x, hxD, hxE⟩ := hℰ.toElementarySubstructure.meetsDefinable D hne hD
  exact ⟨x.val, hxE, x.property, hxD⟩

/-- **Unique-element closure**: if `{⟨z, hz⟩}` is definable over `ℰ ≺ M` (`z ∈ M`), then `z ∈ ℰ`.
-/
theorem IsElementarySubmodel.mem_of_definable₁_singleton {ℰ : ZFSet.{u}}
    (hℰ : IsElementarySubmodel ℰ M) {z : ZFSet.{u}} (hz : z ∈ M)
    (hdef : (submodelSubstructure M ℰ : Set M.toSubstructure).Definable₁ Language.setTheory
      ({⟨z, mem_toSubstructure_iff.mpr hz⟩} : Set M.toSubstructure)) : z ∈ ℰ := by
  obtain ⟨w, hwℰ, _, hweq⟩ := hℰ.exists_mem_of_definable₁ hdef (Set.singleton_nonempty _)
  have heq : w = z := congrArg Subtype.val (Set.mem_singleton_iff.mp hweq)
  exact heq ▸ hwℰ

/-- Predicate form of unique-element closure over `IsElementarySubmodel ℰ M`. -/
theorem IsElementarySubmodel.mem_of_definable_unique {ℰ : ZFSet.{u}}
    (hℰ : IsElementarySubmodel ℰ M) {S : Set (Fin 1 → M.toSubstructure)}
    (hdef : (submodelSubstructure M ℰ : Set M.toSubstructure).Definable Language.setTheory S)
    {z : ZFSet.{u}} (hz : z ∈ M)
    (huniq : ∀ v : Fin 1 → M.toSubstructure, v ∈ S ↔ (v 0 : ZFSet.{u}) = z) : z ∈ ℰ := by
  refine hℰ.mem_of_definable₁_singleton hz (definable_of_iff (fun v ↦ ?_) hdef)
  change v ∈ S ↔ v 0 ∈ ({⟨z, mem_toSubstructure_iff.mpr hz⟩} : Set M.toSubstructure)
  rw [huniq v, Set.mem_singleton_iff, Subtype.ext_iff]

end DefinabilityAPI

/-! ### 3. Closure properties of elementary submodels of `H_ Θ` -/

section HereditarilyClosures

/-- Every `H_ Θ` coerced to `Set ZFSet.{u}` is a transitive class. -/
instance instIsTransitiveClassHereditarilyLt (Θ : Cardinal.{u}) :
    IsTransitiveClass (H_ Θ : Set ZFSet.{u}) := (isTransitive_hereditarilyLt Θ).isTransitiveClass

section DefinableHelpers

variable {Θ : Cardinal.{u}} {A : Set (H_ Θ).toSubstructure}

/-- Bounded universal quantification over a member of `H_ Θ` preserves definability. -/
theorem definable_ball_mem {k : ℕ} (j : Fin k) {S : Set (Fin (k + 1) → (H_ Θ).toSubstructure)}
    (hS : A.Definable Language.setTheory S) :
    A.Definable Language.setTheory {v : Fin k → (H_ Θ).toSubstructure | ∀ w (hw : w ∈ (v j).val),
      Fin.snoc v ⟨w, (isTransitive_hereditarilyLt Θ).mem_trans hw (v j).property⟩ ∈ S} := by
  refine definable_of_iff (fun v ↦ ?_)
    (definable_forall (definable_imp (definable_mem (Fin.last k) (Fin.castSucc j)) hS))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun h w hw ↦ h ⟨w, (isTransitive_hereditarilyLt Θ).mem_trans hw (v j).property⟩ hw,
    fun h w hw ↦ h w.val hw⟩

/-- Bounded existential quantification over a member of `H_ Θ` preserves definability. -/
theorem definable_bex_mem {k : ℕ} (j : Fin k) {S : Set (Fin (k + 1) → (H_ Θ).toSubstructure)}
    (hS : A.Definable Language.setTheory S) :
    A.Definable Language.setTheory {v : Fin k → (H_ Θ).toSubstructure | ∃ w, ∃ hw : w ∈ (v j).val,
      Fin.snoc v ⟨w, (isTransitive_hereditarilyLt Θ).mem_trans hw (v j).property⟩ ∈ S} := by
  refine definable_of_iff (fun v ↦ ?_)
    (definable_exists (definable_and (definable_mem (Fin.last k) (Fin.castSucc j)) hS))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨w, hw, hSw⟩ ↦ ⟨w.val, hw, hSw⟩,
    fun ⟨w, hw, hSw⟩ ↦ ⟨⟨w, (isTransitive_hereditarilyLt Θ).mem_trans hw (v j).property⟩, hw, hSw⟩⟩

private lemma definable_bex_mem_const {ℰ : ZFSet.{u}} {k : ℕ} {c : ZFSet.{u}}
    (hcH : c ∈ H_ Θ) (hcℰ : c ∈ ℰ) {S : Set (Fin (k + 1) → (H_ Θ).toSubstructure)}
    (hS : (submodelSubstructure (H_ Θ) ℰ : Set (H_ Θ).toSubstructure).Definable
      Language.setTheory S) :
    (submodelSubstructure (H_ Θ) ℰ : Set (H_ Θ).toSubstructure).Definable Language.setTheory
      {v : Fin k → (H_ Θ).toSubstructure | ∃ w, ∃ hw : w ∈ c,
        Fin.snoc v ⟨w, (isTransitive_hereditarilyLt Θ).mem_trans hw hcH⟩ ∈ S} := by
  refine definable_of_iff (fun v ↦ ?_)
    (definable_exists (definable_and (definable_mem_const (Fin.last k) hcH hcℰ) hS))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last]
  exact ⟨fun ⟨w, hw, hSw⟩ ↦ ⟨w.val, hw, hSw⟩,
    fun ⟨w, hw, hSw⟩ ↦ ⟨⟨w, (isTransitive_hereditarilyLt Θ).mem_trans hw hcH⟩, hw, hSw⟩⟩

private lemma definable_subset {k : ℕ} (i j : Fin k) :
    A.Definable Language.setTheory {v : Fin k → (H_ Θ).toSubstructure | (v i).val ⊆ (v j).val} := by
  refine definable_of_iff (fun v ↦ ?_)
    (definable_ball_mem i (definable_mem (Fin.last k) (Fin.castSucc j)))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc, subset_def]

private lemma definable_disjoint {k : ℕ} (i j : Fin k) :
    A.Definable Language.setTheory {v : Fin k →
        (H_ Θ).toSubstructure | (v i).val ∩ (v j).val = ∅} := by
  refine definable_of_iff (fun v ↦ ?_)
    (definable_ball_mem i (definable_not (definable_mem (Fin.last k) (Fin.castSucc j))))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc, eq_empty]
  exact ⟨fun h u hu ↦ h u (mem_inter.mp hu).1 (mem_inter.mp hu).2,
    fun h u hui huj ↦ h u (mem_inter.mpr ⟨hui, huj⟩)⟩

private lemma definable_eq_singleton {k : ℕ} (i j : Fin k) :
    A.Definable Language.setTheory
      {v : Fin k → (H_ Θ).toSubstructure | (v i).val = ({(v j).val} : ZFSet.{u})} := by
  refine definable_of_iff (fun v ↦ ?_) (definable_forall (definable_iff
    (definable_mem (Fin.last k) (Fin.castSucc i)) (definable_coe_eq (Fin.last k) (Fin.castSucc j))))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  rw [← (instIsTransitiveClassHereditarilyLt Θ).forall_mem_iff_eq_iff_eq_singleton (v j).property
      (v i).property]
  exact ⟨fun h w hwM ↦ h ⟨w, hwM⟩, fun h w ↦ h w.val w.property⟩

private lemma definable_eq_upair {k : ℕ} (i j l : Fin k) :
    A.Definable Language.setTheory
      {v : Fin k → (H_ Θ).toSubstructure | (v i).val = ({(v j).val, (v l).val} : ZFSet.{u})} := by
  refine definable_of_iff (fun v ↦ ?_) (definable_forall (definable_iff
    (definable_mem (Fin.last k) (Fin.castSucc i))
    (definable_or (definable_coe_eq (Fin.last k) (Fin.castSucc j))
      (definable_coe_eq (Fin.last k) (Fin.castSucc l)))))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  rw [← (instIsTransitiveClassHereditarilyLt Θ).forall_mem_iff_eq_or_eq_iff_eq_pair
    (v j).property (v l).property (v i).property]
  exact ⟨fun h w hwM ↦ h ⟨w, hwM⟩, fun h w ↦ h w.val w.property⟩

private lemma definable_eq_kuratowskiPair (hΘ : Cardinal.aleph0 ≤ Θ) {k : ℕ} (i j l : Fin k) :
    A.Definable Language.setTheory
      {v : Fin k → (H_ Θ).toSubstructure | (v i).val = ZFSet.pair (v j).val (v l).val} := by
  refine definable_of_iff (fun v ↦ ?_) (definable_exists (definable_exists (definable_and
    (definable_eq_singleton (Fin.castSucc (Fin.last k)) (Fin.castSucc (Fin.castSucc j)))
    (definable_and (definable_eq_upair (Fin.last (k + 1)) (Fin.castSucc (Fin.castSucc j))
        (Fin.castSucc (Fin.castSucc l)))
      (definable_eq_upair (Fin.castSucc (Fin.castSucc i)) (Fin.castSucc (Fin.last k))
        (Fin.last (k + 1)))))))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  refine ⟨fun ⟨_, _, hs, ht, hi⟩ ↦ by rw [hi, hs, ht]; rfl, fun hi ↦
    ⟨⟨{(v j).val}, singleton_mem_hereditarilyLt hΘ (v j).property⟩,
     ⟨{(v j).val, (v l).val}, upair_mem_hereditarilyLt hΘ (v j).property
         (v l).property⟩, rfl, rfl, hi⟩⟩

private lemma definable_kuratowskiPair_mem (hΘ : Cardinal.aleph0 ≤ Θ) {k : ℕ} (j l i : Fin k) :
    A.Definable Language.setTheory
      {v : Fin k → (H_ Θ).toSubstructure | ZFSet.pair (v j).val (v l).val ∈ (v i).val} := by
  refine definable_of_iff (fun v ↦ ?_) (definable_bex_mem i
    (definable_eq_kuratowskiPair hΘ (Fin.last k) (Fin.castSucc j) (Fin.castSucc l)))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨_, hpi, hp⟩ ↦ hp ▸ hpi, fun h ↦ ⟨ZFSet.pair (v j).val (v l).val, h, rfl⟩⟩

private lemma definable_eq_sdiff {k : ℕ} (i j l : Fin k) :
    A.Definable Language.setTheory
      {v : Fin k → (H_ Θ).toSubstructure | (v i).val = (v j).val \ (v l).val} := by
  refine definable_of_iff (fun v ↦ ?_) (definable_forall (definable_iff
    (definable_mem (Fin.last k) (Fin.castSucc i))
    (definable_and (definable_mem (Fin.last k) (Fin.castSucc j))
      (definable_not (definable_mem (Fin.last k) (Fin.castSucc l))))))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  rw [← (instIsTransitiveClassHereditarilyLt Θ).forall_mem_iff_mem_and_notMem_iff_eq_sdiff
    (v j).property (v i).property (y := (v l).val)]
  exact ⟨fun h w hwM ↦ h ⟨w, hwM⟩, fun h w ↦ h w.val w.property⟩

/-- Von Neumann ordinality `(v i : ZFSet.{u}).IsOrdinal` is definable in `H_ Θ`. -/
theorem definable_isOrdinal {k : ℕ} (i : Fin k) :
    A.Definable Language.setTheory {v : Fin k → (H_ Θ).toSubstructure | (v i).val.IsOrdinal} := by
  have htr : A.Definable Language.setTheory
      {v : Fin k → (H_ Θ).toSubstructure | (v i).val.IsTransitive} := by
    refine definable_of_iff (fun v ↦ ?_)
      (definable_ball_mem i (definable_subset (Fin.last k) (Fin.castSucc i)))
    simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc, IsTransitive]
  have hmemtr : A.Definable Language.setTheory
      {v : Fin k → (H_ Θ).toSubstructure |
        ∀ a ∈ (v i).val, ∀ b ∈ (v i).val, ∀ c ∈ (v i).val, a ∈ b → b ∈ c → a ∈ c} := by
    refine definable_of_iff (fun v ↦ ?_) (definable_ball_mem i (definable_ball_mem (Fin.castSucc i)
      (definable_ball_mem (Fin.castSucc (Fin.castSucc i)) (definable_imp
        (definable_mem (Fin.castSucc (Fin.castSucc (Fin.last k))) (Fin.castSucc (Fin.last (k + 1))))
        (definable_imp (definable_mem (Fin.castSucc (Fin.last (k + 1))) (Fin.last (k + 2)))
          (definable_mem (Fin.castSucc (Fin.castSucc (Fin.last k))) (Fin.last (k + 2))))))))
    simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  refine definable_of_iff (fun v ↦ ?_) (definable_and htr hmemtr)
  rw [isOrdinal_iff_isTrans]
  exact and_congr_right fun _ ↦
    ⟨fun h ↦ ⟨fun a b c hab hbc ↦ h a.val a.property b.val b.property c.val c.property hab hbc⟩,
     fun ⟨h⟩ a ha b hb c hc hab hbc ↦ @h ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ hab hbc⟩

end DefinableHelpers

namespace IsElementarySubmodel

variable {Θ : Cardinal.{u}} {ℰ : ZFSet.{u}}

private lemma mem_of_definable_mem_iff (hℰ : IsElementarySubmodel ℰ (H_ Θ)) {z : ZFSet.{u}}
    (hz : z ∈ H_ Θ) {P : ZFSet.{u} → Prop}
    (hP : (submodelSubstructure (H_ Θ) ℰ : Set (H_ Θ).toSubstructure).Definable Language.setTheory
      {v : Fin 1 → (H_ Θ).toSubstructure | P (v 0).val})
    (hiff : ∀ u ∈ H_ Θ, u ∈ z ↔ P u) : z ∈ ℰ := by
  have hP2 : (submodelSubstructure (H_ Θ) ℰ : Set (H_ Θ).toSubstructure).Definable
      Language.setTheory {v : Fin 2 → (H_ Θ).toSubstructure | P (v (Fin.last 1)).val} :=
    hP.preimage_comp (fun _ : Fin 1 ↦ Fin.last 1)
  refine hℰ.mem_of_definable_unique
    (definable_forall (definable_iff (definable_mem (Fin.last 1) (Fin.castSucc 0)) hP2))
    hz fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  have htr := isTransitive_hereditarilyLt Θ
  exact ⟨fun h ↦ ZFSet.ext fun u ↦
      ⟨fun huv ↦ (hiff u (htr.mem_trans huv (v 0).property)).mpr
        ((h ⟨u, htr.mem_trans huv (v 0).property⟩).mp huv),
       fun huz ↦ (h ⟨u, htr.mem_trans huz hz⟩).mpr ((hiff u (htr.mem_trans huz hz)).mp huz)⟩,
    fun hw u ↦ hw ▸ hiff u.val u.property⟩

/-- **First-order Separation inside `ℰ ≺ H_ Θ`**: if `A ∈ ℰ` and `P` is definable over `ℰ`,
then `A.sep P ∈ ℰ`. -/
theorem sep_mem_of_definable (hℰ : IsElementarySubmodel ℰ (H_ Θ)) {A : ZFSet.{u}} (hA : A ∈ ℰ)
    {P : ZFSet.{u} → Prop}
    (hP : (submodelSubstructure (H_ Θ) ℰ : Set (H_ Θ).toSubstructure).Definable Language.setTheory
      {v : Fin 1 → (H_ Θ).toSubstructure | P (v 0).val}) : A.sep P ∈ ℰ :=
  hℰ.mem_of_definable_mem_iff (sep_mem_hereditarilyLt P (hℰ.subset hA))
    (definable_and (definable_mem_const 0 (hℰ.subset hA) hA) hP) fun _ _ ↦ mem_sep

/-- When `ℵ₀ ≤ Θ`, every elementary submodel `ℰ ≺ H_ Θ` contains `∅`. -/
theorem empty_mem (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ) :
    (∅ : ZFSet.{u}) ∈ ℰ :=
  hℰ.mem_of_definable_mem_iff (empty_mem_hereditarilyLt hΘ) Set.definable_empty
    fun u _ ↦ ⟨fun h ↦ (notMem_empty u h).elim, False.elim⟩

/-- When `ℵ₀ ≤ Θ`, every elementary submodel `ℰ ≺ H_ Θ` is closed under singletons. -/
theorem singleton_mem (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ)
    {a : ZFSet.{u}} (ha : a ∈ ℰ) : ({a} : ZFSet.{u}) ∈ ℰ :=
  hℰ.mem_of_definable_mem_iff (singleton_mem_hereditarilyLt hΘ (hℰ.subset ha))
    (definable_coe_eq_const 0 (hℰ.subset ha) ha) fun _ _ ↦ mem_singleton

/-- When `ℵ₀ ≤ Θ`, every elementary submodel `ℰ ≺ H_ Θ` is closed under unordered pairs. -/
theorem upair_mem (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ)
    {a b : ZFSet.{u}} (ha : a ∈ ℰ) (hb : b ∈ ℰ) : ({a, b} : ZFSet.{u}) ∈ ℰ :=
  hℰ.mem_of_definable_mem_iff (upair_mem_hereditarilyLt hΘ (hℰ.subset ha) (hℰ.subset hb))
    (definable_or (definable_coe_eq_const 0 (hℰ.subset ha) ha)
      (definable_coe_eq_const 0 (hℰ.subset hb) hb)) fun _ _ ↦ mem_pair

/-- When `ℵ₀ ≤ Θ`, every elementary submodel `ℰ ≺ H_ Θ` is closed under binary unions. -/
theorem union_mem (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ)
    {a b : ZFSet.{u}} (ha : a ∈ ℰ) (hb : b ∈ ℰ) : a ∪ b ∈ ℰ :=
  hℰ.mem_of_definable_mem_iff (union_mem_hereditarilyLt hΘ (hℰ.subset ha) (hℰ.subset hb))
    (definable_or (definable_mem_const 0 (hℰ.subset ha) ha)
      (definable_mem_const 0 (hℰ.subset hb) hb)) fun _ _ ↦ mem_union

/-- When `ℵ₀ ≤ Θ`, every elementary submodel `ℰ ≺ H_ Θ` is closed under element insertion. -/
theorem insert_mem (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ)
    {a b : ZFSet.{u}} (ha : a ∈ ℰ) (hb : b ∈ ℰ) : insert a b ∈ ℰ :=
  insert_eq a b ▸ hℰ.union_mem hΘ (hℰ.singleton_mem hΘ ha) hb

/-- When `ℵ₀ ≤ Θ`, every elementary submodel `ℰ ≺ H_ Θ` is closed under Kuratowski pairs. -/
theorem kuratowskiPair_mem (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ)
    {a b : ZFSet.{u}} (ha : a ∈ ℰ) (hb : b ∈ ℰ) : ZFSet.pair a b ∈ ℰ :=
  hℰ.upair_mem hΘ (hℰ.singleton_mem hΘ ha) (hℰ.upair_mem hΘ ha hb)

/-- If `ZFSet.pair a b ∈ ℰ` for `ℰ ≺ H_ Θ`, then its first coordinate `a ∈ ℰ`. -/
theorem fst_mem_of_kuratowskiPair_mem (hℰ : IsElementarySubmodel ℰ (H_ Θ))
    {a b : ZFSet.{u}} (hp : ZFSet.pair a b ∈ ℰ) : a ∈ ℰ := by
  have hpH := hℰ.subset hp; have htr := isTransitive_hereditarilyLt Θ
  have hsingH : ({a} : ZFSet.{u}) ∈ H_ Θ := htr.mem_trans (mem_pair.mpr (Or.inl rfl)) hpH
  refine hℰ.mem_of_definable_unique (definable_forall (definable_imp
    (definable_mem_const (Fin.last 1) hpH hp) (definable_mem (Fin.castSucc 0) (Fin.last 1))))
    (htr.mem_trans (mem_singleton.mpr rfl) hsingH) fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun h ↦ mem_singleton.mp (h ⟨{a}, hsingH⟩ (mem_pair.mpr (Or.inl rfl))),
    fun hw u hu ↦ hw ▸ (mem_pair.mp hu).elim (· ▸ mem_singleton.mpr rfl)
      (· ▸ mem_pair.mpr (Or.inl rfl))⟩

/-- When `ℵ₀ ≤ Θ`, if `ZFSet.pair a b ∈ ℰ` for `ℰ ≺ H_ Θ`, then its second coordinate `b ∈ ℰ`. -/
theorem snd_mem_of_kuratowskiPair_mem (hℰ : IsElementarySubmodel ℰ (H_ Θ))
    (hΘ : Cardinal.aleph0 ≤ Θ) {a b : ZFSet.{u}} (hp : ZFSet.pair a b ∈ ℰ) : b ∈ ℰ := by
  have haℰ := hℰ.fst_mem_of_kuratowskiPair_mem hp
  have hpH := hℰ.subset hp; have haH := hℰ.subset haℰ; have htr := isTransitive_hereditarilyLt Θ
  refine hℰ.mem_of_definable_unique (definable_exists (definable_exists (definable_and
    (definable_coe_eq_const (Fin.castSucc (Fin.last 1)) hpH hp) (definable_and
      (definable_coe_eq_const (Fin.last 2) haH haℰ)
      (definable_eq_kuratowskiPair hΘ (Fin.castSucc (Fin.last 1)) (Fin.last 2)
        (Fin.castSucc (Fin.castSucc 0)))))))
    (htr.mem_trans (mem_pair.mpr (Or.inr rfl)) (htr.mem_trans (mem_pair.mpr (Or.inr rfl)) hpH))
    fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨_, _, hp1, hx1, heq⟩ ↦ (ZFSet.pair_inj.mp (hp1 ▸ hx1 ▸ heq)).2.symm,
    fun hw ↦ ⟨⟨ZFSet.pair a b, hpH⟩, ⟨a, haH⟩, rfl, rfl, by rw [hw]⟩⟩

/-- Every elementary submodel `ℰ ≺ H_ Θ` is closed under binary intersection. -/
theorem inter_mem (hℰ : IsElementarySubmodel ℰ (H_ Θ)) {a b : ZFSet.{u}}
    (ha : a ∈ ℰ) (hb : b ∈ ℰ) : a ∩ b ∈ ℰ :=
  hℰ.mem_of_definable_mem_iff (inter_mem_hereditarilyLt (hℰ.subset ha))
    (definable_and (definable_mem_const 0 (hℰ.subset ha) ha)
      (definable_mem_const 0 (hℰ.subset hb) hb)) fun _ _ ↦ mem_inter

/-- Every elementary submodel `ℰ ≺ H_ Θ` is closed under set difference. -/
theorem sdiff_mem (hℰ : IsElementarySubmodel ℰ (H_ Θ)) {a b : ZFSet.{u}}
    (ha : a ∈ ℰ) (hb : b ∈ ℰ) : a \ b ∈ ℰ :=
  hℰ.mem_of_definable_mem_iff (sdiff_mem_hereditarilyLt (hℰ.subset ha))
    (definable_and (definable_mem_const 0 (hℰ.subset ha) ha)
      (definable_not (definable_mem_const 0 (hℰ.subset hb) hb))) fun _ _ ↦ mem_sdiff

/-- Every elementary submodel `ℰ ≺ H_ Θ` is closed under arbitrary union `⋃₀`. -/
theorem sUnion_mem (hℰ : IsElementarySubmodel ℰ (H_ Θ)) {a : ZFSet.{u}} (ha : a ∈ ℰ) :
    ⋃₀ a ∈ ℰ := by
  refine hℰ.mem_of_definable_mem_iff (sUnion_mem_hereditarilyLt (hℰ.subset ha))
    (definable_of_iff (fun v ↦ ?_) (definable_bex_mem_const (hℰ.subset ha) ha
      (definable_mem (Fin.castSucc 0) (Fin.last 1)))) fun _ _ ↦ mem_sUnion
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc, exists_prop]

/-- When `ℵ₀ ≤ Θ`, every finite von Neumann ordinal `(n : Ordinal.{u}).toZFSet` belongs to `ℰ`. -/
theorem nat_toZFSet_mem (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ) :
    ∀ n : ℕ, (n : Ordinal.{u}).toZFSet ∈ ℰ
  | 0 => by simpa [Ordinal.toZFSet_zero] using hℰ.empty_mem hΘ
  | n + 1 => by
      rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
      exact hℰ.insert_mem hΘ (hℰ.nat_toZFSet_mem hΘ n) (hℰ.nat_toZFSet_mem hΘ n)

/-- When `ℵ₀ ≤ Θ`, every elementary submodel `ℰ ≺ H_ Θ` is infinite (`ℵ₀ ≤ ℰ.card`). -/
theorem aleph0_le_card (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ) :
    Cardinal.aleph0 ≤ ℰ.card := by
  have hle : Cardinal.aleph0.{u + 1} ≤ #(ℰ : Type (u + 1)) := by
    have hnat : #(ULift.{u + 1} ℕ) = Cardinal.aleph0.{u + 1} := by simp
    rw [← hnat]
    refine Cardinal.mk_le_of_injective (f := fun n : ULift.{u + 1} ℕ ↦
      (⟨(n.down : Ordinal.{u}).toZFSet, hℰ.nat_toZFSet_mem hΘ n.down⟩ : ℰ)) fun _ _ h ↦
      congrArg ULift.up (Nat.cast_injective (Ordinal.toZFSet_injective (congrArg Subtype.val h)))
  rwa [ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_aleph0.{u + 1, u}, Cardinal.lift_le] at hle

/-- **Finite subset closure (`Set.Finite` form)**: when `ℵ₀ ≤ Θ`, for every finite `s ⊆ ℰ`,
`(H_ Θ).sep (· ∈ s) ∈ ℰ`. -/
theorem sep_mem_of_finite_subset (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ)
    {s : Set ZFSet.{u}} (hs : s.Finite) (hsub : ∀ x ∈ s, x ∈ ℰ) : (H_ Θ).sep (· ∈ s) ∈ ℰ := by
  revert hsub
  refine Set.Finite.induction_on (motive := fun s _ ↦ (∀ x ∈ s, x ∈ ℰ) → (H_ Θ).sep (· ∈ s) ∈ ℰ)
    s hs (fun _ ↦ ?_) (fun {a t} _ _ ih hsub' ↦ ?_)
  · have heq : (H_ Θ).sep (· ∈ (∅ : Set ZFSet.{u})) = ∅ := by ext z; simp
    exact heq ▸ hℰ.empty_mem hΘ
  · have ha : a ∈ ℰ := hsub' a (Set.mem_insert a t)
    have heq : (H_ Θ).sep (· ∈ insert a t) = insert a ((H_ Θ).sep (· ∈ t)) := by
      ext z; simp only [mem_sep, Set.mem_insert_iff, mem_insert_iff]
      exact ⟨fun ⟨hzH, h⟩ ↦ h.elim Or.inl fun hzt ↦ Or.inr ⟨hzH, hzt⟩, fun h ↦ by
        rcases h with rfl | ⟨hzH, hzt⟩
        · exact ⟨hℰ.subset ha, Or.inl rfl⟩
        · exact ⟨hzH, Or.inr hzt⟩⟩
    exact heq ▸ hℰ.insert_mem hΘ ha (ih fun x hx ↦ hsub' x (Set.mem_insert_of_mem a hx))

/-- **Finite subset closure**: when `ℵ₀ ≤ Θ` and `ℰ ≺ H_ Θ`, every finite subset `X ⊆ ℰ`
(`X.card < ℵ₀`) belongs to `ℰ`. -/
theorem mem_of_subset_of_card_lt_aleph0 (hℰ : IsElementarySubmodel ℰ (H_ Θ))
    (hΘ : Cardinal.aleph0 ≤ Θ) {X : ZFSet.{u}} (hX : X ⊆ ℰ) (hfin : X.card < Cardinal.aleph0) :
    X ∈ ℰ := by
  have hsetfin : (X : Set ZFSet.{u}).Finite := by
    rw [← mk_set_lt_aleph0_iff]
    change #(X : Type (u + 1)) < Cardinal.aleph0.{u + 1}
    rwa [ZFSet.cardinalMk_coe_sort, ← Cardinal.lift_aleph0.{u + 1, u}, Cardinal.lift_lt]
  have heq : (H_ Θ).sep (· ∈ (X : Set ZFSet.{u})) = X := by
    ext z; simp only [mem_sep, SetLike.mem_coe, and_iff_right_iff_imp]
    exact fun hz ↦ hℰ.subset (hX hz)
  exact heq ▸ hℰ.sep_mem_of_finite_subset hΘ hsetfin fun _ hz ↦ hX hz

/-- When `𝒞, S ∈ ℰ ≺ H_ Θ`, the subfamily `𝒞.sep (· ⊆ S)` belongs to `ℰ`. -/
theorem sep_subset_mem (hℰ : IsElementarySubmodel ℰ (H_ Θ)) {𝒞 S : ZFSet.{u}}
    (h𝒞 : 𝒞 ∈ ℰ) (hS : S ∈ ℰ) : 𝒞.sep (· ⊆ S) ∈ ℰ := by
  refine hℰ.sep_mem_of_definable h𝒞 (definable_of_iff (fun v ↦ ?_)
    (definable_ball_mem 0 (definable_mem_const (Fin.last 1) (hℰ.subset hS) hS)))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, subset_def]

/-- When `𝒞, S ∈ ℰ ≺ H_ Θ`, the subfamily `𝒞.sep (fun C ↦ C ∩ S = ∅)` belongs to `ℰ`. -/
theorem sep_disjoint_mem (hℰ : IsElementarySubmodel ℰ (H_ Θ)) {𝒞 S : ZFSet.{u}}
    (h𝒞 : 𝒞 ∈ ℰ) (hS : S ∈ ℰ) : 𝒞.sep (fun C ↦ C ∩ S = ∅) ∈ ℰ := by
  refine hℰ.sep_mem_of_definable h𝒞 (definable_of_iff (fun v ↦ ?_) (definable_exists
    (definable_and (definable_coe_eq_const (Fin.last 1) (hℰ.subset hS) hS)
      (definable_disjoint (Fin.castSucc 0) (Fin.last 1)))))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨_, hw, h⟩ ↦ hw ▸ h, fun h ↦ ⟨⟨S, hℰ.subset hS⟩, rfl, h⟩⟩

end IsElementarySubmodel

/-- Negative benchmark: `{∅}` is not an elementary submodel of `H_ ℵ₀`, since it is not closed
under singletons. -/
theorem not_isElementarySubmodel_singleton_empty :
    ¬ IsElementarySubmodel ({(∅ : ZFSet.{u})} : ZFSet.{u}) (H_ Cardinal.aleph0) := fun h ↦
  mem_irrefl ({(∅ : ZFSet.{u})} : ZFSet.{u}) (h.singleton_mem le_rfl (mem_singleton.mpr rfl))

/-- The family `{C \ F | C ∈ 𝒞, F ⊆ C}` of relative complements of `F` in supersets from `𝒞`. -/
noncomputable def sdiffExtFamily (𝒞 F : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun C : Shrink.{u} (𝒞.sep (F ⊆ ·)) ↦ ((equivShrink _).symm C).val \ F

/-- Definitional unfolding of `ZFSet.sdiffExtFamily`. -/
theorem sdiffExtFamily_def (𝒞 F : ZFSet.{u}) :
    sdiffExtFamily 𝒞 F =
      ZFSet.range fun C : Shrink.{u} (𝒞.sep (F ⊆ ·)) ↦ ((equivShrink _).symm C).val \ F := rfl

@[simp, grind =]
theorem mem_sdiffExtFamily_iff {𝒞 F X : ZFSet.{u}} :
    X ∈ sdiffExtFamily 𝒞 F ↔ ∃ C ∈ 𝒞, F ⊆ C ∧ X = C \ F := by
  rw [sdiffExtFamily_def, mem_range]
  exact ⟨fun ⟨C, hC⟩ ↦
      let ⟨h1, h2⟩ := mem_sep.mp ((equivShrink _).symm C).property
      ⟨_, h1, h2, hC.symm⟩,
    fun ⟨C, h1, h2, hX⟩ ↦ ⟨equivShrink _ ⟨C, mem_sep.mpr ⟨h1, h2⟩⟩, by simpa using hX.symm⟩⟩

/-- For every infinite `Θ ≥ ℵ₀`, if `𝒞 ∈ H_ Θ` then `sdiffExtFamily 𝒞 F ∈ H_ Θ`. -/
theorem sdiffExtFamily_mem_hereditarilyLt {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ)
    {𝒞 F : ZFSet.{u}} (h𝒞 : 𝒞 ∈ H_ Θ) : sdiffExtFamily 𝒞 F ∈ H_ Θ := by
  let T : ZFSet.{u} := sdiffExtFamily 𝒞 F ∪ 𝒞.transitiveClosure
  have hT_trans : T.IsTransitive := fun y hy z hz ↦ (mem_union.mp hy).elim
    (fun hy ↦ let ⟨C, hC𝒞, _, h⟩ := mem_sdiffExtFamily_iff.mp hy
      mem_union.mpr (Or.inr ((isTransitive_transitiveClosure 𝒞).mem_trans
        (mem_sdiff.mp (h ▸ hz)).1 (mem_transitiveClosure_of_mem hC𝒞))))
    (fun hy ↦ mem_union.mpr (Or.inr ((isTransitive_transitiveClosure 𝒞).mem_trans hz hy)))
  have hcard_fam : (sdiffExtFamily 𝒞 F).card < Θ :=
    ((Cardinal.lift_le.mp lift_card_range_le.{u, u}).trans (card_mono sep_subset)).trans_lt
      (card_lt_of_mem_hereditarilyLt h𝒞)
  exact mem_hereditarilyLt_iff.mpr
    ((card_mono (transitiveClosure_subset hT_trans (fun _ h ↦ mem_union.mpr (Or.inl h)))).trans_lt
      (card_union_le.trans_lt (Cardinal.add_lt_of_lt hΘ hcard_fam (mem_hereditarilyLt_iff.mp h𝒞))))

/-- When `ℵ₀ ≤ Θ` and `𝒞, F ∈ ℰ ≺ H_ Θ`, `sdiffExtFamily 𝒞 F ∈ ℰ`. -/
theorem IsElementarySubmodel.sdiffExtFamily_mem {Θ : Cardinal.{u}} {ℰ : ZFSet.{u}}
    (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ)
    {𝒞 F : ZFSet.{u}} (h𝒞 : 𝒞 ∈ ℰ) (hF : F ∈ ℰ) : sdiffExtFamily 𝒞 F ∈ ℰ := by
  refine hℰ.mem_of_definable_mem_iff (sdiffExtFamily_mem_hereditarilyLt hΘ (hℰ.subset h𝒞))
    (definable_of_iff (fun v ↦ ?_) (definable_bex_mem_const (hℰ.subset h𝒞) h𝒞
      (definable_exists (definable_and (definable_coe_eq_const (Fin.last 2) (hℰ.subset hF) hF)
        (definable_and (definable_subset (Fin.last 2) (Fin.castSucc (Fin.last 1)))
          (definable_eq_sdiff (Fin.castSucc (Fin.castSucc 0))
            (Fin.castSucc (Fin.last 1)) (Fin.last 2)))))))
    fun _ _ ↦ mem_sdiffExtFamily_iff
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨C, hC, _, hf, hsub, heq⟩ ↦ ⟨C, hC, hf ▸ hsub, hf ▸ heq⟩,
    fun ⟨C, hC, hsub, heq⟩ ↦ ⟨C, hC, ⟨F, hℰ.subset hF⟩, rfl, hsub, heq⟩⟩

/-- The family of domains of positive `tag`-tagged extensions `C \ F` for `C ∈ 𝒪` with `F ⊆ C`. -/
noncomputable def posExtDomFamily (𝒪 F tag : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun C : Shrink.{u}
      (𝒪.sep fun C ↦ F ⊆ C ∧ ∀ p ∈ C \ F, ∃ e, p = ZFSet.pair e tag) ↦
    (⋃₀ (⋃₀ (((equivShrink _).symm C).val \ F))).sep
      (fun e ↦ ZFSet.pair e tag ∈ ((equivShrink _).symm C).val \ F)

/-- Definitional unfolding of `ZFSet.posExtDomFamily`. -/
theorem posExtDomFamily_def (𝒪 F tag : ZFSet.{u}) :
    posExtDomFamily 𝒪 F tag =
      ZFSet.range fun C : Shrink.{u}
          (𝒪.sep fun C ↦ F ⊆ C ∧ ∀ p ∈ C \ F, ∃ e, p = ZFSet.pair e tag) ↦
        (⋃₀ (⋃₀ (((equivShrink _).symm C).val \ F))).sep
          (fun e ↦ ZFSet.pair e tag ∈ ((equivShrink _).symm C).val \ F) := rfl

@[simp, grind =]
theorem mem_posExtDomFamily_iff {𝒪 F tag U : ZFSet.{u}} :
    U ∈ posExtDomFamily 𝒪 F tag ↔
      ∃ C ∈ 𝒪, F ⊆ C ∧ (∀ p ∈ C \ F, ∃ e, p = ZFSet.pair e tag) ∧
        U = (⋃₀ (⋃₀ (C \ F))).sep (fun e ↦ ZFSet.pair e tag ∈ C \ F) := by
  rw [posExtDomFamily_def, mem_range]
  exact ⟨fun ⟨C, hC⟩ ↦ let ⟨h1, h2, h3⟩ := mem_sep.mp ((equivShrink _).symm C).property
      ⟨_, h1, h2, h3, hC.symm⟩,
    fun ⟨C, h1, h2, h3, hU⟩ ↦
      ⟨equivShrink _ ⟨C, mem_sep.mpr ⟨h1, h2, h3⟩⟩, by simpa using hU.symm⟩⟩

/-- For every infinite `Θ ≥ ℵ₀`, if `𝒪 ∈ H_ Θ` then `posExtDomFamily 𝒪 F tag ∈ H_ Θ`. -/
theorem posExtDomFamily_mem_hereditarilyLt {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ)
    {𝒪 F tag : ZFSet.{u}} (h𝒪 : 𝒪 ∈ H_ Θ) : posExtDomFamily 𝒪 F tag ∈ H_ Θ := by
  let T : ZFSet.{u} := posExtDomFamily 𝒪 F tag ∪ 𝒪.transitiveClosure
  have hT_trans : T.IsTransitive := fun y hy z hz ↦ (mem_union.mp hy).elim (fun hy ↦ by
    obtain ⟨C, hC𝒪, -, -, rfl⟩ := mem_posExtDomFamily_iff.mp hy
    obtain ⟨u, hu, hzu⟩ := mem_sUnion.mp (mem_sep.mp hz).1
    obtain ⟨p, hp, hup⟩ := mem_sUnion.mp hu; have htc := isTransitive_transitiveClosure 𝒪
    exact mem_union.mpr (Or.inr (htc.mem_trans hzu (htc.mem_trans hup
      (htc.mem_trans (mem_sdiff.mp hp).1 (mem_transitiveClosure_of_mem hC𝒪))))))
    (fun hy ↦ mem_union.mpr (Or.inr ((isTransitive_transitiveClosure 𝒪).mem_trans hz hy)))
  have hcard_fam : (posExtDomFamily 𝒪 F tag).card < Θ :=
    ((Cardinal.lift_le.mp lift_card_range_le.{u, u}).trans (card_mono sep_subset)).trans_lt
      (card_lt_of_mem_hereditarilyLt h𝒪)
  exact mem_hereditarilyLt_iff.mpr
    ((card_mono (transitiveClosure_subset hT_trans (fun _ h ↦ mem_union.mpr (Or.inl h)))).trans_lt
      (card_union_le.trans_lt (Cardinal.add_lt_of_lt hΘ hcard_fam (mem_hereditarilyLt_iff.mp h𝒪))))

private lemma mem_sUnion_sUnion_of_pair_mem {e tag A : ZFSet.{u}} (h : ZFSet.pair e tag ∈ A) :
    e ∈ ⋃₀ (⋃₀ A) :=
  mem_sUnion.mpr ⟨{e}, mem_sUnion.mpr ⟨ZFSet.pair e tag, h, mem_pair.mpr (Or.inl rfl)⟩,
    mem_singleton.mpr rfl⟩

/-- When `ℵ₀ ≤ Θ` and `𝒪, F, tag ∈ ℰ ≺ H_ Θ`, `posExtDomFamily 𝒪 F tag ∈ ℰ`. -/
theorem IsElementarySubmodel.posExtDomFamily_mem {Θ : Cardinal.{u}} {ℰ : ZFSet.{u}}
    (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ)
    {𝒪 F tag : ZFSet.{u}} (h𝒪 : 𝒪 ∈ ℰ) (hF : F ∈ ℰ) (htag : tag ∈ ℰ) :
    posExtDomFamily 𝒪 F tag ∈ ℰ := by
  have h𝒪H := hℰ.subset h𝒪; have hFH := hℰ.subset hF; have htagH := hℰ.subset htag
  refine hℰ.mem_of_definable_mem_iff (posExtDomFamily_mem_hereditarilyLt hΘ h𝒪H)
    (definable_of_iff (fun v ↦ ?_) (definable_bex_mem_const h𝒪H h𝒪
      (definable_exists (definable_exists
        (definable_and (definable_coe_eq_const (Fin.castSucc (Fin.last 2)) hFH hF)
          (definable_and (definable_coe_eq_const (Fin.last 3) htagH htag)
            (definable_and (definable_subset (Fin.castSucc (Fin.last 2))
                (Fin.castSucc (Fin.castSucc (Fin.last 1))))
              (definable_and
                (definable_ball_mem (Fin.castSucc (Fin.castSucc (Fin.last 1)))
                  (definable_imp (definable_not (definable_mem (Fin.last 4)
                      (Fin.castSucc (Fin.castSucc (Fin.last 2)))))
                    (definable_exists (definable_eq_kuratowskiPair hΘ (Fin.castSucc (Fin.last 4))
                      (Fin.last 5) (Fin.castSucc (Fin.castSucc (Fin.last 3)))))))
                (definable_forall (definable_iff
                  (definable_mem (Fin.last 4)
                    (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.castSucc 0)))))
                  (definable_bex_mem (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last 1))))
                    (definable_and
                      (definable_not (definable_mem (Fin.last 5)
                        (Fin.castSucc (Fin.castSucc (Fin.castSucc (Fin.last 2))))))
                      (definable_eq_kuratowskiPair hΘ (Fin.last 5) (Fin.castSucc (Fin.last 4))
                        (Fin.castSucc (Fin.castSucc (Fin.last 3))))))))))))))))
    fun _ _ ↦ mem_posExtDomFamily_iff
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  have htr := isTransitive_hereditarilyLt Θ
  constructor
  · rintro ⟨C, hC𝒪, _, _, hf, ht, hFC, htagC, hU⟩
    rw [hf] at hFC htagC hU; rw [ht] at htagC hU
    refine ⟨C, hC𝒪, hFC, fun p hp ↦
      let ⟨e, he⟩ := htagC p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2; ⟨e.val, he⟩, ?_⟩
    refine ZFSet.ext fun e ↦ ?_
    rw [mem_sep]
    refine ⟨fun heU ↦ ?_, fun ⟨_, hpm⟩ ↦ ?_⟩
    · obtain ⟨p, hpC, hpF, hp⟩ := (hU ⟨e, htr.mem_trans heU (v 0).property⟩).mp heU
      have hpm : ZFSet.pair e tag ∈ C \ F := mem_sdiff.mpr ⟨hp ▸ hpC, hp ▸ hpF⟩
      exact ⟨mem_sUnion_sUnion_of_pair_mem hpm, hpm⟩
    · obtain ⟨hpC, hpF⟩ := mem_sdiff.mp hpm
      have heH : e ∈ H_ Θ := htr.mem_trans (mem_singleton.mpr rfl)
        (htr.mem_trans (mem_pair.mpr (Or.inl rfl)) (htr.mem_trans hpC (htr.mem_trans hC𝒪 h𝒪H)))
      exact (hU ⟨e, heH⟩).mpr ⟨ZFSet.pair e tag, hpC, hpF, rfl⟩
  · rintro ⟨C, hC𝒪, hFC, htagC, hU⟩
    refine ⟨C, hC𝒪, ⟨F, hFH⟩, ⟨tag, htagH⟩, rfl, rfl, hFC, fun p hpC hpF ↦ ?_, fun e ↦ ?_⟩
    · obtain ⟨e, he⟩ := htagC p (mem_sdiff.mpr ⟨hpC, hpF⟩)
      exact ⟨⟨e, htr.mem_trans (mem_singleton.mpr rfl) (htr.mem_trans (mem_pair.mpr (Or.inl rfl))
        (he ▸ htr.mem_trans hpC (htr.mem_trans hC𝒪 h𝒪H)))⟩, he⟩
    · rw [hU, mem_sep]
      refine ⟨fun ⟨_, hpm⟩ ↦ ⟨ZFSet.pair e.val tag, (mem_sdiff.mp hpm).1,
          (mem_sdiff.mp hpm).2, rfl⟩,
        fun ⟨_, hpC, hpF, hp⟩ ↦ ?_⟩
      have hpm : ZFSet.pair e.val tag ∈ C \ F := mem_sdiff.mpr ⟨hp ▸ hpC, hp ▸ hpF⟩
      exact ⟨mem_sUnion_sUnion_of_pair_mem hpm, hpm⟩

/-- When `ℵ₀ ≤ Θ` and `𝒪, S ∈ ℰ ≺ H_ Θ`, the subfamily of `C ∈ 𝒪` consisting solely of pairs
`ZFSet.pair e s` with `e ∈ S` belongs to `ℰ`. -/
theorem IsElementarySubmodel.sep_pairs_fst_mem_mem {Θ : Cardinal.{u}} {ℰ : ZFSet.{u}}
    (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ)
    {𝒪 S : ZFSet.{u}} (h𝒪 : 𝒪 ∈ ℰ) (hS : S ∈ ℰ) :
    𝒪.sep (fun C ↦ ∀ p ∈ C, ∃ e ∈ S, ∃ s, p = ZFSet.pair e s) ∈ ℰ := by
  have hSH := hℰ.subset hS
  refine hℰ.sep_mem_of_definable h𝒪 (definable_of_iff (fun v ↦ ?_)
    (definable_ball_mem 0 (definable_bex_mem_const hSH hS (definable_exists
      (definable_eq_kuratowskiPair hΘ (Fin.castSucc (Fin.castSucc (Fin.last 1)))
        (Fin.castSucc (Fin.last 2)) (Fin.last 3))))))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  have htr := isTransitive_hereditarilyLt Θ
  exact ⟨fun h p hp ↦ let ⟨e, heS, s, hp'⟩ := h p hp; ⟨e, heS, s.val, hp'⟩,
    fun h p hp ↦ let ⟨e, heS, s, hp'⟩ := h p hp
      ⟨e, heS, ⟨s, htr.mem_trans (mem_pair.mpr (Or.inr rfl))
        (htr.mem_trans (mem_pair.mpr (Or.inr rfl)) (hp' ▸ htr.mem_trans hp (v 0).property))⟩, hp'⟩⟩

/-- When `ℵ₀ ≤ Θ` and `𝒪, S ∈ ℰ ≺ H_ Θ`, the subfamily of `C ∈ 𝒪` containing no pair
`ZFSet.pair e s` with `e ∈ S` belongs to `ℰ`. -/
theorem IsElementarySubmodel.sep_pairs_fst_notMem_mem {Θ : Cardinal.{u}} {ℰ : ZFSet.{u}}
    (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ)
    {𝒪 S : ZFSet.{u}} (h𝒪 : 𝒪 ∈ ℰ) (hS : S ∈ ℰ) :
    𝒪.sep (fun C ↦ ∀ p ∈ C, ∀ e ∈ S, ∀ s, p ≠ ZFSet.pair e s) ∈ ℰ := by
  have hSH := hℰ.subset hS
  refine hℰ.sep_mem_of_definable h𝒪 (definable_of_iff (fun v ↦ ?_)
    (definable_ball_mem 0 (definable_forall (definable_imp (definable_mem_const (Fin.last 2) hSH hS)
      (definable_forall (definable_not (definable_eq_kuratowskiPair hΘ
        (Fin.castSucc (Fin.castSucc (Fin.last 1))) (Fin.castSucc (Fin.last 2)) (Fin.last 3))))))))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  have htr := isTransitive_hereditarilyLt Θ
  exact ⟨fun h p hp e heS s hp' ↦ h p hp ⟨e, htr.mem_trans heS hSH⟩ heS
      ⟨s, htr.mem_trans (mem_pair.mpr (Or.inr rfl))
        (htr.mem_trans (mem_pair.mpr (Or.inr rfl)) (hp' ▸ htr.mem_trans hp (v 0).property))⟩ hp',
    fun h p hp e heS s hp' ↦ h p hp e.val heS s.val hp'⟩

end HereditarilyClosures

/-! ### 4. ZFC bijections and Soukup's Big-Set Theorem -/

section BigSet

private lemma isZFBijection_iff_explicit {A B g : ZFSet.{u}} :
    IsZFBijection A B g ↔
      (∀ p ∈ g, ∃ a ∈ A, ∃ b ∈ B, p = ZFSet.pair a b) ∧
      (∀ a ∈ A, ∃ b ∈ B, ZFSet.pair a b ∈ g) ∧
      (∀ a ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B, ZFSet.pair a b₁ ∈ g → ZFSet.pair a b₂ ∈ g → b₁ = b₂) ∧
      (∀ b ∈ B, ∃ a ∈ A, ZFSet.pair a b ∈ g) ∧
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b ∈ B, ZFSet.pair a₁ b ∈ g → ZFSet.pair a₂ b ∈ g → a₁ = a₂) := by
  rw [isZFBijection_iff]
  refine ⟨fun ⟨⟨hsub, huniq⟩, hinj, hsurj⟩ ↦
    ⟨fun p hp ↦ mem_prod.mp (hsub hp),
      fun a ha ↦ let ⟨b, hp, _⟩ := huniq a ha; ⟨b, (pair_mem_prod.mp (hsub hp)).2, hp⟩,
      fun a ha _ _ _ _ h1 h2 ↦ (huniq a ha).unique h1 h2,
      hsurj,
      fun a₁ ha₁ a₂ ha₂ b _ h1 h2 ↦ hinj a₁ ha₁ a₂ ha₂ b h1 h2⟩,
    fun ⟨hsub, htot, hfun, hsurj, hinj⟩ ↦ ?_⟩
  have hsub' : g ⊆ A.prod B := fun p hp ↦ mem_prod.mpr (hsub p hp)
  refine ⟨⟨hsub', fun a ha ↦ ?_⟩,
    fun a₁ ha₁ a₂ ha₂ b h1 h2 ↦ hinj a₁ ha₁ a₂ ha₂ b (pair_mem_prod.mp (hsub' h1)).2 h1 h2, hsurj⟩
  obtain ⟨b, hb, hp⟩ := htot a ha
  exact ⟨b, hp, fun b' hp' ↦ hfun a ha b' (pair_mem_prod.mp (hsub' hp')).2 b hb hp' hp⟩

/-- Any ZFC bijection `g` from `A` to `B` induces a type equivalence `A ≃ B`. -/
noncomputable def IsZFBijection.toEquiv {A B g : ZFSet.{u}} (hg : IsZFBijection A B g) :
    (A : Type (u + 1)) ≃ (B : Type (u + 1)) := by
  classical
  have hex : ∀ a : A, ∃ b : B, ZFSet.pair a.val b.val ∈ g := fun a ↦
    let ⟨b, hp, _⟩ := hg.1.2 a.val a.property; ⟨⟨b, (pair_mem_prod.mp (hg.1.1 hp)).2⟩, hp⟩
  exact
    { toFun := fun a ↦ Classical.choose (hex a)
      invFun := fun b ↦
        ⟨Classical.choose (hg.2.2 b.val b.property), (Classical.choose_spec
            (hg.2.2 b.val b.property)).1⟩
      left_inv := fun a ↦ Subtype.ext <|
        let h1 := Classical.choose_spec (hex a)
        let h2 := Classical.choose_spec (hg.2.2 (Classical.choose (hex a)).val
          (Classical.choose (hex a)).property)
        hg.2.1 _ h2.1 a.val a.property _ h2.2 h1
      right_inv := fun b ↦ Subtype.ext <|
        let h1 := Classical.choose_spec (hg.2.2 b.val b.property)
        let a' : A := ⟨Classical.choose (hg.2.2 b.val b.property), h1.1⟩
        (hg.1.2 a'.val a'.property).unique (Classical.choose_spec (hex a')) h1.2 }

/-- The forward pair of `IsZFBijection.toEquiv` belongs to `g`. -/
theorem IsZFBijection.pair_toEquiv_mem {A B g : ZFSet.{u}} (hg : IsZFBijection A B g) (a : A) :
    ZFSet.pair a.val (hg.toEquiv a).val ∈ g := by
  let hex : ∀ a : A, ∃ b : B, ZFSet.pair a.val b.val ∈ g := fun x ↦
    let ⟨b, hp, _⟩ := hg.1.2 x.val x.property; ⟨⟨b, (pair_mem_prod.mp (hg.1.1 hp)).2⟩, hp⟩
  exact Classical.choose_spec (hex a)

/-- For every `X ∈ H_ Θ`, the von Neumann initial ordinal `X.card.ord.toZFSet` belongs to `H_ Θ`.
-/
theorem ord_card_toZFSet_mem_hereditarilyLt {Θ : Cardinal.{u}} {X : ZFSet.{u}} (hX : X ∈ H_ Θ) :
    X.card.ord.toZFSet ∈ H_ Θ := by
  rw [mem_hereditarilyLt_iff, transitiveClosure_toZFSet, Ordinal.card_toZFSet, Cardinal.card_ord]
  exact card_lt_of_mem_hereditarilyLt hX

/-- When `ℵ₀ ≤ Θ`, every `X ∈ H_ Θ` admits a ZFC bijection `g ∈ H_ Θ` from `X.card.ord.toZFSet`
onto `X`. -/
theorem exists_isZFBijection_mem_hereditarilyLt {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ)
    {X : ZFSet.{u}} (hX : X ∈ H_ Θ) : ∃ g ∈ H_ Θ, IsZFBijection X.card.ord.toZFSet X g := by
  have hcard : #(X.card.ord.toZFSet : Type (u + 1)) = #(X : Type (u + 1)) := by
    rw [ZFSet.cardinalMk_coe_sort, ZFSet.cardinalMk_coe_sort, Ordinal.card_toZFSet,
      Cardinal.card_ord]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard
  let g : ZFSet.{u} := ZFSet.range fun ξ : Shrink.{u} X.card.ord.toZFSet ↦
    ZFSet.pair ((equivShrink _).symm ξ).val (e ((equivShrink _).symm ξ)).val
  have hg_sub : g ⊆ ZFSet.prod X.card.ord.toZFSet X := fun p hp ↦ by
    obtain ⟨ξ, rfl⟩ := mem_range.mp hp
    exact mem_prod.mpr ⟨_, ((equivShrink _).symm ξ).property, _, (e
        ((equivShrink _).symm ξ)).property, rfl⟩
  have hmem_g : ∀ a b, ZFSet.pair a b ∈ g ↔
      ∃ ha : a ∈ X.card.ord.toZFSet, (e ⟨a, ha⟩).val = b := fun a b ↦ by
    rw [mem_range]
    refine ⟨fun ⟨ξ, hξ⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ ⟨equivShrink _ ⟨a, ha⟩, by simpa using hb⟩⟩
    obtain ⟨ha, hb⟩ := ZFSet.pair_inj.mp hξ
    have ha' : a ∈ X.card.ord.toZFSet := ha ▸ ((equivShrink _).symm ξ).property
    exact ⟨ha', (Subtype.ext ha.symm : (⟨a, ha'⟩ : X.card.ord.toZFSet) = _).symm ▸ hb⟩
  refine ⟨g, mem_hereditarilyLt_of_subset hg_sub
      (prod_mem_hereditarilyLt hΘ (ord_card_toZFSet_mem_hereditarilyLt hX) hX),
    isZFBijection_iff_explicit.mpr ⟨fun p hp ↦ mem_prod.mp (hg_sub hp),
      fun a ha ↦ ⟨(e ⟨a, ha⟩).val, (e ⟨a, ha⟩).property, (hmem_g a _).mpr ⟨ha, rfl⟩⟩,
      fun a _ b₁ _ b₂ _ h1 h2 ↦ ((hmem_g a b₁).mp h1).2.symm.trans ((hmem_g a b₂).mp h2).2,
      fun b hb ↦ ⟨(e.symm ⟨b, hb⟩).val, (e.symm ⟨b, hb⟩).property,
        (hmem_g _ b).mpr ⟨(e.symm ⟨b, hb⟩).property, congrArg Subtype.val
            (e.apply_symm_apply ⟨b, hb⟩)⟩⟩,
      fun a₁ _ a₂ _ b _ h1 h2 ↦ by
        obtain ⟨_, hb₁⟩ := (hmem_g a₁ b).mp h1; obtain ⟨_, hb₂⟩ := (hmem_g a₂ b).mp h2
        exact congrArg Subtype.val (e.injective (Subtype.ext (hb₁.trans hb₂.symm)))⟩⟩

private lemma definable_isZFBijection {Θ : Cardinal.{u}} (hΘ : Cardinal.aleph0 ≤ Θ)
    {A : Set (H_ Θ).toSubstructure} {k : ℕ} (i j l : Fin k) :
    A.Definable Language.setTheory
      {v : Fin k → (H_ Θ).toSubstructure | IsZFBijection (v j).val (v l).val (v i).val} := by
  refine definable_of_iff (fun v ↦ ?_) (definable_and
    (definable_ball_mem i (definable_bex_mem (Fin.castSucc j)
      (definable_bex_mem (Fin.castSucc (Fin.castSucc l))
        (definable_eq_kuratowskiPair hΘ (Fin.castSucc (Fin.castSucc (Fin.last k)))
          (Fin.castSucc (Fin.last (k + 1))) (Fin.last (k + 2))))))
    (definable_and (definable_ball_mem j (definable_bex_mem (Fin.castSucc l)
      (definable_kuratowskiPair_mem hΘ (Fin.castSucc (Fin.last k)) (Fin.last (k + 1))
        (Fin.castSucc (Fin.castSucc i)))))
      (definable_and (definable_ball_mem j (definable_ball_mem (Fin.castSucc l)
        (definable_ball_mem (Fin.castSucc (Fin.castSucc l))
          (definable_imp (definable_kuratowskiPair_mem hΘ
              (Fin.castSucc (Fin.castSucc (Fin.last k))) (Fin.castSucc (Fin.last (k + 1)))
              (Fin.castSucc (Fin.castSucc (Fin.castSucc i))))
            (definable_imp (definable_kuratowskiPair_mem hΘ
                (Fin.castSucc (Fin.castSucc (Fin.last k))) (Fin.last (k + 2))
                (Fin.castSucc (Fin.castSucc (Fin.castSucc i))))
              (definable_coe_eq (Fin.castSucc (Fin.last (k + 1))) (Fin.last (k + 2))))))))
        (definable_and (definable_ball_mem l (definable_bex_mem (Fin.castSucc j)
          (definable_kuratowskiPair_mem hΘ (Fin.last (k + 1)) (Fin.castSucc (Fin.last k))
            (Fin.castSucc (Fin.castSucc i)))))
          (definable_ball_mem j (definable_ball_mem (Fin.castSucc j)
            (definable_ball_mem (Fin.castSucc (Fin.castSucc l))
              (definable_imp (definable_kuratowskiPair_mem hΘ
                  (Fin.castSucc (Fin.castSucc (Fin.last k))) (Fin.last (k + 2))
                  (Fin.castSucc (Fin.castSucc (Fin.castSucc i))))
                (definable_imp (definable_kuratowskiPair_mem hΘ
                    (Fin.castSucc (Fin.last (k + 1))) (Fin.last (k + 2))
                    (Fin.castSucc (Fin.castSucc (Fin.castSucc i))))
                  (definable_coe_eq (Fin.castSucc (Fin.castSucc (Fin.last k)))
                    (Fin.castSucc (Fin.last (k + 1)))))))))))))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc, isZFBijection_iff_explicit,
    exists_prop]

namespace IsElementarySubmodel

/-- When `ℵ₀ ≤ Θ` and `X ∈ ℰ ≺ H_ Θ`, the von Neumann cardinal `X.card.ord.toZFSet` belongs to
`ℰ`. -/
theorem ord_card_toZFSet_mem {Θ : Cardinal.{u}} {ℰ X : ZFSet.{u}}
    (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ) (hX : X ∈ ℰ) :
    X.card.ord.toZFSet ∈ ℰ := by
  have hXH := hℰ.subset hX
  refine hℰ.mem_of_definable_unique (definable_and (definable_isOrdinal 0) (definable_and
    (definable_exists (definable_exists (definable_and (definable_coe_eq_const (Fin.last 2) hXH hX)
      (definable_isZFBijection hΘ (Fin.castSucc (Fin.last 1))
        (Fin.castSucc (Fin.castSucc 0)) (Fin.last 2)))))
    (definable_ball_mem 0 (definable_not (definable_exists (definable_exists
      (definable_and (definable_coe_eq_const (Fin.last 3) hXH hX)
        (definable_isZFBijection hΘ (Fin.castSucc (Fin.last 2))
          (Fin.castSucc (Fin.castSucc (Fin.last 1))) (Fin.last 3)))))))))
    (ord_card_toZFSet_mem_hereditarilyLt hXH) fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hord, ⟨_, _, hx, hg⟩, hmin⟩; rw [hx] at hg
    have hcard_eq : (v 0).val.rank.card = X.card := by
      rw [← Ordinal.card_toZFSet, hord.toZFSet_rank_eq]; exact card_eq_of_isZFBijection hg
    rcases eq_or_lt_of_le (hcard_eq ▸ Cardinal.ord_card_le (v 0).val.rank) with heq | hlt
    · rw [← hord.toZFSet_rank_eq, heq]
    · obtain ⟨g', hg'H, hg'⟩ := exists_isZFBijection_mem_hereditarilyLt hΘ hXH
      exact (hmin _ (hord.toZFSet_rank_eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt)
        ⟨⟨g', hg'H⟩, ⟨X, hXH⟩, rfl, hg'⟩).elim
  · intro hα; rw [hα]
    obtain ⟨g, hgH, hg⟩ := exists_isZFBijection_mem_hereditarilyLt hΘ hXH
    refine ⟨isOrdinal_toZFSet _, ⟨⟨g, hgH⟩, ⟨X, hXH⟩, rfl, hg⟩, ?_⟩
    rintro β hβ ⟨_, _, hx, hg'⟩; rw [hx] at hg'
    obtain ⟨γ, hγ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hβ
    exact (Cardinal.lt_ord.mp hγ).ne (Ordinal.card_toZFSet γ ▸ card_eq_of_isZFBijection hg')

/-- When `ℵ₀ ≤ Θ` and `X ∈ ℰ ≺ H_ Θ`, there exists a ZFC bijection `g ∈ ℰ` between
`X.card.ord.toZFSet` and `X`. -/
theorem exists_isZFBijection_mem {Θ : Cardinal.{u}} {ℰ X : ZFSet.{u}}
    (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ) (hX : X ∈ ℰ) :
    ∃ g ∈ ℰ, IsZFBijection X.card.ord.toZFSet X g := by
  have hXH := hℰ.subset hX
  have hordℰ := hℰ.ord_card_toZFSet_mem hΘ hX; have hordH := hℰ.subset hordℰ
  let D : Set (H_ Θ).toSubstructure :=
    {g | ∃ a : (H_ Θ).toSubstructure, ∃ x : (H_ Θ).toSubstructure,
      a.val = X.card.ord.toZFSet ∧ x.val = X ∧ IsZFBijection a.val x.val g.val}
  have hD : (submodelSubstructure (H_ Θ) ℰ : Set (H_ Θ).toSubstructure).Definable₁
      Language.setTheory D := by
    refine definable_of_iff (fun v ↦ ?_) (definable_exists (definable_exists (definable_and
      (definable_coe_eq_const (Fin.castSucc (Fin.last 1)) hordH hordℰ)
      (definable_and (definable_coe_eq_const (Fin.last 2) hXH hX)
        (definable_isZFBijection hΘ (Fin.castSucc (Fin.castSucc 0))
          (Fin.castSucc (Fin.last 1)) (Fin.last 2))))))
    simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc, D]
  obtain ⟨g₀, hg₀H, hg₀⟩ := exists_isZFBijection_mem_hereditarilyLt hΘ hXH
  obtain ⟨g, hgℰ, _, ⟨_, _, ha, hx, hg⟩⟩ := hℰ.exists_mem_of_definable₁ hD
    ⟨⟨g₀, hg₀H⟩, ⟨X.card.ord.toZFSet, hordH⟩, ⟨X, hXH⟩, rfl, rfl, hg₀⟩
  rw [ha, hx] at hg; exact ⟨g, hgℰ, hg⟩

/-- Applying a ZFC bijection `g ∈ ℰ` (`B ∈ ℰ`) to an element `a ∈ A ∩ ℰ` lands in `ℰ`. -/
theorem mem_of_isZFBijection_mem {Θ : Cardinal.{u}} {ℰ A B g a b : ZFSet.{u}}
    (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ)
    (hgℰ : g ∈ ℰ) (hBℰ : B ∈ ℰ) (hg : IsZFBijection A B g)
    (haA : a ∈ A) (haℰ : a ∈ ℰ) (hbB : b ∈ B) (hpair : ZFSet.pair a b ∈ g) : b ∈ ℰ := by
  have hgH := hℰ.subset hgℰ; have hBH := hℰ.subset hBℰ; have haH := hℰ.subset haℰ
  refine hℰ.mem_of_definable_unique (definable_and (definable_mem_const 0 hBH hBℰ)
    (definable_exists (definable_exists
      (definable_and (definable_coe_eq_const (Fin.castSucc (Fin.last 1)) haH haℰ)
        (definable_and (definable_coe_eq_const (Fin.last 2) hgH hgℰ)
          (definable_kuratowskiPair_mem hΘ (Fin.castSucc (Fin.last 1))
            (Fin.castSucc (Fin.castSucc 0)) (Fin.last 2)))))))
    ((isTransitive_hereditarilyLt Θ).mem_trans hbB hBH) fun v ↦ ?_
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨_, _, _, hx, hf, hpw⟩ ↦ (hg.1.2 a haA).unique (hx ▸ hf ▸ hpw) hpair,
    fun hw ↦ ⟨hw ▸ hbB, ⟨a, haH⟩, ⟨g, hgH⟩, rfl, rfl, hw ▸ hpair⟩⟩

/-- **Soukup's Big-Set Theorem**: if `ℵ₀ ≤ Θ`, `ℰ ≺ H_ Θ`, `ℰ.card.ord.toZFSet ⊆ ℰ`, `X ∈ ℰ`,
and `X \ ℰ ≠ ∅`, then `ℰ.card < X.card` and `(X ∩ ℰ).card = ℰ.card`. -/
theorem card_lt_and_card_inter_eq_of_sdiff_ne_empty {Θ : Cardinal.{u}} {ℰ X : ZFSet.{u}}
    (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ)
    (hcard : ℰ.card.ord.toZFSet ⊆ ℰ) (hX : X ∈ ℰ) (hne : X \ ℰ ≠ ∅) :
    ℰ.card < X.card ∧ (X ∩ ℰ).card = ℰ.card := by
  obtain ⟨g, hgℰ, hg⟩ := hℰ.exists_isZFBijection_mem hΘ hX
  let e := hg.toEquiv
  have he_mem : ∀ ξ : X.card.ord.toZFSet, ξ.val ∈ ℰ → (e ξ).val ∈ ℰ := fun ξ hξℰ ↦
    hℰ.mem_of_isZFBijection_mem hΘ hgℰ hX hg ξ.property hξℰ (e ξ).property (hg.pair_toEquiv_mem ξ)
  have hlt : ℰ.card < X.card := by
    by_contra! hle
    have hord_sub : X.card.ord.toZFSet ⊆ ℰ :=
      (Ordinal.toZFSet_subset_toZFSet_iff.mpr (Cardinal.ord_le_ord.mpr hle)).trans hcard
    have hX_sub : X ⊆ ℰ := fun x hx ↦ by
      have heq : (e (e.symm ⟨x, hx⟩)).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      rw [← heq]; exact he_mem (e.symm ⟨x, hx⟩) (hord_sub (e.symm ⟨x, hx⟩).property)
    exact hne ((eq_empty _).mpr fun z hz ↦ (mem_sdiff.mp hz).2 (hX_sub (mem_sdiff.mp hz).1))
  refine ⟨hlt, le_antisymm (card_mono fun _ h ↦ (mem_inter.mp h).2) ?_⟩
  have hord_sub : ℰ.card.ord.toZFSet ⊆ X.card.ord.toZFSet :=
    Ordinal.toZFSet_subset_toZFSet_iff.mpr (Cardinal.ord_le_ord.mpr hlt.le)
  let A : ZFSet.{u} := ℰ.card.ord.toZFSet
  let B : ZFSet.{u} := X ∩ ℰ
  let f : ↥A → ↥B := fun ξ ↦
    ⟨(e ⟨ξ.val, hord_sub ξ.property⟩).val,
      mem_inter.mpr ⟨(e ⟨ξ.val, hord_sub ξ.property⟩).property, he_mem ⟨ξ.val, hord_sub
          ξ.property⟩ (hcard ξ.property)⟩⟩
  have hfinj : Function.Injective f := fun ξ₁ ξ₂ h ↦ by
    have hv : (f ξ₁).val = (f ξ₂).val := congrArg Subtype.val h
    have h2 : (⟨ξ₁.val, hord_sub ξ₁.property⟩ : ↥X.card.ord.toZFSet) =
        ⟨ξ₂.val, hord_sub ξ₂.property⟩ :=
      e.injective (Subtype.ext hv)
    have hval : ξ₁.val = ξ₂.val := congrArg (Subtype.val : ↥X.card.ord.toZFSet → ZFSet.{u}) h2
    exact Subtype.ext hval
  have hmk : #↥A ≤ #↥B := Cardinal.mk_le_of_injective hfinj
  rwa [ZFSet.cardinalMk_coe_sort, ZFSet.cardinalMk_coe_sort, Cardinal.lift_le,
    Ordinal.card_toZFSet, Cardinal.card_ord] at hmk

/-- If `ℵ₀ ≤ Θ`, `ℰ ≺ H_ Θ`, `ℰ.card.ord.toZFSet ⊆ ℰ`, `X ∈ ℰ`, and `X.card ≤ ℰ.card`, then
`X ⊆ ℰ`. -/
theorem subset_of_mem_of_card_le {Θ : Cardinal.{u}} {ℰ X : ZFSet.{u}}
    (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ)
    (hcard : ℰ.card.ord.toZFSet ⊆ ℰ) (hX : X ∈ ℰ) (hle : X.card ≤ ℰ.card) : X ⊆ ℰ := by
  by_contra hsub
  have hne : X \ ℰ ≠ ∅ := fun hemp ↦ hsub fun x hx ↦ by_contra fun hxℰ ↦
    notMem_empty x (hemp ▸ mem_sdiff.mpr ⟨hx, hxℰ⟩)
  exact (hℰ.card_lt_and_card_inter_eq_of_sdiff_ne_empty hΘ hcard hX hne).1.not_ge hle

/-- If `ℵ₀ ≤ Θ`, `ℰ ≺ H_ Θ`, `X ∈ ℰ`, and `X` is countable (`X.card ≤ ℵ₀`), then `X ⊆ ℰ`. -/
theorem subset_of_mem_of_card_le_aleph0 {Θ : Cardinal.{u}} {ℰ X : ZFSet.{u}}
    (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ)
    (hX : X ∈ ℰ) (hctbl : X.card ≤ Cardinal.aleph0) : X ⊆ ℰ := by
  obtain ⟨g, hgℰ, hg⟩ := hℰ.exists_isZFBijection_mem hΘ hX
  let e := hg.toEquiv; intro x hx; let ξ := e.symm ⟨x, hx⟩
  obtain ⟨γ, hγ, hγξ⟩ := Ordinal.mem_toZFSet_iff.mp ξ.property
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp
    (hγ.trans_le (Cardinal.ord_aleph0.{u} ▸ Cardinal.ord_le_ord.mpr hctbl))
  have heq : (e ξ).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  rw [← heq]
  exact hℰ.mem_of_isZFBijection_mem hΘ hgℰ hX hg ξ.property (hγξ ▸ hℰ.nat_toZFSet_mem hΘ n)
      (e ξ).property
    (hg.pair_toEquiv_mem ξ)

end IsElementarySubmodel

end BigSet

/-! ### 5. Maximal pairwise disjoint subfamilies -/

section MaximalPairwiseDisjoint

/-- A ZFC family `𝒴` is pairwise disjoint if any two distinct elements have empty intersection. -/
def IsPairwiseDisjointZFSet (𝒴 : ZFSet.{u}) : Prop :=
  ∀ a ∈ 𝒴, ∀ b ∈ 𝒴, a ≠ b → a ∩ b = ∅

/-- Definitional unfolding of `ZFSet.IsPairwiseDisjointZFSet`. -/
theorem isPairwiseDisjointZFSet_def (𝒴 : ZFSet.{u}) :
    IsPairwiseDisjointZFSet 𝒴 = (∀ a ∈ 𝒴, ∀ b ∈ 𝒴, a ≠ b → a ∩ b = ∅) := rfl

@[simp, grind =]
theorem isPairwiseDisjointZFSet_iff {𝒴 : ZFSet.{u}} :
    IsPairwiseDisjointZFSet 𝒴 ↔ ∀ a ∈ 𝒴, ∀ b ∈ 𝒴, a ≠ b → a ∩ b = ∅ := Iff.rfl

/-- `𝒴` is a maximal pairwise disjoint subfamily of `𝒳`. -/
def IsMaximalPairwiseDisjoint (𝒴 𝒳 : ZFSet.{u}) : Prop :=
  𝒴 ⊆ 𝒳 ∧ IsPairwiseDisjointZFSet 𝒴 ∧
    ∀ Z, 𝒴 ⊆ Z → Z ⊆ 𝒳 → IsPairwiseDisjointZFSet Z → Z = 𝒴

/-- Definitional unfolding of `ZFSet.IsMaximalPairwiseDisjoint`. -/
theorem isMaximalPairwiseDisjoint_def (𝒴 𝒳 : ZFSet.{u}) :
    IsMaximalPairwiseDisjoint 𝒴 𝒳 =
      (𝒴 ⊆ 𝒳 ∧ IsPairwiseDisjointZFSet 𝒴 ∧
        ∀ Z, 𝒴 ⊆ Z → Z ⊆ 𝒳 → IsPairwiseDisjointZFSet Z → Z = 𝒴) := rfl

@[simp, grind =]
theorem isMaximalPairwiseDisjoint_iff {𝒴 𝒳 : ZFSet.{u}} :
    IsMaximalPairwiseDisjoint 𝒴 𝒳 ↔
      𝒴 ⊆ 𝒳 ∧ IsPairwiseDisjointZFSet 𝒴 ∧
        ∀ Z, 𝒴 ⊆ Z → Z ⊆ 𝒳 → IsPairwiseDisjointZFSet Z → Z = 𝒴 := Iff.rfl

/-- Every ZFC family `𝒳` contains a maximal pairwise disjoint subfamily (by Zorn's lemma). -/
theorem exists_isMaximalPairwiseDisjoint (𝒳 : ZFSet.{u}) :
    ∃ 𝒴 : ZFSet.{u}, IsMaximalPairwiseDisjoint 𝒴 𝒳 := by
  let S : Set (Set ZFSet.{u}) :=
    {s | s ⊆ (𝒳 : Set ZFSet.{u}) ∧ ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a ∩ b = ∅}
  obtain ⟨m, hm⟩ := zorn_subset S fun c hcS hc ↦
    ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs ↦ (hcS hs).1,
      fun a ⟨s₁, hs₁, ha₁⟩ b ⟨s₂, hs₂, hb₂⟩ hab ↦ (hc.total hs₁ hs₂).elim
        (fun h12 ↦ (hcS hs₂).2 a (h12 ha₁) b hb₂ hab)
        (fun h21 ↦ (hcS hs₁).2 a ha₁ b (h21 hb₂) hab)⟩,
      fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
  let 𝒴 : ZFSet.{u} := 𝒳.sep (· ∈ m)
  have hmem_𝒴 : ∀ z, z ∈ 𝒴 ↔ z ∈ m := fun z ↦
    ⟨fun h ↦ (mem_sep.mp h).2, fun h ↦ mem_sep.mpr ⟨hm.prop.1 h, h⟩⟩
  refine ⟨𝒴, sep_subset,
    fun a ha b hb hab ↦ hm.prop.2 a ((hmem_𝒴 a).mp ha) b ((hmem_𝒴 b).mp hb) hab,
    fun Z h𝒴Z hZ𝒳 hZdisj ↦ ?_⟩
  have heq : m = (Z : Set ZFSet.{u}) :=
    hm.eq_of_subset ⟨hZ𝒳, fun a ha b hb hab ↦ hZdisj a ha b hb hab⟩
      fun a ha ↦ h𝒴Z ((hmem_𝒴 a).mpr ha)
  exact ZFSet.ext fun z ↦ by rw [hmem_𝒴, heq]; rfl

private lemma definable_isPairwiseDisjoint {Θ : Cardinal.{u}} {A : Set (H_ Θ).toSubstructure}
    {k : ℕ} (i : Fin k) :
    A.Definable Language.setTheory
      {v : Fin k → (H_ Θ).toSubstructure | IsPairwiseDisjointZFSet (v i).val} := by
  refine definable_of_iff (fun v ↦ ?_) (definable_ball_mem i (definable_ball_mem (Fin.castSucc i)
    (definable_imp (definable_not (definable_coe_eq (Fin.castSucc (Fin.last k)) (Fin.last (k + 1))))
      (definable_disjoint (Fin.castSucc (Fin.last k)) (Fin.last (k + 1))))))
  simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc, isPairwiseDisjointZFSet_def]

namespace IsElementarySubmodel

/-- When `𝒳 ∈ ℰ ≺ H_ Θ`, there exists a maximal pairwise disjoint subfamily `𝒴 ∈ ℰ` of `𝒳`. -/
theorem exists_isMaximalPairwiseDisjoint_mem {Θ : Cardinal.{u}} {ℰ 𝒳 : ZFSet.{u}}
    (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (h𝒳 : 𝒳 ∈ ℰ) :
    ∃ 𝒴 ∈ ℰ, IsMaximalPairwiseDisjoint 𝒴 𝒳 := by
  have h𝒳H := hℰ.subset h𝒳
  let D : Set (H_ Θ).toSubstructure :=
    {𝒴 | ∃ x : (H_ Θ).toSubstructure, x.val = 𝒳 ∧ 𝒴.val ⊆ x.val ∧ IsPairwiseDisjointZFSet 𝒴.val ∧
      ∀ Z : (H_ Θ).toSubstructure, 𝒴.val ⊆ Z.val → Z.val ⊆ x.val →
          IsPairwiseDisjointZFSet Z.val → Z.val = 𝒴.val}
  have hD : (submodelSubstructure (H_ Θ) ℰ : Set (H_ Θ).toSubstructure).Definable₁
      Language.setTheory D := by
    refine definable_of_iff (fun v ↦ ?_) (definable_exists
      (definable_and (definable_coe_eq_const (Fin.last 1) h𝒳H h𝒳)
        (definable_and (definable_subset (Fin.castSucc 0) (Fin.last 1))
          (definable_and (definable_isPairwiseDisjoint (Fin.castSucc 0))
            (definable_forall (definable_imp
              (definable_subset (Fin.castSucc (Fin.castSucc 0)) (Fin.last 2))
              (definable_imp (definable_subset (Fin.last 2) (Fin.castSucc (Fin.last 1)))
                (definable_imp (definable_isPairwiseDisjoint (Fin.last 2))
                  (definable_coe_eq (Fin.last 2) (Fin.castSucc (Fin.castSucc 0)))))))))))
    simp only [Set.mem_ofPred_eq, Fin.snoc_last, Fin.snoc_castSucc, D]
  obtain ⟨𝒴₀, h𝒴₀⟩ := exists_isMaximalPairwiseDisjoint 𝒳
  obtain ⟨𝒴, h𝒴ℰ, _, ⟨_, hx, hsub, hdisj, hmax⟩⟩ := hℰ.exists_mem_of_definable₁ hD
    ⟨⟨𝒴₀, mem_hereditarilyLt_of_subset h𝒴₀.1 h𝒳H⟩, ⟨𝒳, h𝒳H⟩, rfl, h𝒴₀.1, h𝒴₀.2.1,
      fun Z h1 h2 h3 ↦ h𝒴₀.2.2 Z.val h1 h2 h3⟩
  rw [hx] at hsub hmax
  exact ⟨𝒴, h𝒴ℰ, hsub, hdisj, fun Z h1 h2 h3 ↦
    hmax ⟨Z, mem_hereditarilyLt_of_subset h2 h𝒳H⟩ h1 h2 h3⟩

/-- **Soukup's Maximal Pairwise Disjoint Theorem**: if `ℵ₀ ≤ Θ`, `ℰ ≺ H_ Θ`,
`ℰ.card.ord.toZFSet ⊆ ℰ`, `𝒳` consists of countable sets, and there is a nonempty `X ∈ 𝒳`
disjoint from `ℰ`, then every maximal pairwise disjoint `𝒴 ∈ ℰ` in `𝒳` satisfies
`ℰ.card < 𝒴.card` and `(𝒴 ∩ ℰ).card = ℰ.card`. -/
theorem card_lt_and_card_inter_eq_of_isMaximalPairwiseDisjoint {Θ : Cardinal.{u}}
    {ℰ 𝒳 𝒴 : ZFSet.{u}} (hℰ : IsElementarySubmodel ℰ (H_ Θ)) (hΘ : Cardinal.aleph0 ≤ Θ)
    (hcard : ℰ.card.ord.toZFSet ⊆ ℰ) (hctbl : ∀ X ∈ 𝒳, X.card ≤ Cardinal.aleph0)
    (hdisj : ∃ X ∈ 𝒳, X ≠ ∅ ∧ X ∩ ℰ = ∅)
    (h𝒴ℰ : 𝒴 ∈ ℰ) (hmax : IsMaximalPairwiseDisjoint 𝒴 𝒳) :
    ℰ.card < 𝒴.card ∧ (𝒴 ∩ ℰ).card = ℰ.card := by
  refine hℰ.card_lt_and_card_inter_eq_of_sdiff_ne_empty hΘ hcard h𝒴ℰ fun hemp ↦ ?_
  have h𝒴_sub : 𝒴 ⊆ ℰ := fun Y hY ↦ by_contra fun hYℰ ↦
    notMem_empty Y (hemp ▸ mem_sdiff.mpr ⟨hY, hYℰ⟩)
  obtain ⟨X, hX𝒳, hXne, hXdisj⟩ := hdisj
  have hX_notMem : X ∉ 𝒴 := fun hX𝒴 ↦ hXne <| (eq_empty _).mpr fun z hzX ↦
    notMem_empty z (hXdisj ▸ mem_inter.mpr
      ⟨hzX, hℰ.subset_of_mem_of_card_le_aleph0 hΘ (h𝒴_sub hX𝒴) (hctbl X hX𝒳) hzX⟩)
  have hXY_disj : ∀ Y ∈ 𝒴, Y ∩ X = ∅ := fun Y hY ↦ (eq_empty _).mpr fun z hz ↦
    notMem_empty z (hXdisj ▸ mem_inter.mpr ⟨(mem_inter.mp hz).2,
      hℰ.subset_of_mem_of_card_le_aleph0 hΘ (h𝒴_sub hY) (hctbl Y (hmax.1 hY)) (mem_inter.mp hz).1⟩)
  have hins_disj : IsPairwiseDisjointZFSet (insert X 𝒴) := fun a ha b hb hab ↦ by
    rcases mem_insert_iff.mp ha with rfl | ha𝒴 <;> rcases mem_insert_iff.mp hb with rfl | hb𝒴
    · exact (hab rfl).elim
    · exact (eq_empty _).mpr fun z hz ↦
        notMem_empty z (hXY_disj b hb𝒴 ▸ mem_inter.mpr ⟨(mem_inter.mp hz).2, (mem_inter.mp hz).1⟩)
    · exact hXY_disj a ha𝒴
    · exact hmax.2.1 a ha𝒴 b hb𝒴 hab
  have hins_sub : insert X 𝒴 ⊆ 𝒳 := fun z hz ↦ (mem_insert_iff.mp hz).elim (· ▸ hX𝒳) (hmax.1 ·)
  exact hX_notMem (hmax.2.2 (insert X 𝒴) (fun _ h ↦ mem_insert_of_mem X h) hins_sub hins_disj ▸
    mem_insert X 𝒴)

end IsElementarySubmodel

end MaximalPairwiseDisjoint

end ZFSet
