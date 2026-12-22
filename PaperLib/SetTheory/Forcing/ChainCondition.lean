module

public import PaperLib.SetTheory.Forcing.BooleanCompletion
public import PaperLib.SetTheory.Forcing.Closure

import PaperLib.SetTheory.Forcing.InfiniteSunflower

/-!
# Chain Conditions, Knaster Posets, Finite-Support Products, and Cardinal Preservation

This module develops forcing chain conditions, the countable chain condition (`ccc`), the Knaster
property (Property K), permanence under products and finite-support products, invariance under
separative quotients and regular open Boolean completions, and ground-value approximation and
regular-cardinal preservation on preorders `(P, ≤)` in which `q ≤ p` signifies that `q` is a
stronger condition extending `p`:

1. **Chain conditions, `ccc`, and the Knaster property**:
   `Forcing.HasChainCondition P κ` (`#A < κ` for every forcing antichain `A ⊆ P`),
   `Forcing.HasCCC P` (`A.Countable` for every forcing antichain `A ⊆ P`), equivalence
   `Forcing.hasChainCondition_aleph_one_iff_hasCCC` at `ℵ₁`, `Forcing.IsKnaster P` (every
   uncountable `S ⊆ P` contains an uncountable pairwise compatible `T ⊆ S`), equivalence between
   `T.Pairwise Compat` and `∀ p ∈ T, ∀ q ∈ T, Compat p q` (`Forcing.pairwise_compat_iff_forall`),
   and automatic `IsKnaster` / `HasCCC` instances for countable preorders.
2. **Knaster permanence, finite-support products, and Boolean completion invariance**:
   `Forcing.IsKnaster.hasCCC`, binary product permanence `Forcing.hasCCC_prod_of_isKnaster_left`,
   `Forcing.hasCCC_prod_of_isKnaster_right`, and `Forcing.instIsKnasterProd` via the uncountable
   fiber-or-section dichotomy, Shanin root-agreement permanence for arbitrary finite-support
   products of countable preorders with greatest elements (`Forcing.instIsKnasterFinSupportProd`,
   `Forcing.instHasCCCFinSupportProd`), and dense compatibility-reflecting invariance across
   `Forcing.NonzeroRegularOpen P` and `Forcing.SeparativeQuotient P`
   (`Forcing.hasChainCondition_nonzeroRegularOpen_iff`, `Forcing.hasCCC_nonzeroRegularOpen_iff`,
   `Forcing.isKnaster_nonzeroRegularOpen_iff`).
3. **Ground-value bounding and preservation of regular cardinals**:
   the candidate ground-value set `Forcing.candidateValues R x = {y | ∃ p, R p x y}` of a
   single-valued forcing relation `R`, universe-polymorphic and same-universe `< κ` cardinality
   bounds (`Forcing.lift_card_candidateValues_lt`, `Forcing.card_candidateValues_lt`), regular
   union bounding `#(⋃ x, candidateValues R x) < κ` and non-surjectivity onto sets of cardinality
   `≥ κ` (`Forcing.card_iUnion_candidateValues_lt`, `Forcing.nonempty_compl_iUnion_candidateValues`,
   `Forcing.exists_forall_not_rel_of_hasChainCondition`), and vanishing of Boolean surjectivity
   truth values `(⨅ y : Y, ⨆ x : X, u x y) = ⊥` in complete Boolean algebras whose nonzero poset
   satisfies `κ`-cc (`Forcing.iInf_iSup_eq_bot_of_hasChainCondition`).
4. **Concrete `[Nontrivial]` positive and negative witnesses**:
   countability, `IsKnaster`, `HasCCC`, and failure of `ℵ₀`-cc on `Forcing.BinaryTreeCond`;
   uncountability, splitting, `IsKnaster`, and `HasCCC` on the finite-support product
   `FinSupportProd (fun _ : Set ℕ ↦ BinaryTreeCond)`; and failure of `HasCCC`, `ℵ₁`-cc, and
   `IsKnaster` on the nontrivial nonzero power-set poset `{s : Set (Set ℕ) // s ≠ ⊥}`.

## Main declarations

- `Forcing.HasChainCondition`, `Forcing.HasCCC`, `Forcing.IsKnaster`: the `κ`-chain condition,
  countable chain condition, and Knaster property on forcing preorders.
- `Forcing.hasChainCondition_aleph_one_iff_hasCCC`, `Forcing.pairwise_compat_iff_forall`,
  `Forcing.isKnaster_iff_forall`: `ℵ₁` characterization of `HasCCC` and all-pairs formulation of
  `IsKnaster`.
- `Forcing.instHasCCCOfCountable`, `Forcing.instIsKnasterOfCountable`, `Forcing.IsKnaster.hasCCC`,
  `Forcing.instHasCCCOfIsKnaster`: countable and Knaster implication hierarchy.
- `Forcing.hasCCC_prod_of_isKnaster_left`, `Forcing.hasCCC_prod_of_isKnaster_right`,
  `Forcing.instIsKnasterProd`: binary product permanence of `HasCCC` and `IsKnaster`.
- `Forcing.instIsKnasterFinSupportProd`, `Forcing.instHasCCCFinSupportProd`: Knaster property and
  `ccc` for finite-support products of countable preorders with `⊤`.
- `Forcing.hasChainCondition_nonzeroRegularOpen_iff`, `Forcing.hasCCC_nonzeroRegularOpen_iff`,
  `Forcing.isKnaster_nonzeroRegularOpen_iff`, `Forcing.hasChainCondition_separativeQuotient_iff`,
  `Forcing.hasCCC_separativeQuotient_iff`, `Forcing.isKnaster_separativeQuotient_iff`: invariance
  of chain conditions and the Knaster property under Boolean completions and separative quotients.
- `Forcing.candidateValues`, `Forcing.lift_card_candidateValues_lt`,
  `Forcing.card_candidateValues_lt`, `Forcing.card_iUnion_candidateValues_lt`,
  `Forcing.nonempty_compl_iUnion_candidateValues`,
  `Forcing.exists_forall_not_rel_of_hasChainCondition`,
  `Forcing.iInf_iSup_eq_bot_of_hasChainCondition`, `Forcing.iInf_iSup_eq_bot_of_disjoint`:
  ground-value approximation and regular-cardinal non-collapse under `κ`-cc.
- `Forcing.instCountableBinaryTreeCond`, `Forcing.not_hasChainCondition_aleph0_binaryTreeCond`,
  `Forcing.isSplitting_finSupportProd_of_isSplitting`,
  `Forcing.not_countable_finSupportProd_set_nat_binaryTreeCond`,
  `Forcing.nontrivial_uncountable_isKnaster_finSupportProd`,
  `Forcing.not_hasCCC_nonzeroPowerset_set_nat`, `Forcing.not_isKnaster_nonzeroPowerset_set_nat`,
  `Forcing.nontrivial_not_hasCCC_nonzeroPowerset_set_nat`: nontrivial positive and negative
  witnesses.

## References

* Juan M. Santiago, Matteo Viale, *Boolean valued semantics for infinitary logics*,
  arXiv:2112.09416 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Cardinal

universe u v w

namespace Forcing

/-! ### Chain conditions, countable chain condition, and the Knaster property -/

section Defs

/-- A forcing preorder `P` satisfies the `κ`-chain condition (`κ`-cc) if every forcing antichain
`A ⊆ P` has cardinality `#A < κ`. -/
class HasChainCondition (P : Type u) [Preorder P] (κ : Cardinal.{u}) : Prop where
  /-- Every forcing antichain `A ⊆ P` has cardinality strictly less than `κ`. -/
  card_lt_of_isAntichain : ∀ ⦃A : Set P⦄, IsAntichain Compat A → #A < κ

@[grind =]
theorem hasChainCondition_iff {P : Type u} [Preorder P] {κ : Cardinal.{u}} :
    HasChainCondition P κ ↔ ∀ ⦃A : Set P⦄, IsAntichain Compat A → #A < κ :=
  ⟨fun h ↦ h.card_lt_of_isAntichain, fun h ↦ ⟨h⟩⟩

theorem hasChainCondition_def (P : Type u) [Preorder P] (κ : Cardinal.{u}) :
    HasChainCondition P κ = ∀ ⦃A : Set P⦄, IsAntichain Compat A → #A < κ :=
  propext hasChainCondition_iff

/-- In a forcing preorder satisfying the `κ`-chain condition, every forcing antichain `A ⊆ P`
satisfies `#A < κ`. -/
theorem HasChainCondition.card_lt {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    [h : HasChainCondition P κ] {A : Set P} (hA : IsAntichain Compat A) : #A < κ :=
  h.card_lt_of_isAntichain hA

/-- Monotonicity of chain conditions in the cardinal bound: if `P` satisfies the `κ`-chain
condition and `κ ≤ μ`, then `P` satisfies the `μ`-chain condition. -/
theorem HasChainCondition.mono {P : Type u} [Preorder P] {κ μ : Cardinal.{u}}
    (h : HasChainCondition P κ) (hκμ : κ ≤ μ) : HasChainCondition P μ where
  card_lt_of_isAntichain _ hA := (h.card_lt_of_isAntichain hA).trans_le hκμ

/-- A forcing preorder `P` satisfies the countable chain condition (`ccc`) if every forcing
antichain `A ⊆ P` is countable. -/
class HasCCC (P : Type*) [Preorder P] : Prop where
  /-- Every forcing antichain `A ⊆ P` is countable. -/
  countable_of_isAntichain : ∀ ⦃A : Set P⦄, IsAntichain Compat A → A.Countable

@[grind =]
theorem hasCCC_iff {P : Type*} [Preorder P] :
    HasCCC P ↔ ∀ ⦃A : Set P⦄, IsAntichain Compat A → A.Countable :=
  ⟨fun h ↦ h.countable_of_isAntichain, fun h ↦ ⟨h⟩⟩

theorem hasCCC_def (P : Type*) [Preorder P] :
    HasCCC P = ∀ ⦃A : Set P⦄, IsAntichain Compat A → A.Countable :=
  propext hasCCC_iff

/-- In a forcing preorder satisfying `HasCCC`, every forcing antichain `A ⊆ P` is countable. -/
theorem HasCCC.countable {P : Type*} [Preorder P] [h : HasCCC P] {A : Set P}
    (hA : IsAntichain Compat A) : A.Countable :=
  h.countable_of_isAntichain hA

/-- A forcing preorder `P` satisfies the `ℵ₁`-chain condition if and only if `P` satisfies the
countable chain condition (`HasCCC`). -/
theorem hasChainCondition_aleph_one_iff_hasCCC {P : Type u} [Preorder P] :
    HasChainCondition P (Cardinal.aleph 1) ↔ HasCCC P := by
  rw [hasChainCondition_iff, hasCCC_iff]
  refine forall₂_congr fun A _ ↦ ?_
  exact Cardinal.lt_aleph_one_iff.trans Cardinal.le_aleph0_iff_set_countable

/-- Every `ccc` forcing preorder satisfies the `ℵ₁`-chain condition. -/
theorem HasCCC.hasChainCondition_aleph_one {P : Type u} [Preorder P] (h : HasCCC P) :
    HasChainCondition P (Cardinal.aleph 1) :=
  hasChainCondition_aleph_one_iff_hasCCC.mpr h

/-- Typeclass instance deriving `HasChainCondition P (Cardinal.aleph 1)` from `[HasCCC P]`. -/
instance instHasChainConditionAlephOneOfHasCCC {P : Type u} [Preorder P] [h : HasCCC P] :
    HasChainCondition P (Cardinal.aleph 1) :=
  h.hasChainCondition_aleph_one

/-- Any forcing preorder satisfying the `κ`-chain condition for `κ ≤ ℵ₁` satisfies `HasCCC`. -/
theorem HasChainCondition.hasCCC_of_le_aleph_one {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    (h : HasChainCondition P κ) (hκ : κ ≤ Cardinal.aleph 1) : HasCCC P :=
  hasChainCondition_aleph_one_iff_hasCCC.mp (h.mono hκ)

/-- Any forcing preorder satisfying the `ℵ₁`-chain condition satisfies `HasCCC`. -/
theorem HasChainCondition.hasCCC {P : Type u} [Preorder P]
    (h : HasChainCondition P (Cardinal.aleph 1)) : HasCCC P :=
  hasChainCondition_aleph_one_iff_hasCCC.mp h

/-- A forcing preorder `P` satisfies the Knaster property (Property K) if every uncountable subset
`S ⊆ P` contains an uncountable subset `T ⊆ S` whose elements are pairwise compatible in `P`. -/
class IsKnaster (P : Type*) [Preorder P] : Prop where
  /-- Every uncountable `S ⊆ P` contains an uncountable pairwise compatible `T ⊆ S`. -/
  exists_uncountable_pairwise_compat :
    ∀ ⦃S : Set P⦄, ¬ S.Countable → ∃ T ⊆ S, ¬ T.Countable ∧ T.Pairwise Compat

@[grind =]
theorem isKnaster_iff {P : Type*} [Preorder P] :
    IsKnaster P ↔ ∀ ⦃S : Set P⦄, ¬ S.Countable → ∃ T ⊆ S, ¬ T.Countable ∧ T.Pairwise Compat :=
  ⟨fun h ↦ h.exists_uncountable_pairwise_compat, fun h ↦ ⟨h⟩⟩

theorem isKnaster_def (P : Type*) [Preorder P] :
    IsKnaster P = ∀ ⦃S : Set P⦄, ¬ S.Countable → ∃ T ⊆ S, ¬ T.Countable ∧ T.Pairwise Compat :=
  propext isKnaster_iff

/-- Because `Forcing.Compat` is reflexive, `T.Pairwise Compat` is equivalent to compatibility of
all pairs `p, q ∈ T` (including `p = q`). -/
theorem pairwise_compat_iff_forall {P : Type*} [Preorder P] {T : Set P} :
    T.Pairwise Compat ↔ ∀ p ∈ T, ∀ q ∈ T, Compat p q :=
  ⟨fun h p hp q hq ↦ by
      obtain rfl | hne := eq_or_ne p q
      · exact Compat.refl p
      · exact h hp hq hne,
    fun h p hp q hq _ ↦ h p hp q hq⟩

/-- All-pairs characterization of `Forcing.IsKnaster`: every uncountable `S ⊆ P` contains an
uncountable `T ⊆ S` such that `Compat p q` holds for all `p, q ∈ T`. -/
theorem isKnaster_iff_forall {P : Type*} [Preorder P] :
    IsKnaster P ↔
      ∀ ⦃S : Set P⦄, ¬ S.Countable → ∃ T ⊆ S, ¬ T.Countable ∧ ∀ p ∈ T, ∀ q ∈ T, Compat p q := by
  rw [isKnaster_iff]
  refine forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ pairwise_compat_iff_forall

/-- Every countable forcing preorder vacuously satisfies the Knaster property. -/
instance instIsKnasterOfCountable (P : Type*) [Preorder P] [Countable P] : IsKnaster P where
  exists_uncountable_pairwise_compat S hS := False.elim (hS (Set.to_countable S))

/-- Every countable forcing preorder satisfies the countable chain condition (`HasCCC`). -/
instance instHasCCCOfCountable (P : Type*) [Preorder P] [Countable P] : HasCCC P where
  countable_of_isAntichain A _ := Set.to_countable A

end Defs

/-! ### Knaster permanence and finite-support products -/

section KnasterAndProducts

/-- Every forcing preorder satisfying the Knaster property satisfies the countable chain condition
(`HasCCC`). -/
theorem IsKnaster.hasCCC {P : Type*} [Preorder P] (h : IsKnaster P) : HasCCC P where
  countable_of_isAntichain A hA := by
    by_contra hnc
    obtain ⟨T, hTA, hT_uncount, hT_compat⟩ := h.exists_uncountable_pairwise_compat hnc
    have hnot_eq : ¬ ∀ x ∈ T, ∀ y ∈ T, x = y := fun hall ↦
      hT_uncount (Set.Subsingleton.countable fun _ hx _ hy ↦ hall _ hx _ hy)
    push Not at hnot_eq
    obtain ⟨x, hx, y, hy, hxy⟩ := hnot_eq
    exact isAntichain_compat_iff.mp hA (hTA hx) (hTA hy) hxy (hT_compat hx hy hxy)

/-- Typeclass instance deriving `HasCCC P` from `[IsKnaster P]`. -/
instance instHasCCCOfIsKnaster {P : Type*} [Preorder P] [h : IsKnaster P] : HasCCC P :=
  h.hasCCC

/-- Fiber-or-section Knaster extraction on a first coordinate: if `P` is Knaster and
`S ⊆ P × Q` is uncountable, there exists an uncountable subset `S' ⊆ S` whose first coordinates
are all pairwise compatible in `P`. -/
private lemma exists_uncountable_compat_fst {P : Type*} [Preorder P] [IsKnaster P] {Q : Type*}
    {S : Set (P × Q)} (hS : ¬ S.Countable) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∀ z₁ ∈ S', ∀ z₂ ∈ S', Compat z₁.1 z₂.1 := by
  by_cases hfib : ∀ p ∈ Prod.fst '' S, (S ∩ Prod.fst ⁻¹' {p}).Countable
  · obtain ⟨S₁, hS₁_sub, hS₁_uncount, hS₁_inj⟩ :=
      Set.exists_uncountable_injOn_of_countable_fibers hS hfib
    have himg : ¬ (Prod.fst '' S₁).Countable := fun hcnt ↦
      hS₁_uncount (Set.countable_of_injective_of_countable_image hS₁_inj hcnt)
    obtain ⟨T₀, hT₀_sub, hT₀_uncount, hT₀_compat⟩ :=
      (isKnaster_iff_forall.mp ‹IsKnaster P›) himg
    let S' : Set (P × Q) := {z ∈ S₁ | z.1 ∈ T₀}
    have hcov : T₀ ⊆ Prod.fst '' S' := by
      intro p hp
      obtain ⟨z, hzS₁, rfl⟩ := hT₀_sub hp
      exact ⟨z, ⟨hzS₁, hp⟩, rfl⟩
    have hS'_uncount : ¬ S'.Countable := fun hcnt ↦
      hT₀_uncount ((hcnt.image Prod.fst).mono hcov)
    exact ⟨S', fun _ hz ↦ hS₁_sub hz.1, hS'_uncount,
      fun _ hz₁ _ hz₂ ↦ hT₀_compat _ hz₁.2 _ hz₂.2⟩
  · push Not at hfib
    obtain ⟨p₀, -, hp₀_uncount⟩ := hfib
    refine ⟨S ∩ Prod.fst ⁻¹' {p₀}, Set.inter_subset_left, hp₀_uncount, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    have heq : z₁.1 = z₂.1 := hz₁.2.trans hz₂.2.symm
    exact heq ▸ Compat.refl z₁.1

/-- Symmetric fiber-or-section Knaster extraction on the second coordinate of `P × Q`. -/
private lemma exists_uncountable_compat_snd {P : Type*} {Q : Type*} [Preorder Q] [IsKnaster Q]
    {S : Set (P × Q)} (hS : ¬ S.Countable) :
    ∃ S' ⊆ S, ¬ S'.Countable ∧ ∀ z₁ ∈ S', ∀ z₂ ∈ S', Compat z₁.2 z₂.2 := by
  have hswap_uncount : ¬ (Prod.swap '' S).Countable := fun hcnt ↦
    hS (Set.countable_of_injective_of_countable_image Prod.swap_injective.injOn hcnt)
  obtain ⟨U, hU_sub, hU_uncount, hU_compat⟩ := exists_uncountable_compat_fst hswap_uncount
  let S' : Set (P × Q) := Prod.swap '' U
  have hS'_sub : S' ⊆ S := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hU_sub hw
    exact hz
  have hS'_uncount : ¬ S'.Countable := fun hcnt ↦
    hU_uncount (Set.countable_of_injective_of_countable_image Prod.swap_injective.injOn hcnt)
  refine ⟨S', hS'_sub, hS'_uncount, ?_⟩
  rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
  exact hU_compat w₁ hw₁ w₂ hw₂

/-- If `P` satisfies the Knaster property and `Q` satisfies the countable chain condition, then
the product forcing preorder `P × Q` satisfies the countable chain condition (`HasCCC`). -/
theorem hasCCC_prod_of_isKnaster_left {P : Type*} [Preorder P] {Q : Type*} [Preorder Q]
    [IsKnaster P] [HasCCC Q] : HasCCC (P × Q) where
  countable_of_isAntichain A hA := by
    by_contra hnc
    obtain ⟨S', hS'_sub, hS'_uncount, hS'_fst⟩ := exists_uncountable_compat_fst hnc
    have hincompat_snd : ∀ z₁ ∈ S', ∀ z₂ ∈ S', z₁ ≠ z₂ → ¬ Compat z₁.2 z₂.2 := by
      intro z₁ hz₁ z₂ hz₂ hne hq
      exact isAntichain_compat_iff.mp hA (hS'_sub hz₁) (hS'_sub hz₂) hne
        (compat_prod_iff.mpr ⟨hS'_fst z₁ hz₁ z₂ hz₂, hq⟩)
    have hinj : S'.InjOn Prod.snd := by
      intro z₁ hz₁ z₂ hz₂ heq
      by_contra hne
      exact hincompat_snd z₁ hz₁ z₂ hz₂ hne (heq ▸ Compat.refl z₁.2)
    have hanti_snd : IsAntichain Compat (Prod.snd '' S') := by
      rw [isAntichain_compat_iff]
      rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hne
      exact hincompat_snd z₁ hz₁ z₂ hz₂ (fun h ↦ hne (congrArg Prod.snd h))
    have himg_uncount : ¬ (Prod.snd '' S').Countable := fun hcnt ↦
      hS'_uncount (Set.countable_of_injective_of_countable_image hinj hcnt)
    exact himg_uncount (HasCCC.countable hanti_snd)

/-- If `P` satisfies the countable chain condition and `Q` satisfies the Knaster property, then
the product forcing preorder `P × Q` satisfies the countable chain condition (`HasCCC`). -/
theorem hasCCC_prod_of_isKnaster_right {P : Type*} [Preorder P] {Q : Type*} [Preorder Q]
    [HasCCC P] [IsKnaster Q] : HasCCC (P × Q) where
  countable_of_isAntichain A hA := by
    have hQP : HasCCC (Q × P) := hasCCC_prod_of_isKnaster_left
    have hanti : IsAntichain Compat (Prod.swap '' A) :=
      hA.image Prod.swap fun {_ _} h ↦
        compat_prod_iff.mpr ⟨(compat_prod_iff.mp h).2, (compat_prod_iff.mp h).1⟩
    exact Set.countable_of_injective_of_countable_image Prod.swap_injective.injOn
      (@HasCCC.countable (Q × P) _ hQP _ hanti)

/-- Binary product of Knaster forcing preorders satisfies the Knaster property. -/
instance instIsKnasterProd {P : Type*} [Preorder P] {Q : Type*} [Preorder Q]
    [IsKnaster P] [IsKnaster Q] : IsKnaster (P × Q) :=
  isKnaster_iff_forall.mpr fun _ hS ↦ by
    obtain ⟨S', hS'_sub, hS'_uncount, hS'_fst⟩ := exists_uncountable_compat_fst hS
    obtain ⟨T, hTS', hT_uncount, hT_snd⟩ := exists_uncountable_compat_snd hS'_uncount
    exact ⟨T, hTS'.trans hS'_sub, hT_uncount, fun z₁ hz₁ z₂ hz₂ ↦
      compat_prod_iff.mpr ⟨hS'_fst z₁ (hTS' hz₁) z₂ (hTS' hz₂), hT_snd z₁ hz₁ z₂ hz₂⟩⟩

/-- **Finite-Support Product Knaster Theorem**: for any index type `I` (of arbitrary cardinality)
and any family `P : I → Type v` of countable preorders with greatest elements `⊤`, the
finite-support product `FinSupportProd P` satisfies the Knaster property. -/
instance instIsKnasterFinSupportProd {I : Type u} {P : I → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] [∀ i, Countable (P i)] :
    IsKnaster (FinSupportProd P) where
  exists_uncountable_pairwise_compat S hS := by
    have hfin : ∀ p ∈ S, (support (p : ∀ i, P i)).Finite :=
      fun p _ ↦ Cardinal.mk_set_lt_aleph0_iff.mp p.card_support_coe_lt
    have hext : ∀ ⦃p⦄, p ∈ S → ∀ ⦃q⦄, q ∈ S →
        (support (p : ∀ i, P i) = support (q : ∀ i, P i) ∧
          ∀ i ∈ support (p : ∀ i, P i), p i = q i) → p = q := by
      intro p _ q _ ⟨hsupp, hval⟩
      refine BoundedSupportProd.ext fun i ↦ ?_
      by_cases hi : i ∈ support (p : ∀ j, P j)
      · exact hval i hi
      · have hp : p i = ⊤ := notMem_support_iff.mp hi
        have hq : q i = ⊤ := notMem_support_iff.mp (hsupp ▸ hi)
        exact hp.trans hq.symm
    obtain ⟨r, -, T, hTS, hT_uncount, hT_sun⟩ :=
      exists_uncountable_sunflower_agree_on_core_of_ext hS hfin
        (fun p : FinSupportProd P ↦ (p : ∀ i, P i)) hext
    refine ⟨T, hTS, hT_uncount, fun p hp q hq hpq ↦ compat_finSupportProd_iff.mpr fun i ↦ ?_⟩
    obtain ⟨hcap, hagree⟩ := hT_sun hp hq hpq
    by_cases hir : i ∈ r
    · exact hagree i hir ▸ Compat.refl (p i)
    · by_cases hip : i ∈ support (p : ∀ j, P j)
      · have hiq : i ∉ support (q : ∀ j, P j) := fun hq_mem ↦ hir (hcap ▸ ⟨hip, hq_mem⟩)
        have hq_top : q i = ⊤ := notMem_support_iff.mp hiq
        exact compat_of_le_right (hq_top ▸ le_top)
      · have hp_top : p i = ⊤ := notMem_support_iff.mp hip
        exact compat_of_le_left (hp_top ▸ le_top)

/-- For any family `P : I → Type v` of countable preorders with greatest elements `⊤`, the
finite-support product `FinSupportProd P` satisfies the countable chain condition (`HasCCC`). -/
instance instHasCCCFinSupportProd {I : Type u} {P : I → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] [∀ i, Countable (P i)] :
    HasCCC (FinSupportProd P) :=
  inferInstance

end KnasterAndProducts

/-! ### Dense compatibility-reflecting maps and Boolean completion invariance -/

section BooleanCompletionInvariance

/-- If `e : P → Q` preserves and reflects `Forcing.Compat` and has downward-dense range in `Q`,
then `Q` satisfies the `κ`-chain condition if and only if `P` satisfies the `κ`-chain condition. -/
theorem hasChainCondition_iff_of_compat_iff_of_dense {P Q : Type u} [Preorder P] [Preorder Q]
    {κ : Cardinal.{u}} (e : P → Q) (hcompat : ∀ {p₁ p₂ : P}, Compat (e p₁) (e p₂) ↔ Compat p₁ p₂)
    (hdense : ∀ q : Q, ∃ p : P, e p ≤ q) :
    HasChainCondition Q κ ↔ HasChainCondition P κ := by
  refine ⟨fun hQ ↦ ⟨fun A hA ↦ ?_⟩, fun hP ↦ ⟨fun U hU ↦ ?_⟩⟩
  · have hinj : A.InjOn e := by
      intro a₁ ha₁ a₂ ha₂ heq
      by_contra hne
      exact isAntichain_compat_iff.mp hA ha₁ ha₂ hne
        (hcompat.mp (heq ▸ Compat.refl (e a₁)))
    have hanti : IsAntichain Compat (e '' A) := hA.image e fun {_ _} h ↦ hcompat.mp h
    rw [← Cardinal.mk_image_eq_of_injOn e A hinj]
    exact @HasChainCondition.card_lt Q _ κ hQ _ hanti
  · let g : Q → P := fun u ↦ Classical.choose (hdense u)
    have hg : ∀ u : Q, e (g u) ≤ u := fun u ↦ Classical.choose_spec (hdense u)
    have hg_compat : ∀ {u₁ u₂ : Q}, Compat (g u₁) (g u₂) → Compat u₁ u₂ :=
      fun {u₁ u₂} h ↦ ((hcompat.mpr h).of_le_left (hg u₁)).of_le_right (hg u₂)
    have hinj : U.InjOn g := by
      intro u₁ hu₁ u₂ hu₂ heq
      by_contra hne
      exact isAntichain_compat_iff.mp hU hu₁ hu₂ hne
        (hg_compat (heq ▸ Compat.refl (g u₁)))
    have hanti : IsAntichain Compat (g '' U) := hU.image g fun {_ _} h ↦ hg_compat h
    rw [← Cardinal.mk_image_eq_of_injOn g U hinj]
    exact @HasChainCondition.card_lt P _ κ hP _ hanti

/-- If `e : P → Q` preserves and reflects `Forcing.Compat` and has downward-dense range in `Q`,
then `Q` satisfies `HasCCC` if and only if `P` satisfies `HasCCC`. -/
theorem hasCCC_iff_of_compat_iff_of_dense {P : Type*} [Preorder P] {Q : Type*} [Preorder Q]
    (e : P → Q) (hcompat : ∀ {p₁ p₂ : P}, Compat (e p₁) (e p₂) ↔ Compat p₁ p₂)
    (hdense : ∀ q : Q, ∃ p : P, e p ≤ q) :
    HasCCC Q ↔ HasCCC P := by
  refine ⟨fun hQ ↦ ⟨fun A hA ↦ ?_⟩, fun hP ↦ ⟨fun U hU ↦ ?_⟩⟩
  · have hinj : A.InjOn e := by
      intro a₁ ha₁ a₂ ha₂ heq
      by_contra hne
      exact isAntichain_compat_iff.mp hA ha₁ ha₂ hne
        (hcompat.mp (heq ▸ Compat.refl (e a₁)))
    have hanti : IsAntichain Compat (e '' A) := hA.image e fun {_ _} h ↦ hcompat.mp h
    exact Set.countable_of_injective_of_countable_image hinj (@HasCCC.countable Q _ hQ _ hanti)
  · let g : Q → P := fun u ↦ Classical.choose (hdense u)
    have hg : ∀ u : Q, e (g u) ≤ u := fun u ↦ Classical.choose_spec (hdense u)
    have hg_compat : ∀ {u₁ u₂ : Q}, Compat (g u₁) (g u₂) → Compat u₁ u₂ :=
      fun {u₁ u₂} h ↦ ((hcompat.mpr h).of_le_left (hg u₁)).of_le_right (hg u₂)
    have hinj : U.InjOn g := by
      intro u₁ hu₁ u₂ hu₂ heq
      by_contra hne
      exact isAntichain_compat_iff.mp hU hu₁ hu₂ hne
        (hg_compat (heq ▸ Compat.refl (g u₁)))
    have hanti : IsAntichain Compat (g '' U) := hU.image g fun {_ _} h ↦ hg_compat h
    exact Set.countable_of_injective_of_countable_image hinj (@HasCCC.countable P _ hP _ hanti)

/-- Pullback of `IsKnaster` along any map reflecting compatibility on fibers and images. -/
private lemma isKnaster_of_compat_imp {α β : Type*} [Preorder α] [Preorder β] [IsKnaster β]
    (f : α → β) (himp : ∀ {x y : α}, Compat (f x) (f y) → Compat x y) : IsKnaster α :=
  isKnaster_iff_forall.mpr fun S hS ↦ by
    by_cases hfib : ∀ b ∈ f '' S, (S ∩ f ⁻¹' {b}).Countable
    · obtain ⟨S₁, hS₁_sub, hS₁_uncount, hS₁_inj⟩ :=
        Set.exists_uncountable_injOn_of_countable_fibers hS hfib
      have himg : ¬ (f '' S₁).Countable := fun hcnt ↦
        hS₁_uncount (Set.countable_of_injective_of_countable_image hS₁_inj hcnt)
      obtain ⟨U₀, hU₀_sub, hU₀_uncount, hU₀_compat⟩ :=
        (isKnaster_iff_forall.mp ‹IsKnaster β›) himg
      let T : Set α := {x ∈ S₁ | f x ∈ U₀}
      have hcov : U₀ ⊆ f '' T := by
        intro b hb
        obtain ⟨x, hxS₁, rfl⟩ := hU₀_sub hb
        exact ⟨x, ⟨hxS₁, hb⟩, rfl⟩
      have hT_uncount : ¬ T.Countable := fun hcnt ↦
        hU₀_uncount ((hcnt.image f).mono hcov)
      exact ⟨T, fun _ hx ↦ hS₁_sub hx.1, hT_uncount,
        fun _ hx _ hy ↦ himp (hU₀_compat _ hx.2 _ hy.2)⟩
    · push Not at hfib
      obtain ⟨b₀, -, hb₀_uncount⟩ := hfib
      refine ⟨S ∩ f ⁻¹' {b₀}, Set.inter_subset_left, hb₀_uncount, fun x hx y hy ↦ ?_⟩
      have heq : f x = f y := hx.2.trans hy.2.symm
      exact himp (heq ▸ Compat.refl (f x))

/-- If `e : P → Q` preserves and reflects `Forcing.Compat` and has downward-dense range in `Q`,
then `Q` satisfies `IsKnaster` if and only if `P` satisfies `IsKnaster`. -/
theorem isKnaster_iff_of_compat_iff_of_dense {P : Type*} [Preorder P] {Q : Type*} [Preorder Q]
    (e : P → Q) (hcompat : ∀ {p₁ p₂ : P}, Compat (e p₁) (e p₂) ↔ Compat p₁ p₂)
    (hdense : ∀ q : Q, ∃ p : P, e p ≤ q) :
    IsKnaster Q ↔ IsKnaster P := by
  refine ⟨fun hQ ↦ @isKnaster_of_compat_imp P Q _ _ hQ e fun {_ _} ↦ hcompat.mp, fun hP ↦ ?_⟩
  let g : Q → P := fun u ↦ Classical.choose (hdense u)
  have hg : ∀ u : Q, e (g u) ≤ u := fun u ↦ Classical.choose_spec (hdense u)
  exact @isKnaster_of_compat_imp Q P _ _ hP g fun {u₁ u₂} h ↦
    ((hcompat.mpr h).of_le_left (hg u₁)).of_le_right (hg u₂)

/-- **Boolean Completion Invariance of `κ`-cc**: the poset `NonzeroRegularOpen P` of nonzero
elements of the regular open completion `RegularOpenAlgebra P` satisfies the `κ`-chain condition if
and only if `P` satisfies the `κ`-chain condition. -/
theorem hasChainCondition_nonzeroRegularOpen_iff {P : Type u} [Preorder P] {κ : Cardinal.{u}} :
    HasChainCondition (NonzeroRegularOpen P) κ ↔ HasChainCondition P κ :=
  hasChainCondition_iff_of_compat_iff_of_dense toNonzeroRegularOpen
    compat_toNonzeroRegularOpen_iff exists_toNonzeroRegularOpen_le

/-- **Boolean Completion Invariance of `ccc`**: `NonzeroRegularOpen P` satisfies `HasCCC` if and
only if `P` satisfies `HasCCC`. -/
theorem hasCCC_nonzeroRegularOpen_iff {P : Type*} [Preorder P] :
    HasCCC (NonzeroRegularOpen P) ↔ HasCCC P :=
  hasCCC_iff_of_compat_iff_of_dense toNonzeroRegularOpen
    compat_toNonzeroRegularOpen_iff exists_toNonzeroRegularOpen_le

/-- **Boolean Completion Invariance of the Knaster Property**: `NonzeroRegularOpen P` satisfies
`IsKnaster` if and only if `P` satisfies `IsKnaster`. -/
theorem isKnaster_nonzeroRegularOpen_iff {P : Type*} [Preorder P] :
    IsKnaster (NonzeroRegularOpen P) ↔ IsKnaster P :=
  isKnaster_iff_of_compat_iff_of_dense toNonzeroRegularOpen
    compat_toNonzeroRegularOpen_iff exists_toNonzeroRegularOpen_le

/-- `SeparativeQuotient P` satisfies the `κ`-chain condition if and only if `P` does. -/
theorem hasChainCondition_separativeQuotient_iff {P : Type u} [Preorder P] {κ : Cardinal.{u}} :
    HasChainCondition (SeparativeQuotient P) κ ↔ HasChainCondition P κ :=
  hasChainCondition_iff_of_compat_iff_of_dense toSeparativeQuotient
    compat_toSeparativeQuotient_iff fun u ↦
      let ⟨p, hp⟩ := toSeparativeQuotient_surjective u; ⟨p, hp.le⟩

/-- `SeparativeQuotient P` satisfies `HasCCC` if and only if `P` does. -/
theorem hasCCC_separativeQuotient_iff {P : Type*} [Preorder P] :
    HasCCC (SeparativeQuotient P) ↔ HasCCC P :=
  hasCCC_iff_of_compat_iff_of_dense toSeparativeQuotient
    compat_toSeparativeQuotient_iff fun u ↦
      let ⟨p, hp⟩ := toSeparativeQuotient_surjective u; ⟨p, hp.le⟩

/-- `SeparativeQuotient P` satisfies `IsKnaster` if and only if `P` does. -/
theorem isKnaster_separativeQuotient_iff {P : Type*} [Preorder P] :
    IsKnaster (SeparativeQuotient P) ↔ IsKnaster P :=
  isKnaster_iff_of_compat_iff_of_dense toSeparativeQuotient
    compat_toSeparativeQuotient_iff fun u ↦
      let ⟨p, hp⟩ := toSeparativeQuotient_surjective u; ⟨p, hp.le⟩

end BooleanCompletionInvariance

/-! ### Ground-value bounding and preservation of regular cardinals under `κ`-cc -/

section CardinalPreservation

/-- The set `{y : Y | ∃ p : P, R p x y}` of ground-model candidate values that some forcing
condition `p : P` can relate to `x : X` under `R : P → X → Y → Prop`. -/
def candidateValues {P : Type*} {X : Type*} {Y : Type*} (R : P → X → Y → Prop) (x : X) : Set Y :=
  {y : Y | ∃ p : P, R p x y}

theorem candidateValues_def {P : Type*} {X : Type*} {Y : Type*}
    (R : P → X → Y → Prop) (x : X) :
    candidateValues R x = {y : Y | ∃ p : P, R p x y} :=
  rfl

@[simp, grind =]
theorem mem_candidateValues_iff {P : Type*} {X : Type*} {Y : Type*}
    {R : P → X → Y → Prop} {x : X} {y : Y} :
    y ∈ candidateValues R x ↔ ∃ p : P, R p x y :=
  Iff.rfl

/-- **Universe-Polymorphic Candidate Bounding (at a point)**: if `P : Type u` satisfies the
`κ`-chain condition and `R : P → X → Y → Prop` assigns incompatible conditions to distinct values
at `x : X`, then `Cardinal.lift.{u} #(candidateValues R x) < Cardinal.lift.{w} κ`. -/
theorem lift_card_candidateValues_lt_of_singleValuedAt {P : Type u} [Preorder P]
    {κ : Cardinal.{u}} [HasChainCondition P κ] {X : Type v} {Y : Type w}
    {R : P → X → Y → Prop} {x : X}
    (hR : ∀ ⦃p q : P⦄ ⦃y₁ y₂ : Y⦄, R p x y₁ → R q x y₂ → y₁ ≠ y₂ → ¬ Compat p q) :
    Cardinal.lift.{u} #(candidateValues R x) < Cardinal.lift.{w} κ := by
  let f : candidateValues R x → P :=
    fun y ↦ Classical.choose (mem_candidateValues_iff.mp y.property)
  have hf : ∀ y : candidateValues R x, R (f y) x y.val :=
    fun y ↦ Classical.choose_spec (mem_candidateValues_iff.mp y.property)
  have hf_inj : Function.Injective f := by
    intro y₁ y₂ heq
    by_contra hne
    exact hR (hf y₁) (hf y₂) (Subtype.coe_ne_coe.mpr hne) (heq ▸ Compat.refl (f y₁))
  have hanti : IsAntichain Compat (Set.range f) := by
    rw [isAntichain_compat_iff]
    rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ hne
    have hy : y₁.val ≠ y₂.val := Subtype.coe_ne_coe.mpr fun h ↦ hne (congrArg f h)
    exact hR (hf y₁) (hf y₂) hy
  rw [← Cardinal.mk_range_eq_of_injective hf_inj, Cardinal.lift_lt]
  exact HasChainCondition.card_lt hanti

/-- **Universe-Polymorphic Candidate Bounding**: if `P : Type u` satisfies the `κ`-chain condition
and `R : P → X → Y → Prop` is single-valued up to compatibility (`R p x y₁ → R q x y₂ → y₁ ≠ y₂ →
¬ Compat p q`), then `Cardinal.lift.{u} #(candidateValues R x) < Cardinal.lift.{w} κ` for every
`x : X`. -/
theorem lift_card_candidateValues_lt {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    [HasChainCondition P κ] {X : Type v} {Y : Type w} {R : P → X → Y → Prop}
    (hR : ∀ ⦃p q : P⦄ ⦃x : X⦄ ⦃y₁ y₂ : Y⦄, R p x y₁ → R q x y₂ → y₁ ≠ y₂ → ¬ Compat p q)
    (x : X) :
    Cardinal.lift.{u} #(candidateValues R x) < Cardinal.lift.{w} κ :=
  lift_card_candidateValues_lt_of_singleValuedAt fun _ _ _ _ hp hq hy ↦ hR hp hq hy

/-- Same-universe specialization of `lift_card_candidateValues_lt_of_singleValuedAt` (`Y : Type u`,
with `X : Type v` in any universe). -/
theorem card_candidateValues_lt_of_singleValuedAt {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    [HasChainCondition P κ] {X : Type v} {Y : Type u} {R : P → X → Y → Prop} {x : X}
    (hR : ∀ ⦃p q : P⦄ ⦃y₁ y₂ : Y⦄, R p x y₁ → R q x y₂ → y₁ ≠ y₂ → ¬ Compat p q) :
    #(candidateValues R x) < κ := by
  simpa only [Cardinal.lift_id] using lift_card_candidateValues_lt_of_singleValuedAt hR

/-- **Ground-Value Candidate Bounding**: if `P` satisfies the `κ`-chain condition and
`R : P → X → Y → Prop` is single-valued up to compatibility, then `#(candidateValues R x) < κ` for
every `x : X`. -/
theorem card_candidateValues_lt {P : Type u} [Preorder P] {κ : Cardinal.{u}}
    [HasChainCondition P κ] {X : Type v} {Y : Type u} {R : P → X → Y → Prop}
    (hR : ∀ ⦃p q : P⦄ ⦃x : X⦄ ⦃y₁ y₂ : Y⦄, R p x y₁ → R q x y₂ → y₁ ≠ y₂ → ¬ Compat p q)
    (x : X) :
    #(candidateValues R x) < κ :=
  card_candidateValues_lt_of_singleValuedAt fun _ _ _ _ hp hq hy ↦ hR hp hq hy

/-- **Combined Candidate Bounding under Regular `κ`**: if `P` satisfies the `κ`-chain condition,
`κ` is regular, `#X < κ`, and `R : P → X → Y → Prop` is single-valued up to compatibility, then
`#(⋃ x : X, candidateValues R x) < κ`. -/
theorem card_iUnion_candidateValues_lt {P X Y : Type u} [Preorder P] {κ : Cardinal.{u}}
    [HasChainCondition P κ] (hκ : κ.IsRegular) (hX : #X < κ) {R : P → X → Y → Prop}
    (hR : ∀ ⦃p q : P⦄ ⦃x : X⦄ ⦃y₁ y₂ : Y⦄, R p x y₁ → R q x y₂ → y₁ ≠ y₂ → ¬ Compat p q) :
    #(⋃ x : X, candidateValues R x) < κ :=
  (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hκ hX).mpr (card_candidateValues_lt hR)

/-- **Regular-Cardinal Omission (Set-Difference Form)**: under `[HasChainCondition P κ]`,
`κ.IsRegular`, `#X < κ`, and `κ ≤ #Y`, the complement `Set.univ \ ⋃ x, candidateValues R x` is
nonempty for every single-valued forcing relation `R : P → X → Y → Prop`. -/
theorem nonempty_compl_iUnion_candidateValues {P X Y : Type u} [Preorder P] {κ : Cardinal.{u}}
    [HasChainCondition P κ] (hκ : κ.IsRegular) (hX : #X < κ) (hY : κ ≤ #Y) {R : P → X → Y → Prop}
    (hR : ∀ ⦃p q : P⦄ ⦃x : X⦄ ⦃y₁ y₂ : Y⦄, R p x y₁ → R q x y₂ → y₁ ≠ y₂ → ¬ Compat p q) :
    (Set.univ \ ⋃ x : X, candidateValues R x).Nonempty := by
  have hlt : #(⋃ x : X, candidateValues R x) < #Y :=
    (card_iUnion_candidateValues_lt hκ hX hR).trans_le hY
  by_contra hne
  have huniv : (⋃ x : X, candidateValues R x) = Set.univ := by
    refine Set.eq_univ_of_forall fun y ↦ ?_
    by_contra hy
    exact hne ⟨y, Set.mem_univ y, hy⟩
  rw [huniv, Cardinal.mk_univ] at hlt
  exact lt_irrefl #Y hlt

/-- **Regular-Cardinal Omission**: under `[HasChainCondition P κ]`, `κ.IsRegular`, `#X < κ`, and
`κ ≤ #Y`, for any single-valued forcing relation `R : P → X → Y → Prop` there exists `y : Y` that
no condition `p : P` relates to any `x : X`. -/
theorem exists_forall_not_rel_of_hasChainCondition {P X Y : Type u} [Preorder P] {κ : Cardinal.{u}}
    [HasChainCondition P κ] (hκ : κ.IsRegular) (hX : #X < κ) (hY : κ ≤ #Y) {R : P → X → Y → Prop}
    (hR : ∀ ⦃p q : P⦄ ⦃x : X⦄ ⦃y₁ y₂ : Y⦄, R p x y₁ → R q x y₂ → y₁ ≠ y₂ → ¬ Compat p q) :
    ∃ y : Y, ∀ (p : P) (x : X), ¬ R p x y := by
  obtain ⟨y, -, hy⟩ := nonempty_compl_iUnion_candidateValues hκ hX hY hR
  exact ⟨y, fun p x hp ↦ hy (Set.mem_iUnion.mpr ⟨x, mem_candidateValues_iff.mpr ⟨p, hp⟩⟩)⟩

/-- **Boolean-Valued Non-Collapse of Regular Cardinals**: if `B` is a complete Boolean algebra
whose nonzero poset `{b : B // b ≠ ⊥}` satisfies the `κ`-chain condition with `κ` regular,
`#X < κ`, `κ ≤ #Y`, and `u : X → Y → B` satisfies `u x y₁ ⊓ u x y₂ = ⊥` whenever `y₁ ≠ y₂`, then
`(⨅ y : Y, ⨆ x : X, u x y) = ⊥`. -/
theorem iInf_iSup_eq_bot_of_hasChainCondition {B X Y : Type u} [CompleteBooleanAlgebra B]
    {κ : Cardinal.{u}} [HasChainCondition {b : B // b ≠ ⊥} κ] (hκ : κ.IsRegular)
    (hX : #X < κ) (hY : κ ≤ #Y) (u : X → Y → B)
    (hu : ∀ (x : X) ⦃y₁ y₂ : Y⦄, y₁ ≠ y₂ → u x y₁ ⊓ u x y₂ = ⊥) :
    (⨅ y : Y, ⨆ x : X, u x y) = ⊥ := by
  let R : {b : B // b ≠ ⊥} → X → Y → Prop := fun p x y ↦ p.val ≤ u x y
  have hR : ∀ ⦃p q : {b : B // b ≠ ⊥}⦄ ⦃x : X⦄ ⦃y₁ y₂ : Y⦄,
      R p x y₁ → R q x y₂ → y₁ ≠ y₂ → ¬ Compat p q := by
    intro p q x y₁ y₂ hp hq hy hcompat
    obtain ⟨r, hrp, hrq⟩ := compat_iff.mp hcompat
    have hrle : r.val ≤ u x y₁ ⊓ u x y₂ :=
      le_inf ((Subtype.coe_le_coe.mpr hrp).trans hp) ((Subtype.coe_le_coe.mpr hrq).trans hq)
    exact r.property (le_bot_iff.mp (hrle.trans_eq (hu x hy)))
  obtain ⟨y₀, hy₀⟩ := exists_forall_not_rel_of_hasChainCondition hκ hX hY hR
  have hbot : ∀ x : X, u x y₀ = ⊥ := fun x ↦ by
    by_contra hne
    exact hy₀ ⟨u x y₀, hne⟩ x le_rfl
  exact le_bot_iff.mp ((iInf_le (fun y : Y ↦ ⨆ x : X, u x y) y₀).trans_eq (iSup_eq_bot.mpr hbot))

/-- `Disjoint` formulation of `iInf_iSup_eq_bot_of_hasChainCondition`. -/
theorem iInf_iSup_eq_bot_of_disjoint {B X Y : Type u} [CompleteBooleanAlgebra B]
    {κ : Cardinal.{u}} [HasChainCondition {b : B // b ≠ ⊥} κ] (hκ : κ.IsRegular)
    (hX : #X < κ) (hY : κ ≤ #Y) (u : X → Y → B)
    (hu : ∀ (x : X) ⦃y₁ y₂ : Y⦄, y₁ ≠ y₂ → Disjoint (u x y₁) (u x y₂)) :
    (⨅ y : Y, ⨆ x : X, u x y) = ⊥ :=
  iInf_iSup_eq_bot_of_hasChainCondition hκ hX hY u fun x _ _ hy ↦ disjoint_iff.mp (hu x hy)

/-- Specialization of `iInf_iSup_eq_bot_of_hasChainCondition` to `RegularOpenAlgebra P` for any
forcing preorder `P` satisfying `[HasChainCondition P κ]`. -/
theorem iInf_iSup_toRegularOpenAlgebra_eq_bot {P X Y : Type u} [Preorder P] {κ : Cardinal.{u}}
    [hP : HasChainCondition P κ] (hκ : κ.IsRegular) (hX : #X < κ) (hY : κ ≤ #Y)
    (u : X → Y → RegularOpenAlgebra P)
    (hu : ∀ (x : X) ⦃y₁ y₂ : Y⦄, y₁ ≠ y₂ → u x y₁ ⊓ u x y₂ = ⊥) :
    (⨅ y : Y, ⨆ x : X, u x y) = ⊥ := by
  have : HasChainCondition (NonzeroRegularOpen P) κ :=
    hasChainCondition_nonzeroRegularOpen_iff.mpr hP
  exact iInf_iSup_eq_bot_of_hasChainCondition hκ hX hY u hu

end CardinalPreservation

/-! ### Concrete `[Nontrivial]` positive and negative witnesses -/

section Witnesses

/-- The Cohen finite binary tree `BinaryTreeCond` (`{0, 1}^{<ω}`) is countable. -/
instance instCountableBinaryTreeCond : Countable BinaryTreeCond :=
  Function.Injective.countable (f := BinaryTreeCond.val) fun _ _ h ↦ BinaryTreeCond.ext h

/-- Positive `[Nontrivial]` witness: `BinaryTreeCond` satisfies `IsKnaster`. -/
theorem isKnaster_binaryTreeCond : IsKnaster BinaryTreeCond :=
  inferInstance

/-- Positive `[Nontrivial]` witness: `BinaryTreeCond` satisfies `HasCCC`. -/
theorem hasCCC_binaryTreeCond : HasCCC BinaryTreeCond :=
  inferInstance

private def spikeWord (n : ℕ) : BinaryTreeCond :=
  ⟨List.replicate n false ++ [true]⟩

private lemma spikeWord_injective : Function.Injective spikeWord := by
  intro m n h
  have hlen := congrArg (fun u : BinaryTreeCond ↦ u.val.length) h
  simpa [spikeWord] using hlen

private lemma not_compat_spikeWord_of_lt {m n : ℕ} (hmn : m < n) :
    ¬ Compat (spikeWord m) (spikeWord n) := by
  rw [compat_binaryTreeCond_iff]
  rintro (hpref | hpref)
  · have hn : n = m + (n - m - 1 + 1) := by omega
    change List.replicate m false ++ [true] <+: List.replicate n false ++ [true] at hpref
    rw [hn, List.replicate_add, List.replicate_succ, List.append_assoc,
      List.prefix_append_right_inj] at hpref
    simp at hpref
  · have hlen := hpref.length_le
    simp [spikeWord] at hlen
    omega

/-- Negative `ℵ₀`-cc witness on `BinaryTreeCond`: although `BinaryTreeCond` satisfies `ℵ₁`-cc
(`HasCCC`), it does not satisfy the `ℵ₀`-chain condition because `{0^n 1 | n : ℕ}` is an infinite
forcing antichain. -/
theorem not_hasChainCondition_aleph0_binaryTreeCond :
    ¬ HasChainCondition BinaryTreeCond ℵ₀ := by
  intro h
  have hanti : IsAntichain Compat (Set.range spikeWord) := by
    rw [isAntichain_compat_iff]
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    have hmn : m ≠ n := fun heq ↦ hne (congrArg spikeWord heq)
    rcases lt_or_gt_of_ne hmn with hlt | hlt
    · exact not_compat_spikeWord_of_lt hlt
    · exact fun hc ↦ not_compat_spikeWord_of_lt hlt hc.symm
  have hinf : (Set.range spikeWord).Infinite := Set.infinite_range_of_injective spikeWord_injective
  have hge : ℵ₀ ≤ #(Set.range spikeWord) := Cardinal.aleph0_le_mk_set.mpr hinf
  exact not_lt_of_ge hge (@HasChainCondition.card_lt BinaryTreeCond _ ℵ₀ h _ hanti)

private noncomputable def updateFinSupportProd {I : Type u} {P : I → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)]
    (p : FinSupportProd P) (i₀ : I) (a : P i₀) : FinSupportProd P := by
  classical
  let f : ∀ i : I, P i := Function.update (p : ∀ i, P i) i₀ a
  have hfin_p : (support (p : ∀ i, P i)).Finite :=
    Cardinal.mk_set_lt_aleph0_iff.mp p.card_support_coe_lt
  have hsub : support f ⊆ insert i₀ (support (p : ∀ i, P i)) := by
    intro i hi
    by_cases h : i = i₀
    · subst h; exact Set.mem_insert i _
    · refine Set.mem_insert_of_mem i₀ ?_
      simpa [f, Function.update_of_ne h] using hi
  exact ⟨f, Cardinal.mk_set_lt_aleph0_iff.mpr ((hfin_p.insert i₀).subset hsub)⟩

private lemma updateFinSupportProd_self {I : Type u} {P : I → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)]
    (p : FinSupportProd P) (i₀ : I) (a : P i₀) :
    updateFinSupportProd p i₀ a i₀ = a := by
  classical
  change Function.update (p : ∀ i, P i) i₀ a i₀ = a
  exact Function.update_self i₀ a (p : ∀ i, P i)

private lemma updateFinSupportProd_of_ne {I : Type u} {P : I → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)]
    (p : FinSupportProd P) {i i₀ : I} (h : i ≠ i₀) (a : P i₀) :
    updateFinSupportProd p i₀ a i = p i := by
  classical
  change Function.update (p : ∀ j, P j) i₀ a i = p i
  exact Function.update_of_ne h a (p : ∀ j, P j)

/-- If some coordinate `P i₀` is splitting (`IsSplitting (P i₀)`), then the finite-support product
`FinSupportProd P` is splitting. -/
theorem isSplitting_finSupportProd_of_isSplitting {I : Type u} {P : I → Type v}
    [∀ i, Preorder (P i)] [∀ i, OrderTop (P i)] (i₀ : I) [IsSplitting (P i₀)] :
    IsSplitting (FinSupportProd P) where
  exists_incompat_le p := by
    obtain ⟨a₁, a₂, ha₁, ha₂, hincompat⟩ := IsSplitting.exists_incompat_le (p i₀)
    refine ⟨updateFinSupportProd p i₀ a₁, updateFinSupportProd p i₀ a₂,
      BoundedSupportProd.le_iff.mpr fun i ↦ ?_,
      BoundedSupportProd.le_iff.mpr fun i ↦ ?_, fun hcompat ↦ ?_⟩
    · by_cases h : i = i₀
      · subst h; rw [updateFinSupportProd_self]; exact ha₁
      · rw [updateFinSupportProd_of_ne p h a₁]
    · by_cases h : i = i₀
      · subst h; rw [updateFinSupportProd_self]; exact ha₂
      · rw [updateFinSupportProd_of_ne p h a₂]
    · have hc := compat_finSupportProd_iff.mp hcompat i₀
      rw [updateFinSupportProd_self, updateFinSupportProd_self] at hc
      exact hincompat hc

/-- The finite-support product `FinSupportProd (fun _ : Set ℕ ↦ BinaryTreeCond)` is uncountable. -/
theorem not_countable_finSupportProd_set_nat_binaryTreeCond :
    ¬ Countable (FinSupportProd (fun _ : Set ℕ ↦ BinaryTreeCond)) := by
  intro hcnt
  let g : Set ℕ → FinSupportProd (fun _ : Set ℕ ↦ BinaryTreeCond) :=
    fun s ↦ updateFinSupportProd ⊤ s ⟨[false]⟩
  have hg_inj : Function.Injective g := by
    intro s₁ s₂ heq
    by_contra hs
    have hval := congrArg (fun p : FinSupportProd (fun _ : Set ℕ ↦ BinaryTreeCond) ↦ p s₁) heq
    have hlhs : g s₁ s₁ = (⟨[false]⟩ : BinaryTreeCond) :=
      updateFinSupportProd_self (P := fun _ : Set ℕ ↦ BinaryTreeCond) ⊤ s₁ ⟨[false]⟩
    have hrhs : g s₂ s₁ = ⊤ :=
      (updateFinSupportProd_of_ne (P := fun _ : Set ℕ ↦ BinaryTreeCond) ⊤ hs ⟨[false]⟩).trans
        (top_apply_finSupportProd s₁)
    have hbot : (⟨[false]⟩ : BinaryTreeCond) = ⊤ := hlhs.symm.trans (hval.trans hrhs)
    have hlist : ([false] : List Bool) = [] :=
      (congrArg BinaryTreeCond.val hbot).trans binaryTreeCond_top_val
    simp at hlist
  have : Countable (Set ℕ) := hg_inj.countable
  obtain ⟨e, he⟩ := exists_injective_nat (Set ℕ)
  exact Function.cantor_injective e he

/-- Positive `[Nontrivial]` uncountable witness: `FinSupportProd (fun _ : Set ℕ ↦ BinaryTreeCond)`
is simultaneously `[Nontrivial]`, uncountable, splitting, Knaster, and `ccc`. -/
theorem nontrivial_uncountable_isKnaster_finSupportProd :
    Nontrivial (FinSupportProd (fun _ : Set ℕ ↦ BinaryTreeCond)) ∧
      ¬ Countable (FinSupportProd (fun _ : Set ℕ ↦ BinaryTreeCond)) ∧
      IsSplitting (FinSupportProd (fun _ : Set ℕ ↦ BinaryTreeCond)) ∧
      IsKnaster (FinSupportProd (fun _ : Set ℕ ↦ BinaryTreeCond)) ∧
      HasCCC (FinSupportProd (fun _ : Set ℕ ↦ BinaryTreeCond)) :=
  ⟨nontrivial_boundedSupportProd_of_one_lt Cardinal.one_lt_aleph0 (∅ : Set ℕ),
    not_countable_finSupportProd_set_nat_binaryTreeCond,
    isSplitting_finSupportProd_of_isSplitting (∅ : Set ℕ),
    inferInstance, inferInstance⟩

private def singletonNonzero (x : Set ℕ) : {s : Set (Set ℕ) // s ≠ ⊥} :=
  ⟨{x}, show ({x} : Set (Set ℕ)) ≠ ⊥ from (Set.singleton_nonempty x).ne_empty⟩

private lemma singletonNonzero_injective : Function.Injective singletonNonzero :=
  fun _ _ h ↦ Set.singleton_injective (congrArg Subtype.val h)

private lemma nontrivial_nonzeroPowerset_set_nat : Nontrivial {s : Set (Set ℕ) // s ≠ ⊥} :=
  ⟨singletonNonzero ∅, singletonNonzero Set.univ,
    fun h ↦ Set.empty_ne_univ (singletonNonzero_injective h)⟩

/-- Negative `[Nontrivial]` witness: the nonzero power-set poset `{s : Set (Set ℕ) // s ≠ ⊥}`
fails `HasCCC` because its singleton atoms form an uncountable forcing antichain. -/
theorem not_hasCCC_nonzeroPowerset_set_nat : ¬ HasCCC {s : Set (Set ℕ) // s ≠ ⊥} := by
  intro hccc
  have hanti : IsAntichain Compat (Set.range singletonNonzero) := by
    rw [isAntichain_compat_iff]
    rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ hne hcompat
    obtain ⟨w, hw₁, hw₂⟩ := compat_iff.mp hcompat
    have hx : x₁ ≠ x₂ := fun h ↦ hne (congrArg singletonNonzero h)
    have hinter : ({x₁} : Set (Set ℕ)) ∩ {x₂} = ⊥ := Set.singleton_inter_eq_empty.mpr hx
    have hwbot : w.val ≤ ⊥ :=
      (le_inf (Subtype.coe_le_coe.mpr hw₁) (Subtype.coe_le_coe.mpr hw₂)).trans_eq hinter
    exact w.property (le_bot_iff.mp hwbot)
  have hcnt : (Set.range singletonNonzero).Countable :=
    @HasCCC.countable {s : Set (Set ℕ) // s ≠ ⊥} _ hccc _ hanti
  have : Countable (Set.range singletonNonzero) := Set.countable_coe_iff.mpr hcnt
  have : Countable (Set ℕ) :=
    (Set.rangeFactorization_injective.mpr singletonNonzero_injective).countable
  obtain ⟨e, he⟩ := exists_injective_nat (Set ℕ)
  exact Function.cantor_injective e he

/-- Negative `[Nontrivial]` witness: `{s : Set (Set ℕ) // s ≠ ⊥}` fails the `ℵ₁`-chain
condition. -/
theorem not_hasChainCondition_aleph_one_nonzeroPowerset_set_nat :
    ¬ HasChainCondition {s : Set (Set ℕ) // s ≠ ⊥} (Cardinal.aleph 1) :=
  mt hasChainCondition_aleph_one_iff_hasCCC.mp not_hasCCC_nonzeroPowerset_set_nat

/-- Negative `[Nontrivial]` witness: `{s : Set (Set ℕ) // s ≠ ⊥}` fails `IsKnaster`. -/
theorem not_isKnaster_nonzeroPowerset_set_nat : ¬ IsKnaster {s : Set (Set ℕ) // s ≠ ⊥} :=
  fun h ↦ not_hasCCC_nonzeroPowerset_set_nat h.hasCCC

/-- Bundled negative `[Nontrivial]` witness: `{s : Set (Set ℕ) // s ≠ ⊥}` is nontrivial and fails
`HasCCC`, the `ℵ₁`-chain condition, and `IsKnaster`. -/
theorem nontrivial_not_hasCCC_nonzeroPowerset_set_nat :
    Nontrivial {s : Set (Set ℕ) // s ≠ ⊥} ∧
      ¬ HasCCC {s : Set (Set ℕ) // s ≠ ⊥} ∧
      ¬ HasChainCondition {s : Set (Set ℕ) // s ≠ ⊥} (Cardinal.aleph 1) ∧
      ¬ IsKnaster {s : Set (Set ℕ) // s ≠ ⊥} :=
  ⟨nontrivial_nonzeroPowerset_set_nat, not_hasCCC_nonzeroPowerset_set_nat,
    not_hasChainCondition_aleph_one_nonzeroPowerset_set_nat,
    not_isKnaster_nonzeroPowerset_set_nat⟩

end Witnesses

end Forcing
