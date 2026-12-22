module

public import PaperLib.CategoryTheory.Operad.Basic
public import Mathlib.Basic.Finite.Sum

/-!
# Markl Partial Composition Calculus for Symmetric Operads

This module develops Markl's coordinate-free partial composition `O.partialComp θ i₀ φ` on grafted
input index sets `GraftIndex I i₀ J = { i : I // i ≠ i₀ } ⊕ J`, establishing preservation by operad
morphisms, simultaneous and left/right bijection equivariance, left and right partial unitality,
sequential associativity, and parallel commutativity.

## Main declarations

- `CategoryTheory.Operad.GraftIndex`, `CategoryTheory.Operad.partialCompSlot`,
  `CategoryTheory.Operad.graftSigmaEquiv`, `CategoryTheory.Operad.partialComp`: grafted input index
  sets and slotwise partial composition `θ ∘_{i₀} φ`.
- `CategoryTheory.Operad.Hom.map_partialComp`, `CategoryTheory.Operad.typeEnd_partialComp_apply`:
  functoriality under operad morphisms and explicit evaluation on `Operad.typeEnd X`.
- `CategoryTheory.Operad.graftReindexLeft`, `CategoryTheory.Operad.partialComp_reindex_left`,
  `CategoryTheory.Operad.graftReindexRight`, `CategoryTheory.Operad.partialComp_reindex_right`,
  `CategoryTheory.Operad.graftReindex`, `CategoryTheory.Operad.graftReindex_trans`,
  `CategoryTheory.Operad.partialComp_reindex`: outer, inner, and simultaneous equivariance of
  partial composition.
- `CategoryTheory.Operad.graftPUnitEquiv`, `CategoryTheory.Operad.partialComp_unit_right`,
  `CategoryTheory.Operad.reindex_graftPUnitEquiv_symm_partialComp_unit`,
  `CategoryTheory.Operad.punitGraftEquiv`, `CategoryTheory.Operad.unit_partialComp`,
  `CategoryTheory.Operad.reindex_punitGraftEquiv_symm_unit_partialComp`: right and left partial
  unitality.
- `CategoryTheory.Operad.graftAssocEquiv`, `CategoryTheory.Operad.partialComp_assoc`,
  `CategoryTheory.Operad.graftCommEquiv`, `CategoryTheory.Operad.partialComp_comm`: sequential
  associativity and parallel commutativity.
-/

@[expose] public section

namespace CategoryTheory

universe v

namespace Operad

section PartialComposition

/-- Grafted input index set `(I \ {i₀}) ⊔ J` obtained by replacing slot `i₀ : I` with `J`. -/
abbrev GraftIndex (I : Type) (i₀ : I) (J : Type) : Type := { i : I // i ≠ i₀ } ⊕ J

/-- Unfolding definition of `GraftIndex`. -/
lemma graftIndex_def (I : Type) (i₀ : I) (J : Type) :
    GraftIndex I i₀ J = ({ i : I // i ≠ i₀ } ⊕ J) := rfl

/-- Classical slot family on `I` taking value `J` at `i₀` and `PUnit` at all `i ≠ i₀`. -/
noncomputable def partialCompSlot (I : Type) (i₀ : I) (J : Type) (i : I) : Type := by
  classical exact if i = i₀ then J else PUnit

/-- Every fiber of `partialCompSlot I i₀ J` is finite when `J` is finite. -/
instance instFinitePartialCompSlot {I : Type} (i₀ : I) (J : Type) [Finite J] (i : I) :
    Finite (partialCompSlot I i₀ J i) := by
  classical dsimp only [partialCompSlot]; split_ifs <;> infer_instance

/-- Canonical equivalence identifying `partialCompSlot I i₀ J i` with `J` when `i = i₀`. -/
noncomputable def partialCompSlotEquivOfEq {I : Type} {i₀ i : I} (h : i = i₀) (J : Type) :
    partialCompSlot I i₀ J i ≃ J := by
  classical exact Equiv.cast (by simp [partialCompSlot, h])

/-- Canonical equivalence identifying `partialCompSlot I i₀ J i` with `PUnit` when `i ≠ i₀`. -/
noncomputable def partialCompSlotEquivOfNe {I : Type} {i₀ i : I} (h : i ≠ i₀) (J : Type) :
    partialCompSlot I i₀ J i ≃ PUnit := by
  classical exact Equiv.cast (by simp [partialCompSlot, h])

/-- Canonical bijection between `GraftIndex I i₀ J` and `Σ i : I, partialCompSlot I i₀ J i`. -/
noncomputable def graftSigmaEquiv (I : Type) (i₀ : I) (J : Type) :
    GraftIndex I i₀ J ≃ Σ i : I, partialCompSlot I i₀ J i where
  toFun
    | .inl ⟨i, hi⟩ => ⟨i, (partialCompSlotEquivOfNe hi J).symm PUnit.unit⟩
    | .inr j => ⟨i₀, (partialCompSlotEquivOfEq rfl J).symm j⟩
  invFun p := by
    classical
    exact if h : p.1 = i₀ then .inr (partialCompSlotEquivOfEq h J p.2) else .inl ⟨p.1, h⟩
  left_inv x := by classical rcases x with ⟨i, hi⟩ | j <;> simp [*]
  right_inv := by
    classical
    rintro ⟨i, x⟩
    by_cases h : i = i₀
    · subst h; simp
    · simp only [h, ↓reduceDIte]
      exact Sigma.ext rfl (heq_of_eq ((partialCompSlotEquivOfNe h J).injective
        (Subsingleton.elim _ _)))

/-- Evaluation of `graftSigmaEquiv I i₀ J` on a remaining outer slot `i ≠ i₀`. -/
@[simp, grind =]
lemma graftSigmaEquiv_inl {I : Type} (i₀ : I) (J : Type) (i : { i : I // i ≠ i₀ }) :
    graftSigmaEquiv I i₀ J (Sum.inl i) =
      ⟨i.val, (partialCompSlotEquivOfNe i.property J).symm PUnit.unit⟩ := rfl

/-- Evaluation of `graftSigmaEquiv I i₀ J` on a grafted inner slot `j : J`. -/
@[simp, grind =]
lemma graftSigmaEquiv_inr {I : Type} (i₀ : I) (J : Type) (j : J) :
    graftSigmaEquiv I i₀ J (Sum.inr j) = ⟨i₀, (partialCompSlotEquivOfEq rfl J).symm j⟩ := rfl

/-- Evaluation of `(graftSigmaEquiv I i₀ J).symm` on the grafted fiber `i = i₀`. -/
@[simp, grind =]
lemma graftSigmaEquiv_symm_eq {I : Type} {i₀ i : I} (h : i = i₀) (J : Type)
    (x : partialCompSlot I i₀ J i) :
    (graftSigmaEquiv I i₀ J).symm ⟨i, x⟩ = .inr (partialCompSlotEquivOfEq h J x) := by
  subst h; simp [graftSigmaEquiv]

/-- Evaluation of `(graftSigmaEquiv I i₀ J).symm` on an ungrafted fiber `i ≠ i₀`. -/
lemma graftSigmaEquiv_symm_of_ne {I : Type} {i₀ i : I} (h : i ≠ i₀) (J : Type)
    (x : partialCompSlot I i₀ J i) :
    (graftSigmaEquiv I i₀ J).symm ⟨i, x⟩ = .inl ⟨i, h⟩ := by
  simp [graftSigmaEquiv, h]

/-- Family of operations placing `φ` at slot `i₀` and `O.unit` at every `i ≠ i₀`. -/
noncomputable def partialCompFamily (O : Operad.{v}) {I J : Type} [Finite J]
    (i₀ : I) (φ : O.Op J) (i : I) : O.Op (partialCompSlot I i₀ J i) := by
  classical
  exact if h : i = i₀ then O.reindex (partialCompSlotEquivOfEq h J) φ
  else O.reindex (partialCompSlotEquivOfNe h J) O.unit

/-- Value of `partialCompFamily O i₀ φ` at the distinguished slot `i₀`. -/
@[simp, grind =]
lemma partialCompFamily_self (O : Operad.{v}) {I J : Type} [Finite J]
    (i₀ : I) (φ : O.Op J) :
    partialCompFamily O i₀ φ i₀ = O.reindex (partialCompSlotEquivOfEq rfl J) φ := by
  simp [partialCompFamily]

/-- Value of `partialCompFamily O i₀ φ` at any index `i` equal to `i₀`. -/
lemma partialCompFamily_of_eq (O : Operad.{v}) {I J : Type} [Finite J]
    {i₀ i : I} (h : i = i₀) (φ : O.Op J) :
    partialCompFamily O i₀ φ i = O.reindex (partialCompSlotEquivOfEq h J) φ := by
  subst h; simp [partialCompFamily]

/-- Value of `partialCompFamily O i₀ φ` at any slot `i ≠ i₀`. -/
lemma partialCompFamily_of_ne (O : Operad.{v}) {I J : Type} [Finite J]
    {i₀ i : I} (h : i ≠ i₀) (φ : O.Op J) :
    partialCompFamily O i₀ φ i = O.reindex (partialCompSlotEquivOfNe h J) O.unit := by
  simp [partialCompFamily, h]

/-- Partial operadic composition `θ ∘_{i₀} φ : O.Op (GraftIndex I i₀ J)`, defined by inserting
`φ` into slot `i₀` of `θ`, `O.unit` into all remaining slots `i ≠ i₀`, and reindexing along
`graftSigmaEquiv I i₀ J`. -/
noncomputable def partialComp (O : Operad.{v}) {I J : Type} [Finite I] [Finite J]
    (θ : O.Op I) (i₀ : I) (φ : O.Op J) : O.Op (GraftIndex I i₀ J) :=
  O.reindex (graftSigmaEquiv I i₀ J) (O.comp θ (partialCompFamily O i₀ φ))

/-- Unfolding definition of `Operad.partialComp`. -/
lemma partialComp_def (O : Operad.{v}) {I J : Type} [Finite I] [Finite J]
    (θ : O.Op I) (i₀ : I) (φ : O.Op J) :
    O.partialComp θ i₀ φ =
      O.reindex (graftSigmaEquiv I i₀ J) (O.comp θ (partialCompFamily O i₀ φ)) := rfl

/-- Every operad morphism strictly preserves partial composition `partialComp`. -/
@[simp, grind =]
theorem Hom.map_partialComp {O₁ O₂ : Operad.{v}} (f : O₁ ⟶ O₂) {I J : Type} [Finite I]
    [Finite J] (θ : O₁.Op I) (i₀ : I) (φ : O₁.Op J) :
    f.app (O₁.partialComp θ i₀ φ) = O₂.partialComp (f.app θ) i₀ (f.app φ) := by
  rw [partialComp_def, partialComp_def, f.map_reindex, f.map_comp]
  congr 2; funext i; classical
  by_cases h : i = i₀
  · rw [partialCompFamily_of_eq O₁ h, partialCompFamily_of_eq O₂ h, f.map_reindex]
  · rw [partialCompFamily_of_ne O₁ h, partialCompFamily_of_ne O₂ h, f.map_reindex, f.map_unit]

/-- Explicit evaluation of `(typeEnd X).partialComp θ i₀ φ` on an input tuple
`x : GraftIndex I i₀ J → X`. -/
theorem typeEnd_partialComp_apply (X : Type v) {I J : Type} [Finite I] [Finite J]
    (θ : (typeEnd X).Op I) (i₀ : I) (φ : (typeEnd X).Op J) (x : GraftIndex I i₀ J → X) :
    (typeEnd X).partialComp θ i₀ φ x =
      θ (fun i ↦ by classical exact if h : i = i₀ then φ (x ∘ Sum.inr) else x (.inl ⟨i, h⟩)) := by
  classical
  rw [partialComp_def, typeEnd_reindex_apply, typeEnd_comp_apply]
  congr 1; funext i
  by_cases h : i = i₀
  · subst h
    simp only [partialCompFamily_self, typeEnd_reindex_apply, ↓reduceDIte]
    congr 1; funext j; simp
  · simp [h, partialCompFamily_of_ne (typeEnd X) h, graftSigmaEquiv_symm_of_ne h]

/-- Canonical bijection on `GraftIndex` induced by reindexing the outer input set along
`σ : I' ≃ I`. -/
def graftReindexLeft {I I' : Type} (σ : I' ≃ I) (i₀' : I') (J : Type) :
    GraftIndex I' i₀' J ≃ GraftIndex I (σ i₀') J :=
  Equiv.sumCongr
    { toFun := fun ⟨i', hi'⟩ ↦ ⟨σ i', fun h ↦ hi' (σ.apply_eq_iff_eq.mp h)⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨σ.symm i, fun h ↦ hi (σ.symm_apply_eq.mp h)⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (σ.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (σ.apply_symm_apply _) }
    (Equiv.refl J)

/-- Evaluation of `graftReindexLeft σ i₀' J` on an outer slot `i' ≠ i₀'`. -/
@[simp, grind =]
lemma graftReindexLeft_inl {I I' : Type} (σ : I' ≃ I) (i₀' : I') (J : Type)
    (i' : { i' : I' // i' ≠ i₀' }) :
    graftReindexLeft σ i₀' J (Sum.inl i') =
      .inl ⟨σ i'.val, fun h ↦ i'.property (σ.apply_eq_iff_eq.mp h)⟩ := rfl

/-- Evaluation of `graftReindexLeft σ i₀' J` on an inner slot `j : J`. -/
@[simp, grind =]
lemma graftReindexLeft_inr {I I' : Type} (σ : I' ≃ I) (i₀' : I') (J : Type) (j : J) :
    graftReindexLeft σ i₀' J (Sum.inr j) = .inr j := rfl

/-- Evaluation of `(graftReindexLeft σ i₀' J).symm` on an outer slot `i ≠ σ i₀'`. -/
@[simp, grind =]
lemma graftReindexLeft_symm_inl {I I' : Type} (σ : I' ≃ I) (i₀' : I') (J : Type)
    (i : { i : I // i ≠ σ i₀' }) :
    (graftReindexLeft σ i₀' J).symm (Sum.inl i) =
      .inl ⟨σ.symm i.val, fun h ↦ i.property (σ.symm_apply_eq.mp h)⟩ := rfl

/-- Evaluation of `(graftReindexLeft σ i₀' J).symm` on an inner slot `j : J`. -/
@[simp, grind =]
lemma graftReindexLeft_symm_inr {I I' : Type} (σ : I' ≃ I) (i₀' : I') (J : Type) (j : J) :
    (graftReindexLeft σ i₀' J).symm (Sum.inr j) = .inr j := rfl

/-- Outer graft reindexing along `Equiv.refl I` is the identity equivalence. -/
@[simp, grind =]
lemma graftReindexLeft_refl (I : Type) (i₀ : I) (J : Type) :
    graftReindexLeft (Equiv.refl I) i₀ J = Equiv.refl (GraftIndex I i₀ J) := by
  ext x; rcases x with ⟨_, _⟩ | _ <;> rfl

/-- Outer equivariance of partial composition under reindexing of the outer operation. -/
theorem partialComp_reindex_left (O : Operad.{v}) {I I' J : Type} [Finite I] [Finite I']
    [Finite J] (σ : I' ≃ I) (θ : O.Op I) (i₀' : I') (φ : O.Op J) :
    O.partialComp (O.reindex σ θ) i₀' φ =
      O.reindex (graftReindexLeft σ i₀' J) (O.partialComp θ (σ i₀') φ) := by
  classical
  let τ : ∀ i' : I', partialCompSlot I' i₀' J i' ≃ partialCompSlot I (σ i₀') J (σ i') :=
    fun i' ↦ if h : i' = i₀' then
      (partialCompSlotEquivOfEq h J).trans (partialCompSlotEquivOfEq (congrArg σ h) J).symm
    else
      (partialCompSlotEquivOfNe h J).trans
        (partialCompSlotEquivOfNe (fun hs ↦ h (σ.apply_eq_iff_eq.mp hs)) J).symm
  have hfam : ∀ i' : I', partialCompFamily O i₀' φ i' =
      O.reindex (τ i') (partialCompFamily O (σ i₀') φ (σ i')) := by
    intro i'
    by_cases h : i' = i₀'
    · subst h
      simp only [τ, ↓reduceDIte, partialCompFamily_self, ← O.reindex_trans]
      exact O.reindex_congr (fun _ ↦ by simp) _
    · have hs : σ i' ≠ σ i₀' := fun heq ↦ h (σ.apply_eq_iff_eq.mp heq)
      simp only [τ, h, ↓reduceDIte, partialCompFamily_of_ne O h, partialCompFamily_of_ne O hs,
        ← O.reindex_trans]
      exact O.reindex_congr (fun _ ↦ by simp) _
  rw [partialComp_def, partialComp_def, funext hfam, O.reindex_comp_reindex,
    ← O.reindex_trans, ← O.reindex_trans]
  refine O.reindex_congr (fun x ↦ ?_) _
  rcases x with ⟨i', hi'⟩ | j <;> simp [τ, Equiv.sigmaCongr, *]

/-- Canonical bijection on `GraftIndex` induced by reindexing the inner input set along
`τ : J' ≃ J`. -/
def graftReindexRight (I : Type) (i₀ : I) {J J' : Type} (τ : J' ≃ J) :
    GraftIndex I i₀ J' ≃ GraftIndex I i₀ J :=
  Equiv.sumCongr (Equiv.refl { i : I // i ≠ i₀ }) τ

/-- Evaluation of `graftReindexRight I i₀ τ` on an outer slot `i ≠ i₀`. -/
@[simp, grind =]
lemma graftReindexRight_inl (I : Type) (i₀ : I) {J J' : Type} (τ : J' ≃ J)
    (i : { i : I // i ≠ i₀ }) : graftReindexRight I i₀ τ (Sum.inl i) = .inl i := rfl

/-- Evaluation of `graftReindexRight I i₀ τ` on an inner slot `j' : J'`. -/
@[simp, grind =]
lemma graftReindexRight_inr (I : Type) (i₀ : I) {J J' : Type} (τ : J' ≃ J) (j' : J') :
    graftReindexRight I i₀ τ (Sum.inr j') = .inr (τ j') := rfl

/-- The inverse of `graftReindexRight I i₀ τ` is `graftReindexRight I i₀ τ.symm`. -/
@[simp, grind =]
lemma graftReindexRight_symm (I : Type) (i₀ : I) {J J' : Type} (τ : J' ≃ J) :
    (graftReindexRight I i₀ τ).symm = graftReindexRight I i₀ τ.symm := rfl

/-- Inner graft reindexing along `Equiv.refl J` is the identity equivalence. -/
@[simp, grind =]
lemma graftReindexRight_refl (I : Type) (i₀ : I) (J : Type) :
    graftReindexRight I i₀ (Equiv.refl J) = Equiv.refl (GraftIndex I i₀ J) := by
  ext x; rcases x with ⟨_, _⟩ | _ <;> rfl

/-- Inner equivariance of partial composition under reindexing of the grafted operation. -/
theorem partialComp_reindex_right (O : Operad.{v}) {I J J' : Type} [Finite I] [Finite J]
    [Finite J'] (θ : O.Op I) (i₀ : I) (τ : J' ≃ J) (φ : O.Op J) :
    O.partialComp θ i₀ (O.reindex τ φ) =
      O.reindex (graftReindexRight I i₀ τ) (O.partialComp θ i₀ φ) := by
  classical
  let ρ : ∀ i : I, partialCompSlot I i₀ J' i ≃ partialCompSlot I i₀ J i := fun i ↦
    if h : i = i₀ then
      ((partialCompSlotEquivOfEq h J').trans τ).trans (partialCompSlotEquivOfEq h J).symm
    else
      (partialCompSlotEquivOfNe h J').trans (partialCompSlotEquivOfNe h J).symm
  have hfam : ∀ i : I, partialCompFamily O i₀ (O.reindex τ φ) i =
      O.reindex (ρ i) (partialCompFamily O i₀ φ i) := by
    intro i
    by_cases h : i = i₀
    · subst h
      simp only [ρ, ↓reduceDIte, partialCompFamily_self, ← O.reindex_trans]
      exact O.reindex_congr (fun _ ↦ by simp) _
    · simp only [ρ, h, ↓reduceDIte, partialCompFamily_of_ne O h, ← O.reindex_trans]
      exact O.reindex_congr (fun _ ↦ by simp) _
  rw [partialComp_def, partialComp_def, funext hfam, O.comp_reindex,
    ← O.reindex_trans, ← O.reindex_trans]
  refine O.reindex_congr (fun x ↦ ?_) _
  rcases x with ⟨i, hi⟩ | j' <;> simp [ρ, *]

/-- Canonical bijection on `GraftIndex` induced simultaneously by an outer bijection `σ : I' ≃ I`
with `σ i₀' = i₀` and an inner bijection `τ : J' ≃ J`. -/
def graftReindex {I I' : Type} (σ : I' ≃ I) {i₀' : I'} {i₀ : I} (hσ : σ i₀' = i₀)
    {J J' : Type} (τ : J' ≃ J) : GraftIndex I' i₀' J' ≃ GraftIndex I i₀ J :=
  Equiv.sumCongr
    { toFun := fun ⟨i', hi'⟩ ↦ ⟨σ i', fun h ↦ hi' (σ.apply_eq_iff_eq.mp (h.trans hσ.symm))⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨σ.symm i, fun h ↦ hi ((σ.symm_apply_eq.mp h).trans hσ)⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (σ.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (σ.apply_symm_apply _) }
    τ

/-- Evaluation of `graftReindex σ hσ τ` on an outer slot `i' ≠ i₀'`. -/
@[simp, grind =]
lemma graftReindex_inl {I I' : Type} (σ : I' ≃ I) {i₀' : I'} {i₀ : I} (hσ : σ i₀' = i₀)
    {J J' : Type} (τ : J' ≃ J) (i' : { i' : I' // i' ≠ i₀' }) :
    graftReindex σ hσ τ (Sum.inl i') =
      .inl ⟨σ i'.val, fun h ↦ i'.property (σ.apply_eq_iff_eq.mp (h.trans hσ.symm))⟩ := rfl

/-- Evaluation of `graftReindex σ hσ τ` on an inner slot `j' : J'`. -/
@[simp, grind =]
lemma graftReindex_inr {I I' : Type} (σ : I' ≃ I) {i₀' : I'} {i₀ : I} (hσ : σ i₀' = i₀)
    {J J' : Type} (τ : J' ≃ J) (j' : J') :
    graftReindex σ hσ τ (Sum.inr j') = .inr (τ j') := rfl

/-- The inverse of `graftReindex σ hσ τ` is `graftReindex` along `σ.symm` and `τ.symm`. -/
@[simp, grind =]
lemma graftReindex_symm {I I' : Type} (σ : I' ≃ I) {i₀' : I'} {i₀ : I} (hσ : σ i₀' = i₀)
    {J J' : Type} (τ : J' ≃ J) :
    (graftReindex σ hσ τ).symm =
      graftReindex σ.symm (σ.symm_apply_eq.mpr hσ.symm) τ.symm := by
  ext x; rcases x with ⟨_, _⟩ | _ <;> rfl

/-- Simultaneous graft reindexing along identity bijections is the identity equivalence. -/
@[simp, grind =]
lemma graftReindex_refl (I : Type) (i₀ : I) (J : Type) :
    graftReindex (Equiv.refl I) (rfl : i₀ = i₀) (Equiv.refl J) =
      Equiv.refl (GraftIndex I i₀ J) := by
  ext x; rcases x with ⟨_, _⟩ | _ <;> rfl

/-- Composing two `graftReindex` bijections composes the outer and inner bijections. -/
theorem graftReindex_trans {I₁ I₂ I₃ : Type} (σ₁ : I₁ ≃ I₂) (σ₂ : I₂ ≃ I₃)
    {i₁ : I₁} {i₂ : I₂} {i₃ : I₃} (hσ₁ : σ₁ i₁ = i₂) (hσ₂ : σ₂ i₂ = i₃)
    {J₁ J₂ J₃ : Type} (τ₁ : J₁ ≃ J₂) (τ₂ : J₂ ≃ J₃) :
    (graftReindex σ₁ hσ₁ τ₁).trans (graftReindex σ₂ hσ₂ τ₂) =
      graftReindex (σ₁.trans σ₂) ((congrArg σ₂ hσ₁).trans hσ₂) (τ₁.trans τ₂) := by
  ext x; rcases x with ⟨_, _⟩ | _ <;> rfl

/-- Specializing `graftReindex` at `τ = Equiv.refl J` recovers `graftReindexLeft`. -/
lemma graftReindex_rfl_refl {I I' : Type} (σ : I' ≃ I) (i₀' : I') (J : Type) :
    graftReindex σ (rfl : σ i₀' = σ i₀') (Equiv.refl J) = graftReindexLeft σ i₀' J := by
  ext x; rcases x with ⟨_, _⟩ | _ <;> rfl

/-- Specializing `graftReindex` at `σ = Equiv.refl I` recovers `graftReindexRight`. -/
lemma graftReindex_refl_rfl (I : Type) (i₀ : I) {J J' : Type} (τ : J' ≃ J) :
    graftReindex (Equiv.refl I) (rfl : i₀ = i₀) τ = graftReindexRight I i₀ τ := by
  ext x; rcases x with ⟨_, _⟩ | _ <;> rfl

/-- Simultaneous outer and inner equivariance of partial composition under an outer bijection
`σ : I' ≃ I` with `σ i₀' = i₀` and an inner bijection `τ : J' ≃ J`. -/
theorem partialComp_reindex (O : Operad.{v}) {I I' J J' : Type} [Finite I] [Finite I']
    [Finite J] [Finite J'] (σ : I' ≃ I) (θ : O.Op I) {i₀' : I'} {i₀ : I} (hσ : σ i₀' = i₀)
    (τ : J' ≃ J) (φ : O.Op J) :
    O.partialComp (O.reindex σ θ) i₀' (O.reindex τ φ) =
      O.reindex (graftReindex σ hσ τ) (O.partialComp θ i₀ φ) := by
  subst hσ
  rw [O.partialComp_reindex_left, O.partialComp_reindex_right, ← O.reindex_trans]
  refine O.reindex_congr (fun x ↦ ?_) _
  rcases x with ⟨_, _⟩ | _ <;> rfl

/-- Canonical bijection identifying `GraftIndex I i₀ PUnit` with `I`. -/
noncomputable def graftPUnitEquiv (I : Type) (i₀ : I) : GraftIndex I i₀ PUnit ≃ I where
  toFun
    | .inl i => i.val
    | .inr _ => i₀
  invFun i := by classical exact if h : i = i₀ then .inr PUnit.unit else .inl ⟨i, h⟩
  left_inv x := by classical rcases x with ⟨i, hi⟩ | u <;> simp [*]
  right_inv i := by classical by_cases h : i = i₀ <;> simp [h]

/-- Evaluation of `graftPUnitEquiv I i₀` on a remaining outer slot `i ≠ i₀`. -/
@[simp, grind =]
lemma graftPUnitEquiv_inl {I : Type} (i₀ : I) (i : { i : I // i ≠ i₀ }) :
    graftPUnitEquiv I i₀ (Sum.inl i) = i.val := rfl

/-- Evaluation of `graftPUnitEquiv I i₀` on the grafted `PUnit` slot. -/
@[simp, grind =]
lemma graftPUnitEquiv_inr {I : Type} (i₀ : I) (u : PUnit) :
    graftPUnitEquiv I i₀ (Sum.inr u) = i₀ := rfl

/-- Evaluation of `(graftPUnitEquiv I i₀).symm` at the distinguished slot `i₀`. -/
@[simp, grind =]
lemma graftPUnitEquiv_symm_self {I : Type} (i₀ : I) :
    (graftPUnitEquiv I i₀).symm i₀ = .inr PUnit.unit := by simp [graftPUnitEquiv]

/-- Evaluation of `(graftPUnitEquiv I i₀).symm` at an index `i ≠ i₀`. -/
lemma graftPUnitEquiv_symm_of_ne {I : Type} {i₀ i : I} (h : i ≠ i₀) :
    (graftPUnitEquiv I i₀).symm i = .inl ⟨i, h⟩ := by simp [graftPUnitEquiv, h]

/-- Right unitality of partial composition: grafting `O.unit` at slot `i₀` reindexes `θ` along
`graftPUnitEquiv I i₀`. -/
theorem partialComp_unit_right (O : Operad.{v}) {I : Type} [Finite I] (θ : O.Op I) (i₀ : I) :
    O.partialComp θ i₀ O.unit = O.reindex (graftPUnitEquiv I i₀) θ := by
  classical
  let ρ : ∀ i : I, partialCompSlot I i₀ PUnit i ≃ PUnit := fun i ↦
    if h : i = i₀ then partialCompSlotEquivOfEq h PUnit else partialCompSlotEquivOfNe h PUnit
  have hfam : ∀ i : I, partialCompFamily O i₀ O.unit i = O.reindex (ρ i) O.unit := by
    intro i; by_cases h : i = i₀
    · subst h; simp [ρ]
    · simp [ρ, h, partialCompFamily_of_ne O h]
  rw [partialComp_def, funext hfam, O.comp_reindex, O.comp_unit_right,
    ← O.reindex_trans, ← O.reindex_trans]
  refine O.reindex_congr (fun x ↦ ?_) _
  rcases x with ⟨i, hi⟩ | u <;> rfl

/-- Pulling back `O.partialComp θ i₀ O.unit` along `(graftPUnitEquiv I i₀).symm` recovers `θ`. -/
@[simp, grind =]
theorem reindex_graftPUnitEquiv_symm_partialComp_unit (O : Operad.{v}) {I : Type} [Finite I]
    (θ : O.Op I) (i₀ : I) :
    O.reindex (graftPUnitEquiv I i₀).symm (O.partialComp θ i₀ O.unit) = θ := by
  rw [partialComp_unit_right, O.reindex_symm_reindex]

/-- Canonical bijection identifying `GraftIndex PUnit PUnit.unit J` with `J`. -/
def punitGraftEquiv (J : Type) : GraftIndex PUnit PUnit.unit J ≃ J where
  toFun
    | .inl ⟨u, hu⟩ => False.elim (hu (Subsingleton.elim u PUnit.unit))
    | .inr j => j
  invFun := Sum.inr
  left_inv
    | .inl ⟨u, hu⟩ => False.elim (hu (Subsingleton.elim u PUnit.unit))
    | .inr _ => rfl
  right_inv _ := rfl

/-- Evaluation of `punitGraftEquiv J` on a grafted slot `j : J`. -/
@[simp, grind =]
lemma punitGraftEquiv_inr (J : Type) (j : J) : punitGraftEquiv J (Sum.inr j) = j := rfl

/-- Evaluation of `(punitGraftEquiv J).symm` on `j : J`. -/
@[simp, grind =]
lemma punitGraftEquiv_symm_apply (J : Type) (j : J) :
    (punitGraftEquiv J).symm j = .inr j := rfl

/-- Left unitality of partial composition: grafting `φ` into `O.unit` reindexes `φ` along
`punitGraftEquiv J`. -/
theorem unit_partialComp (O : Operad.{v}) {J : Type} [Finite J] (φ : O.Op J) :
    O.partialComp O.unit PUnit.unit φ = O.reindex (punitGraftEquiv J) φ := by
  let ρ : ∀ u : PUnit, partialCompSlot PUnit PUnit.unit J u ≃ J := fun u ↦
    partialCompSlotEquivOfEq (Subsingleton.elim u PUnit.unit) J
  have hfam : ∀ u : PUnit, partialCompFamily O PUnit.unit φ u = O.reindex (ρ u) φ := fun u ↦
    partialCompFamily_of_eq O (Subsingleton.elim u PUnit.unit) φ
  rw [partialComp_def, funext hfam, O.comp_reindex, O.comp_unit_left,
    ← O.reindex_trans, ← O.reindex_trans]
  refine O.reindex_congr (fun x ↦ ?_) _
  rcases x with ⟨u, hu⟩ | j
  · exact False.elim (hu (Subsingleton.elim u PUnit.unit))
  · simp [ρ, Equiv.uniqueSigma]

/-- Pulling back `O.partialComp O.unit PUnit.unit φ` along `(punitGraftEquiv J).symm` recovers
`φ`. -/
@[simp, grind =]
theorem reindex_punitGraftEquiv_symm_unit_partialComp (O : Operad.{v}) {J : Type} [Finite J]
    (φ : O.Op J) :
    O.reindex (punitGraftEquiv J).symm (O.partialComp O.unit PUnit.unit φ) = φ := by
  rw [unit_partialComp, O.reindex_symm_reindex]

/-! ### Simultaneous-to-partial reduction helper for sequential and parallel associativity -/

private noncomputable def compGraftSlot {I : Type} (S : I → Type) (i₀ : I) (s₀ : S i₀)
    (K : Type) (i : I) : Type := by
  classical exact if i = i₀ then GraftIndex (S i₀) s₀ K else S i

private instance instFiniteCompGraftSlot {I : Type} (S : I → Type) [∀ i, Finite (S i)]
    (i₀ : I) (s₀ : S i₀) (K : Type) [Finite K] (i : I) :
    Finite (compGraftSlot S i₀ s₀ K i) := by
  classical dsimp only [compGraftSlot]; split_ifs <;> infer_instance

private noncomputable def compGraftSlotEquivOfEq {I : Type} {S : I → Type} {i₀ i : I}
    (h : i = i₀) (s₀ : S i₀) (K : Type) :
    compGraftSlot S i₀ s₀ K i ≃ GraftIndex (S i₀) s₀ K := by
  classical exact Equiv.cast (by simp [compGraftSlot, h])

private noncomputable def compGraftSlotEquivOfNe {I : Type} {S : I → Type} {i₀ i : I}
    (h : i ≠ i₀) (s₀ : S i₀) (K : Type) : compGraftSlot S i₀ s₀ K i ≃ S i := by
  classical exact Equiv.cast (by simp [compGraftSlot, h])

private noncomputable def compGraftFamily (O : Operad.{v}) {I K : Type} [Finite K]
    {S : I → Type} [∀ i, Finite (S i)] (F : ∀ i, O.Op (S i)) (i₀ : I) (s₀ : S i₀)
    (ψ : O.Op K) (i : I) : O.Op (compGraftSlot S i₀ s₀ K i) := by
  classical
  exact if h : i = i₀ then O.reindex (compGraftSlotEquivOfEq h s₀ K) (O.partialComp (F i₀) s₀ ψ)
  else O.reindex (compGraftSlotEquivOfNe h s₀ K) (F i)

private noncomputable def compGraftToFun {I : Type} (S : I → Type) (i₀ : I) (s₀ : S i₀)
    (K : Type) : GraftIndex (Σ i, S i) ⟨i₀, s₀⟩ K → Σ i : I, compGraftSlot S i₀ s₀ K i
  | .inr k => ⟨i₀, (compGraftSlotEquivOfEq rfl s₀ K).symm (.inr k)⟩
  | .inl ⟨⟨i, s⟩, hne⟩ => by
    classical
    exact if h : i = i₀ then
      ⟨i₀, (compGraftSlotEquivOfEq rfl s₀ K).symm
        (.inl ⟨h ▸ s, fun hs ↦ hne (by subst h; subst hs; rfl)⟩)⟩
    else ⟨i, (compGraftSlotEquivOfNe h s₀ K).symm s⟩

private lemma compGraftToFun_inr {I : Type} (S : I → Type) (i₀ : I) (s₀ : S i₀) (K : Type)
    (k : K) :
    compGraftToFun S i₀ s₀ K (Sum.inr k) = ⟨i₀, (compGraftSlotEquivOfEq rfl s₀ K).symm (.inr k)⟩ :=
  rfl

private lemma compGraftToFun_inl_same {I : Type} (S : I → Type) (i₀ : I) (s s₀ : S i₀)
    (K : Type) (hne : (⟨i₀, s⟩ : Σ i, S i) ≠ ⟨i₀, s₀⟩) :
    compGraftToFun S i₀ s₀ K (Sum.inl ⟨⟨i₀, s⟩, hne⟩) =
      ⟨i₀, (compGraftSlotEquivOfEq rfl s₀ K).symm
        (.inl ⟨s, fun hs ↦ hne (congrArg (Sigma.mk i₀) hs)⟩)⟩ := by
  classical
  change (if h : i₀ = i₀ then _ else _) = _
  simp

private lemma compGraftToFun_inl_of_ne {I : Type} (S : I → Type) {i₀ i : I} (h : i ≠ i₀)
    (s : S i) (s₀ : S i₀) (K : Type) (hne : (⟨i, s⟩ : Σ i', S i') ≠ ⟨i₀, s₀⟩) :
    compGraftToFun S i₀ s₀ K (Sum.inl ⟨⟨i, s⟩, hne⟩) =
      ⟨i, (compGraftSlotEquivOfNe h s₀ K).symm s⟩ := by
  classical
  change (if h' : i = i₀ then _ else _) = _
  simp [h]

private noncomputable def compGraftInvSame {I : Type} {S : I → Type} (i₀ : I) {s₀ : S i₀}
    {K : Type} : GraftIndex (S i₀) s₀ K → GraftIndex (Σ i, S i) ⟨i₀, s₀⟩ K
  | .inl ⟨s, hs⟩ => .inl ⟨⟨i₀, s⟩, fun hp ↦ hs (eq_of_heq (Sigma.mk.inj hp).2)⟩
  | .inr k => .inr k

private lemma compGraftInvSame_inl {I : Type} {S : I → Type} (i₀ : I) {s₀ : S i₀} {K : Type}
    (s : S i₀) (hs : s ≠ s₀) :
    compGraftInvSame i₀ (K := K) (Sum.inl ⟨s, hs⟩) =
      .inl ⟨⟨i₀, s⟩, fun hp ↦ hs (eq_of_heq (Sigma.mk.inj hp).2)⟩ := rfl

private lemma compGraftInvSame_inr {I : Type} {S : I → Type} (i₀ : I) {s₀ : S i₀} {K : Type}
    (k : K) : compGraftInvSame i₀ (s₀ := s₀) (Sum.inr k) = .inr k := rfl

private noncomputable def compGraftInvFun {I : Type} (S : I → Type) (i₀ : I) (s₀ : S i₀)
    (K : Type) (p : Σ i : I, compGraftSlot S i₀ s₀ K i) :
    GraftIndex (Σ i, S i) ⟨i₀, s₀⟩ K := by
  classical
  exact if h : p.1 = i₀ then compGraftInvSame i₀ (compGraftSlotEquivOfEq h s₀ K p.2)
  else .inl ⟨⟨p.1, compGraftSlotEquivOfNe h s₀ K p.2⟩, fun hp ↦ h (Sigma.mk.inj hp).1⟩

private lemma compGraftInvFun_same {I : Type} (S : I → Type) (i₀ : I) (s₀ : S i₀) (K : Type)
    (x : compGraftSlot S i₀ s₀ K i₀) :
    compGraftInvFun S i₀ s₀ K ⟨i₀, x⟩ =
      compGraftInvSame i₀ (compGraftSlotEquivOfEq rfl s₀ K x) := by
  classical
  change (if h : i₀ = i₀ then _ else _) = _
  simp

private lemma compGraftInvFun_of_ne {I : Type} (S : I → Type) {i₀ i : I} (h : i ≠ i₀)
    (s₀ : S i₀) (K : Type) (x : compGraftSlot S i₀ s₀ K i) :
    compGraftInvFun S i₀ s₀ K ⟨i, x⟩ =
      .inl ⟨⟨i, compGraftSlotEquivOfNe h s₀ K x⟩, fun hp ↦ h (Sigma.mk.inj hp).1⟩ := by
  classical
  change (if h' : i = i₀ then _ else _) = _
  simp [h]

private noncomputable def compGraftEquiv {I : Type} (S : I → Type) (i₀ : I) (s₀ : S i₀)
    (K : Type) :
    GraftIndex (Σ i, S i) ⟨i₀, s₀⟩ K ≃ Σ i : I, compGraftSlot S i₀ s₀ K i where
  toFun := compGraftToFun S i₀ s₀ K
  invFun := compGraftInvFun S i₀ s₀ K
  left_inv x := by
    rcases x with ⟨⟨i, s⟩, hne⟩ | k
    · by_cases h : i = i₀
      · subst h
        simp [compGraftToFun_inl_same, compGraftInvFun_same, compGraftInvSame_inl]
      · rw [compGraftToFun_inl_of_ne S h, compGraftInvFun_of_ne S h]; simp
    · simp [compGraftToFun_inr, compGraftInvFun_same, compGraftInvSame_inr]
  right_inv := by
    rintro ⟨i, x⟩
    by_cases h : i = i₀
    · subst h
      obtain ⟨y, rfl⟩ := (compGraftSlotEquivOfEq rfl s₀ K).symm.surjective x
      rcases y with ⟨s, hs⟩ | k
      · simp [compGraftInvFun_same, compGraftInvSame_inl, compGraftToFun_inl_same]
      · simp [compGraftInvFun_same, compGraftInvSame_inr, compGraftToFun_inr]
    · obtain ⟨s, rfl⟩ := (compGraftSlotEquivOfNe h s₀ K).symm.surjective x
      rw [compGraftInvFun_of_ne S h]
      simp [compGraftToFun_inl_of_ne S h]

private lemma compGraftEquiv_inr {I : Type} (S : I → Type) (i₀ : I) (s₀ : S i₀) (K : Type)
    (k : K) :
    compGraftEquiv S i₀ s₀ K (Sum.inr k) = ⟨i₀, (compGraftSlotEquivOfEq rfl s₀ K).symm (.inr k)⟩ :=
  rfl

private lemma compGraftEquiv_inl_same {I : Type} (S : I → Type) (i₀ : I) (s s₀ : S i₀)
    (K : Type) (hne : (⟨i₀, s⟩ : Σ i, S i) ≠ ⟨i₀, s₀⟩) :
    compGraftEquiv S i₀ s₀ K (Sum.inl ⟨⟨i₀, s⟩, hne⟩) =
      ⟨i₀, (compGraftSlotEquivOfEq rfl s₀ K).symm
        (.inl ⟨s, fun hs ↦ hne (congrArg (Sigma.mk i₀) hs)⟩)⟩ :=
  compGraftToFun_inl_same S i₀ s s₀ K hne

private lemma compGraftEquiv_inl_of_ne {I : Type} (S : I → Type) {i₀ i : I} (h : i ≠ i₀)
    (s : S i) (s₀ : S i₀) (K : Type) (hne : (⟨i, s⟩ : Σ i', S i') ≠ ⟨i₀, s₀⟩) :
    compGraftEquiv S i₀ s₀ K (Sum.inl ⟨⟨i, s⟩, hne⟩) =
      ⟨i, (compGraftSlotEquivOfNe h s₀ K).symm s⟩ :=
  compGraftToFun_inl_of_ne S h s s₀ K hne

private lemma partialComp_comp (O : Operad.{v}) {I K : Type} [Finite I] [Finite K]
    {S : I → Type} [∀ i, Finite (S i)] (θ : O.Op I) (F : ∀ i, O.Op (S i))
    (i₀ : I) (s₀ : S i₀) (ψ : O.Op K) :
    O.partialComp (O.comp θ F) ⟨i₀, s₀⟩ ψ =
      O.reindex (compGraftEquiv S i₀ s₀ K) (O.comp θ (compGraftFamily O F i₀ s₀ ψ)) := by
  classical
  let innerSame : ∀ s : S i₀,
      partialCompSlot (Σ i, S i) ⟨i₀, s₀⟩ K ⟨i₀, s⟩ ≃ partialCompSlot (S i₀) s₀ K s :=
    fun s ↦ if hs : s = s₀ then
      (partialCompSlotEquivOfEq (congrArg (Sigma.mk i₀) hs) K).trans
        (partialCompSlotEquivOfEq hs K).symm
    else
      (partialCompSlotEquivOfNe (fun hp ↦ hs (eq_of_heq (Sigma.mk.inj hp).2)) K).trans
        (partialCompSlotEquivOfNe hs K).symm
  let τ : ∀ i : I, (Σ s : S i, partialCompSlot (Σ i, S i) ⟨i₀, s₀⟩ K ⟨i, s⟩) ≃
      compGraftSlot S i₀ s₀ K i := fun i ↦
    if h : i = i₀ then
      h ▸ (((Equiv.sigmaCongrRight innerSame).trans
        (graftSigmaEquiv (S i₀) s₀ K).symm).trans (compGraftSlotEquivOfEq rfl s₀ K).symm)
    else
      (((Equiv.sigmaCongrRight fun s ↦
        partialCompSlotEquivOfNe (fun hp ↦ h (Sigma.mk.inj hp).1) K).trans
        (Equiv.sigmaPUnit (S i))).trans (compGraftSlotEquivOfNe h s₀ K).symm)
  have hinner : ∀ i : I,
      O.comp (F i) (fun s ↦ partialCompFamily O (⟨i₀, s₀⟩ : Σ i, S i) ψ ⟨i, s⟩) =
        O.reindex (τ i) (compGraftFamily O F i₀ s₀ ψ i) := by
    intro i
    by_cases h : i = i₀
    · subst h
      have hfam₀ : (fun s : S i ↦ partialCompFamily O (⟨i, s₀⟩ : Σ i', S i') ψ ⟨i, s⟩) =
          fun s ↦ O.reindex (innerSame s) (partialCompFamily O s₀ ψ s) := by
        funext s; by_cases hs : s = s₀
        · subst hs
          simp only [innerSame, ↓reduceDIte, partialCompFamily_self, ← O.reindex_trans]
          exact O.reindex_congr (fun _ ↦ by simp) _
        · have hp : (⟨i, s⟩ : Σ i', S i') ≠ ⟨i, s₀⟩ :=
            fun heq ↦ hs (eq_of_heq (Sigma.mk.inj heq).2)
          simp only [innerSame, hs, ↓reduceDIte, partialCompFamily_of_ne O hp,
            partialCompFamily_of_ne O hs, ← O.reindex_trans]
          exact O.reindex_congr (fun _ ↦ by simp) _
      rw [hfam₀, O.comp_reindex]
      simp only [τ, compGraftFamily, ↓reduceDIte, partialComp_def, ← O.reindex_trans]
      exact O.reindex_congr (fun _ ↦ by simp) _
    · have hfam_ne : (fun s : S i ↦ partialCompFamily O (⟨i₀, s₀⟩ : Σ i, S i) ψ ⟨i, s⟩) =
          fun s ↦ O.reindex
            (partialCompSlotEquivOfNe (fun hp ↦ h (Sigma.mk.inj hp).1) K) O.unit := by
        funext s; exact partialCompFamily_of_ne O (fun hp ↦ h (Sigma.mk.inj hp).1) ψ
      rw [hfam_ne, O.comp_reindex, O.comp_unit_right]
      simp only [τ, h, ↓reduceDIte, compGraftFamily, ← O.reindex_trans]
      exact O.reindex_congr (fun _ ↦ by simp) _
  have hassoc := O.comp_assoc θ F
    (fun i s ↦ partialCompFamily O (⟨i₀, s₀⟩ : Σ i, S i) ψ ⟨i, s⟩)
  rw [partialComp_def, hassoc, funext hinner, O.comp_reindex,
    ← O.reindex_trans, ← O.reindex_trans]
  refine O.reindex_congr (fun x ↦ ?_) _
  rcases x with ⟨⟨i, s⟩, hne⟩ | k
  · by_cases h : i = i₀
    · subst h
      have hs : s ≠ s₀ := fun heq ↦ hne (congrArg (Sigma.mk i) heq)
      simp [compGraftEquiv_inl_same, τ, innerSame, hs, Equiv.sigmaAssoc,
        graftSigmaEquiv_symm_of_ne hs]
    · simp [compGraftEquiv_inl_of_ne S h, τ, h, Equiv.sigmaAssoc]
  · simp [compGraftEquiv_inr, τ, innerSame, Equiv.sigmaAssoc]

/-- Canonical associativity bijection between nested grafting index sets for sequential partial
composition at `i₀ : I` and `j₀ : J`. -/
def graftAssocEquiv (I : Type) (i₀ : I) (J : Type) (j₀ : J) (K : Type) :
    GraftIndex (GraftIndex I i₀ J) (.inr j₀) K ≃ GraftIndex I i₀ (GraftIndex J j₀ K) where
  toFun
    | .inl ⟨.inl i, _⟩ => .inl i
    | .inl ⟨.inr j, hj⟩ => .inr (.inl ⟨j, fun h ↦ hj (congrArg Sum.inr h)⟩)
    | .inr k => .inr (.inr k)
  invFun
    | .inl i => .inl ⟨.inl i, Sum.inl_ne_inr⟩
    | .inr (.inl ⟨j, hj⟩) => .inl ⟨.inr j, fun h ↦ hj (Sum.inr.inj h)⟩
    | .inr (.inr k) => .inr k
  left_inv
    | .inl ⟨.inl _, _⟩ => rfl
    | .inl ⟨.inr _, _⟩ => rfl
    | .inr _ => rfl
  right_inv
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr _) => rfl

/-- Evaluation of `graftAssocEquiv` on an outer remaining slot `i ≠ i₀`. -/
@[simp, grind =]
lemma graftAssocEquiv_inl_inl {I : Type} (i₀ : I) {J : Type} (j₀ : J) (K : Type)
    (i : { i : I // i ≠ i₀ }) (hi : (Sum.inl i : GraftIndex I i₀ J) ≠ .inr j₀) :
    graftAssocEquiv I i₀ J j₀ K (Sum.inl ⟨Sum.inl i, hi⟩) = .inl i := rfl

/-- Evaluation of `graftAssocEquiv` on an inner remaining slot `j ≠ j₀`. -/
@[simp, grind =]
lemma graftAssocEquiv_inl_inr {I : Type} (i₀ : I) {J : Type} (j₀ : J) (K : Type)
    (j : J) (hj : (Sum.inr j : GraftIndex I i₀ J) ≠ .inr j₀) :
    graftAssocEquiv I i₀ J j₀ K (Sum.inl ⟨Sum.inr j, hj⟩) =
      .inr (.inl ⟨j, fun h ↦ hj (congrArg Sum.inr h)⟩) := rfl

/-- Evaluation of `graftAssocEquiv` on a deeply grafted slot `k : K`. -/
@[simp, grind =]
lemma graftAssocEquiv_inr {I : Type} (i₀ : I) {J : Type} (j₀ : J) (K : Type) (k : K) :
    graftAssocEquiv I i₀ J j₀ K (Sum.inr k) = .inr (.inr k) := rfl

/-- Evaluation of `(graftAssocEquiv I i₀ J j₀ K).symm` on an outer remaining slot `i ≠ i₀`. -/
@[simp, grind =]
lemma graftAssocEquiv_symm_inl {I : Type} (i₀ : I) {J : Type} (j₀ : J) (K : Type)
    (i : { i : I // i ≠ i₀ }) :
    (graftAssocEquiv I i₀ J j₀ K).symm (.inl i) = .inl ⟨.inl i, Sum.inl_ne_inr⟩ := rfl

/-- Evaluation of `(graftAssocEquiv I i₀ J j₀ K).symm` on an inner remaining slot `j ≠ j₀`. -/
@[simp, grind =]
lemma graftAssocEquiv_symm_inr_inl {I : Type} (i₀ : I) {J : Type} (j₀ : J) (K : Type)
    (j : { j : J // j ≠ j₀ }) :
    (graftAssocEquiv I i₀ J j₀ K).symm (.inr (.inl j)) =
      .inl ⟨.inr j.val, fun h ↦ j.property (Sum.inr.inj h)⟩ := rfl

/-- Evaluation of `(graftAssocEquiv I i₀ J j₀ K).symm` on a deeply grafted slot `k : K`. -/
@[simp, grind =]
lemma graftAssocEquiv_symm_inr_inr {I : Type} (i₀ : I) {J : Type} (j₀ : J) (K : Type) (k : K) :
    (graftAssocEquiv I i₀ J j₀ K).symm (.inr (.inr k)) = .inr k := rfl

/-- Sequential associativity of partial composition: grafting `ψ` into slot `.inr j₀` of
`O.partialComp θ i₀ φ` agrees with `O.partialComp θ i₀ (O.partialComp φ j₀ ψ)` up to
`graftAssocEquiv`. -/
theorem partialComp_assoc (O : Operad.{v}) {I J K : Type} [Finite I] [Finite J] [Finite K]
    (θ : O.Op I) (i₀ : I) (φ : O.Op J) (j₀ : J) (ψ : O.Op K) :
    O.partialComp (O.partialComp θ i₀ φ) (.inr j₀) ψ =
      O.reindex (graftAssocEquiv I i₀ J j₀ K)
        (O.partialComp θ i₀ (O.partialComp φ j₀ ψ)) := by
  classical
  let e₀ : partialCompSlot I i₀ J i₀ ≃ J := partialCompSlotEquivOfEq rfl J
  let s₀ : partialCompSlot I i₀ J i₀ := e₀.symm j₀
  have hs₀ : e₀ s₀ = j₀ := e₀.apply_symm_apply j₀
  have hpt : graftSigmaEquiv I i₀ J (.inr j₀) = ⟨i₀, s₀⟩ := rfl
  have hstep1 := O.partialComp_reindex (graftSigmaEquiv I i₀ J)
    (O.comp θ (partialCompFamily O i₀ φ)) hpt (Equiv.refl K) ψ
  rw [O.reindex_refl, ← O.partialComp_def θ i₀ φ] at hstep1
  rw [hstep1, partialComp_comp]
  let ρ : ∀ i : I, compGraftSlot (partialCompSlot I i₀ J) i₀ s₀ K i ≃
      partialCompSlot I i₀ (GraftIndex J j₀ K) i := fun i ↦
    if h : i = i₀ then
      ((compGraftSlotEquivOfEq h s₀ K).trans (graftReindex e₀ hs₀ (Equiv.refl K))).trans
        (partialCompSlotEquivOfEq h (GraftIndex J j₀ K)).symm
    else
      ((compGraftSlotEquivOfNe h s₀ K).trans (partialCompSlotEquivOfNe h J)).trans
        (partialCompSlotEquivOfNe h (GraftIndex J j₀ K)).symm
  have hfam : ∀ i : I, compGraftFamily O (partialCompFamily O i₀ φ) i₀ s₀ ψ i =
      O.reindex (ρ i) (partialCompFamily O i₀ (O.partialComp φ j₀ ψ) i) := by
    intro i; by_cases h : i = i₀
    · subst h
      have hmid := O.partialComp_reindex e₀ φ hs₀ (Equiv.refl K) ψ
      rw [O.reindex_refl, ← partialCompFamily_self O i φ] at hmid
      simp only [compGraftFamily, ρ, ↓reduceDIte]
      rw [hmid, partialCompFamily_self, ← O.reindex_trans, ← O.reindex_trans]
      exact O.reindex_congr (fun _ ↦ by simp) _
    · simp only [compGraftFamily, ρ, h, ↓reduceDIte, partialCompFamily_of_ne O h,
        ← O.reindex_trans]
      exact O.reindex_congr (fun _ ↦ by simp) _
  rw [O.partialComp_def θ i₀ (O.partialComp φ j₀ ψ), funext hfam, O.comp_reindex,
    ← O.reindex_trans, ← O.reindex_trans, ← O.reindex_trans]
  refine O.reindex_congr (fun x ↦ ?_) _
  rcases x with ⟨⟨i, hi⟩ | j, hne⟩ | k
  · simp only [Equiv.trans_apply, graftReindex_inl, graftSigmaEquiv_inl,
      compGraftEquiv_inl_of_ne (partialCompSlot I i₀ J) hi]
    simp [ρ, hi]
  · simp only [Equiv.trans_apply, graftReindex_inl, graftSigmaEquiv_inr,
      compGraftEquiv_inl_same]
    simp [ρ, e₀]
  · simp [ρ, compGraftEquiv_inr]

/-- Canonical symmetry bijection between nested grafting index sets for parallel partial
composition at distinct outer slots `i₁ ≠ i₂` in `I`. -/
def graftCommEquiv {I : Type} {i₁ i₂ : I} (hne : i₁ ≠ i₂) (J₁ J₂ : Type) :
    GraftIndex (GraftIndex I i₁ J₁) (.inl ⟨i₂, hne.symm⟩) J₂ ≃
      GraftIndex (GraftIndex I i₂ J₂) (.inl ⟨i₁, hne⟩) J₁ where
  toFun
    | .inl ⟨.inl ⟨i, hi₁⟩, hi₂⟩ =>
      .inl ⟨.inl ⟨i, fun h ↦ hi₂ (congrArg Sum.inl (Subtype.ext h))⟩,
        fun h ↦ hi₁ (Subtype.mk.inj (Sum.inl.inj h))⟩
    | .inl ⟨.inr j₁, _⟩ => .inr j₁
    | .inr j₂ => .inl ⟨.inr j₂, Sum.inr_ne_inl⟩
  invFun
    | .inl ⟨.inl ⟨i, hi₂⟩, hi₁⟩ =>
      .inl ⟨.inl ⟨i, fun h ↦ hi₁ (congrArg Sum.inl (Subtype.ext h))⟩,
        fun h ↦ hi₂ (Subtype.mk.inj (Sum.inl.inj h))⟩
    | .inl ⟨.inr j₂, _⟩ => .inr j₂
    | .inr j₁ => .inl ⟨.inr j₁, Sum.inr_ne_inl⟩
  left_inv
    | .inl ⟨.inl _, _⟩ => rfl
    | .inl ⟨.inr _, _⟩ => rfl
    | .inr _ => rfl
  right_inv
    | .inl ⟨.inl _, _⟩ => rfl
    | .inl ⟨.inr _, _⟩ => rfl
    | .inr _ => rfl

/-- Evaluation of `graftCommEquiv` on an outer slot `i` distinct from both `i₁` and `i₂`. -/
@[simp, grind =]
lemma graftCommEquiv_inl_inl {I : Type} {i₁ i₂ : I} (hne : i₁ ≠ i₂) (J₁ J₂ : Type)
    (i : { i : I // i ≠ i₁ })
    (hi₂ : (Sum.inl i : GraftIndex I i₁ J₁) ≠ .inl ⟨i₂, hne.symm⟩) :
    graftCommEquiv hne J₁ J₂ (Sum.inl ⟨Sum.inl i, hi₂⟩) =
      .inl ⟨.inl ⟨i.val, fun h ↦ hi₂ (congrArg Sum.inl (Subtype.ext h))⟩,
        fun h ↦ i.property (Subtype.mk.inj (Sum.inl.inj h))⟩ := rfl

/-- Evaluation of `graftCommEquiv` on a slot `j₁ : J₁` grafted at `i₁`. -/
@[simp, grind =]
lemma graftCommEquiv_inl_inr {I : Type} {i₁ i₂ : I} (hne : i₁ ≠ i₂) (J₁ J₂ : Type)
    (j₁ : J₁) (hj₁ : (Sum.inr j₁ : GraftIndex I i₁ J₁) ≠ .inl ⟨i₂, hne.symm⟩) :
    graftCommEquiv hne J₁ J₂ (Sum.inl ⟨Sum.inr j₁, hj₁⟩) = .inr j₁ := rfl

/-- Evaluation of `graftCommEquiv` on a slot `j₂ : J₂` grafted at `i₂`. -/
@[simp, grind =]
lemma graftCommEquiv_inr {I : Type} {i₁ i₂ : I} (hne : i₁ ≠ i₂) (J₁ J₂ : Type) (j₂ : J₂) :
    graftCommEquiv hne J₁ J₂ (Sum.inr j₂) = .inl ⟨.inr j₂, Sum.inr_ne_inl⟩ := rfl

/-- The inverse of `graftCommEquiv hne J₁ J₂` is `graftCommEquiv hne.symm J₂ J₁`. -/
@[simp, grind =]
lemma graftCommEquiv_symm {I : Type} {i₁ i₂ : I} (hne : i₁ ≠ i₂) (J₁ J₂ : Type) :
    (graftCommEquiv hne J₁ J₂).symm = graftCommEquiv hne.symm J₂ J₁ := by
  ext x; rcases x with ⟨⟨_, _⟩ | _, _⟩ | _ <;> rfl

private noncomputable def twoSlotType {I : Type} (i₁ i₂ : I) (J₁ J₂ : Type) (i : I) : Type := by
  classical exact if i = i₁ then J₁ else if i = i₂ then J₂ else PUnit

private instance instFiniteTwoSlotType {I : Type} (i₁ i₂ : I) (J₁ J₂ : Type)
    [Finite J₁] [Finite J₂] (i : I) : Finite (twoSlotType i₁ i₂ J₁ J₂ i) := by
  classical dsimp only [twoSlotType]; split_ifs <;> infer_instance

private noncomputable def twoSlotEquivFirst {I : Type} {i₁ i₂ i : I} (h₁ : i = i₁)
    (J₁ J₂ : Type) : twoSlotType i₁ i₂ J₁ J₂ i ≃ J₁ := by
  classical exact Equiv.cast (by simp [twoSlotType, h₁])

private noncomputable def twoSlotEquivSecond {I : Type} {i₁ i₂ i : I} (hne : i₁ ≠ i₂)
    (h₂ : i = i₂) (J₁ J₂ : Type) : twoSlotType i₁ i₂ J₁ J₂ i ≃ J₂ := by
  classical exact Equiv.cast (by simp [twoSlotType, h₂, hne.symm])

private noncomputable def twoSlotEquivRest {I : Type} {i₁ i₂ i : I} (h₁ : i ≠ i₁)
    (h₂ : i ≠ i₂) (J₁ J₂ : Type) : twoSlotType i₁ i₂ J₁ J₂ i ≃ PUnit := by
  classical exact Equiv.cast (by simp [twoSlotType, h₁, h₂])

private noncomputable def twoSlotFamily (O : Operad.{v}) {I J₁ J₂ : Type}
    [Finite J₁] [Finite J₂] {i₁ i₂ : I} (hne : i₁ ≠ i₂) (φ₁ : O.Op J₁) (φ₂ : O.Op J₂)
    (i : I) : O.Op (twoSlotType i₁ i₂ J₁ J₂ i) := by
  classical
  exact if h₁ : i = i₁ then O.reindex (twoSlotEquivFirst h₁ J₁ J₂) φ₁
  else if h₂ : i = i₂ then O.reindex (twoSlotEquivSecond hne h₂ J₁ J₂) φ₂
  else O.reindex (twoSlotEquivRest h₁ h₂ J₁ J₂) O.unit

private noncomputable def twoSlotSigmaEquiv {I : Type} {i₁ i₂ : I} (hne : i₁ ≠ i₂)
    (J₁ J₂ : Type) :
    GraftIndex (GraftIndex I i₁ J₁) (.inl ⟨i₂, hne.symm⟩) J₂ ≃
      Σ i : I, twoSlotType i₁ i₂ J₁ J₂ i where
  toFun
    | .inl ⟨.inl ⟨i, hi₁⟩, hi₂⟩ =>
      ⟨i, (twoSlotEquivRest hi₁ (fun h ↦ hi₂ (congrArg Sum.inl (Subtype.ext h))) J₁ J₂).symm
        PUnit.unit⟩
    | .inl ⟨.inr j₁, _⟩ => ⟨i₁, (twoSlotEquivFirst rfl J₁ J₂).symm j₁⟩
    | .inr j₂ => ⟨i₂, (twoSlotEquivSecond hne rfl J₁ J₂).symm j₂⟩
  invFun p := by
    classical
    exact if h₁ : p.1 = i₁ then .inl ⟨.inr (twoSlotEquivFirst h₁ J₁ J₂ p.2), Sum.inr_ne_inl⟩
    else if h₂ : p.1 = i₂ then .inr (twoSlotEquivSecond hne h₂ J₁ J₂ p.2)
    else .inl ⟨.inl ⟨p.1, h₁⟩, fun h ↦ h₂ (Subtype.mk.inj (Sum.inl.inj h))⟩
  left_inv x := by
    classical
    rcases x with ⟨⟨i, hi₁⟩ | j₁, hi₂⟩ | j₂
    · have hi₂' : i ≠ i₂ := fun h ↦ hi₂ (congrArg Sum.inl (Subtype.ext h))
      simp [hi₁, hi₂']
    · simp
    · simp [hne.symm]
  right_inv := by
    classical
    rintro ⟨i, x⟩
    by_cases h₁ : i = i₁
    · subst h₁; simp
    · by_cases h₂ : i = i₂
      · subst h₂; simp [h₁]
      · simp only [h₁, h₂, ↓reduceDIte]
        exact Sigma.ext rfl (heq_of_eq ((twoSlotEquivRest h₁ h₂ J₁ J₂).injective
          (Subsingleton.elim _ _)))

private lemma partialComp_partialComp_inl (O : Operad.{v}) {I J₁ J₂ : Type}
    [Finite I] [Finite J₁] [Finite J₂] (θ : O.Op I) {i₁ i₂ : I} (hne : i₁ ≠ i₂)
    (φ₁ : O.Op J₁) (φ₂ : O.Op J₂) :
    O.partialComp (O.partialComp θ i₁ φ₁) (.inl ⟨i₂, hne.symm⟩) φ₂ =
      O.reindex (twoSlotSigmaEquiv hne J₁ J₂) (O.comp θ (twoSlotFamily O hne φ₁ φ₂)) := by
  classical
  let e₂ : partialCompSlot I i₁ J₁ i₂ ≃ PUnit := partialCompSlotEquivOfNe hne.symm J₁
  let s₂ : partialCompSlot I i₁ J₁ i₂ := e₂.symm PUnit.unit
  have hs₂ : e₂ s₂ = PUnit.unit := Subsingleton.elim _ _
  have hpt : graftSigmaEquiv I i₁ J₁ (.inl ⟨i₂, hne.symm⟩) = ⟨i₂, s₂⟩ := rfl
  have hstep1 := O.partialComp_reindex (graftSigmaEquiv I i₁ J₁)
    (O.comp θ (partialCompFamily O i₁ φ₁)) hpt (Equiv.refl J₂) φ₂
  rw [O.reindex_refl, ← O.partialComp_def θ i₁ φ₁] at hstep1
  rw [hstep1, partialComp_comp]
  let ρ : ∀ i : I, compGraftSlot (partialCompSlot I i₁ J₁) i₂ s₂ J₂ i ≃
      twoSlotType i₁ i₂ J₁ J₂ i := fun i ↦
    if h₂ : i = i₂ then
      (((compGraftSlotEquivOfEq h₂ s₂ J₂).trans (graftReindex e₂ hs₂ (Equiv.refl J₂))).trans
        (punitGraftEquiv J₂)).trans (twoSlotEquivSecond hne h₂ J₁ J₂).symm
    else if h₁ : i = i₁ then
      ((compGraftSlotEquivOfNe h₂ s₂ J₂).trans (partialCompSlotEquivOfEq h₁ J₁)).trans
        (twoSlotEquivFirst h₁ J₁ J₂).symm
    else
      ((compGraftSlotEquivOfNe h₂ s₂ J₂).trans (partialCompSlotEquivOfNe h₁ J₁)).trans
        (twoSlotEquivRest h₁ h₂ J₁ J₂).symm
  have hfam : ∀ i : I, compGraftFamily O (partialCompFamily O i₁ φ₁) i₂ s₂ φ₂ i =
      O.reindex (ρ i) (twoSlotFamily O hne φ₁ φ₂ i) := by
    intro i; by_cases h₂ : i = i₂
    · subst h₂
      have hmid := O.partialComp_reindex e₂ O.unit hs₂ (Equiv.refl J₂) φ₂
      rw [O.reindex_refl, ← partialCompFamily_of_ne O hne.symm φ₁, O.unit_partialComp,
        ← O.reindex_trans] at hmid
      simp only [compGraftFamily, twoSlotFamily, ρ, hne.symm, ↓reduceDIte]
      rw [hmid, ← O.reindex_trans, ← O.reindex_trans]
      exact O.reindex_congr (fun _ ↦ by simp) _
    · by_cases h₁ : i = i₁
      · subst h₁
        simp only [compGraftFamily, twoSlotFamily, ρ, h₂, ↓reduceDIte, partialCompFamily_self,
          ← O.reindex_trans]
        exact O.reindex_congr (fun _ ↦ by simp) _
      · simp only [compGraftFamily, twoSlotFamily, ρ, h₁, h₂, ↓reduceDIte,
          partialCompFamily_of_ne O h₁, ← O.reindex_trans]
        exact O.reindex_congr (fun _ ↦ by simp) _
  rw [funext hfam, O.comp_reindex, ← O.reindex_trans, ← O.reindex_trans]
  refine O.reindex_congr (fun x ↦ ?_) _
  rcases x with ⟨⟨i, hi₁⟩ | j₁, hi₂⟩ | j₂
  · have hi₂' : i ≠ i₂ := fun h ↦ hi₂ (congrArg Sum.inl (Subtype.ext h))
    simp only [Equiv.trans_apply, graftReindex_inl, graftSigmaEquiv_inl,
      compGraftEquiv_inl_of_ne (partialCompSlot I i₁ J₁) hi₂']
    simp [twoSlotSigmaEquiv, ρ, hi₁, hi₂']
  · simp only [Equiv.trans_apply, graftReindex_inl, graftSigmaEquiv_inr,
      compGraftEquiv_inl_of_ne (partialCompSlot I i₁ J₁) hne]
    simp [twoSlotSigmaEquiv, ρ, hne]
  · simp [twoSlotSigmaEquiv, ρ, compGraftEquiv_inr]

/-- Parallel commutativity of partial composition at distinct outer slots `i₁ ≠ i₂` in `I`. -/
theorem partialComp_comm (O : Operad.{v}) {I J₁ J₂ : Type} [Finite I] [Finite J₁] [Finite J₂]
    (θ : O.Op I) {i₁ i₂ : I} (hne : i₁ ≠ i₂) (φ₁ : O.Op J₁) (φ₂ : O.Op J₂) :
    O.partialComp (O.partialComp θ i₁ φ₁) (.inl ⟨i₂, hne.symm⟩) φ₂ =
      O.reindex (graftCommEquiv hne J₁ J₂)
        (O.partialComp (O.partialComp θ i₂ φ₂) (.inl ⟨i₁, hne⟩) φ₁) := by
  classical
  rw [partialComp_partialComp_inl O θ hne φ₁ φ₂,
    partialComp_partialComp_inl O θ hne.symm φ₂ φ₁]
  let τ : ∀ i : I, twoSlotType i₁ i₂ J₁ J₂ i ≃ twoSlotType i₂ i₁ J₂ J₁ i := fun i ↦
    if h₁ : i = i₁ then
      (twoSlotEquivFirst h₁ J₁ J₂).trans (twoSlotEquivSecond hne.symm h₁ J₂ J₁).symm
    else if h₂ : i = i₂ then
      (twoSlotEquivSecond hne h₂ J₁ J₂).trans (twoSlotEquivFirst h₂ J₂ J₁).symm
    else
      (twoSlotEquivRest h₁ h₂ J₁ J₂).trans (twoSlotEquivRest h₂ h₁ J₂ J₁).symm
  have hfam : ∀ i : I, twoSlotFamily O hne φ₁ φ₂ i =
      O.reindex (τ i) (twoSlotFamily O hne.symm φ₂ φ₁ i) := by
    intro i; by_cases h₁ : i = i₁
    · subst h₁
      simp only [twoSlotFamily, τ, hne, ↓reduceDIte, ← O.reindex_trans]
      exact O.reindex_congr (fun _ ↦ by simp) _
    · by_cases h₂ : i = i₂
      · subst h₂
        simp only [twoSlotFamily, τ, h₁, ↓reduceDIte, ← O.reindex_trans]
        exact O.reindex_congr (fun _ ↦ by simp) _
      · simp only [twoSlotFamily, τ, h₁, h₂, ↓reduceDIte, ← O.reindex_trans]
        exact O.reindex_congr (fun _ ↦ by simp) _
  rw [funext hfam, O.comp_reindex, ← O.reindex_trans, ← O.reindex_trans]
  refine O.reindex_congr (fun x ↦ ?_) _
  rcases x with ⟨⟨i, hi₁⟩ | j₁, hi₂⟩ | j₂
  · have hi₂' : i ≠ i₂ := fun h ↦ hi₂ (congrArg Sum.inl (Subtype.ext h))
    simp only [twoSlotSigmaEquiv, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
      τ, hi₁, hi₂', ↓reduceDIte, Equiv.apply_symm_apply, graftCommEquiv_inl_inl]
  · simp only [twoSlotSigmaEquiv, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
      τ, ↓reduceDIte, Equiv.apply_symm_apply, graftCommEquiv_inl_inr]
  · simp only [twoSlotSigmaEquiv, Equiv.coe_fn_mk, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
      τ, hne.symm, ↓reduceDIte, Equiv.apply_symm_apply, graftCommEquiv_inr]

end PartialComposition

end Operad

end CategoryTheory
