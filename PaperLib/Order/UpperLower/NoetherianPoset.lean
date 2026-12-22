module

public import PaperLib.Order.UpperLower.Antichain
public import Mathlib.Order.Ideal
public import Mathlib.Order.WellQuasiOrder

/-!
# Birkhoff Poset Ideals, Noetherian Posets, Dual Well-Quasi-Ordering, and Finite Posets

This module develops the general order-theoretic theory of bundled Birkhoff poset ideals
(`Order.PosetIdeal P`, i.e., nonempty lower sets without any upward-directedness requirement,
distinct from Mathlib's upward-directed `Order.Ideal P`), Noetherian preorders and posets
(`Order.IsNoetherianPoset P`), equivalences with finite generation, dual well-quasi-ordering,
elementwise chain conditions plus finite antichains, and descending subsequence extraction, behavior
under functorial operations and order refinements, the characterization of finite partially ordered
sets via both chain conditions on ideals, and `[Nontrivial]` separation witnesses:

1. **Bundled Birkhoff poset ideals (
 )** — `Order.PosetIdeal P` packages a bundled
   `LowerSet P` together with nonemptiness, equipped with `SetLike`, inclusion `PartialOrder`,
   `SemilatticeSup`, nonempty indexed joins `Order.PosetIdeal.iSup`, principal ideals
   `Order.PosetIdeal.principal` (`Order.PosetIdeal.principalOrderEmbedding`), finite generation
   (`Order.PosetIdeal.spanFinset`, `Order.PosetIdeal.IsFG`), bridges to `Order.Ideal`, and canonical
   order embeddings/isomorphisms `Order.PosetIdeal.toLowerSetOrderEmbedding`,
   `Order.PosetIdeal.orderIsoLowerSetNeBot`, `Order.PosetIdeal.withBotOrderIsoLowerSet`, and
   `LowerSet.dualOrderIso`.
2. **Noetherian posets and six-way equivalences** —
   `Order.IsNoetherianPoset P` (`WellFoundedGT (Order.PosetIdeal P)`) is proved equivalent on any
   preorder to `WellFoundedGT (LowerSet P)`, to finite generation of all poset ideals / lower sets,
   to `WellQuasiOrderedLE Pᵒᵈ`, to `WellFoundedGT P` together with finiteness of all antichains,
   and to descending subsequence extraction (`∀ x: ℕ → P, ∃ ν: ℕ → ℕ, StrictMono ν ∧ ∀ i < j,
   x (ν j) ≤ x (ν i)`), specializing on partial orders to finite maximal-antichain generation and on
   linear orders to `WellFoundedGT P`.
3. **Functoriality, product/sum closure, and order refinement
** — Preservation of
   `Order.IsNoetherianPoset` along finite carriers, order embeddings, order isomorphisms, subtypes,
   surjective monotone maps, products, finite `Pi` types, disjoint sums, and order refinements
   `≤₁ → ≤₂` (`Order.PosetIdeal.mapOfLEImp`, `Order.IsNoetherianPoset.of_le_imp`,
   `Order.IsNoetherianPoset.of_lt_imp_le`, `Order.IsNoetherianPoset.wellFoundedGT_of_le_imp`,
   `Order.IsNoetherianPoset.exists_maximal_of_le_imp`).
4. **Both chain conditions on ideals characterize finite posets
** — On any partially ordered set `P`,
   `WellFoundedGT (Order.PosetIdeal P) ∧ WellFoundedLT (Order.PosetIdeal P)`,
   `WellFoundedGT (LowerSet P) ∧ WellFoundedLT (LowerSet P)`, and
   `Order.IsNoetherianPoset P ∧ Order.IsNoetherianPoset Pᵒᵈ` are all equivalent to `Finite P`.
5. **Nontrivial witnesses and sharpness counterexamples**
   — Positive and negative witnesses on `ℕᵒᵈ`, `ℕ`, `Bool`, `Bool × Bool`, and the discrete
   antichain `Order.DiscreteAntichain α` (separating `WellFoundedGT P` and `WellFoundedLT P` from
   `Order.IsNoetherianPoset P` and refuting refinement preservation of `WellFoundedGT` without
   ideal Noetherianity).

## Main declarations

- `Order.PosetIdeal`, `Order.PosetIdeal.ofSet`, `Order.Ideal.toPosetIdeal`,
  `Order.PosetIdeal.orderIsoIdeal`
- `Order.PosetIdeal.toLowerSetOrderEmbedding`, `Order.PosetIdeal.orderIsoLowerSetNeBot`,
  `Order.PosetIdeal.withBotOrderIsoLowerSet`, `LowerSet.dualOrderIso`,
  `Order.PosetIdeal.wellFoundedGT_iff_wellFoundedGT_lowerSet`,
  `Order.PosetIdeal.wellFoundedLT_iff_wellFoundedLT_lowerSet`
- `Order.PosetIdeal.iSup`, `Order.PosetIdeal.principal`,
  `Order.PosetIdeal.principalOrderEmbedding`, `Order.PosetIdeal.spanFinset`,
  `Order.PosetIdeal.IsFG`
- `Order.IsNoetherianPoset`, `Order.isNoetherianPoset_iff`,
  `Order.isNoetherianPoset_iff_wellFoundedGT_lowerSet`,
  `Order.isNoetherianPoset_iff_forall_isFG`,
  `Order.isNoetherianPoset_iff_forall_lowerSet_fg`,
  `Order.isNoetherianPoset_iff_wellQuasiOrderedLE_dual`,
  `Order.isNoetherianPoset_iff_wellFoundedGT_and_antichain_finite`,
  `Order.isNoetherianPoset_iff_forall_seq_exists_strictMono_antitone`,
  `Order.IsNoetherianPoset.exists_strictMono_antitone`
- `OrderEmbedding.isNoetherianPoset`, `OrderIso.isNoetherianPoset_iff`,
  `Subtype.instIsNoetherianPoset`, `Prod.instIsNoetherianPoset`, `Sum.instIsNoetherianPoset`,
  `Pi.instIsNoetherianPoset`, `Order.PosetIdeal.mapOfLEImp`,
  `Order.IsNoetherianPoset.of_le_imp`, `Order.IsNoetherianPoset.of_lt_imp_le`,
  `Order.IsNoetherianPoset.wellFoundedGT_of_le_imp`,
  `Order.IsNoetherianPoset.exists_maximal_of_le_imp`
- `Order.isNoetherianPoset_dual_iff_wellFoundedLT_posetIdeal`,
  `Order.isNoetherianPoset_and_dual_iff_finite`,
  `Order.PosetIdeal.wellFoundedGT_and_wellFoundedLT_iff_finite`,
  `LowerSet.wellFoundedGT_and_wellFoundedLT_iff_finite`
- `Order.DiscreteAntichain`, `Order.DiscreteAntichain.isNoetherianPoset_iff_finite`,
  `Order.not_isNoetherianPoset_discreteAntichain_nat`,
  `Order.exists_nontrivial_wellFoundedGT_not_isNoetherianPoset`,
  `Order.DiscreteAntichain.le_imp_nat_not_wellFoundedGT`
-/

@[expose] public section

open OrderDual Set

/-! ### Dual Order Isomorphism on Bundled Lower Sets -/

namespace LowerSet

section LE

variable {P : Type*} [LE P]

/-- Set complementation composed with `OrderDual` defines an order isomorphism
`LowerSet Pᵒᵈ ≃o (LowerSet P)ᵒᵈ` sending `L ↦ toDual ⟨(toDual ⁻¹' L)ᶜ, ...⟩`. -/
def dualOrderIso : LowerSet Pᵒᵈ ≃o (LowerSet P)ᵒᵈ where
  toFun L := toDual
    ⟨(toDual ⁻¹' (L : Set Pᵒᵈ))ᶜ, (isUpperSet_preimage_toDual_iff.mpr L.lower).compl⟩
  invFun M := ⟨(ofDual ⁻¹' ((ofDual M : LowerSet P) : Set P))ᶜ,
    (isUpperSet_preimage_ofDual_iff.mpr (ofDual M).lower).compl⟩
  left_inv L := by ext; simp
  right_inv M := ofDual_inj.mp (by ext; simp)
  map_rel_iff' := compl_subset_compl

lemma dualOrderIso_def (L : LowerSet Pᵒᵈ) :
    dualOrderIso L = toDual
      ⟨(toDual ⁻¹' (L : Set Pᵒᵈ))ᶜ, (isUpperSet_preimage_toDual_iff.mpr L.lower).compl⟩ := rfl

@[simp, grind =] lemma mem_ofDual_dualOrderIso_iff {L : LowerSet Pᵒᵈ} {x : P} :
    x ∈ (ofDual (dualOrderIso L) : LowerSet P) ↔ toDual x ∉ L := Iff.rfl

@[simp, grind =] lemma mem_dualOrderIso_symm_iff {M : (LowerSet P)ᵒᵈ} {x : Pᵒᵈ} :
    x ∈ dualOrderIso.symm M ↔ ofDual x ∉ (ofDual M : LowerSet P) := Iff.rfl

/-- `LowerSet Pᵒᵈ` satisfies `WellFoundedGT` if and only if `LowerSet P` satisfies
`WellFoundedLT`. -/
theorem wellFoundedGT_dual_iff_wellFoundedLT :
    WellFoundedGT (LowerSet Pᵒᵈ) ↔ WellFoundedLT (LowerSet P) :=
  ⟨fun _ ↦ dualOrderIso.symm.toOrderEmbedding.dual.wellFoundedLT,
    fun _ ↦ dualOrderIso.toOrderEmbedding.wellFoundedGT⟩

end LE

end LowerSet

/-! ### Bundled Birkhoff Poset Ideals -/

namespace Order

/-- Bundled Birkhoff poset ideal of a type `P` equipped with `≤`: a nonempty lower set of `P`
(with no upward-directedness requirement, in contrast to `Order.Ideal P`). -/
structure PosetIdeal (P : Type*) [LE P] where
  /-- The underlying bundled lower set of the poset ideal. -/
  toLowerSet : LowerSet P
  /-- Nonemptiness of the underlying lower set. -/
  nonempty' : (toLowerSet : Set P).Nonempty

/-- Every upward-directed `Order.Ideal P` is in particular a Birkhoff `Order.PosetIdeal P`. -/
def Ideal.toPosetIdeal {P : Type*} [LE P] (I : Ideal P) : PosetIdeal P :=
  ⟨I.toLowerSet, I.nonempty⟩

namespace Ideal
lemma toPosetIdeal_def {P : Type*} [LE P] (I : Ideal P) :
    I.toPosetIdeal = ⟨I.toLowerSet, I.nonempty⟩ := rfl
end Ideal

namespace PosetIdeal

section LE

variable {P : Type*} [LE P]

/-- `Order.PosetIdeal.toLowerSet` is injective. -/
theorem toLowerSet_injective : Function.Injective (toLowerSet : PosetIdeal P → LowerSet P) :=
  fun I J h ↦ by cases I; cases J; congr

/-- Coercion from `Order.PosetIdeal P` to subsets `Set P`. -/
instance instSetLike : SetLike (PosetIdeal P) P where
  coe I := (I.toLowerSet : Set P)
  coe_injective _ _ h := toLowerSet_injective (SetLike.coe_injective h)

/-- Extensionality for `Order.PosetIdeal P` via elementwise membership. -/
@[ext] theorem ext {I J : PosetIdeal P} (h : ∀ x, x ∈ I ↔ x ∈ J) : I = J := SetLike.ext h

@[simp] lemma coe_toLowerSet (I : PosetIdeal P) : (I.toLowerSet : Set P) = I := rfl

@[simp, grind =] lemma mem_toLowerSet {I : PosetIdeal P} {x : P} : x ∈ I.toLowerSet ↔ x ∈ I :=
  Iff.rfl

@[simp] lemma toLowerSet_inj {I J : PosetIdeal P} : I.toLowerSet = J.toLowerSet ↔ I = J :=
  toLowerSet_injective.eq_iff

@[simp] lemma coe_mk (L : LowerSet P) (hL : (L : Set P).Nonempty) :
    ((⟨L, hL⟩ : PosetIdeal P) : Set P) = L := rfl

@[simp, grind =] lemma mem_mk {L : LowerSet P} (hL : (L : Set P).Nonempty) {x : P} :
    x ∈ (⟨L, hL⟩ : PosetIdeal P) ↔ x ∈ L := Iff.rfl

/-- Construct an `Order.PosetIdeal P` directly from a subset `s : Set P` that is a nonempty lower
set. -/
def ofSet (s : Set P) (hs : IsLowerSet s) (hne : s.Nonempty) : PosetIdeal P := ⟨⟨s, hs⟩, hne⟩

lemma ofSet_def (s : Set P) (hs : IsLowerSet s) (hne : s.Nonempty) :
    ofSet s hs hne = ⟨⟨s, hs⟩, hne⟩ := rfl

@[simp, norm_cast] lemma coe_ofSet (s : Set P) (hs : IsLowerSet s) (hne : s.Nonempty) :
    (ofSet s hs hne : Set P) = s := rfl

@[simp, grind =] lemma mem_ofSet {s : Set P} {hs : IsLowerSet s} {hne : s.Nonempty} {x : P} :
    x ∈ ofSet s hs hne ↔ x ∈ s := Iff.rfl

@[simp] lemma toLowerSet_ofSet (s : Set P) (hs : IsLowerSet s) (hne : s.Nonempty) :
    (ofSet s hs hne).toLowerSet = ⟨s, hs⟩ := rfl

@[simp] lemma coe_toPosetIdeal (I : Ideal P) : (I.toPosetIdeal : Set P) = I := rfl

@[simp, grind =] lemma mem_toPosetIdeal_iff {I : Ideal P} {x : P} :
    x ∈ I.toPosetIdeal ↔ x ∈ I := Iff.rfl

/-- Every `Order.PosetIdeal P` has a nonempty underlying set. -/
@[simp] protected theorem nonempty (I : PosetIdeal P) : (I : Set P).Nonempty := I.nonempty'

/-- Every `Order.PosetIdeal P` has a downward-closed underlying set. -/
@[simp] protected theorem isLowerSet (I : PosetIdeal P) : IsLowerSet (I : Set P) :=
  I.toLowerSet.lower

/-- Downward closure of membership in an `Order.PosetIdeal P`. -/
theorem mem_of_le {I : PosetIdeal P} {x y : P} (hxy : x ≤ y) (hy : y ∈ I) : x ∈ I :=
  I.isLowerSet hxy hy

@[simp] lemma toLowerSet_ne_bot (I : PosetIdeal P) : I.toLowerSet ≠ ⊥ :=
  LowerSet.coe_nonempty.mp I.nonempty

@[simp] lemma coe_ne_empty (I : PosetIdeal P) : (I : Set P) ≠ ∅ := I.nonempty.ne_empty

/-- Inclusion partial order on `Order.PosetIdeal P` inherited from `Set P`. -/
instance instPartialOrder : PartialOrder (PosetIdeal P) := .ofSetLike (PosetIdeal P)

/-- Order comparison on `Order.PosetIdeal P` is subset inclusion. -/
@[grind =] theorem le_iff_subset {I J : PosetIdeal P} : I ≤ J ↔ (I : Set P) ⊆ J := Iff.rfl

/-- Strict order comparison on `Order.PosetIdeal P` is strict subset inclusion. -/
@[grind =] theorem lt_iff_ssubset {I J : PosetIdeal P} : I < J ↔ (I : Set P) ⊂ J := Iff.rfl

@[simp, grind =] lemma toLowerSet_le_iff {I J : PosetIdeal P} :
    I.toLowerSet ≤ J.toLowerSet ↔ I ≤ J := Iff.rfl

@[simp, grind =] lemma toLowerSet_lt_iff {I J : PosetIdeal P} :
    I.toLowerSet < J.toLowerSet ↔ I < J := Iff.rfl

/-- Binary union equips `Order.PosetIdeal P` with a supremum operation. -/
instance instMax : Max (PosetIdeal P) where
  max I J := ⟨I.toLowerSet ⊔ J.toLowerSet, I.nonempty.mono subset_union_left⟩

lemma sup_def (I J : PosetIdeal P) :
    I ⊔ J = ⟨I.toLowerSet ⊔ J.toLowerSet, I.nonempty.mono subset_union_left⟩ := rfl

@[simp, norm_cast, grind =] lemma coe_sup (I J : PosetIdeal P) :
    (↑(I ⊔ J) : Set P) = (I : Set P) ∪ J := rfl

@[simp, grind =] lemma mem_sup_iff {I J : PosetIdeal P} {x : P} :
    x ∈ I ⊔ J ↔ x ∈ I ∨ x ∈ J := Iff.rfl

@[simp] lemma toLowerSet_sup (I J : PosetIdeal P) :
    (I ⊔ J).toLowerSet = I.toLowerSet ⊔ J.toLowerSet := rfl

/-- `Order.PosetIdeal P` forms a join-semilattice under subset inclusion and binary union. -/
instance instSemilatticeSup : SemilatticeSup (PosetIdeal P) :=
  toLowerSet_injective.semilatticeSup toLowerSet .rfl .rfl fun _ _ ↦ rfl

/-- Nonempty indexed join `⋃ i, f i` of `f : ι → Order.PosetIdeal P` over `[Nonempty ι]`. -/
def iSup {ι : Sort*} [Nonempty ι] (f : ι → PosetIdeal P) : PosetIdeal P :=
  ⟨⨆ i, (f i).toLowerSet,
    let ⟨i₀⟩ := ‹Nonempty ι›
    (f i₀).nonempty.mono (by
      rw [LowerSet.coe_iSup]
      exact subset_iUnion (fun i ↦ (f i : Set P)) i₀)⟩

lemma iSup_def {ι : Sort*} [Nonempty ι] (f : ι → PosetIdeal P) :
    (PosetIdeal.iSup f).toLowerSet = ⨆ i, (f i).toLowerSet := rfl

@[simp] lemma toLowerSet_iSup {ι : Sort*} [Nonempty ι] (f : ι → PosetIdeal P) :
    (PosetIdeal.iSup f).toLowerSet = ⨆ i, (f i).toLowerSet := rfl

@[simp, norm_cast, grind =] lemma coe_iSup {ι : Sort*} [Nonempty ι] (f : ι → PosetIdeal P) :
    (PosetIdeal.iSup f : Set P) = ⋃ i, (f i : Set P) := by
  rw [← coe_toLowerSet, toLowerSet_iSup, LowerSet.coe_iSup]; rfl

@[simp, grind =] lemma mem_iSup_iff {ι : Sort*} [Nonempty ι] {f : ι → PosetIdeal P} {x : P} :
    x ∈ PosetIdeal.iSup f ↔ ∃ i, x ∈ f i := by
  rw [← mem_toLowerSet, toLowerSet_iSup, LowerSet.mem_iSup_iff]; rfl

/-- Each `f i` is contained in `Order.PosetIdeal.iSup f`. -/
theorem le_iSup {ι : Sort*} [Nonempty ι] (f : ι → PosetIdeal P) (i : ι) :
    f i ≤ PosetIdeal.iSup f := by
  rw [← toLowerSet_le_iff, toLowerSet_iSup]
  exact _root_.le_iSup (fun j ↦ (f j).toLowerSet) i

/-- Universal property of `Order.PosetIdeal.iSup f`. -/
@[simp] theorem iSup_le_iff {ι : Sort*} [Nonempty ι] {f : ι → PosetIdeal P} {J : PosetIdeal P} :
    PosetIdeal.iSup f ≤ J ↔ ∀ i, f i ≤ J := by
  rw [← toLowerSet_le_iff, toLowerSet_iSup, _root_.iSup_le_iff]; rfl

/-- `Order.PosetIdeal.iSup f` is the least upper bound of `Set.range f` in `Order.PosetIdeal P`. -/
theorem isLUB_iSup {ι : Sort*} [Nonempty ι] (f : ι → PosetIdeal P) :
    IsLUB (Set.range f) (PosetIdeal.iSup f) :=
  ⟨forall_mem_range.mpr (le_iSup f), fun _ hJ ↦ iSup_le_iff.mpr (forall_mem_range.mp hJ)⟩

/-- On any nonempty carrier `[Nonempty P]`, `Set.univ` is the greatest poset ideal `⊤`. -/
instance instOrderTop [Nonempty P] : OrderTop (PosetIdeal P) where
  top := ⟨⊤, univ_nonempty⟩
  le_top _ _ _ := trivial

@[simp, norm_cast] lemma coe_top [Nonempty P] : ((⊤ : PosetIdeal P) : Set P) = univ := rfl

@[simp] lemma toLowerSet_top [Nonempty P] : (⊤ : PosetIdeal P).toLowerSet = ⊤ := rfl

@[simp] lemma mem_top [Nonempty P] (x : P) : x ∈ (⊤ : PosetIdeal P) := trivial

/-- Canonical order embedding `Order.PosetIdeal P ↪o LowerSet P` via `toLowerSet`. -/
def toLowerSetOrderEmbedding : PosetIdeal P ↪o LowerSet P where
  toFun := toLowerSet
  inj' := toLowerSet_injective
  map_rel_iff' := Iff.rfl

lemma toLowerSetOrderEmbedding_def :
    (toLowerSetOrderEmbedding : PosetIdeal P ↪o LowerSet P) =
      ⟨⟨toLowerSet, toLowerSet_injective⟩, Iff.rfl⟩ := rfl

@[simp, grind =] lemma toLowerSetOrderEmbedding_apply (I : PosetIdeal P) :
    toLowerSetOrderEmbedding I = I.toLowerSet := rfl

/-- Canonical order isomorphism `Order.PosetIdeal P ≃o {L : LowerSet P // L ≠ ⊥}`. -/
def orderIsoLowerSetNeBot : PosetIdeal P ≃o {L : LowerSet P // L ≠ ⊥} where
  toFun I := ⟨I.toLowerSet, I.toLowerSet_ne_bot⟩
  invFun L := ⟨L.val, LowerSet.coe_nonempty.mpr L.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

lemma orderIsoLowerSetNeBot_def (I : PosetIdeal P) :
    orderIsoLowerSetNeBot I = ⟨I.toLowerSet, I.toLowerSet_ne_bot⟩ := rfl

@[simp, grind =] lemma val_orderIsoLowerSetNeBot_apply (I : PosetIdeal P) :
    (orderIsoLowerSetNeBot I).val = I.toLowerSet := rfl

@[simp, grind =] lemma toLowerSet_orderIsoLowerSetNeBot_symm (L : {L : LowerSet P // L ≠ ⊥}) :
    (orderIsoLowerSetNeBot.symm L).toLowerSet = L.val := rfl

/-- Canonical order isomorphism `WithBot (Order.PosetIdeal P) ≃o LowerSet P` sending `⊥ ↦ ⊥` and
`↑I ↦ I.toLowerSet`. -/
noncomputable def withBotOrderIsoLowerSet : WithBot (PosetIdeal P) ≃o LowerSet P where
  toFun
    | ⊥ => ⊥
    | (I : PosetIdeal P) => I.toLowerSet
  invFun L :=
    let _ := Classical.propDecidable (L = ⊥)
    if h : L = ⊥ then ⊥ else (⟨L, LowerSet.coe_nonempty.mpr h⟩ : PosetIdeal P)
  left_inv x := by
    cases x with
    | bot => simp
    | coe I => simp [I.toLowerSet_ne_bot]
  right_inv L := by by_cases h : L = ⊥ <;> simp [h]
  map_rel_iff' {x y} := by
    cases x with
    | bot => simp
    | coe I =>
      cases y with
      | bot => simp [I.toLowerSet_ne_bot]
      | coe J => simp

lemma withBotOrderIsoLowerSet_def (x : WithBot (PosetIdeal P)) :
    withBotOrderIsoLowerSet x = match x with
      | ⊥ => ⊥
      | (I : PosetIdeal P) => I.toLowerSet := rfl

@[simp, grind =] lemma withBotOrderIsoLowerSet_bot :
    withBotOrderIsoLowerSet (⊥ : WithBot (PosetIdeal P)) = ⊥ := rfl

@[simp, grind =] lemma withBotOrderIsoLowerSet_coe (I : PosetIdeal P) :
    withBotOrderIsoLowerSet (I : WithBot (PosetIdeal P)) = I.toLowerSet := rfl

@[grind =] lemma withBotOrderIsoLowerSet_symm_bot :
    (withBotOrderIsoLowerSet (P := P)).symm ⊥ = ⊥ :=
  withBotOrderIsoLowerSet.symm_apply_eq.mpr rfl

@[simp, grind =] lemma withBotOrderIsoLowerSet_symm_toLowerSet (I : PosetIdeal P) :
    withBotOrderIsoLowerSet.symm I.toLowerSet = (I : WithBot (PosetIdeal P)) :=
  withBotOrderIsoLowerSet.symm_apply_apply (I : WithBot (PosetIdeal P))

lemma withBotOrderIsoLowerSet_symm_of_ne_bot {L : LowerSet P} (hL : L ≠ ⊥) :
    withBotOrderIsoLowerSet.symm L = (⟨L, LowerSet.coe_nonempty.mpr hL⟩ : PosetIdeal P) :=
  withBotOrderIsoLowerSet.symm_apply_eq.mpr rfl

/-- `Order.PosetIdeal P` satisfies the ascending chain condition if and only if `LowerSet P`
satisfies the ascending chain condition. -/
theorem wellFoundedGT_iff_wellFoundedGT_lowerSet :
    WellFoundedGT (PosetIdeal P) ↔ WellFoundedGT (LowerSet P) :=
  ⟨fun _ ↦ withBotOrderIsoLowerSet.symm.toOrderEmbedding.wellFoundedGT,
    fun _ ↦ toLowerSetOrderEmbedding.wellFoundedGT⟩

/-- `Order.PosetIdeal P` satisfies the descending chain condition if and only if `LowerSet P`
satisfies the descending chain condition. -/
theorem wellFoundedLT_iff_wellFoundedLT_lowerSet :
    WellFoundedLT (PosetIdeal P) ↔ WellFoundedLT (LowerSet P) :=
  ⟨fun _ ↦ withBotOrderIsoLowerSet.symm.toOrderEmbedding.wellFoundedLT,
    fun _ ↦ toLowerSetOrderEmbedding.wellFoundedLT⟩

end LE

/-! ### Principal Poset Ideals and Finite Generation -/

section Preorder

variable {P : Type*} [Preorder P]

/-- The principal Birkhoff poset ideal `Set.Iic x` generated by an element `x : P` in a preorder. -/
def principal (x : P) : PosetIdeal P := ⟨LowerSet.Iic x, nonempty_Iic⟩

lemma principal_def (x : P) : principal x = ⟨LowerSet.Iic x, nonempty_Iic⟩ := rfl

@[simp, norm_cast, grind =] lemma coe_principal (x : P) : (principal x : Set P) = Iic x := rfl

@[simp] lemma toLowerSet_principal (x : P) : (principal x).toLowerSet = LowerSet.Iic x := rfl

@[simp, grind =] lemma mem_principal_iff {x y : P} : y ∈ principal x ↔ y ≤ x := Iff.rfl

lemma mem_principal_self (x : P) : x ∈ principal x := le_rfl

@[simp, grind =] lemma principal_le_iff {x : P} {I : PosetIdeal P} :
    principal x ≤ I ↔ x ∈ I := LowerSet.Iic_le

/-- `Order.PosetIdeal.principal` is monotone on any preorder. -/
theorem principal_mono : Monotone (principal : P → PosetIdeal P) :=
  fun _ _ h ↦ principal_le_iff.mpr h

/-- `Order.PosetIdeal.principal` is strictly monotone (`x < y → principal x < principal y`) on any
preorder. -/
theorem principal_strictMono : StrictMono (principal : P → PosetIdeal P) :=
  fun _ _ h ↦ LowerSet.Iic_strictMono P h

/-- Every poset ideal `I : Order.PosetIdeal P` is the nonempty indexed join of the principal poset
ideals of its elements. -/
theorem iSup_principal_coe (I : PosetIdeal P) :
    have : Nonempty I := I.nonempty.to_subtype
    PosetIdeal.iSup (fun x : I ↦ principal x.val) = I := by
  have : Nonempty I := I.nonempty.to_subtype
  ext y
  simp only [mem_iSup_iff, mem_principal_iff, Subtype.exists]
  exact ⟨fun ⟨x, hx, hyx⟩ ↦ I.mem_of_le hyx hx, fun hy ↦ ⟨y, hy, le_rfl⟩⟩

/-- When `P` has a least element `⊥`, `principal ⊥` is the least element of `Order.PosetIdeal P`. -/
instance instOrderBot [OrderBot P] : OrderBot (PosetIdeal P) where
  bot := principal ⊥
  bot_le I := by
    obtain ⟨x, hx⟩ := I.nonempty
    exact principal_le_iff.mpr (I.mem_of_le bot_le hx)

@[simp] lemma bot_eq_principal_bot [OrderBot P] : (⊥ : PosetIdeal P) = principal ⊥ := rfl

/-- The Birkhoff poset ideal `lowerClosure (s : Set P)` generated by a nonempty finite set
`s : Finset P`. -/
def spanFinset (s : Finset P) (hs : s.Nonempty) : PosetIdeal P :=
  ⟨lowerClosure (s : Set P), let ⟨x, hx⟩ := hs; ⟨x, subset_lowerClosure hx⟩⟩

lemma spanFinset_def (s : Finset P) (hs : s.Nonempty) :
    spanFinset s hs = ⟨lowerClosure (s : Set P), let ⟨x, hx⟩ := hs; ⟨x, subset_lowerClosure hx⟩⟩ :=
  rfl

@[simp] lemma toLowerSet_spanFinset (s : Finset P) (hs : s.Nonempty) :
    (spanFinset s hs).toLowerSet = lowerClosure (s : Set P) := rfl

lemma coe_spanFinset (s : Finset P) (hs : s.Nonempty) :
    (spanFinset s hs : Set P) = lowerClosure (s : Set P) := rfl

@[simp, grind =] lemma mem_spanFinset_iff {s : Finset P} {hs : s.Nonempty} {x : P} :
    x ∈ spanFinset s hs ↔ ∃ y ∈ s, x ≤ y := mem_lowerClosure

@[simp, grind =] lemma spanFinset_le_iff {s : Finset P} {hs : s.Nonempty} {I : PosetIdeal P} :
    spanFinset s hs ≤ I ↔ (s : Set P) ⊆ I := lowerClosure_le

@[simp] lemma spanFinset_singleton (x : P) :
    spanFinset {x} (Finset.singleton_nonempty x) = principal x := by ext y; simp

/-- A Birkhoff poset ideal `I : Order.PosetIdeal P` is *finitely generated* (`I.IsFG`) if there
exists a nonempty finite set `s : Finset P` whose lower closure equals `I.toLowerSet`. -/
def IsFG (I : PosetIdeal P) : Prop :=
  ∃ s : Finset P, s.Nonempty ∧ lowerClosure (s : Set P) = I.toLowerSet

lemma isFG_def (I : PosetIdeal P) :
    I.IsFG = (∃ s : Finset P, s.Nonempty ∧ lowerClosure (s : Set P) = I.toLowerSet) := rfl

@[simp, grind =] theorem isFG_iff {I : PosetIdeal P} :
    I.IsFG ↔ ∃ s : Finset P, s.Nonempty ∧ lowerClosure (s : Set P) = I.toLowerSet := Iff.rfl

/-- `I.IsFG` holds if and only if `I = spanFinset s hs` for some nonempty `s : Finset P`. -/
theorem isFG_iff_exists_spanFinset {I : PosetIdeal P} :
    I.IsFG ↔ ∃ (s : Finset P) (hs : s.Nonempty), spanFinset s hs = I :=
  ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, toLowerSet_injective h⟩,
    fun ⟨s, hs, h⟩ ↦ ⟨s, hs, congrArg toLowerSet h⟩⟩

/-- Because `I.toLowerSet ≠ ⊥` while `lowerClosure ∅ = ⊥`, `s.Nonempty` is automatic whenever
`lowerClosure (s : Set P) = I.toLowerSet`. -/
theorem isFG_iff_exists_finset_lowerClosure_eq {I : PosetIdeal P} :
    I.IsFG ↔ ∃ s : Finset P, lowerClosure (s : Set P) = I.toLowerSet := by
  refine ⟨fun ⟨s, _, h⟩ ↦ ⟨s, h⟩, fun ⟨s, h⟩ ↦ ⟨s, Finset.ne_empty_iff_nonempty.mp ?_, h⟩⟩
  rintro rfl
  exact I.toLowerSet_ne_bot (by simpa using h.symm)

/-- Every `spanFinset s hs` is finitely generated. -/
theorem isFG_spanFinset (s : Finset P) (hs : s.Nonempty) : (spanFinset s hs).IsFG := ⟨s, hs, rfl⟩

/-- Every principal poset ideal `principal x` is finitely generated. -/
theorem isFG_principal (x : P) : (principal x).IsFG := ⟨{x}, Finset.singleton_nonempty x, by simp⟩

/-- Binary joins of finitely generated poset ideals are finitely generated. -/
theorem IsFG.sup {I J : PosetIdeal P} (hI : I.IsFG) (hJ : J.IsFG) : (I ⊔ J).IsFG := by
  classical
  obtain ⟨s, hs, hIs⟩ := hI
  obtain ⟨t, _, hJt⟩ := hJ
  refine ⟨s ∪ t, hs.mono Finset.subset_union_left, ?_⟩
  rw [Finset.coe_union, lowerClosure_union, hIs, hJt, toLowerSet_sup]

end Preorder

section PartialOrder

variable {P : Type*} [PartialOrder P]

/-- On a partially ordered set, `Order.PosetIdeal.principal` is injective. -/
theorem principal_injective : Function.Injective (principal : P → PosetIdeal P) :=
  fun _ _ h ↦ LowerSet.Iic_injective (congrArg toLowerSet h)

@[simp] lemma principal_inj {x y : P} : principal x = principal y ↔ x = y :=
  principal_injective.eq_iff

/-- Canonical order embedding `P ↪o Order.PosetIdeal P` sending `x ↦ principal x` on any partially
ordered set `P`. -/
def principalOrderEmbedding : P ↪o PosetIdeal P where
  toFun := principal
  inj' := principal_injective
  map_rel_iff' := by simp

lemma principalOrderEmbedding_def :
    (principalOrderEmbedding : P ↪o PosetIdeal P) =
      ⟨⟨principal, principal_injective⟩, by simp⟩ := rfl

@[simp, grind =] lemma principalOrderEmbedding_apply (x : P) :
    principalOrderEmbedding x = principal x := rfl

end PartialOrder

section LinearOrder

variable {P : Type*} [LinearOrder P]

/-- On a linear order `P`, Birkhoff poset ideals coincide order-isomorphically with upward-directed
order ideals `Order.Ideal P`. -/
def orderIsoIdeal : PosetIdeal P ≃o Ideal P where
  toFun I :=
    { toLowerSet := I.toLowerSet
      nonempty' := I.nonempty
      directed' := fun x hx y hy ↦
        (le_total x y).elim (fun h ↦ ⟨y, hy, h, le_rfl⟩) (fun h ↦ ⟨x, hx, le_rfl, h⟩) }
  invFun := Ideal.toPosetIdeal
  left_inv _ := rfl
  right_inv _ := Ideal.ext rfl
  map_rel_iff' := Iff.rfl

@[simp] lemma orderIsoIdeal_symm_apply (I : Ideal P) : orderIsoIdeal.symm I = I.toPosetIdeal := rfl

@[simp] lemma coe_orderIsoIdeal (I : PosetIdeal P) : (orderIsoIdeal I : Set P) = I := rfl

end LinearOrder

end PosetIdeal

/-! ### Noetherian Posets and Six-Way Equivalences -/

/-- A preordered type `P` is a *Noetherian poset* (in the sense of Birkhoff and Krause) if its
bundled Birkhoff poset ideals `Order.PosetIdeal P` satisfy the ascending chain condition
(`WellFoundedGT (Order.PosetIdeal P)`). -/
@[mk_iff]
class IsNoetherianPoset (P : Type*) [Preorder P] : Prop where
  /-- The ascending chain condition on `Order.PosetIdeal P`. -/
  wellFoundedGT_posetIdeal : WellFoundedGT (PosetIdeal P)

attribute [instance] IsNoetherianPoset.wellFoundedGT_posetIdeal
attribute [grind =] isNoetherianPoset_iff

section PreorderEquivalences

variable {P : Type*} [Preorder P]

/-- `Order.IsNoetherianPoset P` holds if and only if `LowerSet P` satisfies the ascending chain
condition (`WellFoundedGT (LowerSet P)`). -/
theorem isNoetherianPoset_iff_wellFoundedGT_lowerSet :
    IsNoetherianPoset P ↔ WellFoundedGT (LowerSet P) :=
  (isNoetherianPoset_iff P).trans PosetIdeal.wellFoundedGT_iff_wellFoundedGT_lowerSet

/-- In a Noetherian preorder `P`, `LowerSet P` satisfies `WellFoundedGT`. -/
instance instWellFoundedGTLowerSetOfIsNoetherianPoset [IsNoetherianPoset P] :
    WellFoundedGT (LowerSet P) :=
  isNoetherianPoset_iff_wellFoundedGT_lowerSet.mp ‹_›

/-- In a Noetherian preorder `P`, `P` itself satisfies the elementwise ascending chain condition
`WellFoundedGT P`. -/
instance (priority := 100) IsNoetherianPoset.to_wellFoundedGT [IsNoetherianPoset P] :
    WellFoundedGT P :=
  PosetIdeal.principal_strictMono.wellFoundedGT

/-- `Order.IsNoetherianPoset P` holds if and only if every lower set `L : LowerSet P` is generated
by a finite set `s : Finset P`. -/
theorem isNoetherianPoset_iff_forall_lowerSet_fg :
    IsNoetherianPoset P ↔ ∀ L : LowerSet P, ∃ s : Finset P, lowerClosure (s : Set P) = L := by
  rw [isNoetherianPoset_iff_wellFoundedGT_lowerSet]
  constructor
  · intro hwf L
    classical
    let S : Set (LowerSet P) := {J | J ≤ L ∧ ∃ s : Finset P, lowerClosure (s : Set P) = J}
    have hSne : S.Nonempty := ⟨⊥, bot_le, ∅, by simp⟩
    obtain ⟨M, ⟨hML, s, hsM⟩, hmax⟩ := exists_maximal_of_wellFoundedGT (· ∈ S) hSne
    refine ⟨s, hsM.trans (le_antisymm hML fun x hxL ↦ ?_)⟩
    by_contra hxM
    have hmem : lowerClosure (↑(insert x s) : Set P) ∈ S := by
      refine ⟨lowerClosure_le.mpr ?_, insert x s, rfl⟩
      rw [Finset.coe_insert, insert_subset_iff]
      exact ⟨hxL, lowerClosure_le.mp (hsM.trans_le hML)⟩
    have hle : M ≤ lowerClosure (↑(insert x s) : Set P) := by
      rw [← hsM]
      exact lowerClosure_mono (Finset.subset_insert x s)
    have hback := hmax hmem hle
    exact hxM (hback (subset_lowerClosure (Finset.mem_insert_self x s)))
  · intro hfg
    rw [wellFoundedGT_iff_monotone_chain_condition]
    intro f
    classical
    obtain ⟨s, hs⟩ := hfg (⨆ n : ℕ, f n)
    have hsub₀ : (s : Set P) ⊆ (⨆ n : ℕ, f n : LowerSet P) := hs ▸ subset_lowerClosure
    have hex : ∀ t : Finset P, (t : Set P) ⊆ (⨆ n : ℕ, f n : LowerSet P) →
        ∃ N : ℕ, (t : Set P) ⊆ f N := by
      intro t
      induction t using Finset.induction with
      | empty => exact fun _ ↦ ⟨0, by simp⟩
      | insert x t _ ih =>
        intro ht
        rw [Finset.coe_insert, insert_subset_iff] at ht
        obtain ⟨N₁, hN₁⟩ := ih ht.2
        obtain ⟨N₂, hN₂⟩ := LowerSet.mem_iSup_iff.mp ht.1
        refine ⟨max N₁ N₂, ?_⟩
        rw [Finset.coe_insert, insert_subset_iff]
        exact ⟨f.monotone (le_max_right N₁ N₂) hN₂,
          hN₁.trans (f.monotone (le_max_left N₁ N₂))⟩
    obtain ⟨N, hN⟩ := hex s hsub₀
    refine ⟨N, fun m hm ↦ le_antisymm (f.monotone hm) ?_⟩
    calc f m ≤ ⨆ k : ℕ, f k := le_iSup f m
      _ = lowerClosure (s : Set P) := hs.symm
      _ ≤ f N := lowerClosure_le.mpr hN

/-- `Order.IsNoetherianPoset P` holds if and only if every Birkhoff poset ideal
`I : Order.PosetIdeal P` is finitely generated (`I.IsFG`). -/
theorem isNoetherianPoset_iff_forall_isFG :
    IsNoetherianPoset P ↔ ∀ I : PosetIdeal P, I.IsFG := by
  rw [isNoetherianPoset_iff_forall_lowerSet_fg]
  constructor
  · intro h I
    exact PosetIdeal.isFG_iff_exists_finset_lowerClosure_eq.mpr (h I.toLowerSet)
  · intro h L
    by_cases hL : L = ⊥
    · exact ⟨∅, by simp [hL]⟩
    · obtain ⟨s, _, hs⟩ := h ⟨L, LowerSet.coe_nonempty.mpr hL⟩
      exact ⟨s, hs⟩

/-- In a Noetherian preorder `P`, every Birkhoff poset ideal `I : Order.PosetIdeal P` is finitely
generated. -/
theorem PosetIdeal.isFG_of_isNoetherianPoset [IsNoetherianPoset P] (I : PosetIdeal P) : I.IsFG :=
  isNoetherianPoset_iff_forall_isFG.mp ‹_› I

/-- `Order.IsNoetherianPoset P` holds if and only if the dual preorder `Pᵒᵈ` is well-quasi-ordered
(`WellQuasiOrderedLE Pᵒᵈ`). -/
theorem isNoetherianPoset_iff_wellQuasiOrderedLE_dual :
    IsNoetherianPoset P ↔ WellQuasiOrderedLE Pᵒᵈ := by
  rw [isNoetherianPoset_iff_wellFoundedGT_lowerSet, wellQuasiOrderedLE_def]
  constructor
  · intro hwf f
    let L : ℕ →o LowerSet P :=
      { toFun := fun n ↦ lowerClosure (ofDual ∘ f '' Iic n)
        monotone' := fun m n hmn ↦ lowerClosure_mono (image_mono (Iic_subset_Iic.mpr hmn)) }
    obtain ⟨m, hm⟩ := wellFoundedGT_iff_monotone_chain_condition.mp hwf L
    have hmem : ofDual (f (m + 1)) ∈ L (m + 1) :=
      subset_lowerClosure ⟨m + 1, mem_Iic.mpr le_rfl, rfl⟩
    rw [← hm (m + 1) (Nat.le_succ m)] at hmem
    obtain ⟨_, ⟨i, hi, rfl⟩, hle⟩ := mem_lowerClosure.mp hmem
    exact ⟨i, m + 1, Nat.lt_succ_of_le (mem_Iic.mp hi), hle⟩
  · intro hwqo
    rw [WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
    refine ⟨fun f ↦ ?_⟩
    have hssub (n : ℕ) : (f n : Set P) ⊂ (f (n + 1) : Set P) :=
      f.map_rel_iff.mpr (Nat.lt_succ_self n)
    choose x hx_mem hx_notMem using fun n ↦ exists_of_ssubset (hssub n)
    obtain ⟨m, n, hmn, hle⟩ := hwqo (fun k ↦ toDual (x k))
    have hmn' : m + 1 ≤ n := hmn
    have hsub : f (m + 1) ≤ f n := by
      rcases hmn'.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (f.map_rel_iff.mpr hlt).le
    exact hx_notMem n (hsub ((f (m + 1)).lower hle (hx_mem m)))

/-- In a Noetherian preorder `P`, the dual preorder `Pᵒᵈ` is automatically `WellQuasiOrderedLE`. -/
instance (priority := 100) IsNoetherianPoset.to_wellQuasiOrderedLE_dual [IsNoetherianPoset P] :
    WellQuasiOrderedLE Pᵒᵈ :=
  isNoetherianPoset_iff_wellQuasiOrderedLE_dual.mp ‹_›

/-- Dual Higman characterization: a preorder `Q` satisfies `WellQuasiOrderedLE Q` if and only if
`LowerSet Q` satisfies the descending chain condition (`WellFoundedLT (LowerSet Q)`). -/
theorem wellQuasiOrderedLE_iff_wellFoundedLT_lowerSet {Q : Type*} [Preorder Q] :
    WellQuasiOrderedLE Q ↔ WellFoundedLT (LowerSet Q) :=
  (isNoetherianPoset_iff_wellQuasiOrderedLE_dual (P := Qᵒᵈ)).symm.trans
    ((isNoetherianPoset_iff_wellFoundedGT_lowerSet (P := Qᵒᵈ)).trans
      LowerSet.wellFoundedGT_dual_iff_wellFoundedLT)

/-- `Order.IsNoetherianPoset P` holds if and only if `P` satisfies the elementwise ascending chain
condition (`WellFoundedGT P`) and every antichain in `P` is finite. -/
theorem isNoetherianPoset_iff_wellFoundedGT_and_antichain_finite :
    IsNoetherianPoset P ↔ WellFoundedGT P ∧ ∀ s : Set P, IsAntichain (· ≤ ·) s → s.Finite := by
  rw [isNoetherianPoset_iff_wellQuasiOrderedLE_dual, wellQuasiOrderedLE_iff,
    wellFoundedLT_dual_iff]
  refine and_congr Iff.rfl ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩
  · simpa only [ofDual.surjective.image_preimage] using (h (ofDual ⁻¹' s) hs.to_dual).image ofDual
  · simpa only [toDual.surjective.image_preimage] using (h (toDual ⁻¹' s) hs.to_dual).image toDual

/-- In a Noetherian preorder `P`, every antichain `s : Set P` is finite. -/
theorem IsNoetherianPoset.finite_of_isAntichain [IsNoetherianPoset P] {s : Set P}
    (hs : IsAntichain (· ≤ ·) s) : s.Finite :=
  (isNoetherianPoset_iff_wellFoundedGT_and_antichain_finite.mp ‹_›).2 s hs

/-- Descending subsequence characterization of Noetherian preorders: `Order.IsNoetherianPoset P`
holds if and only if every infinite sequence `x : ℕ → P` admits a strictly increasing index map
`ν : ℕ → ℕ` such that `x (ν j) ≤ x (ν i)` for all `i < j`. -/
theorem isNoetherianPoset_iff_forall_seq_exists_strictMono_antitone :
    IsNoetherianPoset P ↔
      ∀ x : ℕ → P, ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∀ ⦃i j : ℕ⦄, i < j → x (ν j) ≤ x (ν i) := by
  rw [isNoetherianPoset_iff_wellQuasiOrderedLE_dual, wellQuasiOrderedLE_def]
  constructor
  · intro hwqo x
    obtain ⟨g, hg⟩ := hwqo.exists_monotone_subseq (fun n ↦ toDual (x n))
    exact ⟨g, g.strictMono, fun _ _ hij ↦ hg _ _ hij.le⟩
  · intro h f
    obtain ⟨ν, hν, hle⟩ := h (fun n ↦ ofDual (f n))
    exact ⟨ν 0, ν 1, hν Nat.zero_lt_one, hle Nat.zero_lt_one⟩

/-- In a Noetherian preorder `P`, every sequence `x : ℕ → P` admits a strictly increasing index map
`ν : ℕ → ℕ` such that `x (ν j) ≤ x (ν i)` for all `i < j`. -/
theorem IsNoetherianPoset.exists_strictMono_antitone [IsNoetherianPoset P] (x : ℕ → P) :
    ∃ ν : ℕ → ℕ, StrictMono ν ∧ ∀ ⦃i j : ℕ⦄, i < j → x (ν j) ≤ x (ν i) :=
  isNoetherianPoset_iff_forall_seq_exists_strictMono_antitone.mp ‹_› x

/-- Order-embedding formulation of descending subsequence extraction: `Order.IsNoetherianPoset P`
holds if and only if every `x : ℕ → P` admits `ν : ℕ ↪o ℕ` with `Antitone (x ∘ ν)`. -/
theorem isNoetherianPoset_iff_forall_seq_exists_orderEmbedding_antitone :
    IsNoetherianPoset P ↔ ∀ x : ℕ → P, ∃ ν : ℕ ↪o ℕ, Antitone (x ∘ ν) := by
  rw [isNoetherianPoset_iff_forall_seq_exists_strictMono_antitone]
  refine forall_congr' fun x ↦ ⟨fun ⟨ν, hν, hle⟩ ↦ ?_, fun ⟨ν, hanti⟩ ↦ ?_⟩
  · refine ⟨OrderEmbedding.ofStrictMono ν hν, fun i j hij ↦ ?_⟩
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact hle hlt
  · exact ⟨ν, ν.strictMono, fun _ _ hij ↦ hanti hij.le⟩

/-- In a Noetherian preorder `P`, every sequence `x : ℕ → P` admits `ν : ℕ ↪o ℕ` such that
`Antitone (x ∘ ν)`. -/
theorem IsNoetherianPoset.exists_orderEmbedding_antitone [IsNoetherianPoset P] (x : ℕ → P) :
    ∃ ν : ℕ ↪o ℕ, Antitone (x ∘ ν) :=
  isNoetherianPoset_iff_forall_seq_exists_orderEmbedding_antitone.mp ‹_› x

end PreorderEquivalences

section PartialAndLinearSpecializations

/-- In a Noetherian partially ordered set `P`, the maximal antichain of every lower set is
finite. -/
theorem PosetIdeal.finite_maximalAntichain {P : Type*} [PartialOrder P] [IsNoetherianPoset P]
    (I : PosetIdeal P) : (I.toLowerSet.maximalAntichain : Set P).Finite :=
  IsNoetherianPoset.finite_of_isAntichain I.toLowerSet.maximalAntichain.isAntichain

/-- In a partially ordered set with `WellFoundedGT P`, the maximal antichain of every Birkhoff poset
ideal `I : Order.PosetIdeal P` is nonempty (and its lower closure equals `I.toLowerSet`). -/
theorem PosetIdeal.nonempty_maximalAntichain {P : Type*} [PartialOrder P] [WellFoundedGT P]
    (I : PosetIdeal P) : (I.toLowerSet.maximalAntichain : Set P).Nonempty := by
  rw [Order.Antichain.coe_nonempty]
  intro hbot
  have hlc := I.toLowerSet.lowerClosure_maximalAntichain
  rw [hbot, Order.Antichain.coe_bot, lowerClosure_empty] at hlc
  exact I.toLowerSet_ne_bot hlc.symm

/-- On a partially ordered set `P`, `Order.IsNoetherianPoset P` holds if and only if `P` satisfies
`WellFoundedGT P` and `(L.maximalAntichain : Set P)` is finite for every `L : LowerSet P`. -/
theorem isNoetherianPoset_iff_wellFoundedGT_and_maximalAntichain_finite {P : Type*}
    [PartialOrder P] :
    IsNoetherianPoset P ↔
      WellFoundedGT P ∧ ∀ L : LowerSet P, (L.maximalAntichain : Set P).Finite := by
  rw [isNoetherianPoset_iff_wellFoundedGT_and_antichain_finite]
  refine and_congr Iff.rfl ⟨fun h L ↦ h _ L.maximalAntichain.isAntichain, fun h s hs ↦ ?_⟩
  let A : Order.Antichain P := ⟨s, hs⟩
  have hA := h (lowerClosure (A : Set P))
  rwa [LowerSet.maximalAntichain_lowerClosure] at hA

/-- On a linear order `P`, `Order.IsNoetherianPoset P` is equivalent to elementwise well-foundedness
`WellFoundedGT P` (since every antichain in a linear order is a subsingleton). -/
theorem isNoetherianPoset_iff_wellFoundedGT_of_linearOrder {P : Type*} [LinearOrder P] :
    IsNoetherianPoset P ↔ WellFoundedGT P := by
  rw [isNoetherianPoset_iff_wellQuasiOrderedLE_dual, wellQuasiOrderedLE_iff_wellFoundedLT,
    wellFoundedLT_dual_iff]

/-- Every linear order satisfying `WellFoundedGT` is a Noetherian poset. -/
instance instIsNoetherianPosetOfLinearOrder {P : Type*} [LinearOrder P] [WellFoundedGT P] :
    IsNoetherianPoset P :=
  isNoetherianPoset_iff_wellFoundedGT_of_linearOrder.mpr ‹_›

end PartialAndLinearSpecializations

end Order

/-! ### Functoriality, Product/Sum Closure, and Order Refinement -/

namespace Order

/-- Every finite preorder is a Noetherian poset. -/
theorem IsNoetherianPoset.of_finite {P : Type*} [Preorder P] [Finite P] : IsNoetherianPoset P :=
  isNoetherianPoset_iff_wellQuasiOrderedLE_dual.mpr Finite.to_wellQuasiOrderedLE

end Order

/-- Pulling back `Order.IsNoetherianPoset` along an order embedding `e : P ↪o Q`. -/
theorem OrderEmbedding.isNoetherianPoset {P Q : Type*} [Preorder P] [Preorder Q]
    [Order.IsNoetherianPoset Q] (e : P ↪o Q) : Order.IsNoetherianPoset P := by
  rw [Order.isNoetherianPoset_iff_wellQuasiOrderedLE_dual]
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le (e.dual ∘ f)
  exact ⟨m, n, hmn, e.dual.map_rel_iff.mp hle⟩

/-- `Order.IsNoetherianPoset` is invariant under order isomorphism `e : P ≃o Q`. -/
theorem OrderIso.isNoetherianPoset_iff {P Q : Type*} [Preorder P] [Preorder Q] (e : P ≃o Q) :
    Order.IsNoetherianPoset P ↔ Order.IsNoetherianPoset Q :=
  ⟨fun _ ↦ e.symm.toOrderEmbedding.isNoetherianPoset, fun _ ↦ e.toOrderEmbedding.isNoetherianPoset⟩

/-- Any subtype of a Noetherian preorder inherits `Order.IsNoetherianPoset`. -/
instance Subtype.instIsNoetherianPoset {P : Type*} [Preorder P] [Order.IsNoetherianPoset P]
    {p : P → Prop} : Order.IsNoetherianPoset {x : P // p x} :=
  (OrderEmbedding.subtype p).isNoetherianPoset

/-- Pushing forward `Order.IsNoetherianPoset` along a surjective monotone map. -/
theorem Monotone.isNoetherianPoset_of_surjective {P Q : Type*} [Preorder P] [Preorder Q]
    [Order.IsNoetherianPoset P] {f : P → Q} (hf : Monotone f) (hsurj : Function.Surjective f) :
    Order.IsNoetherianPoset Q :=
  Order.isNoetherianPoset_iff_wellQuasiOrderedLE_dual.mpr
    (hf.dual.wellQuasiOrderedLE_of_wellQuasiOrderedLE_of_surjective
      (toDual.surjective.comp (hsurj.comp ofDual.surjective)))

/-- Dickson's lemma for Noetherian preorders: the Cartesian product `P × Q` of two Noetherian
preorders is Noetherian. -/
instance Prod.instIsNoetherianPoset {P Q : Type*} [Preorder P] [Preorder Q]
    [Order.IsNoetherianPoset P] [Order.IsNoetherianPoset Q] : Order.IsNoetherianPoset (P × Q) := by
  let e : (P × Q)ᵒᵈ ≃o Pᵒᵈ × Qᵒᵈ :=
    { toFun := fun x ↦ (toDual (ofDual x).1, toDual (ofDual x).2)
      invFun := fun x ↦ toDual (ofDual x.1, ofDual x.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact Order.isNoetherianPoset_iff_wellQuasiOrderedLE_dual.mpr
    (e.symm.wellQuasiOrderedLE_iff.mp inferInstance)

/-- The disjoint sum `P ⊕ Q` of two Noetherian preorders is Noetherian. -/
instance Sum.instIsNoetherianPoset {P Q : Type*} [Preorder P] [Preorder Q]
    [Order.IsNoetherianPoset P] [Order.IsNoetherianPoset Q] : Order.IsNoetherianPoset (P ⊕ Q) := by
  rw [Order.isNoetherianPoset_iff_wellQuasiOrderedLE_dual]
  refine ⟨fun f ↦ ?_⟩
  obtain ⟨g, hg | hg⟩ := Nat.exists_subseq_of_forall_mem_union (s := range (toDual ∘ Sum.inl))
      (t := range (toDual ∘ Sum.inr)) f fun n ↦ by
    have hfn : f n = toDual (ofDual (f n)) := rfl
    rcases h : ofDual (f n) with x | y <;> rw [h] at hfn
    · exact Or.inl ⟨x, hfn.symm⟩
    · exact Or.inr ⟨y, hfn.symm⟩
  · choose seq hseq using hg
    obtain ⟨a, b, hab, hle⟩ := wellQuasiOrdered_le (fun k ↦ toDual (seq k))
    refine ⟨g a, g b, g.strictMono hab, ?_⟩
    rw [← hseq a, ← hseq b]
    exact Sum.inl_le_inl_iff.mpr hle
  · choose seq hseq using hg
    obtain ⟨a, b, hab, hle⟩ := wellQuasiOrdered_le (fun k ↦ toDual (seq k))
    refine ⟨g a, g b, g.strictMono hab, ?_⟩
    rw [← hseq a, ← hseq b]
    exact Sum.inr_le_inr_iff.mpr hle

/-- Any finite indexed product `∀ i, P i` of Noetherian preorders is Noetherian. -/
instance Pi.instIsNoetherianPoset {ι : Type*} [Finite ι] {P : ι → Type*} [∀ i, Preorder (P i)]
    [∀ i, Order.IsNoetherianPoset (P i)] : Order.IsNoetherianPoset (∀ i, P i) := by
  let e : (∀ i, P i)ᵒᵈ ≃o ∀ i, (P i)ᵒᵈ :=
    { toFun := fun x i ↦ toDual (ofDual x i)
      invFun := fun x ↦ toDual fun i ↦ ofDual (x i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact Order.isNoetherianPoset_iff_wellQuasiOrderedLE_dual.mpr
    (e.symm.wellQuasiOrderedLE_iff.mp inferInstance)

/-- If `≤₂` refines `≤₁` (`∀ x y, x ≤₁ y → x ≤₂ y`), then every `≤₂`-lower set is also a
`≤₁`-lower set. -/
theorem IsLowerSet.of_le_imp {P : Type*} (inst₁ inst₂ : LE P)
    (h_le : ∀ ⦃x y : P⦄, @LE.le P inst₁ x y → @LE.le P inst₂ x y) {s : Set P}
    (hs : @IsLowerSet P inst₂ s) : @IsLowerSet P inst₁ s :=
  fun _ _ hab hb ↦ hs (h_le hab) hb

namespace Order

/-- Order refinement embedding on poset ideals: if `≤₂` refines `≤₁` (`x ≤₁ y → x ≤₂ y`), then
every `≤₂`-poset ideal is a `≤₁`-poset ideal, giving `@PosetIdeal P inst₂ ↪o @PosetIdeal P inst₁`
under inclusion. -/
def PosetIdeal.mapOfLEImp {P : Type*} (inst₁ inst₂ : LE P)
    (h_le : ∀ ⦃x y : P⦄, @LE.le P inst₁ x y → @LE.le P inst₂ x y) :
    @PosetIdeal P inst₂ ↪o @PosetIdeal P inst₁ where
  toFun I :=
    let _ := inst₁
    PosetIdeal.ofSet (@SetLike.coe _ P (@PosetIdeal.instSetLike P inst₂) I)
      (IsLowerSet.of_le_imp inst₁ inst₂ h_le (@PosetIdeal.isLowerSet P inst₂ I))
      (@PosetIdeal.nonempty P inst₂ I)
  inj' I J h := by
    let _ := inst₂
    exact SetLike.coe_injective (congrArg (@SetLike.coe _ P (@PosetIdeal.instSetLike P inst₁)) h)
  map_rel_iff' := Iff.rfl

/-- Underlying set of `Order.PosetIdeal.mapOfLEImp` is unchanged. -/
@[simp] lemma PosetIdeal.coe_mapOfLEImp {P : Type*} (inst₁ inst₂ : LE P)
    (h_le : ∀ ⦃x y : P⦄, @LE.le P inst₁ x y → @LE.le P inst₂ x y) (I : @PosetIdeal P inst₂) :
    @SetLike.coe _ P (@PosetIdeal.instSetLike P inst₁) (PosetIdeal.mapOfLEImp inst₁ inst₂ h_le I) =
      @SetLike.coe _ P (@PosetIdeal.instSetLike P inst₂) I := rfl

/-- **Order refinement preserves Noetherianity**: if `inst₁` and `inst₂` are two preorders on `P`
such that `x ≤₁ y → x ≤₂ y` for all `x, y : P` (so every `≤₂`-ideal is a `≤₁`-ideal), and
`(P, ≤₁)` is Noetherian, then `(P, ≤₂)` is also Noetherian. -/
theorem IsNoetherianPoset.of_le_imp {P : Type*} (inst₁ inst₂ : Preorder P)
    (h_le : ∀ ⦃x y : P⦄, @LE.le P inst₁.toLE x y → @LE.le P inst₂.toLE x y)
    (h₁ : @IsNoetherianPoset P inst₁) : @IsNoetherianPoset P inst₂ := by
  have hwf₁ : @WellFoundedGT (@PosetIdeal P inst₁.toLE) _ := h₁.wellFoundedGT_posetIdeal
  refine @IsNoetherianPoset.mk P inst₂ ?_
  let _ := inst₂
  exact (PosetIdeal.mapOfLEImp inst₁.toLE inst₂.toLE h_le).wellFoundedGT

/-- Strict-order refinement variant: if `inst₁` is a partial order on `P`, `inst₂` is a preorder on
`P`, `x <₁ y → x ≤₂ y` for all `x, y : P`, and `(P, ≤₁)` is Noetherian, then `(P, ≤₂)` is
Noetherian. -/
theorem IsNoetherianPoset.of_lt_imp_le {P : Type*} (inst₁ : PartialOrder P) (inst₂ : Preorder P)
    (h_lt : ∀ ⦃x y : P⦄, @LT.lt P inst₁.toLT x y → @LE.le P inst₂.toLE x y)
    (h₁ : @IsNoetherianPoset P inst₁.toPreorder) : @IsNoetherianPoset P inst₂ := by
  refine IsNoetherianPoset.of_le_imp inst₁.toPreorder inst₂ (fun x y hxy ↦ ?_) h₁
  rcases @eq_or_lt_of_le P inst₁ x y hxy with rfl | hlt
  · exact @le_refl P inst₂ x
  · exact h_lt hlt

/-- If `≤₂` refines a Noetherian preorder `≤₁` on `P`, then `(P, ≤₂)` satisfies the elementwise
ascending chain condition `@WellFoundedGT P inst₂.toLT`. -/
theorem IsNoetherianPoset.wellFoundedGT_of_le_imp {P : Type*} (inst₁ inst₂ : Preorder P)
    (h_le : ∀ ⦃x y : P⦄, @LE.le P inst₁.toLE x y → @LE.le P inst₂.toLE x y)
    (h₁ : @IsNoetherianPoset P inst₁) : @WellFoundedGT P inst₂.toLT := by
  have := IsNoetherianPoset.of_le_imp inst₁ inst₂ h_le h₁
  let _ := inst₂
  exact IsNoetherianPoset.to_wellFoundedGT

/-- If `≤₂` refines a Noetherian preorder `≤₁` on `P`, then every nonempty subset `s : Set P`
possesses a `≤₂`-maximal element. -/
theorem IsNoetherianPoset.exists_maximal_of_le_imp {P : Type*} (inst₁ inst₂ : Preorder P)
    (h_le : ∀ ⦃x y : P⦄, @LE.le P inst₁.toLE x y → @LE.le P inst₂.toLE x y)
    (h₁ : @IsNoetherianPoset P inst₁) {s : Set P} (hs : s.Nonempty) :
    ∃ m : P, @Maximal P inst₂.toLE (· ∈ s) m := by
  have := IsNoetherianPoset.wellFoundedGT_of_le_imp inst₁ inst₂ h_le h₁
  let _ := inst₂
  exact exists_maximal_of_wellFoundedGT (· ∈ s) hs

/-! ### Both Chain Conditions on Poset Ideals Characterize Finite Posets -/

section ArtinianNoetherianFinite

/-- For any preorder `P`, the dual preorder `Pᵒᵈ` is Noetherian if and only if `LowerSet P`
satisfies the descending chain condition `WellFoundedLT (LowerSet P)`. -/
theorem isNoetherianPoset_dual_iff_wellFoundedLT_lowerSet {P : Type*} [Preorder P] :
    IsNoetherianPoset Pᵒᵈ ↔ WellFoundedLT (LowerSet P) :=
  (isNoetherianPoset_iff_wellFoundedGT_lowerSet (P := Pᵒᵈ)).trans
    LowerSet.wellFoundedGT_dual_iff_wellFoundedLT

/-- For any preorder `P`, the dual preorder `Pᵒᵈ` is Noetherian if and only if `Order.PosetIdeal P`
satisfies the descending chain condition `WellFoundedLT (Order.PosetIdeal P)`. -/
theorem isNoetherianPoset_dual_iff_wellFoundedLT_posetIdeal {P : Type*} [Preorder P] :
    IsNoetherianPoset Pᵒᵈ ↔ WellFoundedLT (PosetIdeal P) :=
  isNoetherianPoset_dual_iff_wellFoundedLT_lowerSet.trans
    PosetIdeal.wellFoundedLT_iff_wellFoundedLT_lowerSet.symm

/-- On any partially ordered set `P`, both `P` and `Pᵒᵈ` are Noetherian posets if and only if `P`
is finite. -/
theorem isNoetherianPoset_and_dual_iff_finite {P : Type*} [PartialOrder P] :
    (IsNoetherianPoset P ∧ IsNoetherianPoset Pᵒᵈ) ↔ Finite P := by
  refine ⟨fun ⟨hP, hPd⟩ ↦ ?_, fun _ ↦ ⟨IsNoetherianPoset.of_finite, IsNoetherianPoset.of_finite⟩⟩
  by_contra hinf
  have : Infinite P := not_finite_iff_infinite.mp hinf
  let f : ℕ ↪ P := Infinite.natEmbedding P
  obtain ⟨ν₁, hν₁, hinc⟩ := hPd.exists_strictMono_antitone (fun n ↦ toDual (f n))
  obtain ⟨ν₂, hν₂, hdec⟩ := hP.exists_strictMono_antitone (fun k ↦ f (ν₁ k))
  have h01 : ν₂ 0 < ν₂ 1 := hν₂ Nat.zero_lt_one
  have hle₁ : f (ν₁ (ν₂ 0)) ≤ f (ν₁ (ν₂ 1)) := hinc h01
  have hle₂ : f (ν₁ (ν₂ 1)) ≤ f (ν₁ (ν₂ 0)) := hdec Nat.zero_lt_one
  have heq : f (ν₁ (ν₂ 0)) = f (ν₁ (ν₂ 1)) := le_antisymm hle₁ hle₂
  exact Nat.zero_ne_one (hν₂.injective (hν₁.injective (f.injective heq)))

/-- On any partially ordered set `P`, both chain conditions hold on Birkhoff poset ideals
(`WellFoundedGT (Order.PosetIdeal P) ∧ WellFoundedLT (Order.PosetIdeal P)`) if and only if `P` is
finite. -/
theorem PosetIdeal.wellFoundedGT_and_wellFoundedLT_iff_finite {P : Type*} [PartialOrder P] :
    (WellFoundedGT (PosetIdeal P) ∧ WellFoundedLT (PosetIdeal P)) ↔ Finite P := by
  rw [← isNoetherianPoset_iff, ← isNoetherianPoset_dual_iff_wellFoundedLT_posetIdeal,
    isNoetherianPoset_and_dual_iff_finite]

/-- On any partially ordered set `P`, both chain conditions hold on lower sets
(`WellFoundedGT (LowerSet P) ∧ WellFoundedLT (LowerSet P)`) if and only if `P` is finite. -/
theorem _root_.LowerSet.wellFoundedGT_and_wellFoundedLT_iff_finite {P : Type*} [PartialOrder P] :
    (WellFoundedGT (LowerSet P) ∧ WellFoundedLT (LowerSet P)) ↔ Finite P := by
  rw [← PosetIdeal.wellFoundedGT_iff_wellFoundedGT_lowerSet,
    ← PosetIdeal.wellFoundedLT_iff_wellFoundedLT_lowerSet,
    PosetIdeal.wellFoundedGT_and_wellFoundedLT_iff_finite]

end ArtinianNoetherianFinite

/-! ### Nontrivial Witnesses and Sharpness Counterexamples -/

section Witnesses

/-- Positive infinite witness: the dual natural numbers `ℕᵒᵈ` form a Noetherian poset. -/
theorem isNoetherianPoset_orderDual_nat : IsNoetherianPoset ℕᵒᵈ := inferInstance

/-- `Order.PosetIdeal ℕᵒᵈ` fails the descending chain condition since `ℕᵒᵈ` is infinite. -/
theorem not_wellFoundedLT_posetIdeal_orderDual_nat : ¬ WellFoundedLT (PosetIdeal ℕᵒᵈ) := by
  intro hlt
  have : Finite ℕᵒᵈ :=
    PosetIdeal.wellFoundedGT_and_wellFoundedLT_iff_finite.mp ⟨inferInstance, hlt⟩
  have : Infinite ℕᵒᵈ := Infinite.of_injective (toDual : ℕ → ℕᵒᵈ) toDual.injective
  exact _root_.not_finite ℕᵒᵈ

/-- Non-vacuity witness: there exists a nontrivial infinite partially ordered set satisfying
`Order.IsNoetherianPoset`. -/
theorem exists_nontrivial_infinite_isNoetherianPoset :
    ∃ (P : Type) (_ : PartialOrder P), Nontrivial P ∧ Infinite P ∧ IsNoetherianPoset P :=
  ⟨ℕᵒᵈ, inferInstance, inferInstance,
    Infinite.of_injective (toDual : ℕ → ℕᵒᵈ) toDual.injective, inferInstance⟩

/-- Negative witness: `ℕ` with its standard order is not a Noetherian poset. -/
theorem not_isNoetherianPoset_nat : ¬ IsNoetherianPoset ℕ := by
  rw [isNoetherianPoset_iff_wellFoundedGT_of_linearOrder]
  intro hwf
  exact not_strictMono_of_wellFoundedGT (id : ℕ → ℕ) strictMono_id

/-- Non-tautology witness: there exists a nontrivial partially ordered set failing
`Order.IsNoetherianPoset`. -/
theorem exists_nontrivial_not_isNoetherianPoset :
    ∃ (P : Type) (_ : PartialOrder P), Nontrivial P ∧ ¬ IsNoetherianPoset P :=
  ⟨ℕ, inferInstance, inferInstance, not_isNoetherianPoset_nat⟩

/-- Non-tautology witness for `Order.PosetIdeal.IsFG`: the improper poset ideal `⊤ : PosetIdeal ℕ`
is not finitely generated. -/
theorem PosetIdeal.not_isFG_top_nat : ¬ (⊤ : PosetIdeal ℕ).IsFG := by
  rintro ⟨s, hs, htop⟩
  let m : ℕ := s.max' hs
  have hm : m + 1 ∈ lowerClosure (s : Set ℕ) := by rw [htop]; trivial
  obtain ⟨y, hy, hle⟩ := mem_lowerClosure.mp hm
  have hym : y ≤ m := s.le_max' y hy
  omega

/-- Finite nontrivial witness: `Bool` satisfies `Order.IsNoetherianPoset`. -/
theorem isNoetherianPoset_bool : IsNoetherianPoset Bool := IsNoetherianPoset.of_finite

/-- `Order.PosetIdeal Bool` satisfies both ascending and descending chain conditions. -/
theorem wellFoundedGT_and_wellFoundedLT_posetIdeal_bool :
    WellFoundedGT (PosetIdeal Bool) ∧ WellFoundedLT (PosetIdeal Bool) :=
  PosetIdeal.wellFoundedGT_and_wellFoundedLT_iff_finite.mpr inferInstance

/-- Explicit finitely generated Birkhoff poset ideal on `Bool × Bool` generated by
`{(true, false), (false, true)}`, separating `Order.PosetIdeal` from upward-directed
`Order.Ideal`. -/
def PosetIdeal.boolProdWitness : PosetIdeal (Bool × Bool) :=
  PosetIdeal.spanFinset {(true, false), (false, true)} (by simp)

/-- Definitional unfolding of `Order.PosetIdeal.boolProdWitness`. -/
lemma PosetIdeal.boolProdWitness_def :
    PosetIdeal.boolProdWitness =
      PosetIdeal.spanFinset {(true, false), (false, true)} (by simp) := rfl

/-- `Order.PosetIdeal.boolProdWitness` is not an upward-directed `Order.IsIdeal` on
`Bool × Bool`. -/
theorem PosetIdeal.not_isIdeal_boolProdWitness :
    ¬ IsIdeal (PosetIdeal.boolProdWitness : Set (Bool × Bool)) := by
  intro hI
  have htf : (true, false) ∈ PosetIdeal.boolProdWitness := by simp [PosetIdeal.boolProdWitness]
  have hft : (false, true) ∈ PosetIdeal.boolProdWitness := by simp [PosetIdeal.boolProdWitness]
  obtain ⟨⟨a, b⟩, hmem, hle₁, hle₂⟩ := hI.Directed (true, false) htf (false, true) hft
  have ha : a = true := top_le_iff.mp hle₁.1
  have hb : b = true := top_le_iff.mp hle₂.2
  subst ha hb
  simp only [PosetIdeal.boolProdWitness, SetLike.mem_coe, PosetIdeal.mem_spanFinset_iff,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk_le_mk, le_refl, true_and, and_true,
    exists_eq_or_imp, exists_eq_left, or_self] at hmem
  exact not_lt_of_ge hmem Bool.false_lt_true

/-- Type wrapper equipping any carrier `α` with the discrete antichain partial order
`x ≤ y ↔ x = y`. -/
structure DiscreteAntichain (α : Type*) where
  /-- Wrap a value in `Order.DiscreteAntichain α`. -/
  ofVal ::
  /-- Extract the underlying value in `α`. -/
  val : α
  deriving DecidableEq

namespace DiscreteAntichain

/-- Canonical equivalence `Order.DiscreteAntichain α ≃ α`. -/
def equiv (α : Type*) : DiscreteAntichain α ≃ α where
  toFun := val
  invFun := ofVal
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional unfolding of `Order.DiscreteAntichain.equiv`. -/
lemma equiv_def (α : Type*) : equiv α = ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

/-- Evaluation of `Order.DiscreteAntichain.equiv`. -/
@[simp, grind =] lemma equiv_apply {α : Type*} (x : DiscreteAntichain α) : equiv α x = x.val := rfl

/-- Evaluation of `(Order.DiscreteAntichain.equiv α).symm`. -/
@[simp, grind =] lemma equiv_symm_apply {α : Type*} (a : α) : (equiv α).symm a = ofVal a := rfl

/-- `Order.DiscreteAntichain α` is nontrivial whenever `α` is nontrivial. -/
instance instNontrivial {α : Type*} [Nontrivial α] : Nontrivial (DiscreteAntichain α) :=
  (equiv α).nontrivial

/-- `Order.DiscreteAntichain α` is finite whenever `α` is finite. -/
instance instFinite {α : Type*} [Finite α] : Finite (DiscreteAntichain α) :=
  Finite.of_equiv α (equiv α).symm

/-- `Order.DiscreteAntichain α` is infinite whenever `α` is infinite. -/
instance instInfinite {α : Type*} [Infinite α] : Infinite (DiscreteAntichain α) :=
  Infinite.of_injective ofVal fun _ _ h ↦ congrArg val h

/-- Discrete partial order `x ≤ y ↔ x = y` (`x < y ↔ False`) on `Order.DiscreteAntichain α`. -/
instance instPartialOrder {α : Type*} : PartialOrder (DiscreteAntichain α) where
  le x y := x = y
  lt _ _ := False
  le_refl _ := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  lt_iff_le_not_ge _ _ := ⟨False.elim, fun ⟨h₁, h₂⟩ ↦ h₂ h₁.symm⟩
  le_antisymm _ _ h₁ _ := h₁

/-- In `Order.DiscreteAntichain α`, `x ≤ y` holds if and only if `x = y`. -/
@[simp, grind =] lemma le_iff_eq {α : Type*} {x y : DiscreteAntichain α} : x ≤ y ↔ x = y := Iff.rfl

/-- In `Order.DiscreteAntichain α`, `x < y` never holds. -/
@[simp] lemma not_lt {α : Type*} (x y : DiscreteAntichain α) : ¬ x < y := id

/-- Every subset of `Order.DiscreteAntichain α` is an antichain. -/
theorem isAntichain_subset {α : Type*} (s : Set (DiscreteAntichain α)) :
    IsAntichain (· ≤ ·) s :=
  fun _ _ _ _ hne hle ↦ hne hle

/-- `Order.DiscreteAntichain α` unconditionally satisfies the descending chain condition
`WellFoundedLT`. -/
instance instWellFoundedLT {α : Type*} : WellFoundedLT (DiscreteAntichain α) :=
  ⟨fun x ↦ Acc.intro x fun _ h ↦ False.elim h⟩

/-- `Order.DiscreteAntichain α` unconditionally satisfies the ascending chain condition
`WellFoundedGT`. -/
instance instWellFoundedGT {α : Type*} : WellFoundedGT (DiscreteAntichain α) :=
  ⟨fun x ↦ Acc.intro x fun _ h ↦ False.elim h⟩

/-- The discrete antichain `Order.DiscreteAntichain α` is a Noetherian poset if and only if `α` is
finite. -/
theorem isNoetherianPoset_iff_finite {α : Type*} :
    IsNoetherianPoset (DiscreteAntichain α) ↔ Finite α := by
  refine ⟨fun h ↦ ?_, fun _ ↦ IsNoetherianPoset.of_finite⟩
  have hfin : (univ : Set (DiscreteAntichain α)).Finite :=
    h.finite_of_isAntichain (isAntichain_subset univ)
  have : Finite (DiscreteAntichain α) := finite_univ_iff.mp hfin
  exact Finite.of_equiv (DiscreteAntichain α) (equiv α)

/-- Sharpness of ideal Noetherianity in `Order.IsNoetherianPoset.wellFoundedGT_of_le_imp`: on `ℕ`,
the discrete partial order `x = y` refines into the standard linear order `x ≤ y` (`x = y → x ≤ y`)
and satisfies `WellFoundedGT`, yet `(ℕ, ≤)` fails `WellFoundedGT`. -/
theorem le_imp_nat_not_wellFoundedGT :
    ∃ inst₁ : PartialOrder ℕ,
      @WellFoundedGT ℕ inst₁.toLT ∧
      (∀ ⦃x y : ℕ⦄, @LE.le ℕ inst₁.toLE x y → x ≤ y) ∧
      ¬ WellFoundedGT ℕ := by
  let inst₁ : PartialOrder ℕ :=
    PartialOrder.lift DiscreteAntichain.ofVal fun _ _ h ↦ congrArg val h
  refine ⟨inst₁, ⟨fun x ↦ Acc.intro x fun _ h ↦ False.elim h⟩,
    fun x y hxy ↦ (congrArg val hxy).le, ?_⟩
  exact fun hwf ↦ not_strictMono_of_wellFoundedGT (id : ℕ → ℕ) strictMono_id

end DiscreteAntichain

/-- Concrete separating counterexample: the infinite discrete antichain
`Order.DiscreteAntichain ℕ` satisfies `WellFoundedGT` (and `WellFoundedLT`), yet is not a
Noetherian poset. -/
theorem not_isNoetherianPoset_discreteAntichain_nat :
    ¬ IsNoetherianPoset (DiscreteAntichain ℕ) := by
  rw [DiscreteAntichain.isNoetherianPoset_iff_finite]
  intro hfin
  exact _root_.not_finite ℕ

/-- Separating witness showing that elementwise `WellFoundedGT` (and even `WellFoundedGT` together
with `WellFoundedLT`) does not imply `Order.IsNoetherianPoset` on a nontrivial partially ordered
set. -/
theorem exists_nontrivial_wellFoundedGT_not_isNoetherianPoset :
    ∃ (P : Type) (_ : PartialOrder P),
      Nontrivial P ∧ WellFoundedGT P ∧ WellFoundedLT P ∧ ¬ IsNoetherianPoset P :=
  ⟨DiscreteAntichain ℕ, inferInstance, inferInstance, inferInstance, inferInstance,
    not_isNoetherianPoset_discreteAntichain_nat⟩

end Witnesses

end Order
