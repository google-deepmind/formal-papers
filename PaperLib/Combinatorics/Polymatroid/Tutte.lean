module

public import PaperLib.Combinatorics.Polymatroid.BasePolymatroid
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Activities, Tight-Set Characterizations, and Tutte Polynomials of Base Polymatroids

This module develops internal and external element activities, Kálmán's interior and exterior
polynomials, and the Bernardi–Kálmán–Postnikov bivariate Tutte polynomial for signed integer base
polymatroids `BasePolymatroid α`: ordered activity sets and polynomials, tight-subset
characterizations, order invariance via adjacent-transposition fiber decomposition, order-free
invariants (`tuttePoly`, `interiorPoly`, `exteriorPoly`), Laurent and polynomial specialization
bridges, symmetries, and `[Nontrivial α]` separating witnesses.

## Main declarations
* `BasePolymatroid.IsInternallyActive`, `BasePolymatroid.IsExternallyActive`,
  `BasePolymatroid.intActFinset`, `BasePolymatroid.extActFinset`, `BasePolymatroid.intAct`,
  `BasePolymatroid.intInact`, `BasePolymatroid.extAct`, `BasePolymatroid.extInact`,
  `BasePolymatroid.onlyIntAct`, `BasePolymatroid.onlyExtAct`, `BasePolymatroid.bothAct`.
* `BasePolymatroid.tuttePolyOrd`, `BasePolymatroid.interiorPolyOrd`,
  `BasePolymatroid.exteriorPolyOrd`, `BasePolymatroid.isInternallyActive_iff_exists_isTight_sdiff`,
  `BasePolymatroid.isExternallyActive_iff_exists_isTight`, `BasePolymatroid.tuttePolyOrd_congr`,
  `BasePolymatroid.tuttePoly`, `BasePolymatroid.interiorPoly`, `BasePolymatroid.exteriorPoly`.

## References

* Xiaxia Guan, Xian'an Jin, Tamás Kálmán, *A deletion-contraction formula and monotonicity
  properties for the polymatroid Tutte polynomial*, arXiv:2309.13639 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace BasePolymatroid

/-! ### 1. Internal and External Activities and Ordered Polynomials -/

section OrderedActivities
variable {α : Type*} [LinearOrder α]

/-- An element `i` is *internally active* for `a : α → ℤ` in `P` with respect to `[LinearOrder α]`
if `i ∈ P.E` and no strictly smaller `j ∈ P.E` (`j < i`) yields a base `elemStep a i j` of `P`. -/
def IsInternallyActive (P : BasePolymatroid α) (a : α → ℤ) (i : α) : Prop :=
  i ∈ P.E ∧ ∀ j ∈ P.E, j < i → ¬ P.IsBase (elemStep a i j)

/-- Definitional unfolding of `IsInternallyActive`. -/
theorem isInternallyActive_def (P : BasePolymatroid α) (a : α → ℤ) (i : α) :
    P.IsInternallyActive a i ↔ i ∈ P.E ∧ ∀ j ∈ P.E, j < i → ¬ P.IsBase (elemStep a i j) := Iff.rfl

/-- Characterization of `IsInternallyActive`. -/
@[simp, grind =] theorem isInternallyActive_iff {P : BasePolymatroid α} {a : α → ℤ} {i : α} :
    P.IsInternallyActive a i ↔ i ∈ P.E ∧ ∀ j ∈ P.E, j < i → ¬ P.IsBase (elemStep a i j) := Iff.rfl

/-- An element `i` is *externally active* for `a : α → ℤ` in `P` with respect to `[LinearOrder α]`
if `i ∈ P.E` and no strictly smaller `j ∈ P.E` (`j < i`) yields a base `elemStep a j i` of `P`. -/
def IsExternallyActive (P : BasePolymatroid α) (a : α → ℤ) (i : α) : Prop :=
  i ∈ P.E ∧ ∀ j ∈ P.E, j < i → ¬ P.IsBase (elemStep a j i)

/-- Definitional unfolding of `IsExternallyActive`. -/
theorem isExternallyActive_def (P : BasePolymatroid α) (a : α → ℤ) (i : α) :
    P.IsExternallyActive a i ↔ i ∈ P.E ∧ ∀ j ∈ P.E, j < i → ¬ P.IsBase (elemStep a j i) := Iff.rfl

/-- Characterization of `IsExternallyActive`. -/
@[simp, grind =] theorem isExternallyActive_iff {P : BasePolymatroid α} {a : α → ℤ} {i : α} :
    P.IsExternallyActive a i ↔ i ∈ P.E ∧ ∀ j ∈ P.E, j < i → ¬ P.IsBase (elemStep a j i) := Iff.rfl

/-- Finite set `Int_<(a)` of internally active elements of `P` for `a`. -/
noncomputable def intActFinset (P : BasePolymatroid α) (a : α → ℤ) : Finset α :=
  @Finset.filter α (P.IsInternallyActive a) (Classical.decPred _) P.E

/-- Definitional unfolding of `intActFinset`. -/
theorem intActFinset_def (P : BasePolymatroid α) (a : α → ℤ) :
    P.intActFinset a = @Finset.filter α (P.IsInternallyActive a) (Classical.decPred _) P.E := rfl

/-- Membership characterization for `intActFinset`. -/
@[simp, grind =] theorem mem_intActFinset_iff {P : BasePolymatroid α} {a : α → ℤ} {i : α} :
    i ∈ P.intActFinset a ↔ P.IsInternallyActive a i := by
  rw [intActFinset_def, @Finset.mem_filter _ _ (Classical.decPred _), isInternallyActive_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Every internally active element belongs to `P.E`. -/
theorem intActFinset_subset_E (P : BasePolymatroid α) (a : α → ℤ) : P.intActFinset a ⊆ P.E :=
  fun _ h ↦ (mem_intActFinset_iff.mp h).1

/-- Finite set `Ext_<(a)` of externally active elements of `P` for `a`. -/
noncomputable def extActFinset (P : BasePolymatroid α) (a : α → ℤ) : Finset α :=
  @Finset.filter α (P.IsExternallyActive a) (Classical.decPred _) P.E

/-- Definitional unfolding of `extActFinset`. -/
theorem extActFinset_def (P : BasePolymatroid α) (a : α → ℤ) :
    P.extActFinset a = @Finset.filter α (P.IsExternallyActive a) (Classical.decPred _) P.E := rfl

/-- Membership characterization for `extActFinset`. -/
@[simp, grind =] theorem mem_extActFinset_iff {P : BasePolymatroid α} {a : α → ℤ} {i : α} :
    i ∈ P.extActFinset a ↔ P.IsExternallyActive a i := by
  rw [extActFinset_def, @Finset.mem_filter _ _ (Classical.decPred _), isExternallyActive_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Every externally active element belongs to `P.E`. -/
theorem extActFinset_subset_E (P : BasePolymatroid α) (a : α → ℤ) : P.extActFinset a ⊆ P.E :=
  fun _ h ↦ (mem_extActFinset_iff.mp h).1

/-- Internal activity `ι(a) = |Int_<(a)|`. -/
noncomputable def intAct (P : BasePolymatroid α) (a : α → ℤ) : ℕ := (P.intActFinset a).card

/-- Definitional unfolding of `intAct`. -/
theorem intAct_def (P : BasePolymatroid α) (a : α → ℤ) : P.intAct a = (P.intActFinset a).card := rfl

/-- Internal inactivity `ῑ(a) = |E| - ι(a)`. -/
noncomputable def intInact (P : BasePolymatroid α) (a : α → ℤ) : ℕ := P.E.card - P.intAct a

/-- Definitional unfolding of `intInact`. -/
theorem intInact_def (P : BasePolymatroid α) (a : α → ℤ) :
    P.intInact a = P.E.card - P.intAct a := rfl

/-- External activity `ε(a) = |Ext_<(a)|`. -/
noncomputable def extAct (P : BasePolymatroid α) (a : α → ℤ) : ℕ := (P.extActFinset a).card

/-- Definitional unfolding of `extAct`. -/
theorem extAct_def (P : BasePolymatroid α) (a : α → ℤ) : P.extAct a = (P.extActFinset a).card := rfl

/-- External inactivity `ε̄(a) = |E| - ε(a)`. -/
noncomputable def extInact (P : BasePolymatroid α) (a : α → ℤ) : ℕ := P.E.card - P.extAct a

/-- Definitional unfolding of `extInact`. -/
theorem extInact_def (P : BasePolymatroid α) (a : α → ℤ) :
    P.extInact a = P.E.card - P.extAct a := rfl

/-- Count `oi(a) = |Int_<(a) \ Ext_<(a)|` of strictly internally active elements. -/
noncomputable def onlyIntAct (P : BasePolymatroid α) (a : α → ℤ) : ℕ :=
  (P.intActFinset a \ P.extActFinset a).card

/-- Definitional unfolding of `onlyIntAct`. -/
theorem onlyIntAct_def (P : BasePolymatroid α) (a : α → ℤ) :
    P.onlyIntAct a = (P.intActFinset a \ P.extActFinset a).card := rfl

/-- Count `oe(a) = |Ext_<(a) \ Int_<(a)|` of strictly externally active elements. -/
noncomputable def onlyExtAct (P : BasePolymatroid α) (a : α → ℤ) : ℕ :=
  (P.extActFinset a \ P.intActFinset a).card

/-- Definitional unfolding of `onlyExtAct`. -/
theorem onlyExtAct_def (P : BasePolymatroid α) (a : α → ℤ) :
    P.onlyExtAct a = (P.extActFinset a \ P.intActFinset a).card := rfl

/-- Count `ie(a) = |Int_<(a) ∩ Ext_<(a)|` of simultaneously active elements. -/
noncomputable def bothAct (P : BasePolymatroid α) (a : α → ℤ) : ℕ :=
  (P.intActFinset a ∩ P.extActFinset a).card

/-- Definitional unfolding of `bothAct`. -/
theorem bothAct_def (P : BasePolymatroid α) (a : α → ℤ) :
    P.bothAct a = (P.intActFinset a ∩ P.extActFinset a).card := rfl

/-- `P.intAct a` is bounded above by `P.E.card`. -/
theorem intAct_le_card_E (P : BasePolymatroid α) (a : α → ℤ) : P.intAct a ≤ P.E.card :=
  Finset.card_le_card (P.intActFinset_subset_E a)

/-- `P.extAct a` is bounded above by `P.E.card`. -/
theorem extAct_le_card_E (P : BasePolymatroid α) (a : α → ℤ) : P.extAct a ≤ P.E.card :=
  Finset.card_le_card (P.extActFinset_subset_E a)

/-- Partition identity `oi(a) + ie(a) = ι(a)`. -/
@[simp, grind =] theorem onlyIntAct_add_bothAct (P : BasePolymatroid α) (a : α → ℤ) :
    P.onlyIntAct a + P.bothAct a = P.intAct a :=
  Finset.card_sdiff_add_card_inter (P.intActFinset a) (P.extActFinset a)

/-- Partition identity `oe(a) + ie(a) = ε(a)`. -/
@[simp, grind =] theorem onlyExtAct_add_bothAct (P : BasePolymatroid α) (a : α → ℤ) :
    P.onlyExtAct a + P.bothAct a = P.extAct a := by
  rw [onlyExtAct_def, bothAct_def, Finset.inter_comm, Finset.card_sdiff_add_card_inter, extAct_def]

/-- Partition identity `ι(a) + ῑ(a) = |P.E|`. -/
@[simp, grind =] theorem intAct_add_intInact (P : BasePolymatroid α) (a : α → ℤ) :
    P.intAct a + P.intInact a = P.E.card := Nat.add_sub_of_le (P.intAct_le_card_E a)

/-- Partition identity `ε(a) + ε̄(a) = |P.E|`. -/
@[simp, grind =] theorem extAct_add_extInact (P : BasePolymatroid α) (a : α → ℤ) :
    P.extAct a + P.extInact a = P.E.card := Nat.add_sub_of_le (P.extAct_le_card_E a)

/-- Activity union bound `oi(a) + oe(a) + ie(a) ≤ |P.E|`. -/
theorem onlyIntAct_add_onlyExtAct_add_bothAct_le_card_E (P : BasePolymatroid α) (a : α → ℤ) :
    P.onlyIntAct a + P.onlyExtAct a + P.bothAct a ≤ P.E.card := by
  have hle := Finset.card_le_card
    (Finset.union_subset (P.intActFinset_subset_E a) (P.extActFinset_subset_E a))
  have hcard : (P.intActFinset a ∪ P.extActFinset a).card = P.onlyIntAct a + P.extAct a := by
    rw [← Finset.sdiff_union_self_eq_union, Finset.card_union_of_disjoint Finset.sdiff_disjoint,
      onlyIntAct_def, extAct_def]
  have hsum := P.onlyExtAct_add_bothAct a; omega

/-- Bernardi–Kálmán–Postnikov bivariate activity term `x^{oi(a)} y^{oe(a)} (x + y - 1)^{ie(a)}`. -/
noncomputable def tutteTermOrd (P : BasePolymatroid α) (a : α → ℤ) : MvPolynomial (Fin 2) ℤ :=
  MvPolynomial.X 0 ^ P.onlyIntAct a * MvPolynomial.X 1 ^ P.onlyExtAct a *
    (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) ^ P.bothAct a

/-- Definitional unfolding of `tutteTermOrd`. -/
theorem tutteTermOrd_def (P : BasePolymatroid α) (a : α → ℤ) :
    P.tutteTermOrd a = MvPolynomial.X 0 ^ P.onlyIntAct a * MvPolynomial.X 1 ^ P.onlyExtAct a *
      (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) ^ P.bothAct a := rfl

/-- Ordered Bernardi–Kálmán–Postnikov Tutte polynomial `𝒯_P(x, y) = ∑_{a ∈ P} tutteTermOrd P a`. -/
noncomputable def tuttePolyOrd (P : BasePolymatroid α) : MvPolynomial (Fin 2) ℤ :=
  ∑ a ∈ P.basesFinset, P.tutteTermOrd a

/-- Definitional unfolding of `tuttePolyOrd`. -/
theorem tuttePolyOrd_def (P : BasePolymatroid α) :
    P.tuttePolyOrd = ∑ a ∈ P.basesFinset, P.tutteTermOrd a := rfl

/-- Ordered Kálmán interior polynomial `I_P(ξ) = ∑_{a ∈ P} ξ^{ῑ(a)}`. -/
noncomputable def interiorPolyOrd (P : BasePolymatroid α) : Polynomial ℤ :=
  ∑ a ∈ P.basesFinset, Polynomial.X ^ P.intInact a

/-- Definitional unfolding of `interiorPolyOrd`. -/
theorem interiorPolyOrd_def (P : BasePolymatroid α) :
    P.interiorPolyOrd = ∑ a ∈ P.basesFinset, Polynomial.X ^ P.intInact a := rfl

/-- Ordered Kálmán exterior polynomial `X_P(η) = ∑_{a ∈ P} η^{ε̄(a)}`. -/
noncomputable def exteriorPolyOrd (P : BasePolymatroid α) : Polynomial ℤ :=
  ∑ a ∈ P.basesFinset, Polynomial.X ^ P.extInact a

/-- Definitional unfolding of `exteriorPolyOrd`. -/
theorem exteriorPolyOrd_def (P : BasePolymatroid α) :
    P.exteriorPolyOrd = ∑ a ∈ P.basesFinset, Polynomial.X ^ P.extInact a := rfl

/-- On a nonempty ground set, `P.E.min' hE` is internally active for every `a`. -/
theorem isInternallyActive_min' (P : BasePolymatroid α) (hE : P.E.Nonempty) (a : α → ℤ) :
    P.IsInternallyActive a (P.E.min' hE) :=
  ⟨Finset.min'_mem P.E hE, fun j hj hlt ↦ (hlt.not_ge (Finset.min'_le P.E j hj)).elim⟩

/-- On a nonempty ground set, `P.E.min' hE` is externally active for every `a`. -/
theorem isExternallyActive_min' (P : BasePolymatroid α) (hE : P.E.Nonempty) (a : α → ℤ) :
    P.IsExternallyActive a (P.E.min' hE) :=
  ⟨Finset.min'_mem P.E hE, fun j hj hlt ↦ (hlt.not_ge (Finset.min'_le P.E j hj)).elim⟩

/-- When `P.E` is nonempty, `1 ≤ P.bothAct a` for every `a`. -/
theorem one_le_bothAct_of_nonempty (P : BasePolymatroid α) (hE : P.E.Nonempty) (a : α → ℤ) :
    1 ≤ P.bothAct a :=
  Finset.card_pos.mpr ⟨P.E.min' hE, Finset.mem_inter.mpr
    ⟨mem_intActFinset_iff.mpr (P.isInternallyActive_min' hE a),
      mem_extActFinset_iff.mpr (P.isExternallyActive_min' hE a)⟩⟩

private lemma intInact_le_card_E_sub_one (P : BasePolymatroid α) (a : α → ℤ) :
    P.intInact a ≤ P.E.card - 1 := by
  rcases P.E.eq_empty_or_nonempty with h0 | hE
  · simp [intInact_def, h0]
  · have := P.one_le_bothAct_of_nonempty hE a; have := P.onlyIntAct_add_bothAct a
    have := P.intAct_add_intInact a; have := Finset.card_pos.mpr hE; omega
private lemma elemStep_neg {β : Type*} (a : β → ℤ) (i j : β) :
    elemStep (-a) i j = -elemStep a j i := by
  classical ext k; simp only [Pi.neg_apply, elemStep_apply]; omega

/-- Negation duality swaps internal and external activity:
`(-P).IsInternallyActive (-a) i ↔ P.IsExternallyActive a i`. -/
theorem isInternallyActive_neg_iff {P : BasePolymatroid α} {a : α → ℤ} {i : α} :
    (-P).IsInternallyActive (-a) i ↔ P.IsExternallyActive a i := by
  simp only [isInternallyActive_iff, isExternallyActive_iff, neg_E, elemStep_neg, isBase_neg_iff,
    neg_neg]

/-- Negation duality swaps external and internal activity:
`(-P).IsExternallyActive (-a) i ↔ P.IsInternallyActive a i`. -/
theorem isExternallyActive_neg_iff {P : BasePolymatroid α} {a : α → ℤ} {i : α} :
    (-P).IsExternallyActive (-a) i ↔ P.IsInternallyActive a i := by
  simp only [isInternallyActive_iff, isExternallyActive_iff, neg_E, elemStep_neg, isBase_neg_iff,
    neg_neg]

@[simp] private lemma neg_intActFinset (P : BasePolymatroid α) (a : α → ℤ) :
    (-P).intActFinset (-a) = P.extActFinset a := by
  ext i; simp only [mem_intActFinset_iff, mem_extActFinset_iff, isInternallyActive_neg_iff]
@[simp] private lemma neg_extActFinset (P : BasePolymatroid α) (a : α → ℤ) :
    (-P).extActFinset (-a) = P.intActFinset a := by
  ext i; simp only [mem_intActFinset_iff, mem_extActFinset_iff, isExternallyActive_neg_iff]
private lemma neg_intInact (P : BasePolymatroid α) (a : α → ℤ) :
    (-P).intInact (-a) = P.extInact a := by
  simp [intInact_def, extInact_def, intAct_def, extAct_def]
private lemma neg_tuttePolyOrd (P : BasePolymatroid α) :
    (-P).tuttePolyOrd = MvPolynomial.rename (Equiv.swap 0 1) P.tuttePolyOrd := by
  rw [tuttePolyOrd_def, tuttePolyOrd_def, neg_basesFinset, Finset.sum_map, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  dsimp only [Function.Embedding.coeFn_mk]
  have hoi : (-P).onlyIntAct (-a) = P.onlyExtAct a := by simp [onlyIntAct_def, onlyExtAct_def]
  have hoe : (-P).onlyExtAct (-a) = P.onlyIntAct a := by simp [onlyIntAct_def, onlyExtAct_def]
  have hie : (-P).bothAct (-a) = P.bothAct a := by simp [bothAct_def, Finset.inter_comm]
  rw [tutteTermOrd_def, tutteTermOrd_def, hoi, hoe, hie]
  simp only [map_mul, map_pow, map_sub, map_add, map_one, MvPolynomial.rename_X,
    Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
private lemma neg_interiorPolyOrd (P : BasePolymatroid α) :
    (-P).interiorPolyOrd = P.exteriorPolyOrd := by
  rw [interiorPolyOrd_def, exteriorPolyOrd_def, neg_basesFinset, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ ↦ congrArg (Polynomial.X ^ ·) (P.neg_intInact a)

/-- **Laurent Recovery of `interiorPolyOrd`**:
`ξ^{|P.E|} 𝒯_P(ξ⁻¹, 1) = I_P(ξ)` inside `LaurentPolynomial ℤ`. -/
theorem toLaurent_interiorPolyOrd (P : BasePolymatroid α) :
    LaurentPolynomial.T (P.E.card : ℤ) *
        MvPolynomial.aeval ![LaurentPolynomial.T (-1), 1] P.tuttePolyOrd =
      Polynomial.toLaurent P.interiorPolyOrd := by
  rw [tuttePolyOrd_def, interiorPolyOrd_def, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [tutteTermOrd_def, Polynomial.toLaurent_X_pow]
  simp only [map_mul, map_pow, map_sub, map_add, map_one, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one,
    add_sub_cancel_right, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
  congr 1; have := P.onlyIntAct_add_bothAct a; have := P.intAct_add_intInact a; omega

/-- **Laurent Recovery of `exteriorPolyOrd`**:
`η^{|P.E|} 𝒯_P(1, η⁻¹) = X_P(η)` inside `LaurentPolynomial ℤ`. -/
theorem toLaurent_exteriorPolyOrd (P : BasePolymatroid α) :
    LaurentPolynomial.T (P.E.card : ℤ) *
        MvPolynomial.aeval ![1, LaurentPolynomial.T (-1)] P.tuttePolyOrd =
      Polynomial.toLaurent P.exteriorPolyOrd := by
  have h := (-P).toLaurent_interiorPolyOrd
  rw [neg_E, neg_interiorPolyOrd, neg_tuttePolyOrd, MvPolynomial.aeval_rename] at h
  have hswap : (![LaurentPolynomial.T (-1), (1 : LaurentPolynomial ℤ)] ∘ Equiv.swap 0 1) =
      ![1, LaurentPolynomial.T (-1)] := by ext i; fin_cases i <;> rfl
  rwa [hswap] at h

private lemma aeval_X_one_tuttePolyOrd (P : BasePolymatroid α) :
    MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] P.tuttePolyOrd =
      ∑ a ∈ P.basesFinset, Polynomial.X ^ P.intAct a := by
  rw [tuttePolyOrd_def, map_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [tutteTermOrd_def]
  simp only [map_mul, map_pow, map_sub, map_add, map_one, MvPolynomial.aeval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_pow, mul_one,
    add_sub_cancel_right, ← pow_add, onlyIntAct_add_bothAct]
private noncomputable def greedyBaseOrd (P : BasePolymatroid α) (x : α) : ℤ :=
  if x ∈ P.E then P.rk (P.E.filter (· ≤ x)) - P.rk (P.E.filter (· < x)) else 0
private lemma sum_greedyBaseOrd_of_downward (P : BasePolymatroid α) :
    ∀ (n : ℕ) (D : Finset α), D.card = n → D ⊆ P.E →
      (∀ u ∈ D, ∀ v ∈ P.E, v ≤ u → v ∈ D) → ∑ e ∈ D, greedyBaseOrd P e = P.rk D
  | 0, D, hcard, _, _ => by rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty, P.rk_empty]
  | n + 1, D, hcard, hDE, hdown => by
    let m := D.max' (Finset.card_pos.mp (by omega))
    have hmD : m ∈ D := Finset.max'_mem D _
    have hD_eq : D = P.E.filter (· ≤ m) := Finset.ext fun x ↦ by
      simp only [Finset.mem_filter]
      exact ⟨fun hx ↦ ⟨hDE hx, Finset.le_max' D x hx⟩, fun ⟨hxE, hxm⟩ ↦ hdown m hmD x hxE hxm⟩
    have hDe_eq : D.erase m = P.E.filter (· < m) := Finset.ext fun x ↦ by
      simp only [Finset.mem_erase, Finset.mem_filter]
      exact ⟨fun ⟨hxm, hxD⟩ ↦ ⟨hDE hxD, lt_of_le_of_ne (Finset.le_max' D x hxD) hxm⟩,
        fun ⟨hxE, hxm⟩ ↦ ⟨hxm.ne, hdown m hmD x hxE hxm.le⟩⟩
    have hdown' : ∀ u ∈ D.erase m, ∀ v ∈ P.E, v ≤ u → v ∈ D.erase m := by
      rw [hDe_eq]; intro u hu v hvE hvu
      exact Finset.mem_filter.mpr ⟨hvE, lt_of_le_of_lt hvu (Finset.mem_filter.mp hu).2⟩
    have hcard' : (D.erase m).card = n := by have := Finset.card_erase_of_mem hmD; omega
    have hgm : greedyBaseOrd P m = P.rk (P.E.filter (· ≤ m)) - P.rk (P.E.filter (· < m)) := by
      simp [greedyBaseOrd, hDE hmD]
    rw [← Finset.add_sum_erase D _ hmD, sum_greedyBaseOrd_of_downward P n (D.erase m) hcard'
      ((Finset.erase_subset m D).trans hDE) hdown', hgm, hDe_eq, ← hD_eq]; omega
private lemma sum_greedyBaseOrd_le_rk (P : BasePolymatroid α) :
    ∀ (n : ℕ) (I : Finset α), I.card = n → I ⊆ P.E → ∑ e ∈ I, greedyBaseOrd P e ≤ P.rk I
  | 0, I, hcard, _ => by rw [Finset.card_eq_zero.mp hcard, Finset.sum_empty, P.rk_empty]
  | n + 1, I, hcard, hIE => by
    let m := I.max' (Finset.card_pos.mp (by omega))
    have hmI : m ∈ I := Finset.max'_mem I _
    have hcard' : (I.erase m).card = n := by have := Finset.card_erase_of_mem hmI; omega
    have hInt : I ∩ P.E.filter (· < m) = I.erase m := Finset.ext fun x ↦ by
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hxI, _, hxm⟩ ↦ ⟨hxm.ne, hxI⟩,
        fun ⟨hxm, hxI⟩ ↦ ⟨hxI, hIE hxI, lt_of_le_of_ne (Finset.le_max' I x hxI) hxm⟩⟩
    have hU : I ∪ P.E.filter (· < m) = P.E.filter (· ≤ m) := Finset.ext fun x ↦ by
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h ↦ h.elim (fun hxI ↦ ⟨hIE hxI, Finset.le_max' I x hxI⟩)
        (fun ⟨hxE, hxm⟩ ↦ ⟨hxE, hxm.le⟩), fun ⟨hxE, hxm⟩ ↦
          (eq_or_lt_of_le hxm).elim (fun h ↦ Or.inl (h ▸ hmI)) fun hlt ↦ Or.inr ⟨hxE, hlt⟩⟩
    have hsub := P.rk_submod I (P.E.filter (· < m)); rw [hInt, hU] at hsub
    have hih := sum_greedyBaseOrd_le_rk P n (I.erase m) hcard' ((Finset.erase_subset m I).trans hIE)
    have hgm : greedyBaseOrd P m = P.rk (P.E.filter (· ≤ m)) - P.rk (P.E.filter (· < m)) := by
      simp [greedyBaseOrd, hIE hmI]
    rw [← Finset.add_sum_erase I _ hmI, hgm]; omega
private lemma isBase_greedyBaseOrd (P : BasePolymatroid α) : P.IsBase (greedyBaseOrd P) :=
  ⟨fun e he ↦ by simp [greedyBaseOrd, he],
    fun I hI ↦ sum_greedyBaseOrd_le_rk P I.card I rfl hI,
    sum_greedyBaseOrd_of_downward P P.E.card P.E rfl Finset.Subset.rfl fun _ _ _ hv _ ↦ hv⟩

/-- There is a unique integer base `a` of `P` with zero internal inactivity `P.intInact a = 0`
(Edmonds' `<`-greedy base). -/
theorem existsUnique_isBase_intInact_eq_zero (P : BasePolymatroid α) :
    ∃! a, P.IsBase a ∧ P.intInact a = 0 := by
  refine ⟨greedyBaseOrd P, ⟨isBase_greedyBaseOrd P, ?_⟩, fun a ⟨haB, ha0⟩ ↦ ?_⟩
  · have hall : P.intActFinset (greedyBaseOrd P) = P.E :=
      Finset.Subset.antisymm (P.intActFinset_subset_E _) fun i hiE ↦
        mem_intActFinset_iff.mpr ⟨hiE, fun j hjE hji hstep ↦ hji.not_ge
          (Finset.mem_filter.mp ((isBase_elemStep_iff (isBase_greedyBaseOrd P) hiE hjE).mp hstep _
            ⟨Finset.filter_subset _ P.E, sum_greedyBaseOrd_of_downward P _ _ rfl
              (Finset.filter_subset _ P.E) fun u hu v hvE hvu ↦
                Finset.mem_filter.mpr ⟨hvE, hvu.trans (Finset.mem_filter.mp hu).2⟩⟩
            (Finset.mem_filter.mpr ⟨hjE, le_rfl⟩))).2⟩
    simp [intInact_def, intAct_def, hall]
  · have hact_eq : P.intActFinset a = P.E := by
      apply Finset.eq_of_subset_of_card_le (P.intActFinset_subset_E a)
      rw [intInact_def, intAct_def] at ha0; omega
    have hdown_tight : ∀ D ⊆ P.E, (∀ u ∈ D, ∀ v ∈ P.E, v ≤ u → v ∈ D) → P.IsTight a D := by
      intro D hDE hdown; by_contra hnt
      obtain ⟨j, hjD, k, hkDiff, hkB⟩ := exists_elemStep_of_not_isTight haB hDE hnt
      obtain ⟨hkE, hkNotD⟩ := Finset.mem_sdiff.mp hkDiff
      exact (mem_intActFinset_iff.mp (hact_eq ▸ hkE)).2 j (hDE hjD)
        (lt_of_not_ge fun hle ↦ hkNotD (hdown j hjD k hkE hle)) hkB
    ext x; by_cases hxE : x ∈ P.E
    · have ht_le := hdown_tight (P.E.filter (· ≤ x)) (Finset.filter_subset _ P.E) fun u hu v hvE h ↦
        Finset.mem_filter.mpr ⟨hvE, h.trans (Finset.mem_filter.mp hu).2⟩
      have ht_lt := hdown_tight (P.E.filter (· < x)) (Finset.filter_subset _ P.E) fun u hu v hvE h ↦
        Finset.mem_filter.mpr ⟨hvE, lt_of_le_of_lt h (Finset.mem_filter.mp hu).2⟩
      have hins : P.E.filter (· ≤ x) = insert x (P.E.filter (· < x)) := Finset.ext fun y ↦ by
        simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hyE, hyx⟩ ↦ (eq_or_lt_of_le hyx).elim Or.inl fun hlt ↦ Or.inr ⟨hyE, hlt⟩,
          fun h ↦ h.elim (fun hyx ↦ ⟨hyx ▸ hxE, hyx.le⟩) fun ⟨hyE, hlt⟩ ↦ ⟨hyE, hlt.le⟩⟩
      have hsum : ∑ e ∈ P.E.filter (· ≤ x), a e = a x + P.rk (P.E.filter (· < x)) := by
        rw [hins, Finset.sum_insert (by simp), ht_lt.2]
      have h1 := ht_le.2; simp only [greedyBaseOrd, hxE, ↓reduceIte]; omega
    · simp [greedyBaseOrd, hxE, haB.apply_eq_zero_of_notMem hxE]

/-- There is a unique integer base `a` of `P` with zero external inactivity `P.extInact a = 0`. -/
theorem existsUnique_isBase_extInact_eq_zero (P : BasePolymatroid α) :
    ∃! a, P.IsBase a ∧ P.extInact a = 0 := by
  obtain ⟨b, ⟨hbB, hb0⟩, huniq⟩ := (-P).existsUnique_isBase_intInact_eq_zero
  refine ⟨-b, ⟨isBase_neg_iff.mp hbB, ?_⟩, fun a ⟨haB, ha0⟩ ↦ ?_⟩
  · have h := P.neg_intInact (-b); rw [neg_neg] at h; exact h.symm.trans hb0
  · rw [← neg_neg a, huniq (-a) ⟨by simp [haB], (P.neg_intInact a).trans ha0⟩]

end OrderedActivities

/-! ### 2. Tight-Subset Characterization of Activities -/

section TightCharacterization
variable {α : Type*} [LinearOrder α]

private lemma isTight_biUnion_finset {ι : Type*} {P : BasePolymatroid α} {a : α → ℤ}
    (ha : P.IsBase a) (S : Finset ι) (F : ι → Finset α)
    (hF : ∀ x ∈ S, P.IsTight a (F x)) : P.IsTight a (S.biUnion F) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S' _ ih =>
    rw [Finset.biUnion_insert]
    exact (hF x (Finset.mem_insert_self x S')).union ha
      (ih fun y hy ↦ hF y (Finset.mem_insert_of_mem hy))

/-- **Internal Activity via Tight Complements**: for a base `a` of `P` and `i ∈ P.E`, `i` is
internally active iff `i = min_< I` for some nonempty `I ⊆ P.E` whose complement `P.E \ I` is
`a`-tight. -/
theorem isInternallyActive_iff_exists_isTight_sdiff {P : BasePolymatroid α} {a : α → ℤ}
    (ha : P.IsBase a) {i : α} (hi : i ∈ P.E) :
    P.IsInternallyActive a i ↔
      ∃ I ⊆ P.E, ∃ hne : I.Nonempty, I.min' hne = i ∧ P.IsTight a (P.E \ I) := by
  classical
  rw [isInternallyActive_iff, and_iff_right hi]
  refine ⟨fun hact ↦ ?_, fun ⟨I, _, hne, hmin, htight⟩ j hjE hji hstep ↦ ?_⟩
  · let fam := P.E.powerset.filter (fun S ↦ P.IsTight a S ∧ i ∉ S)
    let S := fam.biUnion id
    have hStight : P.IsTight a S :=
      isTight_biUnion_finset ha fam id fun T hT ↦ (Finset.mem_filter.mp hT).2.1
    have hiNotS : i ∉ S := fun hmem ↦ by
      rcases Finset.mem_biUnion.mp hmem with ⟨T, hT, hiT⟩
      exact (Finset.mem_filter.mp hT).2.2 hiT
    have hj_mem_S : ∀ j ∈ P.E, j < i → j ∈ S := fun j hjE hji ↦ by
      have hnot := (isBase_elemStep_iff ha hi hjE).not.mp (hact j hjE hji); push Not at hnot
      obtain ⟨T, hT, hjT, hiT⟩ := hnot
      exact Finset.subset_biUnion_of_mem id
        (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT.1, hT, hiT⟩) hjT
    let I := P.E \ S
    have hiI : i ∈ I := Finset.mem_sdiff.mpr ⟨hi, hiNotS⟩
    refine ⟨I, Finset.sdiff_subset, ⟨i, hiI⟩, le_antisymm (Finset.min'_le I i hiI) ?_, ?_⟩
    · refine Finset.le_min' I ⟨i, hiI⟩ i fun x hxI ↦ ?_
      obtain ⟨hxE, hxNotS⟩ := Finset.mem_sdiff.mp hxI
      exact le_of_not_gt fun hxi ↦ hxNotS (hj_mem_S x hxE hxi)
    · rwa [Finset.sdiff_sdiff_eq_self hStight.1]
  · have hiI : i ∈ I := hmin ▸ Finset.min'_mem I hne
    have hjNotI : j ∉ I := fun hjI ↦ hji.not_ge (hmin ▸ Finset.min'_le I j hjI)
    exact (Finset.mem_sdiff.mp ((isBase_elemStep_iff ha hi hjE).mp hstep (P.E \ I) htight
      (Finset.mem_sdiff.mpr ⟨hjE, hjNotI⟩))).2 hiI

/-- **External Activity via Tight Subsets**: for a base `a` of `P` and `i ∈ P.E`, `i` is externally
active iff `i = min_< I'` for some nonempty `a`-tight subset `I' ⊆ P.E`. -/
theorem isExternallyActive_iff_exists_isTight {P : BasePolymatroid α} {a : α → ℤ}
    (ha : P.IsBase a) {i : α} (hi : i ∈ P.E) :
    P.IsExternallyActive a i ↔
      ∃ I' ⊆ P.E, ∃ hne : I'.Nonempty, I'.min' hne = i ∧ P.IsTight a I' := by
  have hnegB : (-P).IsBase (-a) := by simp [ha]
  rw [← isInternallyActive_neg_iff, isInternallyActive_iff_exists_isTight_sdiff hnegB hi]
  simp only [neg_E]
  refine ⟨fun ⟨I, hIE, hne, hmin, ht⟩ ↦ ⟨I, hIE, hne, hmin, ?_⟩,
    fun ⟨I, hIE, hne, hmin, ht⟩ ↦ ⟨I, hIE, hne, hmin, ?_⟩⟩
  · have ht' := (isTight_neg_iff ha (Finset.sdiff_subset : P.E \ I ⊆ P.E)).mp ht
    rwa [Finset.sdiff_sdiff_eq_self hIE] at ht'
  · rw [isTight_neg_iff ha Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hIE]; exact ht

end TightCharacterization

/-! ### 3. Order Invariance via Adjacent-Transposition Fiber Decomposition -/

section OrderInvariance

private noncomputable def actBool : Bool → Bool → MvPolynomial (Fin 2) ℤ
  | true, true => MvPolynomial.X 0 + MvPolynomial.X 1 - 1
  | true, false => MvPolynomial.X 0
  | false, true => MvPolynomial.X 1
  | false, false => 1
private noncomputable def actFactor (ia ea : Prop) : MvPolynomial (Fin 2) ℤ :=
  actBool (@decide ia (Classical.dec ia)) (@decide ea (Classical.dec ea))
private lemma decide_of_true {Q : Prop} (h : Q) : @decide Q (Classical.dec Q) = true :=
  @decide_eq_true Q (Classical.dec Q) h
private lemma decide_of_false {Q : Prop} (h : ¬ Q) : @decide Q (Classical.dec Q) = false :=
  @decide_eq_false Q (Classical.dec Q) h
private lemma decide_congr {A B : Prop} (h : A ↔ B) :
    @decide A (Classical.dec A) = @decide B (Classical.dec B) := by cases propext h; rfl
private lemma decide_imp_true {A B : Prop} (h : A → B)
    (ha : @decide A (Classical.dec A) = true) : @decide B (Classical.dec B) = true :=
  decide_of_true (h (@of_decide_eq_true A (Classical.dec A) ha))
private lemma actFactor_congr {ia₁ ia₂ ea₁ ea₂ : Prop} (h₁ : ia₁ ↔ ia₂) (h₂ : ea₁ ↔ ea₂) :
    actFactor ia₁ ea₁ = actFactor ia₂ ea₂ := by cases propext h₁; cases propext h₂; rfl
@[simp] private lemma actFactor_false_false : actFactor False False = 1 := by
  rw [actFactor, decide_of_false not_false]; rfl
private lemma actBool_pair_id_IL (W : MvPolynomial (Fin 2) ℤ) (e₀ e₁ e₂ : Bool)
    (h₁ : e₀ = true → e₁ = true) (h₂ : e₀ = true → e₂ = true) :
    W * (actBool true e₀ * actBool false e₁) + W * (actBool true e₂ * actBool true false) =
      W * (actBool true false * actBool true e₁) + W * (actBool false e₂ * actBool true e₀) := by
  cases e₀ <;> cases e₁ <;> cases e₂ <;>
    first
      | (exfalso; exact Bool.false_ne_true (h₁ rfl))
      | (exfalso; exact Bool.false_ne_true (h₂ rfl))
      | (dsimp [actBool]; ring)
private lemma actBool_pair_id_EL (W : MvPolynomial (Fin 2) ℤ) (i₁ i₂ : Bool) :
    W * (actBool i₁ true * actBool false true) + W * (actBool false true * actBool i₂ false) =
      W * (actBool i₁ false * actBool false true) + W * (actBool false true * actBool i₂ true) := by
  cases i₁ <;> cases i₂ <;> (dsimp [actBool]; ring)
private noncomputable def elemWeight {α : Type*} [LinearOrder α] (P : BasePolymatroid α)
    (v : α → ℤ) (u : α) : MvPolynomial (Fin 2) ℤ :=
  actFactor (P.IsInternallyActive v u) (P.IsExternallyActive v u)
private lemma prod_elemWeight_eq_tutteTermOrd {α : Type*} [LinearOrder α] (P : BasePolymatroid α)
    (v : α → ℤ) : ∏ u ∈ P.E, elemWeight P v u = P.tutteTermOrd v := by
  have heq : ∀ u ∈ P.E, elemWeight P v u =
      if u ∈ P.intActFinset v then
        if u ∈ P.extActFinset v then MvPolynomial.X 0 + MvPolynomial.X 1 - 1 else MvPolynomial.X 0
      else if u ∈ P.extActFinset v then MvPolynomial.X 1 else 1 := fun u _ ↦ by
    by_cases h1 : P.IsInternallyActive v u <;> by_cases h2 : P.IsExternallyActive v u
    · rw [elemWeight, actFactor, decide_of_true h1, decide_of_true h2]
      simp only [mem_intActFinset_iff, mem_extActFinset_iff, h1, h2, ↓reduceIte]; rfl
    · rw [elemWeight, actFactor, decide_of_true h1, decide_of_false h2]
      simp only [mem_intActFinset_iff, mem_extActFinset_iff, h1, h2, ↓reduceIte]; rfl
    · rw [elemWeight, actFactor, decide_of_false h1, decide_of_true h2]
      simp only [mem_intActFinset_iff, mem_extActFinset_iff, h1, h2, ↓reduceIte]; rfl
    · rw [elemWeight, actFactor, decide_of_false h1, decide_of_false h2]
      simp only [mem_intActFinset_iff, mem_extActFinset_iff, h1, h2, ↓reduceIte]; rfl
  rw [Finset.prod_congr rfl heq, Finset.prod_ite, Finset.prod_ite, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const, Finset.prod_const, Finset.prod_const_one, mul_one]
  have hI : P.E.filter (· ∈ P.intActFinset v) = P.intActFinset v :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (P.intActFinset_subset_E v))
  have hIE : (P.E.filter (· ∈ P.intActFinset v)).filter (· ∈ P.extActFinset v) =
      P.intActFinset v ∩ P.extActFinset v := by rw [hI, Finset.filter_mem_eq_inter]
  have hIdiff : (P.E.filter (· ∈ P.intActFinset v)).filter (· ∉ P.extActFinset v) =
      P.intActFinset v \ P.extActFinset v := by rw [hI]; ext x; simp
  have hEdiff : (P.E.filter (· ∉ P.intActFinset v)).filter (· ∈ P.extActFinset v) =
      P.extActFinset v \ P.intActFinset v := Finset.ext fun x ↦ by
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨_, hxI⟩, hxE⟩ ↦ ⟨hxE, hxI⟩,
      fun ⟨hxE, hxI⟩ ↦ ⟨⟨P.extActFinset_subset_E v hxE, hxI⟩, hxE⟩⟩
  rw [hIE, hIdiff, hEdiff, ← bothAct_def, ← onlyIntAct_def, ← onlyExtAct_def, tutteTermOrd_def]
  ring
private lemma isBase_elemStep_trans {α : Type*} {P : BasePolymatroid α} {v : α → ℤ}
    (hv : P.IsBase v) {x y z : α} (hx : x ∈ P.E) (hy : y ∈ P.E) (hz : z ∈ P.E)
    (hxy : P.IsBase (elemStep v x y)) (hyz : P.IsBase (elemStep v y z)) :
    P.IsBase (elemStep v x z) := by
  classical rw [isBase_elemStep_iff hv hx hz]
  exact fun S hS hzS ↦ (isBase_elemStep_iff hv hx hy).mp hxy S hS
    ((isBase_elemStep_iff hv hy hz).mp hyz S hS hzS)
private lemma eq_or_eq_of_lt_elemStep {β : Type*} {r s : β} {u v : β → ℤ}
    (hagree : ∀ e, e ≠ r → e ≠ s → u e = v e) (hr : u r < v r) {x y l : β}
    (hlt : v l < elemStep u x y l) : l = s ∨ l = y := by
  by_contra hnot; push Not at hnot; rw [elemStep_def] at hlt
  simp only [hnot.2, ↓reduceIte] at hlt
  by_cases hlr : l = r
  · rw [hlr] at hlt; split_ifs at hlt <;> omega
  · rw [hagree l hlr hnot.1] at hlt; split_ifs at hlt <;> omega
private lemma eq_or_eq_of_elemStep_lt {β : Type*} {r s : β} {u v : β → ℤ}
    (hagree : ∀ e, e ≠ r → e ≠ s → u e = v e) (hs : v s < u s) {x y l : β}
    (hlt : elemStep u x y l < v l) : l = r ∨ l = x := by
  by_contra hnot; push Not at hnot; rw [elemStep_def] at hlt
  simp only [hnot.2, ↓reduceIte] at hlt
  by_cases hls : l = s
  · rw [hls] at hlt; split_ifs at hlt <;> omega
  · rw [hagree l hnot.1 hls] at hlt; split_ifs at hlt <;> omega
private abbrev swapOrder {α : Type*} [LinearOrder α] (p q : α) : LinearOrder α :=
  LinearOrder.lift' (Equiv.swap p q) (Equiv.injective _)

section SwapOrderAux
variable {α : Type*} [LinearOrder α] {P : BasePolymatroid α} {p q : α}

private lemma swap_lt_iff_of_ne (hpq : p < q) (hadj : ∀ z ∈ P.E, ¬ (p < z ∧ z < q))
    {u j : α} (hu : u ∈ P.E) (hup : u ≠ p) (huq : u ≠ q) :
    @LT.lt α (swapOrder p q).toLT j u ↔ j < u := by
  change Equiv.swap p q j < Equiv.swap p q u ↔ j < u
  rw [Equiv.swap_apply_of_ne_of_ne hup huq]
  have hp_iff_q : p < u ↔ q < u :=
    ⟨fun hpu ↦ lt_of_le_of_ne (le_of_not_gt fun huq' ↦ hadj u hu ⟨hpu, huq'⟩) huq.symm,
      fun hqu ↦ hpq.trans hqu⟩
  by_cases hjp : j = p
  · rw [hjp, Equiv.swap_apply_left]; exact hp_iff_q.symm
  · by_cases hjq : j = q
    · rw [hjq, Equiv.swap_apply_right]; exact hp_iff_q
    · rw [Equiv.swap_apply_of_ne_of_ne hjp hjq]
private lemma lt_q_iff_of_adj (hpq : p < q) (hadj : ∀ z ∈ P.E, ¬ (p < z ∧ z < q))
    {j : α} (hj : j ∈ P.E) : j < q ↔ j < p ∨ j = p :=
  ⟨fun hjq ↦ lt_or_eq_of_le (le_of_not_gt fun hpj ↦ hadj j hj ⟨hpj, hjq⟩),
    fun h ↦ h.elim (fun hjp ↦ hjp.trans hpq) fun hjp ↦ hjp ▸ hpq⟩
private lemma swap_lt_q_iff_of_adj (hpq : p < q) {j : α} :
    @LT.lt α (swapOrder p q).toLT j q ↔ j < p := by
  change Equiv.swap p q j < Equiv.swap p q q ↔ j < p; rw [Equiv.swap_apply_right]
  by_cases hjp : j = p
  · rw [hjp, Equiv.swap_apply_left]
    exact ⟨fun h ↦ (hpq.not_gt h).elim, fun h ↦ (lt_irrefl p h).elim⟩
  · by_cases hjq : j = q
    · rw [hjq, Equiv.swap_apply_right]
      exact ⟨fun h ↦ (lt_irrefl p h).elim, fun h ↦ (hpq.not_gt h).elim⟩
    · rw [Equiv.swap_apply_of_ne_of_ne hjp hjq]
private lemma swap_lt_p_iff_of_adj (hpq : p < q) (hadj : ∀ z ∈ P.E, ¬ (p < z ∧ z < q))
    {j : α} (hj : j ∈ P.E) : @LT.lt α (swapOrder p q).toLT j p ↔ j < p ∨ j = q := by
  change Equiv.swap p q j < Equiv.swap p q p ↔ j < p ∨ j = q; rw [Equiv.swap_apply_left]
  by_cases hjp : j = p
  · rw [hjp, Equiv.swap_apply_left]; simp [hpq.ne]
  · by_cases hjq : j = q
    · rw [hjq, Equiv.swap_apply_right]; simp [hpq]
    · rw [Equiv.swap_apply_of_ne_of_ne hjp hjq, lt_q_iff_of_adj hpq hadj hj]; simp [hjp, hjq]
private lemma elemWeight_swap_eq_of_ne (hpq : p < q) (hadj : ∀ z ∈ P.E, ¬ (p < z ∧ z < q))
    (v : α → ℤ) {u : α} (hu : u ∈ P.E) (hup : u ≠ p) (huq : u ≠ q) :
    @elemWeight α (swapOrder p q) P v u = elemWeight P v u :=
  actFactor_congr
    (and_congr_right fun _ ↦ forall₂_congr fun _j _ ↦
      imp_congr_left (swap_lt_iff_of_ne hpq hadj hu hup huq))
    (and_congr_right fun _ ↦ forall₂_congr fun _j _ ↦
      imp_congr_left (swap_lt_iff_of_ne hpq hadj hu hup huq))
private lemma endpoint_IL_iff (hpq : p < q) {a b : α → ℤ} (ha : P.IsBase a) (hb : P.IsBase b)
    (hagree : ∀ e, e ≠ p → e ≠ q → a e = b e) (hp_lt : a p < b p) (hq_lt : b q < a q) :
    (∀ u ∈ P.E, u < p → ¬ P.IsBase (elemStep a q u)) ↔
      (∀ u ∈ P.E, u < p → ¬ P.IsBase (elemStep b p u)) := by
  have hagree' : ∀ e, e ≠ q → e ≠ p → b e = a e := fun e h1 h2 ↦ (hagree e h2 h1).symm
  refine forall₂_congr fun u huE ↦ imp_congr_right fun hup ↦ not_congr ⟨fun ha' ↦ ?_, fun hb' ↦ ?_⟩
  · have hup' : u ≠ p := hup.ne; have huq' : u ≠ q := (hup.trans hpq).ne
    have hau : b u < elemStep a q u u := by
      simp only [elemStep_apply, hagree u hup' huq', huq', ↓reduceIte]; omega
    obtain ⟨l, _, hlt, _, hstep⟩ := P.isBasePolymatroidSet_basesFinset.exchange _
      (mem_basesFinset_iff.mpr ha') _ (mem_basesFinset_iff.mpr hb) u huE hau
    rcases eq_or_eq_of_elemStep_lt hagree hq_lt hlt with hlp | hlq
    · rw [hlp] at hstep; exact mem_basesFinset_iff.mp hstep
    · rw [hlq] at hlt; simp only [elemStep_apply, huq'.symm, ↓reduceIte] at hlt; omega
  · have hup' : u ≠ p := hup.ne; have huq' : u ≠ q := (hup.trans hpq).ne
    have hbu : a u < elemStep b p u u := by
      simp only [elemStep_apply, hagree u hup' huq', hup', ↓reduceIte]; omega
    obtain ⟨l, _, hlt, _, hstep⟩ := P.isBasePolymatroidSet_basesFinset.exchange _
      (mem_basesFinset_iff.mpr hb') _ (mem_basesFinset_iff.mpr ha) u huE hbu
    rcases eq_or_eq_of_elemStep_lt hagree' hp_lt hlt with hlq | hlp
    · rw [hlq] at hstep; exact mem_basesFinset_iff.mp hstep
    · rw [hlp] at hlt; simp only [elemStep_apply, hup'.symm, ↓reduceIte] at hlt; omega
private lemma endpoint_EL_iff (hpq : p < q) {a b : α → ℤ} (ha : P.IsBase a) (hb : P.IsBase b)
    (hagree : ∀ e, e ≠ p → e ≠ q → a e = b e) (hp_lt : a p < b p) (hq_lt : b q < a q) :
    (∀ u ∈ P.E, u < p → ¬ P.IsBase (elemStep a u p)) ↔
      (∀ u ∈ P.E, u < p → ¬ P.IsBase (elemStep b u q)) := by
  have h := @endpoint_IL_iff α _ (-P) p q hpq (-b) (-a) (by simp [hb]) (by simp [ha])
    (fun e hep heq ↦ by simp [hagree e hep heq]) (by simp [hp_lt]) (by simp [hq_lt])
  simpa only [neg_E, elemStep_neg, isBase_neg_iff, neg_neg] using h.symm
private lemma elemStep_cancel_mid {β : Type*} (v : β → ℤ) (u j r : β) :
    elemStep (elemStep v u j) r u = elemStep v r j := by
  classical ext k; simp only [elemStep_apply]; omega
private lemma endpoint_outer_eq_of_IL (hpq : p < q) (hadj : ∀ z ∈ P.E, ¬ (p < z ∧ z < q))
    {a b : α → ℤ} (ha : P.IsBase a) (hb : P.IsBase b)
    (hagree : ∀ e, e ≠ p → e ≠ q → a e = b e) (hp_lt : a p < b p) (hq_lt : b q < a q)
    (hILa : ∀ w ∈ P.E, w < p → ¬ P.IsBase (elemStep a q w))
    (hILb : ∀ w ∈ P.E, w < p → ¬ P.IsBase (elemStep b p w))
    {u : α} (hu : u ∈ P.E) (hup : u ≠ p) (huq : u ≠ q) :
    (P.IsInternallyActive a u ↔ P.IsInternallyActive b u) ∧
    (P.IsExternallyActive a u ↔ P.IsExternallyActive b u) := by
  have hagree' : ∀ e, e ≠ q → e ≠ p → b e = a e := fun e h1 h2 ↦ (hagree e h2 h1).symm
  have hu_cases : u < p ∨ q < u :=
    (lt_or_gt_of_ne hup).imp_right fun hgt ↦
      lt_of_le_of_ne (le_of_not_gt fun huq' ↦ hadj u hu ⟨hgt, huq'⟩) huq.symm
  refine ⟨and_congr_right fun _ ↦ ⟨fun haAct j hjE hju hb' ↦ ?_, fun hbAct j hjE hju ha' ↦ ?_⟩,
    and_congr_right fun _ ↦ ⟨fun haAct j hjE hju hb' ↦ ?_, fun hbAct j hjE hju ha' ↦ ?_⟩⟩
  · have hlt_u : elemStep b u j u < a u := by
      simp only [elemStep_apply, hagree u hup huq, hju.ne.symm, ↓reduceIte]; omega
    obtain ⟨l, hlE, hlt, hstepA, hstepB⟩ := P.isBasePolymatroidSet_basesFinset.exchange _
      (mem_basesFinset_iff.mpr ha) _ (mem_basesFinset_iff.mpr hb') u hu hlt_u
    rcases eq_or_eq_of_lt_elemStep hagree' hq_lt hlt with hlp | hlj
    · rw [hlp] at hstepA hstepB hlE
      exact hu_cases.elim
        (fun h ↦ by rw [elemStep_cancel_mid] at hstepB
                    exact hILb j hjE (hju.trans h) (mem_basesFinset_iff.mp hstepB))
        (fun h ↦ haAct p hlE (hpq.trans h) (mem_basesFinset_iff.mp hstepA))
    · rw [hlj] at hstepA; exact haAct j hjE hju (mem_basesFinset_iff.mp hstepA)
  · have hlt_u : elemStep a u j u < b u := by
      simp only [elemStep_apply, hagree u hup huq, hju.ne.symm, ↓reduceIte]; omega
    obtain ⟨l, hlE, hlt, hstepB, hstepA⟩ := P.isBasePolymatroidSet_basesFinset.exchange _
      (mem_basesFinset_iff.mpr hb) _ (mem_basesFinset_iff.mpr ha') u hu hlt_u
    rcases eq_or_eq_of_lt_elemStep hagree hp_lt hlt with hlq | hlj
    · rw [hlq] at hstepB hstepA hlE
      exact hu_cases.elim
        (fun h ↦ by rw [elemStep_cancel_mid] at hstepA
                    exact hILa j hjE (hju.trans h) (mem_basesFinset_iff.mp hstepA))
        (fun h ↦ hbAct q hlE h (mem_basesFinset_iff.mp hstepB))
    · rw [hlj] at hstepB; exact hbAct j hjE hju (mem_basesFinset_iff.mp hstepB)
  · have hlt_u : a u < elemStep b j u u := by
      simp only [elemStep_apply, hagree u hup huq, hju.ne.symm, ↓reduceIte]; omega
    obtain ⟨l, hlE, hlt, _, hstepA⟩ := P.isBasePolymatroidSet_basesFinset.exchange _
      (mem_basesFinset_iff.mpr hb') _ (mem_basesFinset_iff.mpr ha) u hu hlt_u
    rcases eq_or_eq_of_elemStep_lt hagree' hp_lt hlt with hlq | hlj
    · rw [hlq] at hstepA hlE
      exact hu_cases.elim (fun h ↦ hILa u hu h (mem_basesFinset_iff.mp hstepA))
        (fun h ↦ haAct q hlE h (mem_basesFinset_iff.mp hstepA))
    · rw [hlj] at hstepA; exact haAct j hjE hju (mem_basesFinset_iff.mp hstepA)
  · have hlt_u : b u < elemStep a j u u := by
      simp only [elemStep_apply, hagree u hup huq, hju.ne.symm, ↓reduceIte]; omega
    obtain ⟨l, hlE, hlt, _, hstepB⟩ := P.isBasePolymatroidSet_basesFinset.exchange _
      (mem_basesFinset_iff.mpr ha') _ (mem_basesFinset_iff.mpr hb) u hu hlt_u
    rcases eq_or_eq_of_elemStep_lt hagree hq_lt hlt with hlp | hlj
    · rw [hlp] at hstepB hlE
      exact hu_cases.elim (fun h ↦ hILb u hu h (mem_basesFinset_iff.mp hstepB))
        (fun h ↦ hbAct p hlE (hpq.trans h) (mem_basesFinset_iff.mp hstepB))
    · rw [hlj] at hstepB; exact hbAct j hjE hju (mem_basesFinset_iff.mp hstepB)
private lemma endpoint_outer_eq_of_EL (hpq : p < q) (hadj : ∀ z ∈ P.E, ¬ (p < z ∧ z < q))
    {a b : α → ℤ} (ha : P.IsBase a) (hb : P.IsBase b)
    (hagree : ∀ e, e ≠ p → e ≠ q → a e = b e) (hp_lt : a p < b p) (hq_lt : b q < a q)
    (hELa : ∀ w ∈ P.E, w < p → ¬ P.IsBase (elemStep a w p))
    (hELb : ∀ w ∈ P.E, w < p → ¬ P.IsBase (elemStep b w q))
    {u : α} (hu : u ∈ P.E) (hup : u ≠ p) (huq : u ≠ q) :
    (P.IsInternallyActive a u ↔ P.IsInternallyActive b u) ∧
    (P.IsExternallyActive a u ↔ P.IsExternallyActive b u) := by
  have hneg := @endpoint_outer_eq_of_IL α _ (-P) p q hpq (by simpa using hadj) (-b) (-a)
    (by simp [hb]) (by simp [ha])
    (fun e hep heq ↦ by simp [hagree e hep heq]) (by simp [hp_lt]) (by simp [hq_lt])
    (fun w hwE hwp ↦ by simp [elemStep_neg, hELb w hwE hwp])
    (fun w hwE hwp ↦ by simp [elemStep_neg, hELa w hwE hwp]) u (by simpa using hu) hup huq
  simp only [isInternallyActive_neg_iff, isExternallyActive_neg_iff] at hneg
  exact ⟨hneg.2.symm, hneg.1.symm⟩
private lemma pq_term_split (hp : p ∈ P.E) (hq : q ∈ P.E) (hpq : p < q)
    (hadj : ∀ z ∈ P.E, ¬ (p < z ∧ z < q)) (v : α → ℤ) :
    P.tutteTermOrd v =
      (∏ u ∈ (P.E.erase p).erase q, elemWeight P v u) * (elemWeight P v p * elemWeight P v q) ∧
    @tutteTermOrd α (swapOrder p q) P v =
      (∏ u ∈ (P.E.erase p).erase q, elemWeight P v u) *
        (@elemWeight α (swapOrder p q) P v p * @elemWeight α (swapOrder p q) P v q) := by
  have hq_mem : q ∈ P.E.erase p := Finset.mem_erase.mpr ⟨hpq.ne.symm, hq⟩
  refine ⟨by rw [← prod_elemWeight_eq_tutteTermOrd, ← Finset.mul_prod_erase P.E _ hp,
    ← Finset.mul_prod_erase (P.E.erase p) _ hq_mem]; ring, ?_⟩
  rw [← @prod_elemWeight_eq_tutteTermOrd α (swapOrder p q),
    ← Finset.mul_prod_erase P.E _ hp, ← Finset.mul_prod_erase (P.E.erase p) _ hq_mem]
  have hout : ∏ u ∈ (P.E.erase p).erase q, @elemWeight α (swapOrder p q) P v u =
      ∏ u ∈ (P.E.erase p).erase q, elemWeight P v u := Finset.prod_congr rfl fun u hu ↦ by
    obtain ⟨huq, hupE⟩ := Finset.mem_erase.mp hu
    obtain ⟨hup, huE⟩ := Finset.mem_erase.mp hupE
    exact elemWeight_swap_eq_of_ne hpq hadj v huE hup huq
  rw [hout]; ring
private def intLt {α : Type*} [LT α] (P : BasePolymatroid α) (p : α) (v : α → ℤ) (r : α) : Prop :=
  ∀ u ∈ P.E, u < p → ¬ P.IsBase (elemStep v r u)
private def extLt {α : Type*} [LT α] (P : BasePolymatroid α) (p : α) (v : α → ℤ) (r : α) : Prop :=
  ∀ u ∈ P.E, u < p → ¬ P.IsBase (elemStep v u r)
private lemma pq_elemWeights (hp : p ∈ P.E) (hq : q ∈ P.E) (hpq : p < q)
    (hadj : ∀ z ∈ P.E, ¬ (p < z ∧ z < q)) (v : α → ℤ) :
    elemWeight P v p = actFactor (intLt P p v p) (extLt P p v p) ∧
    elemWeight P v q = actFactor (intLt P p v q ∧ ¬ P.IsBase (elemStep v q p))
      (extLt P p v q ∧ ¬ P.IsBase (elemStep v p q)) ∧
    @elemWeight α (swapOrder p q) P v p = actFactor (intLt P p v p ∧ ¬ P.IsBase (elemStep v p q))
      (extLt P p v p ∧ ¬ P.IsBase (elemStep v q p)) ∧
    @elemWeight α (swapOrder p q) P v q = actFactor (intLt P p v q) (extLt P p v q) := by
  have hq_split (Q : α → Prop) : (∀ j ∈ P.E, j < q → Q j) ↔ (∀ u ∈ P.E, u < p → Q u) ∧ Q p :=
    ⟨fun h ↦ ⟨fun u hu hup ↦ h u hu (hup.trans hpq), h p hp hpq⟩,
      fun ⟨h1, h2⟩ j hj hjq ↦ ((lt_q_iff_of_adj hpq hadj hj).mp hjq).elim (h1 j hj)
        fun hjp ↦ hjp ▸ h2⟩
  have hp_split (Q : α → Prop) :
      (∀ j ∈ P.E, @LT.lt α (swapOrder p q).toLT j p → Q j) ↔ (∀ u ∈ P.E, u < p → Q u) ∧ Q q :=
    ⟨fun h ↦ ⟨fun u hu hup ↦ h u hu ((swap_lt_p_iff_of_adj hpq hadj hu).mpr (Or.inl hup)),
        h q hq ((swap_lt_p_iff_of_adj hpq hadj hq).mpr (Or.inr rfl))⟩,
      fun ⟨h1, h2⟩ j hj hjp ↦ ((swap_lt_p_iff_of_adj hpq hadj hj).mp hjp).elim (h1 j hj)
        fun hjq ↦ hjq ▸ h2⟩
  exact ⟨actFactor_congr (and_iff_right hp) (and_iff_right hp),
    actFactor_congr ((and_iff_right hq).trans (hq_split _)) ((and_iff_right hq).trans (hq_split _)),
    actFactor_congr ((and_iff_right hp).trans (hp_split _)) ((and_iff_right hp).trans (hp_split _)),
    actFactor_congr
      ((and_iff_right hq).trans
        (forall₂_congr fun _j _ ↦ imp_congr_left (swap_lt_q_iff_of_adj hpq)))
      ((and_iff_right hq).trans
        (forall₂_congr fun _j _ ↦ imp_congr_left (swap_lt_q_iff_of_adj hpq)))⟩
private lemma endpoint_pair_sum_eq (hp : p ∈ P.E) (hq : q ∈ P.E) (hpq : p < q)
    (hadj : ∀ z ∈ P.E, ¬ (p < z ∧ z < q)) {a b : α → ℤ} (ha : P.IsBase a) (hb : P.IsBase b)
    (hagree : ∀ e, e ≠ p → e ≠ q → a e = b e) (hp_lt : a p < b p) (hq_lt : b q < a q)
    (ha_pq : ¬ P.IsBase (elemStep a p q)) (ha_qp : P.IsBase (elemStep a q p))
    (hb_pq : P.IsBase (elemStep b p q)) (hb_qp : ¬ P.IsBase (elemStep b q p)) :
    P.tutteTermOrd a + P.tutteTermOrd b =
      @tutteTermOrd α (swapOrder p q) P a + @tutteTermOrd α (swapOrder p q) P b := by
  obtain ⟨ha1, ha2⟩ := pq_term_split hp hq hpq hadj a
  obtain ⟨hb1, hb2⟩ := pq_term_split hp hq hpq hadj b
  obtain ⟨wa_p, wa_q, wa_p', wa_q'⟩ := pq_elemWeights hp hq hpq hadj a
  obtain ⟨wb_p, wb_q, wb_p', wb_q'⟩ := pq_elemWeights hp hq hpq hadj b
  have hIL_iff : intLt P p a q ↔ intLt P p b p := endpoint_IL_iff hpq ha hb hagree hp_lt hq_lt
  have hEL_iff : extLt P p a p ↔ extLt P p b q := endpoint_EL_iff hpq ha hb hagree hp_lt hq_lt
  have hIL_a : intLt P p a q → intLt P p a p :=
    fun h u hu hup hstep ↦ h u hu hup (isBase_elemStep_trans ha hq hp hu ha_qp hstep)
  have hEL_a : extLt P p a p → extLt P p a q :=
    fun h u hu hup hstep ↦ h u hu hup (isBase_elemStep_trans ha hu hq hp hstep ha_qp)
  have hIL_b : intLt P p b p → intLt P p b q :=
    fun h u hu hup hstep ↦ h u hu hup (isBase_elemStep_trans hb hp hq hu hb_pq hstep)
  have hEL_b : extLt P p b q → extLt P p b p :=
    fun h u hu hup hstep ↦ h u hu hup (isBase_elemStep_trans hb hu hp hq hstep hb_pq)
  have mk_out (h : ∀ u ∈ P.E, u ≠ p → u ≠ q →
      (P.IsInternallyActive a u ↔ P.IsInternallyActive b u) ∧
      (P.IsExternallyActive a u ↔ P.IsExternallyActive b u)) :
      ∏ u ∈ (P.E.erase p).erase q, elemWeight P a u =
        ∏ u ∈ (P.E.erase p).erase q, elemWeight P b u :=
    Finset.prod_congr rfl fun u hu ↦ by
      obtain ⟨huq, hupE⟩ := Finset.mem_erase.mp hu; obtain ⟨hup, huE⟩ := Finset.mem_erase.mp hupE
      exact actFactor_congr (h u huE hup huq).1 (h u huE hup huq).2
  rw [ha1, hb1, ha2, hb2, wa_p, wa_q, wa_p', wa_q', wb_p, wb_q, wb_p', wb_q',
    actFactor_congr (iff_false_intro fun h ↦ h.2 ha_qp) (and_iff_left ha_pq),
    actFactor_congr (and_iff_left ha_pq) (iff_false_intro fun h ↦ h.2 ha_qp),
    actFactor_congr (and_iff_left hb_qp) (iff_false_intro fun h ↦ h.2 hb_pq),
    actFactor_congr (iff_false_intro fun h ↦ h.2 hb_pq) (and_iff_left hb_qp)]
  by_cases hI : intLt P p a q
  · have hIb := hIL_iff.mp hI
    rw [mk_out fun _ ↦ endpoint_outer_eq_of_IL hpq hadj ha hb hagree hp_lt hq_lt hI hIb]
    unfold actFactor
    rw [decide_of_true (hIL_a hI), decide_of_true hI, decide_of_true hIb,
      decide_of_true (hIL_b hIb), decide_of_false not_false, decide_congr hEL_iff.symm]
    exact actBool_pair_id_IL _ _ _ _ (decide_imp_true hEL_a)
      (decide_imp_true (hEL_b ∘ hEL_iff.mp))
  · have hIb := hIL_iff.not.mp hI
    by_cases hE : extLt P p a p
    · have hEb := hEL_iff.mp hE
      rw [mk_out fun _ ↦ endpoint_outer_eq_of_EL hpq hadj ha hb hagree hp_lt hq_lt hE hEb]
      unfold actFactor
      rw [decide_of_false hI, decide_of_false hIb, decide_of_true hE, decide_of_true (hEL_a hE),
        decide_of_true hEb, decide_of_true (hEL_b hEb), decide_of_false not_false]
      exact actBool_pair_id_EL _ _ _
    · have hEb := hEL_iff.not.mp hE; unfold actFactor
      rw [decide_of_false hE, decide_of_false hI, decide_of_false hIb, decide_of_false hEb,
        decide_of_false not_false]
private lemma tuttePolyOrd_eq_swapOrder (hp : p ∈ P.E) (hq : q ∈ P.E) (hpq : p < q)
    (hadj : ∀ z ∈ P.E, ¬ (p < z ∧ z < q)) :
    P.tuttePolyOrd = @tuttePolyOrd α (swapOrder p q) P := by
  classical
  have hpne : p ≠ q := hpq.ne
  let res : (α → ℤ) → (α → ℤ) := fun v ↦ Function.update (Function.update v p 0) q 0
  rw [tuttePolyOrd_def, @tuttePolyOrd_def α (swapOrder p q),
    ← Finset.sum_fiberwise_of_maps_to (g := res) (t := P.basesFinset.image res)
      (fun _ hv ↦ Finset.mem_image_of_mem res hv),
    ← Finset.sum_fiberwise_of_maps_to (g := res) (t := P.basesFinset.image res)
      (fun _ hv ↦ Finset.mem_image_of_mem res hv)]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  let F := P.basesFinset.filter (fun v ↦ res v = z)
  change ∑ v ∈ F, P.tutteTermOrd v = ∑ v ∈ F, @tutteTermOrd α (swapOrder p q) P v
  obtain ⟨v₀, hv₀B, rfl⟩ := Finset.mem_image.mp hz
  have hv₀F : v₀ ∈ F := Finset.mem_filter.mpr ⟨hv₀B, rfl⟩
  let s : ℤ := v₀ p + v₀ q
  let vec : ℤ → (α → ℤ) := fun lam ↦ Function.update (Function.update (res v₀) p lam) q (s - lam)
  have hvec_p : ∀ lam, vec lam p = lam := fun lam ↦ by simp [vec, hpne]
  have hvec_q : ∀ lam, vec lam q = s - lam := fun lam ↦ by simp [vec]
  have hvec_inj : Function.Injective vec := fun l₁ l₂ h ↦ by
    have := congrFun h p; rwa [hvec_p, hvec_p] at this
  have hv_eq : ∀ v ∈ F, v = vec (v p) := fun v hv ↦ by
    obtain ⟨hvB, hvres⟩ := Finset.mem_filter.mp hv
    have hsum_eq : v p + v q = s := by
      have h1 := (mem_basesFinset_iff.mp hvB).sum_ground_eq_rk
      have h2 := (mem_basesFinset_iff.mp hv₀B).sum_ground_eq_rk
      have hq_er : q ∈ P.E.erase p := Finset.mem_erase.mpr ⟨hpne.symm, hq⟩
      rw [← Finset.add_sum_erase P.E _ hp, ← Finset.add_sum_erase (P.E.erase p) _ hq_er] at h1 h2
      have hrest : ∑ x ∈ (P.E.erase p).erase q, v x = ∑ x ∈ (P.E.erase p).erase q, v₀ x :=
        Finset.sum_congr rfl fun x hx ↦ by
          obtain ⟨hxq, hxpE⟩ := Finset.mem_erase.mp hx; obtain ⟨hxp, _⟩ := Finset.mem_erase.mp hxpE
          simpa [res, Function.update_apply, hxp, hxq] using congrFun hvres x
      omega
    ext x; rcases eq_or_ne x q with rfl | hxq
    · simp [vec, s, ← hsum_eq]
    · rcases eq_or_ne x p with rfl | hxp
      · simp [vec, hxq]
      · have hrx := congrFun hvres x
        simp only [vec, res, Function.update_apply, hxp, hxq, ↓reduceIte] at hrx ⊢; exact hrx
  have hres_vec : ∀ lam, res (vec lam) = res v₀ := fun lam ↦ by
    ext x; by_cases hxq : x = q <;> by_cases hxp : x = p <;>
      simp [res, vec, Function.update_apply, hxq, hxp]
  have hstep_up : ∀ lam, elemStep (vec lam) q p = vec (lam + 1) := fun lam ↦ by
    ext x; rcases eq_or_ne x q with rfl | hxq
    · simp [elemStep_apply, vec, hpne.symm]; omega
    · rcases eq_or_ne x p with rfl | hxp
      · simp [elemStep_apply, vec, hpne]
      · simp [elemStep_apply, vec, hxq, hxp]
  have hstep_dn : ∀ lam, elemStep (vec lam) p q = vec (lam - 1) := fun lam ↦ by
    ext x; rcases eq_or_ne x q with rfl | hxq
    · simp [elemStep_apply, vec, hpne.symm]; omega
    · rcases eq_or_ne x p with rfl | hxp
      · simp [elemStep_apply, vec, hpne]
      · simp [elemStep_apply, vec, hxq, hxp]
  let Sp := F.image (fun v ↦ v p)
  have hSp_ne : Sp.Nonempty := ⟨v₀ p, Finset.mem_image_of_mem _ hv₀F⟩
  let α₀ := Sp.min' hSp_ne; let β₀ := Sp.max' hSp_ne
  have hαβ : α₀ ≤ β₀ := Finset.min'_le Sp β₀ (Finset.max'_mem Sp hSp_ne)
  have hmem_F_of_mem_Sp : ∀ lam ∈ Sp, vec lam ∈ F := fun lam hlam ↦ by
    obtain ⟨v, hvF, rfl⟩ := Finset.mem_image.mp hlam; exact hv_eq v hvF ▸ hvF
  have hαF : vec α₀ ∈ F := hmem_F_of_mem_Sp α₀ (Finset.min'_mem Sp hSp_ne)
  have hβF : vec β₀ ∈ F := hmem_F_of_mem_Sp β₀ (Finset.max'_mem Sp hSp_ne)
  have hIcc_mem : ∀ k : ℕ, α₀ + k ≤ β₀ → vec (α₀ + k) ∈ F := by
    intro k; induction k with
    | zero => intro _; simpa using hαF
    | succ k ih =>
      intro hk; have hcur : vec (α₀ + k) ∈ F := ih (by omega)
      have hlt_p : vec (α₀ + k) p < vec β₀ p := by rw [hvec_p, hvec_p]; omega
      obtain ⟨l, _, hlt_l, _, hstep⟩ := P.isBasePolymatroidSet_basesFinset.exchange _
        (Finset.mem_filter.mp hβF).1 _ (Finset.mem_filter.mp hcur).1 p hp hlt_p
      have hlq : l = q := by
        by_contra hlq; rcases eq_or_ne l p with rfl | hlp
        · rw [hvec_p, hvec_p] at hlt_l; omega
        · simp only [vec, Function.update_apply, hlq, hlp, ↓reduceIte] at hlt_l; omega
      subst hlq; rw [hstep_up, show α₀ + ↑k + 1 = α₀ + ↑(k + 1) by push_cast; ring] at hstep
      exact Finset.mem_filter.mpr ⟨hstep, hres_vec _⟩
  have hIcc_F : ∀ lam, α₀ ≤ lam → lam ≤ β₀ → vec lam ∈ F := fun lam h1 h2 ↦ by
    have h := hIcc_mem (lam - α₀).toNat (by omega)
    rwa [show α₀ + ↑(lam - α₀).toNat = lam by omega] at h
  have hIcc_B : ∀ lam, α₀ ≤ lam → lam ≤ β₀ → P.IsBase (vec lam) := fun lam h1 h2 ↦
    mem_basesFinset_iff.mp (Finset.mem_filter.mp (hIcc_F lam h1 h2)).1
  have hF_eq : F = (Finset.Icc α₀ β₀).map ⟨vec, hvec_inj⟩ := Finset.ext fun v ↦ by
    simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk]
    exact ⟨fun hvF ↦ ⟨v p, ⟨Finset.min'_le Sp _ (Finset.mem_image_of_mem _ hvF),
      Finset.le_max' Sp _ (Finset.mem_image_of_mem _ hvF)⟩, (hv_eq v hvF).symm⟩,
      fun ⟨lam, ⟨h1, h2⟩, hveq⟩ ↦ hveq ▸ hIcc_F lam h1 h2⟩
  have hα_dn : ¬ P.IsBase (elemStep (vec α₀) p q) := by
    rw [hstep_dn]; intro hB
    have hmem : vec (α₀ - 1) ∈ F := Finset.mem_filter.mpr ⟨mem_basesFinset_iff.mpr hB, hres_vec _⟩
    have hm : α₀ - 1 ∈ Sp := by
      rw [← hvec_p (α₀ - 1)]; exact Finset.mem_image_of_mem (fun v ↦ v p) hmem
    have := Finset.min'_le Sp (α₀ - 1) hm; omega
  have hβ_up : ¬ P.IsBase (elemStep (vec β₀) q p) := by
    rw [hstep_up]; intro hB
    have hmem : vec (β₀ + 1) ∈ F := Finset.mem_filter.mpr ⟨mem_basesFinset_iff.mpr hB, hres_vec _⟩
    have hm : β₀ + 1 ∈ Sp := by
      rw [← hvec_p (β₀ + 1)]; exact Finset.mem_image_of_mem (fun v ↦ v p) hmem
    have := Finset.le_max' Sp (β₀ + 1) hm; omega
  rw [hF_eq, Finset.sum_map, Finset.sum_map]
  rcases eq_or_lt_of_le hαβ with h_eq | h_lt
  · rw [← h_eq] at hβ_up ⊢
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.sum_singleton]
    dsimp only [Function.Embedding.coeFn_mk]
    obtain ⟨h1, h2⟩ := pq_term_split hp hq hpq hadj (vec α₀)
    obtain ⟨wp, wq, wp', wq'⟩ := pq_elemWeights hp hq hpq hadj (vec α₀)
    rw [h1, h2, wp, wq, wp', wq', actFactor_congr (and_iff_left hβ_up) (and_iff_left hα_dn),
      actFactor_congr (and_iff_left hα_dn) (and_iff_left hβ_up)]
  · have hIcc_split : Finset.Icc α₀ β₀ = insert α₀ (insert β₀ (Finset.Ioo α₀ β₀)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]; omega
    have hα_not : α₀ ∉ insert β₀ (Finset.Ioo α₀ β₀) := by simp [h_lt.ne]
    have hβ_not : β₀ ∉ Finset.Ioo α₀ β₀ := by simp
    rw [hIcc_split, Finset.sum_insert hα_not, Finset.sum_insert hβ_not,
      Finset.sum_insert hα_not, Finset.sum_insert hβ_not, ← add_assoc, ← add_assoc]
    dsimp only [Function.Embedding.coeFn_mk]
    congr 1
    · exact endpoint_pair_sum_eq hp hq hpq hadj (hIcc_B α₀ le_rfl hαβ) (hIcc_B β₀ hαβ le_rfl)
        (fun e hep heq ↦ by simp [vec, hep, heq]) (by simp [hvec_p, h_lt])
        (by simp [hvec_q]; omega) hα_dn
        (by rw [hstep_up]; exact hIcc_B (α₀ + 1) (by omega) (by omega))
        (by rw [hstep_dn]; exact hIcc_B (β₀ - 1) (by omega) (by omega)) hβ_up
    · refine Finset.sum_congr rfl fun lam hlam ↦ ?_
      obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hlam
      have hvB : P.IsBase (vec lam) := hIcc_B lam h1.le h2.le
      have hdn : P.IsBase (elemStep (vec lam) p q) := by
        rw [hstep_dn]; exact hIcc_B (lam - 1) (by omega) (by omega)
      have hup : P.IsBase (elemStep (vec lam) q p) := by
        rw [hstep_up]; exact hIcc_B (lam + 1) (by omega) (by omega)
      obtain ⟨ht1, ht2⟩ := pq_term_split hp hq hpq hadj (vec lam)
      obtain ⟨wp, wq, wp', wq'⟩ := pq_elemWeights hp hq hpq hadj (vec lam)
      have hwq : elemWeight P (vec lam) q = 1 := by
        rw [wq, actFactor_congr (iff_false_intro fun h ↦ h.2 hup)
          (iff_false_intro fun h ↦ h.2 hdn), actFactor_false_false]
      have hwp' : @elemWeight α (swapOrder p q) P (vec lam) p = 1 := by
        rw [wp', actFactor_congr (iff_false_intro fun h ↦ h.2 hdn)
          (iff_false_intro fun h ↦ h.2 hup), actFactor_false_false]
      have hIL_eq : intLt P p (vec lam) p ↔ intLt P p (vec lam) q :=
        forall₂_congr fun u hu ↦ imp_congr_right fun _ ↦ not_congr
          ⟨isBase_elemStep_trans hvB hq hp hu hup, isBase_elemStep_trans hvB hp hq hu hdn⟩
      have hEL_eq : extLt P p (vec lam) p ↔ extLt P p (vec lam) q :=
        forall₂_congr fun u hu ↦ imp_congr_right fun _ ↦ not_congr
          ⟨fun h ↦ isBase_elemStep_trans hvB hu hp hq h hdn,
            fun h ↦ isBase_elemStep_trans hvB hu hq hp h hup⟩
      rw [ht1, ht2, hwq, hwp', wp, wq', mul_one, one_mul, actFactor_congr hIL_eq hEL_eq]

end SwapOrderAux

private lemma tuttePolyOrd_congr_of_lt_iff_on_E {α : Type*} (P : BasePolymatroid α)
    (l₁ l₂ : LinearOrder α)
    (h : ∀ x ∈ P.E, ∀ y ∈ P.E, @LT.lt α l₁.toLT x y ↔ @LT.lt α l₂.toLT x y) :
    @tuttePolyOrd α l₁ P = @tuttePolyOrd α l₂ P := by
  rw [@tuttePolyOrd_def α l₁, @tuttePolyOrd_def α l₂]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← @prod_elemWeight_eq_tutteTermOrd α l₁, ← @prod_elemWeight_eq_tutteTermOrd α l₂]
  refine Finset.prod_congr rfl fun u hu ↦ actFactor_congr
    (and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ imp_congr_left (h j hj u hu))
    (and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ imp_congr_left (h j hj u hu))

/-- **Order Invariance of `tuttePolyOrd`**: `tuttePolyOrd` is independent of the choice of linear
order on `α`. -/
theorem tuttePolyOrd_congr {α : Type*} (P : BasePolymatroid α) (l₁ l₂ : LinearOrder α) :
    @tuttePolyOrd α l₁ P = @tuttePolyOrd α l₂ P := by
  classical
  let invSet (la lb : LinearOrder α) : Finset (α × α) :=
    @Finset.filter (α × α) (fun xy ↦ @LT.lt α la.toLT xy.1 xy.2 ∧ @LT.lt α lb.toLT xy.2 xy.1)
      (Classical.decPred _) (P.E ×ˢ P.E)
  have mem_invSet (la lb : LinearOrder α) (x y : α) :
      (x, y) ∈ invSet la lb ↔
        (x ∈ P.E ∧ y ∈ P.E) ∧ @LT.lt α la.toLT x y ∧ @LT.lt α lb.toLT y x := by
    rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_product]
  suffices ∀ (n : ℕ) (la : LinearOrder α), (invSet la l₂).card = n →
      @tuttePolyOrd α la P = @tuttePolyOrd α l₂ P from this _ l₁ rfl
  intro n; induction n with
  | zero =>
    intro la h0; have hemp := Finset.card_eq_zero.mp h0
    refine tuttePolyOrd_congr_of_lt_iff_on_E P la l₂ fun x hx y hy ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
    · rcases @lt_trichotomy α l₂ x y with hlt | rfl | hgt
      · exact hlt
      · exact (@lt_irrefl α la.toPreorder x hxy).elim
      · have hmem := (mem_invSet la l₂ x y).mpr ⟨⟨hx, hy⟩, hxy, hgt⟩
        rw [hemp] at hmem; exact (Finset.notMem_empty _ hmem).elim
    · rcases @lt_trichotomy α la x y with hlt | rfl | hgt
      · exact hlt
      · exact (@lt_irrefl α l₂.toPreorder x hxy).elim
      · have hmem := (mem_invSet la l₂ y x).mpr ⟨⟨hy, hx⟩, hgt, hxy⟩
        rw [hemp] at hmem; exact (Finset.notMem_empty _ hmem).elim
  | succ n ih =>
    intro la hcard
    let gap (xy : α × α) : ℕ :=
      (@Finset.filter α (fun z ↦ @LT.lt α la.toLT xy.1 z ∧ @LT.lt α la.toLT z xy.2)
        (Classical.decPred _) P.E).card
    have gap_lt {u v r s z : α} (hz : z ∈ P.E)
        (hsub : ∀ w, @LT.lt α la.toLT u w ∧ @LT.lt α la.toLT w v →
          @LT.lt α la.toLT r w ∧ @LT.lt α la.toLT w s)
        (hz_rs : @LT.lt α la.toLT r z ∧ @LT.lt α la.toLT z s)
        (hz_not : ¬ (@LT.lt α la.toLT u z ∧ @LT.lt α la.toLT z v)) : gap (u, v) < gap (r, s) :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun w hw ↦ by
          rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hw ⊢; exact ⟨hw.1, hsub w hw.2⟩,
        fun heq ↦ by
          have hz_in : z ∈ @Finset.filter α
              (fun w ↦ @LT.lt α la.toLT r w ∧ @LT.lt α la.toLT w s) (Classical.decPred _) P.E := by
            rw [@Finset.mem_filter _ _ (Classical.decPred _)]; exact ⟨hz, hz_rs⟩
          rw [← heq, @Finset.mem_filter _ _ (Classical.decPred _)] at hz_in
          exact hz_not hz_in.2⟩)
    obtain ⟨⟨p, q⟩, hpq_mem, hmin⟩ := Finset.exists_min_image (invSet la l₂) gap
      (Finset.card_pos.mp (by omega))
    obtain ⟨⟨hp, hq⟩, hpq_la, hqp_l₂⟩ := (mem_invSet la l₂ p q).mp hpq_mem
    have hadj : ∀ z ∈ P.E, ¬ (@LT.lt α la.toLT p z ∧ @LT.lt α la.toLT z q) := fun z hz ⟨hpz, hzq⟩ ↦
      (@lt_or_ge α l₂ z p).elim
        (fun hzp₂ ↦ (gap_lt hz (fun w hw ↦ ⟨hw.1, @lt_trans α la.toPreorder w z q hw.2 hzq⟩)
          ⟨hpz, hzq⟩ fun h ↦ @lt_irrefl α la.toPreorder z h.2).not_ge
          (hmin (p, z) ((mem_invSet la l₂ p z).mpr ⟨⟨hp, hz⟩, hpz, hzp₂⟩)))
        (fun hpz₂ ↦ (gap_lt hz (fun w hw ↦ ⟨@lt_trans α la.toPreorder p z w hpz hw.1, hw.2⟩)
          ⟨hpz, hzq⟩ fun h ↦ @lt_irrefl α la.toPreorder z h.1).not_ge
          (hmin (z, q) ((mem_invSet la l₂ z q).mpr
            ⟨⟨hz, hq⟩, hzq, @lt_of_lt_of_le α l₂.toPreorder q p z hqp_l₂ hpz₂⟩)))
    let lb : LinearOrder α := @swapOrder α la p q
    have hstep := @tuttePolyOrd_eq_swapOrder α la P p q hp hq hpq_la hadj
    have hinv_eq : invSet lb l₂ = (invSet la l₂).erase (p, q) := by
      ext ⟨x, y⟩; rw [Finset.mem_erase, mem_invSet lb l₂ x y, mem_invSet la l₂ x y]
      refine ⟨fun ⟨⟨hx, hy⟩, hxy_b, hyx₂⟩ ↦ ?_, fun ⟨hne_pq, ⟨hx, hy⟩, hxy_a, hyx₂⟩ ↦ ?_⟩
      · have hne_pq : (x, y) ≠ (p, q) := fun h ↦ by
          rcases Prod.mk.inj h with ⟨hxp, hyq⟩; rw [hxp, hyq] at hxy_b
          exact @lt_irrefl α la.toPreorder p ((@swap_lt_q_iff_of_adj α la p q hpq_la p).mp hxy_b)
        have hne_qp : ¬ (x = q ∧ y = p) := fun ⟨hxp, hyq⟩ ↦ by
          rw [hxp, hyq] at hyx₂; exact @lt_asymm α l₂.toPreorder q p hqp_l₂ hyx₂
        refine ⟨hne_pq, ⟨hx, hy⟩, ?_, hyx₂⟩
        by_cases hyp : y = p
        · rw [hyp] at hxy_b ⊢
          exact ((@swap_lt_p_iff_of_adj α la P p q hpq_la hadj x hx).mp hxy_b).resolve_right
            fun hxq ↦ hne_qp ⟨hxq, hyp⟩
        · by_cases hyq : y = q
          · rw [hyq] at hxy_b ⊢
            exact @lt_trans α la.toPreorder x p q
              ((@swap_lt_q_iff_of_adj α la p q hpq_la x).mp hxy_b) hpq_la
          · exact (@swap_lt_iff_of_ne α la P p q hpq_la hadj y x hy hyp hyq).mp hxy_b
      · refine ⟨⟨hx, hy⟩, ?_, hyx₂⟩
        by_cases hyp : y = p
        · rw [hyp] at hxy_a ⊢
          exact (@swap_lt_p_iff_of_adj α la P p q hpq_la hadj x hx).mpr (Or.inl hxy_a)
        · by_cases hyq : y = q
          · rw [hyq] at hxy_a ⊢
            exact (@swap_lt_q_iff_of_adj α la p q hpq_la x).mpr
              ((@lt_q_iff_of_adj α la P p q hpq_la hadj x hx).mp hxy_a |>.resolve_right
                fun hxp ↦ hne_pq (Prod.ext hxp hyq))
          · exact (@swap_lt_iff_of_ne α la P p q hpq_la hadj y x hy hyp hyq).mpr hxy_a
    exact hstep.trans (ih lb (by rw [hinv_eq, Finset.card_erase_of_mem hpq_mem, hcard]; rfl))

/-- **Order Invariance of `interiorPolyOrd`**: `interiorPolyOrd` is independent of the linear order
on `α`. -/
theorem interiorPolyOrd_congr {α : Type*} (P : BasePolymatroid α) (l₁ l₂ : LinearOrder α) :
    @interiorPolyOrd α l₁ P = @interiorPolyOrd α l₂ P :=
  Polynomial.toLaurent_injective (by
    rw [← @toLaurent_interiorPolyOrd α l₁ P, ← @toLaurent_interiorPolyOrd α l₂ P,
      tuttePolyOrd_congr P l₁ l₂])

/-- **Order Invariance of `exteriorPolyOrd`**: `exteriorPolyOrd` is independent of the linear order
on `α`. -/
theorem exteriorPolyOrd_congr {α : Type*} (P : BasePolymatroid α) (l₁ l₂ : LinearOrder α) :
    @exteriorPolyOrd α l₁ P = @exteriorPolyOrd α l₂ P :=
  Polynomial.toLaurent_injective (by
    rw [← @toLaurent_exteriorPolyOrd α l₁ P, ← @toLaurent_exteriorPolyOrd α l₂ P,
      tuttePolyOrd_congr P l₁ l₂])

end OrderInvariance

/-! ### 4. Order-Free Canonical Tutte, Interior, and Exterior Polynomials -/

section OrderFreePolynomials
variable {α β : Type*}

private noncomputable abbrev canonOrder (γ : Type*) : LinearOrder γ :=
  @linearOrderOfSTO γ WellOrderingRel inferInstance (Classical.decRel _)

/-- Canonical order-free bivariate Tutte polynomial `𝒯_P(x, y) ∈ ℤ[x, y]` of
`P : BasePolymatroid α`. -/
noncomputable def tuttePoly (P : BasePolymatroid α) : MvPolynomial (Fin 2) ℤ :=
  @tuttePolyOrd α (@linearOrderOfSTO α WellOrderingRel inferInstance (Classical.decRel _)) P

/-- Definitional unfolding of `tuttePoly`. -/
theorem tuttePoly_def (P : BasePolymatroid α) : P.tuttePoly =
    @tuttePolyOrd α (@linearOrderOfSTO α WellOrderingRel inferInstance (Classical.decRel _)) P :=
  rfl

/-- Canonical order-free interior polynomial `I_P(ξ) ∈ ℤ[ξ]` of `P : BasePolymatroid α`. -/
noncomputable def interiorPoly (P : BasePolymatroid α) : Polynomial ℤ :=
  @interiorPolyOrd α (@linearOrderOfSTO α WellOrderingRel inferInstance (Classical.decRel _)) P

/-- Definitional unfolding of `interiorPoly`. -/
theorem interiorPoly_def (P : BasePolymatroid α) : P.interiorPoly =
    @interiorPolyOrd α (@linearOrderOfSTO α WellOrderingRel inferInstance (Classical.decRel _)) P :=
  rfl

/-- Canonical order-free exterior polynomial `X_P(η) ∈ ℤ[η]` of `P : BasePolymatroid α`. -/
noncomputable def exteriorPoly (P : BasePolymatroid α) : Polynomial ℤ :=
  @exteriorPolyOrd α (@linearOrderOfSTO α WellOrderingRel inferInstance (Classical.decRel _)) P

/-- Definitional unfolding of `exteriorPoly`. -/
theorem exteriorPoly_def (P : BasePolymatroid α) : P.exteriorPoly =
    @exteriorPolyOrd α (@linearOrderOfSTO α WellOrderingRel inferInstance (Classical.decRel _)) P :=
  rfl

/-- `P.tuttePoly` agrees with `P.tuttePolyOrd` under any `[LinearOrder α]`. -/
@[simp] theorem tuttePoly_eq_tuttePolyOrd [LinearOrder α] (P : BasePolymatroid α) :
    P.tuttePoly = P.tuttePolyOrd := tuttePolyOrd_congr P _ _

/-- `P.interiorPoly` agrees with `P.interiorPolyOrd` under any `[LinearOrder α]`. -/
@[simp] theorem interiorPoly_eq_interiorPolyOrd [LinearOrder α] (P : BasePolymatroid α) :
    P.interiorPoly = P.interiorPolyOrd := interiorPolyOrd_congr P _ _

/-- `P.exteriorPoly` agrees with `P.exteriorPolyOrd` under any `[LinearOrder α]`. -/
@[simp] theorem exteriorPoly_eq_exteriorPolyOrd [LinearOrder α] (P : BasePolymatroid α) :
    P.exteriorPoly = P.exteriorPolyOrd := exteriorPolyOrd_congr P _ _

/-- Negation duality on `tuttePoly` swaps the two variables `(x, y) ↦ (y, x)`. -/
theorem neg_tuttePoly (P : BasePolymatroid α) :
    (-P).tuttePoly = MvPolynomial.rename (Equiv.swap 0 1) P.tuttePoly :=
  @neg_tuttePolyOrd α (canonOrder α) P

/-- Negation duality swaps `interiorPoly` and `exteriorPoly`. -/
@[simp] theorem neg_interiorPoly (P : BasePolymatroid α) :
    (-P).interiorPoly = P.exteriorPoly := @neg_interiorPolyOrd α (canonOrder α) P

/-- Negation duality swaps `exteriorPoly` and `interiorPoly`. -/
@[simp] theorem neg_exteriorPoly (P : BasePolymatroid α) :
    (-P).exteriorPoly = P.interiorPoly := by
  have h := (-P).neg_interiorPoly; rw [neg_neg] at h; exact h.symm

private lemma eq_empty_of_E_eq_empty {P : BasePolymatroid α} (hE : P.E = ∅) : P = empty α :=
  BasePolymatroid.ext hE fun X hX ↦ by
    have hX0 : X = ∅ := Finset.subset_empty.mp (hE ▸ hX); rw [hX0, P.rk_empty, empty_rk]

/-- The Tutte polynomial of `empty α` is `1`. -/
@[simp] theorem empty_tuttePoly : (empty α).tuttePoly = 1 := by
  let l := canonOrder α
  have hI : @intActFinset α l (empty α) 0 = ∅ :=
    Finset.subset_empty.mp (@intActFinset_subset_E α l (empty α) 0)
  have hE : @extActFinset α l (empty α) 0 = ∅ :=
    Finset.subset_empty.mp (@extActFinset_subset_E α l (empty α) 0)
  rw [tuttePoly_def, @tuttePolyOrd_def α l, empty_basesFinset, Finset.sum_singleton,
    @tutteTermOrd_def α l, @onlyIntAct_def α l, @onlyExtAct_def α l, @bothAct_def α l, hI, hE]
  simp

/-- The interior polynomial of `empty α` is `1`. -/
@[simp] theorem empty_interiorPoly : (empty α).interiorPoly = 1 := by
  let l := canonOrder α
  rw [interiorPoly_def, @interiorPolyOrd_def α l, empty_basesFinset, Finset.sum_singleton]
  simp [@intInact_def α l]

/-- If `P.E = ∅`, then `P.tuttePoly = 1`. -/
theorem tuttePoly_of_E_eq_empty {P : BasePolymatroid α} (hE : P.E = ∅) : P.tuttePoly = 1 := by
  rw [eq_empty_of_E_eq_empty hE, empty_tuttePoly]

/-- If `P.E = ∅`, then `P.interiorPoly = 1`. -/
theorem interiorPoly_of_E_eq_empty {P : BasePolymatroid α} (hE : P.E = ∅) : P.interiorPoly = 1 := by
  rw [eq_empty_of_E_eq_empty hE, empty_interiorPoly]

/-- If `P.E = ∅`, then `P.exteriorPoly = 1`. -/
theorem exteriorPoly_of_E_eq_empty {P : BasePolymatroid α} (hE : P.E = ∅) : P.exteriorPoly = 1 := by
  rw [← neg_interiorPoly]; exact interiorPoly_of_E_eq_empty (by simpa using hE)

/-- The exterior polynomial of `empty α` is `1`. -/
@[simp] theorem empty_exteriorPoly : (empty α).exteriorPoly = 1 :=
  exteriorPoly_of_E_eq_empty empty_E

/-- When `P.E` is nonempty, `(X 0 + X 1 - 1)` divides `P.tuttePoly`. -/
theorem dvd_tuttePoly_of_nonempty {P : BasePolymatroid α} (hE : P.E.Nonempty) :
    (MvPolynomial.X 0 + MvPolynomial.X 1 - 1) ∣ P.tuttePoly := by
  let l := canonOrder α; rw [tuttePoly_def, @tuttePolyOrd_def α l]
  refine Finset.dvd_sum fun a _ ↦ ?_
  have := @one_le_bothAct_of_nonempty α l P hE a
  exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _

/-- Total degree bound `P.tuttePoly.totalDegree ≤ P.E.card`. -/
theorem totalDegree_tuttePoly_le (P : BasePolymatroid α) :
    P.tuttePoly.totalDegree ≤ P.E.card := by
  let l := canonOrder α; rw [tuttePoly_def, @tuttePolyOrd_def α l]
  refine (MvPolynomial.totalDegree_finsetSum P.basesFinset _).trans (Finset.sup_le fun a _ ↦ ?_)
  rw [@tutteTermOrd_def α l]
  have hd : (MvPolynomial.X 0 + MvPolynomial.X 1 - (1 : MvPolynomial (Fin 2) ℤ)).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans
      (max_le (MvPolynomial.totalDegree_X 0).le (MvPolynomial.totalDegree_X 1).le))
      (MvPolynomial.totalDegree_one.trans_le (Nat.zero_le 1)))
  have hm1 := MvPolynomial.totalDegree_mul
    (MvPolynomial.X 0 ^ @onlyIntAct α l P a * MvPolynomial.X 1 ^ @onlyExtAct α l P a)
    ((MvPolynomial.X 0 + MvPolynomial.X 1 - (1 : MvPolynomial (Fin 2) ℤ)) ^ @bothAct α l P a)
  have hm2 := MvPolynomial.totalDegree_mul
    (MvPolynomial.X 0 ^ @onlyIntAct α l P a : MvPolynomial (Fin 2) ℤ)
    (MvPolynomial.X 1 ^ @onlyExtAct α l P a)
  have hp0 := (MvPolynomial.totalDegree_pow (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ)
    (@onlyIntAct α l P a)).trans_eq (by rw [MvPolynomial.totalDegree_X, mul_one])
  have hp1 := (MvPolynomial.totalDegree_pow (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) ℤ)
    (@onlyExtAct α l P a)).trans_eq (by rw [MvPolynomial.totalDegree_X, mul_one])
  have hp2 := (MvPolynomial.totalDegree_pow _ (@bothAct α l P a)).trans
    ((Nat.mul_le_mul_left _ hd).trans_eq (mul_one _))
  have hsum := @onlyIntAct_add_onlyExtAct_add_bothAct_le_card_E α l P a; omega

/-- **Laurent Recovery of `interiorPoly`**: `ξ^{|P.E|} 𝒯_P(ξ⁻¹, 1) = I_P(ξ)`. -/
theorem toLaurent_interiorPoly (P : BasePolymatroid α) :
    LaurentPolynomial.T (P.E.card : ℤ) *
        MvPolynomial.aeval ![LaurentPolynomial.T (-1), 1] P.tuttePoly =
      Polynomial.toLaurent P.interiorPoly := @toLaurent_interiorPolyOrd α (canonOrder α) P

/-- **Laurent Recovery of `exteriorPoly`**: `η^{|P.E|} 𝒯_P(1, η⁻¹) = X_P(η)`. -/
theorem toLaurent_exteriorPoly (P : BasePolymatroid α) :
    LaurentPolynomial.T (P.E.card : ℤ) *
        MvPolynomial.aeval ![1, LaurentPolynomial.T (-1)] P.tuttePoly =
      Polynomial.toLaurent P.exteriorPoly := @toLaurent_exteriorPolyOrd α (canonOrder α) P

/-- Polynomial specialization coefficient bridge for `interiorPoly`: for `k ≤ P.E.card`, the
`(|P.E| - k)`-th coefficient of `𝒯_P(X, 1)` equals the `k`-th coefficient of `I_P`. -/
theorem coeff_aeval_X_one_tuttePoly (P : BasePolymatroid α) {k : ℕ} (hk : k ≤ P.E.card) :
    (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] P.tuttePoly).coeff (P.E.card - k) =
      P.interiorPoly.coeff k := by
  let l := canonOrder α
  rw [tuttePoly_def, interiorPoly_def, @aeval_X_one_tuttePolyOrd α l P, @interiorPolyOrd_def α l,
    Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have := @intAct_le_card_E α l P a; have := @intAct_add_intInact α l P a
  have heq : (P.E.card - k = @intAct α l P a) ↔ (k = @intInact α l P a) := by omega
  simp only [Polynomial.coeff_X_pow, heq]

/-- Polynomial specialization coefficient bridge for `exteriorPoly`: for `k ≤ P.E.card`, the
`(|P.E| - k)`-th coefficient of `𝒯_P(1, X)` equals the `k`-th coefficient of `X_P`. -/
theorem coeff_aeval_one_X_tuttePoly (P : BasePolymatroid α) {k : ℕ} (hk : k ≤ P.E.card) :
    (MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X] P.tuttePoly).coeff (P.E.card - k) =
      P.exteriorPoly.coeff k := by
  have h := (-P).coeff_aeval_X_one_tuttePoly (by simpa using hk)
  rw [neg_E, neg_interiorPoly, neg_tuttePoly, MvPolynomial.aeval_rename] at h
  have hswap : (![Polynomial.X, (1 : Polynomial ℤ)] ∘ Equiv.swap 0 1) = ![1, Polynomial.X] := by
    ext i; fin_cases i <;> rfl
  rwa [hswap] at h

/-- Constant term of `P.interiorPoly` equals `1`. -/
@[simp] theorem coeff_zero_interiorPoly (P : BasePolymatroid α) : P.interiorPoly.coeff 0 = 1 := by
  let l := canonOrder α
  obtain ⟨a₀, ⟨ha₀B, ha₀0⟩, huniq⟩ := @existsUnique_isBase_intInact_eq_zero α l P
  rw [interiorPoly_def, @interiorPolyOrd_def α l, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single a₀ (fun b hb hne ↦ ?_) (fun h ↦ (h (mem_basesFinset_iff.mpr ha₀B)).elim)]
  · simp [ha₀0]
  · have hb0 : @intInact α l P b ≠ 0 := fun h0 ↦ hne (huniq b ⟨mem_basesFinset_iff.mp hb, h0⟩)
    simp [hb0.symm]

/-- Constant term of `P.exteriorPoly` equals `1`. -/
@[simp] theorem coeff_zero_exteriorPoly (P : BasePolymatroid α) : P.exteriorPoly.coeff 0 = 1 := by
  rw [← neg_interiorPoly, coeff_zero_interiorPoly]
/-- Every coefficient of `P.interiorPoly` is nonnegative. -/
theorem coeff_interiorPoly_nonneg (P : BasePolymatroid α) (k : ℕ) :
    0 ≤ P.interiorPoly.coeff k := by
  let l := canonOrder α; rw [interiorPoly_def, @interiorPolyOrd_def α l, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun a _ ↦ ?_; rw [Polynomial.coeff_X_pow]; split_ifs <;> omega
/-- Every coefficient of `P.exteriorPoly` is nonnegative. -/
theorem coeff_exteriorPoly_nonneg (P : BasePolymatroid α) (k : ℕ) :
    0 ≤ P.exteriorPoly.coeff k := by rw [← neg_interiorPoly]; exact (-P).coeff_interiorPoly_nonneg k
/-- Evaluating `P.interiorPoly` at `1` counts the integer bases of `P`. -/
@[simp] theorem eval_one_interiorPoly (P : BasePolymatroid α) :
    P.interiorPoly.eval 1 = P.basesFinset.card := by
  let l := canonOrder α
  rw [interiorPoly_def, @interiorPolyOrd_def α l, ← Polynomial.coe_evalRingHom, map_sum]; simp
/-- Evaluating `P.exteriorPoly` at `1` counts the integer bases of `P`. -/
@[simp] theorem eval_one_exteriorPoly (P : BasePolymatroid α) :
    P.exteriorPoly.eval 1 = P.basesFinset.card := by
  rw [← neg_interiorPoly, eval_one_interiorPoly, neg_basesFinset, Finset.card_map]
/-- `P.interiorPoly` is never the zero polynomial. -/
theorem interiorPoly_ne_zero (P : BasePolymatroid α) : P.interiorPoly ≠ 0 := fun h ↦ by
  have h0 := P.coeff_zero_interiorPoly
  rw [h, Polynomial.coeff_zero] at h0; exact one_ne_zero h0.symm
/-- `P.exteriorPoly` is never the zero polynomial. -/
theorem exteriorPoly_ne_zero (P : BasePolymatroid α) : P.exteriorPoly ≠ 0 := by
  rw [← neg_interiorPoly]; exact (-P).interiorPoly_ne_zero

/-- Degree bound `P.interiorPoly.natDegree ≤ P.E.card - 1`. -/
theorem natDegree_interiorPoly_le (P : BasePolymatroid α) :
    P.interiorPoly.natDegree ≤ P.E.card - 1 := by
  let l := canonOrder α; rw [interiorPoly_def, @interiorPolyOrd_def α l]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ ↦ ?_
  rw [Polynomial.natDegree_X_pow]; exact @intInact_le_card_E_sub_one α l P a

/-- Degree bound `P.exteriorPoly.natDegree ≤ P.E.card - 1`. -/
theorem natDegree_exteriorPoly_le (P : BasePolymatroid α) :
    P.exteriorPoly.natDegree ≤ P.E.card - 1 := by
  rw [← neg_interiorPoly, ← neg_E P]; exact (-P).natDegree_interiorPoly_le

/-- Coefficients of `P.interiorPoly` vanish in degrees `k ≥ P.E.card` when `P.E` is nonempty. -/
theorem coeff_interiorPoly_eq_zero_of_ge {P : BasePolymatroid α} (hE : P.E.Nonempty) {k : ℕ}
    (hk : P.E.card ≤ k) : P.interiorPoly.coeff k = 0 := by
  have := Finset.card_pos.mpr hE; have := P.natDegree_interiorPoly_le
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

/-- Coefficients of `P.exteriorPoly` vanish in degrees `k ≥ P.E.card` when `P.E` is nonempty. -/
theorem coeff_exteriorPoly_eq_zero_of_ge {P : BasePolymatroid α} (hE : P.E.Nonempty) {k : ℕ}
    (hk : P.E.card ≤ k) : P.exteriorPoly.coeff k = 0 := by
  rw [← neg_interiorPoly]
  exact coeff_interiorPoly_eq_zero_of_ge (by simpa using hE) (by simpa using hk)

private lemma translate_clamp (P : BasePolymatroid α) (c : α → ℤ) :
    P.translate c = P.translate (fun e ↦ @ite ℤ (e ∈ P.E) (Classical.dec _) (c e) 0) :=
  BasePolymatroid.ext rfl fun I hI ↦ by
    rw [translate_E] at hI; rw [translate_rk_of_subset _ _ hI, translate_rk_of_subset _ _ hI]
    exact congrArg (P.rk I + ·) (Finset.sum_congr rfl fun e he ↦ by have := hI he; simp [this])
private lemma elemStep_add_right (a c : α → ℤ) (i j : α) :
    elemStep (a + c) i j = elemStep a i j + c := by
  classical ext k; simp only [Pi.add_apply, elemStep_apply]; omega

/-- Translation invariance of `tuttePoly`. -/
@[simp] theorem translate_tuttePoly (P : BasePolymatroid α) (c : α → ℤ) :
    (P.translate c).tuttePoly = P.tuttePoly := by
  let c' : α → ℤ := fun e ↦ @ite ℤ (e ∈ P.E) (Classical.dec _) (c e) 0
  have hc' : ∀ e ∉ P.E, c' e = 0 := fun e he ↦ by simp [c', he]
  let l := canonOrder α
  rw [P.translate_clamp c, tuttePoly_def, tuttePoly_def, @tuttePolyOrd_def α l,
    @tuttePolyOrd_def α l, translate_basesFinset hc', Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change @tutteTermOrd α l (P.translate c') (a + c') = @tutteTermOrd α l P a
  rw [← @prod_elemWeight_eq_tutteTermOrd α l, ← @prod_elemWeight_eq_tutteTermOrd α l, translate_E]
  refine Finset.prod_congr rfl fun u _ ↦ actFactor_congr
    (by simp only [@isInternallyActive_iff α l, translate_E, elemStep_add_right,
      isBase_translate_iff hc', add_sub_cancel_right])
    (by simp only [@isExternallyActive_iff α l, translate_E, elemStep_add_right,
      isBase_translate_iff hc', add_sub_cancel_right])

/-- Translation invariance of `interiorPoly`. -/
@[simp] theorem translate_interiorPoly (P : BasePolymatroid α) (c : α → ℤ) :
    (P.translate c).interiorPoly = P.interiorPoly :=
  Polynomial.toLaurent_injective (by
    rw [← toLaurent_interiorPoly, ← toLaurent_interiorPoly, translate_E, translate_tuttePoly])

/-- Translation invariance of `exteriorPoly`. -/
@[simp] theorem translate_exteriorPoly (P : BasePolymatroid α) (c : α → ℤ) :
    (P.translate c).exteriorPoly = P.exteriorPoly :=
  Polynomial.toLaurent_injective (by
    rw [← toLaurent_exteriorPoly, ← toLaurent_exteriorPoly, translate_E, translate_tuttePoly])

private lemma elemStep_comp_symm (e : α ≃ β) (a : α → ℤ) (i j : α) :
    elemStep (a ∘ e.symm) (e i) (e j) = elemStep a i j ∘ e.symm := by
  classical ext b; simp only [Function.comp_apply, elemStep_apply]
  have hbi : (b = e i) ↔ (e.symm b = i) := ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  have hbj : (b = e j) ↔ (e.symm b = j) := ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩
  by_cases h1 : b = e i <;> by_cases h2 : b = e j <;> simp_all

/-- Coordinate equivalence invariance of `tuttePoly`. -/
@[simp] theorem mapEquiv_tuttePoly (P : BasePolymatroid α) (e : α ≃ β) :
    (P.mapEquiv e).tuttePoly = P.tuttePoly := by
  let lb : LinearOrder β := canonOrder β
  let la : LinearOrder α := @LinearOrder.lift' α β lb e e.injective
  rw [tuttePoly_def (P.mapEquiv e), @tuttePoly_eq_tuttePolyOrd α la P, @tuttePolyOrd_def β lb,
    @tuttePolyOrd_def α la, mapEquiv_basesFinset, Finset.sum_map]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  change @tutteTermOrd β lb (P.mapEquiv e) (a ∘ e.symm) = @tutteTermOrd α la P a
  rw [← @prod_elemWeight_eq_tutteTermOrd β lb, ← @prod_elemWeight_eq_tutteTermOrd α la,
    mapEquiv_E, Finset.prod_map]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  change @elemWeight β lb (P.mapEquiv e) (a ∘ e.symm) (e u) = @elemWeight α la P a u
  have hstep_iff (i j : α) :
      (P.mapEquiv e).IsBase (elemStep (a ∘ e.symm) (e i) (e j)) ↔ P.IsBase (elemStep a i j) := by
    rw [elemStep_comp_symm, isBase_mapEquiv_iff, Function.comp_assoc, e.symm_comp_self,
      Function.comp_id]
  have act_iff (R : β → Prop) (S : α → Prop) (hRS : ∀ j, R (e j) ↔ S j) :
      (e u ∈ (P.mapEquiv e).E ∧ ∀ b ∈ (P.mapEquiv e).E, @LT.lt β lb.toLT b (e u) → R b) ↔
        (u ∈ P.E ∧ ∀ j ∈ P.E, @LT.lt α la.toLT j u → S j) := by
    simp only [mapEquiv_E, Finset.mem_map_equiv, Equiv.symm_apply_apply]
    refine and_congr_right fun _ ↦ ⟨fun h j hj hju ↦ (hRS j).mp (h (e j) (by simpa using hj) hju),
      fun h b hb hbu ↦ ?_⟩
    rw [← e.apply_symm_apply b, hRS]
    exact h (e.symm b) hb (by change e (e.symm b) < e u; simpa using hbu)
  exact actFactor_congr (act_iff _ _ fun j ↦ (hstep_iff u j).not)
    (act_iff _ _ fun j ↦ (hstep_iff j u).not)

/-- Coordinate equivalence invariance of `interiorPoly`. -/
@[simp] theorem mapEquiv_interiorPoly (P : BasePolymatroid α) (e : α ≃ β) :
    (P.mapEquiv e).interiorPoly = P.interiorPoly :=
  Polynomial.toLaurent_injective (by
    rw [← toLaurent_interiorPoly, ← toLaurent_interiorPoly, mapEquiv_E, Finset.card_map,
      mapEquiv_tuttePoly])

/-- Coordinate equivalence invariance of `exteriorPoly`. -/
@[simp] theorem mapEquiv_exteriorPoly (P : BasePolymatroid α) (e : α ≃ β) :
    (P.mapEquiv e).exteriorPoly = P.exteriorPoly :=
  Polynomial.toLaurent_injective (by
    rw [← toLaurent_exteriorPoly, ← toLaurent_exteriorPoly, mapEquiv_E, Finset.card_map,
      mapEquiv_tuttePoly])

end OrderFreePolynomials

/-! ### 5. Separating Witnesses for Internal and External Activities -/

section SeparatingWitnesses
variable {α : Type*} [LinearOrder α] [Nontrivial α]

/-- On any nontrivial linearly ordered type `α`, there exist a base polymatroid `P`, a base `a` of
`P`, and `y ∈ P.E` that is internally active for `a` but not externally active for `a`. -/
theorem exists_isInternallyActive_and_not_ext :
    ∃ (P : BasePolymatroid α) (a : α → ℤ) (y : α),
      P.IsBase a ∧ y ∈ P.E ∧ P.IsInternallyActive a y ∧ ¬ P.IsExternallyActive a y := by
  classical
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  let x := min u v; let y := max u v
  have hxy : x < y := by rcases lt_or_gt_of_ne huv with h | h <;> simp [x, y, le_of_lt h, h]
  have hite_base {z : α} (hz : z ∈ ({x, y} : Finset α)) :
      (uniformTop ({x, y} : Finset α) 1 zero_le_one).IsBase (fun w ↦ if w = z then 1 else 0) := by
    refine ⟨fun e he ↦ ?_, fun I hI ↦ ?_, ?_⟩
    · have hne : e ≠ z := fun h ↦ he (h ▸ hz); simp [hne]
    · rw [uniformTop_E] at hI
      rcases I.eq_empty_or_nonempty with rfl | ⟨w, hw⟩
      · simp
      · rw [uniformTop_rk_of_exists zero_le_one ⟨w, hI hw, hw⟩]
        by_cases hzI : z ∈ I
        · rw [Finset.sum_eq_single z (fun b _ hbz ↦ by simp [hbz]) (fun h ↦ (h hzI).elim)]; simp
        · rw [Finset.sum_eq_zero fun b hb ↦ by
            have hbz : b ≠ z := fun h ↦ hzI (h ▸ hb); simp [hbz]]; omega
    · rw [uniformTop_E, Finset.sum_pair hxy.ne, uniformTop_rk_of_exists zero_le_one ⟨z, hz, hz⟩]
      rcases Finset.mem_insert.mp hz with rfl | hzy
      · simp [hxy.ne.symm]
      · rw [Finset.mem_singleton.mp hzy]; simp [hxy.ne]
  let P := uniformTop ({x, y} : Finset α) 1 zero_le_one
  let a : α → ℤ := fun w ↦ if w = x then 1 else 0
  have hyE : y ∈ P.E := by simp [P]
  refine ⟨P, a, y, hite_base (by simp), hyE, ⟨hyE, fun j hjE hjy hstep ↦ ?_⟩, fun hext ↦ ?_⟩
  · have hjx : j = x := by
      simp only [P, uniformTop_E, Finset.mem_insert, Finset.mem_singleton] at hjE
      exact hjE.resolve_right hjy.ne
    subst hjx; have hle := hstep.sum_le_rk {x}; dsimp only [P] at hle
    rw [Finset.sum_singleton, uniformTop_rk_singleton zero_le_one (by simp)] at hle
    simp only [elemStep_apply, a, hxy.ne, ↓reduceIte] at hle; omega
  · refine hext.2 x (by simp [P]) hxy ?_
    have heq : elemStep a x y = fun w ↦ if w = y then 1 else 0 := by
      ext w; by_cases hwx : w = x <;> by_cases hwy : w = y <;>
        simp [elemStep_apply, a, hwx, hwy, hxy.ne]
    rw [heq]; exact hite_base (by simp)

/-- On any nontrivial linearly ordered type `α`, there exist a base polymatroid `P`, a base `a` of
`P`, and `y ∈ P.E` that is externally active for `a` but not internally active for `a`. -/
theorem exists_isExternallyActive_and_not_int :
    ∃ (P : BasePolymatroid α) (a : α → ℤ) (y : α),
      P.IsBase a ∧ y ∈ P.E ∧ P.IsExternallyActive a y ∧ ¬ P.IsInternallyActive a y := by
  obtain ⟨P, a, y, haB, hyE, hint, hnext⟩ := exists_isInternallyActive_and_not_ext (α := α)
  exact ⟨-P, -a, y, by simp [haB], by simpa using hyE,
    isExternallyActive_neg_iff.mpr hint, fun h ↦ hnext (isInternallyActive_neg_iff.mp h)⟩

end SeparatingWitnesses

end BasePolymatroid
