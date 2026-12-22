module

public import PaperLib.RingTheory.PowerSeries.SemiringRational
public import Mathlib.Computability.DFA
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Length Generating Series of Regular Languages

This module develops the univariate length-enumerating word counts and formal generating series of
languages over finite alphabets, proves length-preserving bijection invariance, establishes both the
Chomsky–Schützenberger semiring-rationality theorem over `ℕ⟦X⟧` and the Cayley–Hamilton
transfer-matrix rational representation over `ℤ⟦X⟧` for regular languages, and provides concrete
positive and negative witnesses over binary and unary alphabets:

1. **Length word counts and generating series**: `Language.wordCount`, `Language.generatingSeries`,
   `Language.intGeneratingSeries`, slice finiteness (`Language.finite_words_of_length`), exponential
   growth bound (`Language.wordCount_le_card_pow`), first-letter automaton recursion
   (`Language.wordCount_DFA_acceptsFrom`), and length-preserving bijection invariance
   (`Language.wordCount_eq_of_length_equiv`, `Language.generatingSeries_eq_of_length_equiv`,
   `Language.intGeneratingSeries_eq_of_length_equiv`).
2. **Rationality of regular generating series**:
   `Language.IsRegular.isSemiringRational_generatingSeries`,
   `Language.IsRegular.isSemiringRational_intGeneratingSeries`, and
   `Language.IsRegular.exists_polynomial_mul_intGeneratingSeries_eq`.
3. **Concrete witnesses**: regularity, `2 ^ n` word counts, and `(1 - 2 X) * S(X) = 1` for
   `(⊤ : Language Bool)` (`Language.isRegular_top`, `Language.wordCount_top_bool`,
   `Language.one_sub_two_X_mul_intGeneratingSeries_top_bool`), contrasted with non-rationality and
   non-regularity of the unary dyadic-length language `Language.dyadicLengthLanguage`
   (`Language.not_exists_polynomial_mul_intGeneratingSeries_dyadicLengthLanguage`,
   `Language.not_isRegular_dyadicLengthLanguage`).

## Main declarations

* `Language.wordCount`, `Language.generatingSeries`, `Language.intGeneratingSeries`,
  `Language.map_natCast_generatingSeries`: length-`n` word counts and `ℕ`/`ℤ` formal generating
  series of a language.
* `Language.finite_words_of_length`, `Language.wordCount_zero`, `Language.wordCount_le_card_pow`,
  `Language.wordCount_DFA_acceptsFrom`, `Language.wordCount_eq_of_length_equiv`,
  `Language.generatingSeries_eq_of_length_equiv`,
  `Language.intGeneratingSeries_eq_of_length_equiv`: finiteness, bounds, DFA step recursion, and
  length-preserving equivalence invariance.
* `Language.IsRegular.isSemiringRational_generatingSeries`,
  `Language.IsRegular.isSemiringRational_intGeneratingSeries`,
  `Language.IsRegular.exists_polynomial_mul_intGeneratingSeries_eq`: `ℕ`-semiring rationality and
  Cayley–Hamilton `ℤ[X]` rational representation of regular languages.
* `Language.isRegular_top`, `Language.wordCount_top_bool`,
  `Language.one_sub_two_X_mul_intGeneratingSeries_top_bool`, `Language.dyadicLengthLanguage`,
  `Language.not_exists_polynomial_mul_intGeneratingSeries_dyadicLengthLanguage`,
  `Language.not_isRegular_dyadicLengthLanguage`: positive and negative witnesses.

## References

* Lucía Asencio-Martín, Paloma López-Larios, *Groups with Finitely Many Shortlex Cones*,
  arXiv:2607.14036 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Language

section WordCountAndSeries

/-- Number of words of length `n` belonging to the language `L`. -/
noncomputable def wordCount {α : Type*} (L : Language α) (n : ℕ) : ℕ :=
  Nat.card {w : List α | w ∈ L ∧ w.length = n}

/-- Definitional unfolding of `Language.wordCount`. -/
theorem wordCount_def {α : Type*} (L : Language α) (n : ℕ) :
    wordCount L n = Nat.card {w : List α | w ∈ L ∧ w.length = n} := rfl

/-- At length `0`, `Language.wordCount L 0` is `1` if `[] ∈ L` and `0` otherwise. -/
@[simp, grind =]
theorem wordCount_zero {α : Type*} (L : Language α) :
    wordCount L 0 = @ite ℕ ([] ∈ L) (Classical.propDecidable _) 1 0 := by
  rw [wordCount_def]
  by_cases h : [] ∈ L
  · have heq : {w : List α | w ∈ L ∧ w.length = 0} = {[]} := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, List.length_eq_zero_iff]
      exact ⟨fun ⟨_, hw⟩ ↦ hw, fun hw ↦ ⟨hw ▸ h, hw⟩⟩
    rw [heq, ite_eq_left h]
    simp
  · have heq : {w : List α | w ∈ L ∧ w.length = 0} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, List.length_eq_zero_iff, iff_false]
      rintro ⟨hwL, rfl⟩
      exact h hwL
    rw [heq, ite_eq_right h]
    simp

/-- Over a finite alphabet `α`, the set `{w : List α | w ∈ L ∧ w.length = n}` of length-`n` words
in `L` is finite. -/
theorem finite_words_of_length {α : Type*} [Finite α] (L : Language α) (n : ℕ) :
    {w : List α | w ∈ L ∧ w.length = n}.Finite := by
  classical
  have _ := Fintype.ofFinite α
  refine ((Finset.univ.image (List.ofFn : (Fin n → α) → List α)).finite_toSet).subset fun w hw ↦ ?_
  rw [Set.mem_ofPred_eq] at hw
  obtain ⟨_, hwn⟩ := hw
  subst hwn
  exact Finset.mem_coe.mpr
    (Finset.mem_image.mpr ⟨fun i ↦ w[i], Finset.mem_univ _, List.ofFn_get w⟩)

/-- Over a finite alphabet `α`, `Language.wordCount L n` is at most `Fintype.card α ^ n`. -/
theorem wordCount_le_card_pow {α : Type*} [Fintype α] (L : Language α) (n : ℕ) :
    wordCount L n ≤ Fintype.card α ^ n := by
  rw [wordCount_def]
  let f : {w : List α | w ∈ L ∧ w.length = n} → (Fin n → α) :=
    fun w i ↦ w.val[i.val]'(by rw [w.property.2]; exact i.isLt)
  have hf : Function.Injective f := by
    rintro ⟨w₁, _, hw₁⟩ ⟨w₂, _, hw₂⟩ h
    apply Subtype.ext
    refine List.ext_getElem (hw₁.trans hw₂.symm) fun i hi₁ _ ↦ ?_
    exact congrFun h ⟨i, by rw [← hw₁]; exact hi₁⟩
  calc
    Nat.card {w : List α | w ∈ L ∧ w.length = n}
      ≤ Nat.card (Fin n → α) := Nat.card_le_card_of_injective f hf
    _ = Fintype.card α ^ n := by simp

private theorem wordCount_cons_split {α : Type*} [Fintype α] (P : α → List α → Prop) (n : ℕ) :
    Nat.card {u : List α | (∃ a w, u = a :: w ∧ P a w) ∧ u.length = n + 1} =
      ∑ a : α, Nat.card {w : List α | P a w ∧ w.length = n} := by
  let e : {u : List α | (∃ a w, u = a :: w ∧ P a w) ∧ u.length = n + 1} ≃
      Σ a : α, {w : List α | P a w ∧ w.length = n} :=
    { toFun := fun u ↦ match u with
        | ⟨[], hu⟩ => absurd hu.2 (Nat.succ_ne_zero n).symm
        | ⟨a :: w, hu⟩ =>
          ⟨a, ⟨w, ⟨by
            rcases hu.1 with ⟨a', w', heq, hP⟩
            injection heq with ha hw
            subst ha hw
            exact hP, Nat.succ.inj hu.2⟩⟩⟩
      invFun := fun ⟨a, w, hw⟩ ↦ ⟨a :: w, ⟨⟨a, w, rfl, hw.1⟩, congrArg Nat.succ hw.2⟩⟩
      left_inv := fun u ↦ by
        rcases u with ⟨_ | ⟨a, w⟩, hu⟩
        · exact absurd hu.2 (Nat.succ_ne_zero n).symm
        · rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have _ : ∀ a : α, Finite {w : List α | P a w ∧ w.length = n} := fun a ↦
    (finite_words_of_length ({w | P a w} : Language α) n).to_subtype
  rw [Nat.card_congr e, Nat.card_sigma]

/-- First-letter recursion for the number of length-`(n + 1)` words accepted by a `DFA` from state
`q`. -/
theorem wordCount_DFA_acceptsFrom {α Q : Type*} [Fintype α] (M : DFA α Q) (q : Q) (n : ℕ) :
    wordCount (M.acceptsFrom q) (n + 1) = ∑ a : α, wordCount (M.acceptsFrom (M.step q a)) n := by
  simp only [wordCount_def]
  have heq : {u : List α | u ∈ M.acceptsFrom q ∧ u.length = n + 1} =
      {u : List α | (∃ a w, u = a :: w ∧ w ∈ M.acceptsFrom (M.step q a)) ∧ u.length = n + 1} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hu, hlen⟩
      rcases u with _ | ⟨a, w⟩
      · simp at hlen
      · exact ⟨⟨a, w, rfl, hu⟩, hlen⟩
    · rintro ⟨⟨a, w, rfl, hw⟩, hlen⟩
      exact ⟨hw, hlen⟩
  rw [heq]
  exact wordCount_cons_split (fun a w ↦ w ∈ M.acceptsFrom (M.step q a)) n

/-- The univariate length generating series `∑_{n ≥ 0} wordCount L n · X^n ∈ ℕ⟦X⟧` of a formal
language `L`. -/
noncomputable def generatingSeries {α : Type*} (L : Language α) : PowerSeries ℕ :=
  PowerSeries.mk (wordCount L)

/-- Definitional unfolding of `Language.generatingSeries`. -/
theorem generatingSeries_def {α : Type*} (L : Language α) :
    generatingSeries L = PowerSeries.mk (wordCount L) := rfl

/-- The `n`-th coefficient of `Language.generatingSeries L` equals `Language.wordCount L n`. -/
@[simp, grind =]
theorem coeff_generatingSeries {α : Type*} (L : Language α) (n : ℕ) :
    PowerSeries.coeff n (generatingSeries L) = wordCount L n :=
  PowerSeries.coeff_mk n (wordCount L)

/-- The integer length generating series `∑_{n ≥ 0} (wordCount L n : ℤ) · X^n ∈ ℤ⟦X⟧` of a formal
language `L`. -/
noncomputable def intGeneratingSeries {α : Type*} (L : Language α) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (wordCount L n : ℤ)

/-- Definitional unfolding of `Language.intGeneratingSeries`. -/
theorem intGeneratingSeries_def {α : Type*} (L : Language α) :
    intGeneratingSeries L = PowerSeries.mk fun n ↦ (wordCount L n : ℤ) := rfl

/-- The `n`-th coefficient of `Language.intGeneratingSeries L` equals
`(Language.wordCount L n : ℤ)`. -/
@[simp, grind =]
theorem coeff_intGeneratingSeries {α : Type*} (L : Language α) (n : ℕ) :
    PowerSeries.coeff n (intGeneratingSeries L) = (wordCount L n : ℤ) :=
  PowerSeries.coeff_mk n _

/-- Mapping `Language.generatingSeries L` along `Nat.castRingHom ℤ` recovers
`Language.intGeneratingSeries L`. -/
theorem map_natCast_generatingSeries {α : Type*} (L : Language α) :
    PowerSeries.map (Nat.castRingHom ℤ) (generatingSeries L) = intGeneratingSeries L := by
  ext n
  simp

/-- Length-preserving bijections between two languages preserve `Language.wordCount` in every
length. -/
theorem wordCount_eq_of_length_equiv {α β : Type*} {L₁ : Language α} {L₂ : Language β}
    (e : {w : List α // w ∈ L₁} ≃ {w : List β // w ∈ L₂})
    (hlen : ∀ x, (e x).val.length = x.val.length) :
    wordCount L₁ = wordCount L₂ := by
  have hsymm : ∀ y, (e.symm y).val.length = y.val.length := fun y ↦ by
    have h := (hlen (e.symm y)).symm
    rwa [e.apply_symm_apply] at h
  funext n
  simp only [wordCount_def]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨(e ⟨x.val, x.property.1⟩).val, (e ⟨x.val, x.property.1⟩).property,
      (hlen ⟨x.val, x.property.1⟩).trans x.property.2⟩
      invFun := fun y ↦
        ⟨(e.symm ⟨y.val, y.property.1⟩).val, (e.symm ⟨y.val, y.property.1⟩).property, (hsymm ⟨y.val,
          y.property.1⟩).trans y.property.2⟩
      left_inv := fun x ↦ Subtype.ext (by
        change (e.symm (e ⟨x.val, x.property.1⟩)).val = x.val
        rw [e.symm_apply_apply])
      right_inv := fun y ↦ Subtype.ext (by
        change (e (e.symm ⟨y.val, y.property.1⟩)).val = y.val
        rw [e.apply_symm_apply]) }

/-- Length-preserving bijections between two languages preserve `Language.generatingSeries`. -/
theorem generatingSeries_eq_of_length_equiv {α β : Type*} {L₁ : Language α} {L₂ : Language β}
    (e : {w : List α // w ∈ L₁} ≃ {w : List β // w ∈ L₂})
    (hlen : ∀ x, (e x).val.length = x.val.length) :
    generatingSeries L₁ = generatingSeries L₂ := by
  rw [generatingSeries_def, generatingSeries_def, wordCount_eq_of_length_equiv e hlen]

/-- Length-preserving bijections between two languages preserve `Language.intGeneratingSeries`. -/
theorem intGeneratingSeries_eq_of_length_equiv {α β : Type*} {L₁ : Language α} {L₂ : Language β}
    (e : {w : List α // w ∈ L₁} ≃ {w : List β // w ∈ L₂})
    (hlen : ∀ x, (e x).val.length = x.val.length) :
    intGeneratingSeries L₁ = intGeneratingSeries L₂ := by
  rw [← map_natCast_generatingSeries, ← map_natCast_generatingSeries,
    generatingSeries_eq_of_length_equiv e hlen]

end WordCountAndSeries

section RegularRationality

/-- **Chomsky–Schützenberger rationality over `ℕ`**: for every regular language `L` over a finite
alphabet `α`, the length generating series `Language.generatingSeries L` is
`ℕ`-semiring-rational. -/
theorem IsRegular.isSemiringRational_generatingSeries {α : Type*} [Finite α] {L : Language α}
    (hL : L.IsRegular) : PowerSeries.IsSemiringRational (generatingSeries L) := by
  classical
  have _ := Fintype.ofFinite α
  obtain ⟨Q, _, M, rfl⟩ := hL
  rw [PowerSeries.isSemiringRational_iff_properPart]
  let Y : Q → PowerSeries ℕ := fun q ↦ PowerSeries.properPart (generatingSeries (M.acceptsFrom q))
  let stepPoly : Q → Q → Polynomial ℕ := fun q q' ↦
    Polynomial.C (Finset.univ.filter fun a : α ↦ M.step q a = q').card * Polynomial.X
  let basePoly : Q → Polynomial ℕ := fun q ↦
    Polynomial.C (Finset.univ.filter fun a : α ↦ M.step q a ∈ M.accept).card * Polynomial.X
  have hM0 : ∀ q q', (stepPoly q q').coeff 0 = 0 := fun _ _ ↦ by
    simp [stepPoly]
  have hB0 : ∀ q, (basePoly q).coeff 0 = 0 := fun _ ↦ by
    simp [basePoly]
  have hYp : ∀ q, PowerSeries.IsProper (Y q) := fun q ↦ PowerSeries.isProper_properPart _
  have hY : ∀ q, Y q =
      (∑ q' : Q, (stepPoly q q' : PowerSeries ℕ) * Y q') + (basePoly q : PowerSeries ℕ) := by
    intro q
    ext d
    rcases d with _ | _ | n
    · have h0L := (hYp q).coeff_zero
      rw [h0L, map_add, map_sum, Polynomial.coeff_coe, hB0 q, add_zero]
      exact (Finset.sum_eq_zero fun q' _ ↦ by
        have hp : PowerSeries.IsProper ((stepPoly q q' : PowerSeries ℕ) * Y q') :=
          PowerSeries.IsProper.mul_right _ (hYp q')
        exact hp.coeff_zero).symm
    · rw [map_add, map_sum]
      have hlhs : PowerSeries.coeff 1 (Y q) =
          ∑ a : α, wordCount (M.acceptsFrom (M.step q a)) 0 := by
        rw [PowerSeries.coeff_properPart, ite_eq_right one_ne_zero, coeff_generatingSeries,
          wordCount_DFA_acceptsFrom]
      have hsum0 : ∑ q' : Q, PowerSeries.coeff 1 ((stepPoly q q' : PowerSeries ℕ) * Y q') = 0 := by
        refine Finset.sum_eq_zero fun q' _ ↦ ?_
        dsimp only [stepPoly]
        rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, mul_assoc,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, (hYp q').coeff_zero, mul_zero]
      have hbase1 : PowerSeries.coeff 1 (basePoly q : PowerSeries ℕ) =
          (Finset.univ.filter fun a : α ↦ M.step q a ∈ M.accept).card := by
        dsimp only [basePoly]
        rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_one_X, mul_one]
      rw [hlhs, hsum0, zero_add, hbase1, Finset.card_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [wordCount_zero]
      by_cases ha : M.step q a ∈ M.accept
      · have hyes : [] ∈ M.acceptsFrom (M.step q a) := ha
        rw [ite_eq_left hyes, ite_eq_left ha]
      · have hnot : [] ∉ M.acceptsFrom (M.step q a) := ha
        rw [ite_eq_right hnot, ite_eq_right ha]
    · rw [map_add, map_sum]
      have hlhs : PowerSeries.coeff (n + 2) (Y q) =
          ∑ a : α, wordCount (M.acceptsFrom (M.step q a)) (n + 1) := by
        rw [PowerSeries.coeff_properPart, ite_eq_right (Nat.succ_ne_zero (n + 1)),
          coeff_generatingSeries, wordCount_DFA_acceptsFrom]
      have hbase2 : PowerSeries.coeff (n + 2) (basePoly q : PowerSeries ℕ) = 0 := by
        dsimp only [basePoly]
        rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, PowerSeries.coeff_C_mul,
          PowerSeries.coeff_X, ite_eq_right (by omega), mul_zero]
      have hrhs : ∀ q' : Q,
          PowerSeries.coeff (n + 2) ((stepPoly q q' : PowerSeries ℕ) * Y q') =
            (Finset.univ.filter fun a : α ↦ M.step q a = q').card *
              wordCount (M.acceptsFrom q') (n + 1) := fun q' ↦ by
        dsimp only [stepPoly, Y]
        rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, mul_assoc,
          PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_properPart,
          ite_eq_right (Nat.succ_ne_zero n), coeff_generatingSeries]
      rw [hlhs, hbase2, add_zero]
      simp_rw [hrhs]
      have hpart := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset Q))
        (g := fun a ↦ M.step q a)
        (f := fun a ↦ wordCount (M.acceptsFrom (M.step q a)) (n + 1))
        (fun _ _ ↦ Finset.mem_univ _)
      rw [← hpart]
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2],
        Finset.sum_const, smul_eq_mul]
  exact PowerSeries.isSemiringRational_of_fintype_linear_system
    stepPoly basePoly hM0 hB0 Y hYp hY M.start

/-- For every regular language `L` over a finite alphabet `α`, the integer length generating series
`Language.intGeneratingSeries L` is `ℤ`-semiring-rational. -/
theorem IsRegular.isSemiringRational_intGeneratingSeries {α : Type*} [Finite α] {L : Language α}
    (hL : L.IsRegular) : PowerSeries.IsSemiringRational (intGeneratingSeries L) := by
  rw [← map_natCast_generatingSeries]
  exact hL.isSemiringRational_generatingSeries.map (Nat.castRingHom ℤ)

private def stateLanguage {α Q : Type*} (M : DFA α Q) (p q : Q) : Language α :=
  {w : List α | M.evalFrom p w = q}

private theorem transitionMatrix_pow_apply {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) :
    ∀ (n : ℕ) (p q : Q),
      ((Matrix.of fun r s : Q ↦
        ((Finset.univ.filter fun a : α ↦ M.step r a = s).card : ℤ)) ^ n) p q =
        (wordCount (stateLanguage M p q) n : ℤ)
  | 0, p, q => by
    rw [pow_zero, Matrix.one_apply, wordCount_zero]
    by_cases hpq : p = q
    · have hyes : [] ∈ stateLanguage M p q := hpq
      rw [ite_eq_left hpq, ite_eq_left hyes, Nat.cast_one]
    · have hnot : [] ∉ stateLanguage M p q := hpq
      rw [ite_eq_right hpq, ite_eq_right hnot, Nat.cast_zero]
  | n + 1, p, q => by
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [transitionMatrix_pow_apply M n]
    have hsplit : wordCount (stateLanguage M p q) (n + 1) =
        ∑ a : α, wordCount (stateLanguage M (M.step p a) q) n := by
      simp only [wordCount_def]
      have heq : {u : List α | u ∈ stateLanguage M p q ∧ u.length = n + 1} =
          {u : List α | (∃ a w, u = a :: w ∧ w ∈ stateLanguage M (M.step p a) q) ∧
            u.length = n + 1} := by
        ext u
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hu, hlen⟩
          rcases u with _ | ⟨a, w⟩
          · simp at hlen
          · exact ⟨⟨a, w, rfl, hu⟩, hlen⟩
        · rintro ⟨⟨a, w, rfl, hw⟩, hlen⟩
          exact ⟨hw, hlen⟩
      rw [heq]
      exact wordCount_cons_split (fun a w ↦ w ∈ stateLanguage M (M.step p a) q) n
    rw [hsplit, Nat.cast_sum]
    have hpart := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset α)) (t := (Finset.univ : Finset Q))
      (g := fun a ↦ M.step p a)
      (f := fun a ↦ (wordCount (stateLanguage M (M.step p a) q) n : ℤ))
      (fun _ _ ↦ Finset.mem_univ _)
    rw [← hpart]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2],
      Finset.sum_const, nsmul_eq_mul]
    rfl

private theorem wordCount_accepts_eq_sum_transitionMatrix_pow {α Q : Type*} [Fintype α] [Fintype Q]
    [DecidableEq Q] (M : DFA α Q) (F : Finset Q) (hF : ∀ q, q ∈ F ↔ q ∈ M.accept) (n : ℕ) :
    (wordCount M.accepts n : ℤ) =
      ∑ q ∈ F, ((Matrix.of fun r s : Q ↦
        ((Finset.univ.filter fun a : α ↦ M.step r a = s).card : ℤ)) ^ n) M.start q := by
  simp_rw [transitionMatrix_pow_apply M n]
  rw [← Nat.cast_sum]
  congr 1
  simp only [wordCount_def]
  have _ : ∀ q : {q // q ∈ F},
      Finite {w : List α | w ∈ stateLanguage M M.start q.val ∧ w.length = n} := fun q ↦
    (finite_words_of_length (stateLanguage M M.start q.val) n).to_subtype
  let e : {w : List α | w ∈ M.accepts ∧ w.length = n} ≃
      Σ q : {q // q ∈ F}, {w : List α | w ∈ stateLanguage M M.start q.val ∧ w.length = n} :=
    { toFun := fun x ↦
        ⟨⟨M.evalFrom M.start x.val, (hF _).mpr x.property.1⟩, ⟨x.val, rfl, x.property.2⟩⟩
      invFun := fun y ↦
        ⟨y.2.val, by
          have hw : M.evalFrom M.start y.2.val = y.1.val := y.2.property.1
          change M.evalFrom M.start y.2.val ∈ M.accept
          rw [hw]
          exact (hF y.1.val).mp y.1.property, y.2.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun y ↦ by
        rcases y with ⟨⟨q, hqF⟩, ⟨w, hwq, hwn⟩⟩
        have hqeq : M.evalFrom M.start w = q := hwq
        subst hqeq
        rfl }
  rw [Nat.card_congr e, Nat.card_sigma, ← Finset.sum_coe_sort F]

private theorem coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha]

/-- **Transfer-matrix rational representation over `ℤ`**: for every regular language `L` over a
finite alphabet `α`, there exist polynomials `P, Q : Polynomial ℤ` such that `Q.coeff 0 = 1` and
`(Q : PowerSeries ℤ) * intGeneratingSeries L = (P : PowerSeries ℤ)`. -/
theorem IsRegular.exists_polynomial_mul_intGeneratingSeries_eq {α : Type*} [Finite α]
    {L : Language α} (hL : L.IsRegular) :
    ∃ P Q : Polynomial ℤ,
      Q.coeff 0 = 1 ∧ (Q : PowerSeries ℤ) * intGeneratingSeries L = (P : PowerSeries ℤ) := by
  classical
  have _ := Fintype.ofFinite α
  obtain ⟨S, _, M, rfl⟩ := hL
  let A : Matrix S S ℤ := Matrix.of fun r s : S ↦
    ((Finset.univ.filter fun a : α ↦ M.step r a = s).card : ℤ)
  let F : Finset S := Finset.univ.filter (· ∈ M.accept)
  have hF : ∀ q, q ∈ F ↔ q ∈ M.accept := fun q ↦ by simp [F]
  have hwc : ∀ n : ℕ, (wordCount M.accepts n : ℤ) = ∑ q ∈ F, (A ^ n) M.start q :=
    wordCount_accepts_eq_sum_transitionMatrix_pow M F hF
  let χ : Polynomial ℤ := A.charpoly
  let d : ℕ := Fintype.card S
  have hdeg : χ.natDegree = d := Matrix.charpoly_natDegree_eq_dim A
  have hmonic : χ.Monic := Matrix.charpoly_monic A
  have hCH : ∑ i ∈ Finset.range (d + 1), χ.coeff i • A ^ i = 0 := by
    have h := Matrix.aeval_self_charpoly A
    rw [Polynomial.aeval_eq_sum_range, hdeg] at h
    exact h
  have hrec_mat : ∀ k : ℕ, ∑ i ∈ Finset.range (d + 1), χ.coeff i • A ^ (i + k) = 0 := fun k ↦ by
    have hmul := congrArg (· * A ^ k) hCH
    rw [Matrix.zero_mul, Finset.sum_mul] at hmul
    simpa only [smul_mul_assoc, ← pow_add] using hmul
  have hrec : ∀ k : ℕ,
      ∑ j ∈ Finset.range (d + 1), χ.coeff (d - j) * (wordCount M.accepts (k + d - j) : ℤ) = 0 := by
    intro k
    have hflip := Finset.sum_range_reflect (fun i ↦ χ.coeff i • A ^ (i + k)) (d + 1)
    simp only [Nat.add_sub_cancel] at hflip
    rw [hrec_mat k] at hflip
    have hentry : ∀ q : S,
        ∑ j ∈ Finset.range (d + 1), χ.coeff (d - j) * (A ^ (d - j + k)) M.start q = 0 := fun q ↦ by
      have hq := congrFun (congrFun hflip M.start) q
      rw [Matrix.sum_apply, Matrix.zero_apply] at hq
      simpa only [Matrix.smul_apply, zsmul_eq_mul, Int.cast_id] using hq
    simp_rw [hwc, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [← hentry q]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    rw [show k + d - j = d - j + k by omega]
  let Qpoly : Polynomial ℤ :=
    ∑ j ∈ Finset.range (d + 1), Polynomial.C (χ.coeff (d - j)) * Polynomial.X ^ j
  have hQ_coeff : ∀ j : ℕ, Qpoly.coeff j = if j ≤ d then χ.coeff (d - j) else 0 := fun j ↦ by
    dsimp only [Qpoly]
    rw [coeff_finset_sum]
    by_cases hj : j ≤ d
    · rw [ite_eq_left hj, Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        simp [hbj.symm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot
    · rw [ite_eq_right hj]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [Finset.mem_range] at hb
      have hjb : j ≠ b := by omega
      simp [hjb]
  have hQ0 : Qpoly.coeff 0 = 1 := by
    rw [hQ_coeff 0, ite_eq_left (Nat.zero_le d), Nat.sub_zero, ← hdeg]
    exact hmonic.leadingCoeff
  let prodSeries : PowerSeries ℤ := (Qpoly : PowerSeries ℤ) * intGeneratingSeries M.accepts
  have hvanish : ∀ n : ℕ, d ≤ n → PowerSeries.coeff n prodSeries = 0 := by
    intro n hdn
    dsimp only [prodSeries]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (Qpoly : PowerSeries ℤ) *
        PowerSeries.coeff j (intGeneratingSeries M.accepts)) n]
    have hsub : ∑ j ∈ Finset.range (d + 1),
          PowerSeries.coeff j (Qpoly : PowerSeries ℤ) *
            PowerSeries.coeff (n - j) (intGeneratingSeries M.accepts) =
        ∑ j ∈ Finset.range (n + 1),
          PowerSeries.coeff j (Qpoly : PowerSeries ℤ) *
            PowerSeries.coeff (n - j) (intGeneratingSeries M.accepts) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdn)) fun j _ hjnot ↦ ?_
      rw [Finset.mem_range, not_lt] at hjnot
      rw [Polynomial.coeff_coe, hQ_coeff j, ite_eq_right (by omega), zero_mul]
    rw [← hsub]
    have heq : ∑ j ∈ Finset.range (d + 1),
          PowerSeries.coeff j (Qpoly : PowerSeries ℤ) *
            PowerSeries.coeff (n - j) (intGeneratingSeries M.accepts) =
        ∑ j ∈ Finset.range (d + 1),
          χ.coeff (d - j) * (wordCount M.accepts ((n - d) + d - j) : ℤ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [Polynomial.coeff_coe, hQ_coeff j, ite_eq_left (by omega), coeff_intGeneratingSeries,
        Nat.sub_add_cancel hdn]
    rw [heq]
    exact hrec (n - d)
  let Ppoly : Polynomial ℤ :=
    ∑ m ∈ Finset.range d, Polynomial.C (PowerSeries.coeff m prodSeries) * Polynomial.X ^ m
  refine ⟨Ppoly, Qpoly, hQ0, ?_⟩
  ext n
  rw [Polynomial.coeff_coe]
  dsimp only [Ppoly]
  rw [coeff_finset_sum]
  by_cases hnd : n < d
  · symm
    rw [Finset.sum_eq_single n]
    · simp [prodSeries]
    · intro b _ hbn
      simp [hbn.symm]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hnd) hnot
  · rw [hvanish n (by omega)]
    symm
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    rw [Finset.mem_range] at hb
    have hnb : n ≠ b := by omega
    simp [hnb]

end RegularRationality

section Witnesses

/-- The full language `⊤ : Language α` over any alphabet `α` is regular. -/
theorem isRegular_top {α : Type*} : (⊤ : Language α).IsRegular :=
  ⟨Unit, inferInstance, ⟨fun _ _ ↦ (), (), Set.univ⟩, by
    ext w
    change () ∈ (Set.univ : Set Unit) ↔ w ∈ (⊤ : Language α)
    exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩⟩

/-- For any finite alphabet `α`, the length-`n` word count of `⊤ : Language α` is
`Fintype.card α ^ n`. -/
@[simp, grind =]
theorem wordCount_top {α : Type*} [Fintype α] (n : ℕ) :
    wordCount (⊤ : Language α) n = Fintype.card α ^ n := by
  rw [wordCount_def]
  let e : {w : List α | w ∈ (⊤ : Language α) ∧ w.length = n} ≃ (Fin n → α) :=
    { toFun := fun w i ↦ w.val[i.val]'(by rw [w.property.2]; exact i.isLt)
      invFun := fun f ↦ ⟨List.ofFn f, trivial, List.length_ofFn⟩
      left_inv := fun ⟨w, _, hwn⟩ ↦ Subtype.ext (by
        subst hwn
        exact List.ofFn_get w)
      right_inv := fun f ↦ funext fun i ↦ by simp }
  rw [Nat.card_congr e]
  simp

/-- Over the binary alphabet `Bool`, the length-`n` word count of `⊤ : Language Bool` is `2 ^ n`. -/
theorem wordCount_top_bool (n : ℕ) : wordCount (⊤ : Language Bool) n = 2 ^ n := by
  simp

/-- Over `Bool`, the integer generating series of `⊤ : Language Bool` satisfies
`(1 - 2 * X) * intGeneratingSeries (⊤ : Language Bool) = 1`. -/
theorem one_sub_two_X_mul_intGeneratingSeries_top_bool :
    ((1 - 2 * Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) *
      intGeneratingSeries (⊤ : Language Bool) = 1 := by
  have hpoly : ((1 - 2 * Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) =
      1 - PowerSeries.C 2 * PowerSeries.X := by
    rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_X]
    congr 2
    ext k
    rw [Polynomial.coeff_coe, PowerSeries.coeff_C]
    rcases k with _ | k <;> simp
  rw [hpoly]
  ext n
  rcases n with _ | n
  · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      mul_zero, sub_zero, coeff_intGeneratingSeries, wordCount_top_bool, pow_zero,
      PowerSeries.coeff_zero_one]
    rfl
  · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_intGeneratingSeries, coeff_intGeneratingSeries, wordCount_top_bool, wordCount_top_bool,
      PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n)]
    push_cast
    rw [pow_succ']
    ring

/-- The unary dyadic-length language `{w : List Unit | ∃ k : ℕ, w.length = 2 ^ k}`. -/
def dyadicLengthLanguage : Language Unit :=
  {w : List Unit | ∃ k : ℕ, w.length = 2 ^ k}

/-- Definitional unfolding of `Language.dyadicLengthLanguage`. -/
theorem dyadicLengthLanguage_def :
    dyadicLengthLanguage = {w : List Unit | ∃ k : ℕ, w.length = 2 ^ k} := rfl

/-- Membership criterion for `Language.dyadicLengthLanguage`. -/
@[simp, grind =]
theorem mem_dyadicLengthLanguage_iff (w : List Unit) :
    w ∈ dyadicLengthLanguage ↔ ∃ k : ℕ, w.length = 2 ^ k := Iff.rfl

/-- At length `n`, `Language.dyadicLengthLanguage` has word count `1` if `n` is a power of `2` and
`0` otherwise. -/
theorem wordCount_dyadicLengthLanguage (n : ℕ) :
    wordCount dyadicLengthLanguage n =
      @ite ℕ (∃ k : ℕ, n = 2 ^ k) (Classical.propDecidable _) 1 0 := by
  rw [wordCount_def]
  have hunit : ∀ w : List Unit, w.length = n → w = List.replicate n () := fun w hwn ↦ by
    refine List.ext_getElem (by simp [hwn]) fun i _ _ ↦ ?_
    simp
  by_cases hpow : ∃ k : ℕ, n = 2 ^ k
  · have heq : {w : List Unit | w ∈ dyadicLengthLanguage ∧ w.length = n} =
        {List.replicate n ()} := by
      ext w
      simp only [Set.mem_ofPred_eq, mem_dyadicLengthLanguage_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨_, hwn⟩ ↦ hunit w hwn, fun hw ↦ ?_⟩
      subst hw
      simpa using hpow
    rw [heq, ite_eq_left hpow]
    simp
  · have heq : {w : List Unit | w ∈ dyadicLengthLanguage ∧ w.length = n} = ∅ := by
      ext w
      simp only [Set.mem_ofPred_eq, mem_dyadicLengthLanguage_iff, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨⟨k, hwk⟩, hwn⟩
      exact hpow ⟨k, hwn.symm.trans hwk⟩
    rw [heq, ite_eq_right hpow]
    simp

/-- Negative witness: `Language.intGeneratingSeries Language.dyadicLengthLanguage` satisfies no
nontrivial `ℤ[X]`-linear relation `Q * S = P` with `Q ≠ 0`. -/
theorem not_exists_polynomial_mul_intGeneratingSeries_dyadicLengthLanguage :
    ¬ ∃ P Q : Polynomial ℤ,
      Q ≠ 0 ∧ (Q : PowerSeries ℤ) * intGeneratingSeries dyadicLengthLanguage =
        (P : PowerSeries ℤ) := by
  classical
  rintro ⟨P, Q, hQne, heq⟩
  let d₀ : ℕ := Q.natTrailingDegree
  have hQd₀ : Q.coeff d₀ ≠ 0 := Polynomial.trailingCoeff_ne_zero.mpr hQne
  let k : ℕ := max (Q.natDegree + 1) (P.natDegree + 1)
  have hkQ : Q.natDegree < 2 ^ k :=
    lt_of_lt_of_le (Nat.lt_of_succ_le (le_max_left _ _)) (Nat.le_of_lt Nat.lt_two_pow_self)
  have hkP : P.natDegree < 2 ^ (k + 1) + d₀ := by
    have h1 : P.natDegree < k := Nat.lt_of_succ_le (le_max_right _ _)
    have h2 : k < 2 ^ (k + 1) := lt_trans (Nat.lt_succ_self k) Nat.lt_two_pow_self
    omega
  let n : ℕ := 2 ^ (k + 1) + d₀
  have hPn : PowerSeries.coeff n (P : PowerSeries ℤ) = 0 := by
    rw [Polynomial.coeff_coe]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt hkP
  have hLHS := congrArg (PowerSeries.coeff n) heq
  rw [hPn, PowerSeries.coeff_mul] at hLHS
  have hsingle : ∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 (Q : PowerSeries ℤ) *
          PowerSeries.coeff p.2 (intGeneratingSeries dyadicLengthLanguage) =
      Q.coeff d₀ := by
    rw [Finset.sum_eq_single (d₀, 2 ^ (k + 1))]
    · rw [Polynomial.coeff_coe, coeff_intGeneratingSeries, wordCount_dyadicLengthLanguage]
      have hex : ∃ m : ℕ, 2 ^ (k + 1) = 2 ^ m := ⟨k + 1, rfl⟩
      rw [ite_eq_left hex]
      simp
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      have hij_eq : i + j = 2 ^ (k + 1) + d₀ := hij
      rw [Polynomial.coeff_coe, coeff_intGeneratingSeries, wordCount_dyadicLengthLanguage]
      by_cases hi_lt : i < d₀
      · rw [Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hi_lt, zero_mul]
      · by_cases hi_gt : Q.natDegree < i
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi_gt, zero_mul]
        · by_cases hjpow : ∃ m : ℕ, j = 2 ^ m
          · exfalso
            obtain ⟨m, rfl⟩ := hjpow
            have hi_ge : d₀ ≤ i := not_lt.mp hi_lt
            have hi_lt_pow : i < 2 ^ k := lt_of_le_of_lt (not_lt.mp hi_gt) hkQ
            have hpow_succ : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; ring
            have hj_gt : 2 ^ k < 2 ^ m := by omega
            have hj_le : 2 ^ m ≤ 2 ^ (k + 1) := by omega
            have hm_gt : k < m :=
              (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hj_gt
            have hm_le : m ≤ k + 1 :=
              (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hj_le
            have hm_eq : m = k + 1 := by omega
            subst hm_eq
            have hi_eq : i = d₀ := by omega
            exact hne (Prod.ext hi_eq rfl)
          · rw [ite_eq_right hjpow]
            simp
    · intro hnot
      exfalso
      exact hnot (Finset.mem_antidiagonal.mpr (Nat.add_comm _ _))
  rw [hsingle] at hLHS
  exact hQd₀ hLHS

/-- Negative witness: the unary dyadic-length language `Language.dyadicLengthLanguage` is not
regular. -/
theorem not_isRegular_dyadicLengthLanguage : ¬ dyadicLengthLanguage.IsRegular := by
  intro hreg
  obtain ⟨P, Q, hQ0, heq⟩ := hreg.exists_polynomial_mul_intGeneratingSeries_eq
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.coeff_zero] at hQ0
    exact zero_ne_one hQ0
  exact not_exists_polynomial_mul_intGeneratingSeries_dyadicLengthLanguage ⟨P, Q, hQne, heq⟩

end Witnesses

end Language
