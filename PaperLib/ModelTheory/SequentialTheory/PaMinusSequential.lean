module

public import PaperLib.ModelTheory.SequentialTheory.ExpCoding
public import PaperLib.ModelTheory.SequentialTheory.FactFCut
public import PaperLib.ModelTheory.SequentialTheory.Sequential

import PaperLib.ModelTheory.Arithmetic.ArithmetizedCoding
import TauCeti.ModelTheory.Semantics

/-!
# Sequentiality of $\mathsf{PA}^-$ Without Induction

This module proves that the finite base theory `FirstOrder.Arithmetic.paMinusTheory`
($\mathsf{PA}^-$) of discrete canonically ordered commutative semirings is sequential
(`FirstOrder.Arithmetic.paMinusTheory_isSequential`), following Jeřábek's sequence-encoding
construction without induction:

1. **Totalized Gödel $\beta$-coding over polynomial pairing (`paMinusBetaFormula`)**:
   combines `polyPairFormula` (`w = (a + b)^2 + a`) with bounded Euclidean remainder extraction
   modulo `1 + (i + 1) * b`, defaulting to `0` whenever `a` admits no remainder modulo
   `1 + (i + 1) * b`, so every `(i, w)` determines a unique value `y ≤ w` in any model of
   `paMinusTheory`.
2. **Inductive Chinese Remainder cut via Solovay cut shortening (`paSeqCutFormula`)**:
   proves that the class of indices `k` admitting a common multiple `D > 0` of `1, ..., k + 1` and
   pairwise-coprime Chinese Remainder lifts for `1 + (i + 1) * b` contains `0` and is closed under
   successor `x ↦ x + 1`, then applies `SyntacticInterpretation.exists_isDefinableCut_of_inductive`
   to obtain a definable cut `paSeqCutFormula` on which `paMinusTheory` interprets `robinsonQ` and
   satisfies `pudlakSeqExtensionSentence`.
3. **`[Nontrivial]` positive and negative witnesses**:
   verifies `paMinusTheory.IsSequential` on `ℕ` and `NonnegIntPoly` (`ℕ` and `NonnegIntPoly` both
   model `paMinusTheory` and satisfy `paSeqCutFormula` on standard numerals while `Fin 2` in
   `Language.empty` is not sequential).

## Main declarations

- `FirstOrder.Arithmetic.paMinusBetaFormula`,
  `FirstOrder.Arithmetic.paMinusBetaFormula_def`,
  `FirstOrder.Arithmetic.isOrderDelta0_paMinusBetaFormula`,
  `FirstOrder.Arithmetic.realize_paMinusBetaFormula_iff`,
  `FirstOrder.Arithmetic.paMinusBetaFormula_le`,
  `FirstOrder.Arithmetic.paMinusBetaFormula_unique`,
  `FirstOrder.Arithmetic.existsUnique_paMinusBetaFormula`,
  `FirstOrder.Arithmetic.realize_paMinusBetaFormula_polyPair`: totalized sequence decoding in
  models of `paMinusTheory`.
- `FirstOrder.Arithmetic.paSeqCutFormula`,
  `FirstOrder.Arithmetic.paSeqInterp`,
  `FirstOrder.Arithmetic.isDefinableCut_paSeqCutFormula`,
  `FirstOrder.Arithmetic.paMinusTheory_isSequentialVia`,
  `FirstOrder.Arithmetic.paMinusTheory_isSequential`: Jeřábek's definable cut and proof that
  `paMinusTheory` is sequential.
- `FirstOrder.Arithmetic.paMinusTheory_sequential_witnesses`: `[Nontrivial]` positive and
  negative witnesses on `ℕ`, `NonnegIntPoly`, and `Fin 2`.
-/

public section

namespace FirstOrder.Arithmetic

open FirstOrder FirstOrder.Language BoundedFormula

section PrivateHelpers

private lemma fin_snoc_0 {α : Type*} (a : α) : Fin.snoc (default : Fin 0 → α) a = ![a] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_1 {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_2 {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_3 {α : Type*} (a b c d : α) : Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_4 {α : Type*} (a b c d e : α) :
    Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by ext i; fin_cases i <;> rfl

private lemma fin_snoc_5 {α : Type*} (a b c d e f : α) :
    Fin.snoc ![a, b, c, d, e] f = ![a, b, c, d, e, f] := by ext i; fin_cases i <;> rfl

private lemma fin_snoc_6 {α : Type*} (a b c d e f g : α) :
    Fin.snoc ![a, b, c, d, e, f] g = ![a, b, c, d, e, f, g] := by ext i; fin_cases i <;> rfl

private lemma realize_bvar_M {M : Type*} [Language.arithmetic.Structure M] {k : ℕ}
    (i : Fin k) (xs : Fin k → M) :
    (&i : Language.arithmetic.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma realize_subst2_M {M : Type*} [Language.arithmetic.Structure M] {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 2)
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst3_M {M : Type*} [Language.arithmetic.Structure M] {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst4_M {M : Type*} [Language.arithmetic.Structure M] {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 4)
    (t₀ t₁ t₂ t₃ : Language.arithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst5_M {M : Type*} [Language.arithmetic.Structure M] {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty 5)
    (t₀ t₁ t₂ t₃ t₄ : Language.arithmetic.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃, t₄]).Realize Empty.elim xs ↔ φ.Realize Empty.elim
      ![t₀.realize (Sum.elim Empty.elim xs), t₁.realize (Sum.elim Empty.elim xs),
        t₂.realize (Sum.elim Empty.elim xs), t₃.realize (Sum.elim Empty.elim xs),
        t₄.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma isOrderDelta0_bdEqual_M {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁ =' t₂).IsOrderDelta0 := (BoundedFormula.IsAtomic.equal t₁ t₂).isOrderDelta0

private lemma isOrderDelta0_term_le_M {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁.le t₂).IsOrderDelta0 := (BoundedFormula.IsAtomic.rel leSymb ![t₁, t₂]).isOrderDelta0

private lemma isOrderDelta0_term_lt_M {k : ℕ} (t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin k)) :
    (t₁.lt t₂).IsOrderDelta0 :=
  (isOrderDelta0_term_le_M t₁ t₂).inf (isOrderDelta0_term_le_M t₂ t₁).not

end PrivateHelpers

/-! ### 1. Totalized Gödel $\beta$-Coding Over Polynomial Pairing -/

private def paMinusBetaRaw : Language.arithmetic.BoundedFormula Empty 3 :=
  let modTerm : Language.arithmetic.Term (Empty ⊕ Fin 6) :=
    (1 : Language.arithmetic.Term (Empty ⊕ Fin 6)) + (&1 + 1) * &4
  bdExLe (&2) (bdExLe (&2)
    (polyPairFormula.substBound ![&3, &4, &2] ⊓
      Term.lt (L := Language.arithmetic) (&0) (1 + (&1 + 1) * &4) ⊓
      bdExLe (&3) ((&3 : Language.arithmetic.Term (Empty ⊕ Fin 6)) =' (&5 * modTerm + &0))))

private lemma isOrderDelta0_paMinusBetaRaw : paMinusBetaRaw.IsOrderDelta0 := by
  refine .bdExLe _ (.bdExLe _ (.inf (.inf (isOrderDelta0_polyPairFormula.substBound _) ?_) ?_))
  · exact isOrderDelta0_term_lt_M _ _
  · exact .bdExLe _ (isOrderDelta0_bdEqual_M _ _)

/-- Totalized Gödel $\beta$-coding formula `paMinusBetaFormula` (`&0 = y, &1 = i, &2 = w`) over
`polyPairFormula`: returns the remainder of `a` modulo `1 + (i + 1) * b` whenever
`w = (a + b)^2 + a` and such a remainder exists below `1 + (i + 1) * b`, defaulting to `0`
otherwise. -/
@[expose] def paMinusBetaFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  let modTerm : Language.arithmetic.Term (Empty ⊕ Fin 6) :=
    (1 : Language.arithmetic.Term (Empty ⊕ Fin 6)) + (&1 + 1) * &4
  let raw : Language.arithmetic.BoundedFormula Empty 3 :=
    bdExLe (&2) (bdExLe (&2)
      (polyPairFormula.substBound ![&3, &4, &2] ⊓
        Term.lt (L := Language.arithmetic) (&0) (1 + (&1 + 1) * &4) ⊓
        bdExLe (&3)
          ((&3 : Language.arithmetic.Term (Empty ⊕ Fin 6)) =' (&5 * modTerm + &0))))
  raw ⊔ (((&0 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' 0) ⊓
    ∼(bdExLe (&2) (raw.substBound ![&3, &1, &2])))

/-- Definitional equation unfolding `paMinusBetaFormula`. -/
theorem paMinusBetaFormula_def :
    paMinusBetaFormula =
      let modTerm : Language.arithmetic.Term (Empty ⊕ Fin 6) :=
        (1 : Language.arithmetic.Term (Empty ⊕ Fin 6)) + (&1 + 1) * &4
      let raw : Language.arithmetic.BoundedFormula Empty 3 :=
        bdExLe (&2) (bdExLe (&2)
          (polyPairFormula.substBound ![&3, &4, &2] ⊓
            Term.lt (L := Language.arithmetic) (&0) (1 + (&1 + 1) * &4) ⊓
            bdExLe (&3) ((&3 : Language.arithmetic.Term (Empty ⊕ Fin 6)) ='
              (&5 * modTerm + &0))))
      raw ⊔ (((&0 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' 0) ⊓
        ∼(bdExLe (&2) (raw.substBound ![&3, &1, &2]))) := rfl

/-- `paMinusBetaFormula` is an order-$\Delta_0$ formula. -/
@[simp]
theorem isOrderDelta0_paMinusBetaFormula : paMinusBetaFormula.IsOrderDelta0 :=
  .sup isOrderDelta0_paMinusBetaRaw
    (.inf (isOrderDelta0_bdEqual_M _ _)
      (.not (.bdExLe _ (isOrderDelta0_paMinusBetaRaw.substBound _))))

section BetaProperties

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ paMinusTheory]

private lemma realize_paMinusBetaRaw_iff (y i w : M) :
    paMinusBetaRaw.Realize Empty.elim ![y, i, w] ↔
      ∃ a b : M, (a + b) * (a + b) + a = w ∧
        y < 1 + (i + 1) * b ∧ ∃ q : M, a = q * (1 + (i + 1) * b) + y := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  simp only [paMinusBetaRaw, realize_bdExLe, BoundedFormula.realize_inf, realize_subst3_M,
    realize_polyPairFormula_iff, Term.realize_lt, BoundedFormula.realize_bdEqual, realize_add,
    realize_mul, realize_one, realize_bvar_M, fin_snoc_3, fin_snoc_4, fin_snoc_5]
  change (∃ a ≤ w, ∃ b ≤ w, ((a + b) * (a + b) + a = w ∧ y < 1 + (i + 1) * b) ∧
    ∃ q ≤ a, a = q * (1 + (i + 1) * b) + y) ↔ _
  constructor
  · rintro ⟨a, _, b, _, ⟨hpair, hlt⟩, q, _, hq⟩
    exact ⟨a, b, hpair, hlt, q, hq⟩
  · rintro ⟨a, b, hpair, hlt, q, hq⟩
    have hle := polyPairFormula_le ((realize_polyPairFormula_iff a b w).mpr hpair)
    have hq_le : q ≤ a := by
      have hqm : q * (1 + (i + 1) * b) ≤ a := hq ▸ le_self_add
      have h1m : (1 : M) ≤ 1 + (i + 1) * b := le_self_add
      have hq1 : q * 1 ≤ q * (1 + (i + 1) * b) := mul_le_mul_of_nonneg_left h1m zero_le
      simpa only [mul_one] using hq1.trans hqm
    exact ⟨a, hle.1, b, hle.2, ⟨hpair, hlt⟩, q, hq_le, hq⟩

private lemma paMinusBetaRaw_le {y i w : M}
    (h : paMinusBetaRaw.Realize Empty.elim ![y, i, w]) : y ≤ w := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨a, b, hpair, _, q, hq⟩ := (realize_paMinusBetaRaw_iff y i w).mp h
  have hle := polyPairFormula_le ((realize_polyPairFormula_iff a b w).mpr hpair)
  exact (hq ▸ le_add_self).trans hle.1

private lemma paMinusBetaRaw_unique {y₁ y₂ i w : M}
    (h₁ : paMinusBetaRaw.Realize Empty.elim ![y₁, i, w])
    (h₂ : paMinusBetaRaw.Realize Empty.elim ![y₂, i, w]) : y₁ = y₂ := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨a₁, b₁, hp₁, hlt₁, q₁, hq₁⟩ := (realize_paMinusBetaRaw_iff y₁ i w).mp h₁
  obtain ⟨a₂, b₂, hp₂, hlt₂, q₂, hq₂⟩ := (realize_paMinusBetaRaw_iff y₂ i w).mp h₂
  obtain ⟨rfl, rfl⟩ := polyPairFormula_injective
    ((realize_polyPairFormula_iff a₁ b₁ w).mpr hp₁)
    ((realize_polyPairFormula_iff a₂ b₂ w).mpr hp₂)
  let m := 1 + (i + 1) * b₁
  have hqeq : q₁ = q₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hstep : q₁ + 1 ≤ q₂ := Order.add_one_le_iff.mpr hlt
      have hmul : (q₁ + 1) * m ≤ q₂ * m := mul_le_mul_of_nonneg_right hstep zero_le
      have hcontr : q₁ * m + y₁ < (q₁ + 1) * m := by
        rw [add_mul, one_mul]; exact add_lt_add_of_le_of_lt le_rfl hlt₁
      exact absurd (hq₁.symm.trans hq₂)
        (ne_of_lt (hcontr.trans_le (hmul.trans le_self_add)))
    · have hstep : q₂ + 1 ≤ q₁ := Order.add_one_le_iff.mpr hgt
      have hmul : (q₂ + 1) * m ≤ q₁ * m := mul_le_mul_of_nonneg_right hstep zero_le
      have hcontr : q₂ * m + y₂ < (q₂ + 1) * m := by
        rw [add_mul, one_mul]; exact add_lt_add_of_le_of_lt le_rfl hlt₂
      exact absurd (hq₂.symm.trans hq₁)
        (ne_of_lt (hcontr.trans_le (hmul.trans le_self_add)))
  subst hqeq
  exact add_left_cancel (hq₁.symm.trans hq₂)

/-- Realization of `paMinusBetaFormula` in any compatible model of `paMinusTheory`. -/
theorem realize_paMinusBetaFormula_iff (y i w : M) :
    paMinusBetaFormula.Realize Empty.elim ![y, i, w] ↔
      (∃ a b : M, (a + b) * (a + b) + a = w ∧
        y < 1 + (i + 1) * b ∧ ∃ q : M, a = q * (1 + (i + 1) * b) + y) ∨
      (y = 0 ∧ ¬ ∃ z a b : M, (a + b) * (a + b) + a = w ∧
        z < 1 + (i + 1) * b ∧ ∃ q : M, a = q * (1 + (i + 1) * b) + z) := by
  change (paMinusBetaRaw ⊔ (((&0 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' 0) ⊓
    ∼(bdExLe (&2) (paMinusBetaRaw.substBound ![&3, &1, &2])))).Realize Empty.elim ![y, i, w] ↔ _
  simp only [BoundedFormula.realize_sup, BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual,
    BoundedFormula.realize_not, realize_bdExLe, realize_subst3_M, realize_zero, realize_bvar_M,
    fin_snoc_3, Matrix.cons_val_zero, Matrix.cons_val_one, realize_paMinusBetaRaw_iff]
  refine or_congr Iff.rfl (and_congr_right fun _ ↦ not_congr ?_)
  constructor
  · rintro ⟨z, _, a, b, hpair, hlt, q, hq⟩
    exact ⟨z, a, b, hpair, hlt, q, hq⟩
  · rintro ⟨z, a, b, hpair, hlt, q, hq⟩
    have hz : paMinusBetaRaw.Realize Empty.elim ![z, i, w] :=
      (realize_paMinusBetaRaw_iff z i w).mpr ⟨a, b, hpair, hlt, q, hq⟩
    exact ⟨z, paMinusBetaRaw_le hz, a, b, hpair, hlt, q, hq⟩

/-- Every code `w` and index `i` satisfy `paMinusBetaFormula` for a unique `y ≤ w`. -/
theorem paMinusBetaFormula_le {y i w : M}
    (h : paMinusBetaFormula.Realize Empty.elim ![y, i, w]) : y ≤ w := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rcases (realize_paMinusBetaFormula_iff y i w).mp h with hraw | ⟨rfl, _⟩
  · exact paMinusBetaRaw_le ((realize_paMinusBetaRaw_iff y i w).mpr hraw)
  · exact zero_le

/-- `paMinusBetaFormula` is functional: `w` and `i` determine `y` uniquely. -/
theorem paMinusBetaFormula_unique {y₁ y₂ i w : M}
    (h₁ : paMinusBetaFormula.Realize Empty.elim ![y₁, i, w])
    (h₂ : paMinusBetaFormula.Realize Empty.elim ![y₂, i, w]) : y₁ = y₂ := by
  rcases (realize_paMinusBetaFormula_iff y₁ i w).mp h₁ with hr₁ | ⟨rfl, hn₁⟩
  · rcases (realize_paMinusBetaFormula_iff y₂ i w).mp h₂ with hr₂ | ⟨_, hn₂⟩
    · exact paMinusBetaRaw_unique
        ((realize_paMinusBetaRaw_iff y₁ i w).mpr hr₁)
        ((realize_paMinusBetaRaw_iff y₂ i w).mpr hr₂)
    · exact False.elim (hn₂ ⟨y₁, hr₁⟩)
  · rcases (realize_paMinusBetaFormula_iff y₂ i w).mp h₂ with hr₂ | ⟨rfl, _⟩
    · exact False.elim (hn₁ ⟨y₂, hr₂⟩)
    · rfl

/-- `paMinusBetaFormula` defines a total function `(i, w) ↦ y` in any model of `paMinusTheory`. -/
theorem existsUnique_paMinusBetaFormula (i w : M) :
    ∃! y : M, paMinusBetaFormula.Realize Empty.elim ![y, i, w] := by
  by_cases hex : ∃ z a b : M, (a + b) * (a + b) + a = w ∧
      z < 1 + (i + 1) * b ∧ ∃ q : M, a = q * (1 + (i + 1) * b) + z
  · obtain ⟨z, hz⟩ := hex
    exact ⟨z, (realize_paMinusBetaFormula_iff z i w).mpr (Or.inl hz),
      fun y hy ↦ paMinusBetaFormula_unique hy
        ((realize_paMinusBetaFormula_iff z i w).mpr (Or.inl hz))⟩
  · exact ⟨0, (realize_paMinusBetaFormula_iff 0 i w).mpr (Or.inr ⟨rfl, hex⟩),
      fun y hy ↦ paMinusBetaFormula_unique hy
        ((realize_paMinusBetaFormula_iff 0 i w).mpr (Or.inr ⟨rfl, hex⟩))⟩

/-- Decoding `paMinusBetaFormula` on a valid polynomial pair `(a + b)^2 + a` recovers the exact
remainder `y < 1 + (i + 1) * b`. -/
theorem realize_paMinusBetaFormula_polyPair {a b i y q : M}
    (hlt : y < 1 + (i + 1) * b) (hq : a = q * (1 + (i + 1) * b) + y) (z : M) :
    paMinusBetaFormula.Realize Empty.elim ![z, i, (a + b) * (a + b) + a] ↔ z = y := by
  have hy : paMinusBetaFormula.Realize Empty.elim ![y, i, (a + b) * (a + b) + a] :=
    (realize_paMinusBetaFormula_iff y i _).mpr (Or.inl ⟨a, b, rfl, hlt, q, hq⟩)
  exact ⟨fun hz ↦ paMinusBetaFormula_unique hz hy, fun hzy ↦ hzy ▸ hy⟩

end BetaProperties

/-! ### 2. Inductive Chinese Remainder Cut and Solovay Shortening -/

private def dividesFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  ∃' ((&1 : Language.arithmetic.Term (Empty ⊕ Fin 3)) =' (&0 * &2))

private def allSuccDivFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  ∀' (Term.le (L := Language.arithmetic) (&2) (&0) ⟹
    dividesFormula.substBound ![&2 + 1, &1])

private def bezoutFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  ∃' ∃' (((&2 : Language.arithmetic.Term (Empty ⊕ Fin 4)) * &0) =' (&3 * &1 + 1))

private def modValFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  ∃' ((&0 : Language.arithmetic.Term (Empty ⊕ Fin 4)) =' (&3 * &1 + &2))

private def crtWitnessFormula : Language.arithmetic.BoundedFormula Empty 5 :=
  (∀' ∀' ((Term.lt (L := Language.arithmetic) (&5) (&0) ⊓
      paMinusBetaFormula.substBound ![&6, &5, &2]) ⟹
    modValFormula.substBound ![&4, 1 + (&5 + 1) * &1, &6])) ⊓
  modValFormula.substBound ![&4, 1 + (&0 + 1) * &1, &3]

private def coprimeProdFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  Term.lt (L := Language.arithmetic) 0 (&2) ⊓
  (∀' (Term.le (L := Language.arithmetic) (&3) (&0) ⟹
    dividesFormula.substBound ![1 + (&3 + 1) * &1, &2])) ⊓
  (∀' ((Term.lt (L := Language.arithmetic) (&0) (&3) ⊓
      ∀' (Term.le (L := Language.arithmetic) (&4) (&0) ⟹
        ∃' (((&3 : Language.arithmetic.Term (Empty ⊕ Fin 6)) =' (&4 + &5)) ⊓
          dividesFormula.substBound ![&5, &1]))) ⟹
    bezoutFormula.substBound ![&2, 1 + (&3 + 1) * &1]))

private def crtValidFormula : Language.arithmetic.BoundedFormula Empty 4 :=
  Term.lt (L := Language.arithmetic) 0 (&1) ⊓
  (∀' ∀' ((Term.lt (L := Language.arithmetic) (&4) (&0) ⊓
      paMinusBetaFormula.substBound ![&5, &4, &2]) ⟹
    Term.lt (L := Language.arithmetic) (&5) (1 + (&4 + 1) * &1))) ⊓
  Term.lt (L := Language.arithmetic) (&3) (1 + (&0 + 1) * &1)

private def paSeqCutPreFormula : Language.arithmetic.BoundedFormula Empty 1 :=
  (∃' (Term.lt (L := Language.arithmetic) 0 (&1) ⊓
    allSuccDivFormula.substBound ![&0, &1])) ⊓
  ∀' ∀' ∀' ∀' ((Term.lt (L := Language.arithmetic) 0 (&1) ⊓
      allSuccDivFormula.substBound ![&0, &1] ⊓
      dividesFormula.substBound ![&1, &2] ⊓
      crtValidFormula.substBound ![&0, &2, &3, &4]) ⟹
    ∃' ∃' (crtWitnessFormula.substBound ![&0, &2, &3, &4, &5] ⊓
      coprimeProdFormula.substBound ![&0, &2, &6]))

section CutRealization

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]

private lemma realize_dividesFormula_iff (d m : M) :
    dividesFormula.Realize Empty.elim ![d, m] ↔ ∃ c : M, m = d * c := by
  simp only [dividesFormula, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    realize_mul, realize_bvar_M, fin_snoc_2]; rfl

private lemma realize_allSuccDivFormula_iff (k D : M) :
    allSuccDivFormula.Realize Empty.elim ![k, D] ↔ ∀ j ≤ k, ∃ c : M, D = (j + 1) * c := by
  simp only [allSuccDivFormula, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    Term.realize_le, realize_subst2_M, realize_add, realize_one, realize_bvar_M, fin_snoc_2,
    realize_dividesFormula_iff]; rfl

private lemma realize_bezoutFormula_iff (A B : M) :
    bezoutFormula.Realize Empty.elim ![A, B] ↔ ∃ u v : M, u * A = v * B + 1 := by
  simp only [bezoutFormula, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    realize_add, realize_mul, realize_one, realize_bvar_M, fin_snoc_2, fin_snoc_3]; rfl

private lemma realize_modValFormula_iff (a m y : M) :
    modValFormula.Realize Empty.elim ![a, m, y] ↔ ∃ q : M, a = q * m + y := by
  simp only [modValFormula, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    realize_add, realize_mul, realize_bvar_M, fin_snoc_3]; rfl

private lemma realize_crtWitnessFormula_iff (k b w x a : M) :
    crtWitnessFormula.Realize Empty.elim ![k, b, w, x, a] ↔
      (∀ i < k, ∀ y : M, paMinusBetaFormula.Realize Empty.elim ![y, i, w] →
        ∃ q : M, a = q * (1 + (i + 1) * b) + y) ∧
      ∃ q : M, a = q * (1 + (k + 1) * b) + x := by
  simp only [crtWitnessFormula, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, Term.realize_lt, realize_subst3_M, realize_add, realize_mul,
    realize_one, realize_bvar_M, fin_snoc_5, fin_snoc_6, realize_modValFormula_iff]
  change ((∀ i y : M, i < k ∧ paMinusBetaFormula.Realize Empty.elim ![y, i, w] →
      ∃ q : M, a = q * (1 + (i + 1) * b) + y) ∧
    ∃ q : M, a = q * (1 + (k + 1) * b) + x) ↔ _
  exact and_congr_left fun _ ↦ ⟨fun h i hi y hy ↦ h i y ⟨hi, hy⟩, fun h i y ⟨hi, hy⟩ ↦ h i hi y hy⟩

private lemma realize_coprimeProdFormula_iff (k b P : M) :
    coprimeProdFormula.Realize Empty.elim ![k, b, P] ↔
      0 < P ∧
      (∀ i ≤ k, ∃ c : M, P = (1 + (i + 1) * b) * c) ∧
      (∀ j : M, k < j → (∀ i ≤ k, ∃ d c : M, j = i + d ∧ b = d * c) →
        ∃ u v : M, u * P = v * (1 + (j + 1) * b) + 1) := by
  simp only [coprimeProdFormula, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual,
    Term.realize_lt, Term.realize_le, realize_subst2_M, realize_add, realize_mul, realize_zero,
    realize_one, realize_bvar_M, fin_snoc_3, fin_snoc_4, fin_snoc_5, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, realize_dividesFormula_iff, realize_bezoutFormula_iff]
  rw [and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun j ↦ ?_
  exact ⟨fun h hj hdiv ↦ h ⟨hj, fun i hi ↦ let ⟨d, c, hd, hc⟩ := hdiv i hi; ⟨d, hd, c, hc⟩⟩,
    fun h ⟨hj, hdiv⟩ ↦ h hj fun i hi ↦ let ⟨d, hd, c, hc⟩ := hdiv i hi; ⟨d, c, hd, hc⟩⟩

private lemma realize_crtValidFormula_iff (k b w x : M) :
    crtValidFormula.Realize Empty.elim ![k, b, w, x] ↔
      0 < b ∧
      (∀ i < k, ∀ y : M, paMinusBetaFormula.Realize Empty.elim ![y, i, w] →
        y < 1 + (i + 1) * b) ∧
      x < 1 + (k + 1) * b := by
  simp only [crtValidFormula, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, Term.realize_lt, realize_subst3_M, realize_add, realize_mul,
    realize_zero, realize_one, realize_bvar_M, fin_snoc_4, fin_snoc_5, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [and_assoc]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact ⟨fun h i hi y hy ↦ h i y ⟨hi, hy⟩, fun h i y ⟨hi, hy⟩ ↦ h i hi y hy⟩

private lemma realize_paSeqCutPreFormula_iff (k : M) :
    paSeqCutPreFormula.Realize Empty.elim ![k] ↔
      (∃ D : M, 0 < D ∧ ∀ j ≤ k, ∃ c : M, D = (j + 1) * c) ∧
      (∀ D b w x : M, 0 < D → (∀ j ≤ k, ∃ c : M, D = (j + 1) * c) →
        (∃ t : M, b = D * t) → 0 < b →
        (∀ i < k, ∀ y : M, paMinusBetaFormula.Realize Empty.elim ![y, i, w] →
          y < 1 + (i + 1) * b) →
        x < 1 + (k + 1) * b →
        ∃ a P : M,
          ((∀ i < k, ∀ y : M, paMinusBetaFormula.Realize Empty.elim ![y, i, w] →
              ∃ q : M, a = q * (1 + (i + 1) * b) + y) ∧
            ∃ q : M, a = q * (1 + (k + 1) * b) + x) ∧
          (0 < P ∧
            (∀ i ≤ k, ∃ c : M, P = (1 + (i + 1) * b) * c) ∧
            (∀ j : M, k < j → (∀ i ≤ k, ∃ d c : M, j = i + d ∧ b = d * c) →
              ∃ u v : M, u * P = v * (1 + (j + 1) * b) + 1))) := by
  simp only [paSeqCutPreFormula, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, Term.realize_lt, realize_subst2_M,
    realize_subst3_M, realize_subst4_M, realize_subst5_M, realize_zero, realize_bvar_M,
    fin_snoc_1, fin_snoc_2, fin_snoc_3, fin_snoc_4, fin_snoc_5,
    realize_allSuccDivFormula_iff, realize_dividesFormula_iff,
    realize_crtValidFormula_iff, realize_crtWitnessFormula_iff, realize_coprimeProdFormula_iff]
  refine and_congr_right fun _ ↦ ?_
  exact ⟨fun h D b w x hD0 hD hDb hb0 hw hx ↦ h D b w x ⟨⟨⟨hD0, hD⟩, hDb⟩, hb0, hw, hx⟩,
    fun h D b w x ⟨⟨⟨hD0, hD⟩, hDb⟩, hb0, hw, hx⟩ ↦ h D b w x hD0 hD hDb hb0 hw hx⟩

end CutRealization

section BezoutAndInductiveStep

variable {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ paMinusTheory]

private lemma bezout_moduli_pair {i j b d c : M} (hij : i < j) (hd : j = i + d)
    (hb : b = d * c) (hc : 0 < c) :
    ∃ u v : M, u * (1 + (i + 1) * b) = v * (1 + (j + 1) * b) + 1 := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  have hd_pos : 0 < d := by
    by_contra hd0
    have hdz : d = 0 := le_antisymm (not_lt.mp hd0) zero_le
    rw [hdz, add_zero] at hd
    exact hij.ne hd.symm
  have hd1 : (1 : M) ≤ d := by
    simpa only [zero_add] using Order.add_one_le_iff.mpr hd_pos
  have hc1 : (1 : M) ≤ c := by
    simpa only [zero_add] using Order.add_one_le_iff.mpr hc
  have hdc : c ≤ d * c := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hd1 (zero_le : (0 : M) ≤ c)
  let mi : M := 1 + (i + 1) * b
  let mj : M := 1 + (j + 1) * b
  have hu0_ge : 1 ≤ (i + 1) * (j + 1) * c := by
    calc
      (1 : M) = 1 * 1 * 1 := by ring
      _ ≤ (i + 1) * (j + 1) * c :=
        mul_le_mul (mul_le_mul (le_add_self : (1 : M) ≤ i + 1) le_add_self zero_le zero_le)
          hc1 zero_le zero_le
  obtain ⟨u₀, hu₀⟩ := exists_add_of_le hu0_ge
  have hu₀_le : u₀ ≤ (i + 1) * mj := by
    have h1 : (j + 1) * c ≤ (j + 1) * (d * c) := mul_le_mul_of_nonneg_left hdc zero_le
    have hmul : (i + 1) * (j + 1) * c ≤ (i + 1) * (1 + (j + 1) * (d * c)) := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (h1.trans le_add_self) zero_le
    exact (hu₀ ▸ le_add_self : u₀ ≤ (i + 1) * (j + 1) * c).trans
      (by simpa only [mj, hb] using hmul)
  obtain ⟨u, hu⟩ := exists_add_of_le hu₀_le
  have hv0_le : (i + 1) * (i + 1) * c ≤ (i + 1) * mi := by
    have h1 : (i + 1) * c ≤ (i + 1) * (d * c) := mul_le_mul_of_nonneg_left hdc zero_le
    simpa only [mi, hb, mul_assoc] using mul_le_mul_of_nonneg_left (h1.trans le_add_self) zero_le
  obtain ⟨v, hv⟩ := exists_add_of_le hv0_le
  refine ⟨u, v, ?_⟩
  apply add_left_cancel (a := mi + u₀ * mi + (i + 1) * (i + 1) * c * mj)
  calc
    mi + u₀ * mi + (i + 1) * (i + 1) * c * mj + u * mi
        = mi + (u₀ + u) * mi + (i + 1) * (i + 1) * c * mj := by ring
    _ = mi + ((i + 1) * mj) * mi + (i + 1) * (i + 1) * c * mj := by rw [hu]
    _ = (i + 1) * mi * mj +
          ((i + 1) * (i + d + 1) * c * (1 + (i + 1) * (d * c)) + 1) := by
          simp only [mi, mj, hb, hd]; ring
    _ = (i + 1) * mi * mj + ((1 + u₀) * mi + 1) := by
          simp only [mi, hb, hd, ← hu₀]
    _ = mi + u₀ * mi + ((i + 1) * (i + 1) * c + v) * mj + 1 := by rw [hv]; ring
    _ = mi + u₀ * mi + (i + 1) * (i + 1) * c * mj + (v * mj + 1) := by ring

private lemma paSeqCutPreFormula_zero :
    paSeqCutPreFormula.Realize Empty.elim ![(0 : M)] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [realize_paSeqCutPreFormula_iff]
  refine ⟨⟨1, zero_lt_one, fun j hj ↦ ?_⟩, ?_⟩
  · have hj0 : j = 0 := le_antisymm hj zero_le
    subst hj0; exact ⟨1, by ring⟩
  · intro D b w x _ _ _ hb0 _ _
    refine ⟨x, 1 + b, ⟨fun i hi ↦ absurd hi (not_lt_of_ge zero_le), ⟨0, by ring⟩⟩,
      add_pos_of_pos_of_nonneg zero_lt_one zero_le, fun i hi ↦ ?_, fun j hj hdiv ↦ ?_⟩
    · have hi0 : i = 0 := le_antisymm hi zero_le
      subst hi0; exact ⟨1, by ring⟩
    · obtain ⟨d, c, hd, hc⟩ := hdiv 0 le_rfl
      have hc0 : 0 < c := by
        by_contra hnc
        have hcz : c = 0 := le_antisymm (not_lt.mp hnc) zero_le
        rw [hcz, mul_zero] at hc
        exact hb0.ne' hc
      simpa only [zero_add, one_mul] using bezout_moduli_pair hj hd hc hc0

private lemma paSeqCutPreFormula_succ (k : M)
    (hk : paSeqCutPreFormula.Realize Empty.elim ![k]) :
    paSeqCutPreFormula.Realize Empty.elim ![k + 1] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [realize_paSeqCutPreFormula_iff] at hk ⊢
  obtain ⟨⟨D₀, hD₀0, hD₀⟩, hIH⟩ := hk
  refine ⟨⟨(k + 2) * D₀, mul_pos (add_pos_of_nonneg_of_pos zero_le (by norm_num)) hD₀0,
      fun j hj ↦ ?_⟩, ?_⟩
  · rcases le_or_gt j k with hjk | hjk
    · obtain ⟨c, hc⟩ := hD₀ j hjk
      exact ⟨(k + 2) * c, by rw [hc]; ring⟩
    · have hj_eq : j = k + 1 := le_antisymm hj (Order.add_one_le_iff.mpr hjk)
      subst hj_eq
      exact ⟨D₀, by rw [show k + 1 + 1 = k + 2 by ring]⟩
  · intro D b w x hD0 hD hDb hb0 hw hx
    have hD_k : ∀ j ≤ k, ∃ c : M, D = (j + 1) * c := fun j hj ↦ hD j (hj.trans le_self_add)
    have hks : k < k + 1 := lt_add_of_pos_right k zero_lt_one
    have hw_k : ∀ i < k, ∀ y : M, paMinusBetaFormula.Realize Empty.elim ![y, i, w] →
        y < 1 + (i + 1) * b := fun i hi y hy ↦ hw i (hi.trans hks) y hy
    obtain ⟨yk, hyk_rel, hyk_uniq⟩ := existsUnique_paMinusBetaFormula (M := M) k w
    have hyk_lt : yk < 1 + (k + 1) * b := hw k hks yk hyk_rel
    obtain ⟨a_k, P_k, ⟨ha_k_lt, q_k, ha_k_eq⟩, hP_k0, hP_k_div, hP_k_bez⟩ :=
      hIH D b w yk hD0 hD_k hDb hb0 hw_k hyk_lt
    let m_succ : M := 1 + (k + 1 + 1) * b
    have hdiv_succ : ∀ i ≤ k, ∃ d c : M, k + 1 = i + d ∧ b = d * c := by
      intro i hi
      obtain ⟨d0, hd0⟩ := exists_add_of_le hi
      let d : M := d0 + 1
      have hd_eq : k + 1 = i + d := by dsimp only [d]; rw [hd0, add_assoc]
      have hc0 : d0 ≤ k + 1 := (hd0 ▸ le_add_self).trans le_self_add
      obtain ⟨cD, hcD⟩ := hD d0 hc0
      obtain ⟨t, ht⟩ := hDb
      exact ⟨d, cD * t, hd_eq, by rw [ht, hcD]; ring⟩
    obtain ⟨u₀, v₀, huv⟩ := hP_k_bez (k + 1) hks hdiv_succ
    have hP_k_ge2 : 2 ≤ P_k := by
      obtain ⟨c, hc⟩ := hP_k_div 0 zero_le
      have hc0 : 0 < c := by
        by_contra hnc
        have hcz : c = 0 := le_antisymm (not_lt.mp hnc) zero_le
        rw [hcz, mul_zero] at hc
        exact hP_k0.ne' hc
      have hc1 : (1 : M) ≤ c := by simpa only [zero_add] using Order.add_one_le_iff.mpr hc0
      have hb1 : (1 : M) ≤ b := by simpa only [zero_add] using Order.add_one_le_iff.mpr hb0
      have hm0 : (2 : M) ≤ 1 + (0 + 1) * b := by
        simpa only [zero_add, one_mul, one_add_one_eq_two] using
          add_le_add (le_rfl : (1 : M) ≤ 1) hb1
      calc
        (2 : M) ≤ 1 + (0 + 1) * b := hm0
        _ = (1 + (0 + 1) * b) * 1 := (mul_one _).symm
        _ ≤ (1 + (0 + 1) * b) * c := mul_le_mul_of_nonneg_left hc1 zero_le
        _ = P_k := hc.symm
    obtain ⟨P₁, hP₁⟩ := exists_add_of_le (le_trans (one_le_two : (1 : M) ≤ 2) hP_k_ge2)
    have hP₁_pos : 1 ≤ P₁ := by
      have h2 : 1 + 1 ≤ 1 + P₁ := by simpa only [one_add_one_eq_two, ← hP₁] using hP_k_ge2
      exact le_of_add_le_add_left h2
    have hu₀_pos : 1 ≤ u₀ := by
      have hpos : 0 < u₀ * P_k := huv ▸ add_pos_of_nonneg_of_pos zero_le zero_lt_one
      have hu0_ne : u₀ ≠ 0 := fun hz ↦ by rw [hz, zero_mul] at hpos; exact hpos.false
      simpa only [zero_add] using Order.add_one_le_iff.mpr (lt_of_le_of_ne zero_le hu0_ne.symm)
    have huP₁ : 1 ≤ u₀ * P₁ := by
      simpa only [mul_one] using mul_le_mul hu₀_pos hP₁_pos zero_le zero_le
    obtain ⟨u₁, hu₁⟩ := exists_add_of_le huP₁
    let a' : M := x * u₀ * P_k + a_k * v₀ * P₁ * m_succ
    let P' : M := P_k * m_succ
    have hv_id : v₀ * m_succ * P₁ = u₁ * P_k + 1 := by
      apply add_left_cancel (a := P₁)
      calc
        P₁ + v₀ * m_succ * P₁ = (v₀ * m_succ + 1) * P₁ := by ring
        _ = (u₀ * P_k) * P₁ := by rw [← huv]
        _ = (1 + u₁) * P_k := by rw [mul_right_comm, ← hu₁]
        _ = u₁ * P_k + (1 + P₁) := by rw [← hP₁]; ring
        _ = P₁ + (u₁ * P_k + 1) := by ring
    have ha'_Pk : a' = (x * u₀ + a_k * u₁) * P_k + a_k := by
      calc
        a' = x * u₀ * P_k + a_k * (v₀ * m_succ * P₁) := by simp only [a']; ring
        _ = x * u₀ * P_k + a_k * (u₁ * P_k + 1) := by rw [hv_id]
        _ = (x * u₀ + a_k * u₁) * P_k + a_k := by ring
    refine ⟨a', P', ⟨fun i hi y hy ↦ ?_, ⟨x * v₀ + a_k * v₀ * P₁, ?_⟩⟩,
      mul_pos hP_k0 (add_pos_of_pos_of_nonneg zero_lt_one zero_le), fun i hi ↦ ?_,
      fun j hj hdiv ↦ ?_⟩
    · rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hi) with hik | hik_eq
      · obtain ⟨q_i, hq_i⟩ := ha_k_lt i hik y hy
        obtain ⟨r_i, hr_i⟩ := hP_k_div i hik.le
        exact ⟨(x * u₀ + a_k * u₁) * r_i + q_i, by rw [ha'_Pk, hr_i, hq_i]; ring⟩
      · subst hik_eq
        have hy_eq : y = yk := hyk_uniq y hy
        subst hy_eq
        obtain ⟨r_k, hr_k⟩ := hP_k_div i le_rfl
        exact ⟨(x * u₀ + a_k * u₁) * r_k + q_k, by rw [ha'_Pk, hr_k, ha_k_eq]; ring⟩
    · calc
        a' = x * (u₀ * P_k) + a_k * v₀ * P₁ * m_succ := by simp only [a']; ring
        _ = x * (v₀ * m_succ + 1) + a_k * v₀ * P₁ * m_succ := by rw [huv]
        _ = (x * v₀ + a_k * v₀ * P₁) * m_succ + x := by ring
    · rcases le_or_gt i k with hik | hik
      · obtain ⟨c, hc⟩ := hP_k_div i hik
        exact ⟨c * m_succ, by simp only [P']; rw [hc]; ring⟩
      · have hik_eq : i = k + 1 := le_antisymm hi (Order.add_one_le_iff.mpr hik)
        subst hik_eq
        exact ⟨P_k, by simp only [P', m_succ]; ring⟩
    · obtain ⟨u₁', v₁', huv₁'⟩ :=
        hP_k_bez j (hks.trans hj) fun i hi ↦ hdiv i (hi.trans le_self_add)
      obtain ⟨d, c, hd, hc⟩ := hdiv (k + 1) le_rfl
      have hc0 : 0 < c := by
        by_contra hnc
        have hcz : c = 0 := le_antisymm (not_lt.mp hnc) zero_le
        rw [hcz, mul_zero] at hc
        exact hb0.ne' hc
      obtain ⟨u₂', v₂', huv₂'⟩ := bezout_moduli_pair hj hd hc hc0
      refine ⟨u₁' * u₂', v₁' * v₂' * (1 + (j + 1) * b) + v₁' + v₂', ?_⟩
      calc
        u₁' * u₂' * P' = (u₁' * P_k) * (u₂' * m_succ) := by simp only [P', m_succ]; ring
        _ = (v₁' * (1 + (j + 1) * b) + 1) * (v₂' * (1 + (j + 1) * b) + 1) := by
              rw [huv₁', huv₂']
        _ = (v₁' * v₂' * (1 + (j + 1) * b) + v₁' + v₂') * (1 + (j + 1) * b) + 1 := by ring

end BezoutAndInductiveStep

/-! ### 3. Sequentiality of `paMinusTheory` -/

private lemma exists_paSeqCutFormula :
    ∃ J : Language.arithmetic.BoundedFormula Empty 1,
      (SyntacticInterpretation.id Language.arithmetic).IsDefinableCut paMinusTheory J ∧
      paMinusTheory ⊨ᵇ ∀' (J ⟹ paSeqCutPreFormula) := by
  let I₀ := SyntacticInterpretation.id Language.arithmetic
  have hI₀ : paMinusTheory.InterpretsVia paMinusTheory I₀ :=
    Theory.InterpretsVia.id paMinusTheory
  have hext : I₀.IsExtensional paMinusTheory paSeqCutPreFormula := by
    rw [SyntacticInterpretation.isExtensional_iff, Theory.models_sentence_iff]
    intro M
    rw [SyntacticInterpretation.realize_extensionalitySentence_iff]
    intro x y hx hy heq
    rw [(SyntacticInterpretation.interprets_id M).eqFormula_iff hx hy] at heq
    rw [show x = y from heq]
  have h0 : paMinusTheory ⊨ᵇ I₀.atNumeral paSeqCutPreFormula 0 := by
    rw [Theory.models_sentence_iff]
    intro M
    let _ := commSemiringOfPaMinus M
    let _ := linearOrderOfPaMinus M
    let _ := compatibleArithmeticOfPaMinus M
    rw [I₀.realize_atNumeral_iff (SyntacticInterpretation.interprets_id M) paSeqCutPreFormula 0]
    refine ⟨0, by simp [I₀], ?_, paSeqCutPreFormula_zero (M := M)⟩
    simp [evalNumeral_eq_natCast]
  have hsucc : paMinusTheory ⊨ᵇ I₀.cutClosedSuccSentence paSeqCutPreFormula := by
    rw [Theory.models_sentence_iff]
    intro M
    let _ := commSemiringOfPaMinus M
    let _ := linearOrderOfPaMinus M
    let _ := compatibleArithmeticOfPaMinus M
    rw [SyntacticInterpretation.realize_cutClosedSuccSentence_iff
      (SyntacticInterpretation.interprets_id M) paSeqCutPreFormula]
    intro x y _ _ hx hxy
    have hy : y = x + 1 := by simpa [funMap_add, funMap_one] using hxy
    exact hy ▸ paSeqCutPreFormula_succ x hx
  exact SyntacticInterpretation.exists_isDefinableCut_of_inductive hI₀ hext h0 hsucc

/-- Definable cut of `Language.arithmetic` obtained by Solovay cut shortening of the inductive
Chinese Remainder property `paSeqCutPreFormula`. -/
noncomputable def paSeqCutFormula : Language.arithmetic.BoundedFormula Empty 1 :=
  Classical.choose exists_paSeqCutFormula

private lemma paSeqCutFormula_spec :
    (SyntacticInterpretation.id Language.arithmetic).IsDefinableCut paMinusTheory paSeqCutFormula ∧
      paMinusTheory ⊨ᵇ ∀' (paSeqCutFormula ⟹ paSeqCutPreFormula) :=
  Classical.choose_spec exists_paSeqCutFormula

/-- `paSeqCutFormula` is a `paMinusTheory`-provable definable cut of
`SyntacticInterpretation.id`. -/
@[simp]
theorem isDefinableCut_paSeqCutFormula :
    (SyntacticInterpretation.id Language.arithmetic).IsDefinableCut
      paMinusTheory paSeqCutFormula :=
  paSeqCutFormula_spec.1

/-- Restricted arithmetic interpretation
`(SyntacticInterpretation.id _).restrictCut paSeqCutFormula` witnessing sequentiality of
`paMinusTheory`. -/
@[expose] noncomputable def paSeqInterp :
    Language.arithmetic.SyntacticInterpretation Language.arithmetic :=
  (SyntacticInterpretation.id Language.arithmetic).restrictCut paSeqCutFormula

/-- Definitional equation unfolding `paSeqInterp`. -/
theorem paSeqInterp_def :
    paSeqInterp = (SyntacticInterpretation.id Language.arithmetic).restrictCut paSeqCutFormula :=
  rfl

private lemma paSeqCut_models_robinsonQ_and_valid (M : Type) [Language.arithmetic.Structure M]
    [M ⊨ paMinusTheory] :
    ∃ (instS : Language.arithmetic.Structure {x : M // paSeqCutFormula.Realize Empty.elim ![x]})
      (πS : M → {x : M // paSeqCutFormula.Realize Empty.elim ![x]}),
      @SyntacticInterpretation.Interprets _ _ paSeqInterp M _ _ instS πS ∧
      @Theory.Model Language.arithmetic {x : M // paSeqCutFormula.Realize Empty.elim ![x]}
        instS robinsonQ ∧
      (∀ x : M, paSeqCutFormula.Realize Empty.elim ![x] → (πS x).val = x) ∧
      (∀ a b : {x : M // paSeqCutFormula.Realize Empty.elim ![x]},
        @Structure.RelMap Language.arithmetic _ instS 2 leSymb ![a, b] ↔
          Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![a.val, b.val]) := by
  classical
  let _ := commSemiringOfPaMinus M
  let _ := linearOrderOfPaMinus M
  let _ := compatibleArithmeticOfPaMinus M
  have _ := isStrictOrderedRingOfPaMinus M
  have _ := canonicallyOrderedAddOfPaMinus M
  have _ := succAddOrderOfPaMinus M
  let I₀ := SyntacticInterpretation.id Language.arithmetic
  have hId := SyntacticInterpretation.interprets_id (L := Language.arithmetic) M
  have hCut := isDefinableCut_paSeqCutFormula
  have h0_mem : paSeqCutFormula.Realize Empty.elim ![(0 : M)] := by
    obtain ⟨z0, _, hz0, hJz0⟩ :=
      (I₀.realize_atNumeral_iff hId paSeqCutFormula 0).mp (hCut.2.2.1.realize_sentence M)
    have h0eq : z0 = 0 := by simpa [evalNumeral_eq_natCast] using hz0
    exact h0eq ▸ hJz0
  have hsucc_mem : ∀ x : M, paSeqCutFormula.Realize Empty.elim ![x] →
      paSeqCutFormula.Realize Empty.elim ![x + 1] := fun x hx ↦
    (SyntacticInterpretation.realize_cutClosedSuccSentence_iff hId paSeqCutFormula).mp
      (hCut.2.2.2.1.realize_sentence M) x (x + 1) (by simp) (by simp) hx
      (by simp [funMap_add, funMap_one])
  have h1_mem : paSeqCutFormula.Realize Empty.elim ![(1 : M)] := by
    simpa only [zero_add] using hsucc_mem 0 h0_mem
  have hadd_mem : ∀ x y : M, paSeqCutFormula.Realize Empty.elim ![x] →
      paSeqCutFormula.Realize Empty.elim ![y] →
      paSeqCutFormula.Realize Empty.elim ![x + y] := fun x y hx hy ↦
    (SyntacticInterpretation.realize_cutClosedAddSentence_iff hId paSeqCutFormula).mp
      (hCut.2.2.2.2.1.realize_sentence M) x y (x + y) (by simp) (by simp) (by simp) hx hy
      (by simp [funMap_add])
  have hmul_mem : ∀ x y : M, paSeqCutFormula.Realize Empty.elim ![x] →
      paSeqCutFormula.Realize Empty.elim ![y] →
      paSeqCutFormula.Realize Empty.elim ![x * y] := fun x y hx hy ↦
    (SyntacticInterpretation.realize_cutClosedMulSentence_iff hId paSeqCutFormula).mp
      (hCut.2.2.2.2.2.1.realize_sentence M) x y (x * y) (by simp) (by simp) (by simp) hx hy
      (by simp [funMap_mul])
  have hdown_mem : ∀ x y : M, paSeqCutFormula.Realize Empty.elim ![x] → y ≤ x →
      paSeqCutFormula.Realize Empty.elim ![y] := fun x y hx hle ↦
    (SyntacticInterpretation.realize_cutDownwardClosedSentence_iff hId paSeqCutFormula).mp
      (hCut.2.2.2.2.2.2.realize_sentence M) x y (by simp) (by simp) hx ((relMap_le ![y, x]).mpr hle)
  let S := {x : M // paSeqCutFormula.Realize Empty.elim ![x]}
  have _ : Nonempty S := ⟨⟨0, h0_mem⟩⟩
  let instS : Language.arithmetic.Structure S :=
    { funMap := fun {m} f xs ↦ match m, f with
        | 0, Sum.inl .zero => ⟨0, h0_mem⟩
        | 0, Sum.inl .one => ⟨1, h1_mem⟩
        | 2, Sum.inl .add => ⟨(xs 0).val + (xs 1).val, hadd_mem _ _ (xs 0).property (xs 1).property⟩
        | 2, Sum.inl .mul => ⟨(xs 0).val * (xs 1).val, hmul_mem _ _ (xs 0).property (xs 1).property⟩
        | _, Sum.inr f => f.elim
      RelMap := fun {m} R xs ↦ match m, R with
        | _, Sum.inl r => r.elim
        | 2, Sum.inr .le => (xs 0).val ≤ (xs 1).val }
  let πS : M → S := fun x ↦
    if hx : paSeqCutFormula.Realize Empty.elim ![x] then ⟨x, hx⟩ else ⟨0, h0_mem⟩
  have hπS : ∀ x : M, paSeqCutFormula.Realize Empty.elim ![x] → (πS x).val = x := fun x hx ↦ by
    simp [πS, hx]
  have hdom : ∀ x : M, x ∈ paSeqInterp.domSet M ↔ paSeqCutFormula.Realize Empty.elim ![x] := by
    intro x; rw [paSeqInterp_def, SyntacticInterpretation.mem_domSet_restrictCut_iff]
    exact and_iff_right (by simp)
  have hInt : @SyntacticInterpretation.Interprets _ _ paSeqInterp M _ S instS πS := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨x, hx⟩; exact ⟨x, (hdom x).mpr hx, Subtype.ext (hπS x hx)⟩
    · intro a₁ a₂ ha₁ ha₂
      rw [paSeqInterp_def, SyntacticInterpretation.restrictCut_eqFormula,
        hId.eqFormula_iff (by simp) (by simp), Subtype.ext_iff,
        hπS a₁ ((hdom a₁).mp ha₁), hπS a₂ ((hdom a₂).mp ha₂)]
      rfl
    · intro m f zs y hzs hy
      rw [paSeqInterp_def, SyntacticInterpretation.restrictCut_funFormula,
        hId.funFormula_iff f zs y (fun _ ↦ by simp) (by simp), Subtype.ext_iff,
        hπS y ((hdom y).mp hy)]
      rcases f with f | f
      · cases f with
        | zero => rw [Subsingleton.elim (id ∘ zs) ![] ]; rfl
        | one => rw [Subsingleton.elim (id ∘ zs) ![] ]; rfl
        | add =>
          have hp : id ∘ zs = ![zs 0, zs 1] := by ext i; fin_cases i <;> rfl
          change Structure.funMap (M := M) addFunc (id ∘ zs) = y ↔
            (πS (zs 0)).val + (πS (zs 1)).val = y
          rw [hp, funMap_add, Matrix.cons_val_zero, Matrix.cons_val_one,
            hπS (zs 0) ((hdom _).mp (hzs 0)), hπS (zs 1) ((hdom _).mp (hzs 1))]; rfl
        | mul =>
          have hp : id ∘ zs = ![zs 0, zs 1] := by ext i; fin_cases i <;> rfl
          change Structure.funMap (M := M) mulFunc (id ∘ zs) = y ↔
            (πS (zs 0)).val * (πS (zs 1)).val = y
          rw [hp, funMap_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
            hπS (zs 0) ((hdom _).mp (hzs 0)), hπS (zs 1) ((hdom _).mp (hzs 1))]; rfl
      · exact f.elim
    · intro m R zs hzs
      rw [paSeqInterp_def, SyntacticInterpretation.restrictCut_relFormula,
        hId.relFormula_iff R zs (fun _ ↦ by simp)]
      rcases R with R | R
      · exact R.elim
      · cases R
        have hp : id ∘ zs = ![zs 0, zs 1] := by ext i; fin_cases i <;> rfl
        change Structure.RelMap (leSymb : Language.arithmetic.Relations 2) (id ∘ zs) ↔
          (πS (zs 0)).val ≤ (πS (zs 1)).val
        rw [hp, relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one,
          hπS (zs 0) ((hdom _).mp (hzs 0)), hπS (zs 1) ((hdom _).mp (hzs 1))]; rfl
  refine ⟨instS, πS, hInt, ?_, hπS, fun _ _ ↦ Iff.rfl⟩
  let _ : Language.arithmetic.Structure S := instS
  let _ : Zero S := zeroOfStructure S
  let _ : One S := oneOfStructure S
  let _ : Add S := addOfStructure S
  let _ : Mul S := mulOfStructure S
  let _ : LE S := leOfStructure S
  let _ : CompatibleArithmetic S := compatibleArithmeticOfStructure S
  have h0S : (0 : S) = ⟨0, h0_mem⟩ := rfl
  have h1S : (1 : S) = ⟨1, h1_mem⟩ := rfl
  have haddS : ∀ a b : S, a + b = ⟨a.val + b.val, hadd_mem _ _ a.property b.property⟩ :=
      fun _ _ ↦ rfl
  have hmulS : ∀ a b : S, a * b = ⟨a.val * b.val, hmul_mem _ _ a.property b.property⟩ :=
      fun _ _ ↦ rfl
  have hleS : ∀ a b : S, (a ≤ b) ↔ a.val ≤ b.val := fun _ _ ↦ Iff.rfl
  rw [robinsonQ_def, Theory.model_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    Sentence.Realize, Formula.Realize, Subsingleton.elim (default : Empty → S) Empty.elim,
    BoundedFormula.realize_all, BoundedFormula.realize_not, BoundedFormula.realize_imp,
    BoundedFormula.realize_sup, BoundedFormula.realize_ex, BoundedFormula.realize_iff,
    BoundedFormula.realize_bdEqual, Term.realize_le, realize_add, realize_mul, realize_zero,
    realize_one, fin_snoc_0, fin_snoc_1, fin_snoc_2, realize_bvar_M, Matrix.cons_val_zero,
    Matrix.cons_val_one, h0S, h1S, haddS, hmulS, hleS, Subtype.ext_iff]
  refine ⟨fun x ↦ (add_pos_of_nonneg_of_pos zero_le zero_lt_one).ne',
    fun _ _ h ↦ add_right_cancel h, fun ⟨x, hx⟩ ↦ ?_, fun _ ↦ add_zero _,
    fun _ _ ↦ (add_assoc _ _ _).symm, fun _ ↦ mul_zero _, fun _ _ ↦ by rw [mul_add, mul_one],
    fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨fun hxy ↦ ?_, fun ⟨⟨z, _⟩, hz⟩ ↦ ?_⟩⟩
  · rcases eq_or_ne x 0 with rfl | hne
    · exact Or.inl rfl
    · have h1x : (1 : M) ≤ x := by
        simpa only [zero_add] using Order.add_one_le_iff.mpr (lt_of_le_of_ne zero_le hne.symm)
      obtain ⟨y, hy⟩ := exists_add_of_le h1x
      exact Or.inr ⟨⟨y, hdown_mem x y hx (hy ▸ le_add_self)⟩, hy.trans (add_comm 1 y)⟩
  · obtain ⟨z, hz⟩ := exists_add_of_le hxy
    have hzy : z ≤ y := by dsimp only at hz; exact hz ▸ le_add_self
    exact ⟨⟨z, hdown_mem y z hy hzy⟩, by dsimp only at hz; exact (hz.trans (add_comm x z)).symm⟩
  · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hz
    exact le_iff_exists_add.mpr ⟨z, hz.symm.trans (add_comm z x)⟩

/-- `paMinusTheory` interprets `robinsonQ` via `paSeqInterp` and extends every sequence via
`paMinusBetaFormula`. -/
theorem paMinusTheory_isSequentialVia :
    paMinusTheory.IsSequentialVia paSeqInterp paMinusBetaFormula := by
  refine ⟨⟨fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦ ?_,
      fun σ hσ ↦ Theory.models_sentence_iff.2 fun M ↦ ?_⟩,
      Theory.models_sentence_iff.2 fun M ↦ ?_⟩
  · let _ := commSemiringOfPaMinus M
    obtain ⟨instS, πS, hInt, _, _, _⟩ := paSeqCut_models_robinsonQ_and_valid M
    let _ : Language.arithmetic.Structure {x : M // paSeqCutFormula.Realize Empty.elim ![x]} :=
      instS
    have _ : Nonempty {x : M // paSeqCutFormula.Realize Empty.elim ![x]} := ⟨πS 0⟩
    exact ((paSeqInterp.models_validityTheory_iff M).mpr hInt.validIn).realize_of_mem σ hσ
  · obtain ⟨instS, πS, hInt, hQS, _, _⟩ := paSeqCut_models_robinsonQ_and_valid M
    exact (paSeqInterp.realize_translateSentence_iff hInt σ).mpr
      (@Theory.realize_sentence_of_mem _ _ instS robinsonQ hQS σ hσ)
  · let _ := commSemiringOfPaMinus M
    let _ := linearOrderOfPaMinus M
    let _ := compatibleArithmeticOfPaMinus M
    have _ := isStrictOrderedRingOfPaMinus M
    have _ := canonicallyOrderedAddOfPaMinus M
    have _ := succAddOrderOfPaMinus M
    obtain ⟨instS, πS, hInt, _, hπS, hleS⟩ := paSeqCut_models_robinsonQ_and_valid M
    let _ : Language.arithmetic.Structure {x : M // paSeqCutFormula.Realize Empty.elim ![x]} :=
      instS
    rw [realize_pudlakSeqExtensionSentence_iff hInt]
    intro w x k
    have hPre : ∀ u : M, paSeqCutFormula.Realize Empty.elim ![u] →
        paSeqCutPreFormula.Realize Empty.elim ![u] := by
      have hm := paSeqCutFormula_spec.2.realize_sentence M
      simp only [Sentence.Realize, Formula.Realize,
        Subsingleton.elim (default : Empty → M) Empty.elim, BoundedFormula.realize_all,
        BoundedFormula.realize_imp, fin_snoc_0] at hm
      exact hm
    by_cases hk : k ∈ paSeqInterp.domSet M
    · have hkCut : paSeqCutFormula.Realize Empty.elim ![k] := by
        rw [paSeqInterp_def, SyntacticInterpretation.mem_domSet_restrictCut_iff] at hk
        exact hk.2
      obtain ⟨⟨D, hD0, hD⟩, hCRT⟩ := (realize_paSeqCutPreFormula_iff k).mp (hPre k hkCut)
      let b : M := D * (w + x + 1)
      have hb0 : 0 < b :=
        mul_pos hD0 (add_pos_of_nonneg_of_pos (add_nonneg zero_le zero_le) zero_lt_one)
      have hwb : w + x + 1 ≤ b := by
        have hD1 : (1 : M) ≤ D := by simpa only [zero_add] using Order.add_one_le_iff.mpr hD0
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hD1 zero_le
      have hxb : x < 1 + (k + 1) * b := by
        have h1 : x < w + x + 1 :=
          (le_add_self : x ≤ w + x).trans_lt (lt_add_of_pos_right _ zero_lt_one)
        have h2 : b ≤ (k + 1) * b := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (le_add_self : (1 : M) ≤ k + 1) zero_le
        exact (h1.trans_le hwb).trans_le (h2.trans le_add_self)
      have hyb : ∀ i < k, ∀ y : M, paMinusBetaFormula.Realize Empty.elim ![y, i, w] →
          y < 1 + (i + 1) * b := fun i _ y hy ↦ by
        have hyw : y ≤ w := paMinusBetaFormula_le hy
        have hw1 : w < w + x + 1 :=
          (le_self_add : w ≤ w + x).trans_lt (lt_add_of_pos_right _ zero_lt_one)
        have hb2 : b ≤ (i + 1) * b := by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (le_add_self : (1 : M) ≤ i + 1) zero_le
        exact (hyw.trans_lt hw1).trans_le ((hwb.trans hb2).trans le_add_self)
      obtain ⟨a, P, ⟨ha_lt, q_k, ha_k⟩, _⟩ := hCRT D b w x hD0 hD ⟨w + x + 1, rfl⟩ hb0 hyb hxb
      let w' : M := (a + b) * (a + b) + a
      refine ⟨w', fun i y hk' hi' hle ↦ ?_⟩
      have hiCut : paSeqCutFormula.Realize Empty.elim ![i] := by
        rw [paSeqInterp_def, SyntacticInterpretation.mem_domSet_restrictCut_iff] at hi'
        exact hi'.2
      have hπ_i : (πS i).val = i := hπS i hiCut
      have hπ_k : (πS k).val = k := hπS k hkCut
      have hle' : i ≤ k := by
        rw [hleS, relMap_le] at hle
        simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, hπ_i, hπ_k] using hle
      have hlt_iff : (Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![πS i, πS k] ∧
          ¬ Structure.RelMap (leSymb : Language.arithmetic.Relations 2) ![πS k, πS i]) ↔
          i < k := by
        simp only [hleS, relMap_le, Matrix.cons_val_zero, Matrix.cons_val_one, hπ_i, hπ_k,
          ← lt_iff_le_not_ge]
      have heq_iff : πS i = πS k ↔ i = k := by rw [Subtype.ext_iff, hπ_i, hπ_k]
      rw [hlt_iff, heq_iff]
      rcases lt_or_eq_of_le hle' with hik | rfl
      · obtain ⟨yi, hyi_rel, hyi_uniq⟩ := existsUnique_paMinusBetaFormula (M := M) i w
        obtain ⟨qi, hqi⟩ := ha_lt i hik yi hyi_rel
        rw [realize_paMinusBetaFormula_polyPair (hyb i hik yi hyi_rel) hqi y]
        simp only [hik, true_and, ne_of_lt hik, false_and, or_false]
        exact ⟨fun h ↦ h ▸ hyi_rel, fun hy ↦ hyi_uniq y hy⟩
      · rw [realize_paMinusBetaFormula_polyPair hxb ha_k y]
        simp only [lt_irrefl, false_and, true_and, false_or]
    · refine ⟨0, fun i y hk' _ _ ↦ False.elim (hk hk')⟩

/-- **Jeřábek's Theorem**: `paMinusTheory` ($\mathsf{PA}^-$) is sequential. -/
theorem paMinusTheory_isSequential : paMinusTheory.IsSequential :=
  ⟨paSeqInterp, paMinusBetaFormula, paMinusTheory_isSequentialVia⟩

/-! ### 4. `[Nontrivial]` Positive and Negative Witnesses -/

/-- `[Nontrivial]` positive and negative witnesses for `paMinusTheory_isSequential`:
both `ℕ` and Kaye's nonstandard polynomial semiring `NonnegIntPoly` are nontrivial models of
`paMinusTheory` (satisfying `paSeqCutFormula` at `0` and `1`), while `Fin 2` in `Language.empty`
fails sequentiality. -/
theorem paMinusTheory_sequential_witnesses :
    (Nontrivial ℕ ∧ ℕ ⊨ paMinusTheory ∧ paMinusTheory.IsSequential ∧
      paSeqCutFormula.Realize Empty.elim ![(0 : ℕ)] ∧
      paSeqCutFormula.Realize Empty.elim ![(1 : ℕ)]) ∧
    (Nontrivial NonnegIntPoly ∧ NonnegIntPoly ⊨ paMinusTheory ∧
      paSeqCutFormula.Realize Empty.elim ![(0 : NonnegIntPoly)] ∧
      paSeqCutFormula.Realize Empty.elim ![(1 : NonnegIntPoly)]) ∧
    (Nontrivial (Fin 2) ∧ ¬ (@Language.completeTheory
      Language.empty (Fin 2) Language.emptyStructure).IsSequential) := by
  have hmem : ∀ (M : Type) [AddMonoidWithOne M] [Mul M] [LE M] [CompatibleArithmetic M]
      [M ⊨ paMinusTheory],
      paSeqCutFormula.Realize Empty.elim ![(0 : M)] ∧
      paSeqCutFormula.Realize Empty.elim ![(1 : M)] := by
    intro M _ _ _ _ _
    let I₀ := SyntacticInterpretation.id Language.arithmetic
    have hId := SyntacticInterpretation.interprets_id (L := Language.arithmetic) M
    have hCut := isDefinableCut_paSeqCutFormula
    obtain ⟨z0, _, hz0, hJz0⟩ :=
      (I₀.realize_atNumeral_iff hId paSeqCutFormula 0).mp (hCut.2.2.1.realize_sentence M)
    have hz0' : z0 = 0 := by simpa [evalNumeral_eq_natCast] using hz0
    have h0 : paSeqCutFormula.Realize Empty.elim ![(0 : M)] := hz0' ▸ hJz0
    have h1 : paSeqCutFormula.Realize Empty.elim ![(1 : M)] :=
      (SyntacticInterpretation.realize_cutClosedSuccSentence_iff hId paSeqCutFormula).mp
        (hCut.2.2.2.1.realize_sentence M) 0 1 (by simp) (by simp) h0 (by simp)
    exact ⟨h0, h1⟩
  have hNat := hmem ℕ
  have hPoly := hmem NonnegIntPoly
  exact ⟨⟨inferInstance, inferInstance, paMinusTheory_isSequential, hNat.1, hNat.2⟩,
    ⟨inferInstance, inferInstance, hPoly.1, hPoly.2⟩,
    ⟨inferInstance, not_isSequential_completeTheory_fin_two⟩⟩

end FirstOrder.Arithmetic

end
