module

public import PaperLib.ModelTheory.Arithmetic.AxiomCoding
public import PaperLib.ModelTheory.Arithmetic.SubstCoding

import PaperLib.Computability.Primrec.Arithmetic
import PaperLib.ModelTheory.Arithmetic.SyntaxDecoding

/-!
# Arithmetized Provability, Exactness over `ℕ`, and HBL Conditions 1 & 2

This module constructs the arithmetized Hilbert proof predicate `prfFormula` and provability
predicate `provFormula` for any arithmetically presented first-order theory
`ArithTheoryPresentation` over `Language.arithmetic`. It proves exact correspondence with
`HilbertProves` and `⊨ᵇ` over `ℕ`, the Hilbert–Bernays–Löb (HBL) derivability conditions 1
and 2, and monotonicity of provability and consistency in `peanoTheory`.

## Main declarations

- `FirstOrder.Arithmetic.ArithTheoryPresentation`, `FirstOrder.Arithmetic.peanoPresentation`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.addSentence`: arithmetically $\Sigma_1$-presented
  theories over `Language.arithmetic`.
- `FirstOrder.Arithmetic.ArithTheoryPresentation.prfFormula`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.provFormula`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.conSentence`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.conAddSentence`: $\Sigma_1$ proof and
  provability formulas and $\Pi_1$ consistency sentences.
- `FirstOrder.Arithmetic.ArithTheoryPresentation.realize_provFormula_iff`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.realize_conSentence_iff`: exact equivalence with
  `HilbertProves` and `IsSyntacticallyConsistent` over `ℕ`.
- `FirstOrder.Arithmetic.ArithTheoryPresentation.models_provFormula_of_models` (HBL 1),
  `FirstOrder.Arithmetic.ArithTheoryPresentation.models_provFormula_mp` (HBL 2),
  `FirstOrder.Arithmetic.ArithTheoryPresentation.models_provFormula_mono`,
  `FirstOrder.Arithmetic.ArithTheoryPresentation.models_conSentence_mono`: HBL 1, HBL 2, and
  monotonicity.
-/

@[expose] public section

namespace FirstOrder.Arithmetic

open Language Structure BoundedFormula
open PaperLib.FirstOrder.Language (IsLogicalAxiom)
open PaperLib.FirstOrder.Language.BoundedFormula
  (weakenLast weakenLast_def substLast substLast_def)
open PaperLib.FirstOrder.Language.Theory
  (HilbertProves HilbertProofStep HilbertProofSeq IsSyntacticallyConsistent
    hilbertProves_iff_exists_proofSeq hilbertProves_iff_models isSyntacticallyConsistent_iff
    isSyntacticallyConsistent_iff_isSatisfiable)

/-! ### 1. Arithmetically Presented Theories and Proof Formulas -/

/-- An arithmetically presented theory `T` over `Language.arithmetic`, specified by an
`IsOrderSigma1` unary formula `axiomFormula` defining the Gödel codes of sentences in `theory`
over `ℕ`. -/
structure ArithTheoryPresentation where
  /-- The underlying `Language.arithmetic.Theory`. -/
  theory : Language.arithmetic.Theory
  /-- An `IsOrderSigma1` unary formula defining `{encodeSentence σ | σ ∈ theory}` over `ℕ`. -/
  axiomFormula : Language.arithmetic.BoundedFormula Empty 1
  /-- Proof that `axiomFormula` is `IsOrderSigma1`. -/
  isOrderSigma1_axiomFormula : axiomFormula.IsOrderSigma1
  /-- Over `ℕ`, `axiomFormula` holds at `c` iff `c` encodes a sentence in `theory`. -/
  realize_axiomFormula_iff :
    ∀ c : ℕ, axiomFormula.Realize Empty.elim ![c] ↔ ∃ σ ∈ theory, encodeSentence σ = c

/-- Canonical presentation of `peanoTheory` via `peanoAxiomFormula`. -/
noncomputable def peanoPresentation : ArithTheoryPresentation where
  theory := peanoTheory
  axiomFormula := peanoAxiomFormula
  isOrderSigma1_axiomFormula := isOrderSigma1_peanoAxiomFormula
  realize_axiomFormula_iff := fun c ↦ by
    rw [realize_peanoAxiomFormula_iff, isPeanoAxiomCode_def]

/-- Definitional equation unfolding `peanoPresentation`. -/
theorem peanoPresentation_def :
    peanoPresentation =
      { theory := peanoTheory
        axiomFormula := peanoAxiomFormula
        isOrderSigma1_axiomFormula := isOrderSigma1_peanoAxiomFormula
        realize_axiomFormula_iff := fun c ↦ by
          rw [realize_peanoAxiomFormula_iff, isPeanoAxiomCode_def] } := rfl

namespace ArithTheoryPresentation

/-- Adding a single sentence `σ` to an arithmetical theory presentation `P`. -/
def addSentence (P : ArithTheoryPresentation) (σ : Language.arithmetic.Sentence) :
    ArithTheoryPresentation where
  theory := insert σ P.theory
  axiomFormula := P.axiomFormula ⊔ (&0 =' (encodeSentence σ : Language.arithmetic.Term _))
  isOrderSigma1_axiomFormula :=
    P.isOrderSigma1_axiomFormula.sup (BoundedFormula.IsAtomic.equal _ _).isOrderDelta0.isOrderSigma1
  realize_axiomFormula_iff := fun c ↦ by
    simp only [BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_natCast,
      P.realize_axiomFormula_iff, Set.mem_insert_iff]
    constructor
    · rintro (⟨τ, hτ, rfl⟩ | rfl)
      · exact ⟨τ, Or.inr hτ, rfl⟩
      · exact ⟨σ, Or.inl rfl, rfl⟩
    · rintro ⟨τ, rfl | hτ, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl ⟨τ, hτ, rfl⟩

/-- Definitional equation unfolding `addSentence`. -/
theorem addSentence_def (P : ArithTheoryPresentation) (σ : Language.arithmetic.Sentence) :
    P.addSentence σ =
      { theory := insert σ P.theory
        axiomFormula := P.axiomFormula ⊔ (&0 =' (encodeSentence σ : Language.arithmetic.Term _))
        isOrderSigma1_axiomFormula := P.isOrderSigma1_axiomFormula.sup
          (BoundedFormula.IsAtomic.equal _ _).isOrderDelta0.isOrderSigma1
        realize_axiomFormula_iff := (P.addSentence σ).realize_axiomFormula_iff } := rfl

private lemma realize_axiomFormula_addSentence {P : ArithTheoryPresentation}
    {σ : Language.arithmetic.Sentence} {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (c : M) :
    (P.addSentence σ).axiomFormula.Realize Empty.elim ![c] ↔
      P.axiomFormula.Realize Empty.elim ![c] ∨ c = (encodeSentence σ : M) := by
  simp [addSentence]

/-- Parameterized single-sentence extension at an arbitrary code variable `&0`:
`P.addCodeAxiomFormula` has 2 bound variables (`&0` = added axiom code, `&1` = tested code) and
asserts `P.axiomFormula(&1) ∨ &1 = &0`. -/
def addCodeAxiomFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  P.axiomFormula.substBound ![&1] ⊔ (&1 =' &0)

/-- `addCodeAxiomFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_addCodeAxiomFormula (P : ArithTheoryPresentation) :
    P.addCodeAxiomFormula.IsOrderSigma1 :=
  (P.isOrderSigma1_axiomFormula.substBound _).sup
    (BoundedFormula.IsAtomic.equal _ _).isOrderDelta0.isOrderSigma1

/-! Step formulas in variables `(c, i, k, f)` (`Fin 4`: `&0 = c`, `&1 = i`, `&2 = k`, `&3 = f`). -/

private lemma isOrderSigma1_bdExLt {n : ℕ} {t : Language.arithmetic.Term (Empty ⊕ Fin n)}
    {φ : Language.arithmetic.BoundedFormula Empty (n + 1)} (hφ : φ.IsOrderSigma1) :
    (bdExLt t φ).IsOrderSigma1 := by
  rw [bdExLt_def]
  exact (((BoundedFormula.IsAtomic.rel _ _).isOrderDelta0.inf
    (BoundedFormula.IsAtomic.rel _ _).isOrderDelta0.not).isOrderSigma1.inf hφ).ex

/-- Arithmetized modus ponens step formula in variables `(c, i, k, f)`. -/
noncomputable def prfMPStepFormula : Language.arithmetic.BoundedFormula Empty 4 :=
  bdExLt (&1) (bdExLt (&1) (∃' ∃' ∃' ∃'
    (pairFormula.substBound ![&2, &9, &6] ⊓ pairFormula.substBound ![&2, &8, &7] ⊓
     betaFormula.substBound ![&0, &4, &6] ⊓ betaFormula.substBound ![&0, &5, &7] ⊓
     impCodeFormula.substBound ![&8, &3, &9])))

/-- `prfMPStepFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_prfMPStepFormula : prfMPStepFormula.IsOrderSigma1 :=
  isOrderSigma1_bdExLt (isOrderSigma1_bdExLt ((((
    ((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_pairFormula.substBound _).isOrderSigma1).inf
    (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).inf
    (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).inf
    (isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1).ex.ex.ex.ex))

/-- Arithmetized universal generalization step formula in variables `(c, i, k, f)`. -/
noncomputable def prfGenStepFormula : Language.arithmetic.BoundedFormula Empty 4 :=
  bdExLt (&1) (∃' ∃'
    (pairFormula.substBound ![&2 + 1, &5, &6] ⊓ betaFormula.substBound ![&0, &4, &6] ⊓
     pairFormula.substBound ![1 + 1 + 1 + 1, &5, &3]))

/-- `prfGenStepFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_prfGenStepFormula : prfGenStepFormula.IsOrderSigma1 :=
  isOrderSigma1_bdExLt ((((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
    (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).inf
    (isOrderDelta0_pairFormula.substBound _).isOrderSigma1).ex.ex)

/-- Explicit $\Sigma_1$ formula (`&0 = k, &1 = c`) recognizing core propositional and quantifier
logical-axiom patterns (`propK`, `propS`, `allDist`, `allVac`, numeral `allInst`), directly
constructible inside any compatible `M ⊨ peanoTheory`. -/
noncomputable def prfCoreLogicFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  -- propK: c = impCode a (impCode b a)
  (∃' ∃' ∃'
    (impCodeFormula.substBound ![&3, &2, &4] ⊓ impCodeFormula.substBound ![&2, &4, &1])) ⊔
  -- propS: c = impCode (impCode a (impCode b d)) (impCode (impCode a b) (impCode a d))
  (∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃'
    (impCodeFormula.substBound ![&3, &4, &5] ⊓ impCodeFormula.substBound ![&2, &5, &6] ⊓
     impCodeFormula.substBound ![&2, &3, &7] ⊓ impCodeFormula.substBound ![&2, &4, &8] ⊓
     impCodeFormula.substBound ![&7, &8, &9] ⊓ impCodeFormula.substBound ![&6, &9, &1])) ⊔
  -- allDist: c = impCode (allCode (impCode a b)) (impCode (allCode a) (allCode b))
  (∃' ∃' ∃' ∃' ∃' ∃' ∃'
    (impCodeFormula.substBound ![&2, &3, &4] ⊓
     pairFormula.substBound ![1 + 1 + 1 + 1, &4, &5] ⊓
     pairFormula.substBound ![1 + 1 + 1 + 1, &2, &6] ⊓
     pairFormula.substBound ![1 + 1 + 1 + 1, &3, &7] ⊓
     impCodeFormula.substBound ![&6, &7, &8] ⊓
     impCodeFormula.substBound ![&5, &8, &1])) ⊔
  -- allVac: c = impCode a (allCode (shiftFormulaCode k a))
  (∃' ∃' ∃'
    (shiftFormulaCodeFormula.substBound ![&0, &2, &3] ⊓
     pairFormula.substBound ![1 + 1 + 1 + 1, &3, &4] ⊓
     impCodeFormula.substBound ![&2, &4, &1])) ⊔
  -- numeral allInst: c = impCode (allCode a) (substVarFormulaCode k (encodeNumeral n) a)
  (∃' ∃' ∃' ∃'
    (pairFormula.substBound ![1 + 1 + 1 + 1, &2, &4] ⊓
     substNumVarFormula.substBound ![&0, &3, &2, &5] ⊓
     impCodeFormula.substBound ![&4, &5, &1])) ⊔
  -- term allInst: c = impCode (allCode a) (substVarFormulaCode k s a) for IsTermCode(k, s)
  (∃' ∃' ∃' ∃'
    (isTermCodeFormula.substBound ![&0, &3] ⊓
     pairFormula.substBound ![1 + 1 + 1 + 1, &2, &4] ⊓
     substVarFormulaCodeFormula.substBound ![&0, &3, &2, &5] ⊓
     impCodeFormula.substBound ![&4, &5, &1])) ⊔
  -- propDN: c = impCode (negCode (negCode a)) a
  (∃' ∃' ∃'
    (negCodeFormula.substBound ![&2, &3] ⊓
     negCodeFormula.substBound ![&3, &4] ⊓
     impCodeFormula.substBound ![&4, &2, &1]))

/-- `prfCoreLogicFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_prfCoreLogicFormula : prfCoreLogicFormula.IsOrderSigma1 := by
  have h1 : (∃' ∃' ∃'
      (impCodeFormula.substBound ![&3, &2, &4] ⊓
        impCodeFormula.substBound ![&2, &4, &1]) :
      Language.arithmetic.BoundedFormula Empty 2).IsOrderSigma1 :=
    ((isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1).ex.ex.ex
  have h2 : (∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃'
      (impCodeFormula.substBound ![&3, &4, &5] ⊓ impCodeFormula.substBound ![&2, &5, &6] ⊓
       impCodeFormula.substBound ![&2, &3, &7] ⊓ impCodeFormula.substBound ![&2, &4, &8] ⊓
       impCodeFormula.substBound ![&7, &8, &9] ⊓
       impCodeFormula.substBound ![&6, &9, &1]) :
      Language.arithmetic.BoundedFormula Empty 2).IsOrderSigma1 :=
    (((((((isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1).ex.ex.ex.ex.ex.ex.ex.ex)
  have h3 : (∃' ∃' ∃' ∃' ∃' ∃' ∃'
      (impCodeFormula.substBound ![&2, &3, &4] ⊓
       pairFormula.substBound ![1 + 1 + 1 + 1, &4, &5] ⊓
       pairFormula.substBound ![1 + 1 + 1 + 1, &2, &6] ⊓
       pairFormula.substBound ![1 + 1 + 1 + 1, &3, &7] ⊓
       impCodeFormula.substBound ![&6, &7, &8] ⊓
       impCodeFormula.substBound ![&5, &8, &1]) :
      Language.arithmetic.BoundedFormula Empty 2).IsOrderSigma1 :=
    (((((((isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_pairFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_pairFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_pairFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1).ex.ex.ex.ex.ex.ex.ex)
  have h4 : (∃' ∃' ∃'
      (shiftFormulaCodeFormula.substBound ![&0, &2, &3] ⊓
       pairFormula.substBound ![1 + 1 + 1 + 1, &3, &4] ⊓
       impCodeFormula.substBound ![&2, &4, &1]) :
      Language.arithmetic.BoundedFormula Empty 2).IsOrderSigma1 :=
    ((((isOrderSigma1_shiftFormulaCodeFormula.substBound _).inf
      (isOrderDelta0_pairFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1).ex.ex.ex)
  have h5 : (∃' ∃' ∃' ∃'
      (pairFormula.substBound ![1 + 1 + 1 + 1, &2, &4] ⊓
       substNumVarFormula.substBound ![&0, &3, &2, &5] ⊓
       impCodeFormula.substBound ![&4, &5, &1]) :
      Language.arithmetic.BoundedFormula Empty 2).IsOrderSigma1 :=
    ((((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
      (isOrderSigma1_substNumVarFormula.substBound _)).inf
      (isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1).ex.ex.ex.ex)
  have h6 : (∃' ∃' ∃' ∃'
      (isTermCodeFormula.substBound ![&0, &3] ⊓
       pairFormula.substBound ![1 + 1 + 1 + 1, &2, &4] ⊓
       substVarFormulaCodeFormula.substBound ![&0, &3, &2, &5] ⊓
       impCodeFormula.substBound ![&4, &5, &1]) :
      Language.arithmetic.BoundedFormula Empty 2).IsOrderSigma1 :=
    (((((isOrderSigma1_isTermCodeFormula.substBound _).inf
      (isOrderDelta0_pairFormula.substBound _).isOrderSigma1).inf
      (isOrderSigma1_substVarFormulaCodeFormula.substBound _)).inf
      (isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1).ex.ex.ex.ex)
  have h7 : (∃' ∃' ∃'
      (negCodeFormula.substBound ![&2, &3] ⊓
       negCodeFormula.substBound ![&3, &4] ⊓
       impCodeFormula.substBound ![&4, &2, &1]) :
      Language.arithmetic.BoundedFormula Empty 2).IsOrderSigma1 :=
    ((((isOrderDelta0_negCodeFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_negCodeFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1).ex.ex.ex)
  exact (((((h1.sup h2).sup h3).sup h4).sup h5).sup h6).sup h7

/-- Arithmetized implication-closure of `shiftFormulaCodeFormula` in variables `(k', a, f)`:
there is a finite sequence of pairs `(xᵢ, yᵢ)` ending at `(a, f)` where each pair either satisfies
`shiftFormulaCodeFormula(k', xᵢ, yᵢ)` or is built via `impCode` from two earlier pairs. -/
noncomputable def impShiftFormula : Language.arithmetic.BoundedFormula Empty 3 :=
  ∃' ∃'
    ((∃' (pairFormula.substBound ![&1, &2, &5] ⊓ betaFormula.substBound ![&4, &3, &5])) ⊓
     bdAllLe (&3) (∃' ∃' ∃'
       (pairFormula.substBound ![&7, &8, &6] ⊓ betaFormula.substBound ![&4, &5, &6] ⊓
        (shiftFormulaCodeFormula.substBound ![&0, &7, &8] ⊔
         bdExLt (&5) (bdExLt (&5) (∃' ∃' ∃' ∃' ∃' ∃'
           (pairFormula.substBound ![&11, &12, &15] ⊓ betaFormula.substBound ![&4, &9, &15] ⊓
            pairFormula.substBound ![&13, &14, &16] ⊓ betaFormula.substBound ![&4, &10, &16] ⊓
            impCodeFormula.substBound ![&11, &13, &7] ⊓
            impCodeFormula.substBound ![&12, &14, &8])))))))

/-- Definitional equation unfolding `impShiftFormula`. -/
theorem impShiftFormula_def : impShiftFormula =
    ∃' ∃'
      ((∃' (pairFormula.substBound ![&1, &2, &5] ⊓ betaFormula.substBound ![&4, &3, &5])) ⊓
       bdAllLe (&3) (∃' ∃' ∃'
         (pairFormula.substBound ![&7, &8, &6] ⊓ betaFormula.substBound ![&4, &5, &6] ⊓
          (shiftFormulaCodeFormula.substBound ![&0, &7, &8] ⊔
           bdExLt (&5) (bdExLt (&5) (∃' ∃' ∃' ∃' ∃' ∃'
             (pairFormula.substBound ![&11, &12, &15] ⊓ betaFormula.substBound ![&4, &9, &15] ⊓
              pairFormula.substBound ![&13, &14, &16] ⊓ betaFormula.substBound ![&4, &10, &16] ⊓
              impCodeFormula.substBound ![&11, &13, &7] ⊓
              impCodeFormula.substBound ![&12, &14, &8]))))))) := rfl

/-- `impShiftFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_impShiftFormula : impShiftFormula.IsOrderSigma1 := by
  have hstep : (∃' ∃' ∃' ∃' ∃' ∃'
      (pairFormula.substBound ![&11, &12, &15] ⊓ betaFormula.substBound ![&4, &9, &15] ⊓
       pairFormula.substBound ![&13, &14, &16] ⊓ betaFormula.substBound ![&4, &10, &16] ⊓
       impCodeFormula.substBound ![&11, &13, &7] ⊓
       impCodeFormula.substBound ![&12, &14, &8]) :
      Language.arithmetic.BoundedFormula Empty 11).IsOrderSigma1 :=
    (((((((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_pairFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1).inf
      (isOrderDelta0_impCodeFormula.substBound _).isOrderSigma1).ex.ex.ex.ex.ex.ex)
  have hbody : (∃' ∃' ∃'
      (pairFormula.substBound ![&7, &8, &6] ⊓ betaFormula.substBound ![&4, &5, &6] ⊓
       (shiftFormulaCodeFormula.substBound ![&0, &7, &8] ⊔
        bdExLt (&5) (bdExLt (&5) (∃' ∃' ∃' ∃' ∃' ∃'
          (pairFormula.substBound ![&11, &12, &15] ⊓ betaFormula.substBound ![&4, &9, &15] ⊓
           pairFormula.substBound ![&13, &14, &16] ⊓ betaFormula.substBound ![&4, &10, &16] ⊓
           impCodeFormula.substBound ![&11, &13, &7] ⊓
           impCodeFormula.substBound ![&12, &14, &8]))))) :
      Language.arithmetic.BoundedFormula Empty 6).IsOrderSigma1 :=
    ((((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).inf
      ((isOrderSigma1_shiftFormulaCodeFormula.substBound _).sup
        (isOrderSigma1_bdExLt (isOrderSigma1_bdExLt hstep)))).ex.ex.ex)
  have h0 : (∃' (pairFormula.substBound ![&1, &2, &5] ⊓ betaFormula.substBound ![&4, &3, &5]) :
      Language.arithmetic.BoundedFormula Empty 5).IsOrderSigma1 :=
    ((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).ex
  exact (h0.inf (.bdAllLe _ hbody)).ex.ex

/-- Arithmetized weakening step formula in variables `(c, i, k, f)`: weakening from arity `k'` to
`k' + 1` along `impShiftFormula`. -/
noncomputable def prfWeakenStepFormula : Language.arithmetic.BoundedFormula Empty 4 :=
  bdExLt (&1) (∃' ∃' ∃'
    (pairFormula.substBound ![&5, &6, &7] ⊓ betaFormula.substBound ![&0, &4, &7] ⊓
     (&2 =' (&5 + 1)) ⊓ impShiftFormula.substBound ![&5, &6, &3]))

/-- `prfWeakenStepFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_prfWeakenStepFormula : prfWeakenStepFormula.IsOrderSigma1 :=
  isOrderSigma1_bdExLt (((((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
    (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).inf
    (BoundedFormula.IsAtomic.equal _ _).isOrderDelta0.isOrderSigma1).inf
    (isOrderSigma1_impShiftFormula.substBound _)).ex.ex.ex)

/-- Binary `IsOrderSigma1` formula (`&0 = k, &1 = c`) strongly representing `IsFormulaCode k c` in
`peanoTheory`. -/
noncomputable def isFormulaCodeFormula : Language.arithmetic.BoundedFormula Empty 2 :=
  (exists_isOrderSigma1_strong_of_primrecRel primrecRel_isFormulaCode).choose

/-- Definitional equation unfolding `isFormulaCodeFormula`. -/
theorem isFormulaCodeFormula_def : isFormulaCodeFormula =
    (exists_isOrderSigma1_strong_of_primrecRel primrecRel_isFormulaCode).choose := rfl

/-- `isFormulaCodeFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_isFormulaCodeFormula : isFormulaCodeFormula.IsOrderSigma1 :=
  (exists_isOrderSigma1_strong_of_primrecRel primrecRel_isFormulaCode).choose_spec.choose_spec.1

/-- Over `ℕ`, `isFormulaCodeFormula` defines `IsFormulaCode`. -/
@[simp, grind =]
theorem realize_isFormulaCodeFormula_iff (k c : ℕ) :
    isFormulaCodeFormula.Realize Empty.elim ![k, c] ↔ IsFormulaCode k c :=
  (exists_isOrderSigma1_strong_of_primrecRel
    primrecRel_isFormulaCode).choose_spec.choose_spec.2.2.2.2.2 k c

/-- Single-step validity formula parameterized by a unary axiom formula `axF`. -/
noncomputable def prfStepWith (axF : Language.arithmetic.BoundedFormula Empty 1) :
    Language.arithmetic.BoundedFormula Empty 4 :=
  (&2 =' 0 ⊓ axF.substBound ![&3]) ⊔
  logicalAxiomFormula.substBound ![&2, &3] ⊔
  prfCoreLogicFormula.substBound ![&2, &3] ⊔
  prfMPStepFormula ⊔
  prfGenStepFormula ⊔
  prfWeakenStepFormula

/-- `prfStepWith axF` is `IsOrderSigma1` whenever `axF` is. -/
theorem isOrderSigma1_prfStepWith {axF : Language.arithmetic.BoundedFormula Empty 1}
    (hax : axF.IsOrderSigma1) : (prfStepWith axF).IsOrderSigma1 :=
  ((((((BoundedFormula.IsAtomic.equal _ _).isOrderDelta0.isOrderSigma1.inf (hax.substBound _)).sup
    (isOrderSigma1_logicalAxiomFormula.substBound _)).sup
    (isOrderSigma1_prfCoreLogicFormula.substBound _)).sup
    isOrderSigma1_prfMPStepFormula).sup
    isOrderSigma1_prfGenStepFormula).sup
    isOrderSigma1_prfWeakenStepFormula

/-- Bounded existential Hilbert proof formula `prfFormulaOf axF` in `(&0 = x, &1 = p)`:
`p` encodes `(L, c)` via `pairFormula(L, c, p)`, where `c` encodes the sequence of step entries
`β(c, i) = pair(k_i, f_i)` for `i ≤ L`, each step satisfies `prfStepWith axF`, and the last step
at `i = L` is `pair(0, x)`. -/
noncomputable def prfFormulaOf (axF : Language.arithmetic.BoundedFormula Empty 1) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  bdExLe (&1) (bdExLe (&1)
    (pairFormula.substBound ![&2, &3, &1] ⊓
     ∃' (pairFormula.substBound ![0, &0, &4] ⊓ betaFormula.substBound ![&3, &2, &4]) ⊓
     bdAllLe (&2) (∃' ∃' ∃'
       (pairFormula.substBound ![&6, &7, &5] ⊓ betaFormula.substBound ![&3, &4, &5] ⊓
        (prfStepWith axF).substBound ![&3, &4, &6, &7]))))

/-- `prfFormulaOf axF` is `IsOrderSigma1` whenever `axF` is. -/
theorem isOrderSigma1_prfFormulaOf {axF : Language.arithmetic.BoundedFormula Empty 1}
    (hax : axF.IsOrderSigma1) : (prfFormulaOf axF).IsOrderSigma1 :=
  .bdExLe _ (.bdExLe _ (
    ((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
      (((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
        (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).ex)).inf
    (.bdAllLe _ ((((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).inf
      ((isOrderSigma1_prfStepWith hax).substBound _)).ex.ex.ex))))

/-- Arithmetized Hilbert proof predicate `P.prfFormula` (`&0 = x`, `&1 = p`): `p` is the Gödel
code `(L, c)` of a linear Hilbert proof sequence from `P` of length `L + 1` ending at `x`. -/
noncomputable def prfFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 2 :=
  prfFormulaOf P.axiomFormula

/-- `P.prfFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_prfFormula (P : ArithTheoryPresentation) : P.prfFormula.IsOrderSigma1 :=
  isOrderSigma1_prfFormulaOf P.isOrderSigma1_axiomFormula

/-- Parameterized proof predicate `P.prfAddCodeFormula` (`&0 = a, &1 = x, &2 = p`): `p` is a proof
of `x` from `P + a` (where `a` is an arbitrary sentence code). -/
noncomputable def prfAddCodeFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 3 :=
  bdExLe (&2) (bdExLe (&2)
    (pairFormula.substBound ![&3, &4, &2] ⊓
     ∃' (pairFormula.substBound ![0, &1, &5] ⊓ betaFormula.substBound ![&4, &3, &5]) ⊓
     bdAllLe (&3) (∃' ∃' ∃'
       (pairFormula.substBound ![&7, &8, &6] ⊓ betaFormula.substBound ![&4, &5, &6] ⊓
        ((&7 =' 0 ⊓ (P.addCodeAxiomFormula.substBound ![&0, &8])) ⊔
         logicalAxiomFormula.substBound ![&7, &8] ⊔
         prfCoreLogicFormula.substBound ![&7, &8] ⊔
         prfMPStepFormula.substBound ![&4, &5, &7, &8] ⊔
         prfGenStepFormula.substBound ![&4, &5, &7, &8] ⊔
         prfWeakenStepFormula.substBound ![&4, &5, &7, &8])))))

/-- `P.prfAddCodeFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_prfAddCodeFormula (P : ArithTheoryPresentation) :
    P.prfAddCodeFormula.IsOrderSigma1 :=
  .bdExLe _ (.bdExLe _ (
    ((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
      (((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
        (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).ex)).inf
    (.bdAllLe _ ((((isOrderDelta0_pairFormula.substBound _).isOrderSigma1.inf
      (isOrderDelta0_betaFormula.substBound _).isOrderSigma1).inf
      (((((((BoundedFormula.IsAtomic.equal _ _).isOrderDelta0.isOrderSigma1.inf
        (P.isOrderSigma1_addCodeAxiomFormula.substBound _)).sup
        (isOrderSigma1_logicalAxiomFormula.substBound _)).sup
        (isOrderSigma1_prfCoreLogicFormula.substBound _)).sup
        (isOrderSigma1_prfMPStepFormula.substBound _)).sup
        (isOrderSigma1_prfGenStepFormula.substBound _)).sup
        (isOrderSigma1_prfWeakenStepFormula.substBound _))).ex.ex.ex))))

/-- Arithmetized Hilbert provability predicate `P.provFormula` (`&0 = x`): `∃ p, P.prfFormula x p`.
-/
noncomputable def provFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  ∃' P.prfFormula

/-- `P.provFormula` is `IsOrderSigma1`. -/
theorem isOrderSigma1_provFormula (P : ArithTheoryPresentation) : P.provFormula.IsOrderSigma1 :=
  P.isOrderSigma1_prfFormula.ex

/-- Consistency sentence `P.conSentence`: `∼(substNumeral P.provFormula botCode)`. -/
noncomputable def conSentence (P : ArithTheoryPresentation) : Language.arithmetic.Sentence :=
  ∼(substNumeral P.provFormula botCode)

/-- Definitional equation unfolding `conSentence`. -/
theorem conSentence_def (P : ArithTheoryPresentation) :
    P.conSentence = ∼(substNumeral P.provFormula botCode) := rfl

/-- Consistency sentence `P.conAddSentence σ` for `P + σ`: `(P.addSentence σ).conSentence`. -/
noncomputable def conAddSentence (P : ArithTheoryPresentation)
    (σ : Language.arithmetic.Sentence) : Language.arithmetic.Sentence :=
  (P.addSentence σ).conSentence

/-- Parameterized consistency formula `P.conAddCodeFormula` (`&0 = a`):
`¬ ∃ p, P.prfAddCodeFormula(a, botCode, p)`. -/
noncomputable def conAddCodeFormula (P : ArithTheoryPresentation) :
    Language.arithmetic.BoundedFormula Empty 1 :=
  ∼(∃' (P.prfAddCodeFormula.substBound ![&0, (botCode : Language.arithmetic.Term _), &1]))

/-! ### 2. Semantic Realization Unfolding Helpers -/

section Helpers

private lemma peanoTheory_models_of_compatible {σ : Language.arithmetic.Sentence}
    (h : ∀ (M : Type) [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
      [M ⊨ peanoTheory], M ⊨ σ) :
    peanoTheory ⊨ᵇ σ := by
  rw [Theory.models_sentence_iff]; intro M
  let _ : CommSemiring M := commSemiringOfPaMinus M
  let _ : LinearOrder M := linearOrderOfPaMinus M
  let _ : CompatibleArithmetic M := compatibleArithmeticOfPaMinus M
  exact h M

/-- `Fin.snoc` on `Fin 0 → α` equals `![x]`. -/
theorem fin_snoc_default1 {α : Type*} (x : α) : Fin.snoc (default : Fin 0 → α) x = ![x] := by
  ext i; fin_cases i; rfl

/-- `Fin.snoc ![a] b = ![a, b]`. -/
theorem fin_snoc_1 {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

/-- `Fin.snoc` for length `2`. -/
theorem fin_snoc_2 {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

/-- `Fin.snoc` for length `3`. -/
theorem fin_snoc_3 {α : Type*} (a b c d : α) : Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

/-- `Fin.snoc` for length `4`. -/
theorem fin_snoc_4 {α : Type*} (a b c d e : α) : Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by
  ext i; fin_cases i <;> rfl

/-- `Fin.snoc` for length `5`. -/
theorem fin_snoc_5 {α : Type*} (a b c d e f : α) :
    Fin.snoc ![a, b, c, d, e] f = ![a, b, c, d, e, f] := by ext i; fin_cases i <;> rfl

/-- `Fin.snoc` for length `6`. -/
theorem fin_snoc_6 {α : Type*} (a b c d e f g : α) :
    Fin.snoc ![a, b, c, d, e, f] g = ![a, b, c, d, e, f, g] := by ext i; fin_cases i <;> rfl

/-- `Fin.snoc` for length `7`. -/
theorem fin_snoc_7 {α : Type*} (a b c d e f g h : α) :
    Fin.snoc ![a, b, c, d, e, f, g] h = ![a, b, c, d, e, f, g, h] := by ext i; fin_cases i <;> rfl

/-- `Fin.snoc` for length `8`. -/
theorem fin_snoc_8 {α : Type*} (a b c d e f g h i : α) :
    Fin.snoc ![a, b, c, d, e, f, g, h] i = ![a, b, c, d, e, f, g, h, i] := by
  ext j; fin_cases j <;> rfl

/-- `Fin.snoc` for length `9`. -/
theorem fin_snoc_9 {α : Type*} (a b c d e f g h i j : α) :
    Fin.snoc ![a, b, c, d, e, f, g, h, i] j = ![a, b, c, d, e, f, g, h, i, j] := by
  ext k; fin_cases k <;> rfl

/-- `Fin.snoc` for length `10`. -/
theorem fin_snoc_10 {α : Type*} (a b c d e f g h i j k : α) :
    Fin.snoc ![a, b, c, d, e, f, g, h, i, j] k = ![a, b, c, d, e, f, g, h, i, j, k] := by
  ext m; fin_cases m <;> rfl

/-- `Fin.snoc` for length `11`. -/
theorem fin_snoc_11 {α : Type*} (a b c d e f g h i j k l : α) :
    Fin.snoc ![a, b, c, d, e, f, g, h, i, j, k] l = ![a, b, c, d, e, f, g, h, i, j, k, l] := by
  ext m; fin_cases m <;> rfl

section StructureHelpers

variable {M : Type*} [Language.arithmetic.Structure M]

/-- Realization of a bound variable `&i` under `Empty.elim`. -/
theorem realize_bvar_M {n : ℕ} (xs : Fin n → M) (i : Fin n) :
    Term.realize (Sum.elim Empty.elim xs) (&i : Language.arithmetic.Term (Empty ⊕ Fin n)) =
      xs i := rfl

/-- Realization of a unary universal sentence `∀' φ`. -/
theorem realize_all1_M (φ : Language.arithmetic.BoundedFormula Empty 1) :
    (M ⊨ (∀' φ : Language.arithmetic.Sentence)) ↔ ∀ x : M, φ.Realize Empty.elim ![x] := by
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  simp only [Sentence.Realize, Formula.Realize, BoundedFormula.realize_all, hemp, fin_snoc_default1]

/-- Realization of `φ.substBound ![t₀]`. -/
theorem realize_subst1_M {n : ℕ} (φ : Language.arithmetic.BoundedFormula Empty 1)
    (t₀ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k; fin_cases k; rfl

/-- Realization of `φ.substBound ![t₀, t₁]`. -/
theorem realize_subst2_M {n : ℕ} (φ : Language.arithmetic.BoundedFormula Empty 2)
    (t₀ t₁ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k; fin_cases k <;> rfl

/-- Realization of `φ.substBound ![t₀, t₁, t₂]`. -/
theorem realize_subst3_M {n : ℕ} (φ : Language.arithmetic.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k; fin_cases k <;> rfl

/-- Realization of `φ.substBound ![t₀, t₁, t₂, t₃]`. -/
theorem realize_subst4_M {n : ℕ} (φ : Language.arithmetic.BoundedFormula Empty 4)
    (t₀ t₁ t₂ t₃ : Language.arithmetic.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs),
        t₃.realize (Sum.elim Empty.elim xs)] := by
  rw [realize_substBound]; refine iff_of_eq (congrArg (φ.Realize Empty.elim) ?_)
  ext k; fin_cases k <;> rfl

end StructureHelpers

/-- Semantic unfolding of `prfCoreLogicFormula` in any compatible `M`. -/
theorem realize_prfCoreLogicFormula_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (k f : M) :
    prfCoreLogicFormula.Realize Empty.elim ![k, f] ↔
      (∃ a b ba : M, impCodeFormula.Realize Empty.elim ![b, a, ba] ∧
        impCodeFormula.Realize Empty.elim ![a, ba, f]) ∨
      (∃ a b d bd abd ab ad ab_ad : M,
        impCodeFormula.Realize Empty.elim ![b, d, bd] ∧
        impCodeFormula.Realize Empty.elim ![a, bd, abd] ∧
        impCodeFormula.Realize Empty.elim ![a, b, ab] ∧
        impCodeFormula.Realize Empty.elim ![a, d, ad] ∧
        impCodeFormula.Realize Empty.elim ![ab, ad, ab_ad] ∧
        impCodeFormula.Realize Empty.elim ![abd, ab_ad, f]) ∨
      (∃ a b ab all_ab all_a all_b rhs : M,
        impCodeFormula.Realize Empty.elim ![a, b, ab] ∧
        pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, ab, all_ab] ∧
        pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, a, all_a] ∧
        pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, b, all_b] ∧
        impCodeFormula.Realize Empty.elim ![all_a, all_b, rhs] ∧
        impCodeFormula.Realize Empty.elim ![all_ab, rhs, f]) ∨
      (∃ a sa all_sa : M,
        shiftFormulaCodeFormula.Realize Empty.elim ![k, a, sa] ∧
        pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, sa, all_sa] ∧
        impCodeFormula.Realize Empty.elim ![a, all_sa, f]) ∨
      (∃ a n all_a sub_a : M,
        pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, a, all_a] ∧
        substNumVarFormula.Realize Empty.elim ![k, n, a, sub_a] ∧
        impCodeFormula.Realize Empty.elim ![all_a, sub_a, f]) ∨
      (∃ a s all_a sub_a : M,
        isTermCodeFormula.Realize Empty.elim ![k, s] ∧
        pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, a, all_a] ∧
        substVarFormulaCodeFormula.Realize Empty.elim ![k, s, a, sub_a] ∧
        impCodeFormula.Realize Empty.elim ![all_a, sub_a, f]) ∨
      (∃ a na nna : M,
        negCodeFormula.Realize Empty.elim ![a, na] ∧
        negCodeFormula.Realize Empty.elim ![na, nna] ∧
        impCodeFormula.Realize Empty.elim ![nna, a, f]) := by
  simp only [prfCoreLogicFormula, BoundedFormula.realize_sup, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_subst2_M, realize_subst3_M, realize_subst4_M, realize_add,
    realize_one, realize_bvar_M, fin_snoc_2, fin_snoc_3, fin_snoc_4, fin_snoc_5, fin_snoc_6,
    fin_snoc_7, fin_snoc_8, fin_snoc_9, Matrix.cons_val_zero, Matrix.cons_val_one, and_assoc,
    or_assoc]
  rfl

/-- Semantic unfolding of `prfMPStepFormula` in any compatible `M`. -/
theorem realize_prfMPStepFormula_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (c i k f : M) :
    prfMPStepFormula.Realize Empty.elim ![c, i, k, f] ↔
      ∃ j₁ < i, ∃ j₂ < i, ∃ entry₁ entry₂ a b : M,
        pairFormula.Realize Empty.elim ![k, b, entry₁] ∧
        pairFormula.Realize Empty.elim ![k, a, entry₂] ∧
        betaFormula.Realize Empty.elim ![c, j₁, entry₁] ∧
        betaFormula.Realize Empty.elim ![c, j₂, entry₂] ∧
        impCodeFormula.Realize Empty.elim ![a, f, b] := by
  simp only [prfMPStepFormula, realize_bdExLt, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_subst3_M, realize_bvar_M,
    fin_snoc_4, fin_snoc_5, fin_snoc_6, fin_snoc_7, fin_snoc_8, fin_snoc_9,
    Matrix.cons_val_zero, Matrix.cons_val_one, and_assoc]
  rfl

/-- Semantic unfolding of `prfGenStepFormula` in any compatible `M`. -/
theorem realize_prfGenStepFormula_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (c i k f : M) :
    prfGenStepFormula.Realize Empty.elim ![c, i, k, f] ↔
      ∃ j < i, ∃ a e : M,
        pairFormula.Realize Empty.elim ![k + 1, a, e] ∧
        betaFormula.Realize Empty.elim ![c, j, e] ∧
        pairFormula.Realize Empty.elim ![1 + 1 + 1 + 1, a, f] := by
  simp only [prfGenStepFormula, realize_bdExLt, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_subst3_M, realize_add, realize_one, realize_bvar_M,
    fin_snoc_4, fin_snoc_5, fin_snoc_6, Matrix.cons_val_zero, Matrix.cons_val_one, and_assoc]
  rfl

/-- Semantic unfolding of `impShiftFormula` in any compatible `M`. -/
theorem realize_impShiftFormula_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (k' a f : M) :
    impShiftFormula.Realize Empty.elim ![k', a, f] ↔
      ∃ L c : M,
        (∃ eL : M, pairFormula.Realize Empty.elim ![a, f, eL] ∧
          betaFormula.Realize Empty.elim ![c, L, eL]) ∧
        ∀ i ≤ L, ∃ e x y : M,
          pairFormula.Realize Empty.elim ![x, y, e] ∧
          betaFormula.Realize Empty.elim ![c, i, e] ∧
          (shiftFormulaCodeFormula.Realize Empty.elim ![k', x, y] ∨
           ∃ j₁ < i, ∃ j₂ < i, ∃ x₁ y₁ x₂ y₂ e₁ e₂ : M,
             pairFormula.Realize Empty.elim ![x₁, y₁, e₁] ∧
             betaFormula.Realize Empty.elim ![c, j₁, e₁] ∧
             pairFormula.Realize Empty.elim ![x₂, y₂, e₂] ∧
             betaFormula.Realize Empty.elim ![c, j₂, e₂] ∧
             impCodeFormula.Realize Empty.elim ![x₁, x₂, x] ∧
             impCodeFormula.Realize Empty.elim ![y₁, y₂, y]) := by
  simp only [impShiftFormula, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, realize_bdAllLe, realize_bdExLt, realize_subst3_M, realize_bvar_M,
    fin_snoc_3, fin_snoc_4, fin_snoc_5, fin_snoc_6, fin_snoc_7, fin_snoc_8, fin_snoc_9,
    fin_snoc_10, fin_snoc_11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    and_assoc]
  rfl

/-- Semantic unfolding of `prfWeakenStepFormula` in any compatible `M`. -/
theorem realize_prfWeakenStepFormula_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (c i k f : M) :
    prfWeakenStepFormula.Realize Empty.elim ![c, i, k, f] ↔
      ∃ j < i, ∃ k' a e : M,
        pairFormula.Realize Empty.elim ![k', a, e] ∧
        betaFormula.Realize Empty.elim ![c, j, e] ∧
        k = k' + 1 ∧
        impShiftFormula.Realize Empty.elim ![k', a, f] := by
  simp only [prfWeakenStepFormula, realize_bdExLt, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_subst3_M, BoundedFormula.realize_bdEqual, realize_add,
    realize_one, realize_bvar_M, fin_snoc_4, fin_snoc_5, fin_snoc_6, fin_snoc_7,
    Matrix.cons_val_zero, Matrix.cons_val_one, and_assoc]
  rfl

/-- Semantic unfolding of `prfStepWith` in any compatible `M`. -/
theorem realize_prfStepWith_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (axF : Language.arithmetic.BoundedFormula Empty 1) (c i k f : M) :
    (prfStepWith axF).Realize Empty.elim ![c, i, k, f] ↔
      (k = 0 ∧ axF.Realize Empty.elim ![f]) ∨
      logicalAxiomFormula.Realize Empty.elim ![k, f] ∨
      prfCoreLogicFormula.Realize Empty.elim ![k, f] ∨
      prfMPStepFormula.Realize Empty.elim ![c, i, k, f] ∨
      prfGenStepFormula.Realize Empty.elim ![c, i, k, f] ∨
      prfWeakenStepFormula.Realize Empty.elim ![c, i, k, f] := by
  simp only [prfStepWith, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_zero, realize_subst1_M, realize_subst2_M,
    realize_bvar_M, Matrix.cons_val_two, Matrix.cons_val_three, or_assoc]
  rfl

/-- Semantic unfolding of `prfFormulaOf` in any compatible `M`. -/
theorem realize_prfFormulaOf_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (axF : Language.arithmetic.BoundedFormula Empty 1) (x p : M) :
    (prfFormulaOf axF).Realize Empty.elim ![x, p] ↔
      ∃ L ≤ p, ∃ c ≤ p,
        pairFormula.Realize Empty.elim ![L, c, p] ∧
        (∃ eL : M, pairFormula.Realize Empty.elim ![0, x, eL] ∧
          betaFormula.Realize Empty.elim ![c, L, eL]) ∧
        ∀ i ≤ L, ∃ e k f : M,
          pairFormula.Realize Empty.elim ![k, f, e] ∧
          betaFormula.Realize Empty.elim ![c, i, e] ∧
          (prfStepWith axF).Realize Empty.elim ![c, i, k, f] := by
  simp only [prfFormulaOf, realize_bdExLe, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_bdAllLe, realize_subst3_M, realize_subst4_M, realize_zero, realize_bvar_M,
    fin_snoc_2, fin_snoc_3, fin_snoc_4, fin_snoc_5, fin_snoc_6, fin_snoc_7,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, and_assoc]
  rfl

/-- Semantic unfolding of `prfAddCodeFormula` in any compatible `M`. -/
theorem realize_prfAddCodeFormula_M {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] (P : ArithTheoryPresentation) (a x p : M) :
    P.prfAddCodeFormula.Realize Empty.elim ![a, x, p] ↔
      ∃ L ≤ p, ∃ c ≤ p,
        pairFormula.Realize Empty.elim ![L, c, p] ∧
        (∃ eL : M, pairFormula.Realize Empty.elim ![0, x, eL] ∧
          betaFormula.Realize Empty.elim ![c, L, eL]) ∧
        ∀ i ≤ L, ∃ e k f : M,
          pairFormula.Realize Empty.elim ![k, f, e] ∧
          betaFormula.Realize Empty.elim ![c, i, e] ∧
          ((k = 0 ∧ (P.axiomFormula.Realize Empty.elim ![f] ∨ f = a)) ∨
           logicalAxiomFormula.Realize Empty.elim ![k, f] ∨
           prfCoreLogicFormula.Realize Empty.elim ![k, f] ∨
           prfMPStepFormula.Realize Empty.elim ![c, i, k, f] ∨
           prfGenStepFormula.Realize Empty.elim ![c, i, k, f] ∨
           prfWeakenStepFormula.Realize Empty.elim ![c, i, k, f]) := by
  simp only [prfAddCodeFormula, addCodeAxiomFormula, realize_bdExLe, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, realize_bdAllLe, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEqual, realize_subst1_M, realize_subst2_M, realize_subst3_M,
    realize_subst4_M, realize_zero, realize_bvar_M,
    fin_snoc_3, fin_snoc_4, fin_snoc_5, fin_snoc_6, fin_snoc_7, fin_snoc_8,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    or_assoc, and_assoc]
  rfl

private lemma one_le_of_pos_M {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ peanoTheory] {x : M} (hx : 0 < x) : (1 : M) ≤ x := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  simpa only [zero_add] using Order.add_one_le_iff.mpr hx

private lemma definable₁_of_boundedFormula {M : Type*} [Language.arithmetic.Structure M] {k : ℕ}
    (φ : Language.arithmetic.BoundedFormula Empty (k + 1)) (u : Fin k → M) :
    (Set.univ : Set M).Definable₁ Language.arithmetic
      {x : M | φ.Realize Empty.elim (Fin.snoc u x)} := by
  rw [Set.Definable₁, Set.definable_iff_exists_formula_sum]
  let g : Fin (k + 1) → Language.arithmetic.Term (((Set.univ : Set M) ⊕ Fin 1) ⊕ Fin 0) :=
    Fin.snoc (fun i ↦ Term.var (.inl (.inl ⟨u i, Set.mem_univ _⟩))) (Term.var (.inl (.inr 0)))
  let ψ : Language.arithmetic.BoundedFormula ((Set.univ : Set M) ⊕ Fin 1) (k + 1) :=
    (φ.relabel (n := 0) Empty.elim).castLE (Nat.zero_add (k + 1)).le
  refine ⟨ψ.substBound g, ?_⟩
  ext v
  simp only [Set.mem_ofPred_eq, Formula.Realize, realize_substBound, ψ,
    BoundedFormula.realize_castLE_of_eq (Nat.zero_add (k + 1)), BoundedFormula.realize_relabel]
  refine iff_of_eq (congr_arg₂ (BoundedFormula.Realize φ) (Subsingleton.elim _ _) ?_)
  ext i; simp only [Function.comp_apply]
  rw [show Fin.cast (Nat.zero_add (k + 1)) (Fin.natAdd 0 i) = i from Fin.ext (Nat.zero_add i.val)]
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [g]

/-- First-order `peanoTheory` induction principle on `BoundedFormula Empty (k + 1)`. -/
theorem pa_induction {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    [M ⊨ peanoTheory] {k : ℕ} (φ : Language.arithmetic.BoundedFormula Empty (k + 1))
    (u : Fin k → M) (h0 : φ.Realize Empty.elim (Fin.snoc u 0))
    (hstep : ∀ x : M, φ.Realize Empty.elim (Fin.snoc u x) →
      φ.Realize Empty.elim (Fin.snoc u (x + 1)))
    (x : M) : φ.Realize Empty.elim (Fin.snoc u x) := by
  have hind : M ⊨ inductionSentence φ :=
    Theory.realize_sentence_of_mem peanoTheory (inductionSentence_mem_peanoTheory φ)
  rw [realize_inductionSentence] at hind
  have hemp : (default : Empty → M) = Empty.elim := Subsingleton.elim _ _
  rw [hemp] at hind; exact hind u ⟨h0, hstep⟩ x

/-- Uniqueness extraction from `∃! x, P x`. -/
theorem unique_eq_of_existsUnique {α : Type*} {P : α → Prop}
    (h : ∃! x, P x) {a b : α} (ha : P a) (hb : P b) : a = b := by
  obtain ⟨_, _, hu⟩ := h; exact (hu a ha).trans (hu b hb).symm

end Helpers

/-! ### 3. Exactness over `ℕ` and Arithmetized Provability Equivalence -/

section ExactnessNat

private lemma decodePseudo_of_impShift {k' a f : ℕ}
    (h : impShiftFormula.Realize Empty.elim ![k', a, f]) :
    decodePseudo f (k' + 1) = weakenLast (decodePseudo a k') := by
  rw [realize_impShiftFormula_M] at h
  simp only [realize_pairFormula_iff, realize_betaFormula_iff,
    realize_shiftFormulaCodeFormula_iff, realize_impCodeFormula_iff] at h
  obtain ⟨L, c, ⟨eL, hpairL, hβL⟩, hsteps⟩ := h
  have hall : ∀ i ≤ L, ∀ x y : ℕ, Nat.beta c i = Nat.pair x y →
      decodePseudo y (k' + 1) = weakenLast (decodePseudo x k') := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi x y hβi
      obtain ⟨e, x', y', hpxy, hβi', hst⟩ := hsteps i hi
      rw [hβi', ← hpxy, Nat.pair_eq_pair] at hβi
      rcases hβi with ⟨rfl, rfl⟩
      rcases hst with hsh | ⟨j₁, hj₁, j₂, hj₂, x₁, y₁, x₂, y₂, e₁, e₂, hp1, hβ1, hp2, hβ2,
        hx, hy⟩
      · rw [← hsh, decodePseudo_shiftFormulaCode_weakenLast]
      · have h1 := ih j₁ hj₁ (hj₁.le.trans hi) x₁ y₁ (by rw [hβ1, ← hp1])
        have h2 := ih j₂ hj₂ (hj₂.le.trans hi) x₂ y₂ (by rw [hβ2, ← hp2])
        rw [← hx, ← hy]
        change decodePseudo (impCode y₁ y₂) (k' + 1) = weakenLast (decodePseudo (impCode x₁ x₂) k')
        rw [decodePseudo_impCode, decodePseudo_impCode, h1, h2]; rfl
  exact hall L le_rfl a f (by rw [hβL, ← hpairL])

/-- Single-step `shiftFormulaCodeFormula` implies `impShiftFormula`. -/
theorem impShiftFormula_of_shiftFormulaCode {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {k' a f : M}
    (h : shiftFormulaCodeFormula.Realize Empty.elim ![k', a, f]) :
    impShiftFormula.Realize Empty.elim ![k', a, f] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨e, he, _⟩ := existsUnique_pairFormula_of_models_peanoTheory a f
  obtain ⟨c, hc⟩ := exists_betaFormula_base_of_models_peanoTheory e
  refine (realize_impShiftFormula_M k' a f).mpr ⟨0, c, ⟨e, he, hc⟩, fun i hi ↦ ?_⟩
  have hi0 : i = 0 := le_antisymm hi zero_le; subst hi0
  exact ⟨e, a, f, he, hc, Or.inl h⟩

private lemma realize_prfFormula_iff_seq {P : ArithTheoryPresentation} (x p : ℕ) :
    P.prfFormula.Realize Empty.elim ![x, p] ↔
      ∃ (L c : ℕ), Nat.pair L c = p ∧ Nat.beta c L = Nat.pair 0 x ∧
        ∀ i ≤ L, ∃ k f : ℕ, Nat.beta c i = Nat.pair k f ∧
          ((k = 0 ∧ P.axiomFormula.Realize Empty.elim ![f]) ∨
           IsLogicalAxiomCode k f ∨
           prfCoreLogicFormula.Realize Empty.elim ![k, f] ∨
           (∃ j₁ < i, ∃ j₂ < i, ∃ a : ℕ,
              Nat.beta c j₁ = Nat.pair k (impCode a f) ∧ Nat.beta c j₂ = Nat.pair k a) ∨
           (∃ j < i, ∃ a : ℕ, Nat.beta c j = Nat.pair (k + 1) a ∧ f = allCode a) ∨
           (∃ j < i, ∃ k' a : ℕ, Nat.beta c j = Nat.pair k' a ∧ k = k' + 1 ∧
              impShiftFormula.Realize Empty.elim ![k', a, f])) := by
  rw [prfFormula, realize_prfFormulaOf_M]
  simp only [realize_pairFormula_iff, realize_betaFormula_iff, realize_prfStepWith_M,
    realize_logicalAxiomFormula_iff, realize_prfMPStepFormula_M, realize_prfGenStepFormula_M,
    realize_prfWeakenStepFormula_M, realize_impCodeFormula_iff]
  constructor
  · rintro ⟨L, _, c, _, hpair, ⟨eL, h0x, hβL⟩, hsteps⟩
    refine ⟨L, c, hpair, h0x ▸ hβL, fun i hi ↦ ?_⟩
    obtain ⟨e, k, f, hpkf, hβi, hstep⟩ := hsteps i hi
    refine ⟨k, f, hpkf ▸ hβi, ?_⟩
    rcases hstep with h1 | h2 | hcore |
      ⟨j₁, hj₁, j₂, hj₂, e₁, e₂, a, b, hp1, hp2, hβ1, hβ2, himp⟩ |
      ⟨j, hj, a, e', hp, hβj, h4⟩ | ⟨j, hj, k', a, e', hp, hβj, rfl, hsh⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl hcore))
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨j₁, hj₁, j₂, hj₂, a, ?_, ?_⟩)))
      · rw [hβ1, ← hp1, ← himp]; rfl
      · rw [hβ2, ← hp2]
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, a, ?_, ?_⟩))))
      · rw [hβj, ← hp]
      · exact h4.symm
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, k', a, by rw [hβj, ← hp], rfl, hsh⟩))))
  · rintro ⟨L, c, rfl, hβL, hsteps⟩
    refine ⟨L, Nat.left_le_pair L c, c, Nat.right_le_pair L c, rfl,
      ⟨Nat.pair 0 x, rfl, hβL⟩, fun i hi ↦ ?_⟩
    obtain ⟨k, f, hβi, hstep⟩ := hsteps i hi
    refine ⟨Nat.pair k f, k, f, rfl, hβi, ?_⟩
    rcases hstep with h1 | h2 | hcore | ⟨j₁, hj₁, j₂, hj₂, a, hβ1, hβ2⟩ |
      ⟨j, hj, a, hβj, rfl⟩ | ⟨j, hj, k', a, hβj, rfl, hsh⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl hcore))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j₁, hj₁, j₂, hj₂, Nat.pair k (impCode a f),
        Nat.pair k a, a, impCode a f, rfl, rfl, hβ1, hβ2, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, a, Nat.pair (k + 1) a, rfl, hβj, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨j, hj, k', a, Nat.pair k' a, rfl, hβj, rfl, hsh⟩))))

private lemma hilbertProves_of_prfStepSeq {P : ArithTheoryPresentation}
    {L c : ℕ}
    (hsteps : ∀ i ≤ L, ∃ k f : ℕ, Nat.beta c i = Nat.pair k f ∧
      ((k = 0 ∧ P.axiomFormula.Realize Empty.elim ![f]) ∨
       IsLogicalAxiomCode k f ∨
       prfCoreLogicFormula.Realize Empty.elim ![k, f] ∨
       (∃ j₁ < i, ∃ j₂ < i, ∃ a : ℕ,
          Nat.beta c j₁ = Nat.pair k (impCode a f) ∧ Nat.beta c j₂ = Nat.pair k a) ∨
       (∃ j < i, ∃ a : ℕ, Nat.beta c j = Nat.pair (k + 1) a ∧ f = allCode a) ∨
       (∃ j < i, ∃ k' a : ℕ, Nat.beta c j = Nat.pair k' a ∧ k = k' + 1 ∧
          impShiftFormula.Realize Empty.elim ![k', a, f]))) :
    ∀ i ≤ L, ∃ k f : ℕ, Nat.beta c i = Nat.pair k f ∧
      HilbertProves P.theory (decodePseudo f k) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    obtain ⟨k, f, hβi, hstep⟩ := hsteps i hi
    refine ⟨k, f, hβi, ?_⟩
    rcases hstep with ⟨rfl, hax⟩ | ⟨φ, hax, rfl⟩ | hcore | ⟨j₁, hj₁, j₂, hj₂, a, hβ1, hβ2⟩ |
      ⟨j, hj, a, hβj, rfl⟩ | ⟨j, hj, k', a, hβj, rfl, hsh⟩
    · obtain ⟨σ, hσ, rfl⟩ := (P.realize_axiomFormula_iff f).mp hax
      rw [encodeSentence_def, decodePseudo_encodeBoundedFormula]; exact .ax hσ
    · rw [decodePseudo_encodeBoundedFormula]; exact .logicAx hax
    · rw [realize_prfCoreLogicFormula_M] at hcore
      simp only [realize_impCodeFormula_iff, realize_pairFormula_iff,
        realize_shiftFormulaCodeFormula_iff, realize_substNumVarFormula_iff,
        realize_isTermCodeFormula_iff, realize_substVarFormulaCodeFormula_iff,
        realize_negCodeFormula_iff] at hcore
      rcases hcore with ⟨a, b, ba, h1, h2⟩ |
        ⟨a, b, d, bd, abd, ab, ad, ab_ad, h1, h2, h3, h4, h5, h6⟩ |
        ⟨a, b, ab, all_ab, all_a, all_b, rhs, h1, h2, h3, h4, h5, h6⟩ |
        ⟨a, sa, all_sa, h1, h2, h3⟩ | ⟨a, n, all_a, sub_a, h1, h2, h3⟩ |
        ⟨a, s, all_a, sub_a, ⟨t₀, rfl⟩, h1, h2, h3⟩ | ⟨a, na, nna, h1, h2, h3⟩
      · rw [← h2, ← h1]; change HilbertProves P.theory (decodePseudo (impCode a (impCode b a)) k)
        rw [decodePseudo_impCode, decodePseudo_impCode]
        exact .logicAx (.propK _ _)
      · rw [← h6, ← h5, ← h4, ← h3, ← h2, ← h1]
        change HilbertProves P.theory (decodePseudo (impCode (impCode a (impCode b d))
          (impCode (impCode a b) (impCode a d))) k)
        simp only [decodePseudo_impCode]
        exact .logicAx (.propS _ _ _)
      · rw [← h6, ← h5, ← h4, ← h3, ← h2, ← h1]
        change HilbertProves P.theory (decodePseudo (impCode (allCode (impCode a b))
          (impCode (allCode a) (allCode b))) k)
        simp only [decodePseudo_impCode, decodePseudo_allCode]
        exact .logicAx (.allDist _ _)
      · rw [← h3, ← h2, ← h1]
        change HilbertProves P.theory (decodePseudo (impCode a (allCode (shiftFormulaCode k a))) k)
        rw [decodePseudo_impCode, decodePseudo_allCode, decodePseudo_shiftFormulaCode_weakenLast]
        exact .logicAx (.allVac _)
      · rw [← h3, ← h2, ← h1]
        change HilbertProves P.theory
          (decodePseudo (impCode (allCode a) (substVarFormulaCode k (encodeNumeral n) a)) k)
        rw [decodePseudo_impCode, decodePseudo_allCode,
          decodePseudo_substVarFormulaCode_numeral_substLast]
        exact .logicAx (.allInst _ _)
      · rw [← h3, ← h2, ← h1]
        change HilbertProves P.theory
          (decodePseudo (impCode (allCode a) (substVarFormulaCode k (encodeTerm t₀) a)) k)
        rw [decodePseudo_impCode, decodePseudo_allCode,
          decodePseudo_substVarFormulaCode_encodeTerm_substLast]
        exact .logicAx (.allInst _ _)
      · rw [← h3, ← h2, ← h1]
        have hbot : decodePseudo (Nat.pair 0 0) k = ⊥ := decodePseudo_zero_tag (by simp)
        change HilbertProves P.theory
          (decodePseudo (impCode (impCode (impCode a (Nat.pair 0 0)) (Nat.pair 0 0)) a) k)
        rw [decodePseudo_impCode, decodePseudo_impCode, decodePseudo_impCode, hbot]
        exact .logicAx (.propDN _)
    · obtain ⟨k₁, f₁, h1, hp1⟩ := ih j₁ hj₁ (hj₁.le.trans hi)
      obtain ⟨k₂, f₂, h2, hp2⟩ := ih j₂ hj₂ (hj₂.le.trans hi)
      rw [h1, Nat.pair_eq_pair] at hβ1
      rw [h2, Nat.pair_eq_pair] at hβ2
      rcases hβ1 with ⟨rfl, rfl⟩; rcases hβ2 with ⟨hk₂, rfl⟩
      subst hk₂
      rw [decodePseudo_impCode] at hp1
      exact hp1.mp hp2
    · obtain ⟨k', f', h1, hp'⟩ := ih j hj (hj.le.trans hi)
      rw [h1, Nat.pair_eq_pair] at hβj
      rcases hβj with ⟨rfl, rfl⟩
      rw [decodePseudo_allCode]; exact hp'.gen
    · obtain ⟨k₀, f₀, h1, hp₀⟩ := ih j hj (hj.le.trans hi)
      rw [h1, Nat.pair_eq_pair] at hβj
      rcases hβj with ⟨rfl, rfl⟩
      rw [decodePseudo_of_impShift hsh]; exact hp₀.weaken

private lemma exists_prf_of_hilbertProofSeq
    (seq : List ((k : ℕ) × Language.arithmetic.BoundedFormula Empty k)) :
    ∃ c : ℕ, ∀ i (hi : i < seq.length),
      Nat.beta c i = Nat.pair seq[i].1 (encodeBoundedFormula seq[i].2) := by
  let vals : List ℕ := seq.map fun e ↦ Nat.pair e.1 (encodeBoundedFormula e.2)
  refine ⟨Nat.unbeta vals, fun i hi ↦ ?_⟩
  have := Nat.beta_unbeta_coe vals ⟨i, by simp [vals, hi]⟩
  simpa [vals] using this

/-- Over `ℕ`, `P.prfFormula` at `![encodeSentence σ, p]` implies `HilbertProves P.theory σ`. -/
theorem realize_prfFormula_imp_hilbertProves {P : ArithTheoryPresentation}
    {σ : Language.arithmetic.Sentence} {p : ℕ}
    (hp : P.prfFormula.Realize Empty.elim ![encodeSentence σ, p]) :
    HilbertProves P.theory σ := by
  rw [realize_prfFormula_iff_seq] at hp
  obtain ⟨L, c, _, hβL, hsteps⟩ := hp
  obtain ⟨k, f, hβL', hpφ⟩ := hilbertProves_of_prfStepSeq hsteps L le_rfl
  rw [hβL', Nat.pair_eq_pair] at hβL
  rcases hβL with ⟨rfl, rfl⟩
  rw [encodeSentence_def, decodePseudo_encodeBoundedFormula] at hpφ
  exact hpφ

/-- Over `ℕ`, `P.provFormula` defines exact Hilbert provability `HilbertProves P.theory`. -/
@[simp, grind =]
theorem realize_provFormula_iff (P : ArithTheoryPresentation) (σ : Language.arithmetic.Sentence) :
    P.provFormula.Realize Empty.elim ![encodeSentence σ] ↔ HilbertProves P.theory σ := by
  rw [provFormula, BoundedFormula.realize_ex]
  constructor
  · rintro ⟨p, hp⟩
    rw [fin_snoc_1] at hp
    exact realize_prfFormula_imp_hilbertProves hp
  · intro hp
    obtain ⟨seq, hseq, hmem⟩ := hilbertProves_iff_exists_proofSeq.mp hp
    obtain ⟨L, hLlt, hLget⟩ := List.getElem_of_mem hmem
    obtain ⟨c, hβ⟩ := exists_prf_of_hilbertProofSeq seq
    refine ⟨Nat.pair L c, ?_⟩
    rw [fin_snoc_1]
    refine (realize_prfFormula_iff_seq (encodeSentence σ) (Nat.pair L c)).mpr ?_
    refine ⟨L, c, rfl, ?_, fun i hi ↦ ?_⟩
    · rw [hβ L hLlt, hLget]; rfl
    · have hlt : i < seq.length := lt_of_le_of_lt hi hLlt
      refine ⟨seq[i].1, encodeBoundedFormula seq[i].2, hβ i hlt, ?_⟩
      rcases hseq i hlt with ⟨τ, hτ, heq⟩ | hlog |
        ⟨j₁, j₂, k, α, β, h1, h2, h3⟩ | ⟨j, k, α, h1, h2⟩ | ⟨j, k, α, h1, h2⟩
      · have h0 : seq[i].1 = 0 := by rw [heq]
        have hτe : encodeBoundedFormula seq[i].2 = encodeSentence τ := by
          cases hseqi : seq[i] with
          | mk ki φi =>
            rw [hseqi] at heq
            injection heq with hki hφi
            subst hki
            exact congrArg encodeBoundedFormula (eq_of_heq hφi)
        exact Or.inl ⟨h0, (P.realize_axiomFormula_iff _).mpr ⟨τ, hτ, hτe.symm⟩⟩
      · exact Or.inr (Or.inl ⟨seq[i].2, hlog, rfl⟩)
      · refine Or.inr (Or.inr (Or.inr
          (Or.inl ⟨j₁.val, j₁.isLt, j₂.val, j₂.isLt, encodeBoundedFormula α,
          ?_, ?_⟩)))
        · rw [hβ j₁.val (j₁.isLt.trans hlt), h1, h3]; rfl
        · rw [hβ j₂.val (j₂.isLt.trans hlt), h2, h3]
      · refine Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨j.val, j.isLt, encodeBoundedFormula α, ?_, ?_⟩))))
        · rw [hβ j.val (j.isLt.trans hlt), h1, h2]
        · rw [h2]; rfl
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨j.val, j.isLt, k, encodeBoundedFormula α, ?_, ?_, impShiftFormula_of_shiftFormulaCode
              ?_⟩))))
        · rw [hβ j.val (j.isLt.trans hlt), h1]
        · rw [h2]
        · rw [h2, realize_shiftFormulaCodeFormula_iff]
          exact shiftFormulaCode_encodeBoundedFormula_weakenLast α

/-- Over `ℕ`, `P.provFormula` defines exact semantic entailment `P.theory ⊨ᵇ σ`. -/
theorem realize_provFormula_iff_models (P : ArithTheoryPresentation)
    (σ : Language.arithmetic.Sentence) :
    P.provFormula.Realize Empty.elim ![encodeSentence σ] ↔ P.theory ⊨ᵇ σ := by
  rw [realize_provFormula_iff, hilbertProves_iff_models]

/-- Over `ℕ`, `P.conSentence` holds iff `IsSyntacticallyConsistent P.theory`. -/
@[simp, grind =]
theorem realize_conSentence_iff (P : ArithTheoryPresentation) :
    (ℕ ⊨ P.conSentence) ↔ IsSyntacticallyConsistent P.theory := by
  rw [conSentence, Sentence.realize_not, realize_substNumeral_nat_iff,
    botCode_eq_encodeSentence_bot, realize_provFormula_iff, isSyntacticallyConsistent_iff]

/-- Over `ℕ`, `P.conSentence` holds iff `P.theory.IsSatisfiable`. -/
theorem realize_conSentence_iff_isSatisfiable (P : ArithTheoryPresentation) :
    (ℕ ⊨ P.conSentence) ↔ P.theory.IsSatisfiable := by
  rw [realize_conSentence_iff, isSyntacticallyConsistent_iff_isSatisfiable]

/-- Exact correspondence between `P.conAddCodeFormula` at `encodeSentence σ` and
`(P.addSentence σ).conSentence` in every compatible model `M ⊨ peanoTheory`. -/
theorem realize_conAddCodeFormula_natCast_iff {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    (σ : Language.arithmetic.Sentence) :
    P.conAddCodeFormula.Realize Empty.elim ![(encodeSentence σ : M)] ↔
      M ⊨ P.conAddSentence σ := by
  simp only [conAddCodeFormula, conAddSentence, conSentence, Sentence.realize_not,
    realize_substNumeral_iff, provFormula, BoundedFormula.realize_not, BoundedFormula.realize_ex,
    realize_subst3_M, realize_natCast, realize_bvar_M, fin_snoc_1,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  refine not_congr (exists_congr fun p ↦ ?_)
  rw [realize_prfAddCodeFormula_M, prfFormula, realize_prfFormulaOf_M]
  refine exists_congr fun L ↦ and_congr Iff.rfl (exists_congr fun c ↦ and_congr Iff.rfl
    (and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun i _ ↦
      exists_congr fun e ↦ exists_congr fun k ↦ exists_congr fun f ↦
      and_congr Iff.rfl (and_congr Iff.rfl ?_)))))
  rw [realize_prfStepWith_M]
  simp only [realize_axiomFormula_addSentence]

end ExactnessNat

/-! ### 4. HBL Derivability Conditions 1 & 2 and Monotonicity -/

section HBLAndMono

/-- **HBL Derivability Condition 1**: if `P.theory ⊨ᵇ σ`, then
`peanoTheory ⊨ᵇ substNumeral P.provFormula (encodeSentence σ)`. -/
theorem models_provFormula_of_models {P : ArithTheoryPresentation}
    {σ : Language.arithmetic.Sentence} (h : P.theory ⊨ᵇ σ) :
    peanoTheory ⊨ᵇ substNumeral P.provFormula (encodeSentence σ) :=
  Theory.models_sentence_iff.mpr fun _ ↦
    models_of_isOrderSigma1 (isOrderSigma1_substNumeral P.isOrderSigma1_provFormula _)
      ((realize_substNumeral_nat_iff _ _).mpr ((P.realize_provFormula_iff_models σ).mpr h))

/-- Index-shifting invariance of `prfMPStepFormula`. -/
theorem prfMPStepFormula_shift {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {c₁ c₂ : M} {shift bound : M}
    (hagree : ∀ j ≤ bound, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
      betaFormula.Realize Empty.elim ![c₂, shift + j, e])
    {i k f : M} (hi : i ≤ bound) (hst : prfMPStepFormula.Realize Empty.elim ![c₁, i, k, f]) :
    prfMPStepFormula.Realize Empty.elim ![c₂, shift + i, k, f] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨j₁, hj₁, j₂, hj₂, e₁, e₂, a, b, hp1, hp2, hβ1, hβ2, himp⟩ :=
    (realize_prfMPStepFormula_M c₁ i k f).mp hst
  exact (realize_prfMPStepFormula_M c₂ (shift + i) k f).mpr
    ⟨shift + j₁, add_lt_add_right hj₁ shift, shift + j₂, add_lt_add_right hj₂ shift,
      e₁, e₂, a, b, hp1, hp2, hagree j₁ (hj₁.le.trans hi) e₁ hβ1,
      hagree j₂ (hj₂.le.trans hi) e₂ hβ2, himp⟩

/-- Index-shifting invariance of `prfGenStepFormula`. -/
theorem prfGenStepFormula_shift {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {c₁ c₂ : M} {shift bound : M}
    (hagree : ∀ j ≤ bound, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
      betaFormula.Realize Empty.elim ![c₂, shift + j, e])
    {i k f : M} (hi : i ≤ bound) (hst : prfGenStepFormula.Realize Empty.elim ![c₁, i, k, f]) :
    prfGenStepFormula.Realize Empty.elim ![c₂, shift + i, k, f] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨j, hj, a, e, hp, hβj, h4⟩ := (realize_prfGenStepFormula_M c₁ i k f).mp hst
  exact (realize_prfGenStepFormula_M c₂ (shift + i) k f).mpr
    ⟨shift + j, add_lt_add_right hj shift, a, e, hp, hagree j (hj.le.trans hi) e hβj, h4⟩

/-- Index-shifting invariance of `prfWeakenStepFormula`. -/
theorem prfWeakenStepFormula_shift {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory] {c₁ c₂ : M} {shift bound : M}
    (hagree : ∀ j ≤ bound, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
      betaFormula.Realize Empty.elim ![c₂, shift + j, e])
    {i k f : M} (hi : i ≤ bound) (hst : prfWeakenStepFormula.Realize Empty.elim ![c₁, i, k, f]) :
    prfWeakenStepFormula.Realize Empty.elim ![c₂, shift + i, k, f] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  obtain ⟨j, hj, k', a, e, hp, hβj, hk, hsh⟩ := (realize_prfWeakenStepFormula_M c₁ i k f).mp hst
  exact (realize_prfWeakenStepFormula_M c₂ (shift + i) k f).mpr
    ⟨shift + j, add_lt_add_right hj shift, k', a, e, hp, hagree j (hj.le.trans hi) e hβj, hk, hsh⟩

/-- Index-shifting invariance of `prfStepWith`. -/
theorem prfStepWith_shift {M : Type*} [CommSemiring M] [LinearOrder M]
    [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {axF : Language.arithmetic.BoundedFormula Empty 1} {c₁ c₂ : M} {shift bound : M}
    (hagree : ∀ j ≤ bound, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
      betaFormula.Realize Empty.elim ![c₂, shift + j, e])
    {i k f : M} (hi : i ≤ bound) (hst : (prfStepWith axF).Realize Empty.elim ![c₁, i, k, f]) :
    (prfStepWith axF).Realize Empty.elim ![c₂, shift + i, k, f] := by
  rw [realize_prfStepWith_M] at hst ⊢
  rcases hst with h1 | h2 | hcore | h3 | h4 | h5
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl hcore))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (prfMPStepFormula_shift hagree hi h3))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (prfGenStepFormula_shift hagree hi h4)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (prfWeakenStepFormula_shift hagree hi h5)))))

/-- In any compatible `M ⊨ peanoTheory`, `P.provFormula` is closed under formalized modus ponens
(**HBL Derivability Condition 2**). -/
theorem realize_provFormula_mp {P : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M] [M ⊨ peanoTheory]
    {a b ab : M} (himp : impCodeFormula.Realize Empty.elim ![a, b, ab])
    (h1 : P.provFormula.Realize Empty.elim ![ab])
    (h2 : P.provFormula.Realize Empty.elim ![a]) :
    P.provFormula.Realize Empty.elim ![b] := by
  obtain ⟨_, _, ⟨_⟩⟩ := models_paMinusTheory_iff.mp (inferInstance : M ⊨ paMinusTheory)
  rw [provFormula, BoundedFormula.realize_ex] at h1 h2 ⊢
  obtain ⟨p₁, hp₁⟩ := h1; obtain ⟨p₂, hp₂⟩ := h2
  rw [fin_snoc_1] at hp₁ hp₂
  rw [prfFormula, realize_prfFormulaOf_M] at hp₁ hp₂
  obtain ⟨L₁, _, c₁, _, _, ⟨eL₁, h0₁, hβL₁⟩, hsteps₁⟩ := hp₁
  obtain ⟨L₂, _, c₂, _, _, ⟨eL₂, h0₂, hβL₂⟩, hsteps₂⟩ := hp₂
  let N₁ : M := L₁ + 1
  let N₂ : M := N₁ + L₂ + 1
  obtain ⟨eB, heB, _⟩ := existsUnique_pairFormula_of_models_peanoTheory (0 : M) b
  let φ : Language.arithmetic.BoundedFormula Empty 5 :=
    Term.le (L := Language.arithmetic) (&4) (&1) ⟹
      ∃' (bdAllLe (&0) (∀' (betaFormula.substBound ![&2, &6, &7] ⟹
            betaFormula.substBound ![&5, &6, &7])) ⊓
          bdAllLe (&4) (∀' (betaFormula.substBound ![&3, &6, &7] ⟹
            betaFormula.substBound ![&5, &0 + 1 + &6, &7])))
  have hφ : ∀ k : M, φ.Realize Empty.elim (Fin.snoc ![L₁, L₂, c₁, c₂] k) ↔
      k ≤ L₂ → ∃ d : M,
        (∀ i ≤ L₁, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, i, e] →
          betaFormula.Realize Empty.elim ![d, i, e]) ∧
        (∀ i ≤ k, ∀ e : M, betaFormula.Realize Empty.elim ![c₂, i, e] →
          betaFormula.Realize Empty.elim ![d, L₁ + 1 + i, e]) := by
    intro k
    simp only [φ, BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_bdAllLe, BoundedFormula.realize_all, realize_subst3_M, Term.realize_le,
      realize_add, realize_one, realize_bvar_M, fin_snoc_4, fin_snoc_5, fin_snoc_6, fin_snoc_7,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_four]
    rfl
  have hbase : φ.Realize Empty.elim (Fin.snoc ![L₁, L₂, c₁, c₂] 0) := (hφ 0).mpr fun _ ↦ by
    obtain ⟨v₀, hv₀, _⟩ := existsUnique_betaFormula_of_models_peanoTheory c₂ 0
    obtain ⟨d, hd_pres, hd_at⟩ := exists_betaFormula_extend_of_models_peanoTheory c₁ N₁ v₀
    refine ⟨d, fun i hi e he ↦ (hd_pres i (lt_of_le_of_lt hi (lt_add_of_pos_right L₁ zero_lt_one))
      e).mpr he, fun i hi e he ↦ ?_⟩
    have hi0 : i = 0 := le_antisymm hi zero_le
    subst hi0
    rw [add_zero]
    exact (unique_eq_of_existsUnique (existsUnique_betaFormula_of_models_peanoTheory c₂ 0)
      he hv₀) ▸ hd_at
  have hstep_ind : ∀ k : M, φ.Realize Empty.elim (Fin.snoc ![L₁, L₂, c₁, c₂] k) →
      φ.Realize Empty.elim (Fin.snoc ![L₁, L₂, c₁, c₂] (k + 1)) := by
    intro k hk
    refine (hφ (k + 1)).mpr fun hk1 ↦ ?_
    have hk_le : k ≤ L₂ := (le_self_add : k ≤ k + 1).trans hk1
    obtain ⟨d, hd₁, hd₂⟩ := (hφ k).mp hk hk_le
    obtain ⟨vk, hvk, _⟩ := existsUnique_betaFormula_of_models_peanoTheory c₂ (k + 1)
    obtain ⟨d', hd'_pres, hd'_at⟩ :=
      exists_betaFormula_extend_of_models_peanoTheory d (N₁ + (k + 1)) vk
    refine ⟨d', fun i hi e he ↦ ?_, fun i hi e he ↦ ?_⟩
    · have hlt : i < N₁ + (k + 1) :=
        lt_of_le_of_lt (hi.trans (le_self_add : L₁ ≤ N₁))
          (lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos zero_le zero_lt_one))
      exact (hd'_pres i hlt e).mpr (hd₁ i hi e he)
    · rcases lt_or_eq_of_le hi with hlt | rfl
      · have hile : i ≤ k := Order.lt_add_one_iff.mp hlt
        have hlt2 : N₁ + i < N₁ + (k + 1) := add_lt_add_right (lt_of_le_of_lt hile
          (lt_add_of_pos_right k zero_lt_one)) N₁
        exact (hd'_pres (N₁ + i) hlt2 e).mpr (hd₂ i hile e he)
      · exact (unique_eq_of_existsUnique (existsUnique_betaFormula_of_models_peanoTheory c₂ (k + 1))
          he hvk) ▸ hd'_at
  obtain ⟨c', hc'₁, hc'₂⟩ := (hφ L₂).mp (pa_induction φ ![L₁, L₂, c₁, c₂] hbase hstep_ind L₂) le_rfl
  obtain ⟨c, hc_pres, hc_at⟩ := exists_betaFormula_extend_of_models_peanoTheory c' N₂ eB
  obtain ⟨p, hp, _⟩ := existsUnique_pairFormula_of_models_peanoTheory N₂ c
  refine ⟨p, ?_⟩
  rw [fin_snoc_1, prfFormula, realize_prfFormulaOf_M]
  refine ⟨N₂, (pairFormula_le_of_models_peanoTheory hp).1,
    c, (pairFormula_le_of_models_peanoTheory hp).2, hp, ⟨eB, heB, hc_at⟩, fun i hi ↦ ?_⟩
  have hagree₁ : ∀ j ≤ L₁, ∀ e : M, betaFormula.Realize Empty.elim ![c₁, j, e] →
      betaFormula.Realize Empty.elim ![c, 0 + j, e] := fun j hj e he ↦ by
    rw [zero_add]
    exact (hc_pres j (lt_of_le_of_lt (hj.trans (le_self_add : L₁ ≤ N₁))
      (lt_of_le_of_lt le_self_add (lt_add_of_pos_right _ zero_lt_one))) e).mpr (hc'₁ j hj e he)
  have hagree₂ : ∀ j ≤ L₂, ∀ e : M, betaFormula.Realize Empty.elim ![c₂, j, e] →
      betaFormula.Realize Empty.elim ![c, N₁ + j, e] := fun j hj e he ↦
    (hc_pres (N₁ + j) (lt_of_le_of_lt (add_le_add_right hj N₁)
      (lt_add_of_pos_right _ zero_lt_one)) e).mpr (hc'₂ j hj e he)
  rcases lt_or_eq_of_le hi with hlt | rfl
  · have hi' : i ≤ N₁ + L₂ := Order.lt_add_one_iff.mp hlt
    rcases lt_or_ge i N₁ with hlt1 | hge1
    · have hi1 : i ≤ L₁ := Order.lt_add_one_iff.mp hlt1
      obtain ⟨e, k, f, hpkf, hβi, hst⟩ := hsteps₁ i hi1
      refine ⟨e, k, f, hpkf, ?_, ?_⟩
      · simpa only [zero_add] using hagree₁ i hi1 e hβi
      · simpa only [zero_add] using prfStepWith_shift hagree₁ hi1 hst
    · obtain ⟨j, hj⟩ := exists_add_of_le hge1
      have hjL : j ≤ L₂ := by rw [hj] at hi'; exact (add_le_add_iff_left N₁).mp hi'
      obtain ⟨e, k, f, hpkf, hβj, hst⟩ := hsteps₂ j hjL
      subst hj
      exact ⟨e, k, f, hpkf, hagree₂ j hjL e hβj, prfStepWith_shift hagree₂ hjL hst⟩
  · refine ⟨eB, 0, b, heB, hc_at,
      (realize_prfStepWith_M _ _ _ _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))⟩
    refine (realize_prfMPStepFormula_M c N₂ 0 b).mpr
      ⟨L₁, lt_of_le_of_lt (le_self_add.trans le_self_add) (lt_add_of_pos_right _ zero_lt_one),
       N₁ + L₂, lt_add_of_pos_right _ zero_lt_one, eL₁, eL₂, a, ab, h0₁, h0₂, ?_, ?_, himp⟩
    · simpa only [zero_add] using hagree₁ L₁ le_rfl eL₁ hβL₁
    · exact hagree₂ L₂ le_rfl eL₂ hβL₂

/-- **HBL Derivability Condition 2 (sentence form)**: in every compatible `M ⊨ peanoTheory`,
`M ⊨ Prov_P(⌈σ ⟹ τ⌉) → M ⊨ Prov_P(⌈σ⌉) → M ⊨ Prov_P(⌈τ⌉)`. -/
theorem models_provFormula_mp {P : ArithTheoryPresentation}
    {σ τ : Language.arithmetic.Sentence} :
    peanoTheory ⊨ᵇ
      (substNumeral P.provFormula (encodeSentence (σ ⟹ τ)) ⟹
        substNumeral P.provFormula (encodeSentence σ) ⟹
        substNumeral P.provFormula (encodeSentence τ)) :=
  peanoTheory_models_of_compatible fun M _ _ _ _ ↦ by
    simp only [Sentence.realize_imp, realize_substNumeral_iff]
    intro h1 h2
    have himp : impCodeFormula.Realize Empty.elim
        ![(encodeSentence σ : M), (encodeSentence τ : M), (encodeSentence (σ ⟹ τ) : M)] := by
      have h := realize_isOrderSigma1_of_nat (M := M) isOrderDelta0_impCodeFormula.isOrderSigma1
        ((realize_impCodeFormula_iff (encodeSentence σ) (encodeSentence τ)
          (encodeSentence (σ ⟹ τ))).mpr rfl)
      have he1 : standardEmbedding M ∘ Empty.elim = Empty.elim := funext fun e ↦ e.elim
      have he2 : standardEmbedding M ∘ ![encodeSentence σ, encodeSentence τ,
          encodeSentence (σ ⟹ τ)] = ![(encodeSentence σ : M), (encodeSentence τ : M),
          (encodeSentence (σ ⟹ τ) : M)] := by ext i; fin_cases i <;> simp
      rwa [he1, he2] at h
    exact P.realize_provFormula_mp himp h1 h2

/-- Pointwise monotonicity of `prfFormula` in any compatible `M ⊨ peanoTheory`: if every
`P₁`-axiom in `M` is a `P₂`-axiom in `M`, then every `P₁`-proof in `M` is a `P₂`-proof in `M`. -/
theorem realize_prfFormula_mono {P₁ P₂ : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    (hmono : ∀ f : M, P₁.axiomFormula.Realize Empty.elim ![f] →
      P₂.axiomFormula.Realize Empty.elim ![f])
    {x p : M} (hp : P₁.prfFormula.Realize Empty.elim ![x, p]) :
    P₂.prfFormula.Realize Empty.elim ![x, p] := by
  rw [prfFormula, realize_prfFormulaOf_M] at hp ⊢
  obtain ⟨L, hLp, c, hcp, hpair, hlast, hsteps⟩ := hp
  refine ⟨L, hLp, c, hcp, hpair, hlast, fun i hi ↦ ?_⟩
  obtain ⟨e, k, f, hpkf, hβi, hst⟩ := hsteps i hi
  refine ⟨e, k, f, hpkf, hβi, ?_⟩
  rw [realize_prfStepWith_M] at hst ⊢
  rcases hst with ⟨hk, hax⟩ | hrest
  · exact Or.inl ⟨hk, hmono f hax⟩
  · exact Or.inr hrest

/-- Monotonicity of `provFormula` in any compatible `M ⊨ peanoTheory`. -/
theorem realize_provFormula_mono {P₁ P₂ : ArithTheoryPresentation}
    {M : Type*} [CommSemiring M] [LinearOrder M] [CompatibleArithmetic M]
    (hmono : ∀ f : M, P₁.axiomFormula.Realize Empty.elim ![f] →
      P₂.axiomFormula.Realize Empty.elim ![f])
    {x : M} (h : P₁.provFormula.Realize Empty.elim ![x]) :
    P₂.provFormula.Realize Empty.elim ![x] := by
  rw [provFormula, BoundedFormula.realize_ex] at h ⊢
  obtain ⟨p, hp⟩ := h; rw [fin_snoc_1] at hp
  exact ⟨p, by rw [fin_snoc_1]; exact realize_prfFormula_mono hmono hp⟩

/-- **Monotonicity of provability in $\mathsf{PA}$**: if
`peanoTheory ⊨ᵇ ∀' (P₁.axiomFormula ⟹ P₂.axiomFormula)`, then
`peanoTheory ⊨ᵇ ∀' (P₁.provFormula ⟹ P₂.provFormula)`. -/
theorem models_provFormula_mono {P₁ P₂ : ArithTheoryPresentation}
    (hsub : peanoTheory ⊨ᵇ ∀' (P₁.axiomFormula ⟹ P₂.axiomFormula)) :
    peanoTheory ⊨ᵇ ∀' (P₁.provFormula ⟹ P₂.provFormula) :=
  peanoTheory_models_of_compatible fun M _ _ _ _ ↦ by
    rw [realize_all1_M]; intro x; rw [BoundedFormula.realize_imp]
    have hM : ∀ f : M, P₁.axiomFormula.Realize Empty.elim ![f] →
        P₂.axiomFormula.Realize Empty.elim ![f] := fun f ↦
      (BoundedFormula.realize_imp.mp ((realize_all1_M _).mp (hsub.realize_sentence M) f))
    exact realize_provFormula_mono hM

/-- **Monotonicity of consistency in $\mathsf{PA}$**: if
`peanoTheory ⊨ᵇ ∀' (P₁.axiomFormula ⟹ P₂.axiomFormula)`, then
`peanoTheory ⊨ᵇ P₂.conSentence ⟹ P₁.conSentence`. -/
theorem models_conSentence_mono {P₁ P₂ : ArithTheoryPresentation}
    (hsub : peanoTheory ⊨ᵇ ∀' (P₁.axiomFormula ⟹ P₂.axiomFormula)) :
    peanoTheory ⊨ᵇ (P₂.conSentence ⟹ P₁.conSentence) :=
  peanoTheory_models_of_compatible fun M _ _ _ _ ↦ by
    simp only [conSentence, Sentence.realize_imp, Sentence.realize_not, realize_substNumeral_iff]
    intro hcon h1
    have hM := (realize_all1_M _).mp ((models_provFormula_mono hsub).realize_sentence M)
      (botCode : M)
    exact hcon (BoundedFormula.realize_imp.mp hM h1)

end HBLAndMono

/-- Definitional equation unfolding `addCodeAxiomFormula`. -/
theorem addCodeAxiomFormula_def (P : ArithTheoryPresentation) :
    P.addCodeAxiomFormula = P.axiomFormula.substBound ![&1] ⊔ (&1 =' &0) := rfl

/-- Definitional equation unfolding `prfFormula`. -/
theorem prfFormula_def (P : ArithTheoryPresentation) :
    P.prfFormula = prfFormulaOf P.axiomFormula := rfl

/-- Definitional equation unfolding `provFormula`. -/
theorem provFormula_def (P : ArithTheoryPresentation) :
    P.provFormula = ∃' P.prfFormula := rfl

/-- Definitional equation unfolding `conAddSentence`. -/
theorem conAddSentence_def (P : ArithTheoryPresentation) (σ : Language.arithmetic.Sentence) :
    P.conAddSentence σ = (P.addSentence σ).conSentence := rfl

/-- Definitional equation unfolding `conAddCodeFormula`. -/
theorem conAddCodeFormula_def (P : ArithTheoryPresentation) :
    P.conAddCodeFormula =
      ∼(∃' (P.prfAddCodeFormula.substBound ![&0, (botCode : Language.arithmetic.Term _), &1])) :=
  rfl

end ArithTheoryPresentation

/-- `ArithTheoryPresentation` has distinct presentations (`peanoPresentation` vs adding `⊥`). -/
instance instNontrivialArithTheoryPresentation : Nontrivial ArithTheoryPresentation := by
  refine ⟨peanoPresentation, peanoPresentation.addSentence ⊥, fun h ↦ ?_⟩
  have hbot : (⊥ : Language.arithmetic.Sentence) ∈ peanoTheory := by
    have ht : peanoPresentation.theory = (peanoPresentation.addSentence ⊥).theory :=
      congrArg ArithTheoryPresentation.theory h
    change (⊥ : Language.arithmetic.Sentence) ∈ peanoPresentation.theory
    rw [ht]; exact Set.mem_insert _ _
  have hsat := Theory.realize_sentence_of_mem peanoTheory hbot (M := ℕ)
  exact BoundedFormula.realize_bot.mp hsat

/-- Positive provability witness: the empty theory in `Language.arithmetic` proves `⊤`. -/
theorem hilbertProves_empty_top :
    HilbertProves (∅ : Language.arithmetic.Theory) (⊤ : Language.arithmetic.Sentence) :=
  HilbertProves.id ⊥

/-- Negative provability witness: the empty theory in `Language.arithmetic` does not prove `⊥`. -/
theorem not_hilbertProves_empty_bot :
    ¬ HilbertProves (∅ : Language.arithmetic.Theory) (⊥ : Language.arithmetic.Sentence) :=
  PaperLib.FirstOrder.Language.Theory.IsSatisfiable.isSyntacticallyConsistent
    (Theory.isSatisfiable_empty Language.arithmetic)

/-- Positive syntactic-consistency witness: first-order Peano arithmetic `peanoTheory` is
syntactically consistent (witnessed by the standard model `ℕ`). -/
theorem peanoTheory_isSyntacticallyConsistent : IsSyntacticallyConsistent peanoTheory :=
  PaperLib.FirstOrder.Language.Theory.IsSatisfiable.isSyntacticallyConsistent
    (Theory.Model.isSatisfiable (T := peanoTheory) ℕ)

/-- Negative syntactic-consistency witness: `{⊥}` in `Language.arithmetic` is inconsistent. -/
theorem not_isSyntacticallyConsistent_singleton_bot :
    ¬ IsSyntacticallyConsistent
        ({(⊥ : Language.arithmetic.Sentence)} : Language.arithmetic.Theory) :=
  fun h ↦ h (.ax (Set.mem_singleton _))

/-- Positive witness for `IsLogicalAxiom`: `⊥ ⟹ ⊥ ⟹ ⊥` is a `propK` logical axiom in
`Language.arithmetic`. -/
theorem isLogicalAxiom_propK_bot_arithmetic :
    IsLogicalAxiom ((⊥ : Language.arithmetic.Sentence) ⟹ ⊥ ⟹ ⊥) := .propK ⊥ ⊥

/-- Negative witness for `IsLogicalAxiom`: `⊥` is not a logical axiom in `Language.arithmetic`. -/
theorem not_isLogicalAxiom_bot_arithmetic :
    ¬ IsLogicalAxiom (⊥ : Language.arithmetic.Sentence) :=
  fun h ↦ h.realize (M := ℕ) finZeroElim

end FirstOrder.Arithmetic
