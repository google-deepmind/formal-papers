module

public import PaperLib.ModelTheory.Algebra.IsRealClosed.Defs
public import PaperLib.ModelTheory.Decidability.EffectiveSyntax
public import PaperLib.ModelTheory.Decidability.ProofSystem

/-!
# Computable Real Closed Field Proof Calculus and Syntax Decoding

This module formalizes a computable Hilbert-style proof calculus and effective Gödel syntax
decoders for the first-order theory `FirstOrder.Language.Theory.RCF` of real closed ordered fields
in the ordered-ring language `Language.ring.sum Language.order` under standard Lean axioms.

## Main declarations

- **Computable odd-degree monic polynomial sentences**: `FirstOrder.OrderedRing.ringPowTerm`,
  `FirstOrder.OrderedRing.computablePolySum`, `FirstOrder.OrderedRing.computableMonicPolyTerm`,
  `FirstOrder.OrderedRing.rcfOddMonicSentence`,
  `FirstOrder.OrderedRing.realize_rcfOddMonicSentence_iff`.
- **Computable `RCF` axiomatization**: `FirstOrder.OrderedRing.RCFAxiom`,
  `FirstOrder.OrderedRing.instEncodableRCFAxiom`,
  `FirstOrder.OrderedRing.instDecidableEqRCFAxiom`, `FirstOrder.OrderedRing.RCFAxiom.toSentence`,
  `FirstOrder.OrderedRing.computableRCFTheory`,
  `FirstOrder.OrderedRing.RCFAxiom.toSentence_mem_computableRCF`,
  `FirstOrder.OrderedRing.exists_rcfAxiom_of_mem_computableRCF`,
  `FirstOrder.OrderedRing.models_computableRCFTheory_iff_models_RCF`,
  `FirstOrder.OrderedRing.computableRCFTheory_provable_iff_RCF`.
- **Computable syntax decoders**: `FirstOrder.OrderedRing.decodeRCFFunc`,
  `FirstOrder.OrderedRing.decodeRCFRel`, `FirstOrder.OrderedRing.decodeRCFTerm`,
  `FirstOrder.OrderedRing.decodeRCFFormula`, together with round-trip and injectivity inversions.
- **Computable proof trees and verification**: `FirstOrder.OrderedRing.RCFDer`,
  `FirstOrder.OrderedRing.encodeRCFDer`, `FirstOrder.OrderedRing.decodeRCFDer`,
  `FirstOrder.OrderedRing.instEncodableRCFDer`, `FirstOrder.OrderedRing.instDecidableEqRCFDer`,
  `FirstOrder.OrderedRing.RCFDer.check`, `FirstOrder.OrderedRing.RCFDer.provable_of_check`,
  `FirstOrder.OrderedRing.exists_rcfDer_of_computable_provable`,
  `FirstOrder.OrderedRing.exists_rcfDer_of_provable`.
- **Positive and negative witnesses**: `FirstOrder.OrderedRing.rcfDer_check_gen_eqRefl_witness`,
  `FirstOrder.OrderedRing.rcf_provable_all_eq_self_witness`,
  `FirstOrder.OrderedRing.decodeRCFTerm_var_zero_witness`,
  `FirstOrder.OrderedRing.rcfDer_check_gen_ax_none_witness`,
  `FirstOrder.OrderedRing.decodeRCFFunc_five_zero_none_witness`,
  `FirstOrder.OrderedRing.decodeRCFRel_zero_zero_none_witness`.
-/

public section

namespace FirstOrder.OrderedRing

open FirstOrder FirstOrder.Language Polynomial BoundedFormula

/-! ### 1. Computable Polynomial Terms and RCF Axiomatization -/

section OddMonicAndAxioms

/-- Computable `m`-th power `t ^ m` in `Language.ring.Term α`. -/
def ringPowTerm {α : Type*} (t : Language.ring.Term α) : ℕ → Language.ring.Term α
  | 0 => 1
  | m + 1 => ringPowTerm t m * t

/-- Base case of `ringPowTerm` at exponent `0`. -/
@[simp] theorem ringPowTerm_zero {α : Type*} (t : Language.ring.Term α) :
    ringPowTerm t 0 = 1 := by rfl

/-- Step equation of `ringPowTerm` at `m + 1`. -/
@[simp] theorem ringPowTerm_succ {α : Type*} (t : Language.ring.Term α) (m : ℕ) :
    ringPowTerm t (m + 1) = ringPowTerm t m * t := by rfl

/-- Realization of `ringPowTerm t m` in a compatible ring equals `(t.realize v) ^ m`. -/
@[simp] theorem realize_ringPowTerm {R : Type*} [Ring R] [FirstOrder.Ring.CompatibleRing R]
    {α : Type*} (v : α → R) (t : Language.ring.Term α) :
    ∀ m : ℕ, (ringPowTerm t m).realize v = (t.realize v) ^ m
  | 0 => by simp
  | m + 1 => by simp [realize_ringPowTerm v t m, pow_succ]

/-- Computable partial sum `∑_{i < min m n} c_i * x ^ i` in
`Language.ring.Term (Empty ⊕ Fin (n + 1))`. -/
def computablePolySum (n : ℕ) : ℕ → Language.ring.Term (Empty ⊕ Fin (n + 1))
  | 0 => 0
  | m + 1 =>
    if h : m < n then
      computablePolySum n m +
        Term.var (.inr ⟨m, by omega⟩) * ringPowTerm (Term.var (.inr (Fin.last n))) m
    else computablePolySum n m

/-- Base case of `computablePolySum` at `0`. -/
@[simp] theorem computablePolySum_zero (n : ℕ) : computablePolySum n 0 = 0 := by rfl

/-- Step equation of `computablePolySum n (m + 1)` when `m < n`. -/
@[simp] theorem computablePolySum_succ_of_lt {n m : ℕ} (h : m < n) :
    computablePolySum n (m + 1) =
      computablePolySum n m +
        Term.var (.inr ⟨m, Nat.lt_succ_of_lt h⟩) *
          ringPowTerm (Term.var (.inr (Fin.last n))) m := by
  simp [computablePolySum, h]

/-- Step equation of `computablePolySum n (m + 1)` when `¬ m < n`. -/
@[simp] theorem computablePolySum_succ_of_not_lt {n m : ℕ} (h : ¬ m < n) :
    computablePolySum n (m + 1) = computablePolySum n m := by
  simp [computablePolySum, h]

/-- General step equation of `computablePolySum` at `m + 1`. -/
theorem computablePolySum_succ (n m : ℕ) :
    computablePolySum n (m + 1) =
      if h : m < n then
        computablePolySum n m +
          Term.var (.inr ⟨m, by omega⟩) * ringPowTerm (Term.var (.inr (Fin.last n))) m
      else computablePolySum n m := by rfl

private lemma realize_computablePolySum {R : Type*} [CommRing R]
    [FirstOrder.Ring.CompatibleRing R] {n : ℕ} (v : Fin (n + 1) → R) :
    ∀ (m : ℕ) (_ : m ≤ n), (computablePolySum n m).realize (Sum.elim Empty.elim v) =
      ∑ i : Fin m, v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ * v (Fin.last n) ^ (i : ℕ)
  | 0, _ => by simp
  | m + 1, hm => by
    rw [computablePolySum]; split_ifs with h
    · rw [FirstOrder.Ring.realize_add, FirstOrder.Ring.realize_mul, realize_ringPowTerm,
        realize_computablePolySum v m (by omega), Fin.sum_univ_castSucc]
      simp [Term.realize_var]
    · omega

/-- Computable generic monic polynomial term `x ^ n + ∑_{i < n} c_i * x ^ i` in
`Language.ring.Term (Empty ⊕ Fin (n + 1))`. -/
def computableMonicPolyTerm (n : ℕ) : Language.ring.Term (Empty ⊕ Fin (n + 1)) :=
  ringPowTerm (Term.var (.inr (Fin.last n))) n + computablePolySum n n

/-- Definitional equation for `computableMonicPolyTerm`. -/
theorem computableMonicPolyTerm_def (n : ℕ) :
    computableMonicPolyTerm n =
      ringPowTerm (Term.var (.inr (Fin.last n))) n + computablePolySum n n := by rfl

private lemma realize_computableMonicPolyTerm_eq {R : Type*} [CommRing R] [Nontrivial R]
    [FirstOrder.Ring.CompatibleRing R] {n : ℕ} (v : Fin (n + 1) → R) :
    (computableMonicPolyTerm n).realize (Sum.elim Empty.elim v) =
      (((Polynomial.monicEquivDegreeLT n).trans
        (Polynomial.degreeLTEquiv R n).toEquiv).symm (v ∘ Fin.castSucc)).val.eval
          (v (Fin.last n)) := by
  rw [← FirstOrder.Field.lift_genericMonicPoly]
  simp [computableMonicPolyTerm, FirstOrder.Field.genericMonicPoly,
    FirstOrder.Ring.realize_add, realize_ringPowTerm, realize_computablePolySum v n le_rfl,
    Term.realize_var, Fin.castSucc, Fin.castAdd]; rfl

/-- Computable sentence in `Language.ring.sum Language.order` asserting that every monic
polynomial of odd degree `2 * k + 1` has a root. -/
def rcfOddMonicSentence (k : ℕ) : (Language.ring.sum Language.order).Sentence :=
  (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onSentence
    (∃' (computableMonicPolyTerm (2 * k + 1) =' 0)).alls

/-- Definitional equation for `rcfOddMonicSentence`. -/
theorem rcfOddMonicSentence_def (k : ℕ) :
    rcfOddMonicSentence k =
      (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onSentence
        (∃' (computableMonicPolyTerm (2 * k + 1) =' 0)).alls := by rfl

/-- `rcfOddMonicSentence k` realizes to the exact odd-degree monic root property matching
`FirstOrder.OrderedRing.realize_oddMonicPolyHasRoot_iff`. -/
theorem realize_rcfOddMonicSentence_iff {R : Type*} [Field R] [FirstOrder.Ring.CompatibleRing R]
    [Language.order.Structure R] (k : ℕ) :
    R ⊨ rcfOddMonicSentence k ↔
      ∀ p : {p : R[X] // p.Monic ∧ p.natDegree = 2 * k + 1}, ∃ x : R, p.val.eval x = 0 := by
  rw [rcfOddMonicSentence, LHom.realize_onSentence,
    Equiv.forall_congr_left ((Polynomial.monicEquivDegreeLT (2 * k + 1)).trans
      (Polynomial.degreeLTEquiv R (2 * k + 1)).toEquiv)]
  simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_ex,
    BoundedFormula.realize_bdEqual, FirstOrder.Ring.realize_zero]
  refine forall_congr' fun c ↦ exists_congr fun x ↦ ?_
  rw [Subsingleton.elim (default : Empty → R) Empty.elim, realize_computableMonicPolyTerm_eq]
  have hc : Fin.snoc c x ∘ Fin.castSucc = c := by ext i; simp
  simp [hc]

/-- Explicit axiom codes for the computable axiomatization of `Theory.RCF`. -/
inductive RCFAxiom : Type
  /-- Field axiom indexed by `FirstOrder.Field.FieldAxiom`. -/
  | field (ax : FirstOrder.Field.FieldAxiom)
  /-- Reflexivity of `≤`. -/
  | refl
  /-- Antisymmetry of `≤`. -/
  | antisymm
  /-- Transitivity of `≤`. -/
  | trans
  /-- Totality of `≤`. -/
  | total
  /-- Compatibility of `≤` with addition. -/
  | addLeAdd
  /-- Compatibility of `≤` with multiplication by nonnegative elements. -/
  | mulNonneg
  /-- Every nonnegative element is a square. -/
  | nonnegIsSquare
  /-- Every odd-degree monic polynomial of degree `2 * k + 1` has a root. -/
  | oddMonicPoly (k : ℕ)

/-- Explicit `Encodable` instance for `RCFAxiom` via `Fin 16 ⊕ ℕ`. -/
instance instEncodableRCFAxiom : Encodable RCFAxiom :=
  Encodable.ofEquiv (Fin 16 ⊕ ℕ)
    { toFun := fun
        | .field .addAssoc => Sum.inl 0 | .field .zeroAdd => Sum.inl 1
        | .field .negAddCancel => Sum.inl 2 | .field .mulAssoc => Sum.inl 3
        | .field .mulComm => Sum.inl 4 | .field .oneMul => Sum.inl 5
        | .field .existsInv => Sum.inl 6 | .field .leftDistrib => Sum.inl 7
        | .field .existsPairNE => Sum.inl 8 | .refl => Sum.inl 9
        | .antisymm => Sum.inl 10 | .trans => Sum.inl 11 | .total => Sum.inl 12
        | .addLeAdd => Sum.inl 13 | .mulNonneg => Sum.inl 14
        | .nonnegIsSquare => Sum.inl 15 | .oddMonicPoly k => Sum.inr k
      invFun := fun
        | Sum.inl ⟨0, _⟩ => .field .addAssoc | Sum.inl ⟨1, _⟩ => .field .zeroAdd
        | Sum.inl ⟨2, _⟩ => .field .negAddCancel | Sum.inl ⟨3, _⟩ => .field .mulAssoc
        | Sum.inl ⟨4, _⟩ => .field .mulComm | Sum.inl ⟨5, _⟩ => .field .oneMul
        | Sum.inl ⟨6, _⟩ => .field .existsInv | Sum.inl ⟨7, _⟩ => .field .leftDistrib
        | Sum.inl ⟨8, _⟩ => .field .existsPairNE | Sum.inl ⟨9, _⟩ => .refl
        | Sum.inl ⟨10, _⟩ => .antisymm | Sum.inl ⟨11, _⟩ => .trans | Sum.inl ⟨12, _⟩ => .total
        | Sum.inl ⟨13, _⟩ => .addLeAdd | Sum.inl ⟨14, _⟩ => .mulNonneg
        | Sum.inl ⟨_, _⟩ => .nonnegIsSquare | Sum.inr k => .oddMonicPoly k
      left_inv := fun a ↦ by cases a with | field ax => cases ax <;> rfl | _ => rfl
      right_inv := fun x ↦ by
        rcases x with n | k
        · fin_cases n <;> rfl
        · rfl }

/-- Decidable equality on `RCFAxiom` derived from `Encodable.encode`. -/
instance instDecidableEqRCFAxiom : DecidableEq RCFAxiom :=
  fun a b ↦ decidable_of_iff (Encodable.encode a = Encodable.encode b) Encodable.encode_inj

/-- Computable `(Language.ring.sum Language.order).Sentence` denoted by an `RCFAxiom`. -/
def RCFAxiom.toSentence : RCFAxiom → (Language.ring.sum Language.order).Sentence
  | .field ax =>
      (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onSentence ax.toSentence
  | .refl => (LHom.sumInr : Language.order →ᴸ Language.ring.sum Language.order).onSentence
      (leSymb : Language.order.Relations 2).reflexive
  | .antisymm => (LHom.sumInr : Language.order →ᴸ Language.ring.sum Language.order).onSentence
      (leSymb : Language.order.Relations 2).antisymmetric
  | .trans => (LHom.sumInr : Language.order →ᴸ Language.ring.sum Language.order).onSentence
      (leSymb : Language.order.Relations 2).transitive
  | .total => (LHom.sumInr : Language.order →ᴸ Language.ring.sum Language.order).onSentence
      (leSymb : Language.order.Relations 2).total
  | .addLeAdd => addLeAddSentence
  | .mulNonneg => mulNonnegSentence
  | .nonnegIsSquare => nonnegIsSquareSentence
  | .oddMonicPoly k => rcfOddMonicSentence k

/-- Definitional equation for `RCFAxiom.toSentence`. -/
theorem RCFAxiom.toSentence_def (a : RCFAxiom) : a.toSentence = match a with
    | .field ax =>
        (LHom.sumInl : Language.ring →ᴸ Language.ring.sum Language.order).onSentence
          ax.toSentence
    | .refl =>
        (LHom.sumInr : Language.order →ᴸ Language.ring.sum Language.order).onSentence
          (leSymb : Language.order.Relations 2).reflexive
    | .antisymm =>
        (LHom.sumInr : Language.order →ᴸ Language.ring.sum Language.order).onSentence
          (leSymb : Language.order.Relations 2).antisymmetric
    | .trans =>
        (LHom.sumInr : Language.order →ᴸ Language.ring.sum Language.order).onSentence
          (leSymb : Language.order.Relations 2).transitive
    | .total =>
        (LHom.sumInr : Language.order →ᴸ Language.ring.sum Language.order).onSentence
          (leSymb : Language.order.Relations 2).total
    | .addLeAdd => addLeAddSentence
    | .mulNonneg => mulNonnegSentence
    | .nonnegIsSquare => nonnegIsSquareSentence
    | .oddMonicPoly k => rcfOddMonicSentence k := by cases a <;> rfl

/-- Computable-sentence axiomatization of `Theory.RCF` using `rcfOddMonicSentence`. -/
def computableRCFTheory : (Language.ring.sum Language.order).Theory :=
  Theory.orderedField ∪ {nonnegIsSquareSentence} ∪ Set.range rcfOddMonicSentence

/-- Definitional equation for `computableRCFTheory`. -/
theorem computableRCFTheory_def : computableRCFTheory =
    Theory.orderedField ∪ {nonnegIsSquareSentence} ∪ Set.range rcfOddMonicSentence := by rfl

/-- Every `RCFAxiom.toSentence` belongs to `computableRCFTheory`. -/
theorem RCFAxiom.toSentence_mem_computableRCF (a : RCFAxiom) :
    a.toSentence ∈ computableRCFTheory := by
  rw [computableRCFTheory_def]
  cases a with
  | field ax =>
    left; left; rw [Theory.orderedField_def]; left; left; exact ⟨_, ⟨ax, rfl⟩, rfl⟩
  | refl =>
    left; left; rw [Theory.orderedField_def]; left; right
    exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
  | antisymm =>
    left; left; rw [Theory.orderedField_def]; left; right; exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
  | trans =>
    left; left; rw [Theory.orderedField_def]; left; right
    exact ⟨_, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
  | total => left; left; rw [Theory.orderedField_def]; left; right; exact ⟨_, Or.inl rfl, rfl⟩
  | addLeAdd => left; left; rw [Theory.orderedField_def]; right; left; rfl
  | mulNonneg => left; left; rw [Theory.orderedField_def]; right; right; rfl
  | nonnegIsSquare => left; right; rfl
  | oddMonicPoly k => right; exact ⟨k, rfl⟩

/-- Every sentence in `computableRCFTheory` arises from an `RCFAxiom`. -/
theorem exists_rcfAxiom_of_mem_computableRCF {σ : (Language.ring.sum Language.order).Sentence}
    (h : σ ∈ computableRCFTheory) : ∃ a : RCFAxiom, a.toSentence = σ := by
  rw [computableRCFTheory_def] at h; rcases h with (h | hsq) | ⟨k, rfl⟩
  · rw [Theory.orderedField_def] at h
    rcases h with (⟨_, ⟨ax, rfl⟩, rfl⟩ | ⟨_, hord, rfl⟩) | hpair
    · exact ⟨.field ax, rfl⟩
    · rcases hord with rfl | rfl | rfl | rfl
      · exact ⟨.total, rfl⟩
      · exact ⟨.antisymm, rfl⟩
      · exact ⟨.refl, rfl⟩
      · exact ⟨.trans, rfl⟩
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hpair
      rcases hpair with rfl | rfl <;> [exact ⟨.addLeAdd, rfl⟩; exact ⟨.mulNonneg, rfl⟩]
  · simp only [Set.mem_singleton_iff] at hsq; subst hsq; exact ⟨.nonnegIsSquare, rfl⟩
  · exact ⟨.oddMonicPoly k, rfl⟩

private lemma oddMonic_realize_iff_computable {R : Type*}
    [inst : (Language.ring.sum Language.order).Structure R]
    (hOF : R ⊨ Theory.orderedField) (k : ℕ) :
    R ⊨ rcfOddMonicSentence k ↔ R ⊨ oddMonicPolyHasRoot k := by
  let _ := fieldOfModelOrderedField R
  let _ := linearOrderOfModelOrderedField R
  let _ := compatibleRingOfModelOrderedField R
  let _ := orderStructureOfOrderedRingStructure R
  have hsum := sum_eq_reduct_structures R (inst := inst)
  rw [hsum, realize_rcfOddMonicSentence_iff, realize_oddMonicPolyHasRoot_iff]

/-- Every `(Language.ring.sum Language.order)`-structure models `computableRCFTheory` iff it
models `Theory.RCF`. -/
theorem models_computableRCFTheory_iff_models_RCF {R : Type*}
    [(Language.ring.sum Language.order).Structure R] :
    R ⊨ computableRCFTheory ↔ R ⊨ Theory.RCF := by
  rw [computableRCFTheory_def, Theory.RCF_def, Theory.model_union_iff, Theory.model_union_iff,
    Theory.model_union_iff, Theory.model_union_iff]
  constructor
  · rintro ⟨⟨hOF, hsq⟩, hodd⟩
    refine ⟨⟨hOF, hsq⟩, ⟨?_⟩⟩
    rintro _ ⟨k, rfl⟩
    exact (oddMonic_realize_iff_computable hOF k).mp (hodd.realize_of_mem _ ⟨k, rfl⟩)
  · rintro ⟨⟨hOF, hsq⟩, hodd⟩
    refine ⟨⟨hOF, hsq⟩, ⟨?_⟩⟩
    rintro _ ⟨k, rfl⟩
    exact (oddMonic_realize_iff_computable hOF k).mpr (hodd.realize_of_mem _ ⟨k, rfl⟩)

/-- `computableRCFTheory` and `Theory.RCF` prove the exact same sentences. -/
theorem computableRCFTheory_provable_iff_RCF {σ : (Language.ring.sum Language.order).Sentence} :
    computableRCFTheory.Provable σ ↔ Theory.RCF.Provable σ := by
  rw [Theory.provable_iff_models, Theory.provable_iff_models]
  refine ⟨fun h ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_,
    fun h ↦ Theory.models_sentence_iff.mpr fun M ↦ ?_⟩
  · have _ : M ⊨ computableRCFTheory := models_computableRCFTheory_iff_models_RCF.mpr M.is_model
    exact Theory.models_sentence_iff.mp h (Theory.ModelType.of computableRCFTheory M)
  · have _ : M ⊨ Theory.RCF := models_computableRCFTheory_iff_models_RCF.mp M.is_model
    exact Theory.models_sentence_iff.mp h (Theory.ModelType.of Theory.RCF M)

end OddMonicAndAxioms

/-! ### 2. Computable Decoders for Ordered-Ring Symbols, Terms, and Formulas -/

section SyntaxDecoders

private def rcfFuncCandidates :
    (n : ℕ) → List ((Language.ring.sum Language.order).Functions n)
  | 0 => [.inl .zero, .inl .one]
  | 1 => [.inl .neg]
  | 2 => [.inl .add, .inl .mul]
  | _ => []

private lemma mem_rcfFuncCandidates {n : ℕ}
    (f : (Language.ring.sum Language.order).Functions n) :
    f ∈ rcfFuncCandidates n := by
  rcases f with f | f
  · cases f with
    | zero => exact .head _
    | one => exact .tail _ (.head _)
    | neg => exact .head _
    | add => exact .head _
    | mul => exact .tail _ (.head _)
  · exact f.elim

private def rcfRelCandidates :
    (n : ℕ) → List ((Language.ring.sum Language.order).Relations n)
  | 2 => [.inr .le]
  | _ => []

private lemma mem_rcfRelCandidates {n : ℕ}
    (R : (Language.ring.sum Language.order).Relations n) :
    R ∈ rcfRelCandidates n := by
  rcases R with R | R
  · exact R.elim
  · cases R; exact .head _

/-- Computable decoder for `n`-ary function symbols of `Language.ring.sum Language.order`. -/
def decodeRCFFunc (n c : ℕ) :
    Option ((Language.ring.sum Language.order).Functions n) :=
  (rcfFuncCandidates n).find? fun f ↦ decide (ComputableLanguage.encodeFunc f = c)

/-- Definitional equation for `decodeRCFFunc`. -/
theorem decodeRCFFunc_def (n c : ℕ) :
    decodeRCFFunc n c =
      ((match n with
        | 0 => [.inl .zero, .inl .one]
        | 1 => [.inl .neg]
        | 2 => [.inl .add, .inl .mul]
        | _ => [] : List ((Language.ring.sum Language.order).Functions n)).find?
          fun f ↦ decide (ComputableLanguage.encodeFunc f = c)) := by
  rcases n with _ | _ | _ | n <;> rfl

/-- Computable decoder for `n`-ary relation symbols of `Language.ring.sum Language.order`. -/
def decodeRCFRel (n c : ℕ) :
    Option ((Language.ring.sum Language.order).Relations n) :=
  (rcfRelCandidates n).find? fun R ↦ decide (ComputableLanguage.encodeRel R = c)

/-- Definitional equation for `decodeRCFRel`. -/
theorem decodeRCFRel_def (n c : ℕ) :
    decodeRCFRel n c =
      ((match n with
        | 2 => [.inr .le]
        | _ => [] : List ((Language.ring.sum Language.order).Relations n)).find?
          fun R ↦ decide (ComputableLanguage.encodeRel R = c)) := by
  rcases n with _ | _ | _ | n <;> rfl

/-- `decodeRCFFunc` is a left inverse to `ComputableLanguage.encodeFunc`. -/
@[simp] theorem decodeRCFFunc_encodeFunc {n : ℕ}
    (f : (Language.ring.sum Language.order).Functions n) :
    decodeRCFFunc n (ComputableLanguage.encodeFunc f) = some f := by
  cases h : decodeRCFFunc n (ComputableLanguage.encodeFunc f) with
  | none =>
    have hf := List.find?_eq_none.mp h f (mem_rcfFuncCandidates f)
    simp at hf
  | some g =>
    have hg := List.find?_some h
    simp only [decide_eq_true_eq, encodeFunc_inj] at hg
    rw [hg]

/-- Soundness of `decodeRCFFunc`: decoding `c` to `some f` implies `encodeFunc f = c`. -/
theorem encodeFunc_eq_of_decodeRCFFunc {n c : ℕ}
    {f : (Language.ring.sum Language.order).Functions n}
    (h : decodeRCFFunc n c = some f) : ComputableLanguage.encodeFunc f = c := by
  simpa using List.find?_some h

/-- `decodeRCFRel` is a left inverse to `ComputableLanguage.encodeRel`. -/
@[simp] theorem decodeRCFRel_encodeRel {n : ℕ}
    (R : (Language.ring.sum Language.order).Relations n) :
    decodeRCFRel n (ComputableLanguage.encodeRel R) = some R := by
  cases h : decodeRCFRel n (ComputableLanguage.encodeRel R) with
  | none =>
    have hR := List.find?_eq_none.mp h R (mem_rcfRelCandidates R)
    simp at hR
  | some S =>
    have hS := List.find?_some h
    simp only [decide_eq_true_eq, encodeRel_inj] at hS
    rw [hS]

/-- Soundness of `decodeRCFRel`: decoding `c` to `some R` implies `encodeRel R = c`. -/
theorem encodeRel_eq_of_decodeRCFRel {n c : ℕ}
    {R : (Language.ring.sum Language.order).Relations n}
    (h : decodeRCFRel n c = some R) : ComputableLanguage.encodeRel R = c := by
  simpa using List.find?_some h

private def seqFinList {α : Type*} (bound : ℕ) (f : ∀ x, x < bound → Option α) :
    ∀ (l : List ℕ), (∀ x ∈ l, x < bound) → Option (List α)
  | [], _ => some []
  | a :: t, h =>
    (f a (h a (List.mem_cons_self ..))).bind fun y ↦
      (seqFinList bound f t fun x hx ↦ h x (List.mem_cons_of_mem a hx)).map (y :: ·)

private lemma seqFinList_eq_mapM {α : Type*} (bound : ℕ) (f : ∀ x, x < bound → Option α)
    (g : ℕ → Option α) (hfg : ∀ x (hx : x < bound), f x hx = g x) :
    ∀ (l : List ℕ) (hl : ∀ x ∈ l, x < bound), seqFinList bound f l hl = l.mapM g
  | [], _ => rfl
  | a :: t, h => by
    rw [seqFinList, List.mapM_cons, hfg a _, seqFinList_eq_mapM bound f g hfg t _]
    cases g a with
    | none => rfl
    | some y => cases List.mapM g t <;> rfl

private lemma seqFinList_eq_some {α : Type*} (bound : ℕ) (f : ∀ x, x < bound → Option α) :
    ∀ (l : List ℕ) (hl : ∀ x ∈ l, x < bound) (ys : List α)
      (_ : ys.length = l.length)
      (_ : ∀ (i : ℕ) (hi : i < l.length) (hx : l[i] < bound),
        f l[i] hx = some (ys[i]'(by omega))),
      seqFinList bound f l hl = some ys
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, hlen, _ => by simp at hlen
  | _ :: _, _, [], hlen, _ => by simp at hlen
  | a :: t, hl, y :: ys, hlen, hfg => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    have h0 : f a (hl a (List.mem_cons_self ..)) = some y := hfg 0 (Nat.zero_lt_succ _) _
    have ih := seqFinList_eq_some bound f t (fun x hx ↦ hl x (List.mem_cons_of_mem a hx)) ys hlen
      fun i hi hx ↦ hfg (i + 1) (Nat.succ_lt_succ hi) hx
    simp only [seqFinList, h0, ih, Option.bind_some, Option.map_some]

private lemma seqFinList_sound {α : Type*} (bound : ℕ) (f : ∀ x, x < bound → Option α) :
    ∀ (l : List ℕ) (hl : ∀ x ∈ l, x < bound) (ys : List α),
      seqFinList bound f l hl = some ys →
        ∃ (hlen : ys.length = l.length),
          ∀ (i : ℕ) (hi : i < l.length),
            ∃ hx : l[i] < bound, f l[i] hx = some (ys[i]'(by omega))
  | [], _, ys, hseq => by
    simp only [seqFinList, Option.some.injEq] at hseq; subst hseq
    exact ⟨rfl, fun _ hi ↦ by simp at hi⟩
  | a :: t, hl, ys, hseq => by
    simp only [seqFinList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hseq
    rcases hseq with ⟨y, hy, rs, hrs, rfl⟩
    obtain ⟨hlen, hrec⟩ := seqFinList_sound bound f t _ rs hrs
    refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
    cases i with
    | zero => exact ⟨hl a (List.mem_cons_self ..), hy⟩
    | succ j => exact hrec j (Nat.lt_of_succ_lt_succ hi)

private def seqOptionList {α : Type*} (f : ℕ → Option α) : List ℕ → Option (List α)
  | [] => some []
  | a :: t => (f a).bind fun y ↦ (seqOptionList f t).map (y :: ·)

private lemma seqOptionList_eq_mapM {α : Type*} (f : ℕ → Option α) :
    ∀ l : List ℕ, seqOptionList f l = l.mapM f
  | [] => rfl
  | a :: t => by
    rw [seqOptionList, List.mapM_cons, seqOptionList_eq_mapM f t]
    cases f a with
    | none => rfl
    | some y => cases List.mapM f t <;> rfl

private lemma seqOptionList_map {α β : Type*} (f : ℕ → Option α) (g : β → ℕ) (h : β → α)
    (hf : ∀ x, f (g x) = some (h x)) :
    ∀ l : List β, seqOptionList f (l.map g) = some (l.map h)
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, seqOptionList, hf x, seqOptionList_map f g h hf xs,
      Option.bind_some, Option.map_some]

private lemma seqOptionList_sound {α : Type*} (f : ℕ → Option α) :
    ∀ (l : List ℕ) (ys : List α), seqOptionList f l = some ys →
      ∃ (_ : ys.length = l.length),
        ∀ (i : ℕ) (hi : i < l.length), f l[i] = some (ys[i]'(by omega))
  | [], ys, hseq => by
    simp only [seqOptionList, Option.some.injEq] at hseq; subst hseq
    exact ⟨rfl, fun _ hi ↦ by simp at hi⟩
  | a :: t, ys, hseq => by
    simp only [seqOptionList, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hseq
    rcases hseq with ⟨y, hy, rs, hrs, rfl⟩
    obtain ⟨hlen, hrec⟩ := seqOptionList_sound f t rs hrs
    refine ⟨by simp [hlen], fun i hi ↦ ?_⟩
    cases i with
    | zero => exact hy
    | succ j => exact hrec j (Nat.lt_of_succ_lt_succ hi)

private def decTermFunc {k : ℕ} (n fCode : ℕ)
    (ys : List ((Language.ring.sum Language.order).Term (Empty ⊕ Fin k))) :
    Option ((Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :=
  if hlen : ys.length = n then
    (decodeRCFFunc n fCode).map fun f ↦ Term.func f fun i ↦ ys[i.val]'(by omega)
  else none

/-- Computable decoder `ℕ → Option ((Language.ring.sum Language.order).Term (Empty ⊕ Fin k))`
inverting `encodeTerm`. -/
def decodeRCFTerm (k c : ℕ) :
    Option ((Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :=
  let body := c.unpair.2
  if htag0 : c.unpair.1 = 0 then
    if body % 2 = 1 then
      if hlt : body / 2 < k then some (Term.var (.inr ⟨body / 2, hlt⟩)) else none
    else none
  else if htag1 : c.unpair.1 = 1 then
    let n := body.unpair.1
    let fCode := body.unpair.2.unpair.1
    let argsCode := body.unpair.2.unpair.2
    let l := Denumerable.ofNat (List ℕ) argsCode
    (seqFinList c (fun x _ ↦ decodeRCFTerm k x) l fun x hx ↦ by
      have h1 := lt_funcCode_of_mem (n := n) (f := fCode) hx
      have hce : c = funcCode n fCode (Encodable.encode l) := by
        simp only [funcCode_def, l, Denumerable.encode_ofNat, argsCode, fCode, n,
          Nat.pair_unpair, body, ← htag1]
      exact hce ▸ h1).bind (decTermFunc n fCode)
  else none
termination_by c

/-- Definitional equation for `decodeRCFTerm`. -/
theorem decodeRCFTerm_def (k c : ℕ) :
    decodeRCFTerm k c =
      let body := c.unpair.2
      if c.unpair.1 = 0 then
        if body % 2 = 1 then
          if hlt : body / 2 < k then some (Term.var (.inr ⟨body / 2, hlt⟩)) else none
        else none
      else if c.unpair.1 = 1 then
        let n := body.unpair.1
        let fCode := body.unpair.2.unpair.1
        let argsCode := body.unpair.2.unpair.2
        ((Denumerable.ofNat (List ℕ) argsCode).mapM (decodeRCFTerm k)).bind fun ys ↦
          if hlen : ys.length = n then
            (decodeRCFFunc n fCode).map fun f ↦ Term.func f fun i ↦ ys[i.val]'(by omega)
          else none
      else none := by
  conv_lhs => rw [decodeRCFTerm]
  dsimp only
  by_cases h0 : c.unpair.1 = 0
  · simp [h0]
  · by_cases h1 : c.unpair.1 = 1
    · simp only [↓reduceDIte, ↓reduceIte, h1]
      rw [seqFinList_eq_mapM c _ (decodeRCFTerm k) (fun _ _ ↦ rfl)]
      rfl
    · simp [h0, h1]

/-- `decodeRCFTerm k` is a left inverse to `encodeTerm`. -/
@[simp] theorem decodeRCFTerm_encodeTerm {k : ℕ}
    (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) :
    decodeRCFTerm k (encodeTerm t) = some t := by
  induction t with
  | var x =>
    rcases x with e | i; · exact e.elim
    rw [decodeRCFTerm]
    have hc : encodeTerm
        (Term.var (Sum.inr i) : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)) =
        Nat.pair 0 (2 * i.val + 1) := rfl
    simp only [hc, Nat.unpair_pair, ↓reduceDIte, Nat.mul_add_mod_self_left, Nat.mod_succ,
      ↓reduceIte, show (2 * i.val + 1) / 2 = i.val by omega, i.isLt]
  | @func n f ts ih =>
    rw [decodeRCFTerm]
    have hc : encodeTerm (Term.func f ts) = funcCode n (ComputableLanguage.encodeFunc f)
        (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i))) := rfl
    simp only [hc, funcCode_def, Nat.unpair_pair, Nat.one_ne_zero, ↓reduceDIte,
      Denumerable.ofNat_encode]
    rw [seqFinList_eq_some _ _ _ _ (List.ofFn ts) (by simp)
      (fun i hi _ ↦ by
        simp only [List.getElem_ofFn]
        exact ih ⟨i, by rw [List.length_ofFn] at hi; exact hi⟩)]
    simp only [Option.bind_some, decTermFunc, List.length_ofFn, ↓reduceDIte,
      decodeRCFFunc_encodeFunc, Option.map_some, Option.some.injEq]
    congr 1; funext i; simp

/-- Soundness of `decodeRCFTerm`: decoding `c` to `some t` implies `encodeTerm t = c`. -/
theorem encodeTerm_eq_of_decodeRCFTerm {k : ℕ} :
    ∀ (c : ℕ) {t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin k)},
      decodeRCFTerm k c = some t → encodeTerm t = c := by
  intro c; induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro t hdec
    rw [decodeRCFTerm] at hdec
    by_cases htag0 : c.unpair.1 = 0
    · simp only [htag0, ↓reduceDIte] at hdec
      split_ifs at hdec with hmod hlt
      simp only [Option.some.injEq] at hdec; subst hdec
      have hbody : 2 * (c.unpair.2 / 2) + 1 = c.unpair.2 := by omega
      change Nat.pair 0 (2 * (c.unpair.2 / 2) + 1) = c
      rw [hbody, ← htag0, Nat.pair_unpair]
    · simp only [htag0, ↓reduceDIte] at hdec
      by_cases htag1 : c.unpair.1 = 1
      · simp only [htag1, ↓reduceDIte, Option.bind_eq_some_iff] at hdec
        rcases hdec with ⟨ys, hys, hfdec⟩
        rw [decTermFunc] at hfdec
        split_ifs at hfdec with hlen
        simp only [Option.map_eq_some_iff] at hfdec
        rcases hfdec with ⟨f, hf, rfl⟩
        obtain ⟨hlenl, hsound⟩ := seqFinList_sound _ _ _ _ _ hys
        have hargs : (List.ofFn fun i : Fin c.unpair.2.unpair.1 ↦
            encodeTerm (ys[i.val]'(by omega))) =
            Denumerable.ofNat (List ℕ) c.unpair.2.unpair.2.unpair.2 := by
          refine List.ext_getElem (by rw [List.length_ofFn, ← hlen, hlenl]) fun j hj₁ hj₂ ↦ ?_
          rw [List.getElem_ofFn]
          obtain ⟨hx, hdecj⟩ := hsound j hj₂
          exact ih _ hx hdecj
        rw [encodeTerm_func, encodeFunc_eq_of_decodeRCFFunc hf, hargs, Denumerable.encode_ofNat,
          funcCode_def, Nat.pair_unpair, Nat.pair_unpair, ← htag1, Nat.pair_unpair]
      · simp only [htag1, ↓reduceDIte, reduceCtorEq] at hdec

private def decodeTermTuple (n m argsCode : ℕ) :
    Option (Fin m → (Language.ring.sum Language.order).Term (Empty ⊕ Fin n)) :=
  (seqOptionList (decodeRCFTerm n) (Denumerable.ofNat (List ℕ) argsCode)).bind fun ys ↦
    if hlen : ys.length = m then some fun i ↦ ys[i.val]'(by omega) else none

private lemma decodeTermTuple_eq_mapM (n m argsCode : ℕ) :
    decodeTermTuple n m argsCode =
      ((Denumerable.ofNat (List ℕ) argsCode).mapM (decodeRCFTerm n)).bind fun ys ↦
        if hlen : ys.length = m then some fun i ↦ ys[i.val]'(by omega) else none := by
  rw [decodeTermTuple, seqOptionList_eq_mapM]

private lemma decodeTermTuple_encode {n m : ℕ}
    (ts : Fin m → (Language.ring.sum Language.order).Term (Empty ⊕ Fin n)) :
    decodeTermTuple n m (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i))) = some ts := by
  simp only [decodeTermTuple, Denumerable.ofNat_encode, List.ofFn_eq_map,
    seqOptionList_map (decodeRCFTerm n) (fun i ↦ encodeTerm (ts i)) ts
      (fun i ↦ decodeRCFTerm_encodeTerm (ts i)),
    Option.bind_some, List.length_map, List.length_finRange, ↓reduceDIte, Option.some.injEq]
  funext i; simp

private lemma encode_eq_of_decodeTermTuple {n m argsCode : ℕ}
    {ts : Fin m → (Language.ring.sum Language.order).Term (Empty ⊕ Fin n)}
    (h : decodeTermTuple n m argsCode = some ts) :
    Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts i)) = argsCode := by
  rw [decodeTermTuple, Option.bind_eq_some_iff] at h
  rcases h with ⟨ys, hys, hts⟩
  split_ifs at hts with hlen
  simp only [Option.some.injEq] at hts; subst hts
  obtain ⟨hlenl, hsound⟩ := seqOptionList_sound _ _ _ hys
  have hl : (List.ofFn fun i : Fin m ↦ encodeTerm (ys[i.val]'(by omega))) =
      Denumerable.ofNat (List ℕ) argsCode := by
    refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
    rw [List.getElem_ofFn]
    exact encodeTerm_eq_of_decodeRCFTerm _ (hsound j hj₂)
  rw [hl, Denumerable.encode_ofNat]

private def decRelAtom (k n rCode argsCode : ℕ) :
    Option ((Language.ring.sum Language.order).BoundedFormula Empty k) :=
  (decodeRCFRel n rCode).bind fun R ↦ (decodeTermTuple k n argsCode).map (BoundedFormula.rel R)

/-- Computable decoder
`ℕ → Option ((Language.ring.sum Language.order).BoundedFormula Empty k)` inverting
`encodeBoundedFormula`. -/
def decodeRCFFormula :
    (k c : ℕ) → Option ((Language.ring.sum Language.order).BoundedFormula Empty k)
  | k, c =>
    let body := c.unpair.2
    match c.unpair.1 with
    | 0 => if body = 0 then some BoundedFormula.falsum else none
    | 1 =>
      (decodeRCFTerm k body.unpair.1).bind fun t₁ ↦
        (decodeRCFTerm k body.unpair.2).map fun t₂ ↦ BoundedFormula.equal t₁ t₂
    | 2 => decRelAtom k body.unpair.1 body.unpair.2.unpair.1 body.unpair.2.unpair.2
    | 3 =>
      if _h1 : body.unpair.1 < c then
        if _h2 : body.unpair.2 < c then
          (decodeRCFFormula k body.unpair.1).bind fun φ₁ ↦
            (decodeRCFFormula k body.unpair.2).map fun φ₂ ↦ φ₁.imp φ₂
        else none
      else none
    | 4 =>
      if _hlt : body < c then (decodeRCFFormula (k + 1) body).map BoundedFormula.all else none
    | _ => none
termination_by _ c => c

/-- Definitional equation for `decodeRCFFormula`. -/
theorem decodeRCFFormula_def (k c : ℕ) :
    decodeRCFFormula k c =
      let body := c.unpair.2
      match c.unpair.1 with
      | 0 => if body = 0 then some BoundedFormula.falsum else none
      | 1 =>
        (decodeRCFTerm k body.unpair.1).bind fun t₁ ↦
          (decodeRCFTerm k body.unpair.2).map fun t₂ ↦ BoundedFormula.equal t₁ t₂
      | 2 =>
        (decodeRCFRel body.unpair.1 body.unpair.2.unpair.1).bind fun R ↦
          (((Denumerable.ofNat (List ℕ) body.unpair.2.unpair.2).mapM
              (decodeRCFTerm k)).bind fun ys ↦
            if hlen : ys.length = body.unpair.1 then
              some fun i ↦ ys[i.val]'(by omega)
            else none).map (BoundedFormula.rel R)
      | 3 =>
        if body.unpair.1 < c then
          if body.unpair.2 < c then
            (decodeRCFFormula k body.unpair.1).bind fun φ₁ ↦
              (decodeRCFFormula k body.unpair.2).map fun φ₂ ↦ φ₁.imp φ₂
          else none
        else none
      | 4 =>
        if body < c then (decodeRCFFormula (k + 1) body).map BoundedFormula.all else none
      | _ => none := by
  conv_lhs => rw [decodeRCFFormula]
  dsimp only
  rcases c.unpair.1 with _ | _ | _ | _ | _ | _ <;>
    simp [decRelAtom, decodeTermTuple_eq_mapM]

/-- `decodeRCFFormula k` is a left inverse to `encodeBoundedFormula`. -/
@[simp] theorem decodeRCFFormula_encodeBoundedFormula {k : ℕ}
    (φ : (Language.ring.sum Language.order).BoundedFormula Empty k) :
    decodeRCFFormula k (encodeBoundedFormula φ) = some φ := by
  induction φ with
  | falsum => rw [decodeRCFFormula]; simp [encodeBoundedFormula_falsum, falsumCode_def]
  | equal t₁ t₂ =>
    rw [decodeRCFFormula]
    simp [encodeBoundedFormula_equal, equalCode_def, Nat.unpair_pair, decodeRCFTerm_encodeTerm]
  | rel R ts =>
    rw [decodeRCFFormula]
    simp only [encodeBoundedFormula_rel, relCode_def, Nat.unpair_pair]
    simp [decRelAtom, decodeRCFRel_encodeRel, decodeTermTuple_encode]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [decodeRCFFormula]
    have h₁ := lt_impCode_left (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    have h₂ := lt_impCode_right (encodeBoundedFormula φ₁) (encodeBoundedFormula φ₂)
    simp only [encodeBoundedFormula_imp, impCode_def, Nat.unpair_pair] at h₁ h₂ ⊢
    simp [h₁, h₂, ih₁, ih₂]
  | all φ ih =>
    rw [decodeRCFFormula]
    have hlt := lt_allCode (encodeBoundedFormula φ)
    simp only [encodeBoundedFormula_all, allCode_def, Nat.unpair_pair] at hlt ⊢
    simp [hlt, ih]

/-- Soundness of `decodeRCFFormula`: decoding `c` at scope `k` to `some φ` implies
`encodeBoundedFormula φ = c`. -/
theorem encodeBoundedFormula_eq_of_decodeRCFFormula :
    ∀ (c k : ℕ) {φ : (Language.ring.sum Language.order).BoundedFormula Empty k},
      decodeRCFFormula k c = some φ → encodeBoundedFormula φ = c := by
  intro c; induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro k φ hdec
    rw [decodeRCFFormula] at hdec
    rcases htag : c.unpair.1 with _ | _ | _ | _ | _ | _
    · simp only [htag] at hdec
      split_ifs at hdec with hb0
      simp only [Option.some.injEq] at hdec; subst hdec
      simpa [encodeBoundedFormula_falsum, falsumCode_def, htag, hb0] using Nat.pair_unpair c
    · simp only [htag, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hdec
      rcases hdec with ⟨t₁, ht₁, t₂, ht₂, rfl⟩
      simpa [encodeBoundedFormula_equal, equalCode_def, encodeTerm_eq_of_decodeRCFTerm _ ht₁,
        encodeTerm_eq_of_decodeRCFTerm _ ht₂, htag] using Nat.pair_unpair c
    · simp only [htag, decRelAtom, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hdec
      rcases hdec with ⟨R, hR, ts, hts, rfl⟩
      simpa [encodeBoundedFormula_rel, relCode_def, encodeRel_eq_of_decodeRCFRel hR,
        encode_eq_of_decodeTermTuple hts, htag] using Nat.pair_unpair c
    · simp only [htag] at hdec
      split_ifs at hdec with h1 h2
      simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hdec
      rcases hdec with ⟨φ₁, hφ₁, φ₂, hφ₂, rfl⟩
      simpa [encodeBoundedFormula_imp, impCode_def, ih _ h1 k hφ₁, ih _ h2 k hφ₂, htag] using
        Nat.pair_unpair c
    · simp only [htag] at hdec
      split_ifs at hdec with hlt
      simp only [Option.map_eq_some_iff] at hdec
      rcases hdec with ⟨ψ, hψ, rfl⟩
      simpa [encodeBoundedFormula_all, allCode_def, ih _ hlt (k + 1) hψ, htag] using
        Nat.pair_unpair c
    · simp [htag] at hdec

end SyntaxDecoders

/-! ### 3. Proof Trees, Computable Checker, Soundness, and Completeness -/

section DerivationCalculus

/-- Formal Hilbert derivation trees over `Language.ring.sum Language.order` from
`Theory.RCF`. -/
inductive RCFDer : Type
  /-- Axiom leaf from `RCFAxiom`. -/
  | ax (a : RCFAxiom)
  /-- Propositional K axiom `φ ⟹ (ψ ⟹ φ)`. -/
  | propK (n : ℕ) (φ ψ : (Language.ring.sum Language.order).BoundedFormula Empty n)
  /-- Propositional S axiom `(φ ⟹ (ψ ⟹ χ)) ⟹ ((φ ⟹ ψ) ⟹ (φ ⟹ χ))`. -/
  | propS (n : ℕ) (φ ψ χ : (Language.ring.sum Language.order).BoundedFormula Empty n)
  /-- Double-negation elimination `¬¬φ ⟹ φ`. -/
  | propDNE (n : ℕ) (φ : (Language.ring.sum Language.order).BoundedFormula Empty n)
  /-- Universal instantiation `(∀' φ) ⟹ φ[t]`. -/
  | allInst (n : ℕ) (φ : (Language.ring.sum Language.order).BoundedFormula Empty (n + 1))
      (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin n))
  /-- Universal quantifier distribution `∀'(φ ⟹ ψ) ⟹ (∀' φ ⟹ ∀' ψ)`. -/
  | allDist (n : ℕ) (φ ψ : (Language.ring.sum Language.order).BoundedFormula Empty (n + 1))
  /-- Vacuous universal generalization `φ ⟹ ∀' (φ.liftAt 1 n)`. -/
  | allVac (n : ℕ) (φ : (Language.ring.sum Language.order).BoundedFormula Empty n)
  /-- Nonempty-domain specialization `(∀' (φ.liftAt 1 n)) ⟹ φ`. -/
  | allNonempty (n : ℕ) (φ : (Language.ring.sum Language.order).BoundedFormula Empty n)
  /-- Reflexivity of equality `t =' t`. -/
  | eqRefl (n : ℕ) (t : (Language.ring.sum Language.order).Term (Empty ⊕ Fin n))
  /-- Symmetry of equality `t₁ =' t₂ ⟹ t₂ =' t₁`. -/
  | eqSymm (n : ℕ) (t₁ t₂ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin n))
  /-- Transitivity of equality `t₁ =' t₂ ⟹ (t₂ =' t₃ ⟹ t₁ =' t₃)`. -/
  | eqTrans (n : ℕ) (t₁ t₂ t₃ : (Language.ring.sum Language.order).Term (Empty ⊕ Fin n))
  /-- Congruence for function symbol `f`. -/
  | funcCong (n m : ℕ) (f : (Language.ring.sum Language.order).Functions m)
      (ts₁ ts₂ : Fin m → (Language.ring.sum Language.order).Term (Empty ⊕ Fin n))
  /-- Congruence for relation symbol `R`. -/
  | relCong (n m : ℕ) (R : (Language.ring.sum Language.order).Relations m)
      (ts₁ ts₂ : Fin m → (Language.ring.sum Language.order).Term (Empty ⊕ Fin n))
  /-- Modus ponens from derivations `d₁` and `d₂`. -/
  | mp (d₁ d₂ : RCFDer)
  /-- Universal generalization from derivation `d`. -/
  | gen (d : RCFDer)
  /-- Context weakening from derivation `d`. -/
  | weaken (d : RCFDer)

/-- Computable injective natural-number Gödel encoding of `RCFDer` derivation trees. -/
def encodeRCFDer : RCFDer → ℕ
  | .ax a => Nat.pair 0 (Encodable.encode a)
  | .propK n φ ψ =>
    Nat.pair 1 (Nat.pair n (Nat.pair (encodeBoundedFormula φ) (encodeBoundedFormula ψ)))
  | .propS n φ ψ χ => Nat.pair 2 (Nat.pair n (Nat.pair (encodeBoundedFormula φ)
      (Nat.pair (encodeBoundedFormula ψ) (encodeBoundedFormula χ))))
  | .propDNE n φ => Nat.pair 3 (Nat.pair n (encodeBoundedFormula φ))
  | .allInst n φ t => Nat.pair 4 (Nat.pair n (Nat.pair (encodeBoundedFormula φ) (encodeTerm t)))
  | .allDist n φ ψ =>
    Nat.pair 5 (Nat.pair n (Nat.pair (encodeBoundedFormula φ) (encodeBoundedFormula ψ)))
  | .allVac n φ => Nat.pair 6 (Nat.pair n (encodeBoundedFormula φ))
  | .allNonempty n φ => Nat.pair 7 (Nat.pair n (encodeBoundedFormula φ))
  | .eqRefl n t => Nat.pair 8 (Nat.pair n (encodeTerm t))
  | .eqSymm n t₁ t₂ => Nat.pair 9 (Nat.pair n (Nat.pair (encodeTerm t₁) (encodeTerm t₂)))
  | .eqTrans n t₁ t₂ t₃ =>
    Nat.pair 10 (Nat.pair n (Nat.pair (encodeTerm t₁) (Nat.pair (encodeTerm t₂) (encodeTerm t₃))))
  | .funcCong n m f ts₁ ts₂ => Nat.pair 11 (Nat.pair n (Nat.pair m
      (Nat.pair (ComputableLanguage.encodeFunc f)
        (Nat.pair (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts₁ i)))
          (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts₂ i)))))))
  | .relCong n m R ts₁ ts₂ => Nat.pair 12 (Nat.pair n (Nat.pair m
      (Nat.pair (ComputableLanguage.encodeRel R)
        (Nat.pair (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts₁ i)))
          (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts₂ i)))))))
  | .mp d₁ d₂ => Nat.pair 13 (Nat.pair (encodeRCFDer d₁) (encodeRCFDer d₂))
  | .gen d => Nat.pair 14 (encodeRCFDer d)
  | .weaken d => Nat.pair 15 (encodeRCFDer d)

/-- Definitional equation for `encodeRCFDer`. -/
theorem encodeRCFDer_def (d : RCFDer) : encodeRCFDer d = match d with
    | .ax a => Nat.pair 0 (Encodable.encode a)
    | .propK n φ ψ =>
      Nat.pair 1 (Nat.pair n (Nat.pair (encodeBoundedFormula φ) (encodeBoundedFormula ψ)))
    | .propS n φ ψ χ => Nat.pair 2 (Nat.pair n (Nat.pair (encodeBoundedFormula φ)
        (Nat.pair (encodeBoundedFormula ψ) (encodeBoundedFormula χ))))
    | .propDNE n φ => Nat.pair 3 (Nat.pair n (encodeBoundedFormula φ))
    | .allInst n φ t =>
      Nat.pair 4 (Nat.pair n (Nat.pair (encodeBoundedFormula φ) (encodeTerm t)))
    | .allDist n φ ψ =>
      Nat.pair 5 (Nat.pair n (Nat.pair (encodeBoundedFormula φ) (encodeBoundedFormula ψ)))
    | .allVac n φ => Nat.pair 6 (Nat.pair n (encodeBoundedFormula φ))
    | .allNonempty n φ => Nat.pair 7 (Nat.pair n (encodeBoundedFormula φ))
    | .eqRefl n t => Nat.pair 8 (Nat.pair n (encodeTerm t))
    | .eqSymm n t₁ t₂ => Nat.pair 9 (Nat.pair n (Nat.pair (encodeTerm t₁) (encodeTerm t₂)))
    | .eqTrans n t₁ t₂ t₃ => Nat.pair 10
        (Nat.pair n (Nat.pair (encodeTerm t₁) (Nat.pair (encodeTerm t₂) (encodeTerm t₃))))
    | .funcCong n m f ts₁ ts₂ => Nat.pair 11 (Nat.pair n (Nat.pair m
        (Nat.pair (ComputableLanguage.encodeFunc f)
          (Nat.pair (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts₁ i)))
            (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts₂ i)))))))
    | .relCong n m R ts₁ ts₂ => Nat.pair 12 (Nat.pair n (Nat.pair m
        (Nat.pair (ComputableLanguage.encodeRel R)
          (Nat.pair (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts₁ i)))
            (Encodable.encode (List.ofFn fun i ↦ encodeTerm (ts₂ i)))))))
    | .mp d₁ d₂ => Nat.pair 13 (Nat.pair (encodeRCFDer d₁) (encodeRCFDer d₂))
    | .gen d => Nat.pair 14 (encodeRCFDer d)
    | .weaken d => Nat.pair 15 (encodeRCFDer d) := by
  cases d <;> rfl

private lemma add_le_pair_local (a b : ℕ) : a + b ≤ Nat.pair a b := by
  have h := Nat.unpair_add_le (Nat.pair a b); rwa [Nat.unpair_pair] at h

private lemma lt_tag_pair_single {t a : ℕ} (ht : 0 < t) : a < Nat.pair t a := by
  have := add_le_pair_local t a; omega

private lemma lt_tag_pair_left {t a b : ℕ} (ht : 0 < t) : a < Nat.pair t (Nat.pair a b) := by
  have := add_le_pair_local a b; have := add_le_pair_local t (Nat.pair a b); omega

private lemma lt_tag_pair_right {t a b : ℕ} (ht : 0 < t) : b < Nat.pair t (Nat.pair a b) := by
  have := add_le_pair_local a b; have := add_le_pair_local t (Nat.pair a b); omega

private def decFuncCong (n m fCode a1 a2 : ℕ) : Option RCFDer :=
  (decodeRCFFunc m fCode).bind fun f ↦ (decodeTermTuple n m a1).bind fun ts₁ ↦
    (decodeTermTuple n m a2).map (.funcCong n m f ts₁)

private def decRelCong (n m rCode a1 a2 : ℕ) : Option RCFDer :=
  (decodeRCFRel m rCode).bind fun R ↦ (decodeTermTuple n m a1).bind fun ts₁ ↦
    (decodeTermTuple n m a2).map (.relCong n m R ts₁)

private def decRCFDerLeaf (tag n b2 : ℕ) : Option RCFDer :=
  match tag with
  | 1 => (decodeRCFFormula n b2.unpair.1).bind fun φ ↦
      (decodeRCFFormula n b2.unpair.2).map (.propK n φ)
  | 2 => (decodeRCFFormula n b2.unpair.1).bind fun φ ↦
      (decodeRCFFormula n b2.unpair.2.unpair.1).bind fun ψ ↦
        (decodeRCFFormula n b2.unpair.2.unpair.2).map (.propS n φ ψ)
  | 3 => (decodeRCFFormula n b2).map (.propDNE n)
  | 4 => (decodeRCFFormula (n + 1) b2.unpair.1).bind fun φ ↦
      (decodeRCFTerm n b2.unpair.2).map (.allInst n φ)
  | 5 => (decodeRCFFormula (n + 1) b2.unpair.1).bind fun φ ↦
      (decodeRCFFormula (n + 1) b2.unpair.2).map (.allDist n φ)
  | 6 => (decodeRCFFormula n b2).map (.allVac n)
  | 7 => (decodeRCFFormula n b2).map (.allNonempty n)
  | 8 => (decodeRCFTerm n b2).map (.eqRefl n)
  | 9 => (decodeRCFTerm n b2.unpair.1).bind fun t₁ ↦
      (decodeRCFTerm n b2.unpair.2).map (.eqSymm n t₁)
  | 10 => (decodeRCFTerm n b2.unpair.1).bind fun t₁ ↦
      (decodeRCFTerm n b2.unpair.2.unpair.1).bind fun t₂ ↦
        (decodeRCFTerm n b2.unpair.2.unpair.2).map (.eqTrans n t₁ t₂)
  | 11 => decFuncCong n b2.unpair.1 b2.unpair.2.unpair.1
      b2.unpair.2.unpair.2.unpair.1 b2.unpair.2.unpair.2.unpair.2
  | 12 => decRelCong n b2.unpair.1 b2.unpair.2.unpair.1
      b2.unpair.2.unpair.2.unpair.1 b2.unpair.2.unpair.2.unpair.2
  | _ => none

/-- Computable decoder `ℕ → Option RCFDer` inverting `encodeRCFDer`. -/
def decodeRCFDer (c : ℕ) : Option RCFDer :=
  let b := c.unpair.2
  match c.unpair.1 with
  | 0 => (Encodable.decode (α := RCFAxiom) b).map .ax
  | 13 =>
    if _h1 : b.unpair.1 < c then
      if _h2 : b.unpair.2 < c then
        (decodeRCFDer b.unpair.1).bind fun d₁ ↦ (decodeRCFDer b.unpair.2).map (.mp d₁)
      else none
    else none
  | 14 => if _h : b < c then (decodeRCFDer b).map .gen else none
  | 15 => if _h : b < c then (decodeRCFDer b).map .weaken else none
  | tag => decRCFDerLeaf tag b.unpair.1 b.unpair.2
termination_by c

/-- Definitional equation for `decodeRCFDer`. -/
theorem decodeRCFDer_def (c : ℕ) :
    decodeRCFDer c =
      let b := c.unpair.2
      let n := b.unpair.1
      let b2 := b.unpair.2
      match c.unpair.1 with
      | 0 => (Encodable.decode (α := RCFAxiom) b).map .ax
      | 1 => (decodeRCFFormula n b2.unpair.1).bind fun φ ↦
          (decodeRCFFormula n b2.unpair.2).map (.propK n φ)
      | 2 => (decodeRCFFormula n b2.unpair.1).bind fun φ ↦
          (decodeRCFFormula n b2.unpair.2.unpair.1).bind fun ψ ↦
            (decodeRCFFormula n b2.unpair.2.unpair.2).map (.propS n φ ψ)
      | 3 => (decodeRCFFormula n b2).map (.propDNE n)
      | 4 => (decodeRCFFormula (n + 1) b2.unpair.1).bind fun φ ↦
          (decodeRCFTerm n b2.unpair.2).map (.allInst n φ)
      | 5 => (decodeRCFFormula (n + 1) b2.unpair.1).bind fun φ ↦
          (decodeRCFFormula (n + 1) b2.unpair.2).map (.allDist n φ)
      | 6 => (decodeRCFFormula n b2).map (.allVac n)
      | 7 => (decodeRCFFormula n b2).map (.allNonempty n)
      | 8 => (decodeRCFTerm n b2).map (.eqRefl n)
      | 9 => (decodeRCFTerm n b2.unpair.1).bind fun t₁ ↦
          (decodeRCFTerm n b2.unpair.2).map (.eqSymm n t₁)
      | 10 => (decodeRCFTerm n b2.unpair.1).bind fun t₁ ↦
          (decodeRCFTerm n b2.unpair.2.unpair.1).bind fun t₂ ↦
            (decodeRCFTerm n b2.unpair.2.unpair.2).map (.eqTrans n t₁ t₂)
      | 11 =>
        let m := b2.unpair.1
        let fCode := b2.unpair.2.unpair.1
        let a1 := b2.unpair.2.unpair.2.unpair.1
        let a2 := b2.unpair.2.unpair.2.unpair.2
        (decodeRCFFunc m fCode).bind fun f ↦
          (((Denumerable.ofNat (List ℕ) a1).mapM (decodeRCFTerm n)).bind fun ys ↦
            if hlen : ys.length = m then some fun i ↦ ys[i.val]'(by omega) else none).bind
              fun ts₁ ↦
            (((Denumerable.ofNat (List ℕ) a2).mapM (decodeRCFTerm n)).bind fun ys ↦
              if hlen : ys.length = m then some fun i ↦ ys[i.val]'(by omega) else none).map
              (.funcCong n m f ts₁)
      | 12 =>
        let m := b2.unpair.1
        let rCode := b2.unpair.2.unpair.1
        let a1 := b2.unpair.2.unpair.2.unpair.1
        let a2 := b2.unpair.2.unpair.2.unpair.2
        (decodeRCFRel m rCode).bind fun R ↦
          (((Denumerable.ofNat (List ℕ) a1).mapM (decodeRCFTerm n)).bind fun ys ↦
            if hlen : ys.length = m then some fun i ↦ ys[i.val]'(by omega) else none).bind
              fun ts₁ ↦
            (((Denumerable.ofNat (List ℕ) a2).mapM (decodeRCFTerm n)).bind fun ys ↦
              if hlen : ys.length = m then some fun i ↦ ys[i.val]'(by omega) else none).map
              (.relCong n m R ts₁)
      | 13 =>
        if b.unpair.1 < c then
          if b.unpair.2 < c then
            (decodeRCFDer b.unpair.1).bind fun d₁ ↦ (decodeRCFDer b.unpair.2).map (.mp d₁)
          else none
        else none
      | 14 => if b < c then (decodeRCFDer b).map .gen else none
      | 15 => if b < c then (decodeRCFDer b).map .weaken else none
      | _ => none := by
  conv_lhs => rw [decodeRCFDer]
  dsimp only
  generalize c.unpair.1 = tag
  rcases tag with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | tag <;>
    simp [decRCFDerLeaf, decFuncCong, decRelCong, decodeTermTuple_eq_mapM]

/-- `decodeRCFDer` is a left inverse to `encodeRCFDer`. -/
@[simp] theorem decodeRCFDer_encodeRCFDer (d : RCFDer) :
    decodeRCFDer (encodeRCFDer d) = some d := by
  induction d with
  | ax _ => rw [decodeRCFDer]; simp [encodeRCFDer]
  | mp d₁ d₂ ih₁ ih₂ =>
    rw [decodeRCFDer]
    have h1 := lt_tag_pair_left (t := 13) (a := encodeRCFDer d₁) (b := encodeRCFDer d₂) (by omega)
    have h2 := lt_tag_pair_right (t := 13) (a := encodeRCFDer d₁) (b := encodeRCFDer d₂)
      (by omega)
    simp only [encodeRCFDer, Nat.unpair_pair] at h1 h2 ⊢
    simp [h1, h2, ih₁, ih₂]
  | gen d ih =>
    rw [decodeRCFDer]
    have h := lt_tag_pair_single (t := 14) (a := encodeRCFDer d) (by omega)
    simp only [encodeRCFDer, Nat.unpair_pair] at h ⊢
    simp [h, ih]
  | weaken d ih =>
    rw [decodeRCFDer]
    have h := lt_tag_pair_single (t := 15) (a := encodeRCFDer d) (by omega)
    simp only [encodeRCFDer, Nat.unpair_pair] at h ⊢
    simp [h, ih]
  | _ =>
    rw [decodeRCFDer]
    simp only [encodeRCFDer, Nat.unpair_pair]
    simp only [decRCFDerLeaf, Nat.unpair_pair]
    simp [decFuncCong, decRelCong, decodeTermTuple_encode]

/-- Injectivity of the Gödel encoding `encodeRCFDer`. -/
theorem encodeRCFDer_injective : Function.Injective encodeRCFDer := fun _ _ h ↦ by
  have := congrArg decodeRCFDer h; simpa using this

/-- `Encodable` instance on `RCFDer` backed by `encodeRCFDer` and `decodeRCFDer`. -/
instance instEncodableRCFDer : Encodable RCFDer where
  encode := encodeRCFDer
  decode := decodeRCFDer
  encodek := decodeRCFDer_encodeRCFDer

/-- Decidable equality on `RCFDer` derived from `encodeRCFDer_injective`. -/
instance instDecidableEqRCFDer : DecidableEq RCFDer :=
  fun d₁ d₂ ↦ decidable_of_iff (encodeRCFDer d₁ = encodeRCFDer d₂) encodeRCFDer_injective.eq_iff

/-- Computable proof-tree checker returning the derived bound-variable scope and bounded
formula. -/
def RCFDer.check :
    RCFDer → Option ((k : ℕ) × (Language.ring.sum Language.order).BoundedFormula Empty k)
  | .ax a => some ⟨0, a.toSentence⟩
  | .propK n φ ψ => some ⟨n, φ ⟹ (ψ ⟹ φ)⟩
  | .propS n φ ψ χ => some ⟨n, (φ ⟹ (ψ ⟹ χ)) ⟹ ((φ ⟹ ψ) ⟹ (φ ⟹ χ))⟩
  | .propDNE n φ => some ⟨n, φ.not.not ⟹ φ⟩
  | .allInst n φ t => some ⟨n, φ.all ⟹ φ.substLast t⟩
  | .allDist n φ ψ => some ⟨n, (φ ⟹ ψ).all ⟹ (φ.all ⟹ ψ.all)⟩
  | .allVac n φ => some ⟨n, φ ⟹ (φ.liftAt 1 n).all⟩
  | .allNonempty n φ => some ⟨n, (φ.liftAt 1 n).all ⟹ φ⟩
  | .eqRefl n t => some ⟨n, t.bdEqual t⟩
  | .eqSymm n t₁ t₂ => some ⟨n, t₁.bdEqual t₂ ⟹ t₂.bdEqual t₁⟩
  | .eqTrans n t₁ t₂ t₃ => some ⟨n, t₁.bdEqual t₂ ⟹ (t₂.bdEqual t₃ ⟹ t₁.bdEqual t₃)⟩
  | .funcCong _ _ f ts₁ ts₂ => some ⟨_, (List.ofFn fun i ↦ (ts₁ i).bdEqual (ts₂ i)).foldr
      BoundedFormula.imp ((Term.func f ts₁).bdEqual (Term.func f ts₂))⟩
  | .relCong _ _ R ts₁ ts₂ => some ⟨_, (List.ofFn fun i ↦ (ts₁ i).bdEqual (ts₂ i)).foldr
      BoundedFormula.imp ((BoundedFormula.rel R ts₁) ⟹ (BoundedFormula.rel R ts₂))⟩
  | .mp d₁ d₂ => match d₁.check, d₂.check with
    | some ⟨k₁, .imp φ ψ⟩, some ⟨k₂, φ'⟩ =>
      if h : k₁ = k₂ then
        if encodeBoundedFormula (h ▸ φ) == encodeBoundedFormula φ' then some ⟨k₁, ψ⟩ else none
      else none
    | _, _ => none
  | .gen d => match d.check with | some ⟨k + 1, φ⟩ => some ⟨k, φ.all⟩ | _ => none
  | .weaken d => match d.check with | some ⟨k, φ⟩ => some ⟨k + 1, φ.liftAt 1 k⟩ | _ => none

/-- Definitional equation for `RCFDer.check`. -/
theorem RCFDer.check_def (d : RCFDer) : d.check = match d with
    | .ax a => some ⟨0, a.toSentence⟩
    | .propK n φ ψ => some ⟨n, φ ⟹ (ψ ⟹ φ)⟩
    | .propS n φ ψ χ => some ⟨n, (φ ⟹ (ψ ⟹ χ)) ⟹ ((φ ⟹ ψ) ⟹ (φ ⟹ χ))⟩
    | .propDNE n φ => some ⟨n, φ.not.not ⟹ φ⟩
    | .allInst n φ t => some ⟨n, φ.all ⟹ φ.substLast t⟩
    | .allDist n φ ψ => some ⟨n, (φ ⟹ ψ).all ⟹ (φ.all ⟹ ψ.all)⟩
    | .allVac n φ => some ⟨n, φ ⟹ (φ.liftAt 1 n).all⟩
    | .allNonempty n φ => some ⟨n, (φ.liftAt 1 n).all ⟹ φ⟩
    | .eqRefl n t => some ⟨n, t.bdEqual t⟩
    | .eqSymm n t₁ t₂ => some ⟨n, t₁.bdEqual t₂ ⟹ t₂.bdEqual t₁⟩
    | .eqTrans n t₁ t₂ t₃ => some ⟨n, t₁.bdEqual t₂ ⟹ (t₂.bdEqual t₃ ⟹ t₁.bdEqual t₃)⟩
    | .funcCong _ _ f ts₁ ts₂ => some ⟨_, (List.ofFn fun i ↦ (ts₁ i).bdEqual (ts₂ i)).foldr
        BoundedFormula.imp ((Term.func f ts₁).bdEqual (Term.func f ts₂))⟩
    | .relCong _ _ R ts₁ ts₂ => some ⟨_, (List.ofFn fun i ↦ (ts₁ i).bdEqual (ts₂ i)).foldr
        BoundedFormula.imp ((BoundedFormula.rel R ts₁) ⟹ (BoundedFormula.rel R ts₂))⟩
    | .mp d₁ d₂ => match d₁.check, d₂.check with
      | some ⟨k₁, .imp φ ψ⟩, some ⟨k₂, φ'⟩ =>
        if h : k₁ = k₂ then
          if encodeBoundedFormula (h ▸ φ) == encodeBoundedFormula φ' then some ⟨k₁, ψ⟩ else none
        else none
      | _, _ => none
    | .gen d => match d.check with | some ⟨k + 1, φ⟩ => some ⟨k, φ.all⟩ | _ => none
    | .weaken d => match d.check with
        | some ⟨k, φ⟩ => some ⟨k + 1, φ.liftAt 1 k⟩ | _ => none := by cases d <;> rfl

/-- Soundness of `RCFDer.check` with respect to `Theory.RCF.Provable`. -/
theorem RCFDer.provable_of_check {d : RCFDer} {k : ℕ}
    {φ : (Language.ring.sum Language.order).BoundedFormula Empty k}
    (h : d.check = some ⟨k, φ⟩) : Theory.RCF.Provable φ := by
  induction d generalizing k φ with
  | mp d₁ d₂ ih₁ ih₂ =>
    rw [RCFDer.check_def] at h
    cases hc₁ : d₁.check with
    | none => simp [hc₁] at h
    | some p₁ =>
      cases hc₂ : d₂.check with
      | none => simp [hc₁, hc₂] at h
      | some p₂ =>
        rcases p₁ with ⟨k₁, χ₁⟩; rcases p₂ with ⟨k₂, χ₂⟩
        cases χ₁ with
        | imp ψ₁ ψ₂ =>
          simp only [hc₁, hc₂] at h; split_ifs at h with hk heq
          subst hk
          have hψ : ψ₁ = χ₂ := encodeBoundedFormula_injective (beq_iff_eq.mp heq)
          subst hψ; simp only [Option.some.injEq, Sigma.mk.inj_iff] at h
          rcases h with ⟨rfl, hφ⟩; obtain rfl := eq_of_heq hφ; exact .mp (ih₁ hc₁) (ih₂ hc₂)
        | _ => simp [hc₁, hc₂] at h
  | gen d ih =>
    rw [RCFDer.check_def] at h
    cases hc : d.check with
    | none => simp [hc] at h
    | some p =>
      rcases p with ⟨m, ψ⟩; cases m with
      | zero => simp [hc] at h
      | succ _ =>
        simp only [hc, Option.some.injEq, Sigma.mk.inj_iff] at h
        rcases h with ⟨rfl, hφ⟩; obtain rfl := eq_of_heq hφ; exact .gen (ih hc)
  | weaken d ih =>
    rw [RCFDer.check_def] at h
    cases hc : d.check with
    | none => simp [hc] at h
    | some p =>
      rcases p with ⟨m, ψ⟩; simp only [hc, Option.some.injEq, Sigma.mk.inj_iff] at h
      rcases h with ⟨rfl, hφ⟩; obtain rfl := eq_of_heq hφ; exact .weaken (ih hc)
  | _ =>
    rw [RCFDer.check_def] at h; simp only [Option.some.injEq, Sigma.mk.inj_iff] at h
    rcases h with ⟨rfl, hφ⟩; obtain rfl := eq_of_heq hφ
    first
    | exact computableRCFTheory_provable_iff_RCF.mp
        (.ax (RCFAxiom.toSentence_mem_computableRCF _))
    | constructor!

/-- Completeness of `RCFDer.check` with respect to `computableRCFTheory.Provable`. -/
theorem exists_rcfDer_of_computable_provable {k : ℕ}
    {φ : (Language.ring.sum Language.order).BoundedFormula Empty k}
    (h : computableRCFTheory.Provable φ) : ∃ d : RCFDer, d.check = some ⟨k, φ⟩ := by
  induction h with
  | ax hmem =>
    obtain ⟨a, ha⟩ := exists_rcfAxiom_of_mem_computableRCF hmem
    exact ⟨.ax a, by rw [RCFDer.check_def]; simp [ha]⟩
  | propK _ _ => exact ⟨.propK _ _ _, rfl⟩
  | propS _ _ _ => exact ⟨.propS _ _ _ _, rfl⟩
  | propDNE _ => exact ⟨.propDNE _ _, rfl⟩
  | allInst _ _ => exact ⟨.allInst _ _ _, rfl⟩
  | allDist _ _ => exact ⟨.allDist _ _ _, rfl⟩
  | allVac _ => exact ⟨.allVac _ _, rfl⟩
  | allNonempty _ => exact ⟨.allNonempty _ _, rfl⟩
  | eqRefl _ => exact ⟨.eqRefl _ _, rfl⟩
  | eqSymm _ _ => exact ⟨.eqSymm _ _ _, rfl⟩
  | eqTrans _ _ _ => exact ⟨.eqTrans _ _ _ _, rfl⟩
  | funcCong _ _ _ => exact ⟨.funcCong _ _ _ _ _, rfl⟩
  | relCong _ _ _ => exact ⟨.relCong _ _ _ _ _, rfl⟩
  | mp _ _ ih₁ ih₂ =>
    obtain ⟨d₁, h₁⟩ := ih₁; obtain ⟨d₂, h₂⟩ := ih₂
    exact ⟨.mp d₁ d₂, by rw [RCFDer.check_def]; simp [h₁, h₂]⟩
  | gen _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨.gen d, by rw [RCFDer.check_def]; simp [hd]⟩
  | weaken _ ih =>
    obtain ⟨d, hd⟩ := ih; exact ⟨.weaken d, by rw [RCFDer.check_def]; simp [hd]⟩

/-- Completeness of `RCFDer.check` with respect to `Theory.RCF.Provable`. -/
theorem exists_rcfDer_of_provable {k : ℕ}
    {φ : (Language.ring.sum Language.order).BoundedFormula Empty k}
    (h : Theory.RCF.Provable φ) : ∃ d : RCFDer, d.check = some ⟨k, φ⟩ := by
  induction h with
  | ax hmem =>
    exact exists_rcfDer_of_computable_provable (computableRCFTheory_provable_iff_RCF.mpr
      (.ax hmem))
  | propK _ _ => exact ⟨.propK _ _ _, rfl⟩
  | propS _ _ _ => exact ⟨.propS _ _ _ _, rfl⟩
  | propDNE _ => exact ⟨.propDNE _ _, rfl⟩
  | allInst _ _ => exact ⟨.allInst _ _ _, rfl⟩
  | allDist _ _ => exact ⟨.allDist _ _ _, rfl⟩
  | allVac _ => exact ⟨.allVac _ _, rfl⟩
  | allNonempty _ => exact ⟨.allNonempty _ _, rfl⟩
  | eqRefl _ => exact ⟨.eqRefl _ _, rfl⟩
  | eqSymm _ _ => exact ⟨.eqSymm _ _ _, rfl⟩
  | eqTrans _ _ _ => exact ⟨.eqTrans _ _ _ _, rfl⟩
  | funcCong _ _ _ => exact ⟨.funcCong _ _ _ _ _, rfl⟩
  | relCong _ _ _ => exact ⟨.relCong _ _ _ _ _, rfl⟩
  | mp _ _ ih₁ ih₂ =>
    obtain ⟨d₁, h₁⟩ := ih₁; obtain ⟨d₂, h₂⟩ := ih₂
    exact ⟨.mp d₁ d₂, by rw [RCFDer.check_def]; simp [h₁, h₂]⟩
  | gen _ ih => obtain ⟨d, hd⟩ := ih; exact ⟨.gen d, by rw [RCFDer.check_def]; simp [hd]⟩
  | weaken _ ih =>
    obtain ⟨d, hd⟩ := ih; exact ⟨.weaken d, by rw [RCFDer.check_def]; simp [hd]⟩

end DerivationCalculus

/-! ### 4. Concrete Positive and Negative Witnesses -/

section RCFCalculusWitnesses

/-- Positive witness: applying `.gen` to `eqRefl 1 (&0)` passes `RCFDer.check` and derives the
closed sentence `∀' (&0 =' &0)`. -/
theorem rcfDer_check_gen_eqRefl_witness :
    (RCFDer.gen (.eqRefl 1 (&0))).check =
      some ⟨0, (∀' ((&0 : (Language.ring.sum Language.order).Term (Empty ⊕ Fin 1)) =' &0) :
        (Language.ring.sum Language.order).Sentence)⟩ := by rfl

/-- Positive witness: `∀' (&0 =' &0)` is provable from `Theory.RCF`. -/
theorem rcf_provable_all_eq_self_witness :
    Theory.RCF.Provable
      (∀' ((&0 : (Language.ring.sum Language.order).Term (Empty ⊕ Fin 1)) =' &0)) :=
  RCFDer.provable_of_check rcfDer_check_gen_eqRefl_witness

/-- Positive witness: `decodeRCFTerm 1` recovers the bound variable `&0` from its Gödel code. -/
theorem decodeRCFTerm_var_zero_witness :
    decodeRCFTerm 1
      (encodeTerm ((&0 : (Language.ring.sum Language.order).Term (Empty ⊕ Fin 1)))) =
      some (&0) :=
  decodeRCFTerm_encodeTerm _

/-- Negative witness: applying `.gen` to a closed axiom leaf (`scope 0`) fails
`RCFDer.check`. -/
theorem rcfDer_check_gen_ax_none_witness : (RCFDer.gen (.ax .refl)).check = none := by rfl

/-- Negative witness: `decodeRCFFunc 5 0 = none` because the ordered-ring signature has no
`5`-ary function symbols. -/
theorem decodeRCFFunc_five_zero_none_witness : decodeRCFFunc 5 0 = none := by rfl

/-- Negative witness: `decodeRCFRel 0 0 = none` because the ordered-ring signature has no
`0`-ary relation symbols. -/
theorem decodeRCFRel_zero_zero_none_witness : decodeRCFRel 0 0 = none := by rfl

end RCFCalculusWitnesses

end FirstOrder.OrderedRing
