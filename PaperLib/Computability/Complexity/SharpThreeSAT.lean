module

public import PaperLib.Computability.Complexity.OracleReduction
public import PaperLib.Computability.Complexity.ThreeSAT
public import PaperLib.Computability.Complexity.Valiant

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# `#P`-Completeness of `#3SAT` and Strict `#3SAT`

Formalizes solution counting for 3-CNF (`Computability.threeSATCount`) and strict 3-CNF formulas
whose clauses each contain three pairwise distinct variables
(`Computability.StrictThreeSATInstance`, `Computability.strictThreeSATCount`), proves unconditional
`#P`-membership under standard Lean axioms, constructs polynomial-time range validators, decoders,
and turn-key single-query oracle combinators for `StrictThreeSATInstance`, proves an exact
parsimonious polynomial-time reduction from `Computability.ZeroOneMat` to `StrictThreeSATInstance`
under standard Lean axioms, records polynomial-time empty-clause base cases and distinct-variable
sharpness counterexamples, and derives unconditional `#P`-hardness and `#P`-completeness of both
`strictThreeSATCount` and `threeSATCount` under standard Lean axioms from
`Computability.valiant_permanent_isSharpPHard`.

## Main declarations

- **Carriers and `#P`-membership**: `Computability.threeSATCount`,
  `Computability.ThreeSATClause.HasDistinctVars`, `Computability.StrictThreeSATInstance`,
  `Computability.encodeStrictThreeSAT`, `Computability.strictThreeSATCount`,
  `Computability.threeSATCount_inSharpP`, `Computability.strictThreeSATCount_inSharpP`.
- **Validation, decoding, and oracle combinator**: `Computability.isValidStrictThreeSATCode`,
  `Computability.decodeStrictThreeSATCode`, `Computability.isValidStrictThreeSATCode_eq_true_iff`,
  `Computability.computableInPolyTime_isValidStrictThreeSATCode`,
  `Computability.computableInPolyTime_decodeStrictThreeSATCode`,
  `Computability.computableInPolyTimeWithOracle_oracleOf_strictThreeSAT`.
- **Parsimonious reduction and completeness**: `Computability.zeroOnePermToStrictThreeSAT`,
  `Computability.strictThreeSATCount_zeroOnePermToStrictThreeSAT`,
  `Computability.computableInPolyTime_zeroOnePermToStrictThreeSAT`,
  `Computability.computableInPolyTimeWithOracle_zeroOnePerm_to_strictThreeSAT`,
  `Computability.computableInPolyTimeWithOracle_strictThreeSAT_to_threeSAT`,
  `Computability.strictThreeSATCount_isSharpPHard`,
  `Computability.strictThreeSATCount_isSharpPComplete`, `Computability.threeSATCount_isSharpPHard`,
  `Computability.threeSATCount_isSharpPComplete`.

## References

* Weiming Feng, Yucheng Fu, Minji Yang, Anqi Zhang, *On Computing Total Variation Distance
  Between Mixtures of Product Distributions*, arXiv:2605.03839 (2026) (source licensed under CC
  BY 4.0).
-/

public section

namespace Computability

/-! ### Section 1: `#3SAT`, `StrictThreeSATInstance`, and Unconditional `#P`-Membership -/

/-- Exact number of truth assignments `τ : Fin Φ.numVars → Bool` satisfying every clause of `Φ`. -/
@[expose]
def threeSATCount (Φ : ThreeSATInstance) : ℕ :=
  (Finset.univ.filter fun τ : Fin Φ.numVars → Bool ↦ ∀ c ∈ Φ.clauses, c.Satisfies τ).card

lemma threeSATCount_def (Φ : ThreeSATInstance) :
    threeSATCount Φ =
      (Finset.univ.filter fun τ : Fin Φ.numVars → Bool ↦ ∀ c ∈ Φ.clauses, c.Satisfies τ).card := rfl

/-- Equivalent `Nat.card` characterization of `threeSATCount`. -/
theorem threeSATCount_eq_natCard (Φ : ThreeSATInstance) :
    threeSATCount Φ = Nat.card {τ : Fin Φ.numVars → Bool // ∀ c ∈ Φ.clauses, c.Satisfies τ} :=
  (Nat.subtype_card _ fun _ ↦ by simp).symm

/-- `threeSATCount Φ` is positive if and only if `Φ` is satisfiable. -/
@[simp, grind =]
theorem threeSATCount_pos_iff {Φ : ThreeSATInstance} :
    0 < threeSATCount Φ ↔ Φ.IsSatisfiable := by
  simp [threeSATCount_def, Finset.card_pos, Finset.Nonempty, ThreeSATInstance.isSatisfiable_iff]

namespace ThreeSATClause

/-- Predicate stating that the three literals of `c : ThreeSATClause n` reference pairwise
distinct variable indices in `Fin n`. -/
@[expose]
def HasDistinctVars {n : ℕ} (c : ThreeSATClause n) : Prop :=
  c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1

lemma hasDistinctVars_def {n : ℕ} (c : ThreeSATClause n) :
    c.HasDistinctVars = (c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1) := rfl

@[simp, grind =]
lemma hasDistinctVars_iff {n : ℕ} {c : ThreeSATClause n} :
    c.HasDistinctVars ↔ c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1 := Iff.rfl

/-- Decidability of `ThreeSATClause.HasDistinctVars`. -/
instance instDecidableHasDistinctVars {n : ℕ} (c : ThreeSATClause n) :
    Decidable c.HasDistinctVars :=
  inferInstanceAs (Decidable (c.1.1 ≠ c.2.1.1 ∧ c.1.1 ≠ c.2.2.1 ∧ c.2.1.1 ≠ c.2.2.1))

/-- Any 3-SAT clause with three pairwise distinct variables requires at least `3` variables. -/
theorem HasDistinctVars.three_le {n : ℕ} {c : ThreeSATClause n} (hc : c.HasDistinctVars) :
    3 ≤ n := by
  rcases c with ⟨⟨⟨a, _⟩, _⟩, ⟨⟨b, _⟩, _⟩, ⟨⟨d, _⟩, _⟩⟩
  simp only [hasDistinctVars_iff, ne_eq, Fin.mk.injEq] at hc; omega

/-- For any strict 3-clause `c` (`c.HasDistinctVars`), exactly `2 ^ (n - 3)` assignments on `Fin n`
falsify `c`. -/
theorem card_not_satisfies_of_hasDistinctVars {n : ℕ} {c : ThreeSATClause n}
    (hc : c.HasDistinctVars) :
    (Finset.univ.filter fun τ : Fin n → Bool ↦ ¬ c.Satisfies τ).card = 2 ^ (n - 3) := by
  rcases hc with ⟨h12, h13, h23⟩
  let S : Finset (Fin n) := {c.1.1, c.2.1.1, c.2.2.1}
  have hSc : Sᶜ.card = n - 3 := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_insert_of_notMem (by simp [h12, h13]),
      Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]
  have hbij : {τ : Fin n → Bool // ¬ c.Satisfies τ} ≃ ({i : Fin n // i ∈ Sᶜ} → Bool) :=
    { toFun := fun τ i ↦ τ.val i.val
      invFun := fun g ↦ ⟨fun i ↦
        if h1 : i = c.1.1 then !c.1.2 else if h2 : i = c.2.1.1 then !c.2.1.2
        else if h3 : i = c.2.2.1 then !c.2.2.2 else g ⟨i, by simp [S, h1, h2, h3]⟩,
        by simp [satisfies_iff, h12.symm, h13.symm, h23.symm]⟩
      left_inv := fun ⟨τ, hτ⟩ ↦ Subtype.ext <| funext fun i ↦ by
        simp only [satisfies_iff, not_or] at hτ
        by_cases h1 : i = c.1.1; · subst h1; simp [Bool.eq_not_of_ne hτ.1]
        by_cases h2 : i = c.2.1.1; · subst h2; simp [h1, Bool.eq_not_of_ne hτ.2.1]
        by_cases h3 : i = c.2.2.1; · subst h3; simp [h1, h2, Bool.eq_not_of_ne hτ.2.2]
        simp [h1, h2, h3]
      right_inv := fun g ↦ funext fun ⟨i, hi⟩ ↦ by
        simp only [Finset.mem_compl, S, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [hi.1, hi.2.1, hi.2.2] }
  have hcard := Fintype.card_congr hbij
  rwa [Fintype.card_subtype, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hSc] at hcard

/-- For any strict 3-clause `c` (`c.HasDistinctVars`), exactly `7 * 2 ^ (n - 3)` assignments on
`Fin n` satisfy `c`. -/
theorem card_satisfies_of_hasDistinctVars {n : ℕ} {c : ThreeSATClause n}
    (hc : c.HasDistinctVars) :
    (Finset.univ.filter fun τ : Fin n → Bool ↦ c.Satisfies τ).card = 7 * 2 ^ (n - 3) := by
  have htot := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n → Bool))) (fun τ ↦ c.Satisfies τ)
  rw [card_not_satisfies_of_hasDistinctVars hc, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at htot
  have hpow : 2 ^ n = 8 * 2 ^ (n - 3) :=
    calc 2 ^ n = 2 ^ (3 + (n - 3)) := congrArg (2 ^ ·) (by have := hc.three_le; omega)
      _ = 8 * 2 ^ (n - 3) := by rw [pow_add]; rfl
  omega

end ThreeSATClause

/-- Canonical carrier for strict 3-SAT instances: a `ThreeSATInstance` in which every clause has
three pairwise distinct variables. -/
structure StrictThreeSATInstance extends ThreeSATInstance where
  /-- Every clause in `clauses` references three pairwise distinct variables. -/
  distinctVars : ∀ c ∈ clauses, c.HasDistinctVars
  deriving DecidableEq

/-- The forgetful projection `StrictThreeSATInstance.toThreeSATInstance` is injective. -/
theorem StrictThreeSATInstance.toThreeSATInstance_injective :
    Function.Injective StrictThreeSATInstance.toThreeSATInstance := by
  rintro ⟨Φ₁, _⟩ ⟨Φ₂, _⟩ h; cases h; rfl

/-- Extensionality for `StrictThreeSATInstance`. -/
@[ext]
theorem StrictThreeSATInstance.ext {Φ₁ Φ₂ : StrictThreeSATInstance}
    (hn : Φ₁.numVars = Φ₂.numVars) (hc : HEq Φ₁.clauses Φ₂.clauses) : Φ₁ = Φ₂ :=
  StrictThreeSATInstance.toThreeSATInstance_injective (ThreeSATInstance.ext hn hc)

/-- Canonical prefix-free unary bit-string encoding of `Φ : StrictThreeSATInstance`. -/
@[expose]
def encodeStrictThreeSAT (Φ : StrictThreeSATInstance) : List Bool :=
  encodeThreeSAT Φ.toThreeSATInstance

lemma encodeStrictThreeSAT_def (Φ : StrictThreeSATInstance) :
    encodeStrictThreeSAT Φ = encodeThreeSAT Φ.toThreeSATInstance := rfl

/-- `encodeStrictThreeSAT` is injective on `StrictThreeSATInstance`. -/
theorem encodeStrictThreeSAT_injective : Function.Injective encodeStrictThreeSAT :=
  encodeThreeSAT_injective.comp StrictThreeSATInstance.toThreeSATInstance_injective

/-- Variable count `Φ.numVars` is bounded by `(encodeStrictThreeSAT Φ).length`. -/
theorem le_length_encodeStrictThreeSAT (Φ : StrictThreeSATInstance) :
    Φ.numVars ≤ (encodeStrictThreeSAT Φ).length :=
  le_length_encodeThreeSAT Φ.toThreeSATInstance

/-- Bit-length lower bound `1 + 6 * Φ.clauses.length ≤ (encodeStrictThreeSAT Φ).length`. -/
theorem one_add_six_mul_clauses_le_length_encodeStrictThreeSAT (Φ : StrictThreeSATInstance) :
    1 + 6 * Φ.clauses.length ≤ (encodeStrictThreeSAT Φ).length :=
  one_add_six_mul_clauses_le_length_encodeThreeSAT Φ.toThreeSATInstance

/-- Number of satisfying assignments of `Φ : StrictThreeSATInstance`. -/
@[expose]
def strictThreeSATCount (Φ : StrictThreeSATInstance) : ℕ :=
  threeSATCount Φ.toThreeSATInstance

lemma strictThreeSATCount_def (Φ : StrictThreeSATInstance) :
    strictThreeSATCount Φ = threeSATCount Φ.toThreeSATInstance := rfl

/-- Equivalent `Nat.card` characterization of `strictThreeSATCount`. -/
theorem strictThreeSATCount_eq_natCard (Φ : StrictThreeSATInstance) :
    strictThreeSATCount Φ =
      Nat.card {τ : Fin Φ.numVars → Bool // ∀ c ∈ Φ.clauses, c.Satisfies τ} :=
  threeSATCount_eq_natCard Φ.toThreeSATInstance

/-- `strictThreeSATCount Φ` is positive if and only if `Φ.toThreeSATInstance` is satisfiable. -/
@[simp, grind =]
theorem strictThreeSATCount_pos_iff {Φ : StrictThreeSATInstance} :
    0 < strictThreeSATCount Φ ↔ Φ.toThreeSATInstance.IsSatisfiable :=
  threeSATCount_pos_iff

section PolyCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end PolyCombinators

private def threeSATVerifier (p : ThreeSATInstance × List Bool) : Bool :=
  decide (p.2.length = p.1.numVars) &&
    (List.range p.1.clauses.length).all fun j ↦
      (p.2.getD (clauseLit1Var p.1 j) false == clauseLit1Pol p.1 j) ||
      (p.2.getD (clauseLit2Var p.1 j) false == clauseLit2Pol p.1 j) ||
      (p.2.getD (clauseLit3Var p.1 j) false == clauseLit3Pol p.1 j)

private lemma threeSATVerifier_eq_true_iff (Φ : ThreeSATInstance) (w : List Bool) :
    threeSATVerifier (Φ, w) = true ↔
      w.length = Φ.numVars ∧ ∀ c ∈ Φ.clauses, c.Satisfies (fun v ↦ w.getD v.val false) := by
  simp only [threeSATVerifier, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, beq_iff_eq]
  refine and_congr_right' ⟨fun h c hc ↦ ?_, fun h j hj ↦ ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc; have hj' := h j hj
    simp only [clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj, clauseLit2Var_of_lt hj,
      clauseLit2Pol_of_lt hj, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj] at hj'
    exact ThreeSATClause.satisfies_iff.mpr (hj'.elim (Or.imp id Or.inl) (Or.inr ∘ Or.inr))
  · simp only [clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj, clauseLit2Var_of_lt hj,
      clauseLit2Pol_of_lt hj, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj]
    exact (ThreeSATClause.satisfies_iff.mp (h (Φ.clauses[j]'hj) (List.getElem_mem hj))).elim
      (Or.inl ∘ Or.inl) (Or.imp Or.inr id)

/-- Unconditional `#P`-membership of `#3SAT` (`threeSATCount`), proved under standard Lean axioms.
-/
theorem threeSATCount_inSharpP : InSharpP encodeThreeSAT threeSATCount := by
  let enc := encodeProdList encodeThreeSAT (id : List Bool → List Bool)
  let encJ := encodeProdList enc unaryUnit
  have hΦj : ComputableInPolyTime encJ (encodeProdList encodeThreeSAT unaryUnit)
      (fun q ↦ (q.1.1, q.2)) := (pfst.comp pfst).prodMk psnd
  have hw : ComputableInPolyTime encJ (id : List Bool → List Bool) (fun q ↦ q.1.2) :=
    pfst.comp psnd
  have hV : ComputableInPolyTime enc encodeBool threeSATVerifier :=
    (peq (psnd.comp (computableInPolyTime_length _))
      (pfst.comp computableInPolyTime_numVars_threeSAT)).and <|
      (pfst.comp computableInPolyTime_numClauses_threeSAT).forall_lt <|
        (((pgetD hw (hΦj.comp computableInPolyTime_clauseLit1Var)).beq_bool
            (hΦj.comp computableInPolyTime_clauseLit1Pol)).or
          ((pgetD hw (hΦj.comp computableInPolyTime_clauseLit2Var)).beq_bool
            (hΦj.comp computableInPolyTime_clauseLit2Pol))).or
        ((pgetD hw (hΦj.comp computableInPolyTime_clauseLit3Var)).beq_bool
          (hΦj.comp computableInPolyTime_clauseLit3Pol))
  refine inSharpP_iff_natCard.mpr ⟨Polynomial.X, threeSATVerifier, hV, fun Φ ↦ ?_⟩
  rw [threeSATCount_eq_natCard]
  refine Nat.card_congr
    { toFun := fun ⟨τ, hτ⟩ ↦ ⟨List.ofFn τ,
        by simpa [Polynomial.eval_X] using le_length_encodeThreeSAT Φ,
        (threeSATVerifier_eq_true_iff Φ (List.ofFn τ)).mpr ⟨List.length_ofFn, fun c hc ↦ ?_⟩⟩
      invFun := fun ⟨w, _, hw⟩ ↦ ⟨fun v ↦ w.getD v.val false,
        ((threeSATVerifier_eq_true_iff Φ w).mp hw).2⟩
      left_inv := fun ⟨τ, _⟩ ↦ Subtype.ext <| funext fun v ↦ by simp [List.getD_eq_getElem?_getD]
      right_inv := fun ⟨w, _, hw⟩ ↦ Subtype.ext <| List.ext_getElem
        (by simp [((threeSATVerifier_eq_true_iff Φ w).mp hw).1]) fun i _ hi2 ↦ by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] }
  rw [show (fun v : Fin Φ.numVars ↦ (List.ofFn τ).getD v.val false) = τ from
    funext fun v ↦ by simp [List.getD_eq_getElem?_getD]]
  exact hτ c hc

/-- Unconditional `#P`-membership of strict `#3SAT` (`strictThreeSATCount`), proved under standard
Lean axioms. -/
theorem strictThreeSATCount_inSharpP : InSharpP encodeStrictThreeSAT strictThreeSATCount := by
  rcases inSharpP_iff.mp threeSATCount_inSharpP with ⟨q, V₀, hV₀, hcnt₀⟩
  have hto : ComputableInPolyTime encodeStrictThreeSAT encodeThreeSAT
      StrictThreeSATInstance.toThreeSATInstance :=
    ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl).of_encode_eq
      fun _ ↦ rfl
  exact inSharpP_iff.mpr ⟨q, fun p ↦ V₀ (p.1.toThreeSATInstance, p.2),
    ((pfst.comp hto).prodMk psnd).comp hV₀, fun Φ ↦ hcnt₀ Φ.toThreeSATInstance⟩

/-! ### Section 2: Polynomial-Time Code Validator, Decoder, and Oracle-Reduction Combinator -/

private lemma range_flatMap_eq_finRange {α : Type*} (m : ℕ) (g : ℕ → List α) :
    (List.range m).flatMap g = (List.finRange m).flatMap (fun j ↦ g j.val) := by
  rw [← show (List.finRange m).map Fin.val = List.range m from
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.flatMap_map]

private lemma flatMap_getD_fixed {α β : Type*} (k : ℕ) (f : α → List β)
    (hf : ∀ a, (f a).length = k) (d : β) :
    ∀ (L : List α) (j r : ℕ) (hj : j < L.length), r < k →
      (L.flatMap f).getD (j * k + r) d = (f (L[j]'hj)).getD r d
  | [], _, _, hj, _ => nomatch hj
  | a :: as, 0, r, _, hr => by
    rw [List.flatMap_cons, zero_mul, zero_add, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hf]; exact hr)]; simp [List.getD_eq_getElem?_getD]
  | a :: as, j + 1, r, hj, hr => by
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by rw [hf]; nlinarith)]
    simpa [hf, show (j + 1) * k + r - k = j * k + r by rw [Nat.add_one_mul]; omega,
      ← List.getD_eq_getElem?_getD] using
      flatMap_getD_fixed k f hf d as j r (Nat.lt_of_succ_lt_succ hj) hr

private def countFalseBits (s : List Bool) : ℕ :=
  (s.filterMap fun b ↦ if b then none else some ()).length

private def codeNumClauses (s : List Bool) : ℕ := (countFalseBits s - 1) / 6

private def reconstructUnaryCode (s : List Bool) : List Bool :=
  (List.range (1 + 6 * codeNumClauses s)).flatMap fun r ↦ encodeUnaryNat (nthUnaryToken s r)

private def validStrictClauseAt (s : List Bool) (j : ℕ) : Bool :=
  let n := nthUnaryToken s 0
  let v1 := nthUnaryToken s (6 * j + 1); let p1 := nthUnaryToken s (6 * j + 2)
  let v2 := nthUnaryToken s (6 * j + 3); let p2 := nthUnaryToken s (6 * j + 4)
  let v3 := nthUnaryToken s (6 * j + 5); let p3 := nthUnaryToken s (6 * j + 6)
  decide (v1 < n) && decide (v2 < n) && decide (v3 < n) &&
    !decide (v1 = v2) && !decide (v1 = v3) && !decide (v2 = v3) &&
    decide (p1 ≤ 1) && decide (p2 ≤ 1) && decide (p3 ≤ 1)

private lemma validStrictClauseAt_iff {s : List Bool} {j : ℕ} :
    validStrictClauseAt s j = true ↔
      nthUnaryToken s (6 * j + 1) < nthUnaryToken s 0 ∧
      nthUnaryToken s (6 * j + 3) < nthUnaryToken s 0 ∧
      nthUnaryToken s (6 * j + 5) < nthUnaryToken s 0 ∧
      nthUnaryToken s (6 * j + 1) ≠ nthUnaryToken s (6 * j + 3) ∧
      nthUnaryToken s (6 * j + 1) ≠ nthUnaryToken s (6 * j + 5) ∧
      nthUnaryToken s (6 * j + 3) ≠ nthUnaryToken s (6 * j + 5) ∧
      nthUnaryToken s (6 * j + 2) ≤ 1 ∧ nthUnaryToken s (6 * j + 4) ≤ 1 ∧
      nthUnaryToken s (6 * j + 6) ≤ 1 := by
  simp [validStrictClauseAt, Bool.and_eq_true, and_assoc]

/-- Boolean range validator deciding whether `s : List Bool` lies in
`Set.range encodeStrictThreeSAT`. -/
@[expose]
def isValidStrictThreeSATCode (s : List Bool) : Bool :=
  let kFalse := (s.filterMap fun b ↦ if b then none else some ()).length
  let m := (kFalse - 1) / 6; let n := nthUnaryToken s 0
  decide (kFalse = 1 + 6 * m) &&
    decide (s = (List.range (1 + 6 * m)).flatMap fun r ↦ encodeUnaryNat (nthUnaryToken s r)) &&
    (List.range m).all fun j ↦
      let v1 := nthUnaryToken s (6 * j + 1); let p1 := nthUnaryToken s (6 * j + 2)
      let v2 := nthUnaryToken s (6 * j + 3); let p2 := nthUnaryToken s (6 * j + 4)
      let v3 := nthUnaryToken s (6 * j + 5); let p3 := nthUnaryToken s (6 * j + 6)
      decide (v1 < n) && decide (v2 < n) && decide (v3 < n) &&
        !decide (v1 = v2) && !decide (v1 = v3) && !decide (v2 = v3) &&
        decide (p1 ≤ 1) && decide (p2 ≤ 1) && decide (p3 ≤ 1)

lemma isValidStrictThreeSATCode_def (s : List Bool) :
    isValidStrictThreeSATCode s =
      (let kFalse := (s.filterMap fun b ↦ if b then none else some ()).length
       let m := (kFalse - 1) / 6; let n := nthUnaryToken s 0
       decide (kFalse = 1 + 6 * m) &&
         decide (s = (List.range (1 + 6 * m)).flatMap fun r ↦
           encodeUnaryNat (nthUnaryToken s r)) &&
         (List.range m).all fun j ↦
           let v1 := nthUnaryToken s (6 * j + 1); let p1 := nthUnaryToken s (6 * j + 2)
           let v2 := nthUnaryToken s (6 * j + 3); let p2 := nthUnaryToken s (6 * j + 4)
           let v3 := nthUnaryToken s (6 * j + 5); let p3 := nthUnaryToken s (6 * j + 6)
           decide (v1 < n) && decide (v2 < n) && decide (v3 < n) &&
             !decide (v1 = v2) && !decide (v1 = v3) && !decide (v2 = v3) &&
             decide (p1 ≤ 1) && decide (p2 ≤ 1) && decide (p3 ≤ 1)) := rfl

private lemma isValidStrictThreeSATCode_eq_aux (s : List Bool) :
    isValidStrictThreeSATCode s =
      (decide (countFalseBits s = 1 + 6 * codeNumClauses s) &&
        decide (s = reconstructUnaryCode s) &&
        (List.range (codeNumClauses s)).all (validStrictClauseAt s)) := rfl

/-- Canonical total decoder `List Bool → StrictThreeSATInstance` inverting `encodeStrictThreeSAT` on
valid codes and returning the empty `0`-variable instance elsewhere. -/
def decodeStrictThreeSATCode (s : List Bool) : StrictThreeSATInstance :=
  if hs : isValidStrictThreeSATCode s = true then
    have hall : ∀ j < codeNumClauses s, validStrictClauseAt s j = true := fun j hj ↦ by
      rw [isValidStrictThreeSATCode_eq_aux] at hs
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hs; exact hs.2 j hj
    ⟨⟨nthUnaryToken s 0, (List.finRange (codeNumClauses s)).map fun j ↦
        let h := validStrictClauseAt_iff.mp (hall j.val j.isLt)
        ((⟨nthUnaryToken s (6 * j.val + 1), h.1⟩, decide (nthUnaryToken s (6 * j.val + 2) = 1)),
         (⟨nthUnaryToken s (6 * j.val + 3), h.2.1⟩, decide (nthUnaryToken s (6 * j.val + 4) = 1)),
         (⟨nthUnaryToken s (6 * j.val + 5), h.2.2.1⟩,
          decide (nthUnaryToken s (6 * j.val + 6) = 1)))⟩,
      fun c hc ↦ by
        rcases List.mem_map.mp hc with ⟨j, _, rfl⟩
        have h := validStrictClauseAt_iff.mp (hall j.val j.isLt)
        exact ⟨Fin.ne_of_val_ne h.2.2.2.1, Fin.ne_of_val_ne h.2.2.2.2.1,
          Fin.ne_of_val_ne h.2.2.2.2.2.1⟩⟩
  else ⟨⟨0, []⟩, fun _ hc ↦ nomatch hc⟩

private lemma encodeStrictThreeSAT_decodeStrictThreeSATCode_eq_ite (s : List Bool) :
    encodeStrictThreeSAT (decodeStrictThreeSATCode s) =
      if isValidStrictThreeSATCode s then s else [false] := by
  dsimp only [decodeStrictThreeSATCode]
  by_cases hs : isValidStrictThreeSATCode s = true
  · simp only [hs, ↓reduceDIte, ↓reduceIte, encodeStrictThreeSAT_def, encodeThreeSAT_def]
    have hs' := hs; rw [isValidStrictThreeSATCode_eq_aux] at hs'
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hs'
    let t (r : ℕ) := encodeUnaryNat (nthUnaryToken s r)
    let p (r : ℕ) := encodeUnaryNat (cond (decide (nthUnaryToken s r = 1)) 1 0)
    rw [List.flatMap_map]
    change t 0 ++ (List.finRange (codeNumClauses s)).flatMap
      (fun a ↦ t (6 * a.val + 1) ++ p (6 * a.val + 2) ++ t (6 * a.val + 3) ++
        p (6 * a.val + 4) ++ t (6 * a.val + 5) ++ p (6 * a.val + 6)) = s
    rw [← range_flatMap_eq_finRange (codeNumClauses s)
      (fun j ↦ t (6 * j + 1) ++ p (6 * j + 2) ++ t (6 * j + 3) ++
        p (6 * j + 4) ++ t (6 * j + 5) ++ p (6 * j + 6))]
    have hcond : ∀ x : ℕ, x ≤ 1 → cond (decide (x = 1)) 1 0 = x := by
      rintro (_ | _ | _) hx <;> [rfl; rfl; omega]
    have hbody : (List.range (codeNumClauses s)).flatMap
        (fun j ↦ t (6 * j + 1) ++ p (6 * j + 2) ++ t (6 * j + 3) ++
          p (6 * j + 4) ++ t (6 * j + 5) ++ p (6 * j + 6)) =
      (List.range (codeNumClauses s)).flatMap
        (fun j ↦ t (6 * j + 1) ++ t (6 * j + 2) ++ t (6 * j + 3) ++
          t (6 * j + 4) ++ t (6 * j + 5) ++ t (6 * j + 6)) :=
      List.flatMap_congr fun j hj ↦ by
        have h := validStrictClauseAt_iff.mp (hs'.2 j (List.mem_range.mp hj))
        dsimp only [p]
        rw [hcond _ h.2.2.2.2.2.2.1, hcond _ h.2.2.2.2.2.2.2.1, hcond _ h.2.2.2.2.2.2.2.2]
    have h6 : ∀ m, t 0 ++ (List.range m).flatMap (fun j ↦ t (6 * j + 1) ++ t (6 * j + 2) ++
          t (6 * j + 3) ++ t (6 * j + 4) ++ t (6 * j + 5) ++ t (6 * j + 6)) =
        (List.range (1 + 6 * m)).flatMap t := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        have hr : ∀ k, List.range (k + 6) = List.range k ++ [k, k + 1, k + 2, k + 3, k + 4, k + 5]
          := fun k ↦ by simp [List.range_succ, List.append_assoc]
        rw [List.range_succ, List.flatMap_append, ← List.append_assoc, ih,
          show 1 + 6 * (m + 1) = (1 + 6 * m) + 6 by omega, hr (1 + 6 * m), List.flatMap_append]
        congr 1
        simp [List.append_assoc, show 1 + 6 * m = 6 * m + 1 by omega,
          show 6 * m + 1 + 1 = 6 * m + 2 by omega, show 6 * m + 1 + 2 = 6 * m + 3 by omega,
          show 6 * m + 1 + 3 = 6 * m + 4 by omega, show 6 * m + 1 + 4 = 6 * m + 5 by omega,
          show 6 * m + 1 + 5 = 6 * m + 6 by omega]
    rw [hbody, h6 (codeNumClauses s)]; exact hs'.1.2.symm
  · simp only [hs, ↓reduceDIte, Bool.false_eq_true, encodeStrictThreeSAT_def, encodeThreeSAT_def]
    rfl

/-- Right-inverse round-trip: `encodeStrictThreeSAT` inverts `decodeStrictThreeSATCode` on valid
codes. -/
theorem encodeStrictThreeSAT_decodeStrictThreeSATCode {s : List Bool}
    (hs : isValidStrictThreeSATCode s = true) :
    encodeStrictThreeSAT (decodeStrictThreeSATCode s) = s := by
  rw [encodeStrictThreeSAT_decodeStrictThreeSATCode_eq_ite, hs]; rfl

/-- Every encoded `StrictThreeSATInstance` satisfies `isValidStrictThreeSATCode`. -/
@[simp, grind =]
theorem isValidStrictThreeSATCode_encodeStrictThreeSAT (Φ : StrictThreeSATInstance) :
    isValidStrictThreeSATCode (encodeStrictThreeSAT Φ) = true := by
  let cTok (c : ThreeSATClause Φ.numVars) : List ℕ :=
    [c.1.1.val, cond c.1.2 1 0, c.2.1.1.val, cond c.2.1.2 1 0, c.2.2.1.val, cond c.2.2.2 1 0]
  let ts : List ℕ := Φ.numVars :: Φ.clauses.flatMap cTok
  have henc : encodeStrictThreeSAT Φ = ts.flatMap encodeUnaryNat := by
    rw [encodeStrictThreeSAT_def, encodeThreeSAT_def, List.flatMap_cons, List.flatMap_assoc]
    congr 1; exact List.flatMap_congr fun _ _ ↦ by simp [cTok, List.append_assoc]
  have hts_len : ts.length = 1 + 6 * Φ.clauses.length := by
    simp [ts, cTok, List.length_flatMap, List.map_const', List.sum_replicate, Nat.add_comm,
      Nat.mul_comm]
  have hkF : countFalseBits (encodeStrictThreeSAT Φ) = 1 + 6 * Φ.clauses.length := by
    rw [henc, ← hts_len, countFalseBits]
    induction ts with
    | nil => rfl
    | cons k rest ih =>
      have hrep : (List.replicate k true).filterMap (fun b ↦ if b then none else some ()) = [] := by
        induction k with | zero => rfl | succ k ihk => simp [List.replicate_succ, ihk]
      rw [List.flatMap_cons, List.filterMap_append, encodeUnaryNat_def, List.filterMap_append, hrep]
      simpa using ih
  have hm : codeNumClauses (encodeStrictThreeSAT Φ) = Φ.clauses.length := by
    rw [codeNumClauses, hkF]; omega
  have htok : ∀ r, nthUnaryToken (encodeStrictThreeSAT Φ) r = ts.getD r 0 := fun r ↦ by
    rw [henc, nthUnaryToken_flatMap_encodeUnaryNat]
  have hts_eq : ts = (List.range ts.length).map (nthUnaryToken (encodeStrictThreeSAT Φ)) :=
    List.ext_getElem (by simp) fun r hr1 _ ↦ by
      simp [htok, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr1]
  have hrec : encodeStrictThreeSAT Φ = reconstructUnaryCode (encodeStrictThreeSAT Φ) := by
    rw [reconstructUnaryCode, hm, ← hts_len, ← List.flatMap_map, ← hts_eq, henc]
  rw [isValidStrictThreeSATCode_eq_aux, hkF, hm]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨by simp, hrec⟩, fun j hj ↦ validStrictClauseAt_iff.mpr ?_⟩
  have hget (r : ℕ) (hr : r < 6) :
      nthUnaryToken (encodeStrictThreeSAT Φ) (6 * j + (r + 1)) =
        (cTok (Φ.clauses[j]'hj)).getD r 0 := by
    rw [show 6 * j + (r + 1) = (j * 6 + r) + 1 by omega, htok, List.getD_cons_succ]
    exact flatMap_getD_fixed 6 cTok (fun _ ↦ rfl) 0 Φ.clauses j r hj hr
  have hn0 : nthUnaryToken (encodeStrictThreeSAT Φ) 0 = Φ.numVars := by rw [htok]; rfl
  have hd := Φ.distinctVars (Φ.clauses[j]'hj) (List.getElem_mem hj)
  have hc01 : ∀ b : Bool, (cond b 1 0 : ℕ) ≤ 1 := fun b ↦ by cases b <;> decide
  rw [hn0, hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
    hget 4 (by omega), hget 5 (by omega)]
  exact ⟨(Φ.clauses[j]'hj).1.1.isLt, (Φ.clauses[j]'hj).2.1.1.isLt, (Φ.clauses[j]'hj).2.2.1.isLt,
    Fin.val_ne_of_ne hd.1, Fin.val_ne_of_ne hd.2.1, Fin.val_ne_of_ne hd.2.2,
    hc01 _, hc01 _, hc01 _⟩

/-- Range characterization: `isValidStrictThreeSATCode s = true` iff
`s ∈ Set.range encodeStrictThreeSAT`. -/
theorem isValidStrictThreeSATCode_eq_true_iff {s : List Bool} :
    isValidStrictThreeSATCode s = true ↔ s ∈ Set.range encodeStrictThreeSAT :=
  ⟨fun hs ↦ ⟨decodeStrictThreeSATCode s, encodeStrictThreeSAT_decodeStrictThreeSATCode hs⟩,
   fun ⟨Φ, hΦ⟩ ↦ hΦ ▸ isValidStrictThreeSATCode_encodeStrictThreeSAT Φ⟩

/-- Left-inverse round-trip: `decodeStrictThreeSATCode` inverts `encodeStrictThreeSAT`. -/
@[simp, grind =]
theorem decodeStrictThreeSATCode_encodeStrictThreeSAT (Φ : StrictThreeSATInstance) :
    decodeStrictThreeSATCode (encodeStrictThreeSAT Φ) = Φ :=
  encodeStrictThreeSAT_injective <| encodeStrictThreeSAT_decodeStrictThreeSATCode <|
    isValidStrictThreeSATCode_encodeStrictThreeSAT Φ

private lemma computableInPolyTime_eq_boolList :
    ComputableInPolyTime
      (encodeProdList (id : List Bool → List Bool) (id : List Bool → List Bool))
      encodeBool (fun p ↦ decide (p.1 = p.2)) := by
  let idB := (id : List Bool → List Bool); let enc2 := encodeProdList idB idB
  have hlen := peq (ea := enc2) (pfst.comp (computableInPolyTime_length idB))
    (psnd.comp (computableInPolyTime_length idB))
  have hall := (pfst (ea := idB) (eb := idB).comp (computableInPolyTime_length idB)).forall_lt
    ((pgetD (pfst.comp pfst) psnd).beq_bool (pgetD (pfst.comp psnd) psnd))
  refine (hlen.and hall).of_eq fun ⟨u, v⟩ ↦ Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq]
  refine ⟨fun ⟨hl, h⟩ ↦ List.ext_getElem hl fun i hi1 hi2 ↦ ?_, fun h ↦ by subst h; simp⟩
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
    List.getElem?_eq_getElem hi2] using h i hi1

/-- `isValidStrictThreeSATCode` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_isValidStrictThreeSATCode :
    ComputableInPolyTime (id : List Bool → List Bool) encodeBool isValidStrictThreeSATCode := by
  let idB := (id : List Bool → List Bool)
  have hkF : ComputableInPolyTime idB unaryUnit countFalseBits :=
    (computableInPolyTime_filterMap (fun b : Bool ↦ if b then none else some ())).comp
      (computableInPolyTime_length (id : List Unit → List Unit))
  have hm : ComputableInPolyTime idB unaryUnit codeNumClauses :=
    pdiv (psub hkF (pconst 1)) (pconst 6)
  have h16m := padd (pconst 1) (pmul (pconst 6) hm)
  have hrec := h16m.build_flatMap_bool
    (computableInPolyTime_nthUnaryToken.comp computableInPolyTime_encodeUnaryNat)
  let encSJ := encodeProdList idB unaryUnit
  let tok (off : ℕ) : ComputableInPolyTime encSJ unaryUnit
      (fun p ↦ nthUnaryToken p.1 (6 * p.2 + off)) :=
    (pfst.prodMk (padd (pmul (pconst 6) psnd) (pconst off))).comp computableInPolyTime_nthUnaryToken
  have hn0 := (pfst (ea := idB) (eb := unaryUnit).prodMk (pconst 0)).comp
    computableInPolyTime_nthUnaryToken
  have hclause : ComputableInPolyTime encSJ encodeBool (fun p ↦ validStrictClauseAt p.1 p.2) :=
    ((((((((plt (tok 1) hn0).and (plt (tok 3) hn0)).and (plt (tok 5) hn0)).and
      (peq (tok 1) (tok 3)).not).and (peq (tok 1) (tok 5)).not).and
      (peq (tok 3) (tok 5)).not).and (ple (tok 2) (pconst 1))).and
      (ple (tok 4) (pconst 1))).and (ple (tok 6) (pconst 1))
  exact (((peq hkF h16m).and
    (((computableInPolyTime_id idB).prodMk hrec).comp computableInPolyTime_eq_boolList)).and
    (hm.forall_lt hclause)).of_eq fun _ ↦ rfl

/-- `decodeStrictThreeSATCode` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_decodeStrictThreeSATCode :
    ComputableInPolyTime (id : List Bool → List Bool) encodeStrictThreeSAT
      decodeStrictThreeSATCode :=
  (ComputableInPolyTime.ite computableInPolyTime_isValidStrictThreeSATCode
    (computableInPolyTime_id (id : List Bool → List Bool))
    (pconst [false])).of_encode_eq encodeStrictThreeSAT_decodeStrictThreeSATCode_eq_ite

/-- Turn-key single-query reduction combinator from
`oracleOf encodeStrictThreeSAT strictThreeSATCount` into any finite-alphabet oracle. -/
theorem computableInPolyTimeWithOracle_oracleOf_strictThreeSAT
    {qΓ aΓ : Type} [Finite qΓ] [Finite aΓ] (oracle : List qΓ → List aΓ)
    {qFn : StrictThreeSATInstance → List qΓ} {post : StrictThreeSATInstance × List aΓ → ℕ}
    (hq : ComputableInPolyTime encodeStrictThreeSAT (id : List qΓ → List qΓ) qFn)
    (hpost : ComputableInPolyTime
      (encodeProdList encodeStrictThreeSAT (id : List aΓ → List aΓ)) encodeBinaryNat post)
    (hans : ∃ pAns : Polynomial ℕ, ∀ Φ,
      (oracle (qFn Φ)).length ≤ pAns.eval (encodeStrictThreeSAT Φ).length)
    (hspec : ∀ Φ, strictThreeSATCount Φ = post (Φ, oracle (qFn Φ))) :
    ComputableInPolyTimeWithOracle (id : List Bool → List Bool) (id : List Bool → List Bool)
      oracle (oracleOf encodeStrictThreeSAT strictThreeSATCount) := by
  rcases hans with ⟨pAns, hpAns⟩
  have hdecLen : ∀ s : List Bool,
      (encodeStrictThreeSAT (decodeStrictThreeSATCode s)).length ≤ s.length + 1 := fun s ↦ by
    rw [encodeStrictThreeSAT_decodeStrictThreeSATCode_eq_ite]; split_ifs <;> simp
  refine ComputableInPolyTimeWithOracle.oracleOf_of_singleQuery oracle
    encodeStrictThreeSAT_injective computableInPolyTime_isValidStrictThreeSATCode
    (fun _ ↦ isValidStrictThreeSATCode_eq_true_iff)
    (computableInPolyTime_decodeStrictThreeSATCode.comp hq)
    ((((pfst.comp computableInPolyTime_decodeStrictThreeSATCode).prodMk psnd).comp hpost).comp
      computableInPolyTime_encodeBinaryNat_to_list)
    ⟨pAns.comp (Polynomial.X + Polynomial.C 1), fun s ↦ (hpAns _).trans (by
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
      exact pAns.monotone_eval_nat (hdecLen s))⟩
    fun Φ ↦ by
      dsimp only [Function.comp_apply]
      rw [decodeStrictThreeSATCode_encodeStrictThreeSAT, hspec Φ]

/-! ### Section 3: Parsimonious Reduction `ZeroOneMat → StrictThreeSATInstance` -/

private abbrev permNumVars (n : ℕ) : ℕ := 3 + n * n + n * (n + 1) + n * (n + 1)

private def anchor0 (n : ℕ) : Fin (permNumVars n) := ⟨0, by dsimp [permNumVars]; omega⟩

private def anchor1 (n : ℕ) : Fin (permNumVars n) := ⟨1, by dsimp [permNumVars]; omega⟩

private def anchor2 (n : ℕ) : Fin (permNumVars n) := ⟨2, by dsimp [permNumVars]; omega⟩

private def xVar (n : ℕ) (i j : Fin n) : Fin (permNumVars n) :=
  ⟨3 + i.val * n + j.val, by dsimp [permNumVars]; nlinarith [i.isLt, j.isLt]⟩

private def rVar (n : ℕ) (i : Fin n) (k : Fin (n + 1)) : Fin (permNumVars n) :=
  ⟨3 + n * n + i.val * (n + 1) + k.val, by dsimp [permNumVars]; nlinarith [i.isLt, k.isLt]⟩

private def cVar (n : ℕ) (j : Fin n) (k : Fin (n + 1)) : Fin (permNumVars n) :=
  ⟨3 + n * n + n * (n + 1) + j.val * (n + 1) + k.val,
    by dsimp [permNumVars]; nlinarith [j.isLt, k.isLt]⟩

private def anchorPatterns : List (Bool × Bool × Bool) :=
  [(true, true, true), (true, true, false), (true, false, true), (true, false, false),
   (false, true, true), (false, true, false), (false, false, true)]

private def stepPatterns : List (Bool × Bool × Bool) :=
  [(true, true, false), (true, false, true), (false, true, true),
   (false, false, true), (false, false, false)]

private def mkPatternClauses {N : ℕ} (u x w : Fin N) (ps : List (Bool × Bool × Bool)) :
    List (ThreeSATClause N) := ps.map fun p ↦ ((u, p.1), (x, p.2.1), (w, p.2.2))

private def forceVarClause (n : ℕ) (v : Fin (permNumVars n)) (b : Bool) :
    ThreeSATClause (permNumVars n) := ((v, b), (anchor1 n, false), (anchor2 n, false))

private def anchorClauses (n : ℕ) : List (ThreeSATClause (permNumVars n)) :=
  mkPatternClauses (anchor0 n) (anchor1 n) (anchor2 n) anchorPatterns

private def stepAddClauses {N : ℕ} (u x w : Fin N) : List (ThreeSATClause N) :=
  mkPatternClauses u x w stepPatterns

private lemma all_anchorClauses_iff {n : ℕ} {τ : Fin (permNumVars n) → Bool} :
    (∀ c ∈ anchorClauses n, c.Satisfies τ) ↔
      τ (anchor0 n) = true ∧ τ (anchor1 n) = true ∧ τ (anchor2 n) = true := by
  simp only [anchorClauses, mkPatternClauses, anchorPatterns, List.map, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ThreeSATClause.satisfies_iff]
  cases τ (anchor0 n) <;> cases τ (anchor1 n) <;> cases τ (anchor2 n) <;> decide

private lemma satisfies_forceVarClause_iff {n : ℕ} {v : Fin (permNumVars n)} {b : Bool}
    {τ : Fin (permNumVars n) → Bool} (h1 : τ (anchor1 n) = true) (h2 : τ (anchor2 n) = true) :
    (forceVarClause n v b).Satisfies τ ↔ τ v = b := by simp [forceVarClause, h1, h2]

private lemma all_stepAddClauses_iff {N : ℕ} {u x w : Fin N} {τ : Fin N → Bool} :
    (∀ c ∈ stepAddClauses u x w, c.Satisfies τ) ↔ (τ u).toNat + (τ x).toNat = (τ w).toNat := by
  simp only [stepAddClauses, mkPatternClauses, stepPatterns, List.map, List.mem_cons,
    List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ThreeSATClause.satisfies_iff]
  cases τ u <;> cases τ x <;> cases τ w <;> decide

private def zeroEntryClauses (M : ZeroOneMat) : List (ThreeSATClause (permNumVars M.1)) :=
  (List.finRange M.1).flatMap fun i ↦ (List.finRange M.1).flatMap fun j ↦
    if M.2 i j then [] else [forceVarClause M.1 (xVar M.1 i j) false]

private def rowSumClauses (n : ℕ) : List (ThreeSATClause (permNumVars n)) :=
  (List.finRange n).flatMap fun i ↦
    [forceVarClause n (rVar n i 0) false,
     forceVarClause n (rVar n i ⟨n, Nat.lt_succ_self n⟩) true] ++
      (List.finRange n).flatMap fun j ↦
        stepAddClauses (rVar n i j.castSucc) (xVar n i j) (rVar n i j.succ)

private def colSumClauses (n : ℕ) : List (ThreeSATClause (permNumVars n)) :=
  (List.finRange n).flatMap fun j ↦
    [forceVarClause n (cVar n j 0) false,
     forceVarClause n (cVar n j ⟨n, Nat.lt_succ_self n⟩) true] ++
      (List.finRange n).flatMap fun i ↦
        stepAddClauses (cVar n j i.castSucc) (xVar n i j) (cVar n j i.succ)

/-- Parsimonious polynomial-time reduction compiling a `(0, 1)`-matrix `M : ZeroOneMat` into a
`StrictThreeSATInstance` over `3 + n^2 + 2 n (n + 1)` Boolean variables whose satisfying
assignments are in canonical bijection with permutation supports of `M`. -/
def zeroOnePermToStrictThreeSAT (M : ZeroOneMat) : StrictThreeSATInstance where
  numVars := permNumVars M.1
  clauses := anchorClauses M.1 ++ zeroEntryClauses M ++ rowSumClauses M.1 ++ colSumClauses M.1
  distinctVars := by
    have hforce (v : Fin (permNumVars M.1)) (b : Bool) (hv : 3 ≤ v.val) :
        (forceVarClause M.1 v b).HasDistinctVars :=
      ⟨Fin.ne_of_val_ne (by dsimp [forceVarClause, anchor1]; omega),
       Fin.ne_of_val_ne (by dsimp [forceVarClause, anchor2]; omega),
       Fin.ne_of_val_ne (by dsimp [forceVarClause, anchor1, anchor2]; omega)⟩
    have hpat (u x w : Fin (permNumVars M.1)) (ps : List (Bool × Bool × Bool))
        (hux : u.val ≠ x.val) (huw : u.val ≠ w.val) (hxw : x.val ≠ w.val) :
        ∀ c ∈ mkPatternClauses u x w ps, c.HasDistinctVars := fun c hc ↦ by
      rcases List.mem_map.mp hc with ⟨_, _, rfl⟩
      exact ⟨Fin.ne_of_val_ne hux, Fin.ne_of_val_ne huw, Fin.ne_of_val_ne hxw⟩
    intro c hc; simp only [List.append_assoc, List.mem_append] at hc
    rcases hc with hc | hc | hc | hc
    · exact hpat _ _ _ _ (by dsimp [anchor0, anchor1]; omega)
        (by dsimp [anchor0, anchor2]; omega) (by dsimp [anchor1, anchor2]; omega) c hc
    · simp only [zeroEntryClauses, List.mem_flatMap, List.mem_finRange, true_and] at hc
      rcases hc with ⟨i, j, hc⟩; split_ifs at hc
      · simp at hc
      · obtain rfl := List.mem_singleton.mp hc; exact hforce _ _ (by dsimp [xVar]; omega)
    · simp only [rowSumClauses, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with ⟨i, (rfl | rfl) | ⟨j, hc⟩⟩
      · exact hforce _ _ (by dsimp [rVar]; omega)
      · exact hforce _ _ (by dsimp [rVar]; omega)
      · exact hpat _ _ _ _ (by dsimp [rVar, xVar]; nlinarith [i.isLt, j.isLt])
          (by dsimp [rVar]; omega) (by dsimp [rVar, xVar]; nlinarith [i.isLt, j.isLt]) c hc
    · simp only [colSumClauses, List.mem_flatMap, List.mem_finRange, true_and, List.mem_append,
        List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with ⟨j, (rfl | rfl) | ⟨i, hc⟩⟩
      · exact hforce _ _ (by dsimp [cVar]; omega)
      · exact hforce _ _ (by dsimp [cVar]; omega)
      · exact hpat _ _ _ _ (by dsimp [cVar, xVar]; nlinarith [i.isLt, j.isLt])
          (by dsimp [cVar]; omega) (by dsimp [cVar, xVar]; nlinarith [i.isLt, j.isLt]) c hc

private lemma stepAdd_unique {n : ℕ} {s : Fin (n + 1) → Bool} {x : Fin n → Bool}
    (h0 : s 0 = false) (hn : s ⟨n, Nat.lt_succ_self n⟩ = true)
    (hstep : ∀ i : Fin n, (s i.castSucc).toNat + (x i).toNat = (s i.succ).toNat) :
    (∃! i : Fin n, x i = true) ∧
      ∀ (i₀ : Fin n), x i₀ = true → ∀ k : Fin (n + 1), s k = decide (i₀.val < k.val) := by
  have hmono : ∀ i : Fin n, s i.castSucc = true → s i.succ = true ∧ x i = false := fun i hs ↦ by
    have h := hstep i; rw [hs] at h
    cases hx : x i <;> cases hsi : s i.succ <;> simp [hx, hsi] at h ⊢
  have htrue_ge : ∀ {a b : ℕ} (hb : b ≤ n) (hab : a ≤ b),
      s ⟨a, Nat.lt_succ_of_le (hab.trans hb)⟩ = true → s ⟨b, Nat.lt_succ_of_le hb⟩ = true := by
    intro a b hb hab hsa; induction b, hab using Nat.le_induction with
    | base => exact hsa
    | succ m _ ih => exact (hmono ⟨m, Nat.lt_of_succ_le hb⟩ (ih (Nat.le_of_succ_le hb) hsa)).1
  have hchar : ∀ (i₀ : Fin n), x i₀ = true →
      (∀ k : Fin (n + 1), s k = decide (i₀.val < k.val)) ∧ ∀ i : Fin n, i ≠ i₀ → x i = false := by
    intro i₀ hxi₀
    have hfalse_le : ∀ {k : ℕ} (hk : k ≤ i₀.val),
        s ⟨k, Nat.lt_succ_of_le (hk.trans i₀.isLt.le)⟩ = false := fun {k} hk ↦ by
      by_contra hne
      exact Bool.noConfusion
        ((hmono i₀ (htrue_ge i₀.isLt.le hk (Bool.eq_true_of_not_eq_false hne))).2.symm.trans hxi₀)
    have hsi₀_succ : s i₀.succ = true := by
      have h := hstep i₀; rw [show i₀.castSucc = ⟨i₀.val, _⟩ from rfl, hfalse_le le_rfl, hxi₀] at h
      cases hss : s i₀.succ <;> simp [hss] at h ⊢
    have hsk : ∀ k : Fin (n + 1), s k = decide (i₀.val < k.val) := fun k ↦ by
      by_cases hlt : i₀.val < k.val
      · simp [hlt, htrue_ge (Nat.le_of_lt_succ k.isLt) hlt hsi₀_succ]
      · simp [hlt, hfalse_le (Nat.le_of_not_lt hlt)]
    refine ⟨hsk, fun i hne ↦ ?_⟩
    have h := hstep i; rw [hsk i.castSucc, hsk i.succ] at h
    dsimp only [Fin.val_castSucc, Fin.val_succ] at h
    have heq : decide (i₀.val < i.val) = decide (i₀.val < i.val + 1) := by
      have := Fin.val_ne_of_ne hne
      by_cases hlt : i₀.val < i.val <;>
        simp [hlt, show (i₀.val < i.val + 1) ↔ i₀.val < i.val by omega]
    rw [heq] at h; cases hx : x i <;> simp [hx] at h ⊢
  have hex : ∃ i₀ : Fin n, x i₀ = true := by
    by_contra hall; push Not at hall
    have hall_f : ∀ i : Fin n, x i = false := fun i ↦ Bool.eq_false_iff.mpr (hall i)
    have hsk_f : ∀ (k : ℕ) (hk : k ≤ n), s ⟨k, Nat.lt_succ_of_le hk⟩ = false := fun k ↦ by
      induction k with
      | zero => intro _; exact h0
      | succ k ih =>
        intro hk; have h := hstep ⟨k, hk⟩
        rw [show (⟨k, hk⟩ : Fin n).castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ from
          rfl, show (⟨k, hk⟩ : Fin n).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ from rfl,
          ih (Nat.le_of_succ_le hk), hall_f] at h
        cases hss : s ⟨k + 1, Nat.lt_succ_of_le hk⟩ <;> simp [hss] at h ⊢
    exact Bool.noConfusion ((hsk_f n le_rfl).symm.trans hn)
  rcases hex with ⟨i₀, hxi₀⟩
  exact ⟨⟨i₀, hxi₀, fun i hi ↦ by
    by_contra hne; exact Bool.noConfusion (((hchar i₀ hxi₀).2 i hne).symm.trans hi)⟩,
    fun i₁ hxi₁ ↦ (hchar i₁ hxi₁).1⟩

private lemma mul_add_div_mod {m a b : ℕ} (hb : b < m) :
    (a * m + b) / m = a ∧ (a * m + b) % m = b := by
  have hm : 0 < m := by omega
  rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hb, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hb]; exact ⟨rfl, rfl⟩

private def permAssign {n : ℕ} (σ : Equiv.Perm (Fin n)) (v : Fin (permNumVars n)) : Bool :=
  if _ : v.val < 3 then true
  else if h1 : v.val < 3 + n * n then
    have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at h1; omega
    decide ((v.val - 3) / n = (σ ⟨(v.val - 3) % n, Nat.mod_lt _ hn⟩).val)
  else if h2 : v.val < 3 + n * n + n * (n + 1) then
    have hv : v.val < 3 + n * n + (n + 1) * n := by nlinarith
    decide ((σ.symm ⟨(v.val - (3 + n * n)) / (n + 1), Nat.div_lt_of_lt_mul (by omega)⟩).val <
      (v.val - (3 + n * n)) % (n + 1))
  else
    have hv : v.val < 3 + n * n + n * (n + 1) + (n + 1) * n := by
      have := v.isLt; dsimp [permNumVars] at this; nlinarith
    decide ((σ ⟨(v.val - (3 + n * n + n * (n + 1))) / (n + 1),
      Nat.div_lt_of_lt_mul (by omega)⟩).val <
      (v.val - (3 + n * n + n * (n + 1))) % (n + 1))

private lemma permAssign_anchors {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permAssign σ (anchor0 n) = true ∧ permAssign σ (anchor1 n) = true ∧
    permAssign σ (anchor2 n) = true := by simp [permAssign, anchor0, anchor1, anchor2]

private lemma permAssign_xVar {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permAssign σ (xVar n i j) = decide (i = σ j) := by
  have h0 : ¬ (xVar n i j).val < 3 := by dsimp [xVar]; omega
  have h1 : (xVar n i j).val < 3 + n * n := by dsimp [xVar]; nlinarith [i.isLt, j.isLt]
  have hdm := mul_add_div_mod j.isLt (a := i.val)
  simp only [permAssign, h0, h1, ↓reduceDIte,
    show (xVar n i j).val - 3 = i.val * n + j.val by dsimp [xVar]; omega,
    hdm.1, hdm.2, Fin.eta, Fin.ext_iff]

private lemma permAssign_rVar {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) (k : Fin (n + 1)) :
    permAssign σ (rVar n i k) = decide ((σ.symm i).val < k.val) := by
  have h0 : ¬ (rVar n i k).val < 3 := by dsimp [rVar]; omega
  have h1 : ¬ (rVar n i k).val < 3 + n * n := by dsimp [rVar]; omega
  have h2 : (rVar n i k).val < 3 + n * n + n * (n + 1) := by
    dsimp [rVar]; nlinarith [i.isLt, k.isLt]
  have hdm := mul_add_div_mod k.isLt (a := i.val)
  simp only [permAssign, h0, h1, h2, ↓reduceDIte,
    show (rVar n i k).val - (3 + n * n) = i.val * (n + 1) + k.val by dsimp [rVar]; omega,
    hdm.1, hdm.2, Fin.eta]

private lemma permAssign_cVar {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) (k : Fin (n + 1)) :
    permAssign σ (cVar n j k) = decide ((σ j).val < k.val) := by
  have h0 : ¬ (cVar n j k).val < 3 := by dsimp [cVar]; omega
  have h1 : ¬ (cVar n j k).val < 3 + n * n := by dsimp [cVar]; omega
  have h2 : ¬ (cVar n j k).val < 3 + n * n + n * (n + 1) := by dsimp [cVar]; omega
  have hdm := mul_add_div_mod k.isLt (a := j.val)
  simp only [permAssign, h0, h1, h2, ↓reduceDIte,
    show (cVar n j k).val - (3 + n * n + n * (n + 1)) = j.val * (n + 1) + k.val by
      dsimp [cVar]; omega,
    hdm.1, hdm.2, Fin.eta]

private lemma permVar_cases {n : ℕ} (v : Fin (permNumVars n)) :
    (v = anchor0 n ∨ v = anchor1 n ∨ v = anchor2 n) ∨ (∃ i j, v = xVar n i j) ∨
    (∃ i k, v = rVar n i k) ∨ (∃ j k, v = cVar n j k) := by
  by_cases h0 : v.val < 3
  · rcases v with ⟨_ | _ | _ | v', hv⟩
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · simp at h0; omega
  · by_cases h1 : v.val < 3 + n * n
    · have hn : 0 < n := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at h1; omega
      exact Or.inr (Or.inl ⟨⟨(v.val - 3) / n, Nat.div_lt_of_lt_mul (by omega)⟩,
        ⟨(v.val - 3) % n, Nat.mod_lt _ hn⟩,
        Fin.ext (by dsimp [xVar]; rw [Nat.add_assoc, Nat.div_add_mod']; omega)⟩)
    · by_cases h2 : v.val < 3 + n * n + n * (n + 1)
      · have hv : v.val < 3 + n * n + (n + 1) * n := by nlinarith
        exact Or.inr (Or.inr (Or.inl
          ⟨⟨(v.val - (3 + n * n)) / (n + 1), Nat.div_lt_of_lt_mul (by omega)⟩,
          ⟨(v.val - (3 + n * n)) % (n + 1), Nat.mod_lt _ (by omega)⟩,
          Fin.ext (by dsimp [rVar]; rw [Nat.add_assoc (3 + n * n), Nat.div_add_mod']; omega)⟩))
      · have hv : v.val < 3 + n * n + n * (n + 1) + (n + 1) * n := by
          have := v.isLt; dsimp [permNumVars] at this; nlinarith
        exact Or.inr (Or.inr (Or.inr
          ⟨⟨(v.val - (3 + n * n + n * (n + 1))) / (n + 1), Nat.div_lt_of_lt_mul (by omega)⟩,
          ⟨(v.val - (3 + n * n + n * (n + 1))) % (n + 1), Nat.mod_lt _ (by omega)⟩,
          Fin.ext (by
            dsimp [cVar]
            rw [Nat.add_assoc (3 + n * n + n * (n + 1)), Nat.div_add_mod']; omega)⟩))

private lemma sat_clauses_iff (M : ZeroOneMat) (τ : Fin (permNumVars M.1) → Bool) :
    (∀ c ∈ (zeroOnePermToStrictThreeSAT M).clauses, c.Satisfies τ) ↔
      (τ (anchor0 M.1) = true ∧ τ (anchor1 M.1) = true ∧ τ (anchor2 M.1) = true) ∧
      (∀ i j : Fin M.1, M.2 i j = false → τ (xVar M.1 i j) = false) ∧
      (∀ i : Fin M.1, τ (rVar M.1 i 0) = false ∧
        τ (rVar M.1 i ⟨M.1, Nat.lt_succ_self M.1⟩) = true ∧
        ∀ j : Fin M.1, (τ (rVar M.1 i j.castSucc)).toNat + (τ (xVar M.1 i j)).toNat =
          (τ (rVar M.1 i j.succ)).toNat) ∧
      (∀ j : Fin M.1, τ (cVar M.1 j 0) = false ∧
        τ (cVar M.1 j ⟨M.1, Nat.lt_succ_self M.1⟩) = true ∧
        ∀ i : Fin M.1, (τ (cVar M.1 j i.castSucc)).toNat + (τ (xVar M.1 i j)).toNat =
          (τ (cVar M.1 j i.succ)).toNat) := by
  change (∀ c ∈ anchorClauses M.1 ++ zeroEntryClauses M ++ rowSumClauses M.1 ++ colSumClauses M.1,
    c.Satisfies τ) ↔ _
  simp only [List.append_assoc, List.mem_append, or_imp, forall_and, all_anchorClauses_iff]
  refine and_congr_right fun ⟨_, h1, h2⟩ ↦ ?_
  have hzero : (∀ c ∈ zeroEntryClauses M, c.Satisfies τ) ↔
      ∀ i j : Fin M.1, M.2 i j = false → τ (xVar M.1 i j) = false := by
    simp only [zeroEntryClauses, List.mem_flatMap, List.mem_finRange, true_and, forall_exists_index]
    refine ⟨fun h i j hij ↦ (satisfies_forceVarClause_iff h1 h2).mp (h _ i j (by simp [hij])),
      fun h c i j hc ↦ ?_⟩
    cases hm : M.2 i j
    · rw [hm] at hc; obtain rfl := List.mem_singleton.mp hc
      exact (satisfies_forceVarClause_iff h1 h2).mpr (h i j hm)
    · rw [hm] at hc; simp at hc
  have hsum (uVar : Fin M.1 → Fin (M.1 + 1) → Fin (permNumVars M.1))
      (eVar : Fin M.1 → Fin M.1 → Fin (permNumVars M.1)) :
      (∀ c ∈ ((List.finRange M.1).flatMap fun a ↦
        [forceVarClause M.1 (uVar a 0) false,
         forceVarClause M.1 (uVar a ⟨M.1, Nat.lt_succ_self M.1⟩) true] ++
          (List.finRange M.1).flatMap fun b ↦
            stepAddClauses (uVar a b.castSucc) (eVar a b) (uVar a b.succ)), c.Satisfies τ) ↔
      ∀ a : Fin M.1, τ (uVar a 0) = false ∧ τ (uVar a ⟨M.1, Nat.lt_succ_self M.1⟩) = true ∧
        ∀ b : Fin M.1, (τ (uVar a b.castSucc)).toNat + (τ (eVar a b)).toNat =
          (τ (uVar a b.succ)).toNat := by
    simp only [List.mem_flatMap, List.mem_finRange, true_and, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false]
    refine ⟨fun h a ↦ ⟨(satisfies_forceVarClause_iff h1 h2).mp (h _ ⟨a, Or.inl (Or.inl rfl)⟩),
      (satisfies_forceVarClause_iff h1 h2).mp (h _ ⟨a, Or.inl (Or.inr rfl)⟩),
      fun b ↦ all_stepAddClauses_iff.mp fun c hc ↦ h c ⟨a, Or.inr ⟨b, hc⟩⟩⟩,
      fun h c ⟨a, hc⟩ ↦ ?_⟩
    rcases hc with (rfl | rfl) | ⟨b, hc⟩
    · exact (satisfies_forceVarClause_iff h1 h2).mpr (h a).1
    · exact (satisfies_forceVarClause_iff h1 h2).mpr (h a).2.1
    · exact all_stepAddClauses_iff.mpr ((h a).2.2 b) c hc
  dsimp only [rowSumClauses, colSumClauses]
  rw [hzero, hsum (rVar M.1) (xVar M.1), hsum (cVar M.1) (fun j i ↦ xVar M.1 i j)]
  simp only [forall_and]

/-- **Parsimony of `zeroOnePermToStrictThreeSAT`**: for every `(0, 1)`-matrix `M : ZeroOneMat`
(including `M.1 = 0`), `strictThreeSATCount (zeroOnePermToStrictThreeSAT M) = zeroOnePermCount M`,
proved unconditionally under standard Lean axioms. -/
theorem strictThreeSATCount_zeroOnePermToStrictThreeSAT (M : ZeroOneMat) :
    strictThreeSATCount (zeroOnePermToStrictThreeSAT M) = zeroOnePermCount M := by
  classical
  rw [strictThreeSATCount_eq_natCard, zeroOnePermCount_eq_natCard]
  have hstep_lt (k a : ℕ) (b : Bool) (hb : b = decide (k = a)) :
      (decide (k < a)).toNat + b.toNat = (decide (k < a + 1)).toNat := by
    subst hb; rcases lt_trichotomy k a with hlt | rfl | hgt
    · simp [hlt, Nat.lt_succ_of_lt hlt, Nat.ne_of_lt hlt]
    · simp
    · simp [show ¬ k < a by omega, show k ≠ a by omega, show ¬ k < a + 1 by omega]
  have hfwd : ∀ σ : {σ : Equiv.Perm (Fin M.1) // ∀ j, M.2 (σ j) j = true},
      ∀ c ∈ (zeroOnePermToStrictThreeSAT M).clauses, c.Satisfies (permAssign σ.val) := by
    rintro ⟨σ, hσ⟩
    refine (sat_clauses_iff M (permAssign σ)).mpr ⟨permAssign_anchors σ,
      fun i j hij ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [permAssign_xVar, decide_eq_false_iff_not]
      rintro rfl; exact Bool.noConfusion ((hσ j).symm.trans hij)
    · refine ⟨by simp [permAssign_rVar], by simp [permAssign_rVar, (σ.symm i).isLt], fun j ↦ ?_⟩
      rw [permAssign_rVar, permAssign_xVar, permAssign_rVar]
      exact hstep_lt (σ.symm i).val j.val _ (decide_eq_decide.mpr
        ⟨fun h ↦ by subst h; simp, fun h ↦ by have hj := Fin.ext h; subst hj; simp⟩)
    · refine ⟨by simp [permAssign_cVar], by simp [permAssign_cVar, (σ j).isLt], fun i ↦ ?_⟩
      rw [permAssign_cVar, permAssign_xVar, permAssign_cVar]
      exact hstep_lt (σ j).val i.val _ (decide_eq_decide.mpr (by rw [← Fin.ext_iff, eq_comm]))
  refine (Nat.card_congr (Equiv.ofBijective (fun σ ↦ ⟨permAssign σ.val, hfwd σ⟩)
    ⟨fun σ₁ σ₂ heq ↦ Subtype.ext <| Equiv.ext fun j ↦ by
      simpa [permAssign_xVar] using
        (congrFun (congrArg Subtype.val heq) (xVar M.1 (σ₁.val j) j)).symm,
     fun ⟨τ, hτ⟩ ↦ ?_⟩)).symm
  rcases (sat_clauses_iff M τ).mp hτ with ⟨hanc, hzero, hrow, hcol⟩
  have hrowU := fun i ↦ stepAdd_unique (s := fun k ↦ τ (rVar M.1 i k))
    (x := fun j ↦ τ (xVar M.1 i j)) (hrow i).1 (hrow i).2.1 (hrow i).2.2
  have hcolU := fun j ↦ stepAdd_unique (s := fun k ↦ τ (cVar M.1 j k))
    (x := fun i ↦ τ (xVar M.1 i j)) (hcol j).1 (hcol j).2.1 (hcol j).2.2
  let σ : Equiv.Perm (Fin M.1) :=
    { toFun := fun j ↦ (hcolU j).1.choose
      invFun := fun i ↦ (hrowU i).1.choose
      left_inv := fun j ↦ ((hrowU _).1.choose_spec.2 j (hcolU j).1.choose_spec.1).symm
      right_inv := fun i ↦ ((hcolU _).1.choose_spec.2 i (hrowU i).1.choose_spec.1).symm }
  have hsupp : ∀ j : Fin M.1, M.2 (σ j) j = true := fun j ↦ by
    by_contra hne
    exact Bool.noConfusion
      (((hcolU j).1.choose_spec.1).symm.trans (hzero (σ j) j (Bool.eq_false_iff.mpr hne)))
  refine ⟨⟨σ, hsupp⟩, Subtype.ext <| funext fun v ↦ ?_⟩
  dsimp only
  rcases permVar_cases v with (rfl | rfl | rfl) | ⟨i, j, rfl⟩ | ⟨i, k, rfl⟩ | ⟨j, k, rfl⟩
  · exact (permAssign_anchors σ).1.trans hanc.1.symm
  · exact (permAssign_anchors σ).2.1.trans hanc.2.1.symm
  · exact (permAssign_anchors σ).2.2.trans hanc.2.2.symm
  · rw [permAssign_xVar]
    by_cases heq : i = σ j
    · subst heq; simp only [decide_true]; exact ((hcolU j).1.choose_spec.1).symm
    · simp only [heq, decide_false]
      exact (Bool.eq_false_iff.mpr fun ht ↦ heq ((hcolU j).1.choose_spec.2 i ht)).symm
  · rw [permAssign_rVar]; exact ((hrowU i).2 (σ.symm i) (hrowU i).1.choose_spec.1 k).symm
  · rw [permAssign_cVar]; exact ((hcolU j).2 (σ j) (hcolU j).1.choose_spec.1 k).symm

private def encodeClauseTokens (v1 : ℕ) (p1 : Bool) (v2 : ℕ) (p2 : Bool)
    (v3 : ℕ) (p3 : Bool) : List Bool :=
  encodeUnaryNat v1 ++ encodeUnaryNat (cond p1 1 0) ++
  encodeUnaryNat v2 ++ encodeUnaryNat (cond p2 1 0) ++
  encodeUnaryNat v3 ++ encodeUnaryNat (cond p3 1 0)

private lemma poly_encodeClause {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {v1 v2 v3 : α → ℕ} (hv1 : ComputableInPolyTime ea unaryUnit v1) (p1 : Bool)
    (hv2 : ComputableInPolyTime ea unaryUnit v2) (p2 : Bool)
    (hv3 : ComputableInPolyTime ea unaryUnit v3) (p3 : Bool) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ encodeClauseTokens (v1 x) p1 (v2 x) p2 (v3 x) p3) :=
  papp (papp (papp (papp (papp
    (hv1.comp computableInPolyTime_encodeUnaryNat) (pconst (encodeUnaryNat (cond p1 1 0))))
    (hv2.comp computableInPolyTime_encodeUnaryNat)) (pconst (encodeUnaryNat (cond p2 1 0))))
    (hv3.comp computableInPolyTime_encodeUnaryNat)) (pconst (encodeUnaryNat (cond p3 1 0)))

private lemma poly_patternClauses {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {u x w : α → ℕ} (hu : ComputableInPolyTime ea unaryUnit u)
    (hx : ComputableInPolyTime ea unaryUnit x) (hw : ComputableInPolyTime ea unaryUnit w) :
    ∀ ps : List (Bool × Bool × Bool), ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun a ↦ ps.flatMap fun p ↦ encodeClauseTokens (u a) p.1 (x a) p.2.1 (w a) p.2.2)
  | [] => pconst []
  | p :: ps => papp (poly_encodeClause hu p.1 hx p.2.1 hw p.2.2) (poly_patternClauses hu hx hw ps)

private def rawMatBits (M : ZeroOneMat) : List Bool :=
  (List.finRange M.1).flatMap fun i ↦ (List.finRange M.1).map fun j ↦ M.2 i j

private lemma rawMatBits_getD (M : ZeroOneMat) (i j : Fin M.1) :
    (rawMatBits M).getD (i.val * M.1 + j.val) false = M.2 i j := by
  have hjL : j.val < ((List.finRange M.1).map fun b ↦ M.2 i b).length := by simp [j.isLt]
  have h := flatMap_getD_fixed M.1 (fun a : Fin M.1 ↦ (List.finRange M.1).map fun b ↦ M.2 a b)
    (fun _ ↦ by simp) false (List.finRange M.1) i.val j.val (by simp) j.isLt
  simpa [rawMatBits, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjL] using h

/-- `zeroOnePermToStrictThreeSAT` is computable in deterministic polynomial time relative to
`(encodeZeroOneMatrix, encodeStrictThreeSAT)` under standard Lean axioms. -/
theorem computableInPolyTime_zeroOnePermToStrictThreeSAT :
    ComputableInPolyTime encodeZeroOneMatrix encodeStrictThreeSAT zeroOnePermToStrictThreeSAT := by
  have hDim : ComputableInPolyTime encodeZeroOneMatrix unaryUnit (fun M ↦ M.1) := by
    rcases computableInPolyTime_iff.mp
      ((computableInPolyTime_filterMap (Sum.getRight? : Bool ⊕ Unit → Option Unit)).comp
        (computableInPolyTime_length (id : List Unit → List Unit))) with ⟨Md⟩
    refine computableInPolyTime_iff.mpr ⟨{ Md with outputsFun := fun M ↦ ?_ }⟩
    have heq : (List.filterMap Sum.getRight? (encodeZeroOneMatrix M)).length = M.1 := by
      simp [encodeZeroOneMatrix_def, List.filterMap_append, List.filterMap_map, Function.comp_def]
    simpa only [Function.comp_apply, id_eq, heq] using Md.outputsFun (encodeZeroOneMatrix M)
  have hBits : ComputableInPolyTime encodeZeroOneMatrix (id : List Bool → List Bool) rawMatBits :=
    (computableInPolyTime_filterMap (Sum.getLeft? : Bool ⊕ Unit → Option Bool)).reencode fun M ↦ by
      simp [encodeZeroOneMatrix_def, rawMatBits, List.filterMap_append, List.filterMap_map,
        Function.comp_def]
  have hN : ComputableInPolyTime encodeZeroOneMatrix unaryUnit (fun M ↦ permNumVars M.1) :=
    padd (padd (padd (pconst 3) (pmul hDim hDim)) (pmul hDim (padd hDim (pconst 1))))
      (pmul hDim (padd hDim (pconst 1)))
  let enc1 := encodeProdList encodeZeroOneMatrix unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.1.1) := pfst.comp hDim
  have hi1 : ComputableInPolyTime enc1 unaryUnit (fun p ↦ p.2) := psnd
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp hDim
  have hi2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hj2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.2) := psnd
  have hxIdx := padd (padd (pconst 3) (pmul hi2 hn2)) hj2
  have hZeroRaw := hDim.build_flatMap_bool <| hn1.build_flatMap_bool <|
    ComputableInPolyTime.ite (pgetD ((pfst.comp pfst).comp hBits) (padd (pmul hi2 hn2) hj2))
      (pconst []) (poly_encodeClause hxIdx false (pconst 1) false (pconst 2) false)
  have hrBase := padd (padd (pconst 3) (pmul hn1 hn1)) (pmul hi1 (padd hn1 (pconst 1)))
  have hrBase2 : ComputableInPolyTime enc2 unaryUnit _ := pfst.comp hrBase
  have hRowRaw := hDim.build_flatMap_bool <|
    papp (papp (poly_encodeClause hrBase false (pconst 1) false (pconst 2) false)
      (poly_encodeClause (padd hrBase hn1) true (pconst 1) false (pconst 2) false))
      (hn1.build_flatMap_bool (poly_patternClauses (padd hrBase2 hj2) hxIdx
        (padd hrBase2 (padd hj2 (pconst 1))) stepPatterns))
  have hcBase := padd (padd (padd (pconst 3) (pmul hn1 hn1)) (pmul hn1 (padd hn1 (pconst 1))))
    (pmul hi1 (padd hn1 (pconst 1)))
  have hcBase2 : ComputableInPolyTime enc2 unaryUnit _ := pfst.comp hcBase
  have hColRaw := hDim.build_flatMap_bool <|
    papp (papp (poly_encodeClause hcBase false (pconst 1) false (pconst 2) false)
      (poly_encodeClause (padd hcBase hn1) true (pconst 1) false (pconst 2) false))
      (hn1.build_flatMap_bool (poly_patternClauses (padd hcBase2 hj2)
        (padd (padd (pconst 3) (pmul hj2 hn2)) hi2)
        (padd hcBase2 (padd hj2 (pconst 1))) stepPatterns))
  refine (papp (hN.comp computableInPolyTime_encodeUnaryNat)
    (papp (papp (papp (poly_patternClauses (pconst 0) (pconst 1) (pconst 2) anchorPatterns)
      hZeroRaw) hRowRaw) hColRaw)).of_encode_eq fun M ↦ ?_
  let encCl (c : ThreeSATClause (permNumVars M.1)) :=
    encodeClauseTokens c.1.1.val c.1.2 c.2.1.1.val c.2.1.2 c.2.2.1.val c.2.2.2
  rw [encodeStrictThreeSAT_def, encodeThreeSAT_def]
  change encodeUnaryNat (permNumVars M.1) ++
      (anchorClauses M.1 ++ zeroEntryClauses M ++ rowSumClauses M.1 ++ colSumClauses M.1).flatMap
        encCl = _
  have hZ : (zeroEntryClauses M).flatMap encCl =
      (List.range M.1).flatMap fun i ↦ (List.range M.1).flatMap fun j ↦
        if (rawMatBits M).getD (i * M.1 + j) false = true then []
        else encodeClauseTokens (3 + i * M.1 + j) false 1 false 2 false := by
    dsimp only [zeroEntryClauses]
    rw [List.flatMap_assoc, range_flatMap_eq_finRange]
    refine List.flatMap_congr fun i _ ↦ ?_
    rw [List.flatMap_assoc, range_flatMap_eq_finRange]
    refine List.flatMap_congr fun j _ ↦ ?_
    rw [← rawMatBits_getD M i j]
    cases (rawMatBits M).getD (i.val * M.1 + j.val) false <;>
      simp [encCl, forceVarClause, encodeClauseTokens, xVar, anchor1, anchor2]
  have hR : (rowSumClauses M.1).flatMap encCl =
      (List.range M.1).flatMap fun i ↦
        (encodeClauseTokens (3 + M.1 * M.1 + i * (M.1 + 1)) false 1 false 2 false ++
         encodeClauseTokens (3 + M.1 * M.1 + i * (M.1 + 1) + M.1) true 1 false 2 false) ++
        (List.range M.1).flatMap fun j ↦ stepPatterns.flatMap fun p ↦
          encodeClauseTokens (3 + M.1 * M.1 + i * (M.1 + 1) + j) p.1 (3 + i * M.1 + j) p.2.1
            (3 + M.1 * M.1 + i * (M.1 + 1) + (j + 1)) p.2.2 := by
    dsimp only [rowSumClauses]
    rw [List.flatMap_assoc, range_flatMap_eq_finRange]
    refine List.flatMap_congr fun i _ ↦ ?_
    rw [List.flatMap_append, List.flatMap_assoc, range_flatMap_eq_finRange]
    refine congrArg₂ _ ?_ (List.flatMap_congr fun j _ ↦ ?_)
    · simp [encCl, forceVarClause, encodeClauseTokens, rVar, anchor1, anchor2, List.append_assoc]
    · simp [encCl, stepAddClauses, mkPatternClauses, List.flatMap_map, rVar, xVar, Nat.add_assoc]
  have hC : (colSumClauses M.1).flatMap encCl =
      (List.range M.1).flatMap fun j ↦
        (encodeClauseTokens (3 + M.1 * M.1 + M.1 * (M.1 + 1) + j * (M.1 + 1)) false 1 false 2
          false ++
         encodeClauseTokens (3 + M.1 * M.1 + M.1 * (M.1 + 1) + j * (M.1 + 1) + M.1) true 1 false 2
          false) ++
        (List.range M.1).flatMap fun i ↦ stepPatterns.flatMap fun p ↦
          encodeClauseTokens (3 + M.1 * M.1 + M.1 * (M.1 + 1) + j * (M.1 + 1) + i) p.1
            (3 + i * M.1 + j) p.2.1
            (3 + M.1 * M.1 + M.1 * (M.1 + 1) + j * (M.1 + 1) + (i + 1)) p.2.2 := by
    dsimp only [colSumClauses]
    rw [List.flatMap_assoc, range_flatMap_eq_finRange]
    refine List.flatMap_congr fun j _ ↦ ?_
    rw [List.flatMap_append, List.flatMap_assoc, range_flatMap_eq_finRange]
    refine congrArg₂ _ ?_ (List.flatMap_congr fun i _ ↦ ?_)
    · simp [encCl, forceVarClause, encodeClauseTokens, cVar, anchor1, anchor2, List.append_assoc]
    · simp [encCl, stepAddClauses, mkPatternClauses, List.flatMap_map, cVar, xVar, Nat.add_assoc]
  rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, hZ, hR, hC]; rfl

private def isValidZeroOneMatCode (q : List (Bool ⊕ Unit)) : Bool :=
  let n := (q.filterMap Sum.getRight?).length; let bits := q.filterMap Sum.getLeft?
  decide (bits.length = n * n) &&
    decide (q.map Sum.isLeft = List.replicate n false ++ List.replicate bits.length true) &&
    decide (q.map (Sum.elim id fun _ ↦ false) = List.replicate n false ++ bits)

private def decodeZeroOneMatCode (q : List (Bool ⊕ Unit)) : ZeroOneMat :=
  if isValidZeroOneMatCode q then
    let n := (q.filterMap Sum.getRight?).length; let bits := q.filterMap Sum.getLeft?
    ⟨n, Matrix.of fun i j ↦ bits.getD (i.val * n + j.val) false⟩
  else ⟨0, Matrix.of fun i ↦ i.elim0⟩

private lemma eq_of_sumBU_maps {q₁ q₂ : List (Bool ⊕ Unit)}
    (hL : q₁.map Sum.isLeft = q₂.map Sum.isLeft)
    (hV : q₁.map (Sum.elim id fun _ ↦ false) = q₂.map (Sum.elim id fun _ ↦ false)) : q₁ = q₂ := by
  have hlen : q₁.length = q₂.length := by simpa using congrArg List.length hL
  refine List.ext_getElem hlen fun i hi1 hi2 ↦ ?_
  have h1 : (q₁[i]'hi1).isLeft = (q₂[i]'hi2).isLeft := by
    simpa [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using
      congrArg (fun l ↦ l[i]?) hL
  have h2 : Sum.elim id (fun _ ↦ false) (q₁[i]'hi1) =
      Sum.elim id (fun _ ↦ false) (q₂[i]'hi2) := by
    simpa [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] using
      congrArg (fun l ↦ l[i]?) hV
  cases hq1 : q₁[i]'hi1 with
  | inl b₁ => cases hq2 : q₂[i]'hi2 with
    | inl b₂ => rw [hq1, hq2] at h2; exact congrArg Sum.inl h2
    | inr u₂ => rw [hq1, hq2] at h1; cases h1
  | inr u₁ => cases hq2 : q₂[i]'hi2 with
    | inl b₂ => rw [hq1, hq2] at h1; cases h1
    | inr u₂ => cases u₁; cases u₂; rfl

private lemma encodeZeroOneMatrix_decodeZeroOneMatCode (q : List (Bool ⊕ Unit)) :
    encodeZeroOneMatrix (decodeZeroOneMatCode q) = if isValidZeroOneMatCode q then q else [] := by
  dsimp only [decodeZeroOneMatCode]
  by_cases hq : isValidZeroOneMatCode q = true
  · simp only [hq, ↓reduceIte]
    have hq' := hq; simp only [isValidZeroOneMatCode, Bool.and_eq_true, decide_eq_true_eq] at hq'
    let n := (q.filterMap Sum.getRight?).length; let bits := q.filterMap Sum.getLeft?
    let M₀ : ZeroOneMat := ⟨n, Matrix.of fun i j ↦ bits.getD (i.val * n + j.val) false⟩
    have hblen : bits.length = n * n := hq'.1.1
    have hmatBits : rawMatBits M₀ = bits := by
      refine List.ext_getElem (by
        simp [M₀, rawMatBits, List.length_flatMap, List.sum_replicate, hblen]) fun idx h1 h2 ↦ ?_
      rcases eq_or_ne n 0 with hn0 | hn0
      · have hb0 : bits.length = 0 := by rw [hblen, hn0, zero_mul]
        exact absurd (h2.trans_eq hb0) (Nat.not_lt_zero _)
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
        have hidx_lt : idx < n * n := hblen ▸ h2
        let i : Fin n := ⟨idx / n, Nat.div_lt_of_lt_mul hidx_lt⟩
        let j : Fin n := ⟨idx % n, Nat.mod_lt idx hn_pos⟩
        have hij : i.val * n + j.val = idx := Nat.div_add_mod' idx n
        have hi1 : i.val * M₀.1 + j.val < (rawMatBits M₀).length := by dsimp only [M₀]; rwa [hij]
        have hget := rawMatBits_getD M₀ i j
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1] at hget
        simpa [M₀, hij, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] using hget
    change encodeZeroOneMatrix M₀ = q
    rw [encodeZeroOneMatrix_def, show ((List.finRange M₀.1).flatMap fun i ↦
        (List.finRange M₀.1).map fun j ↦ M₀.2 i j) = rawMatBits M₀ from rfl, hmatBits]
    exact eq_of_sumBU_maps
      (by simp [M₀, n, bits, encodeProdList_apply, unaryUnit_def, List.map_append, List.map_map,
        Function.comp_def, hq'.1.2])
      (by simp [M₀, n, bits, encodeProdList_apply, unaryUnit_def, List.map_append, List.map_map,
        Function.comp_def, hq'.2])
  · simp [hq, encodeZeroOneMatrix_def]

private lemma isValidZeroOneMatCode_iff_mem_range {q : List (Bool ⊕ Unit)} :
    isValidZeroOneMatCode q = true ↔ q ∈ Set.range encodeZeroOneMatrix := by
  refine ⟨fun hq ↦ ⟨decodeZeroOneMatCode q, by
    rw [encodeZeroOneMatrix_decodeZeroOneMatCode]; simp [hq]⟩, fun ⟨M, hM⟩ ↦ ?_⟩
  subst hM
  have hR : (List.replicate M.1 (Sum.inr () : Bool ⊕ Unit)).filterMap Sum.getRight? =
      List.replicate M.1 () := by
    induction M.1 with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
  have hL : (List.replicate M.1 (Sum.inr () : Bool ⊕ Unit)).filterMap Sum.getLeft? = [] := by simp
  simp only [isValidZeroOneMatCode, encodeZeroOneMatrix_def, encodeProdList_apply, unaryUnit_def,
    id_eq, List.map_append, List.map_map, List.map_replicate, Function.comp_def, Sum.swap_inl,
    Sum.swap_inr, List.filterMap_append, List.filterMap_map, hR, hL]
  simp [List.length_flatMap, List.sum_replicate]

/-- Single-query polynomial-time oracle reduction from
`oracleOf encodeZeroOneMatrix zeroOnePermCount` to
`oracleOf encodeStrictThreeSAT strictThreeSATCount`, proved under standard Lean axioms. -/
theorem computableInPolyTimeWithOracle_zeroOnePerm_to_strictThreeSAT :
    ComputableInPolyTimeWithOracle (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (id : List Bool → List Bool)
      (oracleOf encodeStrictThreeSAT strictThreeSATCount)
      (oracleOf encodeZeroOneMatrix zeroOnePermCount) := by
  let idBU := (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
  let idB := (id : List Bool → List Bool)
  have hn : ComputableInPolyTime idBU unaryUnit (fun q ↦ (q.filterMap Sum.getRight?).length) :=
    (computableInPolyTime_filterMap Sum.getRight?).comp
      (computableInPolyTime_length (id : List Unit → List Unit))
  have hbits : ComputableInPolyTime idBU idB (fun q ↦ q.filterMap Sum.getLeft?) :=
    computableInPolyTime_filterMap Sum.getLeft?
  have hrepN := (hn.prodMk (pconst false)).comp computableInPolyTime_list_replicate
  have hrepB := ((hbits.comp (computableInPolyTime_length idB)).prodMk (pconst true)).comp
    computableInPolyTime_list_replicate
  have hisValid : ComputableInPolyTime idBU encodeBool isValidZeroOneMatCode :=
    (((peq (hbits.comp (computableInPolyTime_length idB)) (pmul hn hn)).and
      (((computableInPolyTime_map Sum.isLeft).prodMk (papp hrepN hrepB)).comp
        computableInPolyTime_eq_boolList)).and
      (((computableInPolyTime_map (Sum.elim id fun _ ↦ false)).prodMk (papp hrepN hbits)).comp
        computableInPolyTime_eq_boolList)).of_eq fun _ ↦ rfl
  have hdec : ComputableInPolyTime idBU encodeZeroOneMatrix decodeZeroOneMatCode :=
    (ComputableInPolyTime.ite hisValid (computableInPolyTime_id idBU)
      (pconst [])).of_encode_eq encodeZeroOneMatrix_decodeZeroOneMatCode
  have hqFn : ComputableInPolyTime idBU idB
      (fun q ↦ encodeStrictThreeSAT (zeroOnePermToStrictThreeSAT (decodeZeroOneMatCode q))) :=
    (hdec.comp computableInPolyTime_zeroOnePermToStrictThreeSAT).comp
      ((computableInPolyTime_id idB).reencode fun _ ↦ rfl)
  rcases strictThreeSATCount_inSharpP.exists_length_oracleOf_le_poly with ⟨pS, hpS⟩
  rcases hqFn.exists_output_length_poly with ⟨Bq, hBq⟩
  refine ComputableInPolyTimeWithOracle.oracleOf_of_singleQuery
    (oracleOf encodeStrictThreeSAT strictThreeSATCount) encodeZeroOneMatrix_injective hisValid
    (fun _ ↦ isValidZeroOneMatCode_iff_mem_range) hqFn psnd
    ⟨pS.comp Bq, fun q ↦ (hpS _).trans (by
      rw [Polynomial.eval_comp]; exact pS.monotone_eval_nat (hBq q))⟩
    fun M ↦ ?_
  dsimp only [Prod.snd]
  have hdecM : decodeZeroOneMatCode (encodeZeroOneMatrix M) = M :=
    encodeZeroOneMatrix_injective (by
      rw [encodeZeroOneMatrix_decodeZeroOneMatCode]
      simp [isValidZeroOneMatCode_iff_mem_range.mpr ⟨M, rfl⟩])
  rw [hdecM, oracleOf_apply_of_injective encodeStrictThreeSAT_injective,
    strictThreeSATCount_zeroOnePermToStrictThreeSAT]

/-- Single-query polynomial-time oracle reduction from
`oracleOf encodeStrictThreeSAT strictThreeSATCount` to `oracleOf encodeThreeSAT threeSATCount`,
proved under standard Lean axioms. -/
theorem computableInPolyTimeWithOracle_strictThreeSAT_to_threeSAT :
    ComputableInPolyTimeWithOracle (id : List Bool → List Bool) (id : List Bool → List Bool)
      (oracleOf encodeThreeSAT threeSATCount)
      (oracleOf encodeStrictThreeSAT strictThreeSATCount) := by
  rcases threeSATCount_inSharpP.exists_length_oracleOf_le_poly with ⟨pT, hpT⟩
  exact computableInPolyTimeWithOracle_oracleOf_strictThreeSAT
    (oracleOf encodeThreeSAT threeSATCount)
    (qFn := fun Φ ↦ encodeThreeSAT Φ.toThreeSATInstance) (post := fun p ↦ decodeBinaryNat p.2)
    ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
    (psnd.comp computableInPolyTime_decodeBinaryNat) ⟨pT, fun Φ ↦ hpT (encodeStrictThreeSAT Φ)⟩
    fun Φ ↦ by
      rw [oracleOf_apply_of_injective encodeThreeSAT_injective, decodeBinaryNat_encodeBinaryNat,
        strictThreeSATCount_def]

/-! ### Section 4: Unmarked Base Cases and Sharpness Counterexamples -/

/-- Empty-clause base case: an instance over `n` variables with `[]` clauses has `2 ^ n` satisfying
assignments. -/
@[simp, grind =]
theorem threeSATCount_empty (n : ℕ) : threeSATCount ⟨n, []⟩ = 2 ^ n := by simp [threeSATCount_def]

/-- Empty-clause base case for `StrictThreeSATInstance`. -/
@[simp, grind =]
theorem strictThreeSATCount_empty (n : ℕ) :
    strictThreeSATCount ⟨⟨n, []⟩, fun _ hc ↦ nomatch hc⟩ = 2 ^ n := threeSATCount_empty n

/-- Polynomial-time computability of the empty-clause `#3SAT` count `n ↦ threeSATCount ⟨n, []⟩`
from unary `n` to binary output. -/
theorem computableInPolyTime_threeSATCount_empty :
    ComputableInPolyTime unaryUnit encodeBinaryNat (fun n ↦ threeSATCount ⟨n, []⟩) :=
  computableInPolyTime_twoPow_unary_binary.of_eq fun n ↦ (threeSATCount_empty n).symm

/-- Single-clause exact count: for any strict 3-clause `c : ThreeSATClause n` (`c.HasDistinctVars`),
`threeSATCount ⟨n, [c]⟩ = 7 * 2 ^ (n - 3)`. -/
theorem threeSATCount_singleton_of_hasDistinctVars {n : ℕ} {c : ThreeSATClause n}
    (hc : c.HasDistinctVars) : threeSATCount ⟨n, [c]⟩ = 7 * 2 ^ (n - 3) := by
  rw [threeSATCount_def]; simpa using ThreeSATClause.card_satisfies_of_hasDistinctVars hc

/-- Unsatisfiable base case: `unsatWitnessThreeSAT` has `threeSATCount = 0`. -/
@[simp, grind =]
theorem threeSATCount_unsatWitnessThreeSAT : threeSATCount unsatWitnessThreeSAT = 0 := by
  by_contra hne
  exact unsatWitnessThreeSAT_not_mem
    (mem_threeSATLanguage_iff.mpr (threeSATCount_pos_iff.mp (Nat.pos_of_ne_zero hne)))

/-- **Distinct-variable sharpness**: dropping `ThreeSATClause.HasDistinctVars` breaks the
`7 * 2 ^ (n - 3)` single-clause formula: on `n = 3`, `(x₀ ∨ ¬x₀ ∨ x₁)` has count `8 ≠ 7`. -/
theorem exists_threeSATClause_not_hasDistinctVars_count_ne :
    ∃ c : ThreeSATClause 3,
      ¬ c.HasDistinctVars ∧ threeSATCount ⟨3, [c]⟩ = 8 ∧
      threeSATCount ⟨3, [c]⟩ ≠ 7 * 2 ^ (3 - 3) := by
  let c : ThreeSATClause 3 := ((0, true), (0, false), (1, true))
  have hcnt : threeSATCount ⟨3, [c]⟩ = 8 := by
    rw [threeSATCount_def, Finset.filter_eq_self.mpr fun τ _ _ hc ↦ by
      obtain rfl := List.mem_singleton.mp hc
      rw [ThreeSATClause.satisfies_iff]; dsimp only [c]; cases τ 0 <;> simp]
    simp
  exact ⟨c, by simp [c], hcnt, by rw [hcnt]; decide⟩

/-! ### Section 5: `#P`-Hardness and `#P`-Completeness of Strict `#3SAT` and `#3SAT` -/

/-- **`#P`-Hardness of Strict `#3SAT`**: `strictThreeSATCount` is unconditionally `#P`-hard
relative to `encodeStrictThreeSAT` under standard Lean axioms, combining
`valiant_permanent_isSharpPHard` with
`computableInPolyTimeWithOracle_zeroOnePerm_to_strictThreeSAT`. -/
theorem strictThreeSATCount_isSharpPHard :
    IsSharpPHard encodeStrictThreeSAT strictThreeSATCount :=
  valiant_permanent_isSharpPHard.of_turingReducible
    computableInPolyTimeWithOracle_zeroOnePerm_to_strictThreeSAT

/-- **`#P`-Completeness of Strict `#3SAT`**: `strictThreeSATCount` is unconditionally
`#P`-complete relative to `encodeStrictThreeSAT` under standard Lean axioms. -/
theorem strictThreeSATCount_isSharpPComplete :
    IsSharpPComplete encodeStrictThreeSAT strictThreeSATCount :=
  ⟨strictThreeSATCount_inSharpP, strictThreeSATCount_isSharpPHard⟩

/-- **`#P`-Hardness of `#3SAT`**: `threeSATCount` is unconditionally `#P`-hard relative to
`encodeThreeSAT` under standard Lean axioms. -/
theorem threeSATCount_isSharpPHard :
    IsSharpPHard encodeThreeSAT threeSATCount :=
  strictThreeSATCount_isSharpPHard.of_turingReducible
    computableInPolyTimeWithOracle_strictThreeSAT_to_threeSAT

/-- **`#P`-Completeness of `#3SAT`**: `threeSATCount` is unconditionally `#P`-complete relative to
`encodeThreeSAT` under standard Lean axioms. -/
theorem threeSATCount_isSharpPComplete :
    IsSharpPComplete encodeThreeSAT threeSATCount :=
  ⟨threeSATCount_inSharpP, threeSATCount_isSharpPHard⟩

end Computability
