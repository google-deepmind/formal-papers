module

public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sum
import Mathlib.Tactic.Ring

/-!
# Counting Complexity Classes (`#P`, `GapP`, `C_=P`, `PP`) and Parsimonious Reductions

This module develops the core theory of counting complexity over finite-alphabet encodings
`ea : α → List αΓ` in Mathlib's multi-stack Turing machine model (`Turing.FinTM2`), building on
the polynomial-time combinator toolkit in `ArrayMachine` and the polynomial-hierarchy classes in
`PolynomialHierarchy`:

- **Definitions & canonical equivalences**: `#P` (`Computability.InExactSharpP`) with fixed-length,
  `Fin`-indexed (`inSharpP_iff_fin`), and bounded-length (`inSharpP_iff_le`) witness
  characterizations; `GapP` (`Computability.InExactGapP`); exact counting `C_=P`
  (`Computability.InCeqP`); probabilistic polynomial time `PP` (`Computability.InPP`);
  completeness and cross-encoding universal hardness (`IsCeqPHard`, `IsCeqPComplete`,
  `IsUniversalCeqPHard`, `IsPPHard`, `IsPPComplete`, `IsUniversalPPHard`); and parsimonious
  reducibility (`Computability.ParsimoniousReducible`).
- **Relationships with $\mathrm{P}$, $\mathrm{NP}$, and $\mathrm{coNP}$**: indicator functions of
  polynomial-time predicates lie in `#P`, `InNP` / `InCoNP` characterizations via positive / zero
  `#P` functions, `InCoNP.inCeqP`, `InExactSharpP.inGapP`, and the strict-positivity threshold
  characterization `inPP_iff_exists_inGapP_pos`.
- **Closure properties**: closure of `InExactSharpP` under extensionality, constants,
  polynomial-time precomposition, addition, multiplication, constant powers, exponential bit-string
  sums, and polynomial-range sums and products; closure of `InExactGapP` under extensionality,
  constants, negation, addition, subtraction, multiplication, squaring, polynomial-time
  precomposition, exponential bit-string sums, and polynomial-range sums and products; downward
  Karp closure of `InCeqP` and `InPP`, complement closure of `InPP`, and upward transfer of
  completeness.
- **Concrete non-vacuity witnesses**: positive and negative witnesses for `InExactSharpP`,
  `InExactGapP`, `InCeqP`, and `InPP`.

## Main declarations

- **Counting classes & reductions**: `Computability.InExactSharpP`,
  `Computability.inSharpP_iff_fin`, `Computability.inSharpP_iff_le`, `Computability.InExactGapP`,
  `Computability.InCeqP`, `Computability.InPP`, `Computability.IsCeqPHard`,
  `Computability.IsCeqPComplete`, `Computability.IsUniversalCeqPHard`, `Computability.IsPPHard`,
  `Computability.IsPPComplete`, `Computability.IsUniversalPPHard`,
  `Computability.ParsimoniousReducible`.
- **Relationships**: `Computability.inSharpP_indicator`,
  `Computability.inNP_iff_exists_inSharpP_pos`,
  `Computability.inCoNP_iff_exists_inSharpP_zero`, `Computability.InCoNP.inCeqP`,
  `Computability.InExactSharpP.inGapP`, `Computability.inPP_iff_exists_inGapP_pos`.
- **Closure properties**: `Computability.InExactSharpP.of_eq`, `Computability.InExactSharpP.const`,
  `Computability.InExactSharpP.comp`, `Computability.InExactSharpP.add`,
  `Computability.InExactSharpP.mul`, `Computability.InExactSharpP.pow_const`,
  `Computability.InExactSharpP.sum_bits`, `Computability.InExactSharpP.sum_range`,
  `Computability.InExactSharpP.prod_range`, `Computability.InExactGapP.of_eq`,
  `Computability.InExactGapP.const`, `Computability.InExactGapP.neg`,
  `Computability.InExactGapP.add`, `Computability.InExactGapP.sub`,
  `Computability.InExactGapP.mul`, `Computability.InExactGapP.sq`,
  `Computability.InExactGapP.comp`, `Computability.InExactGapP.sum_bits`,
  `Computability.InExactGapP.sum_range`, `Computability.InExactGapP.prod_range`,
  `Computability.InCeqP.of_manyOneReducible`, `Computability.InPP.of_manyOneReducible`,
  `Computability.InPP.compl`, `Computability.IsCeqPComplete.of_manyOneReducible`,
  `Computability.IsPPComplete.of_manyOneReducible`.
- **Witnesses**: `Computability.inSharpP_length_bool`, `Computability.exists_inSharpP_witness`,
  `Computability.exists_inGapP_witness`, `Computability.exists_inCeqP_witness`,
  `Computability.exists_inPP_witness`.

## References

* Christian Ikenmeyer, Igor Pak, Greta Panova, *Positivity of the Symmetric Group Characters Is
  as Hard as the Polynomial Time Hierarchy*, arXiv:2207.05423 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace Computability

/-! ### Section 1: Definitions and Canonical Equivalences -/

section Definitions

variable {α β γ αΓ βΓ γΓ : Type}

/-- Counting complexity class $\mathrm{\#P}_{e_\alpha}$: a function `f : α → ℕ` belongs to
`InExactSharpP ea` if there exist a polynomial `q : Polynomial ℕ` and a polynomial-time verifier
`V : α × List Bool → Bool` such that `f x` counts binary witnesses `w` of exact length
`q.eval (ea x).length` accepted by `V`. -/
def InExactSharpP (ea : α → List αΓ) (f : α → ℕ) : Prop :=
  ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
    ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
      ∀ x, f x = Nat.card {w : List Bool // w.length = q.eval (ea x).length ∧ V (x, w) = true}

lemma inExactSharpP_def (ea : α → List αΓ) (f : α → ℕ) :
    InExactSharpP ea f = (∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
        ∀ x, f x = Nat.card {w : List Bool // w.length = q.eval (ea x).length ∧
          V (x, w) = true}) := by rfl

@[simp, grind =] lemma inExactSharpP_iff {ea : α → List αΓ} {f : α → ℕ} :
    InExactSharpP ea f ↔ ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
        ∀ x, f x = Nat.card {w : List Bool // w.length = q.eval (ea x).length ∧
          V (x, w) = true} := Iff.rfl

/-- Gap counting class $\mathrm{GapP}_{e_\alpha}$: integer-valued functions expressible as the
pointwise difference `f₁ x - f₂ x` of two functions in `InExactSharpP ea`. -/
def InExactGapP (ea : α → List αΓ) (g : α → ℤ) : Prop :=
  ∃ f₁ f₂ : α → ℕ, InExactSharpP ea f₁ ∧ InExactSharpP ea f₂ ∧ ∀ x, g x = (f₁ x : ℤ) - (f₂ x : ℤ)

lemma inExactGapP_def (ea : α → List αΓ) (g : α → ℤ) :
    InExactGapP ea g = (∃ f₁ f₂ : α → ℕ, InExactSharpP ea f₁ ∧ InExactSharpP ea f₂ ∧
      ∀ x, g x = (f₁ x : ℤ) - (f₂ x : ℤ)) := by rfl

@[simp, grind =] lemma inExactGapP_iff {ea : α → List αΓ} {g : α → ℤ} :
    InExactGapP ea g ↔ ∃ f₁ f₂ : α → ℕ, InExactSharpP ea f₁ ∧ InExactSharpP ea f₂ ∧
      ∀ x, g x = (f₁ x : ℤ) - (f₂ x : ℤ) := Iff.rfl

/-- Exact counting decision class $\mathrm{C}_{=}\mathrm{P}_{e_\alpha}$: languages `L : Set α`
characterized as the zero locus `{x | g x = 0}` of a `GapP` function. -/
def InCeqP (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ g : α → ℤ, InExactGapP ea g ∧ ∀ x, x ∈ L ↔ g x = 0

lemma inCeqP_def (ea : α → List αΓ) (L : Set α) :
    InCeqP ea L = (∃ g : α → ℤ, InExactGapP ea g ∧ ∀ x, x ∈ L ↔ g x = 0) := by rfl

@[simp, grind =] lemma inCeqP_iff {ea : α → List αΓ} {L : Set α} :
    InCeqP ea L ↔ ∃ g : α → ℤ, InExactGapP ea g ∧ ∀ x, x ∈ L ↔ g x = 0 := Iff.rfl

/-- Probabilistic polynomial-time decision class $\mathrm{PP}_{e_\alpha}$: languages `L : Set α`
characterized as the nonnegative locus `{x | 0 ≤ g x}` of a `GapP` function. -/
def InPP (ea : α → List αΓ) (L : Set α) : Prop :=
  ∃ g : α → ℤ, InExactGapP ea g ∧ ∀ x, x ∈ L ↔ 0 ≤ g x

lemma inPP_def (ea : α → List αΓ) (L : Set α) :
    InPP ea L = (∃ g : α → ℤ, InExactGapP ea g ∧ ∀ x, x ∈ L ↔ 0 ≤ g x) := by rfl

@[simp, grind =] lemma inPP_iff {ea : α → List αΓ} {L : Set α} :
    InPP ea L ↔ ∃ g : α → ℤ, InExactGapP ea g ∧ ∀ x, x ∈ L ↔ 0 ≤ g x := Iff.rfl

/-- $\mathrm{C}_{=}\mathrm{P}$-hardness on `ea`: every `L' ∈ InCeqP ea` reduces to `L`. -/
def IsCeqPHard (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ L' : Set α, InCeqP ea L' → PolyTimeManyOneReducible ea ea L' L

lemma isCeqPHard_def (ea : α → List αΓ) (L : Set α) :
    IsCeqPHard ea L = (∀ L' : Set α, InCeqP ea L' → PolyTimeManyOneReducible ea ea L' L) := by rfl

@[simp, grind =] lemma isCeqPHard_iff {ea : α → List αΓ} {L : Set α} :
    IsCeqPHard ea L ↔ ∀ L' : Set α, InCeqP ea L' → PolyTimeManyOneReducible ea ea L' L := Iff.rfl

/-- $\mathrm{C}_{=}\mathrm{P}$-completeness on `ea`: `InCeqP ea L ∧ IsCeqPHard ea L`. -/
def IsCeqPComplete (ea : α → List αΓ) (L : Set α) : Prop := InCeqP ea L ∧ IsCeqPHard ea L

lemma isCeqPComplete_def (ea : α → List αΓ) (L : Set α) :
    IsCeqPComplete ea L = (InCeqP ea L ∧ IsCeqPHard ea L) := by rfl

@[simp, grind =] lemma isCeqPComplete_iff {ea : α → List αΓ} {L : Set α} :
    IsCeqPComplete ea L ↔ InCeqP ea L ∧ IsCeqPHard ea L := Iff.rfl

/-- Universal cross-encoding $\mathrm{C}_{=}\mathrm{P}$-hardness over all finite-alphabet
encodings `eb : β → List βΓ`. -/
def IsUniversalCeqPHard (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ {β βΓ : Type} [Finite βΓ] (eb : β → List βΓ) (L' : Set β),
    InCeqP eb L' → PolyTimeManyOneReducible eb ea L' L

lemma isUniversalCeqPHard_def (ea : α → List αΓ) (L : Set α) :
    IsUniversalCeqPHard ea L = (∀ {β βΓ : Type} [Finite βΓ] (eb : β → List βΓ) (L' : Set β),
      InCeqP eb L' → PolyTimeManyOneReducible eb ea L' L) := by rfl

@[simp, grind =] lemma isUniversalCeqPHard_iff {ea : α → List αΓ} {L : Set α} :
    IsUniversalCeqPHard ea L ↔ ∀ {β βΓ : Type} [Finite βΓ] (eb : β → List βΓ) (L' : Set β),
      InCeqP eb L' → PolyTimeManyOneReducible eb ea L' L := Iff.rfl

/-- Universal $\mathrm{C}_{=}\mathrm{P}$-hardness implies same-encoding `IsCeqPHard`. -/
theorem IsUniversalCeqPHard.isCeqPHard [Finite αΓ] {ea : α → List αΓ} {L : Set α}
    (h : IsUniversalCeqPHard ea L) : IsCeqPHard ea L := fun L' hL' ↦ h ea L' hL'

/-- $\mathrm{PP}$-hardness on `ea`: every `L' ∈ InPP ea` reduces to `L`. -/
def IsPPHard (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ L' : Set α, InPP ea L' → PolyTimeManyOneReducible ea ea L' L

lemma isPPHard_def (ea : α → List αΓ) (L : Set α) :
    IsPPHard ea L = (∀ L' : Set α, InPP ea L' → PolyTimeManyOneReducible ea ea L' L) := by rfl

@[simp, grind =] lemma isPPHard_iff {ea : α → List αΓ} {L : Set α} :
    IsPPHard ea L ↔ ∀ L' : Set α, InPP ea L' → PolyTimeManyOneReducible ea ea L' L := Iff.rfl

/-- $\mathrm{PP}$-completeness on `ea`: `InPP ea L ∧ IsPPHard ea L`. -/
def IsPPComplete (ea : α → List αΓ) (L : Set α) : Prop := InPP ea L ∧ IsPPHard ea L

lemma isPPComplete_def (ea : α → List αΓ) (L : Set α) :
    IsPPComplete ea L = (InPP ea L ∧ IsPPHard ea L) := by rfl

@[simp, grind =] lemma isPPComplete_iff {ea : α → List αΓ} {L : Set α} :
    IsPPComplete ea L ↔ InPP ea L ∧ IsPPHard ea L := Iff.rfl

/-- Universal cross-encoding $\mathrm{PP}$-hardness over all finite-alphabet encodings `eb`. -/
def IsUniversalPPHard (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ {β βΓ : Type} [Finite βΓ] (eb : β → List βΓ) (L' : Set β),
    InPP eb L' → PolyTimeManyOneReducible eb ea L' L

lemma isUniversalPPHard_def (ea : α → List αΓ) (L : Set α) :
    IsUniversalPPHard ea L = (∀ {β βΓ : Type} [Finite βΓ] (eb : β → List βΓ) (L' : Set β),
      InPP eb L' → PolyTimeManyOneReducible eb ea L' L) := by rfl

@[simp, grind =] lemma isUniversalPPHard_iff {ea : α → List αΓ} {L : Set α} :
    IsUniversalPPHard ea L ↔ ∀ {β βΓ : Type} [Finite βΓ] (eb : β → List βΓ) (L' : Set β),
      InPP eb L' → PolyTimeManyOneReducible eb ea L' L := Iff.rfl

/-- Universal $\mathrm{PP}$-hardness implies same-encoding `IsPPHard`. -/
theorem IsUniversalPPHard.isPPHard [Finite αΓ] {ea : α → List αΓ} {L : Set α}
    (h : IsUniversalPPHard ea L) : IsPPHard ea L := fun L' hL' ↦ h ea L' hL'

/-- Parsimonious polynomial-time reducibility between counting functions `f : α → ℕ` and
`g : β → ℕ`: there exists a polynomial-time map `r : α → β` with `∀ x, f x = g (r x)`. -/
def ParsimoniousReducible (ea : α → List αΓ) (eb : β → List βΓ)
    (f : α → ℕ) (g : β → ℕ) : Prop :=
  ∃ r : α → β, ComputableInPolyTime ea eb r ∧ ∀ x, f x = g (r x)

lemma parsimoniousReducible_def (ea : α → List αΓ) (eb : β → List βΓ) (f : α → ℕ) (g : β → ℕ) :
    ParsimoniousReducible ea eb f g =
      (∃ r : α → β, ComputableInPolyTime ea eb r ∧ ∀ x, f x = g (r x)) := by rfl

@[simp, grind =] lemma parsimoniousReducible_iff {ea : α → List αΓ} {eb : β → List βΓ}
    {f : α → ℕ} {g : β → ℕ} :
    ParsimoniousReducible ea eb f g ↔
      ∃ r : α → β, ComputableInPolyTime ea eb r ∧ ∀ x, f x = g (r x) := Iff.rfl

/-- Reflexivity of parsimonious reducibility over any finite alphabet. -/
theorem ParsimoniousReducible.refl [Finite αΓ] (ea : α → List αΓ) (f : α → ℕ) :
    ParsimoniousReducible ea ea f f := ⟨id, computableInPolyTime_id ea, fun _ ↦ rfl⟩

/-- Transitivity of parsimonious reducibility. -/
theorem ParsimoniousReducible.trans {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ}
    {f : α → ℕ} {g : β → ℕ} {h : γ → ℕ}
    (h₁₂ : ParsimoniousReducible ea eb f g) (h₂₃ : ParsimoniousReducible eb ec g h) :
    ParsimoniousReducible ea ec f h := by
  rcases h₁₂ with ⟨r₁, hr₁, hfg⟩; rcases h₂₃ with ⟨r₂, hr₂, hgh⟩
  exact ⟨r₂ ∘ r₁, hr₁.comp hr₂, fun x ↦ (hfg x).trans (hgh (r₁ x))⟩

end Definitions

/-! ### Section 2: Internal Polynomial-Time and Combinatorial Helpers -/

section Helpers

variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}

private lemma finite_of_polyTime {f : α → β} (hf : ComputableInPolyTime ea eb f) :
    Finite αΓ := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  let _ := M.tm.Γk₀Fin; exact Finite.of_equiv _ M.inputAlphabet

private lemma finite_fst_of_polyTime_prod {f : α × β → Bool}
    (hf : ComputableInPolyTime (encodeProdList ea eb) encodeBool f) : Finite αΓ := by
  have _ : Finite (αΓ ⊕ βΓ) := finite_of_polyTime hf
  exact Finite.of_injective (Sum.inl : αΓ → αΓ ⊕ βΓ) Sum.inl_injective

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

private lemma pgetD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea (id : List Bool → List Bool) f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma pevalPoly_unary (q : Polynomial ℕ) :
    ComputableInPolyTime unaryUnit unaryUnit (fun n ↦ q.eval n) :=
  (computableInPolyTime_evalPoly_unary unaryUnit q).of_eq fun _ ↦ by simp

private lemma pslice {w : α → List Bool} {start len : α → ℕ}
    (hw : ComputableInPolyTime ea (id : List Bool → List Bool) w)
    (hstart : ComputableInPolyTime ea unaryUnit start)
    (hlen : ComputableInPolyTime ea unaryUnit len) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ ((w x).drop (start x)).take (len x)) := by
  have _ : Finite αΓ := finite_of_polyTime hw
  have hrem := psub (hw.comp (computableInPolyTime_length (id : List Bool → List Bool))) hstart
  have hmin : ComputableInPolyTime ea unaryUnit (fun x ↦ min (len x) ((w x).length - start x)) :=
    (ComputableInPolyTime.ite (ple hlen hrem) hlen hrem).of_eq fun x ↦ by
      by_cases h : len x ≤ (w x).length - start x
      · simp [h]
      · simp [h, min_eq_right (Nat.le_of_not_le h)]
  refine (hmin.build_bool_list
    (pgetD (pfst.comp hw) (padd (pfst.comp hstart) psnd))).of_eq fun x ↦ ?_
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  simp only [List.length_map, List.length_range, lt_min_iff] at hi
  simp [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (show start x + i < (w x).length by omega)]

private lemma nat_card_fixed_eq_finset_card (n : ℕ) (P : List Bool → Bool) :
    Nat.card {w : List Bool // w.length = n ∧ P w = true} =
      (Finset.univ.filter fun v : Fin n → Bool ↦ P (List.ofFn v) = true).card := by
  rw [← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun ⟨w, hw, hP⟩ ↦ ⟨fun i ↦ w[i.val]'(hw.symm ▸ i.isLt), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hof : List.ofFn (fun i : Fin n ↦ w[i.val]'(hw.symm ▸ i.isLt)) = w :=
          List.ext_getElem (by simp [hw]) fun i hi _ ↦ by simp
        rwa [hof]⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨List.ofFn v, List.length_ofFn, by
        simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hv⟩
      left_inv := fun ⟨w, hw, _⟩ ↦
        Subtype.ext (List.ext_getElem (by simp [hw]) fun i hi _ ↦ by simp)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (funext fun i ↦ by simp) }

private lemma finset_card_ofFn_congr {n m : ℕ} (h : n = m) (P : List Bool → Bool) :
    (Finset.univ.filter fun v : Fin n → Bool ↦ P (List.ofFn v) = true).card =
      (Finset.univ.filter fun v : Fin m → Bool ↦ P (List.ofFn v) = true).card := by subst h; rfl

private lemma list_range_add (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega, List.range_succ, ih, List.range_succ,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private lemma finite_list_bool_le (B : ℕ) (P : List Bool → Prop) :
    Finite {w : List Bool // w.length ≤ B ∧ P w} := by
  refine Finite.of_injective
    (f := fun s : {w : List Bool // w.length ≤ B ∧ P w} ↦
      (⟨⟨s.val.length, Nat.lt_succ_of_le s.property.1⟩, fun i : Fin s.val.length ↦
          s.val[i.val]'i.isLt⟩ :
        Σ k : Fin (B + 1), Fin k.val → Bool)) ?_
  rintro ⟨w₁, _, _⟩ ⟨w₂, _, _⟩ h
  have hlen : w₁.length = w₂.length := congrArg (fun p ↦ p.1.val) h
  have hheq := (Sigma.mk.inj_iff.mp h).2
  refine Subtype.ext (List.ext_getElem hlen fun i hi _ ↦ ?_)
  have hget : ∀ (n m : ℕ) (f : Fin n → Bool) (g : Fin m → Bool) (hnm : n = m),
      HEq f g → ∀ (j : ℕ) (hj : j < n), f ⟨j, hj⟩ = g ⟨j, hnm ▸ hj⟩ := by
    rintro n _ f g rfl hfg j hj; exact congrFun (eq_of_heq hfg) ⟨j, hj⟩
  exact hget w₁.length w₂.length _ _ hlen hheq i hi

private lemma finite_list_bool_eq (B : ℕ) (P : List Bool → Prop) :
    Finite {w : List Bool // w.length = B ∧ P w} := by
  have _ := finite_list_bool_le B P
  exact Finite.of_injective
    (f := fun s : {w : List Bool // w.length = B ∧ P w} ↦
      (⟨s.val, s.property.1.le, s.property.2⟩ : {w : List Bool // w.length ≤ B ∧ P w}))
    (fun a b h ↦ Subtype.ext (by simpa using congrArg Subtype.val h))

private lemma list_getElem_cons_of_eq_succ {γ : Type*} (a : γ) (l : List γ) {n m : ℕ}
    (hn : n < (a :: l).length) (hnm : n = m + 1) :
    (a :: l)[n]'hn = l[m]'(by simp at hn; omega) := by
  subst hnm; rfl

private def firstTrueIdx (w : List Bool) : ℕ :=
  ((List.range w.length).filter
    fun i ↦ (List.range (i + 1)).all (fun j ↦ !(w.getD j false))).length

private lemma firstTrueIdx_replicate_false_cons_true (k : ℕ) (u : List Bool) :
    firstTrueIdx (List.replicate k false ++ true :: u) = k := by
  let L := List.replicate k false ++ true :: u
  have hlen : L.length = k + (u.length + 1) := by simp [L]
  have hget_lt : ∀ j < k, L.getD j false = false := fun j hj ↦ by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hj]),
      List.getElem?_replicate]; simp [hj]
  have hget_eq : L.getD k false = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]; simp
  have hpred : ∀ i ∈ List.range L.length,
      (List.range (i + 1)).all (fun j ↦ !(L.getD j false)) = decide (i < k) := fun i _ ↦ by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_true_eq]
    refine ⟨fun h ↦ ?_, fun hi j hj ↦ hget_lt j (by omega)⟩
    by_contra hge; have hfk := h k (by omega); rw [hget_eq] at hfk; cases hfk
  rw [firstTrueIdx, List.filter_congr hpred, hlen, list_range_add, List.filter_append,
    List.length_append]
  have h1 : ((List.range k).filter fun i ↦ decide (i < k)).length = k := by
    rw [List.filter_eq_self.mpr fun i hi ↦ by simp [List.mem_range.mp hi], List.length_range]
  have h2 : (((List.range (u.length + 1)).map (k + ·)).filter fun i ↦ decide (i < k)).length = 0 :=
    List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun i hi ↦ by
      rcases List.mem_map.mp hi with ⟨_, _, rfl⟩; simp)
  omega

private lemma firstTrueIdx_getElem_false {w : List Bool} {i : ℕ}
    (hi : i < firstTrueIdx w) (hilen : i < w.length) : w[i]'hilen = false := by
  by_contra hne
  have hti : w[i]'hilen = true := by cases h : w[i]'hilen <;> simp_all
  have hsplit : List.range w.length = List.range i ++ (List.range (w.length - i)).map (i + ·) := by
    conv_lhs => rw [show w.length = i + (w.length - i) by omega]
    exact list_range_add i (w.length - i)
  have hle : firstTrueIdx w ≤ i := by
    rw [firstTrueIdx, hsplit, List.filter_append, List.length_append]
    have hzero : (((List.range (w.length - i)).map (i + ·)).filter
        fun m ↦ (List.range (m + 1)).all (fun j ↦ !(w.getD j false))).length = 0 :=
      List.length_eq_zero_iff.mpr (List.filter_eq_nil_iff.mpr fun m hm ↦ by
        rcases List.mem_map.mp hm with ⟨_, _, rfl⟩
        rw [Bool.not_eq_true, List.all_eq_false]
        exact ⟨i, List.mem_range.mpr (by omega), by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilen, hti]⟩)
    rw [hzero, Nat.add_zero]; exact (List.length_filter_le _ _).trans (by simp)
  omega

private lemma firstTrueIdx_getElem_true {w : List Bool} (hlt : firstTrueIdx w < w.length) :
    w[firstTrueIdx w]'hlt = true := by
  by_contra hne
  have hfk : w[firstTrueIdx w]'hlt = false := by cases h : w[firstTrueIdx w]'hlt <;> simp_all
  set k := firstTrueIdx w
  have hsplit : List.range w.length =
      List.range (k + 1) ++ (List.range (w.length - (k + 1))).map (k + 1 + ·) := by
    conv_lhs => rw [show w.length = (k + 1) + (w.length - (k + 1)) by omega]
    exact list_range_add (k + 1) (w.length - (k + 1))
  have hall : ((List.range (k + 1)).filter
      fun m ↦ (List.range (m + 1)).all (fun j ↦ !(w.getD j false))).length = k + 1 := by
    rw [List.filter_eq_self.mpr, List.length_range]
    intro m hm; simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
    intro j hj
    have hjm : j ≤ k := by have := List.mem_range.mp hm; omega
    have hjlen : j < w.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlen]
    rcases hjm.lt_or_eq with hltj | rfl
    · simp [firstTrueIdx_getElem_false hltj hjlen]
    · simp [k, hfk]
  have hkdef : k = ((List.range w.length).filter
      fun m ↦ (List.range (m + 1)).all (fun j ↦ !(w.getD j false))).length := rfl
  rw [hsplit, List.filter_append, List.length_append, hall] at hkdef; omega

private lemma pfirstTrueIdx :
    ComputableInPolyTime (id : List Bool → List Bool) unaryUnit firstTrueIdx :=
  (computableInPolyTime_length (id : List Bool → List Bool)).count_lt
    ((psnd.comp computableInPolyTime_succ_unary).forall_lt (pgetD (pfst.comp pfst) psnd).not)

/-- Counting true bits of `w` in `0, ..., n - 1` modulo 2 (parity). -/
private def parityPrefix (w : List Bool) (n : ℕ) : Bool :=
  decide (((List.range n).filter fun i ↦ w.getD i false).length % 2 = 1)

private lemma pparityPrefix :
    ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit) encodeBool
      (fun p ↦ parityPrefix p.1 p.2) :=
  peq (((psnd.count_lt (pgetD (pfst.comp pfst) psnd)).prodMk (pconst 2)).comp
    computableInPolyTime_mod_unary) (pconst 1)

private lemma filter_count_ofFn_parity {k : ℕ} (s : Fin k → Bool) :
    ((List.range k).filter fun i ↦ (List.ofFn s).getD i false).length =
      (Finset.univ.filter fun i : Fin k ↦ s i = true).card := by
  have hlen : (List.finRange k).map Fin.val = List.range k :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hlen, List.filter_map, List.length_map]
  have hcongr : (List.finRange k).filter ((fun i ↦ (List.ofFn s).getD i false) ∘ Fin.val) =
      (List.finRange k).filter (fun i : Fin k ↦ s i) :=
    List.filter_congr fun i _ ↦ by
      dsimp only [Function.comp_def]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.isLt])]; simp
  rw [hcongr, ← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _)]
  congr 1; ext i; simp

/-- Cardinality of fixed-length witnesses accepted by `P` equals the padded witness count when
trailing bits are forced to `false`. -/
private lemma card_pad_zero_suffix {B B' : ℕ} (hBB' : B ≤ B') (P : List Bool → Bool) :
    Nat.card {u : List Bool // u.length = B ∧ P u = true} =
      Nat.card {w : List Bool // w.length = B' ∧
        (P (w.take B) && (List.range w.length).all fun i ↦
          decide (i < B) || !(w.getD i false)) = true} := by
  refine Nat.card_congr
    { toFun := fun ⟨u, hu, hPu⟩ ↦
        ⟨u ++ List.replicate (B' - B) false, by simp [hu]; omega, by
          have htake : (u ++ List.replicate (B' - B) false).take B = u := by
            rw [List.take_append_of_le_length (by omega), ← hu, List.take_length]
          rw [htake, hPu, Bool.true_and, List.all_eq_true]
          intro i hi; rw [List.mem_range] at hi
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
          by_cases hiB : i < B
          · exact Or.inl hiB
          · right; rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
              List.getElem?_replicate]
            have hilen : i < B' := by simp [hu] at hi; omega
            simp [show i - u.length < B' - B by omega]⟩
      invFun := fun ⟨w, hw, hVw⟩ ↦ by
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range,
          Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hVw
        exact ⟨w.take B, by simp [hw, hBB'], hVw.1⟩
      left_inv := fun ⟨u, hu, _⟩ ↦ Subtype.ext (by
        dsimp only; rw [List.take_append_of_le_length (by omega), ← hu, List.take_length])
      right_inv := fun ⟨w, hw, hVw⟩ ↦ Subtype.ext (by
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range,
          Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hVw
        refine List.ext_getElem (by simp [hw]; omega) fun i hi _ ↦ ?_
        have hiw : i < w.length := by simp [hw] at hi; omega
        by_cases hiB : i < B
        · rw [List.getElem_append_left (by simp [hw]; omega), List.getElem_take]
        · rw [List.getElem_append_right (by simp [hw]; omega), List.getElem_replicate]
          rcases hVw.2 i (by omega) with hlt | hfalse
          · exact (hiB hlt).elim
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw] at hfalse
            simpa using hfalse.symm) }

/-- Padding a `#P` witness length from `q` up to any pointwise larger polynomial `q'`. -/
private lemma inSharpP_pad {ea : α → List αΓ} {q q' : Polynomial ℕ}
    {V : α × List Bool → Bool} (hVP : ComputableInPolyTime (encodeProdList ea id) encodeBool V)
    (hle : ∀ n, q.eval n ≤ q'.eval n) :
    ∃ V' : α × List Bool → Bool,
      ComputableInPolyTime (encodeProdList ea id) encodeBool V' ∧
        ∀ x,
          Nat.card {w : List Bool // w.length = q.eval (ea x).length ∧ V (x, w) = true} =
            Nat.card {w : List Bool // w.length = q'.eval (ea x).length ∧ V' (x, w) = true} := by
  have _ : Finite αΓ := finite_fst_of_polyTime_prod hVP
  let enc := encodeProdList ea (id : List Bool → List Bool)
  have hq : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ q.eval (ea p.1).length) :=
    pfst.comp (computableInPolyTime_evalPoly_unary ea q)
  have hlenW : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ p.2.length) :=
    psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hpref : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ p.2.take (q.eval (ea p.1).length)) :=
    (pslice psnd (pconst 0) hq).of_eq fun p ↦ by simp
  have hsuf : ComputableInPolyTime enc encodeBool
      (fun p : α × List Bool ↦ (List.range p.2.length).all fun i ↦
        decide (i < q.eval (ea p.1).length) || !(p.2.getD i false)) :=
    hlenW.forall_lt ((plt psnd (pfst.comp hq)).or (pgetD (pfst.comp psnd) psnd).not)
  refine ⟨fun p ↦ V (p.1, p.2.take (q.eval (ea p.1).length)) &&
      (List.range p.2.length).all fun i ↦
        decide (i < q.eval (ea p.1).length) || !(p.2.getD i false),
    ((pfst.prodMk hpref).comp hVP).and hsuf, fun x ↦ card_pad_zero_suffix (hle (ea x).length) _⟩

private lemma prod_sub_eq_sum_sign_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℤ) :
    ∏ i ∈ s, (a i - b i) =
      ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * (∏ i ∈ s \ t, a i) * ∏ i ∈ t, b i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, Finset.powerset_insert, Finset.sum_union
      (Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
        rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
        exact hx (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self x u))),
      Finset.sum_image (fun u₁ hu₁ u₂ hu₂ heq ↦ by
        have h1 : x ∉ u₁ := fun h ↦ hx (Finset.mem_powerset.mp hu₁ h)
        have h2 : x ∉ u₂ := fun h ↦ hx (Finset.mem_powerset.mp hu₂ h)
        ext y; by_cases hy : y = x
        · subst hy; simp [h1, h2]
        · simpa [hy] using Finset.ext_iff.mp heq y),
      sub_mul, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hxt : x ∉ t := fun h ↦ hx (Finset.mem_powerset.mp ht h)
      have hsdiff : insert x s \ t = insert x (s \ t) := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim Or.inl fun hy ↦ Or.inr ⟨hy, h2⟩,
          fun h ↦ h.elim (fun hy ↦ ⟨Or.inl hy, hy ▸ hxt⟩) fun ⟨hy, h2⟩ ↦ ⟨Or.inr hy, h2⟩⟩
      rw [hsdiff, Finset.prod_insert (by simp [hx])]; ring
    · refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hxt : x ∉ t := fun h ↦ hx (Finset.mem_powerset.mp ht h)
      have hsdiff : insert x s \ insert x t = s \ t := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun hy ↦ h2 (Or.inl hy)), fun h ↦ h2 (Or.inr h)⟩,
          fun ⟨hy, hnt⟩ ↦ ⟨Or.inr hy, fun h ↦ h.elim (fun h' ↦ hx (h' ▸ hy)) hnt⟩⟩
      rw [hsdiff, Finset.card_insert_of_notMem hxt, Finset.prod_insert hxt, pow_succ]; ring

private lemma prod_sub_fin_eq_sum_bool (k : ℕ) (a b : Fin k → ℤ) :
    ∏ i : Fin k, (a i - b i) =
      ∑ s : Fin k → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun i : Fin k ↦ s i = true).card *
          ∏ i : Fin k, if s i then b i else a i := by
  rw [prod_sub_eq_sum_sign_prod]
  let e : (Fin k → Bool) ≃ Finset (Fin k) :=
    { toFun := fun s ↦ Finset.univ.filter fun i ↦ s i = true
      invFun := fun t i ↦ decide (i ∈ t)
      left_inv := fun s ↦ funext fun i ↦ by cases h : s i <;> simp [h]
      right_inv := fun t ↦ by ext i; simp }
  rw [← Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)]
  refine Finset.sum_congr (by ext t; simp) fun t _ ↦ ?_
  rw [show Finset.univ.filter (fun i : Fin k ↦ e.symm t i = true) = t from e.apply_symm_apply t,
    mul_assoc]
  congr 1
  have hunion : (Finset.univ \ t) ∪ t = Finset.univ :=
    Finset.sdiff_union_of_subset (Finset.subset_univ t)
  conv_rhs => rw [← hunion, Finset.prod_union disjoint_sdiff_self_left]
  exact congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun i hi ↦ by simp [e, (Finset.mem_sdiff.mp hi).2])
    (Finset.prod_congr rfl fun i hi ↦ by simp [e, hi])

/-- Block-packing bijection between `T` bounded witnesses of lengths `qLen i ≤ Qm` and
length-`T * Qm` bit-vectors with zero padding inside each block. -/
private lemma card_piFinset_eq_block_packed (T Qm : ℕ) (qLen : ℕ → ℕ)
    (hQle : ∀ i : Fin T, qLen i.val ≤ Qm) (P : ℕ → List Bool → Bool) :
    (Fintype.piFinset fun i : Fin T ↦
      Finset.univ.filter fun u : Fin (qLen i.val) → Bool ↦ P i.val (List.ofFn u) = true).card =
    (Finset.univ.filter fun z : Fin (T * Qm) → Bool ↦
      ((List.range T).all fun i ↦
        P i (((List.ofFn z).drop (i * Qm)).take (qLen i)) &&
        (List.range Qm).all fun j ↦
          decide (j < qLen i) || !((List.ofFn z).getD (i * Qm + j) false)) = true).card := by
  have hdiv_lt : ∀ k : Fin (T * Qm), k.val / Qm < T := fun k ↦
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq k.isLt (mul_comm T Qm))
  have hF_congr : ∀ (F : ∀ i : Fin T, Fin (qLen i.val) → Bool)
      {a b : Fin T} (hab : a = b) {x : Fin (qLen a.val)} {y : Fin (qLen b.val)} (hxy : x.val =
          y.val),
      F a x = F b y := by
    rintro F a _ rfl x y hxy; exact congrArg (F a) (Fin.ext hxy)
  refine Finset.card_bij
    (fun (F : ∀ i : Fin T, Fin (qLen i.val) → Bool) _ (k : Fin (T * Qm)) ↦
      if hj : k.val % Qm < qLen
          (k.val / Qm) then F ⟨k.val / Qm, hdiv_lt k⟩ ⟨k.val % Qm, hj⟩ else false)
    ?_ ?_ ?_
  · intro F hF
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, Bool.not_eq_true']
    intro i hiT
    have hQi : qLen i ≤ Qm := hQle ⟨i, hiT⟩
    have hidx : ∀ j < Qm, i * Qm + j < T * Qm := fun j hj ↦ by
      have := Nat.mul_le_mul_right Qm (show i + 1 ≤ T by omega)
      rw [Nat.add_one_mul] at this; omega
    have hdm : ∀ j < Qm, (i * Qm + j) / Qm = i ∧ (i * Qm + j) % Qm = j := fun j hj ↦
      ⟨by rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero],
       by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]⟩
    have hslice : ((List.ofFn fun k : Fin (T * Qm) ↦
        if hj : k.val % Qm < qLen (k.val / Qm) then
          F ⟨k.val / Qm, hdiv_lt k⟩ ⟨k.val % Qm, hj⟩
        else false).drop (i * Qm)).take (qLen i) = List.ofFn (F ⟨i, hiT⟩) := by
      refine List.ext_getElem (by
        simp only [List.length_take, List.length_drop, List.length_ofFn]
        have := Nat.mul_le_mul_right Qm (show i + 1 ≤ T by omega)
        rw [Nat.add_one_mul] at this; omega) fun j hj _ ↦ ?_
      simp only [List.length_take, List.length_drop, List.length_ofFn, lt_min_iff] at hj
      have hjQ : j < qLen i := hj.1
      obtain ⟨hd, hm⟩ := hdm j (lt_of_lt_of_le hjQ hQi)
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      have hcond : (i * Qm + j) % Qm < qLen ((i * Qm + j) / Qm) := by rw [hd, hm]; exact hjQ
      rw [dite_eq_left hcond]
      exact hF_congr F (Fin.ext hd) hm
    refine ⟨by simpa [hslice] using hF ⟨i, hiT⟩, fun j hjQm ↦ ?_⟩
    by_cases hjQ : j < qLen i
    · exact Or.inl hjQ
    · right; obtain ⟨hd, hm⟩ := hdm j hjQm
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hidx j hjQm])]
      simp [hd, hm, hjQ]
  · intro F₁ _ F₂ _ heq; funext i j
    have hjQm : j.val < Qm := lt_of_lt_of_le j.isLt (hQle i)
    have hidx : i.val * Qm + j.val < T * Qm := by
      have := Nat.mul_le_mul_right Qm (show i.val + 1 ≤ T by omega)
      rw [Nat.add_one_mul] at this; omega
    have hd : (i.val * Qm + j.val) / Qm = i.val := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hjQm, Nat.add_zero]
    have hm : (i.val * Qm + j.val) % Qm = j.val := by
      rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hjQm]
    have h := congrFun heq ⟨i.val * Qm + j.val, hidx⟩
    have hcond : (i.val * Qm + j.val) % Qm < qLen ((i.val * Qm + j.val) / Qm) := by
        rw [hd, hm]; exact j.isLt
    rw [dite_eq_left hcond, dite_eq_left hcond] at h
    exact (hF_congr F₁ (Fin.ext hd) hm).symm.trans (h.trans (hF_congr F₂ (Fin.ext hd) hm))
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.all_eq_true, List.mem_range,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hz
    let F : ∀ i : Fin T, Fin (qLen i.val) → Bool := fun i j ↦
      z ⟨i.val * Qm + j.val, by
        have hjQm : j.val < Qm := lt_of_lt_of_le j.isLt (hQle i)
        have := Nat.mul_le_mul_right Qm (show i.val + 1 ≤ T by omega)
        rw [Nat.add_one_mul] at this; omega⟩
    refine ⟨F, ?_, funext fun k ↦ ?_⟩
    · simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i; have hQi := hQle i
      have hslice : ((List.ofFn z).drop (i.val * Qm)).take (qLen i.val) = List.ofFn (F i) :=
        List.ext_getElem (by
          simp only [List.length_take, List.length_drop, List.length_ofFn]
          have := Nat.mul_le_mul_right Qm (show i.val + 1 ≤ T by omega)
          rw [Nat.add_one_mul] at this; omega) fun j hj _ ↦ by
          simp only [List.length_take, List.length_drop, List.length_ofFn, lt_min_iff] at hj
          simp [F]
      simpa [hslice] using (hz i.val i.isLt).1
    · have hQmpos : 0 < Qm := Nat.pos_of_ne_zero fun h0 ↦ by have hk := k.isLt; simp [h0] at hk
      have hi : k.val / Qm < T := hdiv_lt k
      have hdivmod : (k.val / Qm) * Qm + k.val % Qm = k.val := by
        rw [mul_comm]; exact Nat.div_add_mod k.val Qm
      by_cases hj : k.val % Qm < qLen (k.val / Qm)
      · simp only [hj, ↓reduceDIte, F]; congr 1; exact Fin.ext hdivmod
      · simp only [hj, ↓reduceDIte]
        rcases (hz (k.val / Qm) hi).2 (k.val % Qm) (Nat.mod_lt k.val hQmpos) with hlt | hfalse
        · exact (hj hlt).elim
        · rw [hdivmod, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by simp [k.isLt])] at hfalse
          simpa using hfalse.symm

private def isOneHot (w : List Bool) (T : ℕ) : Bool :=
  let k := firstTrueIdx w
  decide (k < T) && (List.range T).all fun j ↦ decide (j ≤ k) || !(w.getD j false)

private lemma list_ofFn_oneHot {T : ℕ} (k : Fin T) :
    List.ofFn (fun i : Fin T ↦ decide (i = k)) =
      List.replicate k.val false ++ true :: List.replicate (T - k.val - 1) false := by
  refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
  simp only [List.length_ofFn] at hi
  by_cases hik : i < k.val
  · rw [List.getElem_append_left (by simp [hik]), List.getElem_replicate, List.getElem_ofFn]
    simp [Fin.ext_iff, Nat.ne_of_lt hik]
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_replicate, List.getElem_ofFn]
    by_cases hieq : i = k.val
    · subst hieq; simp
    · rw [list_getElem_cons_of_eq_succ true _ _ (show i - k.val = (i - k.val - 1) + 1 by omega),
        List.getElem_replicate]; simp [Fin.ext_iff, hieq]

private lemma isOneHot_ofFn_iff {T : ℕ} (w : Fin T → Bool) :
    isOneHot (List.ofFn w) T = true ↔ ∃ k : Fin T, w = fun i ↦ decide (i = k) := by
  simp only [isOneHot, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨hlt, hall⟩
    set k := firstTrueIdx (List.ofFn w)
    refine ⟨⟨k, hlt⟩, funext fun i ↦ ?_⟩
    by_cases hik : i.val = k
    · have hfi : i = ⟨k, hlt⟩ := Fin.ext hik; subst hfi
      have htk := firstTrueIdx_getElem_true (w := List.ofFn w) (by simp [k, hlt])
      simp only [List.getElem_ofFn] at htk
      simpa [k] using htk
    · simp only [show i ≠ ⟨k, hlt⟩ from fun h ↦ hik (congrArg Fin.val h), decide_false]
      rcases Nat.lt_or_gt_of_ne hik with hlti | hgti
      · simpa using firstTrueIdx_getElem_false (w := List.ofFn w) hlti (by simp [i.isLt])
      · rcases hall i.val i.isLt with hle | hfalse
        · omega
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.isLt])] at hfalse
          simpa using hfalse
  · rintro ⟨k, rfl⟩
    have hidx : firstTrueIdx (List.ofFn fun i : Fin T ↦ decide (i = k)) = k.val := by
      rw [list_ofFn_oneHot]; exact firstTrueIdx_replicate_false_cons_true k.val _
    refine ⟨by rw [hidx]; exact k.isLt, fun i hi ↦ ?_⟩
    rw [hidx]; by_cases hik : i ≤ k.val
    · exact Or.inl hik
    · right; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
      simp [Fin.ext_iff, show i ≠ k.val by omega]

end Helpers

/-! ### Section 3: Canonical Equivalences for `InExactSharpP` -/

section SharpPEquiv

variable {α αΓ : Type}

/-- `Fin`-indexed characterization of `InExactSharpP`: `f x` equals the `Finset` cardinality of
accepted fixed-length Boolean vectors `Fin (q.eval (ea x).length) → Bool`. -/
theorem inSharpP_iff_fin {ea : α → List αΓ} {f : α → ℕ} :
    InExactSharpP ea f ↔
      ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
        ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
          ∀ x, f x =
            (Finset.univ.filter fun w : Fin (q.eval (ea x).length) → Bool ↦
              V (x, List.ofFn w) = true).card :=
  ⟨fun ⟨q, V, hVP, hVf⟩ ↦ ⟨q, V, hVP, fun x ↦ by rw [hVf x, nat_card_fixed_eq_finset_card]⟩,
   fun ⟨q, V, hVP, hVf⟩ ↦ ⟨q, V, hVP, fun x ↦ by rw [hVf x, nat_card_fixed_eq_finset_card]⟩⟩

/-- Bounded-length witness characterization of `InExactSharpP`: `f` belongs to `InExactSharpP ea`
if and only if there exist `q : Polynomial ℕ` and a polynomial-time verifier `V` such that `f x`
counts all binary witnesses `w` of length at most `q.eval (ea x).length` accepted by `V`. -/
theorem inSharpP_iff_le {ea : α → List αΓ} {f : α → ℕ} :
    InExactSharpP ea f ↔
      ∃ (q : Polynomial ℕ) (V : α × List Bool → Bool),
        ComputableInPolyTime (encodeProdList ea id) encodeBool V ∧
          ∀ x, f x = Nat.card {w : List Bool // w.length ≤ q.eval (ea x).length ∧
            V (x, w) = true} := by
  constructor
  · rintro ⟨q, V, hVP, hVf⟩
    have _ : Finite αΓ := finite_fst_of_polyTime_prod hVP
    let enc := encodeProdList ea (id : List Bool → List Bool)
    have hlenW : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ p.2.length) :=
      psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))
    have hqX : ComputableInPolyTime enc unaryUnit
        (fun p : α × List Bool ↦ q.eval (ea p.1).length) :=
      pfst.comp (computableInPolyTime_evalPoly_unary ea q)
    refine ⟨q, fun p ↦ decide (p.2.length = q.eval (ea p.1).length) && V p,
      (peq hlenW hqX).and hVP, fun x ↦ ?_⟩
    rw [hVf x]
    refine Nat.card_congr
      { toFun := fun ⟨w, hw, hV⟩ ↦ ⟨w, hw.le, by simp [hw, hV]⟩
        invFun := fun ⟨w, _, hV⟩ ↦ by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hV; exact ⟨w, hV.1, hV.2⟩
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  · rintro ⟨q, V, hVP, hVf⟩
    have _ : Finite αΓ := finite_fst_of_polyTime_prod hVP
    let enc := encodeProdList ea (id : List Bool → List Bool)
    have hk : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ firstTrueIdx p.2) :=
      psnd.comp pfirstTrueIdx
    have hlenW : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ p.2.length) :=
      psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))
    have hpayload : ComputableInPolyTime enc (id : List Bool → List Bool)
        (fun p : α × List Bool ↦ (p.2.drop (firstTrueIdx p.2 + 1)).take p.2.length) :=
      pslice psnd (hk.comp computableInPolyTime_succ_unary) hlenW
    let V' : α × List Bool → Bool := fun p ↦
      decide (firstTrueIdx p.2 < p.2.length) &&
        V (p.1, (p.2.drop (firstTrueIdx p.2 + 1)).take p.2.length)
    refine ⟨q + Polynomial.C 1, V', (plt hk hlenW).and ((pfst.prodMk hpayload).comp hVP),
      fun x ↦ ?_⟩
    rw [hVf x]; set B := q.eval (ea x).length
    have hB1 : (q + Polynomial.C 1).eval (ea x).length = B + 1 := by simp [B]
    rw [hB1]
    have hdrop_enc : ∀ (k : ℕ) (u : List Bool),
        ((List.replicate k false ++ true :: u).drop (k + 1)).take
          (List.replicate k false ++ true :: u).length = u := fun k u ↦ by
      have hd : (List.replicate k false ++ true :: u).drop (k + 1) = u := by
        rw [List.drop_append, List.length_replicate, show k + 1 - k = 1 by omega,
          List.drop_eq_nil_of_le (by simp)]; rfl
      rw [hd, List.take_of_length_le (by simp; omega)]
    refine Nat.card_congr
      { toFun := fun ⟨u, hu, hVu⟩ ↦
          let k := B - u.length
          ⟨List.replicate k false ++ true :: u, by simp [k]; omega, by
            have hidx := firstTrueIdx_replicate_false_cons_true k u
            simp only [V', hidx, hdrop_enc, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by simp [k], hVu⟩⟩
        invFun := fun ⟨w, hw, hVw⟩ ↦ by
          simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hVw
          exact ⟨(w.drop (firstTrueIdx w + 1)).take w.length, by simp [hw], hVw.2⟩
        left_inv := fun ⟨u, _, _⟩ ↦ Subtype.ext (by
          dsimp only; rw [firstTrueIdx_replicate_false_cons_true, hdrop_enc])
        right_inv := fun ⟨w, hw, hVw⟩ ↦ Subtype.ext (by
          simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hVw
          set k := firstTrueIdx w; have hklt : k < w.length := hVw.1
          have htake : (w.drop (k + 1)).take w.length = w.drop (k + 1) :=
            List.take_of_length_le (by simp)
          have hsub : B - ((w.drop (k + 1)).take w.length).length = k := by
            rw [htake, List.length_drop, hw]; omega
          dsimp only; rw [hsub, htake]
          refine List.ext_getElem (by simp; omega) fun i hi _ ↦ ?_
          by_cases hik : i < k
          · rw [List.getElem_append_left (by simp [hik]), List.getElem_replicate]
            exact (firstTrueIdx_getElem_false hik (by omega)).symm
          · rw [List.getElem_append_right (by simp; omega)]; simp only [List.length_replicate]
            by_cases hieq : i = k
            · subst hieq; simp only [Nat.sub_self, List.getElem_cons_zero]
              exact (firstTrueIdx_getElem_true hklt).symm
            · rw [list_getElem_cons_of_eq_succ true _ _ (show i - k = (i - (k + 1)) + 1 by omega),
                List.getElem_drop]; congr 1; omega) }

end SharpPEquiv

/-! ### Section 4: Closure Properties of `InExactSharpP` -/

section SharpPClosure

variable {α β αΓ βΓ : Type}

/-- Pointwise extensionality for `InExactSharpP`. -/
theorem InExactSharpP.of_eq {ea : α → List αΓ} {f g : α → ℕ}
    (hf : InExactSharpP ea f) (heq : ∀ x, f x = g x) : InExactSharpP ea g := by
  rcases hf with ⟨q, V, hVP, hVf⟩; exact ⟨q, V, hVP, fun x ↦ (heq x).symm.trans (hVf x)⟩

/-- The indicator function `x ↦ if d x then 1 else 0` of any polynomial-time Boolean predicate `d`
belongs to `InExactSharpP`. -/
theorem inSharpP_indicator {ea : α → List αΓ} {d : α → Bool}
    (hd : ComputableInPolyTime ea encodeBool d) :
    InExactSharpP ea (fun x ↦ if d x then 1 else 0) := by
  have _ : Finite αΓ := finite_of_polyTime hd
  refine inSharpP_iff_fin.mpr ⟨0, fun p ↦ d p.1, pfst.comp hd, fun x ↦ ?_⟩
  cases hdx : d x <;> simp [hdx]

/-- Every constant function `fun _ ↦ c` belongs to `InExactSharpP ea` over any finite alphabet
`αΓ`. -/
theorem InExactSharpP.const [Finite αΓ] (ea : α → List αΓ) (c : ℕ) :
    InExactSharpP ea (fun _ ↦ c) := by
  let enc := encodeProdList ea (id : List Bool → List Bool)
  have hlen : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ p.2.length) :=
    psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hk : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ firstTrueIdx p.2) :=
    psnd.comp pfirstTrueIdx
  have hVP : ComputableInPolyTime enc encodeBool
      (fun p : α × List Bool ↦ isOneHot p.2 p.2.length) :=
    (plt hk hlen).and
      (hlen.forall_lt ((ple psnd (pfst.comp hk)).or (pgetD (pfst.comp psnd) psnd).not))
  refine inSharpP_iff_fin.mpr ⟨Polynomial.C c, fun p ↦ isOneHot p.2 p.2.length, hVP, fun x ↦ ?_⟩
  rw [finset_card_ofFn_congr (Polynomial.eval_C (a := c) (x := (ea x).length))
    (fun w ↦ isOneHot w w.length)]
  let oneHot : Fin c → (Fin c → Bool) := fun k i ↦ decide (i = k)
  have hinj : Function.Injective oneHot := fun k₁ k₂ h ↦ by
    have hk := congrFun h k₁; simp only [oneHot, decide_true] at hk
    exact of_decide_eq_true hk.symm
  have hset : (Finset.univ.filter fun w : Fin c → Bool ↦
      isOneHot (List.ofFn w) (List.ofFn w).length = true) = Finset.univ.image oneHot := by
    ext w; simp only [List.length_ofFn, Finset.mem_filter, Finset.mem_univ, true_and,
      isOneHot_ofFn_iff, Finset.mem_image]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

/-- Closure of `InExactSharpP` under precomposition with a polynomial-time computable function. -/
theorem InExactSharpP.comp {ea : α → List αΓ} {eb : β → List βΓ} {h : α → β} {f : β → ℕ}
    (hh : ComputableInPolyTime ea eb h) (hf : InExactSharpP eb f) :
    InExactSharpP ea (f ∘ h) := by
  have _ : Finite αΓ := finite_of_polyTime hh
  rcases hf with ⟨q, V, hVP, hVf⟩; have _ : Finite βΓ := finite_fst_of_polyTime_prod hVP
  rcases hh.exists_output_length_poly with ⟨B, hB⟩
  let enc := encodeProdList ea (id : List Bool → List Bool)
  have hqB : ComputableInPolyTime enc unaryUnit
      (fun p : α × List Bool ↦ q.eval (eb (h p.1)).length) :=
    (pfst.comp hh).comp (computableInPolyTime_evalPoly_unary eb q)
  have hlenW : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ p.2.length) :=
    psnd.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hpref : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ p.2.take (q.eval (eb (h p.1)).length)) :=
    (pslice psnd (pconst 0) hqB).of_eq fun p ↦ by simp
  have hsuf : ComputableInPolyTime enc encodeBool
      (fun p : α × List Bool ↦ (List.range p.2.length).all fun i ↦
        decide (i < q.eval (eb (h p.1)).length) || !(p.2.getD i false)) :=
    hlenW.forall_lt ((plt psnd (pfst.comp hqB)).or (pgetD (pfst.comp psnd) psnd).not)
  refine ⟨q.comp B,
    fun p ↦ V (h p.1, p.2.take (q.eval (eb (h p.1)).length)) &&
      (List.range p.2.length).all fun i ↦
        decide (i < q.eval (eb (h p.1)).length) || !(p.2.getD i false),
    (((pfst.comp hh).prodMk hpref).comp hVP).and hsuf, fun x ↦ ?_⟩
  change f (h x) = _; rw [hVf (h x)]
  exact card_pad_zero_suffix
    (by rw [Polynomial.eval_comp]; exact q.monotone_eval_nat (hB x)) (fun u ↦ V (h x, u))

/-- Closure of `InExactSharpP` under pointwise addition `f₁ + f₂`. -/
theorem InExactSharpP.add {ea : α → List αΓ} {f₁ f₂ : α → ℕ}
    (h₁ : InExactSharpP ea f₁) (h₂ : InExactSharpP ea f₂) :
    InExactSharpP ea (fun x ↦ f₁ x + f₂ x) := by
  rcases h₁ with ⟨q₁, V₁, hV₁P, hV₁f⟩; rcases h₂ with ⟨q₂, V₂, hV₂P, hV₂f⟩
  have _ : Finite αΓ := finite_fst_of_polyTime_prod hV₁P
  let q := q₁ + q₂
  rcases inSharpP_pad (q := q₁) (q' := q) hV₁P (fun n ↦ by simp [q]) with ⟨V₁', hV₁'P, hcard₁⟩
  rcases inSharpP_pad (q := q₂) (q' := q) hV₂P (fun n ↦ by simp [q]) with ⟨V₂', hV₂'P, hcard₂⟩
  let enc := encodeProdList ea (id : List Bool → List Bool)
  let V : α × List Bool → Bool :=
    fun p ↦ if p.2.headD false then V₂' (p.1, p.2.tail) else V₁' (p.1, p.2.tail)
  have hVP : ComputableInPolyTime enc encodeBool V :=
    ComputableInPolyTime.ite (psnd.comp computableInPolyTime_list_headD)
      ((pfst.prodMk (psnd.comp computableInPolyTime_list_tail)).comp hV₂'P)
      ((pfst.prodMk (psnd.comp computableInPolyTime_list_tail)).comp hV₁'P)
  refine ⟨q + Polynomial.C 1, V, hVP, fun x ↦ ?_⟩
  dsimp only; rw [hV₁f x, hV₂f x, hcard₁ x, hcard₂ x]
  set B := q.eval (ea x).length
  have hB1 : (q + Polynomial.C 1).eval (ea x).length = B + 1 := by simp [B]
  rw [hB1]
  have _ := finite_list_bool_eq B (fun w ↦ V₁' (x, w) = true)
  have _ := finite_list_bool_eq B (fun w ↦ V₂' (x, w) = true)
  rw [← Nat.card_sum]
  refine Nat.card_congr
    { toFun := fun
        | .inl ⟨u, hu, hV⟩ => ⟨false :: u, by simp [hu], by simpa [V] using hV⟩
        | .inr ⟨u, hu, hV⟩ => ⟨true :: u, by simp [hu], by simpa [V] using hV⟩
      invFun := fun ⟨w, hw, hV⟩ ↦ match w, hw, hV with
        | false :: u, hw, hV => .inl ⟨u, by simpa using hw, by simpa [V] using hV⟩
        | true :: u, hw, hV => .inr ⟨u, by simpa using hw, by simpa [V] using hV⟩
      left_inv := fun s ↦ by rcases s with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl
      right_inv := fun ⟨w, hw, _⟩ ↦ by
        cases w with | nil => simp at hw | cons b _ => cases b <;> rfl }

/-- Closure of `InExactSharpP` under pointwise multiplication `f₁ * f₂`. -/
theorem InExactSharpP.mul {ea : α → List αΓ} {f₁ f₂ : α → ℕ}
    (h₁ : InExactSharpP ea f₁) (h₂ : InExactSharpP ea f₂) :
    InExactSharpP ea (fun x ↦ f₁ x * f₂ x) := by
  rcases h₁ with ⟨q₁, V₁, hV₁P, hV₁f⟩; rcases h₂ with ⟨q₂, V₂, hV₂P, hV₂f⟩
  have _ : Finite αΓ := finite_fst_of_polyTime_prod hV₁P
  let enc := encodeProdList ea (id : List Bool → List Bool)
  have hq₁ : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ q₁.eval (ea p.1).length) :=
    pfst.comp (computableInPolyTime_evalPoly_unary ea q₁)
  have hq₂ : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ q₂.eval (ea p.1).length) :=
    pfst.comp (computableInPolyTime_evalPoly_unary ea q₂)
  have hw₁ : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ p.2.take (q₁.eval (ea p.1).length)) :=
    (pslice psnd (pconst 0) hq₁).of_eq fun p ↦ by simp
  let V : α × List Bool → Bool := fun p ↦
    V₁ (p.1, p.2.take (q₁.eval (ea p.1).length)) &&
      V₂ (p.1, (p.2.drop (q₁.eval (ea p.1).length)).take (q₂.eval (ea p.1).length))
  refine ⟨q₁ + q₂, V,
    ((pfst.prodMk hw₁).comp hV₁P).and ((pfst.prodMk (pslice psnd hq₁ hq₂)).comp hV₂P), fun x ↦ ?_⟩
  dsimp only; rw [hV₁f x, hV₂f x, ← Nat.card_prod]
  set B₁ := q₁.eval (ea x).length; set B₂ := q₂.eval (ea x).length
  have hB : (q₁ + q₂).eval (ea x).length = B₁ + B₂ := by simp [B₁, B₂]
  rw [hB]
  have htake_app : ∀ (u₁ u₂ : List Bool), u₁.length = B₁ → (u₁ ++ u₂).take B₁ = u₁ :=
    fun u₁ u₂ hu₁ ↦ by rw [List.take_append_of_le_length (by omega), ← hu₁, List.take_length]
  have hdrop_app : ∀ (u₁ u₂ : List Bool), u₁.length = B₁ → u₂.length = B₂ →
      ((u₁ ++ u₂).drop B₁).take B₂ = u₂ := fun u₁ u₂ hu₁ hu₂ ↦ by
    rw [List.drop_append_of_le_length (by omega), ← hu₁, List.drop_length, List.nil_append,
      ← hu₂, List.take_length]
  refine Nat.card_congr
    { toFun := fun ⟨⟨u₁, hu₁, h₁⟩, ⟨u₂, hu₂, h₂⟩⟩ ↦
        ⟨u₁ ++ u₂, by simp [hu₁, hu₂], by
          dsimp only [V]
          rw [show q₁.eval (ea x).length = B₁ from rfl, show q₂.eval (ea x).length = B₂ from rfl,
            htake_app u₁ u₂ hu₁, hdrop_app u₁ u₂ hu₁ hu₂, h₁, h₂]; rfl⟩
      invFun := fun ⟨w, hw, hV⟩ ↦ by
        simp only [V, Bool.and_eq_true] at hV
        exact ⟨⟨w.take B₁, by simp [hw], hV.1⟩, ⟨(w.drop B₁).take B₂, by simp [hw], hV.2⟩⟩
      left_inv := fun ⟨⟨u₁, hu₁, _⟩, ⟨u₂, hu₂, _⟩⟩ ↦ Prod.ext
        (Subtype.ext (htake_app u₁ u₂ hu₁)) (Subtype.ext (hdrop_app u₁ u₂ hu₁ hu₂))
      right_inv := fun ⟨w, hw, _⟩ ↦ Subtype.ext (by
        dsimp only
        rw [List.take_of_length_le (show (w.drop B₁).length ≤ B₂ by simp [hw]),
          List.take_append_drop]) }

/-- Closure of `InExactSharpP` under raising to a constant natural-number power `k`. -/
theorem InExactSharpP.pow_const [Finite αΓ] {ea : α → List αΓ} {f : α → ℕ}
    (hf : InExactSharpP ea f) (k : ℕ) : InExactSharpP ea (fun x ↦ (f x) ^ k) := by
  induction k with
  | zero => exact (InExactSharpP.const ea 1).of_eq fun _ ↦ by simp
  | succ k ih => exact (ih.mul hf).of_eq fun x ↦ by rw [pow_succ]

/-- Closure of `InExactSharpP` under exponential sums over bit-strings of polynomial length
`m.eval (ea x).length`. -/
theorem InExactSharpP.sum_bits {ea : α → List αΓ} {f : α × List Bool → ℕ}
    (hf : InExactSharpP (encodeProdList ea id) f) (m : Polynomial ℕ) :
    InExactSharpP ea (fun x ↦ ∑ w : Fin (m.eval (ea x).length) → Bool, f (x, List.ofFn w)) := by
  rcases inSharpP_iff_fin.mp hf with ⟨q, V, hVP, hVf⟩
  have _ : Finite (αΓ ⊕ Bool) := finite_fst_of_polyTime_prod hVP
  have _ : Finite αΓ := Finite.of_injective (Sum.inl : αΓ → αΓ ⊕ Bool) Sum.inl_injective
  let enc := encodeProdList ea (id : List Bool → List Bool)
  let qTot : Polynomial ℕ := m + q.comp (Polynomial.X + m)
  have hm : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ m.eval (ea p.1).length) :=
    pfst.comp (computableInPolyTime_evalPoly_unary ea m)
  have hqSub : ComputableInPolyTime enc unaryUnit
      (fun p : α × List Bool ↦ q.eval ((ea p.1).length + m.eval (ea p.1).length)) :=
    (padd (pfst.comp (computableInPolyTime_length ea)) hm).comp (pevalPoly_unary q)
  have hw₁ : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : α × List Bool ↦ p.2.take (m.eval (ea p.1).length)) :=
    (pslice psnd (pconst 0) hm).of_eq fun p ↦ by simp
  let V' : α × List Bool → Bool := fun p ↦
    V ((p.1, p.2.take (m.eval (ea p.1).length)),
      (p.2.drop (m.eval (ea p.1).length)).take (q.eval ((ea p.1).length + m.eval (ea p.1).length)))
  refine inSharpP_iff_fin.mpr
    ⟨qTot, V', ((pfst.prodMk hw₁).prodMk (pslice psnd hm hqSub)).comp hVP, fun x ↦ ?_⟩
  set M := m.eval (ea x).length; set Q := q.eval ((ea x).length + M)
  rw [finset_card_ofFn_congr (show qTot.eval (ea x).length = M + Q by simp [qTot, Q, M])
    (fun w ↦ V' (x, w))]
  have hsub : ∀ w : Fin M → Bool, f (x, List.ofFn w) =
      (Finset.univ.filter fun u : Fin Q → Bool ↦ V ((x, List.ofFn w), List.ofFn u) = true).card :=
    fun w ↦ by
      rw [hVf (x, List.ofFn w)]
      exact finset_card_ofFn_congr
        (by dsimp only [Q, M]; rw [length_encodeProdList, id_eq, List.length_ofFn])
        (fun u ↦ V ((x, List.ofFn w), u))
  simp_rw [hsub]; rw [← Finset.card_sigma]
  let e : (Σ _ : Fin M → Bool, Fin Q → Bool) ≃ (Fin (M + Q) → Bool) :=
    { toFun := fun ⟨w, u⟩ i ↦ if hi : i.val < M then w ⟨i.val, hi⟩ else u ⟨i.val - M, by omega⟩
      invFun := fun z ↦ ⟨fun i ↦ z ⟨i.val, by omega⟩, fun j ↦ z ⟨M + j.val, by omega⟩⟩
      left_inv := fun ⟨w, u⟩ ↦
        Sigma.ext (funext fun i ↦ by simp [i.isLt]) (heq_of_eq (funext fun j ↦ by simp))
      right_inv := fun z ↦ funext fun i ↦ by
        by_cases hi : i.val < M
        · simp [hi]
        · simp only [hi, ↓reduceDIte]; congr 1; apply Fin.ext; dsimp only; omega }
  refine Finset.card_bij (fun p _ ↦ e p) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro ⟨w, u⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
    have htake : (List.ofFn (e ⟨w, u⟩)).take M = List.ofFn w :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        simp only [List.length_take, List.length_ofFn, min_eq_left (Nat.le_add_right M Q)] at hi
        simp [e, hi]
    have hdrop : ((List.ofFn (e ⟨w, u⟩)).drop M).take Q = List.ofFn u :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        simp only [List.length_take, List.length_drop, List.length_ofFn,
          Nat.add_sub_cancel_left, min_self] at hi
        simp [e, show ¬ M + i < M by omega]
    simpa [V', M, Q, htake, hdrop] using hp
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and]
    have htake : (List.ofFn z).take M = List.ofFn (e.symm z).1 :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        simp only [List.length_take, List.length_ofFn, min_eq_left (Nat.le_add_right M Q)] at hi
        simp [e]
    have hdrop : ((List.ofFn z).drop M).take Q = List.ofFn (e.symm z).2 :=
      List.ext_getElem (by simp) fun i hi _ ↦ by
        simp only [List.length_take, List.length_drop, List.length_ofFn,
          Nat.add_sub_cancel_left, min_self] at hi
        simp [e]
    simpa [V', M, Q, htake, hdrop] using hz

/-- Closure of `InExactSharpP` under polynomial-range sums
`∑ i ∈ Finset.range (t.eval (ea x).length), f (x, i)`. -/
theorem InExactSharpP.sum_range {ea : α → List αΓ} {f : α × ℕ → ℕ}
    (hf : InExactSharpP (encodeProdList ea unaryUnit) f) (t : Polynomial ℕ) :
    InExactSharpP ea (fun x ↦ ∑ i ∈ Finset.range (t.eval (ea x).length), f (x, i)) := by
  rcases hf with ⟨q, V, hVP, hVf⟩
  have _ : Finite (αΓ ⊕ Unit) := finite_fst_of_polyTime_prod hVP
  have _ : Finite αΓ := Finite.of_injective (Sum.inl : αΓ → αΓ ⊕ Unit) Sum.inl_injective
  let enc := encodeProdList ea (id : List Bool → List Bool)
  have ht : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ t.eval (ea p.1).length) :=
    pfst.comp (computableInPolyTime_evalPoly_unary ea t)
  have hidx : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ firstTrueIdx p.2) :=
    psnd.comp pfirstTrueIdx
  have honeHot : ComputableInPolyTime enc encodeBool
      (fun p : α × List Bool ↦ isOneHot p.2 (t.eval (ea p.1).length)) :=
    (plt hidx ht).and
      (ht.forall_lt ((ple psnd (pfst.comp hidx)).or (pgetD (pfst.comp psnd) psnd).not))
  have hcomp : InExactSharpP enc (fun p : α × List Bool ↦ f (p.1, firstTrueIdx p.2)) :=
    InExactSharpP.comp (pfst.prodMk hidx) ⟨q, V, hVP, hVf⟩
  have hterm : InExactSharpP enc
      (fun p : α × List Bool ↦
        (if isOneHot p.2 (t.eval (ea p.1).length) then 1 else 0) * f (p.1, firstTrueIdx p.2)) :=
    (inSharpP_indicator honeHot).mul hcomp
  refine (hterm.sum_bits t).of_eq fun x ↦ ?_
  dsimp only; set T := t.eval (ea x).length
  let oneHot : Fin T → (Fin T → Bool) := fun k i ↦ decide (i = k)
  have hinj : Function.Injective oneHot := fun k₁ k₂ h ↦ by
    have hk := congrFun h k₁; simp only [oneHot, decide_true] at hk
    exact of_decide_eq_true hk.symm
  have hsupp : ∀ w : Fin T → Bool, w ∉ Finset.univ.image oneHot →
      (if isOneHot (List.ofFn w) T = true then 1 else 0) *
        f (x, firstTrueIdx (List.ofFn w)) = 0 := fun w hw ↦ by
    have hnot : ¬ isOneHot (List.ofFn w) T = true := by
      rw [isOneHot_ofFn_iff]; rintro ⟨k, rfl⟩
      exact hw (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
    simp [hnot]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun w _ hw ↦ hsupp w hw),
    Finset.sum_image (fun _ _ _ _ h ↦ hinj h), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hoh : isOneHot (List.ofFn (oneHot k)) T = true := (isOneHot_ofFn_iff _).mpr ⟨k, rfl⟩
  have hfi : firstTrueIdx (List.ofFn (oneHot k)) = k.val := by
    rw [list_ofFn_oneHot]; exact firstTrueIdx_replicate_false_cons_true k.val _
  simp [hoh, hfi]

/-- Closure of `InExactSharpP` under polynomial-range products
`∏ i ∈ Finset.range (t.eval (ea x).length), f (x, i)`. -/
theorem InExactSharpP.prod_range {ea : α → List αΓ} {f : α × ℕ → ℕ}
    (hf : InExactSharpP (encodeProdList ea unaryUnit) f) (t : Polynomial ℕ) :
    InExactSharpP ea (fun x ↦ ∏ i ∈ Finset.range (t.eval (ea x).length), f (x, i)) := by
  rcases inSharpP_iff_fin.mp hf with ⟨q, V, hVP, hVf⟩
  have _ : Finite (αΓ ⊕ Unit) := finite_fst_of_polyTime_prod hVP
  have _ : Finite αΓ := Finite.of_injective (Sum.inl : αΓ → αΓ ⊕ Unit) Sum.inl_injective
  let enc := encodeProdList ea (id : List Bool → List Bool)
  let encI := encodeProdList enc unaryUnit
  let qMax : Polynomial ℕ := q.comp (Polynomial.X + t)
  have ht : ComputableInPolyTime enc unaryUnit (fun p : α × List Bool ↦ t.eval (ea p.1).length) :=
    pfst.comp (computableInPolyTime_evalPoly_unary ea t)
  have hqM : ComputableInPolyTime enc unaryUnit
      (fun p : α × List Bool ↦ qMax.eval (ea p.1).length) :=
    pfst.comp (computableInPolyTime_evalPoly_unary ea qMax)
  have hqI : ComputableInPolyTime encI unaryUnit
      (fun q' : (α × List Bool) × ℕ ↦ q.eval ((ea q'.1.1).length + q'.2)) :=
    (padd ((pfst.comp pfst).comp (computableInPolyTime_length ea)) psnd).comp (pevalPoly_unary q)
  have hstart := pmul psnd (pfst.comp hqM)
  have hVchk :=
    (((pfst.comp pfst).prodMk psnd).prodMk (pslice (pfst.comp psnd) hstart hqI)).comp hVP
  have hpad := (pfst.comp hqM).forall_lt
    ((plt psnd (pfst.comp hqI)).or
      (pgetD ((pfst.comp pfst).comp psnd) (padd (pfst.comp hstart) psnd)).not)
  let V' : α × List Bool → Bool := fun p ↦
    (List.range (t.eval (ea p.1).length)).all fun i ↦
      V ((p.1, i), (p.2.drop (i * qMax.eval (ea p.1).length)).take
        (q.eval ((ea p.1).length + i))) &&
      (List.range (qMax.eval (ea p.1).length)).all fun j ↦
        decide (j < q.eval ((ea p.1).length + i)) ||
          !(p.2.getD (i * qMax.eval (ea p.1).length + j) false)
  refine inSharpP_iff_fin.mpr ⟨t * qMax, V', ht.forall_lt (hVchk.and hpad), fun x ↦ ?_⟩
  set T := t.eval (ea x).length; set Qm := qMax.eval (ea x).length
  rw [finset_card_ofFn_congr (show (t * qMax).eval (ea x).length = T * Qm by simp [T, Qm])
    (fun w ↦ V' (x, w))]
  have hQle : ∀ i : Fin T, q.eval ((ea x).length + i.val) ≤ Qm := fun i ↦ by
    simp only [Qm, qMax, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
    exact q.monotone_eval_nat (by omega)
  have hprod : ∏ i ∈ Finset.range T, f (x, i) =
      ∏ i : Fin T, (Finset.univ.filter fun u : Fin (q.eval ((ea x).length + i.val)) → Bool ↦
        V ((x, i.val), List.ofFn u) = true).card := by
    rw [Fin.prod_univ_eq_prod_range (fun i ↦
      (Finset.univ.filter fun u : Fin (q.eval ((ea x).length + i)) → Bool ↦
        V ((x, i), List.ofFn u) = true).card)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hVf (x, i)]
    exact finset_card_ofFn_congr (by rw [length_encodeProdList, length_unaryUnit])
      (fun u ↦ V ((x, i), u))
  rw [hprod, ← Fintype.card_piFinset]
  exact card_piFinset_eq_block_packed T Qm (fun i ↦ q.eval ((ea x).length + i)) hQle
    (fun i u ↦ V ((x, i), u))

end SharpPClosure

/-! ### Section 5: Relationships with `InNP`, `InCoNP`, `InExactGapP`, `InCeqP`, and `InPP` -/

section Relations

variable {α αΓ : Type}

/-- Every `InExactSharpP` function embeds into `InExactGapP` via `(f x : ℤ)`. -/
theorem InExactSharpP.inGapP [Finite αΓ] {ea : α → List αΓ} {f : α → ℕ}
    (hf : InExactSharpP ea f) : InExactGapP ea (fun x ↦ (f x : ℤ)) :=
  ⟨f, fun _ ↦ 0, hf, InExactSharpP.const ea 0, fun _ ↦ by simp⟩

/-- Characterization of `InNP` via positivity of a `#P` counting function:
`InNP ea L ↔ ∃ f, InExactSharpP ea f ∧ ∀ x, x ∈ L ↔ 0 < f x`. -/
theorem inNP_iff_exists_inSharpP_pos {ea : α → List αΓ} {L : Set α} :
    InNP ea L ↔ ∃ f : α → ℕ, InExactSharpP ea f ∧ ∀ x, x ∈ L ↔ 0 < f x := by
  constructor
  · intro hL; rcases inNP_iff.mp hL with ⟨q, V, hVP, hVL⟩
    refine ⟨fun x ↦ Nat.card {w : List Bool // w.length ≤ q.eval (ea x).length ∧ V (x, w) = true},
      inSharpP_iff_le.mpr ⟨q, V, hVP, fun _ ↦ rfl⟩, fun x ↦ ?_⟩
    rw [hVL x, Nat.card_pos_iff]
    exact ⟨fun ⟨w, hw, hV⟩ ↦ ⟨⟨⟨w, hw, hV⟩⟩, finite_list_bool_le _ _⟩,
      fun ⟨⟨⟨w, hw, hV⟩⟩, _⟩ ↦ ⟨w, hw, hV⟩⟩
  · rintro ⟨f, hf, hL⟩
    rcases inSharpP_iff_le.mp hf with ⟨q, V, hVP, hVf⟩
    refine inNP_iff.mpr ⟨q, V, hVP, fun x ↦ ?_⟩
    rw [hL x, hVf x, Nat.card_pos_iff]
    exact ⟨fun ⟨⟨⟨w, hw, hV⟩⟩, _⟩ ↦ ⟨w, hw, hV⟩,
      fun ⟨w, hw, hV⟩ ↦ ⟨⟨⟨w, hw, hV⟩⟩, finite_list_bool_le _ _⟩⟩

/-- Characterization of `InCoNP` via vanishing of a `#P` counting function:
`InCoNP ea L ↔ ∃ f, InExactSharpP ea f ∧ ∀ x, x ∈ L ↔ f x = 0`. -/
theorem inCoNP_iff_exists_inSharpP_zero {ea : α → List αΓ} {L : Set α} :
    InCoNP ea L ↔ ∃ f : α → ℕ, InExactSharpP ea f ∧ ∀ x, x ∈ L ↔ f x = 0 := by
  rw [inCoNP_iff_compl_inNP, inNP_iff_exists_inSharpP_pos]
  refine ⟨fun ⟨f, hf, h⟩ ↦ ⟨f, hf, fun x ↦ ?_⟩, fun ⟨f, hf, h⟩ ↦ ⟨f, hf, fun x ↦ ?_⟩⟩
  · have hx := not_congr (h x)
    simp only [Set.mem_compl_iff, not_not, Nat.not_lt, Nat.le_zero] at hx; exact hx
  · simpa only [Set.mem_compl_iff, Nat.pos_iff_ne_zero] using not_congr (h x)

/-- Every language in `InCoNP` belongs to `InCeqP`
($\mathrm{coNP} \subseteq \mathrm{C}_{=}\mathrm{P}$). -/
theorem InCoNP.inCeqP [Finite αΓ] {ea : α → List αΓ} {L : Set α} (hL : InCoNP ea L) :
    InCeqP ea L := by
  rcases inCoNP_iff_exists_inSharpP_zero.mp hL with ⟨f, hf, hLf⟩
  exact ⟨fun x ↦ (f x : ℤ), hf.inGapP, fun x ↦ by simp [hLf x]⟩

end Relations

/-! ### Section 6: Closure Properties of `InExactGapP`, `InCeqP`, and `InPP` -/

section GapPClosure

variable {α β αΓ βΓ : Type}

/-- Pointwise extensionality for `InExactGapP`. -/
theorem InExactGapP.of_eq {ea : α → List αΓ} {g₁ g₂ : α → ℤ}
    (hg : InExactGapP ea g₁) (heq : ∀ x, g₁ x = g₂ x) : InExactGapP ea g₂ := by
  rcases hg with ⟨f₁, f₂, hf₁, hf₂, h⟩
  exact ⟨f₁, f₂, hf₁, hf₂, fun x ↦ (heq x).symm.trans (h x)⟩

/-- Every constant integer function `fun _ ↦ c` belongs to `InExactGapP ea` over any finite
alphabet. -/
theorem InExactGapP.const [Finite αΓ] (ea : α → List αΓ) (c : ℤ) : InExactGapP ea (fun _ ↦ c) := by
  cases c with
  | ofNat n =>
    exact ⟨fun _ ↦ n, fun _ ↦ 0, InExactSharpP.const ea n, InExactSharpP.const ea 0,
      fun _ ↦ by simp⟩
  | negSucc n =>
    exact ⟨fun _ ↦ 0, fun _ ↦ n + 1, InExactSharpP.const ea 0, InExactSharpP.const ea (n + 1),
      fun _ ↦ by simp [Int.negSucc_eq]⟩

/-- Closure of `InExactGapP` under negation `-g`. -/
theorem InExactGapP.neg {ea : α → List αΓ} {g : α → ℤ} (hg : InExactGapP ea g) :
    InExactGapP ea (fun x ↦ -g x) := by
  rcases hg with ⟨f₁, f₂, hf₁, hf₂, h⟩
  exact ⟨f₂, f₁, hf₂, hf₁, fun x ↦ by dsimp only; rw [h x]; ring⟩

/-- Closure of `InExactGapP` under pointwise addition `g₁ + g₂`. -/
theorem InExactGapP.add {ea : α → List αΓ} {g₁ g₂ : α → ℤ}
    (h₁ : InExactGapP ea g₁) (h₂ : InExactGapP ea g₂) : InExactGapP ea (fun x ↦ g₁ x + g₂ x) := by
  rcases h₁ with ⟨a₁, b₁, ha₁, hb₁, hg₁⟩; rcases h₂ with ⟨a₂, b₂, ha₂, hb₂, hg₂⟩
  exact ⟨fun x ↦ a₁ x + a₂ x, fun x ↦ b₁ x + b₂ x, ha₁.add ha₂, hb₁.add hb₂, fun x ↦ by
    dsimp only; rw [hg₁ x, hg₂ x]; push_cast; ring⟩

/-- Closure of `InExactGapP` under pointwise subtraction `g₁ - g₂`. -/
theorem InExactGapP.sub {ea : α → List αΓ} {g₁ g₂ : α → ℤ}
    (h₁ : InExactGapP ea g₁) (h₂ : InExactGapP ea g₂) : InExactGapP ea (fun x ↦ g₁ x - g₂ x) :=
  (h₁.add h₂.neg).of_eq fun _ ↦ by ring

/-- Closure of `InExactGapP` under pointwise multiplication `g₁ * g₂`. -/
theorem InExactGapP.mul {ea : α → List αΓ} {g₁ g₂ : α → ℤ}
    (h₁ : InExactGapP ea g₁) (h₂ : InExactGapP ea g₂) : InExactGapP ea (fun x ↦ g₁ x * g₂ x) := by
  rcases h₁ with ⟨a₁, b₁, ha₁, hb₁, hg₁⟩; rcases h₂ with ⟨a₂, b₂, ha₂, hb₂, hg₂⟩
  exact ⟨fun x ↦ a₁ x * a₂ x + b₁ x * b₂ x, fun x ↦ a₁ x * b₂ x + b₁ x * a₂ x,
    (ha₁.mul ha₂).add (hb₁.mul hb₂), (ha₁.mul hb₂).add (hb₁.mul ha₂), fun x ↦ by
      dsimp only; rw [hg₁ x, hg₂ x]; push_cast; ring⟩

/-- Closure of `InExactGapP` under squaring `g ^ 2`. -/
theorem InExactGapP.sq {ea : α → List αΓ} {g : α → ℤ} (hg : InExactGapP ea g) :
    InExactGapP ea (fun x ↦ (g x) ^ 2) := (hg.mul hg).of_eq fun _ ↦ by ring

/-- Closure of `InExactGapP` under precomposition with a polynomial-time computable function. -/
theorem InExactGapP.comp {ea : α → List αΓ} {eb : β → List βΓ} {h : α → β} {g : β → ℤ}
    (hh : ComputableInPolyTime ea eb h) (hg : InExactGapP eb g) : InExactGapP ea (g ∘ h) := by
  rcases hg with ⟨f₁, f₂, hf₁, hf₂, heq⟩
  exact ⟨f₁ ∘ h, f₂ ∘ h, hf₁.comp hh, hf₂.comp hh, fun x ↦ heq (h x)⟩

/-- Closure of `InExactGapP` under exponential sums over bit-strings of polynomial length
`m.eval (ea x).length`. -/
theorem InExactGapP.sum_bits {ea : α → List αΓ} {g : α × List Bool → ℤ}
    (hg : InExactGapP (encodeProdList ea id) g) (m : Polynomial ℕ) :
    InExactGapP ea (fun x ↦ ∑ w : Fin (m.eval (ea x).length) → Bool, g (x, List.ofFn w)) := by
  rcases hg with ⟨f₁, f₂, hf₁, hf₂, heq⟩
  refine ⟨fun x ↦ ∑ w : Fin (m.eval (ea x).length) → Bool, f₁ (x, List.ofFn w),
    fun x ↦ ∑ w : Fin (m.eval (ea x).length) → Bool, f₂ (x, List.ofFn w),
    hf₁.sum_bits m, hf₂.sum_bits m, fun x ↦ ?_⟩
  simp_rw [heq, Finset.sum_sub_distrib, Nat.cast_sum]

/-- Closure of `InExactGapP` under polynomial-range sums
`∑ i ∈ Finset.range (t.eval (ea x).length), g (x, i)`. -/
theorem InExactGapP.sum_range {ea : α → List αΓ} {g : α × ℕ → ℤ}
    (hg : InExactGapP (encodeProdList ea unaryUnit) g) (t : Polynomial ℕ) :
    InExactGapP ea (fun x ↦ ∑ i ∈ Finset.range (t.eval (ea x).length), g (x, i)) := by
  rcases hg with ⟨f₁, f₂, hf₁, hf₂, heq⟩
  refine ⟨fun x ↦ ∑ i ∈ Finset.range (t.eval (ea x).length), f₁ (x, i),
    fun x ↦ ∑ i ∈ Finset.range (t.eval (ea x).length), f₂ (x, i),
    hf₁.sum_range t, hf₂.sum_range t, fun x ↦ ?_⟩
  simp_rw [heq, Finset.sum_sub_distrib, Nat.cast_sum]

/-- Closure of `InExactGapP` under polynomial-range products
`∏ i ∈ Finset.range (t.eval (ea x).length), g (x, i)`: guesses a sign bit-vector
`s : Fin (t(|x|)) → Bool` via `InExactSharpP.sum_bits` and multiplies the corresponding `f₁` / `f₂`
witness blocks via `InExactSharpP.prod_range`, splitting by the parity of `s`. -/
theorem InExactGapP.prod_range {ea : α → List αΓ} {g : α × ℕ → ℤ}
    (hg : InExactGapP (encodeProdList ea unaryUnit) g) (t : Polynomial ℕ) :
    InExactGapP ea (fun x ↦ ∏ i ∈ Finset.range (t.eval (ea x).length), g (x, i)) := by
  rcases hg with ⟨f₁, f₂, hf₁, hf₂, hgeq⟩
  rcases hf₁ with ⟨q₁, V₁, hV₁P, hV₁f⟩
  have _ : Finite (αΓ ⊕ Unit) := finite_fst_of_polyTime_prod hV₁P
  have _ : Finite αΓ := Finite.of_injective (Sum.inl : αΓ → αΓ ⊕ Unit) Sum.inl_injective
  let encPair := encodeProdList ea (id : List Bool → List Bool)
  let encPI := encodeProdList encPair unaryUnit
  have hproj : ComputableInPolyTime encPI (encodeProdList ea unaryUnit)
      (fun p : (α × List Bool) × ℕ ↦ (p.1.1, p.2)) :=
    (pfst.comp pfst).prodMk psnd
  have hbit : ComputableInPolyTime encPI encodeBool
      (fun p : (α × List Bool) × ℕ ↦ p.1.2.getD p.2 false) :=
    pgetD (pfst.comp psnd) psnd
  let Fsel : (α × List Bool) × ℕ → ℕ :=
    fun p ↦ if p.1.2.getD p.2 false then f₂ (p.1.1, p.2) else f₁ (p.1.1, p.2)
  have hFsel : InExactSharpP encPI Fsel :=
    (((inSharpP_indicator hbit).mul (hf₂.comp hproj)).add
      ((inSharpP_indicator hbit.not).mul (InExactSharpP.comp hproj ⟨q₁, V₁, hV₁P, hV₁f⟩))).of_eq
      fun p ↦ by dsimp only [Fsel, Function.comp_apply]; cases h : p.1.2.getD p.2 false <;> simp
  have hprod_sel : InExactSharpP encPair
      (fun p ↦ ∏ i ∈ Finset.range (t.eval (ea p.1).length), Fsel (p, i)) := by
    have hlt_t : ComputableInPolyTime encPI encodeBool
        (fun p : (α × List Bool) × ℕ ↦ decide (p.2 < t.eval (ea p.1.1).length)) :=
      plt psnd ((pfst.comp pfst).comp (computableInPolyTime_evalPoly_unary ea t))
    have hmasked : InExactSharpP encPI
        (fun p ↦ if p.2 < t.eval (ea p.1.1).length then Fsel p else 1) :=
      (((inSharpP_indicator hlt_t).mul hFsel).add (inSharpP_indicator hlt_t.not)).of_eq fun p ↦ by
        by_cases h : p.2 < t.eval (ea p.1.1).length <;> simp [h]
    refine (hmasked.prod_range t).of_eq fun ⟨x, w⟩ ↦ ?_
    have hle : t.eval (ea x).length ≤ t.eval (encPair (x, w)).length :=
      t.monotone_eval_nat (by simp [encPair])
    rw [← Finset.prod_subset (Finset.range_mono hle) fun i _ hi ↦ by
      simp only [Finset.mem_range] at hi; simp [hi]]
    exact Finset.prod_congr rfl fun i hi ↦ by simp [Finset.mem_range.mp hi]
  have hparP : ComputableInPolyTime encPair encodeBool
      (fun p : α × List Bool ↦ parityPrefix p.2 (t.eval (ea p.1).length)) :=
    (psnd.prodMk (pfst.comp (computableInPolyTime_evalPoly_unary ea t))).comp pparityPrefix
  have heven_inner := (inSharpP_indicator hparP.not).mul hprod_sel
  have hodd_inner := (inSharpP_indicator hparP).mul hprod_sel
  refine ⟨_, _, heven_inner.sum_bits t, hodd_inner.sum_bits t, fun x ↦ ?_⟩
  dsimp only
  set T := t.eval (ea x).length
  have hprod_fin : ∏ i ∈ Finset.range T, g (x, i) =
      ∏ i : Fin T, ((f₁ (x, i.val) : ℤ) - (f₂ (x, i.val) : ℤ)) := by
    rw [← Fin.prod_univ_eq_prod_range (fun i ↦ g (x, i))]
    exact Finset.prod_congr rfl fun i _ ↦ hgeq (x, i.val)
  have hFsel_ofFn : ∀ (s : Fin T → Bool),
      ∏ i ∈ Finset.range T, Fsel ((x, List.ofFn s), i) =
        ∏ i : Fin T, if s i then f₂ (x, i.val) else f₁ (x, i.val) := fun s ↦ by
    rw [← Fin.prod_univ_eq_prod_range (fun i ↦ Fsel ((x, List.ofFn s), i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hget : (List.ofFn s).getD i.val false = s i := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [i.isLt])]; simp
    dsimp only [Fsel]; rw [hget]
  rw [hprod_fin, prod_sub_fin_eq_sum_bool]
  simp_rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [show parityPrefix (List.ofFn s) T =
      decide ((Finset.univ.filter fun i : Fin T ↦ s i = true).card % 2 = 1) from by
        rw [parityPrefix, filter_count_ofFn_parity], hFsel_ofFn s]
  set cnt := (Finset.univ.filter fun i : Fin T ↦ s i = true).card
  have hcast : ((∏ i : Fin T, if s i then f₂ (x, i.val) else f₁ (x, i.val) : ℕ) : ℤ) =
      ∏ i : Fin T, if s i then (f₂ (x, i.val) : ℤ) else (f₁ (x, i.val) : ℤ) := by
    rw [Nat.cast_prod]; exact Finset.prod_congr rfl fun i _ ↦ by cases s i <;> rfl
  rcases Nat.mod_two_eq_zero_or_one cnt with h0 | h1
  · have hp : (-1 : ℤ) ^ cnt = 1 := Even.neg_one_pow (Nat.even_iff.mpr h0)
    simp [h0, hp, hcast]
  · have hp : (-1 : ℤ) ^ cnt = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr h1)
    simp [h1, hp, hcast]

/-- Strict-positivity characterization of `InPP`:
`InPP ea L ↔ ∃ g, InExactGapP ea g ∧ ∀ x, x ∈ L ↔ 0 < g x`. -/
theorem inPP_iff_exists_inGapP_pos [Finite αΓ] {ea : α → List αΓ} {L : Set α} :
    InPP ea L ↔ ∃ g : α → ℤ, InExactGapP ea g ∧ ∀ x, x ∈ L ↔ 0 < g x := by
  constructor
  · rintro ⟨g, hg, hLg⟩
    refine ⟨fun x ↦ 2 * g x + 1,
      ((InExactGapP.const ea 2).mul hg).add (InExactGapP.const ea 1), fun x ↦ ?_⟩
    dsimp only; rw [hLg x]; omega
  · rintro ⟨g, hg, hLg⟩
    refine ⟨fun x ↦ g x - 1, hg.sub (InExactGapP.const ea 1), fun x ↦ ?_⟩
    dsimp only; rw [hLg x]; omega

/-- Downward closure of `InCeqP` under polynomial-time many-one reductions. -/
theorem InCeqP.of_manyOneReducible {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β}
    (hred : PolyTimeManyOneReducible ea eb L₁ L₂) (h₂ : InCeqP eb L₂) : InCeqP ea L₁ := by
  rcases polyTimeManyOneReducible_iff.mp hred with ⟨r, hrP, hrL⟩; rcases h₂ with ⟨g, hg, hLg⟩
  exact ⟨g ∘ r, hg.comp hrP, fun x ↦ (hrL x).trans (hLg (r x))⟩

/-- Downward closure of `InPP` under polynomial-time many-one reductions. -/
theorem InPP.of_manyOneReducible {ea : α → List αΓ} {eb : β → List βΓ}
    {L₁ : Set α} {L₂ : Set β}
    (hred : PolyTimeManyOneReducible ea eb L₁ L₂) (h₂ : InPP eb L₂) : InPP ea L₁ := by
  rcases polyTimeManyOneReducible_iff.mp hred with ⟨r, hrP, hrL⟩; rcases h₂ with ⟨g, hg, hLg⟩
  exact ⟨g ∘ r, hg.comp hrP, fun x ↦ (hrL x).trans (hLg (r x))⟩

/-- Closure of `InPP` under set complement. -/
theorem InPP.compl [Finite αΓ] {ea : α → List αΓ} {L : Set α} (hL : InPP ea L) :
    InPP ea Lᶜ := by
  rcases hL with ⟨g, hg, hLg⟩
  refine ⟨fun x ↦ -g x - 1, hg.neg.sub (InExactGapP.const ea 1), fun x ↦ ?_⟩
  simp only [Set.mem_compl_iff, hLg x]; omega

/-- Upward transfer of `IsCeqPComplete` along polynomial-time many-one reductions in `InCeqP`. -/
theorem IsCeqPComplete.of_manyOneReducible {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : IsCeqPComplete ea L₁) (h₂ : InCeqP ea L₂)
    (hred : PolyTimeManyOneReducible ea ea L₁ L₂) : IsCeqPComplete ea L₂ :=
  ⟨h₂, fun L' hL' ↦ (h₁.2 L' hL').trans hred⟩

/-- Upward transfer of `IsPPComplete` along polynomial-time many-one reductions in `InPP`. -/
theorem IsPPComplete.of_manyOneReducible {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : IsPPComplete ea L₁) (h₂ : InPP ea L₂)
    (hred : PolyTimeManyOneReducible ea ea L₁ L₂) : IsPPComplete ea L₂ :=
  ⟨h₂, fun L' hL' ↦ (h₁.2 L' hL').trans hred⟩

end GapPClosure

/-! ### Section 7: Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `#P` witness: the bit-string length function `w ↦ w.length` belongs to
`InExactSharpP id`. -/
theorem inSharpP_length_bool :
    InExactSharpP (id : List Bool → List Bool) (fun w : List Bool ↦ w.length) :=
  ((InExactSharpP.const (encodeProdList (id : List Bool → List Bool) unaryUnit) 1).sum_range
    Polynomial.X).of_eq fun w ↦ by simp

/-- Positive and negative witness for `InExactSharpP id`: `w ↦ w.length` lies in
`InExactSharpP id` and takes both zero (`[]`) and positive (`[true]`) values. -/
theorem exists_inSharpP_witness :
    ∃ f : List Bool → ℕ, InExactSharpP (id : List Bool → List Bool) f ∧ f [] = 0 ∧ 0 < f [true] :=
  ⟨fun w ↦ w.length, inSharpP_length_bool, rfl, Nat.zero_lt_one⟩

/-- Positive and negative witness for `InExactGapP id`: `w ↦ (w.length : ℤ) - 1` lies in
`InExactGapP id` and takes negative (`[]`), zero (`[true]`), and positive (`[true, false]`)
values. -/
theorem exists_inGapP_witness :
    ∃ g : List Bool → ℤ, InExactGapP (id : List Bool → List Bool) g ∧
      g [] < 0 ∧ g [true] = 0 ∧ 0 < g [true, false] :=
  ⟨fun w ↦ (w.length : ℤ) - 1,
    inSharpP_length_bool.inGapP.sub (InExactGapP.const (id : List Bool → List Bool) 1),
    by decide, by decide, by decide⟩

/-- Non-vacuity witness for `InCeqP id`: `{w : List Bool | w.length = 1}` belongs to `InCeqP id`
and contains `[true]` while omitting `[]`. -/
theorem exists_inCeqP_witness :
    ∃ L : Set (List Bool), InCeqP (id : List Bool → List Bool) L ∧ [true] ∈ L ∧ [] ∉ L :=
  ⟨{w : List Bool | w.length = 1},
    ⟨fun w ↦ (w.length : ℤ) - 1,
      inSharpP_length_bool.inGapP.sub (InExactGapP.const (id : List Bool → List Bool) 1),
      fun _ ↦ by simp [sub_eq_zero]⟩, rfl, by simp⟩

/-- Non-vacuity witness for `InPP id`: `{w : List Bool | 1 ≤ w.length}` belongs to `InPP id`
and contains `[true]` while omitting `[]`. -/
theorem exists_inPP_witness :
    ∃ L : Set (List Bool), InPP (id : List Bool → List Bool) L ∧ [true] ∈ L ∧ [] ∉ L :=
  ⟨{w : List Bool | 1 ≤ w.length},
    ⟨fun w ↦ (w.length : ℤ) - 1,
      inSharpP_length_bool.inGapP.sub (InExactGapP.const (id : List Bool → List Bool) 1),
      fun _ ↦ by simp⟩, by simp, by simp⟩

end Witnesses
end Computability
