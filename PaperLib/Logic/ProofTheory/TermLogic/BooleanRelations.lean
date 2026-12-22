module

public import PaperLib.Order.BooleanAlgebra.Atomic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.BooleanAlgebra

/-!
# Boolean Dyadic Relations and De Morgan's Eight Categorical Relations

This module develops the Boolean-algebraic semantics of dyadic term relations and De Morgan's
eight categorical relations (`CatI`, `CatE`, `CatO`, `CatA`, `CatOumlaut`, `CatAumlaut`,
`CatIumlaut`, `CatEumlaut`):

1. **Boolean dyadic relations (`PaperLib.BooleanAlgebra`)**: conjointness
   (`PaperLib.BooleanAlgebra.Conjoint`, `b ⊓ c ≠ ⊥`), exhaustiveness
   (`PaperLib.BooleanAlgebra.Exhaustive`, `b ⊔ c = ⊤`), and exclusion
   (`PaperLib.BooleanAlgebra.Exclusionary`, `b ⊔ c ≠ ⊤`), together with their symmetry laws,
   negation equivalences with `Disjoint`, and De Morgan duality laws under complementation.
2. **De Morgan's eight categorical relations (`PaperLib.TermLogic`)**: the four classical
   Aristotelian relations `PaperLib.TermLogic.CatI` (`b ⊓ c ≠ ⊥`), `PaperLib.TermLogic.CatE`
   (`b ⊓ c = ⊥`), `PaperLib.TermLogic.CatO` (`b ⊓ cᶜ ≠ ⊥`), and `PaperLib.TermLogic.CatA`
   (`b ⊓ cᶜ = ⊥`), together with their four inverted counterparts `PaperLib.TermLogic.CatOumlaut`
   (`bᶜ ⊓ c ≠ ⊥`), `PaperLib.TermLogic.CatAumlaut` (`bᶜ ⊓ c = ⊥`),
   `PaperLib.TermLogic.CatIumlaut` (`bᶜ ⊓ cᶜ ≠ ⊥`), and `PaperLib.TermLogic.CatEumlaut`
   (`bᶜ ⊓ cᶜ = ⊥`), equipped with non-conflicting `@[simp]` normal forms into standard order and
   lattice predicates.
3. **Minterm bridge, opposition, conversion, contraposition, and lattice characterizations**:
   exact equivalence of each of the eight categorical relations with vanishing or nonvanishing of
   the four elementary minterms `BooleanAlgebra.minterm ![b, c]`, contradictory pairs, converse
   laws, contraposition and obversion laws, complement-free lattice order characterizations,
   identity/complementarity/monovalent collapse laws, and `Set` specializations.

## Main declarations

- `PaperLib.BooleanAlgebra.Conjoint`, `PaperLib.BooleanAlgebra.Exhaustive`,
  `PaperLib.BooleanAlgebra.Exclusionary`: dyadic overlap, exhaustion, and non-exhaustion predicates
  on a Boolean algebra.
- `PaperLib.BooleanAlgebra.conjoint_comm`, `PaperLib.BooleanAlgebra.exhaustive_comm`,
  `PaperLib.BooleanAlgebra.exclusionary_comm`, `PaperLib.BooleanAlgebra.not_conjoint_iff_disjoint`,
  `PaperLib.BooleanAlgebra.conjoint_iff_exclusionary_compl`,
  `PaperLib.BooleanAlgebra.disjoint_iff_exhaustive_compl`,
  `PaperLib.BooleanAlgebra.exhaustive_iff_disjoint_compl`,
  `PaperLib.BooleanAlgebra.exclusionary_iff_conjoint_compl`: symmetry, negation, and De Morgan
  duality laws.
- `PaperLib.TermLogic.CatI`, `PaperLib.TermLogic.CatE`, `PaperLib.TermLogic.CatO`,
  `PaperLib.TermLogic.CatA`, `PaperLib.TermLogic.CatOumlaut`, `PaperLib.TermLogic.CatAumlaut`,
  `PaperLib.TermLogic.CatIumlaut`, `PaperLib.TermLogic.CatEumlaut`: De Morgan's eight dyadic
  categorical relations on a Boolean algebra.
- `PaperLib.TermLogic.catI_iff_conjoint`, `PaperLib.TermLogic.catE_iff_disjoint`,
  `PaperLib.TermLogic.catO_iff_not_le`, `PaperLib.TermLogic.catA_iff_le`,
  `PaperLib.TermLogic.catOumlaut_iff_not_le`, `PaperLib.TermLogic.catAumlaut_iff_le`,
  `PaperLib.TermLogic.catIumlaut_iff_exclusionary`, `PaperLib.TermLogic.catEumlaut_iff_exhaustive`:
  normal-form characterizations.
- `PaperLib.TermLogic.catI_iff_minterm`, `PaperLib.TermLogic.catE_iff_minterm`,
  `PaperLib.TermLogic.catO_iff_minterm`, `PaperLib.TermLogic.catA_iff_minterm`,
  `PaperLib.TermLogic.catOumlaut_iff_minterm`, `PaperLib.TermLogic.catAumlaut_iff_minterm`,
  `PaperLib.TermLogic.catIumlaut_iff_minterm`, `PaperLib.TermLogic.catEumlaut_iff_minterm`,
  `PaperLib.TermLogic.isIndepFamily_pair_iff`: minterm bridge to `BooleanAlgebra.minterm ![b, c]`
  and two-term Boolean independence.
- `PaperLib.TermLogic.catO_iff_not_catA`, `PaperLib.TermLogic.catI_iff_not_catE`,
  `PaperLib.TermLogic.catOumlaut_iff_not_catAumlaut`,
  `PaperLib.TermLogic.catIumlaut_iff_not_catEumlaut`, `PaperLib.TermLogic.catI_comm`,
  `PaperLib.TermLogic.catE_comm`, `PaperLib.TermLogic.catA_iff_catAumlaut`,
  `PaperLib.TermLogic.catO_iff_catOumlaut`, `PaperLib.TermLogic.catIumlaut_comm`,
  `PaperLib.TermLogic.catEumlaut_comm`, `PaperLib.TermLogic.catA_iff_compl`,
  `PaperLib.TermLogic.catE_iff_compl`: opposition, conversion, and contraposition laws.
- `PaperLib.TermLogic.catI_iff_bot_lt_inf`, `PaperLib.TermLogic.catO_iff_inf_lt_left`,
  `PaperLib.TermLogic.catO_iff_right_lt_sup`, `PaperLib.TermLogic.catIumlaut_iff_sup_lt_top`,
  `PaperLib.TermLogic.eq_iff_catA_and_catAumlaut`,
  `PaperLib.TermLogic.eq_compl_iff_catE_and_catEumlaut`,
  `PaperLib.TermLogic.eq_and_eq_compl_iff_top_eq_bot`: complement-free lattice characterizations and
  identity, complementarity, and monovalent collapse equivalences.
- `PaperLib.Set.conjoint_iff_inter_nonempty`, `PaperLib.Set.catI_iff`, `PaperLib.Set.catE_iff`,
  `PaperLib.Set.catO_iff`, `PaperLib.Set.catA_iff`: specializations to power-set Boolean algebras
  `Set α`.

## References

- G. Boole, *An Investigation of the Laws of Thought on Which Are Founded the Mathematical Theories
  of Logic and Probabilities*, 1854, DOI `10.5962/bhl.title.29413`.
- C. S. Peirce, *On the Algebra of Logic*, American Journal of Mathematics, 1880,
  DOI `10.2307/2369442`.
- D. D. Merrill, *Augustus De Morgan and the Logic of Relations*, Springer, 1990,
  DOI `10.1007/978-94-009-2047-7`.
* Antonielly Garcia Rodrigues and Eduardo Mario Dias (2023), Proofs of valid categorical
  syllogisms in one diagrammatic and two symbolic axiomatic systems, arXiv:2308.12973
  (CC-BY-4.0) — originating paper whose terminology ('conjointness', 'exhaustion'), variable
  convention (b, c), and compilation of De Morgan's eight categorical relations directly
  template this module.
-/

public section

namespace PaperLib

namespace BooleanAlgebra

/-! ### Dyadic conjointness, exhaustiveness, and exclusion in Boolean algebras -/

section DyadicRelations

variable {B : Type*} [BooleanAlgebra B]

/-- Two elements `b` and `c` of a Boolean algebra are *conjoint* if their meet is nonzero
(`b ⊓ c ≠ ⊥`). -/
@[expose] def Conjoint (b c : B) : Prop :=
  b ⊓ c ≠ ⊥

/-- Two elements `b` and `c` of a Boolean algebra are *exhaustive* if their join equals `⊤`
(`b ⊔ c = ⊤`). -/
@[expose] def Exhaustive (b c : B) : Prop :=
  b ⊔ c = ⊤

/-- Two elements `b` and `c` of a Boolean algebra are *exclusionary* if their join differs from
`⊤` (`b ⊔ c ≠ ⊤`). -/
@[expose] def Exclusionary (b c : B) : Prop :=
  b ⊔ c ≠ ⊤

/-- Definitional expansion of `PaperLib.BooleanAlgebra.Conjoint`. -/
lemma conjoint_def (b c : B) : Conjoint b c = (b ⊓ c ≠ ⊥) := rfl

/-- Definitional expansion of `PaperLib.BooleanAlgebra.Exhaustive`. -/
lemma exhaustive_def (b c : B) : Exhaustive b c = (b ⊔ c = ⊤) := rfl

/-- Definitional expansion of `PaperLib.BooleanAlgebra.Exclusionary`. -/
lemma exclusionary_def (b c : B) : Exclusionary b c = (b ⊔ c ≠ ⊤) := rfl

/-- Characterization of `PaperLib.BooleanAlgebra.Conjoint` in terms of `b ⊓ c ≠ ⊥`. -/
@[simp, grind =]
theorem conjoint_iff {b c : B} : Conjoint b c ↔ b ⊓ c ≠ ⊥ := Iff.rfl

/-- Characterization of `PaperLib.BooleanAlgebra.Exhaustive` in terms of `b ⊔ c = ⊤`. -/
@[simp, grind =]
theorem exhaustive_iff {b c : B} : Exhaustive b c ↔ b ⊔ c = ⊤ := Iff.rfl

/-- Characterization of `PaperLib.BooleanAlgebra.Exclusionary` in terms of `b ⊔ c ≠ ⊤`. -/
@[simp, grind =]
theorem exclusionary_iff {b c : B} : Exclusionary b c ↔ b ⊔ c ≠ ⊤ := Iff.rfl

/-- Symmetry of `PaperLib.BooleanAlgebra.Conjoint`: `Conjoint b c ↔ Conjoint c b`. -/
theorem conjoint_comm {b c : B} : Conjoint b c ↔ Conjoint c b := by
  simp only [conjoint_iff, inf_comm]

/-- Symmetry of `PaperLib.BooleanAlgebra.Exhaustive`: `Exhaustive b c ↔ Exhaustive c b`. -/
theorem exhaustive_comm {b c : B} : Exhaustive b c ↔ Exhaustive c b := by
  simp only [exhaustive_iff, sup_comm]

/-- Symmetry of `PaperLib.BooleanAlgebra.Exclusionary`:
`Exclusionary b c ↔ Exclusionary c b`. -/
theorem exclusionary_comm {b c : B} : Exclusionary b c ↔ Exclusionary c b := by
  simp only [exclusionary_iff, sup_comm]

/-- Negation of conjointness is disjointness: `¬ Conjoint b c ↔ Disjoint b c`. -/
theorem not_conjoint_iff_disjoint {b c : B} : ¬ Conjoint b c ↔ Disjoint b c :=
  not_ne_iff.trans disjoint_iff.symm

/-- Negation of disjointness is conjointness: `¬ Disjoint b c ↔ Conjoint b c`. -/
theorem not_disjoint_iff_conjoint {b c : B} : ¬ Disjoint b c ↔ Conjoint b c :=
  disjoint_iff.not

/-- Negation of exhaustiveness is exclusion: `¬ Exhaustive b c ↔ Exclusionary b c`. -/
theorem not_exhaustive_iff_exclusionary {b c : B} : ¬ Exhaustive b c ↔ Exclusionary b c :=
  Iff.rfl

/-- Negation of exclusion is exhaustiveness: `¬ Exclusionary b c ↔ Exhaustive b c`. -/
theorem not_exclusionary_iff_exhaustive {b c : B} : ¬ Exclusionary b c ↔ Exhaustive b c :=
  not_ne_iff

/-- De Morgan duality between conjointness and exclusion of complements:
`Conjoint b c ↔ Exclusionary bᶜ cᶜ`. -/
theorem conjoint_iff_exclusionary_compl {b c : B} : Conjoint b c ↔ Exclusionary bᶜ cᶜ := by
  simp only [conjoint_iff, exclusionary_iff, ← compl_inf, ne_eq, compl_eq_top]

/-- De Morgan duality between disjointness and exhaustiveness of complements:
`Disjoint b c ↔ Exhaustive bᶜ cᶜ`. -/
theorem disjoint_iff_exhaustive_compl {b c : B} : Disjoint b c ↔ Exhaustive bᶜ cᶜ := by
  rw [disjoint_iff, exhaustive_iff, ← compl_inf, compl_eq_top]

/-- De Morgan duality between exhaustiveness and disjointness of complements:
`Exhaustive b c ↔ Disjoint bᶜ cᶜ`. -/
theorem exhaustive_iff_disjoint_compl {b c : B} : Exhaustive b c ↔ Disjoint bᶜ cᶜ := by
  rw [exhaustive_iff, disjoint_iff, ← compl_sup, compl_eq_bot]

/-- De Morgan duality between exclusion and conjointness of complements:
`Exclusionary b c ↔ Conjoint bᶜ cᶜ`. -/
theorem exclusionary_iff_conjoint_compl {b c : B} : Exclusionary b c ↔ Conjoint bᶜ cᶜ := by
  simp only [exclusionary_iff, conjoint_iff, ← compl_sup, ne_eq, compl_eq_bot]

end DyadicRelations

end BooleanAlgebra

namespace TermLogic

/-! ### De Morgan's eight dyadic categorical relations -/

section CategoricalRelations

variable {B : Type*} [BooleanAlgebra B]

/-- Particular affirmative relation `I(b, c)`: `b` and `c` overlap (`b ⊓ c ≠ ⊥`). -/
@[expose] def CatI (b c : B) : Prop :=
  b ⊓ c ≠ ⊥

/-- Universal negative relation `E(b, c)`: `b` and `c` are disjoint (`b ⊓ c = ⊥`). -/
@[expose] def CatE (b c : B) : Prop :=
  b ⊓ c = ⊥

/-- Particular negative relation `O(b, c)`: some part of `b` lies outside `c` (`b ⊓ cᶜ ≠ ⊥`). -/
@[expose] def CatO (b c : B) : Prop :=
  b ⊓ cᶜ ≠ ⊥

/-- Universal affirmative relation `A(b, c)`: `b` is included in `c` (`b ⊓ cᶜ = ⊥`). -/
@[expose] def CatA (b c : B) : Prop :=
  b ⊓ cᶜ = ⊥

/-- Inverted particular negative relation `Ö(b, c)`: some part of `c` lies outside `b`
(`bᶜ ⊓ c ≠ ⊥`). -/
@[expose] def CatOumlaut (b c : B) : Prop :=
  bᶜ ⊓ c ≠ ⊥

/-- Inverted universal affirmative relation `Ä(b, c)`: every part of `c` lies in `b`
(`bᶜ ⊓ c = ⊥`). -/
@[expose] def CatAumlaut (b c : B) : Prop :=
  bᶜ ⊓ c = ⊥

/-- Inverted particular affirmative relation `Ï(b, c)`: complements overlap (`bᶜ ⊓ cᶜ ≠ ⊥`). -/
@[expose] def CatIumlaut (b c : B) : Prop :=
  bᶜ ⊓ cᶜ ≠ ⊥

/-- Inverted universal negative relation `Ë(b, c)`: complements are disjoint (`bᶜ ⊓ cᶜ = ⊥`). -/
@[expose] def CatEumlaut (b c : B) : Prop :=
  bᶜ ⊓ cᶜ = ⊥

/-- Definitional expansion of `PaperLib.TermLogic.CatI`. -/
lemma catI_def (b c : B) : CatI b c = (b ⊓ c ≠ ⊥) := rfl

/-- Definitional expansion of `PaperLib.TermLogic.CatE`. -/
lemma catE_def (b c : B) : CatE b c = (b ⊓ c = ⊥) := rfl

/-- Definitional expansion of `PaperLib.TermLogic.CatO`. -/
lemma catO_def (b c : B) : CatO b c = (b ⊓ cᶜ ≠ ⊥) := rfl

/-- Definitional expansion of `PaperLib.TermLogic.CatA`. -/
lemma catA_def (b c : B) : CatA b c = (b ⊓ cᶜ = ⊥) := rfl

/-- Definitional expansion of `PaperLib.TermLogic.CatOumlaut`. -/
lemma catOumlaut_def (b c : B) : CatOumlaut b c = (bᶜ ⊓ c ≠ ⊥) := rfl

/-- Definitional expansion of `PaperLib.TermLogic.CatAumlaut`. -/
lemma catAumlaut_def (b c : B) : CatAumlaut b c = (bᶜ ⊓ c = ⊥) := rfl

/-- Definitional expansion of `PaperLib.TermLogic.CatIumlaut`. -/
lemma catIumlaut_def (b c : B) : CatIumlaut b c = (bᶜ ⊓ cᶜ ≠ ⊥) := rfl

/-- Definitional expansion of `PaperLib.TermLogic.CatEumlaut`. -/
lemma catEumlaut_def (b c : B) : CatEumlaut b c = (bᶜ ⊓ cᶜ = ⊥) := rfl

/-! ### Normal-form characterizations -/

/-- Normal form for `PaperLib.TermLogic.CatI`:
`CatI b c ↔ PaperLib.BooleanAlgebra.Conjoint b c`. -/
@[simp, grind =]
theorem catI_iff_conjoint {b c : B} : CatI b c ↔ BooleanAlgebra.Conjoint b c := Iff.rfl

/-- Normal form for `PaperLib.TermLogic.CatE`: `CatE b c ↔ Disjoint b c`. -/
@[simp, grind =]
theorem catE_iff_disjoint {b c : B} : CatE b c ↔ Disjoint b c := disjoint_iff.symm

/-- Normal form for `PaperLib.TermLogic.CatA`: `CatA b c ↔ b ≤ c`. -/
@[simp, grind =]
theorem catA_iff_le {b c : B} : CatA b c ↔ b ≤ c :=
  disjoint_iff.symm.trans disjoint_compl_right_iff

/-- Normal form for `PaperLib.TermLogic.CatO`: `CatO b c ↔ ¬ b ≤ c`. -/
@[simp, grind =]
theorem catO_iff_not_le {b c : B} : CatO b c ↔ ¬ b ≤ c :=
  catA_iff_le.not

/-- Normal form for `PaperLib.TermLogic.CatAumlaut`: `CatAumlaut b c ↔ c ≤ b`. -/
@[simp, grind =]
theorem catAumlaut_iff_le {b c : B} : CatAumlaut b c ↔ c ≤ b :=
  disjoint_iff.symm.trans disjoint_compl_left_iff

/-- Normal form for `PaperLib.TermLogic.CatOumlaut`: `CatOumlaut b c ↔ ¬ c ≤ b`. -/
@[simp, grind =]
theorem catOumlaut_iff_not_le {b c : B} : CatOumlaut b c ↔ ¬ c ≤ b :=
  catAumlaut_iff_le.not

/-- Normal form for `PaperLib.TermLogic.CatEumlaut`:
`CatEumlaut b c ↔ PaperLib.BooleanAlgebra.Exhaustive b c`. -/
@[simp, grind =]
theorem catEumlaut_iff_exhaustive {b c : B} : CatEumlaut b c ↔ BooleanAlgebra.Exhaustive b c := by
  rw [catEumlaut_def, BooleanAlgebra.exhaustive_iff, ← compl_sup, compl_eq_bot]

/-- Normal form for `PaperLib.TermLogic.CatIumlaut`:
`CatIumlaut b c ↔ PaperLib.BooleanAlgebra.Exclusionary b c`. -/
@[simp, grind =]
theorem catIumlaut_iff_exclusionary {b c : B} :
    CatIumlaut b c ↔ BooleanAlgebra.Exclusionary b c :=
  catEumlaut_iff_exhaustive.not

/-! ### Minterm bridge to `BooleanAlgebra.minterm` -/

private lemma minterm_pair_eq (b c : B) (p q : Bool) :
    _root_.BooleanAlgebra.minterm ![b, c] ![p, q] =
      _root_.BooleanAlgebra.polarize b p ⊓ _root_.BooleanAlgebra.polarize c q := by
  simp [_root_.BooleanAlgebra.minterm_def, Fin.univ_succ]

/-- Minterm characterization of `PaperLib.TermLogic.CatI`:
`CatI b c ↔ BooleanAlgebra.minterm ![b, c] ![true, true] ≠ ⊥`. -/
theorem catI_iff_minterm {b c : B} :
    CatI b c ↔ _root_.BooleanAlgebra.minterm ![b, c] ![true, true] ≠ ⊥ := by
  rw [minterm_pair_eq, _root_.BooleanAlgebra.polarize_true, _root_.BooleanAlgebra.polarize_true,
    catI_def]

/-- Minterm characterization of `PaperLib.TermLogic.CatE`:
`CatE b c ↔ BooleanAlgebra.minterm ![b, c] ![true, true] = ⊥`. -/
theorem catE_iff_minterm {b c : B} :
    CatE b c ↔ _root_.BooleanAlgebra.minterm ![b, c] ![true, true] = ⊥ := by
  rw [minterm_pair_eq, _root_.BooleanAlgebra.polarize_true, _root_.BooleanAlgebra.polarize_true,
    catE_def]

/-- Minterm characterization of `PaperLib.TermLogic.CatO`:
`CatO b c ↔ BooleanAlgebra.minterm ![b, c] ![true, false] ≠ ⊥`. -/
theorem catO_iff_minterm {b c : B} :
    CatO b c ↔ _root_.BooleanAlgebra.minterm ![b, c] ![true, false] ≠ ⊥ := by
  rw [minterm_pair_eq, _root_.BooleanAlgebra.polarize_true, _root_.BooleanAlgebra.polarize_false,
    catO_def]

/-- Minterm characterization of `PaperLib.TermLogic.CatA`:
`CatA b c ↔ BooleanAlgebra.minterm ![b, c] ![true, false] = ⊥`. -/
theorem catA_iff_minterm {b c : B} :
    CatA b c ↔ _root_.BooleanAlgebra.minterm ![b, c] ![true, false] = ⊥ := by
  rw [minterm_pair_eq, _root_.BooleanAlgebra.polarize_true, _root_.BooleanAlgebra.polarize_false,
    catA_def]

/-- Minterm characterization of `PaperLib.TermLogic.CatOumlaut`:
`CatOumlaut b c ↔ BooleanAlgebra.minterm ![b, c] ![false, true] ≠ ⊥`. -/
theorem catOumlaut_iff_minterm {b c : B} :
    CatOumlaut b c ↔ _root_.BooleanAlgebra.minterm ![b, c] ![false, true] ≠ ⊥ := by
  rw [minterm_pair_eq, _root_.BooleanAlgebra.polarize_false, _root_.BooleanAlgebra.polarize_true,
    catOumlaut_def]

/-- Minterm characterization of `PaperLib.TermLogic.CatAumlaut`:
`CatAumlaut b c ↔ BooleanAlgebra.minterm ![b, c] ![false, true] = ⊥`. -/
theorem catAumlaut_iff_minterm {b c : B} :
    CatAumlaut b c ↔ _root_.BooleanAlgebra.minterm ![b, c] ![false, true] = ⊥ := by
  rw [minterm_pair_eq, _root_.BooleanAlgebra.polarize_false, _root_.BooleanAlgebra.polarize_true,
    catAumlaut_def]

/-- Minterm characterization of `PaperLib.TermLogic.CatIumlaut`:
`CatIumlaut b c ↔ BooleanAlgebra.minterm ![b, c] ![false, false] ≠ ⊥`. -/
theorem catIumlaut_iff_minterm {b c : B} :
    CatIumlaut b c ↔ _root_.BooleanAlgebra.minterm ![b, c] ![false, false] ≠ ⊥ := by
  rw [minterm_pair_eq, _root_.BooleanAlgebra.polarize_false, _root_.BooleanAlgebra.polarize_false,
    catIumlaut_def]

/-- Minterm characterization of `PaperLib.TermLogic.CatEumlaut`:
`CatEumlaut b c ↔ BooleanAlgebra.minterm ![b, c] ![false, false] = ⊥`. -/
theorem catEumlaut_iff_minterm {b c : B} :
    CatEumlaut b c ↔ _root_.BooleanAlgebra.minterm ![b, c] ![false, false] = ⊥ := by
  rw [minterm_pair_eq, _root_.BooleanAlgebra.polarize_false, _root_.BooleanAlgebra.polarize_false,
    catEumlaut_def]

/-- A pair `![b, c]` is Boolean-independent in the sense of `BooleanAlgebra.IsIndepFamily` if and
only if all four particular categorical relations `CatI b c`, `CatO b c`, `CatOumlaut b c`, and
`CatIumlaut b c` hold simultaneously. -/
theorem isIndepFamily_pair_iff {b c : B} :
    _root_.BooleanAlgebra.IsIndepFamily ![b, c] ↔
      CatI b c ∧ CatO b c ∧ CatOumlaut b c ∧ CatIumlaut b c := by
  rw [_root_.BooleanAlgebra.isIndepFamily_fin_iff, catI_iff_minterm, catO_iff_minterm,
    catOumlaut_iff_minterm, catIumlaut_iff_minterm]
  refine ⟨fun h ↦ ⟨h _, h _, h _, h _⟩, fun ⟨h1, h2, h3, h4⟩ σ ↦ ?_⟩
  have hσ : σ = ![σ 0, σ 1] := by
    ext i
    fin_cases i <;> rfl
  rw [hσ]
  cases σ 0 <;> cases σ 1
  · exact h4
  · exact h3
  · exact h2
  · exact h1

/-! ### Contradictory pairs, converse laws, and contraposition -/

/-- Contradictory opposition between `O` and `A`: `CatO b c ↔ ¬ CatA b c`. -/
theorem catO_iff_not_catA {b c : B} : CatO b c ↔ ¬ CatA b c := Iff.rfl

/-- Contradictory opposition between `I` and `E`: `CatI b c ↔ ¬ CatE b c`. -/
theorem catI_iff_not_catE {b c : B} : CatI b c ↔ ¬ CatE b c := Iff.rfl

/-- Contradictory opposition between `Ö` and `Ä`: `CatOumlaut b c ↔ ¬ CatAumlaut b c`. -/
theorem catOumlaut_iff_not_catAumlaut {b c : B} : CatOumlaut b c ↔ ¬ CatAumlaut b c := Iff.rfl

/-- Contradictory opposition between `Ï` and `Ë`: `CatIumlaut b c ↔ ¬ CatEumlaut b c`. -/
theorem catIumlaut_iff_not_catEumlaut {b c : B} : CatIumlaut b c ↔ ¬ CatEumlaut b c := Iff.rfl

/-- Simple conversion of `I`: `CatI b c ↔ CatI c b`. -/
theorem catI_comm {b c : B} : CatI b c ↔ CatI c b := by
  rw [catI_def, catI_def, inf_comm]

/-- Simple conversion of `E`: `CatE b c ↔ CatE c b`. -/
theorem catE_comm {b c : B} : CatE b c ↔ CatE c b := by
  rw [catE_def, catE_def, inf_comm]

/-- Umlaut conversion of `A`: `CatA b c ↔ CatAumlaut c b`. -/
theorem catA_iff_catAumlaut {b c : B} : CatA b c ↔ CatAumlaut c b := by
  rw [catA_def, catAumlaut_def, inf_comm]

/-- Umlaut conversion of `O`: `CatO b c ↔ CatOumlaut c b`. -/
theorem catO_iff_catOumlaut {b c : B} : CatO b c ↔ CatOumlaut c b := by
  rw [catO_def, catOumlaut_def, inf_comm]

/-- Simple conversion of `Ï`: `CatIumlaut b c ↔ CatIumlaut c b`. -/
theorem catIumlaut_comm {b c : B} : CatIumlaut b c ↔ CatIumlaut c b := by
  rw [catIumlaut_def, catIumlaut_def, inf_comm]

/-- Simple conversion of `Ë`: `CatEumlaut b c ↔ CatEumlaut c b`. -/
theorem catEumlaut_comm {b c : B} : CatEumlaut b c ↔ CatEumlaut c b := by
  rw [catEumlaut_def, catEumlaut_def, inf_comm]

/-- Contraposition of `A`: `CatA b c ↔ CatA cᶜ bᶜ`. -/
theorem catA_iff_compl {b c : B} : CatA b c ↔ CatA cᶜ bᶜ := by
  rw [catA_def, catA_def, compl_compl, inf_comm]

/-- De Morgan contraposition of `E`: `CatE b c ↔ CatEumlaut cᶜ bᶜ`. -/
theorem catE_iff_compl {b c : B} : CatE b c ↔ CatEumlaut cᶜ bᶜ := by
  rw [catE_def, catEumlaut_def, compl_compl, compl_compl, inf_comm]

/-- Obversion between `E` and `A`: `CatE b c ↔ CatA b cᶜ`. -/
theorem catE_iff_catA_compl {b c : B} : CatE b c ↔ CatA b cᶜ := by
  rw [catE_def, catA_def, compl_compl]

/-- Obversion between `I` and `O`: `CatI b c ↔ CatO b cᶜ`. -/
theorem catI_iff_catO_compl {b c : B} : CatI b c ↔ CatO b cᶜ := by
  rw [catI_def, catO_def, compl_compl]

/-! ### Complement-free lattice characterizations -/

/-- Complement-free lattice characterization of `I`: `CatI b c ↔ ⊥ < b ⊓ c`. -/
theorem catI_iff_bot_lt_inf {b c : B} : CatI b c ↔ ⊥ < b ⊓ c :=
  bot_lt_iff_ne_bot.symm

/-- Complement-free meet characterization of `O`: `CatO b c ↔ b ⊓ c < b`. -/
theorem catO_iff_inf_lt_left {b c : B} : CatO b c ↔ b ⊓ c < b :=
  catO_iff_not_le.trans inf_lt_left.symm

/-- Complement-free join characterization of `O`: `CatO b c ↔ c < b ⊔ c`. -/
theorem catO_iff_right_lt_sup {b c : B} : CatO b c ↔ c < b ⊔ c :=
  catO_iff_not_le.trans right_lt_sup.symm

/-- Complement-free lattice characterization of `Ï`: `CatIumlaut b c ↔ b ⊔ c < ⊤`. -/
theorem catIumlaut_iff_sup_lt_top {b c : B} : CatIumlaut b c ↔ b ⊔ c < ⊤ :=
  catIumlaut_iff_exclusionary.trans lt_top_iff_ne_top.symm

/-- Complement-free meet characterization of `A`: `CatA b c ↔ b ⊓ c = b`. -/
theorem catA_iff_inf_eq_left {b c : B} : CatA b c ↔ b ⊓ c = b :=
  catA_iff_le.trans inf_eq_left.symm

/-- Complement-free join characterization of `A`: `CatA b c ↔ b ⊔ c = c`. -/
theorem catA_iff_sup_eq_right {b c : B} : CatA b c ↔ b ⊔ c = c :=
  catA_iff_le.trans sup_eq_right.symm

/-- Complement-free meet characterization of `Ö`: `CatOumlaut b c ↔ b ⊓ c < c`. -/
theorem catOumlaut_iff_inf_lt_right {b c : B} : CatOumlaut b c ↔ b ⊓ c < c :=
  catOumlaut_iff_not_le.trans inf_lt_right.symm

/-- Complement-free join characterization of `Ö`: `CatOumlaut b c ↔ b < b ⊔ c`. -/
theorem catOumlaut_iff_left_lt_sup {b c : B} : CatOumlaut b c ↔ b < b ⊔ c :=
  catOumlaut_iff_not_le.trans left_lt_sup.symm

/-- Complement-free meet characterization of `Ä`: `CatAumlaut b c ↔ b ⊓ c = c`. -/
theorem catAumlaut_iff_inf_eq_right {b c : B} : CatAumlaut b c ↔ b ⊓ c = c :=
  catAumlaut_iff_le.trans inf_eq_right.symm

/-- Complement-free join characterization of `Ä`: `CatAumlaut b c ↔ b ⊔ c = b`. -/
theorem catAumlaut_iff_sup_eq_left {b c : B} : CatAumlaut b c ↔ b ⊔ c = b :=
  catAumlaut_iff_le.trans sup_eq_left.symm

/-! ### Identity, complementarity, and monovalent collapse -/

/-- Identity characterization via `A` and `Ä`: `b = c ↔ CatA b c ∧ CatAumlaut b c`. -/
theorem eq_iff_catA_and_catAumlaut {b c : B} : b = c ↔ CatA b c ∧ CatAumlaut b c := by
  simp [le_antisymm_iff]

/-- Complementarity characterization via `E` and `Ë`: `b = cᶜ ↔ CatE b c ∧ CatEumlaut b c`. -/
theorem eq_compl_iff_catE_and_catEumlaut {b c : B} : b = cᶜ ↔ CatE b c ∧ CatEumlaut b c := by
  rw [eq_compl_iff_isCompl, catE_iff_disjoint, catEumlaut_iff_exhaustive,
    BooleanAlgebra.exhaustive_iff]
  exact ⟨fun h ↦ ⟨h.disjoint, h.sup_eq_top⟩, fun ⟨hd, hs⟩ ↦ IsCompl.of_eq hd.eq_bot hs⟩

/-- Monovalent collapse: two elements `b` and `c` are simultaneously equal and complementary
(`b = c ∧ b = cᶜ`) if and only if the Boolean algebra degenerates (`(⊤ : B) = ⊥`). -/
theorem eq_and_eq_compl_iff_top_eq_bot {b c : B} : b = c ∧ b = cᶜ ↔ (⊤ : B) = ⊥ := by
  refine ⟨fun ⟨hbc, hbcc⟩ ↦ ?_, fun htop ↦ ?_⟩
  · have hbb : b = bᶜ := hbc ▸ hbcc
    calc
      (⊤ : B) = b ⊔ bᶜ := sup_compl_eq_top.symm
      _ = b ⊔ b := by rw [← hbb]
      _ = b := sup_idem b
      _ = b ⊓ b := (inf_idem b).symm
      _ = b ⊓ bᶜ := by rw [← hbb]
      _ = ⊥ := inf_compl_eq_bot
  · have hbot : ∀ x : B, x = ⊥ := fun x ↦ by rw [← inf_top_eq x, htop, inf_bot_eq]
    exact ⟨(hbot b).trans (hbot c).symm, (hbot b).trans (hbot cᶜ).symm⟩

/-- In any nontrivial Boolean algebra, no two elements can be simultaneously equal and
complementary. -/
theorem not_eq_and_eq_compl [Nontrivial B] (b c : B) : ¬ (b = c ∧ b = cᶜ) := by
  rw [eq_and_eq_compl_iff_top_eq_bot]
  exact top_ne_bot

end CategoricalRelations

end TermLogic

/-! ### Power-set specializations (`Set α`) -/

namespace Set

variable {α : Type*}

/-- In the power-set Boolean algebra `Set α`, `PaperLib.BooleanAlgebra.Conjoint s t` holds if and
only if `s ∩ t` is nonempty. -/
theorem conjoint_iff_inter_nonempty {s t : Set α} :
    BooleanAlgebra.Conjoint s t ↔ (s ∩ t).Nonempty :=
  _root_.Set.ne_empty_iff_nonempty

/-- In the power-set Boolean algebra `Set α`, `PaperLib.TermLogic.CatI s t` holds if and only if
`s ∩ t` is nonempty. -/
theorem catI_iff {s t : Set α} : TermLogic.CatI s t ↔ (s ∩ t).Nonempty :=
  _root_.Set.ne_empty_iff_nonempty

/-- In the power-set Boolean algebra `Set α`, `PaperLib.TermLogic.CatE s t` holds if and only if
`s ∩ t = ∅`. -/
theorem catE_iff {s t : Set α} : TermLogic.CatE s t ↔ s ∩ t = ∅ :=
  Iff.rfl

/-- In the power-set Boolean algebra `Set α`, `PaperLib.TermLogic.CatE s t` holds if and only if
`Disjoint s t`. -/
theorem catE_iff_disjoint {s t : Set α} : TermLogic.CatE s t ↔ Disjoint s t :=
  TermLogic.catE_iff_disjoint

/-- In the power-set Boolean algebra `Set α`, `PaperLib.TermLogic.CatO s t` holds if and only if
`¬ s ⊆ t`. -/
theorem catO_iff {s t : Set α} : TermLogic.CatO s t ↔ ¬ s ⊆ t :=
  TermLogic.catO_iff_not_le

/-- In the power-set Boolean algebra `Set α`, `PaperLib.TermLogic.CatO s t` holds if and only if
`s \ t` is nonempty. -/
theorem catO_iff_diff_nonempty {s t : Set α} : TermLogic.CatO s t ↔ (s \ t).Nonempty :=
  _root_.Set.ne_empty_iff_nonempty

/-- In the power-set Boolean algebra `Set α`, `PaperLib.TermLogic.CatA s t` holds if and only if
`s ⊆ t`. -/
theorem catA_iff {s t : Set α} : TermLogic.CatA s t ↔ s ⊆ t :=
  TermLogic.catA_iff_le

end Set

end PaperLib
