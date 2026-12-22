module

public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import PaperLib.Computability.Complexity.PvsNP

import PaperLib.Computability.Complexity.CookLevin.Reduction

/-!
# $\mathrm{coNP}$-Completeness and Conditional Intractability under $\neg\,\mathrm{PEqNP}$

This module develops $\mathrm{coNP}$-hardness (`Computability.IsCoNPHard`),
$\mathrm{coNP}$-completeness (`Computability.IsCoNPComplete`), complement dualities with
$\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness, general upward transfer lemmas from canonical
3-SAT (`Computability.threeSATLanguage`), conditional intractability and non-reducibility
consequences under the negated $\mathrm{P} = \mathrm{NP}$ conjecture
(`¬ PaperLib.Computability.Complexity.PEqNP`), and unconditional non-vacuity separations on `∅`
and `Set.univ`.

## Main declarations

- **$\mathrm{coNP}$-hardness and $\mathrm{coNP}$-completeness**:
  `Computability.IsCoNPHard`, `Computability.isCoNPHard_def`, `Computability.isCoNPHard_iff`,
  `Computability.IsCoNPComplete`, `Computability.isCoNPComplete_def`,
  `Computability.isCoNPComplete_iff`.
- **Complement dualities, upward transfer, and canonical co-3-SAT**:
  `Computability.isCoNPHard_iff_compl_isNPHard`,
  `Computability.isCoNPComplete_iff_compl_isNPComplete`,
  `Computability.IsCoNPHard.of_manyOneReducible`,
  `Computability.IsCoNPComplete.of_manyOneReducible`,
  `Computability.IsCoNPHard.of_compl_threeSAT_reducible`,
  `Computability.IsCoNPComplete.of_compl_threeSAT_reducible`,
  `Computability.IsCoNPComplete.inP_iff_eq`,
  `Computability.isCoNPComplete_compl_threeSATLanguage`.
- **$\mathrm{P} = \mathrm{NP}$ collapse duality and conditional consequences under `¬ PEqNP`**:
  `Computability.pEqNP_iff_inP_of_isCoNPComplete_bool`,
  `Computability.IsCoNPComplete.not_inP_of_not_pEqNP`,
  `Computability.not_inP_of_threeSAT_reducible`,
  `Computability.not_inP_of_compl_threeSAT_reducible`,
  `Computability.not_polyTimeManyOneReducible_of_compl_threeSAT_of_inP`.
- **Unconditional non-vacuity witnesses**:
  `Computability.not_isCoNPHard_empty_bool`, `Computability.not_isCoNPHard_univ_bool`,
  `Computability.not_isCoNPComplete_empty_bool`, `Computability.not_isCoNPComplete_univ_bool`.

## References

* Igor Gorbunov, Mikhail Rybakov, *Semantics for the minimal well-determined logic*,
  arXiv:2607.15664 (2026) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace Computability

open PaperLib.Computability.Complexity

/-! ### Section 1: $\mathrm{coNP}$-Hardness, $\mathrm{coNP}$-Completeness, and Dualities -/

/-- $\mathrm{coNP}$-hardness on an encoding `ea : α → List αΓ`: every `L' : Set α` in `InCoNP ea`
polynomial-time many-one reduces to `L`. -/
def IsCoNPHard {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ L' : Set α, InCoNP ea L' → PolyTimeManyOneReducible ea ea L' L

/-- Definitional unfolding of `Computability.IsCoNPHard`. -/
lemma isCoNPHard_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    IsCoNPHard ea L = (∀ L' : Set α, InCoNP ea L' → PolyTimeManyOneReducible ea ea L' L) := rfl

@[simp, grind =]
lemma isCoNPHard_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsCoNPHard ea L ↔ ∀ L' : Set α, InCoNP ea L' → PolyTimeManyOneReducible ea ea L' L := Iff.rfl

/-- $\mathrm{coNP}$-completeness on an encoding `ea : α → List αΓ`: membership in `InCoNP ea`
together with `IsCoNPHard ea`. -/
def IsCoNPComplete {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  InCoNP ea L ∧ IsCoNPHard ea L

/-- Definitional unfolding of `Computability.IsCoNPComplete`. -/
lemma isCoNPComplete_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    IsCoNPComplete ea L = (InCoNP ea L ∧ IsCoNPHard ea L) := rfl

@[simp, grind =]
lemma isCoNPComplete_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsCoNPComplete ea L ↔ InCoNP ea L ∧ IsCoNPHard ea L := Iff.rfl

private lemma polyTimeManyOneReducible_compl_iff {α β αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β} :
    PolyTimeManyOneReducible ea eb L₁ᶜ L₂ᶜ ↔ PolyTimeManyOneReducible ea eb L₁ L₂ := by
  simp only [polyTimeManyOneReducible_iff, Set.mem_compl_iff, not_iff_not]

/-- Complement duality between $\mathrm{coNP}$-hardness and $\mathrm{NP}$-hardness: `L` is
`IsCoNPHard ea` if and only if `Lᶜ` is `IsNPHard ea`. -/
theorem isCoNPHard_iff_compl_isNPHard {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsCoNPHard ea L ↔ IsNPHard ea Lᶜ := by
  rw [isCoNPHard_iff, isNPHard_iff]
  refine ⟨fun h L' hL' ↦ ?_, fun h L' hL' ↦ ?_⟩
  · have hCo : InCoNP ea L'ᶜ := by rwa [inCoNP_iff_compl_inNP, compl_compl]
    have hred := polyTimeManyOneReducible_compl_iff.mpr (h L'ᶜ hCo)
    rwa [compl_compl] at hred
  · exact polyTimeManyOneReducible_compl_iff.mp (h L'ᶜ (inCoNP_iff_compl_inNP.mp hL'))

/-- Complement duality between $\mathrm{coNP}$-completeness and $\mathrm{NP}$-completeness: `L` is
`IsCoNPComplete ea` if and only if `Lᶜ` is `IsNPComplete ea`. -/
theorem isCoNPComplete_iff_compl_isNPComplete {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsCoNPComplete ea L ↔ IsNPComplete ea Lᶜ := by
  rw [isCoNPComplete_iff, isNPComplete_iff, inCoNP_iff_compl_inNP, isCoNPHard_iff_compl_isNPHard]

/-- Same-encoding upward transfer of `IsCoNPHard` along a polynomial-time many-one reduction. -/
theorem IsCoNPHard.of_manyOneReducible {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : Set α}
    (hHard : IsCoNPHard ea L₁) (hRed : PolyTimeManyOneReducible ea ea L₁ L₂) :
    IsCoNPHard ea L₂ :=
  fun L' hL' ↦ (hHard L' hL').trans hRed

/-- Same-encoding upward transfer of `IsCoNPComplete` along a polynomial-time many-one reduction
inside `InCoNP`. -/
theorem IsCoNPComplete.of_manyOneReducible {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : IsCoNPComplete ea L₁) (h₂ : InCoNP ea L₂)
    (hRed : PolyTimeManyOneReducible ea ea L₁ L₂) : IsCoNPComplete ea L₂ :=
  ⟨h₂, h₁.2.of_manyOneReducible hRed⟩

/-- General $\mathrm{coNP}$-hardness transfer from `threeSATLanguage` to any finite-alphabet
encoding `eb : β → List βΓ` via a polynomial-time reduction `threeSATLanguage ≤_m^p Lᶜ`. -/
theorem IsCoNPHard.of_compl_threeSAT_reducible {β βΓ : Type} [Finite βΓ]
    {eb : β → List βΓ} {L : Set β}
    (hred : PolyTimeManyOneReducible encodeThreeSAT eb threeSATLanguage Lᶜ) :
    IsCoNPHard eb L :=
  isCoNPHard_iff_compl_isNPHard.mpr (IsNPHard.of_threeSAT_reducible hred)

/-- General $\mathrm{coNP}$-completeness transfer from `threeSATLanguage` to any finite-alphabet
encoding `eb : β → List βΓ` via `InCoNP eb L` and `threeSATLanguage ≤_m^p Lᶜ`. -/
theorem IsCoNPComplete.of_compl_threeSAT_reducible {β βΓ : Type} [Finite βΓ]
    {eb : β → List βΓ} {L : Set β} (hCoNP : InCoNP eb L)
    (hred : PolyTimeManyOneReducible encodeThreeSAT eb threeSATLanguage Lᶜ) :
    IsCoNPComplete eb L :=
  ⟨hCoNP, IsCoNPHard.of_compl_threeSAT_reducible hred⟩

/-- Collapse criterion for $\mathrm{coNP}$-complete problems: an `IsCoNPComplete` set `L` belongs
to `InP ea` if and only if `InP ea` and `InNP ea` coincide on all subsets of `α`. -/
theorem IsCoNPComplete.inP_iff_eq {α αΓ : Type} {ea : α → List αΓ} {L : Set α}
    (hL : IsCoNPComplete ea L) :
    InP ea L ↔ {S : Set α | InP ea S} = {S : Set α | InNP ea S} := by
  have hNP : IsNPComplete ea Lᶜ := isCoNPComplete_iff_compl_isNPComplete.mp hL
  have hcompl : InP ea L ↔ InP ea Lᶜ := ⟨InP.compl, fun h ↦ compl_compl L ▸ h.compl⟩
  exact hcompl.trans hNP.inP_iff_eq

/-- Unconditional $\mathrm{coNP}$-completeness of canonical 3-UNSAT (`threeSATLanguageᶜ`) under
`encodeThreeSAT`. -/
theorem isCoNPComplete_compl_threeSATLanguage :
    IsCoNPComplete encodeThreeSAT threeSATLanguageᶜ := by
  rw [isCoNPComplete_iff_compl_isNPComplete, compl_compl]
  exact isNPComplete_threeSATLanguage

/-! ### Section 2: Conditional Intractability and Non-Reducibility under `¬ PEqNP` -/

/-- For any $\mathrm{coNP}$-complete binary language `L : Set (List Bool)` under `id`, `PEqNP` holds
if and only if `L` belongs to `InP id`. -/
theorem pEqNP_iff_inP_of_isCoNPComplete_bool {L : Set (List Bool)}
    (hCoNPC : IsCoNPComplete (id : List Bool → List Bool) L) :
    PEqNP ↔ InP (id : List Bool → List Bool) L := by
  have hNPC : IsNPComplete (id : List Bool → List Bool) Lᶜ :=
    isCoNPComplete_iff_compl_isNPComplete.mp hCoNPC
  exact (pEqNP_iff_inP_of_isNPComplete_bool hNPC).trans
    ⟨fun h ↦ compl_compl L ▸ h.compl, InP.compl⟩

/-- Under `¬ PEqNP`, no $\mathrm{coNP}$-complete binary language `L : Set (List Bool)` under `id`
belongs to `InP id`. -/
theorem IsCoNPComplete.not_inP_of_not_pEqNP {L : Set (List Bool)}
    (hCoNPC : IsCoNPComplete (id : List Bool → List Bool) L) (h : ¬ PEqNP) :
    ¬ InP (id : List Bool → List Bool) L :=
  fun hP ↦ h ((pEqNP_iff_inP_of_isCoNPComplete_bool hCoNPC).mpr hP)

/-- Under `¬ PEqNP`, no language `L : Set β` to which `threeSATLanguage` polynomial-time many-one
reduces can belong to `InP eb`. -/
theorem not_inP_of_threeSAT_reducible {β βΓ : Type}
    {eb : β → List βΓ} {L : Set β} (h : ¬ PEqNP)
    (hred : PolyTimeManyOneReducible encodeThreeSAT eb threeSATLanguage L) :
    ¬ InP eb L := fun hP ↦
  h (pEqNP_iff_inP_threeSATLanguage.mpr (InP.of_manyOneReducible hred hP))

/-- Under `¬ PEqNP`, no language `L : Set β` whose complement `Lᶜ` receives a polynomial-time
many-one reduction from `threeSATLanguage` can belong to `InP eb`. -/
theorem not_inP_of_compl_threeSAT_reducible {β βΓ : Type}
    {eb : β → List βΓ} {L : Set β} (h : ¬ PEqNP)
    (hred : PolyTimeManyOneReducible encodeThreeSAT eb threeSATLanguage Lᶜ) :
    ¬ InP eb L := fun hP ↦
  not_inP_of_threeSAT_reducible h hred hP.compl

/-- Under `¬ PEqNP`, if `threeSATLanguage` polynomial-time many-one reduces to `Lᶜ` and `M` belongs
to `InP ec`, then `L` cannot polynomial-time many-one reduce to `M`. -/
theorem not_polyTimeManyOneReducible_of_compl_threeSAT_of_inP
    {β γ βΓ γΓ : Type} {eb : β → List βΓ} {ec : γ → List γΓ}
    {L : Set β} {M : Set γ} (h : ¬ PEqNP)
    (hred : PolyTimeManyOneReducible encodeThreeSAT eb threeSATLanguage Lᶜ)
    (hM : InP ec M) :
    ¬ PolyTimeManyOneReducible eb ec L M := fun hLM ↦
  not_inP_of_compl_threeSAT_reducible h hred (InP.of_manyOneReducible hLM hM)

/-! ### Section 3: Unconditional Non-Vacuity Separations on `∅` and `Set.univ` -/

/-- The empty language `∅ : Set (List Bool)` is not $\mathrm{coNP}$-hard under `id`. -/
theorem not_isCoNPHard_empty_bool :
    ¬ IsCoNPHard (id : List Bool → List Bool) (∅ : Set (List Bool)) := by
  intro hHard
  have huniv : InCoNP (id : List Bool → List Bool) (Set.univ : Set (List Bool)) :=
    (InP.univ (id : List Bool → List Bool)).inCoNP
  obtain ⟨f, _, hf⟩ := polyTimeManyOneReducible_iff.mp (hHard Set.univ huniv)
  exact ((hf []).mp (Set.mem_univ []))

/-- The universal language `Set.univ : Set (List Bool)` is not $\mathrm{coNP}$-hard under `id`. -/
theorem not_isCoNPHard_univ_bool :
    ¬ IsCoNPHard (id : List Bool → List Bool) (Set.univ : Set (List Bool)) := by
  intro hHard
  have hemp : InCoNP (id : List Bool → List Bool) (∅ : Set (List Bool)) :=
    (InP.empty (id : List Bool → List Bool)).inCoNP
  obtain ⟨f, _, hf⟩ := polyTimeManyOneReducible_iff.mp (hHard ∅ hemp)
  exact ((hf []).mpr (Set.mem_univ (f [])))

/-- The empty language `∅ : Set (List Bool)` is not $\mathrm{coNP}$-complete under `id`. -/
theorem not_isCoNPComplete_empty_bool :
    ¬ IsCoNPComplete (id : List Bool → List Bool) (∅ : Set (List Bool)) :=
  fun h ↦ not_isCoNPHard_empty_bool h.2

/-- The universal language `Set.univ : Set (List Bool)` is not $\mathrm{coNP}$-complete under
`id`. -/
theorem not_isCoNPComplete_univ_bool :
    ¬ IsCoNPComplete (id : List Bool → List Bool) (Set.univ : Set (List Bool)) :=
  fun h ↦ not_isCoNPHard_univ_bool h.2

end Computability
