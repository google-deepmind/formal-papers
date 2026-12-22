module

public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import PaperLib.Computability.Halting.Completeness
public import PaperLib.Computability.Complexity.PvsNP
public import Mathlib.Computability.RE

import PaperLib.Computability.Complexity.KarpReduction.Simulation
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# $\mathrm{P} = \mathrm{PSPACE}$ Collapse, $\mathrm{PSPACE}$-Hardness, and Halting Separations

Defines the universal $\mathrm{P} = \mathrm{PSPACE}$ collapse proposition
(`Computability.PEqPSPACE`), same-carrier and cross-carrier $\mathrm{PSPACE}$-hardness and
$\mathrm{PSPACE}$-completeness (`Computability.IsPSPACEHard`,
`Computability.IsPSPACEComplete`, `Computability.IsUniversalPSPACEHard`), polynomial-time
many-one transfer and retract lemmas, the Cook--Karp-style $\mathrm{P} = \mathrm{PSPACE}$ collapse
criterion (`Computability.IsPSPACEComplete.inP_iff_eq`), and concrete non-vacuity and diagonal
halting-set separation witnesses under standard Lean axioms.

## Main declarations

- **Universal $\mathrm{P} = \mathrm{PSPACE}$ collapse**: `Computability.PEqPSPACE`,
  `Computability.pEqPSPACE_def`, `Computability.pEqPSPACE_iff`, `Computability.InP.of_pEqPSPACE`,
  `Computability.PEqPSPACE.pEqNP`.
- **$\mathrm{PSPACE}$-hardness and $\mathrm{PSPACE}$-completeness**: `Computability.IsPSPACEHard`,
  `Computability.isPSPACEHard_def`, `Computability.isPSPACEHard_iff`,
  `Computability.IsPSPACEComplete`, `Computability.isPSPACEComplete_def`,
  `Computability.isPSPACEComplete_iff`, `Computability.IsUniversalPSPACEHard`,
  `Computability.isUniversalPSPACEHard_def`, `Computability.isUniversalPSPACEHard_iff`,
  `Computability.IsPSPACEHard.of_manyOneReducible`,
  `Computability.IsPSPACEHard.of_retract_manyOneReducible`,
  `Computability.IsPSPACEHard.of_subset_manyOneReducible`,
  `Computability.IsPSPACEComplete.inP_iff_eq`,
  `Computability.IsPSPACEComplete.of_manyOneReducible`,
  `Computability.IsUniversalPSPACEHard.isPSPACEHard`,
  `Computability.IsUniversalPSPACEHard.of_manyOneReducible`,
  `Computability.IsUniversalPSPACEHard.inP_iff_pEqPSPACE`,
  `Computability.IsUniversalPSPACEHard.not_inP_of_not_pEqPSPACE`.
- **Non-vacuity and halting-set separations**: `Computability.InPSPACE.computablePred_encodeNat`,
  `Computability.not_inPSPACE_diagonalHalting_encodeNat`,
  `Computability.not_isPSPACEComplete_diagonalHalting_encodeNat`,
  `Computability.PEqPSPACE.inP_even_encodeNat`,
  `Computability.PEqPSPACE.setOf_inP_eq_setOf_inPSPACE`,
  `Computability.PEqPSPACE.setOf_inP_encodeNat_eq`,
  `Computability.PEqPSPACE.isUniversalPSPACEHard_even_encodeNat`,
  `Computability.PEqPSPACE.isPSPACEComplete_even_encodeNat`,
  `Computability.exists_inPSPACE_nontrivial_and_not_isPSPACEComplete`.

## References

* Kuize Zhang, *A remark on diagnosability verification*, arXiv:2606.07701 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

open PaperLib.Computability.Complexity

/-! ### Section 1: Universal Complexity-Class Collapse `PEqPSPACE` -/

/-- Universal complexity-class collapse $\mathrm{P} = \mathrm{PSPACE}$: for every carrier `α`,
finite alphabet `αΓ`, encoding `ea : α → List αΓ`, and decision language `L : Set α`, membership
`InPSPACE ea L` implies `InP ea L`. -/
def PEqPSPACE : Prop :=
  ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α), InPSPACE ea L → InP ea L

/-- Definitional unfolding of `Computability.PEqPSPACE`. -/
lemma pEqPSPACE_def : PEqPSPACE =
    ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α), InPSPACE ea L → InP ea L := rfl

/-- Equivalence characterization of `Computability.PEqPSPACE`. -/
@[simp, grind =] lemma pEqPSPACE_iff : PEqPSPACE ↔
    ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L : Set α), InPSPACE ea L → InP ea L :=
  Iff.rfl

/-- Under `PEqPSPACE`, every language in `InPSPACE ea` over a finite alphabet belongs to
`InP ea`. -/
theorem InP.of_pEqPSPACE {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {L : Set α}
    (h : PEqPSPACE) (hPSPACE : InPSPACE ea L) : InP ea L := h ea L hPSPACE

/-- Universal $\mathrm{P} = \mathrm{PSPACE}$ collapse implies universal $\mathrm{P} = \mathrm{NP}$
collapse via $\mathrm{NP} \subseteq \mathrm{PSPACE}$. -/
theorem PEqPSPACE.pEqNP (h : PEqPSPACE) : PEqNP := by
  rw [pEqNP_iff]
  intro _ _ _ ea L hNP
  exact h ea L hNP.inPSPACE

/-! ### Section 2: $\mathrm{PSPACE}$-Hardness, $\mathrm{PSPACE}$-Completeness, and Transfer Laws -/

/-- Same-carrier $\mathrm{PSPACE}$-hardness on an encoding `ea : α → List αΓ`: every `L' : Set α`
in `InPSPACE ea` polynomial-time many-one reduces to `L`. -/
def IsPSPACEHard {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  ∀ L' : Set α, InPSPACE ea L' → PolyTimeManyOneReducible ea ea L' L

/-- Definitional unfolding of `Computability.IsPSPACEHard`. -/
lemma isPSPACEHard_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    IsPSPACEHard ea L =
      (∀ L' : Set α, InPSPACE ea L' → PolyTimeManyOneReducible ea ea L' L) := rfl

/-- Equivalence characterization of `Computability.IsPSPACEHard`. -/
@[simp, grind =] lemma isPSPACEHard_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsPSPACEHard ea L ↔
      ∀ L' : Set α, InPSPACE ea L' → PolyTimeManyOneReducible ea ea L' L := Iff.rfl

/-- Same-carrier $\mathrm{PSPACE}$-completeness on an encoding `ea : α → List αΓ`: membership in
`InPSPACE ea` together with `IsPSPACEHard ea`. -/
def IsPSPACEComplete {α αΓ : Type} (ea : α → List αΓ) (L : Set α) : Prop :=
  InPSPACE ea L ∧ IsPSPACEHard ea L

/-- Definitional unfolding of `Computability.IsPSPACEComplete`. -/
lemma isPSPACEComplete_def {α αΓ : Type} (ea : α → List αΓ) (L : Set α) :
    IsPSPACEComplete ea L = (InPSPACE ea L ∧ IsPSPACEHard ea L) := rfl

/-- Equivalence characterization of `Computability.IsPSPACEComplete`. -/
@[simp, grind =] lemma isPSPACEComplete_iff {α αΓ : Type} {ea : α → List αΓ} {L : Set α} :
    IsPSPACEComplete ea L ↔ InPSPACE ea L ∧ IsPSPACEHard ea L := Iff.rfl

/-- Cross-carrier universal $\mathrm{PSPACE}$-hardness on an encoding `eb : β → List βΓ`: every
decision language `L' : Set α` in `InPSPACE ea` over any finite alphabet `αΓ` polynomial-time
many-one reduces to `L`. -/
def IsUniversalPSPACEHard {β βΓ : Type} (eb : β → List βΓ) (L : Set β) : Prop :=
  ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L' : Set α),
    InPSPACE ea L' → PolyTimeManyOneReducible ea eb L' L

/-- Definitional unfolding of `Computability.IsUniversalPSPACEHard`. -/
lemma isUniversalPSPACEHard_def {β βΓ : Type} (eb : β → List βΓ) (L : Set β) :
    IsUniversalPSPACEHard eb L =
      (∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L' : Set α),
        InPSPACE ea L' → PolyTimeManyOneReducible ea eb L' L) := rfl

/-- Equivalence characterization of `Computability.IsUniversalPSPACEHard`. -/
@[simp, grind =] lemma isUniversalPSPACEHard_iff {β βΓ : Type} {eb : β → List βΓ} {L : Set β} :
    IsUniversalPSPACEHard eb L ↔
      ∀ {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) (L' : Set α),
        InPSPACE ea L' → PolyTimeManyOneReducible ea eb L' L := Iff.rfl

/-- Same-encoding upward transfer of `IsPSPACEHard` along a polynomial-time many-one reduction. -/
theorem IsPSPACEHard.of_manyOneReducible {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : Set α}
    (hHard : IsPSPACEHard ea L₁) (hRed : PolyTimeManyOneReducible ea ea L₁ L₂) :
    IsPSPACEHard ea L₂ := fun L' hL' ↦ (hHard L' hL').trans hRed

/-- Cross-encoding `IsPSPACEHard` transfer along a polynomial-time retract pair `(embed, retract)`
and a polynomial-time many-one reduction `L₁ ≤_m^p L₂`. -/
theorem IsPSPACEHard.of_retract_manyOneReducible
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {L₁ : Set α} {L₂ : Set β}
    (hHard : IsPSPACEHard ea L₁) (hRed : PolyTimeManyOneReducible ea eb L₁ L₂)
    (embed : β → α) (retract : α → β)
    (hembed : ComputableInPolyTime eb ea embed) (hretract : ComputableInPolyTime ea eb retract)
    (hinv : ∀ y, retract (embed y) = y) : IsPSPACEHard eb L₂ := by
  intro L' hL'
  have hPS : InPSPACE ea (retract ⁻¹' L') := InPSPACE.of_manyOneReducible
    (polyTimeManyOneReducible_iff.mpr ⟨retract, hretract, fun _ ↦ Iff.rfl⟩) hL'
  exact (polyTimeManyOneReducible_iff.mpr ⟨embed, hembed, fun y ↦ by simp [hinv y]⟩).trans
    ((hHard (retract ⁻¹' L') hPS).trans hRed)

/-- Subtype-restricted `IsPSPACEHard` transfer along a polynomial-time retraction
`retract : α → S`. -/
theorem IsPSPACEHard.of_subset_manyOneReducible
    {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {S : Set α} {L₁ : Set α} {L₂ : Set S}
    (hHard : IsPSPACEHard ea L₁) (hRed : PolyTimeManyOneReducible ea (ea ∘ Subtype.val) L₁ L₂)
    (retract : α → S) (hretract : ComputableInPolyTime ea (ea ∘ Subtype.val) retract)
    (hinv : ∀ y : S, retract y.val = y) : IsPSPACEHard (ea ∘ Subtype.val) L₂ :=
  hHard.of_retract_manyOneReducible hRed Subtype.val retract
    ((computableInPolyTime_id (id : List αΓ → List αΓ)).reencode fun _ ↦ rfl) hretract hinv

/-- Same-carrier collapse criterion: an `IsPSPACEComplete` set `L` belongs to `InP ea` if and
only if `InP ea` and `InPSPACE ea` coincide on all subsets of `α`. -/
theorem IsPSPACEComplete.inP_iff_eq {α αΓ : Type} {ea : α → List αΓ} {L : Set α}
    (hL : IsPSPACEComplete ea L) :
    InP ea L ↔ {S : Set α | InP ea S} = {S : Set α | InPSPACE ea S} := by
  refine ⟨fun hLP ↦ Set.ext fun S ↦ ⟨fun hS ↦ hS.inPSPACE, fun hS ↦
    InP.of_manyOneReducible (hL.2 S hS) hLP⟩, fun hEq ↦ ?_⟩
  have hmem : L ∈ {S : Set α | InPSPACE ea S} := hL.1; rwa [← hEq] at hmem

/-- Upward transfer of `IsPSPACEComplete` along polynomial-time many-one reductions inside
`InPSPACE`. -/
theorem IsPSPACEComplete.of_manyOneReducible {α αΓ : Type} {ea : α → List αΓ} {L₁ L₂ : Set α}
    (h₁ : IsPSPACEComplete ea L₁) (h₂ : InPSPACE ea L₂)
    (hred : PolyTimeManyOneReducible ea ea L₁ L₂) : IsPSPACEComplete ea L₂ :=
  ⟨h₂, h₁.2.of_manyOneReducible hred⟩

/-- Every universally $\mathrm{PSPACE}$-hard language is same-carrier $\mathrm{PSPACE}$-hard. -/
theorem IsUniversalPSPACEHard.isPSPACEHard {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ}
    {L : Set β} (h : IsUniversalPSPACEHard eb L) : IsPSPACEHard eb L := fun L' hL' ↦ h eb L' hL'

/-- Cross-carrier upward transfer of `IsUniversalPSPACEHard` along a polynomial-time many-one
reduction. -/
theorem IsUniversalPSPACEHard.of_manyOneReducible {β γ βΓ γΓ : Type}
    {eb : β → List βΓ} {ec : γ → List γΓ} {L₁ : Set β} {L₂ : Set γ}
    (hHard : IsUniversalPSPACEHard eb L₁) (hRed : PolyTimeManyOneReducible eb ec L₁ L₂) :
    IsUniversalPSPACEHard ec L₂ := fun ea L' hL' ↦ (hHard ea L' hL').trans hRed

/-- A universally $\mathrm{PSPACE}$-hard language in `InPSPACE eb` lies in `InP eb` if and only
if `PEqPSPACE` holds. -/
theorem IsUniversalPSPACEHard.inP_iff_pEqPSPACE {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ}
    {L : Set β} (hHard : IsUniversalPSPACEHard eb L) (hPSPACE : InPSPACE eb L) :
    InP eb L ↔ PEqPSPACE :=
  ⟨fun hP _ _ _ ea L' hL' ↦ InP.of_manyOneReducible (hHard ea L' hL') hP,
   fun hEq ↦ hEq eb L hPSPACE⟩

/-- Under `¬ PEqPSPACE`, no universally $\mathrm{PSPACE}$-hard language belongs to `InP`. -/
theorem IsUniversalPSPACEHard.not_inP_of_not_pEqPSPACE {β βΓ : Type} {eb : β → List βΓ}
    {L : Set β} (hHard : IsUniversalPSPACEHard eb L) (hNeq : ¬ PEqPSPACE) : ¬ InP eb L :=
  fun hP ↦ hNeq fun ea L' hL' ↦ InP.of_manyOneReducible (hHard ea L' hL') hP


/-! ### Section 4: Non-Vacuity and Halting-Set Separations -/

/-- Every set in `InPSPACE encodingNatBool.encode` is a computable predicate on `ℕ`. -/
theorem InPSPACE.computablePred_encodeNat {L : Set ℕ}
    (hL : InPSPACE encodingNatBool.encode L) : ComputablePred (· ∈ L) := by
  rcases inPSPACE_iff.mp hL with ⟨d, hdL, hp⟩
  rcases computableInPolySpace_iff.mp hp with ⟨_, hpSpace⟩
  rcases computableInSpace_iff.mp hpSpace with ⟨tm, e₁, e₂, hout⟩
  let htm : Turing.TM2Computable encodeNat encodeBool d :=
    { tm := tm, inputAlphabet := e₁, outputAlphabet := e₂,
      outputsFun := fun n ↦
        ⟨Classical.choose (Turing.tm2OutputsInSpace_iff.mp (hout n)),
          (Classical.choose_spec (Turing.tm2OutputsInSpace_iff.mp (hout n))).1⟩ }
  exact ComputablePred.computable_iff.mpr ⟨d, htm.computable, funext fun n ↦ propext (hdL n)⟩

/-- The canonical diagonal halting set `Nat.Partrec.diagonalHaltingSet` does not lie in
`InPSPACE encodingNatBool.encode`. -/
theorem not_inPSPACE_diagonalHalting_encodeNat :
    ¬ InPSPACE encodingNatBool.encode Nat.Partrec.diagonalHaltingSet := fun h ↦
  Nat.Partrec.isOneOneComplete_diagonalHaltingSet.isManyOneComplete.not_computablePred
    h.computablePred_encodeNat

/-- The canonical diagonal halting set `Nat.Partrec.diagonalHaltingSet` is not
$\mathrm{PSPACE}$-complete on `encodingNatBool.encode`. -/
theorem not_isPSPACEComplete_diagonalHalting_encodeNat :
    ¬ IsPSPACEComplete encodingNatBool.encode Nat.Partrec.diagonalHaltingSet :=
  fun h ↦ not_inPSPACE_diagonalHalting_encodeNat h.1

/-- Under `PEqPSPACE`, `{n : ℕ | Even n}` lies in `InP encodingNatBool.encode`. -/
theorem PEqPSPACE.inP_even_encodeNat (h : PEqPSPACE) :
    InP encodingNatBool.encode {n : ℕ | Even n} :=
  h encodingNatBool.encode {n : ℕ | Even n} inPSPACE_even_encodeNat

/-- Under `PEqPSPACE`, `InP ea` and `InPSPACE ea` coincide on all subsets of `α` over any finite
alphabet `αΓ`. -/
theorem PEqPSPACE.setOf_inP_eq_setOf_inPSPACE {α αΓ : Type} [Finite αΓ]
    (h : PEqPSPACE) (ea : α → List αΓ) :
    {L : Set α | InP ea L} = {L : Set α | InPSPACE ea L} :=
  Set.ext fun _ ↦ ⟨fun hP ↦ hP.inPSPACE, fun hS ↦ h ea _ hS⟩

/-- Under `PEqPSPACE`, `InP` and `InPSPACE` coincide on subsets of `ℕ` under
`encodingNatBool.encode`. -/
theorem PEqPSPACE.setOf_inP_encodeNat_eq (h : PEqPSPACE) :
    {L : Set ℕ | InP encodingNatBool.encode L} = {L : Set ℕ | InPSPACE encodingNatBool.encode L} :=
  h.setOf_inP_eq_setOf_inPSPACE encodingNatBool.encode

/-- Under `PEqPSPACE`, `{n : ℕ | Even n}` is universally $\mathrm{PSPACE}$-hard on
`encodingNatBool.encode`. -/
theorem PEqPSPACE.isUniversalPSPACEHard_even_encodeNat (h : PEqPSPACE) :
    IsUniversalPSPACEHard encodingNatBool.encode {n : ℕ | Even n} := by
  intro α αΓ _ ea L' hL'
  obtain ⟨d, hdL, hdP⟩ := inP_iff.mp (h ea L' hL')
  have hg : ComputableInPolyTime encodeBool encodingNatBool.encode
      (fun b : Bool ↦ if b then 0 else 1) :=
    ComputableInPolyTime.ite (computableInPolyTime_id encodeBool)
      (computableInPolyTime_const encodeBool encodingNatBool.encode 0)
      (computableInPolyTime_const encodeBool encodingNatBool.encode 1)
  refine polyTimeManyOneReducible_iff.mpr ⟨fun x ↦ if d x then 0 else 1, hdP.comp hg, fun x ↦ ?_⟩
  rw [hdL x]
  change d x = true ↔ Even (if d x = true then 0 else 1)
  cases hd : d x with
  | false => exact iff_of_false Bool.false_ne_true Nat.not_even_one
  | true => exact iff_of_true rfl Even.zero

/-- Under `PEqPSPACE`, `{n : ℕ | Even n}` is $\mathrm{PSPACE}$-complete on
`encodingNatBool.encode`. -/
theorem PEqPSPACE.isPSPACEComplete_even_encodeNat (h : PEqPSPACE) :
    IsPSPACEComplete encodingNatBool.encode {n : ℕ | Even n} :=
  ⟨inPSPACE_even_encodeNat,
    IsUniversalPSPACEHard.isPSPACEHard h.isUniversalPSPACEHard_even_encodeNat⟩

/-- Unconditional non-vacuity and separation witness for `InPSPACE` and `IsPSPACEComplete` over
`encodingNatBool.encode`. -/
theorem exists_inPSPACE_nontrivial_and_not_isPSPACEComplete :
    (∃ L : Set ℕ, L.Nonempty ∧ L ≠ Set.univ ∧ InPSPACE encodingNatBool.encode L) ∧
      ∃ K : Set ℕ, ¬ IsPSPACEComplete encodingNatBool.encode K :=
  ⟨⟨{n : ℕ | Even n}, ⟨0, Even.zero⟩, fun h ↦
      Nat.not_even_one (show (1 : ℕ) ∈ ({n : ℕ | Even n} : Set ℕ) from h ▸ Set.mem_univ 1),
    inPSPACE_even_encodeNat⟩, Nat.Partrec.diagonalHaltingSet,
    not_isPSPACEComplete_diagonalHalting_encodeNat⟩

end Computability
