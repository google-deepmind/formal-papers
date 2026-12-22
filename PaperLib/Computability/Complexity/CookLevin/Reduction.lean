module

public import PaperLib.Computability.Complexity.CookLevin.Equisatisfiability
public import PaperLib.Computability.Complexity.CookLevin.PolyTime
public import PaperLib.Computability.Complexity.PartitionReduction

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Polynomial.Eval.Degree

import all PaperLib.Computability.Complexity.PolynomialTime.Defs

/-!
# Cook–Levin Theorem and Unconditional $\mathrm{NP}$-Completeness of 3-SAT and Partition

Proves the Cook–Levin theorem (`Computability.polyTimeManyOneReducible_of_inNP_threeSAT`,
`Computability.isNPHard_threeSATLanguage`, `Computability.isNPComplete_threeSATLanguage`) for
multi-stack Turing machines (`Turing.FinTM2`), provides general $\mathrm{NP}$-hardness and
$\mathrm{NP}$-completeness transfer from `threeSATLanguage` across arbitrary finite-alphabet
encodings (`Computability.IsNPHard.of_threeSAT_reducible`,
`Computability.IsNPComplete.of_threeSAT_reducible`), and composes with Karp's base-8 reduction
(`Computability.polyTimeManyOneReducible_threeSAT_partition`,
`Computability.polyTimeManyOneReducible_threeSAT_posPartition`) to establish unconditional weak
$\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness of binary `Partition`
(`Computability.partitionLanguage_isNPHard`, `Computability.partitionLanguage_isNPComplete`,
`Computability.posPartitionLanguage_isNPHard`, `Computability.posPartitionLanguage_isNPComplete`).

## Main declarations

- **Cook–Levin theorem**:
  `Computability.polyTimeManyOneReducible_of_inNP_threeSAT`,
  `Computability.isNPHard_threeSATLanguage`,
  `Computability.isNPComplete_threeSATLanguage`.
- **General transfer from 3-SAT**:
  `Computability.IsNPHard.of_threeSAT_reducible`,
  `Computability.IsNPComplete.of_threeSAT_reducible`.
- **Unconditional $\mathrm{NP}$-completeness of binary `Partition`**:
  `Computability.partitionLanguage_isNPHard`,
  `Computability.partitionLanguage_isNPComplete`,
  `Computability.posPartitionLanguage_isNPHard`,
  `Computability.posPartitionLanguage_isNPComplete`.
- **Collapse & non-vacuity witnesses**:
  `Computability.inP_threeSATLanguage_iff_eq`,
  `Computability.threeSAT_partition_witness_separation`.

## References

* Zahed Shahmoradi, Taewoo Lee, *Quantile Inverse Optimization: Improving Stability in Inverse
  Linear Programming*, arXiv:1908.02376 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

open Turing StateTransition

/-! ### Section 1: The Cook–Levin Reduction for Arbitrary Finite-Alphabet Encodings -/

/-- **Cook–Levin Theorem (General Finite-Alphabet Reduction)**: any language `L : Set α` belonging
to `InNP ea` over a finite alphabet `αΓ` polynomial-time many-one reduces to canonical 3-SAT
(`threeSATLanguage` under `encodeThreeSAT`). -/
theorem polyTimeManyOneReducible_of_inNP_threeSAT {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {L : Set α} (hL : InNP ea L) :
    PolyTimeManyOneReducible ea encodeThreeSAT L threeSATLanguage := by
  rcases inNP_iff.mp hL with ⟨q, V, hVP, hVL⟩
  rcases computableInPolyTime_iff.mp hVP with ⟨MV⟩
  let M : MicroCompiled MV.tm := compileFinTM2 MV.tm
  let inL : αΓ → Fin M.C := fun a ↦ M.inSym (MV.inputAlphabet.symm (.inl a))
  let inR : Bool → Fin M.C := fun b ↦ M.inSym (MV.inputAlphabet.symm (.inr b))
  have hinR : Function.Injective inR :=
    M.inSym_injective.comp (MV.inputAlphabet.symm.injective.comp Sum.inr_injective)
  let isAcceptSym : Fin M.C → Bool := fun c ↦
    match M.ev MV.tm.k₁ c with
    | some s => MV.outputAlphabet s
    | none => false
  let f : α → ThreeSATInstance := fun x ↦
    (verifierTableauParams ea M inL inR hinR isAcceptSym q MV.time x).tableauInstance
  refine polyTimeManyOneReducible_iff.mpr
    ⟨f, computableInPolyTime_verifierTableauInstance ea M inL inR hinR isAcceptSym q MV.time, ?_⟩
  have hrun : ∀ (x : α) (w : List Bool), w.length ≤ q.eval (ea x).length →
      let initCfg : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
        (some M.pcMain, M.vInit,
          fun k ↦ if k = M.eK MV.tm.k₀ then (ea x).map inL ++ w.map inR else [])
      let res :=
        (microStep M.prog)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
          initCfg
      res.1 = none ∧ ∃ sym, (res.2.2 (M.eK MV.tm.k₁)).head? = some sym ∧
        (isAcceptSym sym = true ↔ V (x, w) = true) := by
    intro x w hw initCfg res
    have hlen_le :
        (encodeProdList ea id (x, w)).length ≤ (ea x).length + q.eval (ea x).length := by
      simp only [encodeProdList_apply, id_eq, List.length_append, List.length_map]
      omega
    have hout_t : TM2OutputsInTime MV.tm
        ((encodeProdList ea id (x, w)).map MV.inputAlphabet.invFun)
        (some ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun))
        (MV.time.eval ((ea x).length + q.eval (ea x).length)) :=
      (MV.outputsFun (x, w)).mono (MV.time.monotone_eval_nat hlen_le)
    have hmap : ((encodeProdList ea id (x, w)).map MV.inputAlphabet.invFun).map M.inSym =
        (ea x).map inL ++ w.map inR := by
      rw [encodeProdList_apply, id_eq, List.map_append, List.map_append, List.map_map,
        List.map_map, List.map_map, List.map_map]
      simp [inL, inR, Function.comp_def]
    let initCfg0 : MicroCfg (Fin M.nK) (Fin M.nPC) (Fin M.nσ) (Fin M.C) :=
      (some M.pcMain, M.vInit, fun k ↦ if k = M.eK MV.tm.k₀ then
        ((encodeProdList ea id (x, w)).map MV.inputAlphabet.invFun).map M.inSym else [])
    let res0 :=
      (microStep M.prog)^[M.maxDepth * MV.time.eval ((ea x).length + q.eval (ea x).length)]
        initCfg0
    have hsim : res0.1 = none ∧ (res0.2.2 (M.eK MV.tm.k₁)).head?.bind (M.ev MV.tm.k₁) =
        ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? :=
      M.simulate_outputsInTime hout_t
    have hout_head : ((encodeBool (V (x, w))).map MV.outputAlphabet.invFun).head? =
        some (MV.outputAlphabet.invFun (V (x, w))) := by
      simp [encodeBool]
    rw [hout_head] at hsim
    have hres_eq : res0 = res := by
      have hm1 : initCfg0 = initCfg := by
        dsimp only [initCfg0, initCfg]; rw [hmap]
      dsimp only [res0, res]; rw [hm1]
    rw [hres_eq] at hsim
    rcases hhead : (res.2.2 (M.eK MV.tm.k₁)).head? with _ | sym
    · have hs := hsim.2; rw [hhead] at hs; cases hs
    · have hs : M.ev MV.tm.k₁ sym = some (MV.outputAlphabet.invFun (V (x, w))) := by
        have hs0 := hsim.2; rw [hhead] at hs0; exact hs0
      refine ⟨hsim.1, sym, rfl, ?_⟩
      dsimp only [isAcceptSym]
      rw [hs]
      simp [Equiv.apply_symm_apply]
  intro x
  rw [hVL x, mem_threeSATLanguage_iff]
  dsimp only [f]
  rw [TableauParams.tableauInstance_isSatisfiable_iff]
  constructor
  · rintro ⟨w, hw, hV⟩
    obtain ⟨hpc, sym, hhd, hacc⟩ := hrun x w hw
    exact ⟨w, hw, hpc, sym, hhd, hacc.mpr hV⟩
  · rintro ⟨w, hw, hpc, sym, hhd, hacc⟩
    obtain ⟨_, sym', hhd', hacc'⟩ := hrun x w hw
    have hsym : sym = sym' := Option.some.inj (hhd.symm.trans hhd')
    exact ⟨w, hw, hacc'.mp (hsym ▸ hacc)⟩

/-! ### Section 2: Unconditional NP-Completeness of 3-SAT, Transfer, and Partition -/

/-- **Cook–Levin Theorem**: `threeSATLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeThreeSAT`. -/
theorem isNPHard_threeSATLanguage : IsNPHard encodeThreeSAT threeSATLanguage :=
  isNPHard_iff.mpr fun _ hL' ↦ polyTimeManyOneReducible_of_inNP_threeSAT hL'

/-- **Cook–Levin Theorem**: `threeSATLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeThreeSAT`. -/
theorem isNPComplete_threeSATLanguage : IsNPComplete encodeThreeSAT threeSATLanguage :=
  isNPComplete_iff.mpr ⟨threeSATLanguage_inNP, isNPHard_threeSATLanguage⟩

/-- General $\mathrm{NP}$-hardness transfer from `threeSATLanguage` to any finite-alphabet
encoding `eb : β → List βΓ`. -/
theorem IsNPHard.of_threeSAT_reducible {β βΓ : Type} [Finite βΓ]
    {eb : β → List βΓ} {L : Set β}
    (hred : PolyTimeManyOneReducible encodeThreeSAT eb threeSATLanguage L) :
    IsNPHard eb L :=
  isNPHard_iff.mpr fun _ hL' ↦ (polyTimeManyOneReducible_of_inNP_threeSAT hL').trans hred

/-- General $\mathrm{NP}$-completeness transfer from `threeSATLanguage` to any finite-alphabet
encoding `eb : β → List βΓ`. -/
theorem IsNPComplete.of_threeSAT_reducible {β βΓ : Type} [Finite βΓ]
    {eb : β → List βΓ} {L : Set β} (hNP : InNP eb L)
    (hred : PolyTimeManyOneReducible encodeThreeSAT eb threeSATLanguage L) :
    IsNPComplete eb L :=
  isNPComplete_iff.mpr ⟨hNP, IsNPHard.of_threeSAT_reducible hred⟩

/-- **Cook–Karp $\mathrm{P} = \mathrm{NP}$ Collapse Criterion for 3-SAT**: `threeSATLanguage`
belongs to `InP encodeThreeSAT` if and only if `InP encodeThreeSAT` and `InNP encodeThreeSAT`
coincide on all decision languages over `ThreeSATInstance`. -/
theorem inP_threeSATLanguage_iff_eq :
    InP encodeThreeSAT threeSATLanguage ↔
      {S : Set ThreeSATInstance | InP encodeThreeSAT S} =
        {S : Set ThreeSATInstance | InNP encodeThreeSAT S} :=
  isNPComplete_threeSATLanguage.inP_iff_eq

/-- **Karp's Theorem**: `partitionLanguage` is unconditionally $\mathrm{NP}$-hard under binary
integer-list encoding `encodeBinaryNatList`. -/
theorem partitionLanguage_isNPHard : IsNPHard encodeBinaryNatList partitionLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_partition

/-- **Karp's Theorem**: `partitionLanguage` is unconditionally $\mathrm{NP}$-complete under binary
integer-list encoding `encodeBinaryNatList`. -/
theorem partitionLanguage_isNPComplete : IsNPComplete encodeBinaryNatList partitionLanguage :=
  IsNPComplete.of_threeSAT_reducible partitionLanguage_inNP
    polyTimeManyOneReducible_threeSAT_partition

/-- `posPartitionLanguage` (binary `Partition` restricted to lists of length `≥ 2` with strictly
positive entries) is unconditionally $\mathrm{NP}$-hard under `encodeBinaryNatList`. -/
theorem posPartitionLanguage_isNPHard : IsNPHard encodeBinaryNatList posPartitionLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_posPartition

/-- `posPartitionLanguage` is unconditionally $\mathrm{NP}$-complete under binary integer-list
encoding `encodeBinaryNatList`. -/
theorem posPartitionLanguage_isNPComplete : IsNPComplete encodeBinaryNatList posPartitionLanguage :=
  IsNPComplete.of_threeSAT_reducible posPartitionLanguage_inNP
    polyTimeManyOneReducible_threeSAT_posPartition

/-- Concrete non-vacuity separation witness for the Cook–Levin and Karp languages:
`threeSATLanguage`, `partitionLanguage`, and `posPartitionLanguage` each contain concrete yes- and
no-instances, separating them from `∅` and `Set.univ`. -/
theorem threeSAT_partition_witness_separation :
    (satWitnessThreeSAT ∈ threeSATLanguage ∧ unsatWitnessThreeSAT ∉ threeSATLanguage) ∧
    (([5, 5, 2, 2] : List ℕ) ∈ posPartitionLanguage ∧
      ([4, 3, 3] : List ℕ) ∉ partitionLanguage) :=
  ⟨⟨satWitnessThreeSAT_mem, unsatWitnessThreeSAT_not_mem⟩,
   ⟨partition_witness_5522.2.2.1, partition_witness_433.2.2.1⟩⟩

end Computability
