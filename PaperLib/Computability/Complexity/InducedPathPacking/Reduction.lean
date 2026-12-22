module

public import PaperLib.Computability.Complexity.InducedPathPacking.SubcubicGadget

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# $\mathrm{NP}$-Completeness of Induced $P_3$ Packing on Subcubic Bipartite Graphs

Establishes unconditional $\mathrm{NP}$-hardness and $\mathrm{NP}$-completeness (under standard
Lean axioms) for all three induced-$P_3$ packing decision languages in
`PaperLib.Computability.Complexity.InducedPathPacking.Defs`:

- `Computability.subcubicBipartiteNoK2P3PackingLanguage` (bipartite, $\Delta(G) \le 3$,
  twin-free);
- `Computability.subcubicBipartiteInducedP3PackingLanguage` (bipartite, $\Delta(G) \le 3$);
- `Computability.inducedP3PackingLanguage` (general finite simple graphs).

The proof builds the Karp reduction `Computability.canonicalExactThreeCoverToSubcubicNoK2P3`
from `Computability.canonicalExactThreeCoverLanguage` using the 3-bounded occurrence split
(`BoundedCover`) and subcubic bipartite twin-free gadget (`SubcubicGadget`), then reduces upward
via polynomial-time recognition of bipartite, subcubic, and twin-free finite graphs.

## Main declarations

- `Computability.canonicalExactThreeCoverToSubcubicNoK2P3` (`_def`, `_mem_iff`,
  `_isBipartite`, `_maxDeg_le`, `_hasNoAdjacentTrueTwins`)
- `Computability.computableInPolyTime_canonicalExactThreeCoverToSubcubicNoK2P3`
- `Computability.polyTimeManyOneReducible_canonicalExactThreeCover_subcubicBipartiteNoK2P3Packing`
- `polyTimeManyOneReducible_subcubicBipartiteNoK2P3Packing_subcubicBipartiteInducedP3Packing`
- `polyTimeManyOneReducible_subcubicBipartiteInducedP3Packing_inducedP3Packing`
- `Computability.subcubicBipartiteNoK2P3PackingLanguage_isNPHard`, `_isNPComplete`
- `Computability.subcubicBipartiteInducedP3PackingLanguage_isNPHard`, `_isNPComplete`
- `Computability.inducedP3PackingLanguage_isNPHard`, `_isNPComplete`

## References

* Paul Manuel, Boštjan Brešar, Sandi Klavžar, *Geodesic packing in graphs*, arXiv:2210.15325
  (2022) (source licensed under CC0 1.0).
-/

public section

namespace Computability

/-! ### Reduction Map and Structural Guarantees -/

/-- Polynomial-time Karp reduction from `canonicalExactThreeCoverLanguage` to
`subcubicBipartiteNoK2P3PackingLanguage`. -/
def canonicalExactThreeCoverToSubcubicNoK2P3
    (I : ExactThreeCoverInstance) : InducedP3PackingInstance :=
  if isCoreX3C I then (⟨coreNumVerts I, coreGraph I⟩, coreTargetK I)
  else if decide I.IsCanonical && decide (I.numElts = 0) then yesWitnessSubcubicBipartiteP3
  else noWitnessSubcubicBipartiteP3

/-- Definitional expansion of `Computability.canonicalExactThreeCoverToSubcubicNoK2P3`. -/
theorem canonicalExactThreeCoverToSubcubicNoK2P3_def (I : ExactThreeCoverInstance) :
    canonicalExactThreeCoverToSubcubicNoK2P3 I =
      if isCoreX3C I then (⟨coreNumVerts I, coreGraph I⟩, coreTargetK I)
      else if decide I.IsCanonical && decide (I.numElts = 0) then yesWitnessSubcubicBipartiteP3
      else noWitnessSubcubicBipartiteP3 := by rfl

private lemma noWitness_struct :
    noWitnessSubcubicBipartiteP3.1.2.IsBipartite ∧
      noWitnessSubcubicBipartiteP3.1 ∈ maxDegLeFinGraphLanguage 3 ∧
      noWitnessSubcubicBipartiteP3.1.2.HasNoAdjacentTrueTwins := by
  rw [noWitnessSubcubicBipartiteP3_def]; dsimp only
  have hbip : (SimpleGraph.pathGraph 4).IsBipartite :=
    ⟨SimpleGraph.Coloring.mk (fun v ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) fun {u v} hadj ↦ by
      fin_cases u <;> fin_cases v <;> simp_all [SimpleGraph.pathGraph_adj]⟩
  refine ⟨hbip, ?_, ?_⟩
  · rw [mem_maxDegLeFinGraphLanguage_iff]; intro v; dsimp only
    let _ := Classical.decRel (SimpleGraph.pathGraph 4).Adj
    have hlt := (SimpleGraph.pathGraph 4).degree_lt_card_verts v
    rw [Fintype.card_fin] at hlt; omega
  · apply SimpleGraph.hasNoAdjacentTrueTwins_of_isBipartite_of_forall_adj_exists_nontrivial hbip
    intro u v hadj; rw [SimpleGraph.pathGraph_adj] at hadj
    by_cases hu1 : u.val = 1
    · exact Or.inl ⟨⟨2 - v.val, by omega⟩, SimpleGraph.pathGraph_adj.mpr (by dsimp; omega),
        fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
    · by_cases hu2 : u.val = 2
      · exact Or.inl ⟨⟨4 - v.val, by omega⟩, SimpleGraph.pathGraph_adj.mpr (by dsimp; omega),
          fun h ↦ by have hv := congrArg Fin.val h; dsimp at hv; omega⟩
      · by_cases hv1 : v.val = 1
        · exact Or.inr ⟨⟨2 - u.val, by omega⟩, SimpleGraph.pathGraph_adj.mpr (by dsimp; omega),
            fun h ↦ by have hu := congrArg Fin.val h; dsimp at hu; omega⟩
        · exact Or.inr ⟨⟨4 - u.val, by omega⟩, SimpleGraph.pathGraph_adj.mpr (by dsimp; omega),
            fun h ↦ by have hu := congrArg Fin.val h; dsimp at hu; omega⟩

private lemma canonicalExactThreeCoverToSubcubicNoK2P3_struct (I : ExactThreeCoverInstance) :
    (canonicalExactThreeCoverToSubcubicNoK2P3 I).1.2.IsBipartite ∧
      (canonicalExactThreeCoverToSubcubicNoK2P3 I).1 ∈ maxDegLeFinGraphLanguage 3 ∧
      (canonicalExactThreeCoverToSubcubicNoK2P3 I).1.2.HasNoAdjacentTrueTwins := by
  by_cases h1 : isCoreX3C I = true
  · have heq : canonicalExactThreeCoverToSubcubicNoK2P3 I =
        (⟨coreNumVerts I, coreGraph I⟩, coreTargetK I) := by
      rw [canonicalExactThreeCoverToSubcubicNoK2P3_def]; simp only [h1, ↓reduceIte]
    rw [heq]; have hI := (isCoreX3C_eq_true_iff I).mp h1
    exact ⟨coreGraph_isBipartite hI, coreGraph_maxDeg_le hI, coreGraph_hasNoAdjacentTrueTwins hI⟩
  · by_cases h2 : (decide I.IsCanonical && decide (I.numElts = 0)) = true
    · have heq : canonicalExactThreeCoverToSubcubicNoK2P3 I = yesWitnessSubcubicBipartiteP3 := by
        rw [canonicalExactThreeCoverToSubcubicNoK2P3_def]
        simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
      rw [heq]
      have hy := mem_subcubicBipartiteNoK2P3PackingLanguage_iff.mp yesWitnessSubcubicBipartiteP3_mem
      exact ⟨hy.1, hy.2.1, hy.2.2.1⟩
    · have heq : canonicalExactThreeCoverToSubcubicNoK2P3 I = noWitnessSubcubicBipartiteP3 := by
        rw [canonicalExactThreeCoverToSubcubicNoK2P3_def]
        simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
      rw [heq]; exact noWitness_struct

/-- For every `I : ExactThreeCoverInstance`, the output graph of
`canonicalExactThreeCoverToSubcubicNoK2P3 I` is bipartite. -/
theorem canonicalExactThreeCoverToSubcubicNoK2P3_isBipartite (I : ExactThreeCoverInstance) :
    (canonicalExactThreeCoverToSubcubicNoK2P3 I).1.2.IsBipartite :=
  (canonicalExactThreeCoverToSubcubicNoK2P3_struct I).1

/-- For every `I : ExactThreeCoverInstance`, the output graph of
`canonicalExactThreeCoverToSubcubicNoK2P3 I` has maximum degree at most `3`. -/
theorem canonicalExactThreeCoverToSubcubicNoK2P3_maxDeg_le (I : ExactThreeCoverInstance) :
    (canonicalExactThreeCoverToSubcubicNoK2P3 I).1 ∈ maxDegLeFinGraphLanguage 3 :=
  (canonicalExactThreeCoverToSubcubicNoK2P3_struct I).2.1

/-- For every `I : ExactThreeCoverInstance`, the output graph of
`canonicalExactThreeCoverToSubcubicNoK2P3 I` has no adjacent true twins. -/
theorem canonicalExactThreeCoverToSubcubicNoK2P3_hasNoAdjacentTrueTwins
    (I : ExactThreeCoverInstance) :
    (canonicalExactThreeCoverToSubcubicNoK2P3 I).1.2.HasNoAdjacentTrueTwins :=
  (canonicalExactThreeCoverToSubcubicNoK2P3_struct I).2.2

/-- Exact semantic faithfulness of `canonicalExactThreeCoverToSubcubicNoK2P3`. -/
theorem canonicalExactThreeCoverToSubcubicNoK2P3_mem_iff (I : ExactThreeCoverInstance) :
    I ∈ canonicalExactThreeCoverLanguage ↔
      canonicalExactThreeCoverToSubcubicNoK2P3 I ∈ subcubicBipartiteNoK2P3PackingLanguage := by
  rw [mem_canonicalExactThreeCoverLanguage_iff, canonicalExactThreeCoverToSubcubicNoK2P3_def]
  by_cases h1 : isCoreX3C I = true
  · simp only [h1, ↓reduceIte]; have hI := (isCoreX3C_eq_true_iff I).mp h1
    rw [mem_subcubicBipartiteNoK2P3PackingLanguage_iff, mem_inducedP3PackingLanguage_iff]
    refine ⟨fun ⟨_, hc⟩ ↦ ⟨coreGraph_isBipartite hI, coreGraph_maxDeg_le hI,
        coreGraph_hasNoAdjacentTrueTwins hI, coreGraph_pack_forward hI hc⟩,
      fun h ↦ ⟨hI.isCanonical, coreGraph_pack_backward hI h.2.2.2⟩⟩
  · by_cases h2 : (decide I.IsCanonical && decide (I.numElts = 0)) = true
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact ⟨fun _ ↦ yesWitnessSubcubicBipartiteP3_mem,
        fun _ ↦ ⟨h2.1, isCanonical_numElts_zero_hasExactCover h2.1 h2.2⟩⟩
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, h2]
      have hf : isCoreX3C I = false := Bool.eq_false_iff.mpr h1
      constructor
      · rintro ⟨hcan, hex⟩
        by_cases h0 : I.numElts = 0
        · exact absurd (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hcan, decide_eq_true h0⟩) h2
        · exact absurd hex (not_hasExactCover_of_isCanonical_of_not_isCoreX3C hcan h0 hf)
      · intro hmem; exfalso
        exact noWitnessSubcubicBipartiteP3_not_mem
          (mem_subcubicBipartiteNoK2P3PackingLanguage_iff.mp hmem).2.2.2

/-! ### Polynomial-Time Computability and Unconditional $\mathrm{NP}$-Completeness -/

/-- `Computability.canonicalExactThreeCoverToSubcubicNoK2P3` is computable in deterministic
polynomial time under `(encodeExactThreeCover, encodeInducedP3Packing)`. -/
theorem computableInPolyTime_canonicalExactThreeCoverToSubcubicNoK2P3 :
    ComputableInPolyTime encodeExactThreeCover encodeInducedP3Packing
      canonicalExactThreeCoverToSubcubicNoK2P3 := by
  have hid := computableInPolyTime_id encodeExactThreeCover
  have hNumElts := hid.comp computableInPolyTime_numElts_exactThreeCover
  have hZero := (hNumElts.prodMk (computableInPolyTime_const _ _ 0)).comp
    computableInPolyTime_eq_unary
  have hcond2 : ComputableInPolyTime encodeExactThreeCover encodeBool
      (fun I ↦ decide I.IsCanonical && decide (I.numElts = 0)) :=
    computableInPolyTime_isCanonical_exactThreeCover.and hZero
  have hgBits : ComputableInPolyTime encodeExactThreeCover (id : List Bool → List Bool)
      (fun I ↦ SimpleGraph.encodeFinGraph (canonicalExactThreeCoverToSubcubicNoK2P3 I).1) :=
    (ComputableInPolyTime.ite computableInPolyTime_isCoreX3C computableInPolyTime_encodeCoreGraph
      (ComputableInPolyTime.ite hcond2
        (computableInPolyTime_const _ _
          (SimpleGraph.encodeFinGraph yesWitnessSubcubicBipartiteP3.1))
        (computableInPolyTime_const _ _
          (SimpleGraph.encodeFinGraph noWitnessSubcubicBipartiteP3.1)))).of_eq fun I ↦ by
      rw [canonicalExactThreeCoverToSubcubicNoK2P3_def]
      split_ifs <;> rfl
  have hgK : ComputableInPolyTime encodeExactThreeCover unaryUnit
      (fun I ↦ (canonicalExactThreeCoverToSubcubicNoK2P3 I).2) :=
    (ComputableInPolyTime.ite computableInPolyTime_isCoreX3C computableInPolyTime_coreTargetK
      (ComputableInPolyTime.ite hcond2
        (computableInPolyTime_const _ _ yesWitnessSubcubicBipartiteP3.2)
        (computableInPolyTime_const _ _ noWitnessSubcubicBipartiteP3.2))).of_eq fun I ↦ by
      rw [canonicalExactThreeCoverToSubcubicNoK2P3_def]
      split_ifs <;> rfl
  have hEncPair : ComputableInPolyTime (encodeProdList (id : List Bool → List Bool) unaryUnit)
      (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (fun p ↦ p.1.map Sum.inl ++ (unaryUnit p.2).map Sum.inr) :=
    (computableInPolyTime_id (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))).reencode
      fun ⟨_, _⟩ ↦ (encodeProdList_apply id unaryUnit _ _).symm
  exact ((hgBits.prodMk hgK).comp hEncPair).of_encode_eq
    fun I ↦ encodeInducedP3Packing_apply _ _

/-- `canonicalExactThreeCoverLanguage` is polynomial-time many-one reducible to
`subcubicBipartiteNoK2P3PackingLanguage`. -/
theorem polyTimeManyOneReducible_canonicalExactThreeCover_subcubicBipartiteNoK2P3Packing :
    PolyTimeManyOneReducible encodeExactThreeCover encodeInducedP3Packing
      canonicalExactThreeCoverLanguage subcubicBipartiteNoK2P3PackingLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨canonicalExactThreeCoverToSubcubicNoK2P3,
      computableInPolyTime_canonicalExactThreeCoverToSubcubicNoK2P3,
      canonicalExactThreeCoverToSubcubicNoK2P3_mem_iff⟩

/-- `subcubicBipartiteNoK2P3PackingLanguage` is polynomial-time many-one reducible to
`subcubicBipartiteInducedP3PackingLanguage`. -/
theorem polyTimeManyOneReducible_subcubicBipartiteNoK2P3Packing_subcubicBipartiteInducedP3Packing :
    PolyTimeManyOneReducible encodeInducedP3Packing encodeInducedP3Packing
      subcubicBipartiteNoK2P3PackingLanguage subcubicBipartiteInducedP3PackingLanguage := by
  obtain ⟨d, hdL, hdP⟩ := inP_iff.mp inP_hasNoAdjacentTrueTwinsFinGraphLanguage
  refine polyTimeManyOneReducible_iff.mpr
    ⟨fun I ↦ if d I.1 then I else noWitnessSubcubicBipartiteP3,
      ComputableInPolyTime.ite (computableInPolyTime_graph_inducedP3Packing.comp hdP)
        (computableInPolyTime_id _) (computableInPolyTime_const _ _ noWitnessSubcubicBipartiteP3),
      fun I ↦ ?_⟩
  have htw : I.1.2.HasNoAdjacentTrueTwins ↔ d I.1 = true := by
    simpa [mem_hasNoAdjacentTrueTwinsFinGraphLanguage_iff] using hdL I.1
  by_cases hc : d I.1 = true
  · simp only [hc, ↓reduceIte, mem_subcubicBipartiteNoK2P3PackingLanguage_iff,
      mem_subcubicBipartiteInducedP3PackingLanguage_iff, htw.mpr hc]; tauto
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, mem_subcubicBipartiteNoK2P3PackingLanguage_iff]
    exact ⟨fun h ↦ absurd (htw.mp h.2.2.1) hc, fun h ↦ absurd h fun h' ↦
      noWitnessSubcubicBipartiteP3_not_mem
        (mem_subcubicBipartiteInducedP3PackingLanguage_iff.mp h').2.2⟩

/-- `subcubicBipartiteInducedP3PackingLanguage` is polynomial-time many-one reducible to
`inducedP3PackingLanguage`. -/
theorem polyTimeManyOneReducible_subcubicBipartiteInducedP3Packing_inducedP3Packing :
    PolyTimeManyOneReducible encodeInducedP3Packing encodeInducedP3Packing
      subcubicBipartiteInducedP3PackingLanguage inducedP3PackingLanguage := by
  obtain ⟨d, hdL, hdP⟩ := inP_iff.mp
    (bipartiteFinGraphLanguage_inP.inter (inP_maxDegLeFinGraphLanguage 3))
  refine polyTimeManyOneReducible_iff.mpr
    ⟨fun I ↦ if d I.1 then I else noWitnessSubcubicBipartiteP3,
      ComputableInPolyTime.ite (computableInPolyTime_graph_inducedP3Packing.comp hdP)
        (computableInPolyTime_id _) (computableInPolyTime_const _ _ noWitnessSubcubicBipartiteP3),
      fun I ↦ ?_⟩
  have hsb : (I.1.2.IsBipartite ∧ I.1 ∈ maxDegLeFinGraphLanguage 3) ↔ d I.1 = true := by
    simpa [Set.mem_inter_iff, mem_bipartiteFinGraphLanguage_iff] using hdL I.1
  by_cases hc : d I.1 = true
  · have ⟨hb, hd⟩ := hsb.mpr hc; simp [hc, hb, hd]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte,
      mem_subcubicBipartiteInducedP3PackingLanguage_iff]
    exact ⟨fun ⟨hb, hd, _⟩ ↦ absurd (hsb.mp ⟨hb, hd⟩) hc,
      fun h ↦ absurd h noWitnessSubcubicBipartiteP3_not_mem⟩

/-- `subcubicBipartiteNoK2P3PackingLanguage` is unconditionally $\mathrm{NP}$-hard. -/
theorem subcubicBipartiteNoK2P3PackingLanguage_isNPHard :
    IsNPHard encodeInducedP3Packing subcubicBipartiteNoK2P3PackingLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover.trans
      polyTimeManyOneReducible_canonicalExactThreeCover_subcubicBipartiteNoK2P3Packing)

/-- `subcubicBipartiteNoK2P3PackingLanguage` is unconditionally $\mathrm{NP}$-complete. -/
theorem subcubicBipartiteNoK2P3PackingLanguage_isNPComplete :
    IsNPComplete encodeInducedP3Packing subcubicBipartiteNoK2P3PackingLanguage :=
  IsNPComplete.of_threeSAT_reducible subcubicBipartiteNoK2P3PackingLanguage_inNP
    (polyTimeManyOneReducible_threeSAT_canonicalExactThreeCover.trans
      polyTimeManyOneReducible_canonicalExactThreeCover_subcubicBipartiteNoK2P3Packing)

/-- `subcubicBipartiteInducedP3PackingLanguage` is unconditionally $\mathrm{NP}$-hard. -/
theorem subcubicBipartiteInducedP3PackingLanguage_isNPHard :
    IsNPHard encodeInducedP3Packing subcubicBipartiteInducedP3PackingLanguage :=
  subcubicBipartiteNoK2P3PackingLanguage_isNPHard.of_manyOneReducible
    polyTimeManyOneReducible_subcubicBipartiteNoK2P3Packing_subcubicBipartiteInducedP3Packing

/-- `subcubicBipartiteInducedP3PackingLanguage` is unconditionally $\mathrm{NP}$-complete. -/
theorem subcubicBipartiteInducedP3PackingLanguage_isNPComplete :
    IsNPComplete encodeInducedP3Packing subcubicBipartiteInducedP3PackingLanguage :=
  subcubicBipartiteNoK2P3PackingLanguage_isNPComplete.of_manyOneReducible
    subcubicBipartiteInducedP3PackingLanguage_inNP
    polyTimeManyOneReducible_subcubicBipartiteNoK2P3Packing_subcubicBipartiteInducedP3Packing

/-- `inducedP3PackingLanguage` is unconditionally $\mathrm{NP}$-hard. -/
theorem inducedP3PackingLanguage_isNPHard :
    IsNPHard encodeInducedP3Packing inducedP3PackingLanguage :=
  subcubicBipartiteInducedP3PackingLanguage_isNPHard.of_manyOneReducible
    polyTimeManyOneReducible_subcubicBipartiteInducedP3Packing_inducedP3Packing

/-- `inducedP3PackingLanguage` is unconditionally $\mathrm{NP}$-complete. -/
theorem inducedP3PackingLanguage_isNPComplete :
    IsNPComplete encodeInducedP3Packing inducedP3PackingLanguage :=
  subcubicBipartiteInducedP3PackingLanguage_isNPComplete.of_manyOneReducible
    inducedP3PackingLanguage_inNP
    polyTimeManyOneReducible_subcubicBipartiteInducedP3Packing_inducedP3Packing

end Computability
