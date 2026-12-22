module

public import PaperLib.Computability.Complexity.ThreePartition.Reduction

import PaperLib.Computability.Complexity.ExactThreeCover.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Computability and Strong $\mathrm{NP}$-Completeness of $3$-Partition

Establishes deterministic polynomial-time computability of the Garey–Johnson reduction
`Computability.exactThreeCoverToThreePartition` under
`(encodeExactThreeCover, encodeUnaryThreePartition)`, composes it with the polynomial-time
reduction from `threeSATLanguage` to `exactThreeCoverLanguage`, and concludes strong
$\mathrm{NP}$-hardness (`Computability.isStronglyNPHard_threePartition`), strong
$\mathrm{NP}$-completeness (`Computability.threePartitionLanguage_isStronglyNPComplete`), and
unconditional $\mathrm{NP}$-completeness under both unary and binary encodings
(`Computability.threePartitionLanguage_isNPComplete_unary`,
`Computability.threePartitionLanguage_isNPComplete_binary`).

## Main declarations

- **Parameter, item, & regime extractors**: `Computability.computableInPolyTime_x3cElemDeg`,
  `Computability.computableInPolyTime_x3cScale`, `Computability.computableInPolyTime_x3cRadix`,
  `Computability.computableInPolyTime_x3cShift`, `Computability.computableInPolyTime_x3cRho`,
  `Computability.computableInPolyTime_x3cItemS1`, `Computability.computableInPolyTime_x3cItemS0`,
  `Computability.computableInPolyTime_x3cItemE1`, `Computability.computableInPolyTime_x3cItemE0`,
  `Computability.computableInPolyTime_x3cItemL`, `Computability.computableInPolyTime_x3cItemR`,
  `Computability.computableInPolyTime_x3cIsYesTrivial`,
  `Computability.computableInPolyTime_x3cIsCoreRegime`.
- **Reduction & strong $\mathrm{NP}$-completeness**:
  `Computability.computableInPolyTime_exactThreeCoverToThreePartition`,
  `Computability.polyTimeManyOneReducible_exactThreeCover_threePartition`,
  `Computability.polyTimeManyOneReducible_threeSAT_threePartition`,
  `Computability.isStronglyNPHard_threePartition`,
  `Computability.threePartitionLanguage_isStronglyNPComplete`,
  `Computability.threePartitionLanguage_isNPComplete_unary`,
  `Computability.threePartitionLanguage_isNPComplete_binary`.

## References

* Keramat Hasani, Frank Werner, *Parallel Machine Scheduling with a Singler Server and
  Loading-Unloading Operations*, arXiv:2608.12087 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma pnat [Finite αΓ] (n : ℕ) :
    ComputableInPolyTime ea unaryUnit (fun _ ↦ n) := computableInPolyTime_const ea unaryUnit n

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

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma ppow [Finite αΓ] {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ∀ n : ℕ, ComputableInPolyTime ea unaryUnit (fun x ↦ f x ^ n)
  | 0 => (pnat 1).of_eq fun _ ↦ rfl
  | n + 1 => (pmul (ppow hf n) hf).of_eq fun _ ↦ rfl
end LocalCombinators

/-! ### Section 1: Polynomial-Time Computability of Garey–Johnson Parameters and Weights -/

/-- Element occurrence degree `(J, u) ↦ x3cElemDeg J u` is computable in polynomial time. -/
theorem computableInPolyTime_x3cElemDeg :
    ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit
      (fun p ↦ x3cElemDeg p.1 p.2) := by
  let encP := encodeProdList encodeExactThreeCover unaryUnit
  let encPK := encodeProdList encP unaryUnit
  have hbound : ComputableInPolyTime encP unaryUnit
      (fun p : ExactThreeCoverInstance × ℕ ↦ p.1.triples.length) :=
    pfst.comp computableInPolyTime_numTriples_exactThreeCover
  have hJK : ComputableInPolyTime encPK encP
      (fun q : (ExactThreeCoverInstance × ℕ) × ℕ ↦ (q.1.1, q.2)) :=
    (pfst.comp pfst).prodMk psnd
  have ha1 := hJK.comp computableInPolyTime_tripleA1
  have ha2 := hJK.comp computableInPolyTime_tripleA2
  have ha3 := hJK.comp computableInPolyTime_tripleA3
  have hu : ComputableInPolyTime encPK unaryUnit
      (fun q : (ExactThreeCoverInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hpred := (peq ha1 hu).or ((peq ha2 hu).or (peq ha3 hu))
  refine (hbound.count_lt hpred).of_eq fun ⟨J, u⟩ ↦ ?_
  rw [x3cElemDeg_def]
  congr 1

/-- Index scale `J ↦ x3cScale J` is computable in polynomial time. -/
theorem computableInPolyTime_x3cScale :
    ComputableInPolyTime encodeExactThreeCover unaryUnit x3cScale :=
  padd (padd computableInPolyTime_numElts_exactThreeCover
    computableInPolyTime_numTriples_exactThreeCover) (pnat 4)

/-- Zero-carry radix `J ↦ x3cRadix J` is computable in polynomial time. -/
theorem computableInPolyTime_x3cRadix :
    ComputableInPolyTime encodeExactThreeCover unaryUnit x3cRadix :=
  pmul (pnat 8) computableInPolyTime_x3cScale

/-- Uniform weight shift `J ↦ x3cShift J` is computable in polynomial time. -/
theorem computableInPolyTime_x3cShift :
    ComputableInPolyTime encodeExactThreeCover unaryUnit x3cShift :=
  padd (pmul (pnat 4) (ppow computableInPolyTime_x3cRadix 5)) (pnat 1)

/-- Cyclic 4-cycle offset `r ↦ x3cRho r` is computable in polynomial time. -/
theorem computableInPolyTime_x3cRho :
    ComputableInPolyTime unaryUnit unaryUnit x3cRho :=
  let hid := computableInPolyTime_id unaryUnit
  (ComputableInPolyTime.ite (peq hid (pnat 0)) (pnat 0)
    (ComputableInPolyTime.ite (peq hid (pnat 1)) (pnat 3)
      (ComputableInPolyTime.ite (peq hid (pnat 2)) (pnat 2) (pnat 1)))).of_eq fun r ↦ by
    simp [x3cRho_def]

/-- Active-triple token weight `J ↦ x3cItemS1 J` is computable in polynomial time. -/
theorem computableInPolyTime_x3cItemS1 :
    ComputableInPolyTime encodeExactThreeCover unaryUnit x3cItemS1 :=
  psub (padd (padd computableInPolyTime_x3cShift (pnat 1))
    (ppow computableInPolyTime_x3cRadix 4))
    (pmul (pnat 3) (ppow computableInPolyTime_x3cRadix 3))

/-- Inactive-triple token weight `J ↦ x3cItemS0 J` is computable in polynomial time. -/
theorem computableInPolyTime_x3cItemS0 :
    ComputableInPolyTime encodeExactThreeCover unaryUnit x3cItemS0 :=
  padd (padd computableInPolyTime_x3cShift (pnat 1)) (ppow computableInPolyTime_x3cRadix 4)

/-- Covered-element token weight `(J, u) ↦ x3cItemE1 J u` is computable in polynomial time. -/
theorem computableInPolyTime_x3cItemE1 :
    ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit
      (fun p ↦ x3cItemE1 p.1 p.2) :=
  let hM := pfst.comp computableInPolyTime_x3cShift
  let hW := pfst.comp computableInPolyTime_x3cRadix
  padd (padd (padd hM (pmul (padd psnd (pnat 1)) hW)) (ppow hW 3)) (ppow hW 4)

/-- Uncovered-element token weight `(J, u) ↦ x3cItemE0 J u` is computable in polynomial time. -/
theorem computableInPolyTime_x3cItemE0 :
    ComputableInPolyTime (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit
      (fun p ↦ x3cItemE0 p.1 p.2) :=
  let hM := pfst.comp computableInPolyTime_x3cShift
  let hW := pfst.comp computableInPolyTime_x3cRadix
  padd (padd hM (pmul (padd psnd (pnat 1)) hW)) (ppow hW 4)

/-- Left connector weight `((J, k), r) ↦ x3cItemL J k r` is computable in polynomial time. -/
theorem computableInPolyTime_x3cItemL :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit) unaryUnit
      (fun q ↦ x3cItemL q.1.1 q.1.2 q.2) :=
  let hM := (pfst.comp pfst).comp computableInPolyTime_x3cShift
  let hW := (pfst.comp pfst).comp computableInPolyTime_x3cRadix
  let hk := pfst.comp psnd
  padd (padd (padd hM (pmul (padd hk (pnat 1)) (ppow hW 2)))
    (pmul (psnd.comp computableInPolyTime_x3cRho) (ppow hW 3))) (ppow hW 4)

/-- Right receptor weight `((J, k), r) ↦ x3cItemR J k r` is computable in polynomial time. -/
theorem computableInPolyTime_x3cItemR :
    ComputableInPolyTime
      (encodeProdList (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit) unaryUnit
      (fun q ↦ x3cItemR q.1.1 q.1.2 q.2) := by
  let encQ := encodeProdList (encodeProdList encodeExactThreeCover unaryUnit) unaryUnit
  have hM : ComputableInPolyTime encQ unaryUnit (fun q ↦ x3cShift q.1.1) :=
    (pfst.comp pfst).comp computableInPolyTime_x3cShift
  have hW : ComputableInPolyTime encQ unaryUnit (fun q ↦ x3cRadix q.1.1) :=
    (pfst.comp pfst).comp computableInPolyTime_x3cRadix
  have hk : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hbase : ComputableInPolyTime encQ unaryUnit
      (fun q ↦ (q.1.2 + 1) * x3cRadix q.1.1 ^ 2 + 2 * x3cRadix q.1.1 ^ 4) :=
    padd (pmul (padd hk (pnat 1)) (ppow hW 2)) (pmul (pnat 2) (ppow hW 4))
  have h0 : ComputableInPolyTime encQ unaryUnit
      (fun q ↦ x3cShift q.1.1 -
        (1 + ((q.1.2 + 1) * x3cRadix q.1.1 ^ 2 + 2 * x3cRadix q.1.1 ^ 4))) :=
    psub hM (padd (pnat 1) hbase)
  have h1 : ComputableInPolyTime encQ unaryUnit
      (fun q ↦ x3cShift q.1.1 -
        (((tripleA1 q.1.1 q.1.2 + 1) * x3cRadix q.1.1 +
          ((q.1.2 + 1) * x3cRadix q.1.1 ^ 2 + 2 * x3cRadix q.1.1 ^ 4)) +
          3 * x3cRadix q.1.1 ^ 3)) :=
    psub hM (padd (padd (pmul (padd (pfst.comp computableInPolyTime_tripleA1) (pnat 1)) hW)
      hbase) (pmul (pnat 3) (ppow hW 3)))
  have h2 : ComputableInPolyTime encQ unaryUnit
      (fun q ↦ x3cShift q.1.1 -
        (((tripleA2 q.1.1 q.1.2 + 1) * x3cRadix q.1.1 +
          ((q.1.2 + 1) * x3cRadix q.1.1 ^ 2 + 2 * x3cRadix q.1.1 ^ 4)) +
          2 * x3cRadix q.1.1 ^ 3)) :=
    psub hM (padd (padd (pmul (padd (pfst.comp computableInPolyTime_tripleA2) (pnat 1)) hW)
      hbase) (pmul (pnat 2) (ppow hW 3)))
  have h3 : ComputableInPolyTime encQ unaryUnit
      (fun q ↦ x3cShift q.1.1 -
        (((tripleA3 q.1.1 q.1.2 + 1) * x3cRadix q.1.1 +
          ((q.1.2 + 1) * x3cRadix q.1.1 ^ 2 + 2 * x3cRadix q.1.1 ^ 4)) +
          x3cRadix q.1.1 ^ 3)) :=
    psub hM (padd (padd (pmul (padd (pfst.comp computableInPolyTime_tripleA3) (pnat 1)) hW)
      hbase) (ppow hW 3))
  refine (ComputableInPolyTime.ite (peq psnd (pnat 0)) h0
    (ComputableInPolyTime.ite (peq psnd (pnat 1)) h1
      (ComputableInPolyTime.ite (peq psnd (pnat 2)) h2 h3))).of_eq fun ⟨⟨J, k⟩, r⟩ ↦ ?_
  rw [x3cItemR_def]
  simp only [decide_eq_true_eq]
  generalize x3cShift J = M, x3cRadix J = W
  split_ifs <;> congr 1 <;> ring

/-- Trivial-yes regime test `J ↦ x3cIsYesTrivial J` is computable in polynomial time. -/
theorem computableInPolyTime_x3cIsYesTrivial :
    ComputableInPolyTime encodeExactThreeCover encodeBool x3cIsYesTrivial :=
  computableInPolyTime_isWellFormed_exactThreeCover.and
    (peq computableInPolyTime_numElts_exactThreeCover (pnat 0))

/-- Core-regime test `J ↦ x3cIsCoreRegime J` is computable in polynomial time. -/
theorem computableInPolyTime_x3cIsCoreRegime :
    ComputableInPolyTime encodeExactThreeCover encodeBool x3cIsCoreRegime :=
  let hwf := computableInPolyTime_isWellFormed_exactThreeCover
  let hne := (peq computableInPolyTime_numElts_exactThreeCover (pnat 0)).not
  let hqt := ((pdiv computableInPolyTime_numElts_exactThreeCover (pnat 3)).prodMk
    computableInPolyTime_numTriples_exactThreeCover).comp computableInPolyTime_le_unary
  let hall := computableInPolyTime_numElts_exactThreeCover.forall_lt
    (((pnat 1).prodMk computableInPolyTime_x3cElemDeg).comp computableInPolyTime_le_unary)
  ((hwf.and hne).and hqt).and hall

/-! ### Section 2: Polynomial-Time Reduction and Strong $\mathrm{NP}$-Completeness -/

/-- The Garey–Johnson reduction `exactThreeCoverToThreePartition` is computable in polynomial time
under `(encodeExactThreeCover, encodeUnaryThreePartition)`. -/
theorem computableInPolyTime_exactThreeCoverToThreePartition :
    ComputableInPolyTime encodeExactThreeCover encodeUnaryThreePartition
      exactThreeCoverToThreePartition := by
  let encP := encodeProdList encodeExactThreeCover unaryUnit
  let eid := (id : List Bool → List Bool)
  have hn := computableInPolyTime_numElts_exactThreeCover
  have ht := computableInPolyTime_numTriples_exactThreeCover
  have hq : ComputableInPolyTime encodeExactThreeCover unaryUnit (fun J ↦ J.numElts / 3) :=
    pdiv hn (pnat 3)
  have hmPart : ComputableInPolyTime encodeExactThreeCover eid
      (fun J ↦ encodeUnaryNat (4 * J.triples.length)) :=
    (pmul (pnat 4) ht).comp computableInPolyTime_encodeUnaryNat
  have hBPart : ComputableInPolyTime encodeExactThreeCover eid
      (fun J ↦ encodeUnaryNat (3 * x3cShift J)) :=
    (pmul (pnat 3) computableInPolyTime_x3cShift).comp computableInPolyTime_encodeUnaryNat
  have hS1Part : ComputableInPolyTime encodeExactThreeCover eid
      (fun J ↦ (List.range (J.numElts / 3)).flatMap fun _ ↦ encodeUnaryNat (x3cItemS1 J)) :=
    hq.build_flatMap_bool
      (pfst.comp (computableInPolyTime_x3cItemS1.comp computableInPolyTime_encodeUnaryNat))
  have hS0Part : ComputableInPolyTime encodeExactThreeCover eid
      (fun J ↦ (List.range (J.triples.length - J.numElts / 3)).flatMap fun _ ↦
        encodeUnaryNat (x3cItemS0 J)) :=
    (psub ht hq).build_flatMap_bool
      (pfst.comp (computableInPolyTime_x3cItemS0.comp computableInPolyTime_encodeUnaryNat))
  have hE1Enc : ComputableInPolyTime encP eid (fun p ↦ encodeUnaryNat (x3cItemE1 p.1 p.2)) :=
    computableInPolyTime_x3cItemE1.comp computableInPolyTime_encodeUnaryNat
  have hE0Enc : ComputableInPolyTime encP eid
      (fun p ↦ (List.range (x3cElemDeg p.1 p.2 - 1)).flatMap fun _ ↦
        encodeUnaryNat (x3cItemE0 p.1 p.2)) :=
    (psub computableInPolyTime_x3cElemDeg (pnat 1)).build_flatMap_bool
      (pfst.comp (computableInPolyTime_x3cItemE0.comp computableInPolyTime_encodeUnaryNat))
  have hEPart : ComputableInPolyTime encodeExactThreeCover eid
      (fun J ↦ (List.range J.numElts).flatMap fun u ↦
        encodeUnaryNat (x3cItemE1 J u) ++
          ((List.range (x3cElemDeg J u - 1)).flatMap fun _ ↦
            encodeUnaryNat (x3cItemE0 J u))) :=
    hn.build_flatMap_bool (papp hE1Enc hE0Enc)
  have hL : ∀ r : ℕ, ComputableInPolyTime encP eid
      (fun p ↦ encodeUnaryNat (x3cItemL p.1 p.2 r)) := fun r ↦
    (((computableInPolyTime_id encP).prodMk (pnat r)).comp computableInPolyTime_x3cItemL).comp
      computableInPolyTime_encodeUnaryNat
  have hR : ∀ r : ℕ, ComputableInPolyTime encP eid
      (fun p ↦ encodeUnaryNat (x3cItemR p.1 p.2 r)) := fun r ↦
    (((computableInPolyTime_id encP).prodMk (pnat r)).comp computableInPolyTime_x3cItemR).comp
      computableInPolyTime_encodeUnaryNat
  have hLRPart : ComputableInPolyTime encodeExactThreeCover eid
      (fun J ↦ (List.range J.triples.length).flatMap fun k ↦
        encodeUnaryNat (x3cItemL J k 0) ++ (encodeUnaryNat (x3cItemL J k 1) ++
        (encodeUnaryNat (x3cItemL J k 2) ++ (encodeUnaryNat (x3cItemL J k 3) ++
        (encodeUnaryNat (x3cItemR J k 0) ++ (encodeUnaryNat (x3cItemR J k 1) ++
        (encodeUnaryNat (x3cItemR J k 2) ++ encodeUnaryNat (x3cItemR J k 3)))))))) :=
    ht.build_flatMap_bool
      (papp (hL 0) (papp (hL 1) (papp (hL 2) (papp (hL 3)
        (papp (hR 0) (papp (hR 1) (papp (hR 2) (hR 3))))))))
  have hCore : ComputableInPolyTime encodeExactThreeCover eid
      (fun J ↦ encodeUnaryThreePartition (x3cCoreInstance J)) :=
    (papp hmPart (papp hBPart (papp hS1Part (papp hS0Part (papp hEPart hLRPart))))).of_eq
      fun J ↦ (encodeUnaryThreePartition_x3cCoreInstance J).symm
  refine (ComputableInPolyTime.ite computableInPolyTime_x3cIsYesTrivial
    (pconst (eb := eid) (encodeUnaryThreePartition yesWitnessThreePartition))
    (ComputableInPolyTime.ite computableInPolyTime_x3cIsCoreRegime hCore
      (pconst (eb := eid) (encodeUnaryThreePartition noWitnessThreePartition)))).of_encode_eq
    fun J ↦ ?_
  rw [exactThreeCoverToThreePartition_def]
  by_cases h1 : x3cIsYesTrivial J = true
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : x3cIsCoreRegime J = true
    · simp [h2]
    · simp [h2]

/-- `exactThreeCoverLanguage` is polynomial-time many-one reducible to `threePartitionLanguage`
under `(encodeExactThreeCover, encodeUnaryThreePartition)`. -/
theorem polyTimeManyOneReducible_exactThreeCover_threePartition :
    PolyTimeManyOneReducible encodeExactThreeCover encodeUnaryThreePartition
      exactThreeCoverLanguage threePartitionLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨exactThreeCoverToThreePartition, computableInPolyTime_exactThreeCoverToThreePartition,
      fun J ↦ (exactThreeCoverToThreePartition_mem_iff J).symm⟩

/-- `threeSATLanguage` is polynomial-time many-one reducible to `threePartitionLanguage` under
`(encodeThreeSAT, encodeUnaryThreePartition)`. -/
theorem polyTimeManyOneReducible_threeSAT_threePartition :
    PolyTimeManyOneReducible encodeThreeSAT encodeUnaryThreePartition
      threeSATLanguage threePartitionLanguage :=
  polyTimeManyOneReducible_threeSAT_exactThreeCover.trans
    polyTimeManyOneReducible_exactThreeCover_threePartition

/-- `threePartitionLanguage` is strongly $\mathrm{NP}$-hard under
`encodeUnaryThreePartition`. -/
theorem isStronglyNPHard_threePartition :
    IsStronglyNPHard encodeUnaryThreePartition threePartitionLanguage :=
  IsStronglyNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_threePartition

/-- `threePartitionLanguage` is strongly $\mathrm{NP}$-complete relative to
`(encodeBinaryThreePartition, encodeUnaryThreePartition)`. -/
theorem threePartitionLanguage_isStronglyNPComplete :
    IsStronglyNPComplete encodeBinaryThreePartition encodeUnaryThreePartition
      threePartitionLanguage :=
  IsStronglyNPComplete.of_threeSAT_reducible threePartitionLanguage_inNP_binary
    polyTimeManyOneReducible_threeSAT_threePartition

/-- `threePartitionLanguage` is $\mathrm{NP}$-complete under the unary encoding
`encodeUnaryThreePartition`. -/
theorem threePartitionLanguage_isNPComplete_unary :
    IsNPComplete encodeUnaryThreePartition threePartitionLanguage :=
  threePartitionLanguage_isStronglyNPComplete.isNPComplete_unary
    computableInPolyTime_unaryToBinary_threePartition

/-- `threePartitionLanguage` is $\mathrm{NP}$-complete under the binary encoding
`encodeBinaryThreePartition`. -/
theorem threePartitionLanguage_isNPComplete_binary :
    IsNPComplete encodeBinaryThreePartition threePartitionLanguage :=
  threePartitionLanguage_isStronglyNPComplete.isNPComplete_binary
    computableInPolyTime_unaryToBinary_threePartition
    polyTimeManyOneReducible_threeSAT_threePartition

end Computability
