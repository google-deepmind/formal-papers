module

public import PaperLib.Computability.Complexity.IndependentSet

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Canonical Set Cover, Optimization Value, $\mathrm{NP}$ Membership, and $\mathrm{NP}$-Completeness

Formalizes the canonical finite Set Cover optimization and decision problems
(`Computability.SetCoverInstance`, `Computability.SetCoverDecisionInstance`,
`Computability.setCoverLanguage`) over finite-alphabet list encodings
(`Computability.encodeSetCover`, `Computability.encodeSetCoverDecision`), establishes the basic
combinatorial API for covers, coverability, and minimum cover cardinality
(`Computability.SetCoverInstance.minCoverSize`), proves polynomial-time token and incidence
extraction together with `Computability.setCoverLanguage_inNP`, and constructs a polynomial-time
Karp reduction from `Computability.independentSetLanguage` via vertex-cover complementation
(`Computability.independentSetToSetCover`) to prove unconditional $\mathrm{NP}$-completeness
(`Computability.setCoverLanguage_isNPComplete`) strictly under standard Lean axioms.

## Main declarations

- **Canonical Set Cover carrier & optimization API**:
  `Computability.SetCoverInstance`, `Computability.SetCoverInstance.IsCover`,
  `Computability.SetCoverInstance.IsCoverable`, `Computability.SetCoverInstance.minCoverSize`,
  `Computability.SetCoverInstance.minCoverSize_le_card`,
  `Computability.SetCoverInstance.exists_isCover_card_eq_minCoverSize`,
  `Computability.SetCoverInstance.minCoverSize_eq_zero_of_not_isCoverable`.
- **Canonical encodings & polynomial-time extractors**:
  `Computability.encodeSetCover`, `Computability.encodeSetCover_injective`,
  `Computability.length_encodeSetCover`, `Computability.SetCoverDecisionInstance`,
  `Computability.encodeSetCoverDecision`, `Computability.encodeSetCoverDecision_injective`,
  `Computability.computableInPolyTime_numElems_setCover`,
  `Computability.computableInPolyTime_numSets_setCover`,
  `Computability.computableInPolyTime_bits_setCover`,
  `Computability.computableInPolyTime_mem_setCover`.
- **Decision language, $\mathrm{NP}$ membership, & unconditional $\mathrm{NP}$-completeness**:
  `Computability.setCoverLanguage`, `Computability.mem_setCoverLanguage_iff_isCoverable_and_le`,
  `Computability.setCoverLanguage_inNP`, `Computability.independentSetToSetCover`,
  `Computability.independentSetToSetCover_mem_iff`,
  `Computability.computableInPolyTime_independentSetToSetCover`,
  `Computability.polyTimeManyOneReducible_independentSet_setCover`,
  `Computability.polyTimeManyOneReducible_threeSAT_setCover`,
  `Computability.setCoverLanguage_isNPHard`, `Computability.setCoverLanguage_isNPComplete`.
- **Base-case & sharpness witnesses**:
  `Computability.yesWitnessSetCover`, `Computability.noWitnessSetCover`,
  `Computability.uncoverableWitnessSetCover`,
  `Computability.exists_mem_and_not_mem_setCoverLanguage`.
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Canonical Set Cover Carrier and Minimum Cover Cardinality -/

/-- Canonical finite Set Cover instance on ground universe `Fin numElems` with `numSets` candidate
subsets indexed by `Fin numSets`. -/
@[ext]
structure SetCoverInstance where
  /-- Number of ground elements `N'`. -/
  numElems : ℕ
  /-- Number of candidate sets `M'`. -/
  numSets : ℕ
  /-- Subset of `Fin numElems` covered by each candidate set `j : Fin numSets`. -/
  sets : Fin numSets → Finset (Fin numElems)

namespace SetCoverInstance

/-- `C : Finset (Fin H.numSets)` is a valid set cover of `H` if every ground element
`v : Fin H.numElems` belongs to `H.sets j` for some `j ∈ C`. -/
def IsCover (H : SetCoverInstance) (C : Finset (Fin H.numSets)) : Prop :=
  ∀ v : Fin H.numElems, ∃ j ∈ C, v ∈ H.sets j

lemma isCover_def (H : SetCoverInstance) (C : Finset (Fin H.numSets)) :
    H.IsCover C = (∀ v : Fin H.numElems, ∃ j ∈ C, v ∈ H.sets j) := rfl

@[simp, grind =]
lemma isCover_iff {H : SetCoverInstance} {C : Finset (Fin H.numSets)} :
    H.IsCover C ↔ ∀ v : Fin H.numElems, ∃ j ∈ C, v ∈ H.sets j := Iff.rfl

instance instDecidablePredIsCover (H : SetCoverInstance) : DecidablePred H.IsCover :=
  fun _ ↦ inferInstanceAs (Decidable (∀ v : Fin H.numElems, ∃ j ∈ _, v ∈ H.sets j))

/-- Monotonicity of `IsCover` under superset inclusion. -/
theorem IsCover.mono {H : SetCoverInstance} {C₁ C₂ : Finset (Fin H.numSets)}
    (h₁ : H.IsCover C₁) (hsub : C₁ ⊆ C₂) : H.IsCover C₂ :=
  fun v ↦ let ⟨j, hj, hv⟩ := h₁ v; ⟨j, hsub hj, hv⟩

/-- `H` is coverable if at least one subset of `Fin H.numSets` covers `Fin H.numElems`. -/
def IsCoverable (H : SetCoverInstance) : Prop :=
  ∃ C : Finset (Fin H.numSets), H.IsCover C

lemma isCoverable_def (H : SetCoverInstance) :
    H.IsCoverable = (∃ C : Finset (Fin H.numSets), H.IsCover C) := rfl

@[simp, grind =]
lemma isCoverable_iff {H : SetCoverInstance} :
    H.IsCoverable ↔ ∃ C : Finset (Fin H.numSets), H.IsCover C := Iff.rfl

/-- `H` is coverable if and only if the full family `Finset.univ` is a cover of `H`. -/
theorem isCoverable_iff_isCover_univ (H : SetCoverInstance) :
    H.IsCoverable ↔ H.IsCover Finset.univ :=
  ⟨fun ⟨_, hC⟩ ↦ hC.mono (Finset.subset_univ _), fun h ↦ ⟨Finset.univ, h⟩⟩

instance instDecidableIsCoverable (H : SetCoverInstance) : Decidable H.IsCoverable :=
  decidable_of_iff' _ H.isCoverable_iff_isCover_univ

/-- Minimum cardinality $|\mathrm{OPT}(H)|$ of a set cover of `H` (taking value `0` if `H` is not
coverable). -/
noncomputable def minCoverSize (H : SetCoverInstance) : ℕ :=
  sInf {k : ℕ | ∃ C : Finset (Fin H.numSets), H.IsCover C ∧ C.card = k}

lemma minCoverSize_def (H : SetCoverInstance) :
    H.minCoverSize = sInf {k : ℕ | ∃ C : Finset (Fin H.numSets), H.IsCover C ∧ C.card = k} := rfl

/-- Every valid set cover `C` of `H` has cardinality at least `H.minCoverSize`. -/
theorem minCoverSize_le_card {H : SetCoverInstance} {C : Finset (Fin H.numSets)}
    (hC : H.IsCover C) : H.minCoverSize ≤ C.card :=
  Nat.sInf_le ⟨C, hC, rfl⟩

/-- Every coverable instance `H` attains `H.minCoverSize` on some valid set cover `C`. -/
theorem exists_isCover_card_eq_minCoverSize {H : SetCoverInstance} (hcov : H.IsCoverable) :
    ∃ C : Finset (Fin H.numSets), H.IsCover C ∧ C.card = H.minCoverSize :=
  let ⟨C, hC⟩ := hcov
  Nat.sInf_mem (⟨C.card, C, hC, rfl⟩ :
    {k : ℕ | ∃ D : Finset (Fin H.numSets), H.IsCover D ∧ D.card = k}.Nonempty)

/-- On any coverable instance, `H.minCoverSize ≤ H.numSets`. -/
theorem minCoverSize_le_numSets {H : SetCoverInstance} (hcov : H.IsCoverable) :
    H.minCoverSize ≤ H.numSets := by
  have huniv : H.IsCover Finset.univ := H.isCoverable_iff_isCover_univ.mp hcov
  exact (H.minCoverSize_le_card huniv).trans_eq (by simp)

/-- When `H` is not coverable, `H.minCoverSize = 0` by `Nat.sInf_empty`. -/
theorem minCoverSize_eq_zero_of_not_isCoverable {H : SetCoverInstance} (h : ¬ H.IsCoverable) :
    H.minCoverSize = 0 := by
  have hemp : {k : ℕ | ∃ C : Finset (Fin H.numSets), H.IsCover C ∧ C.card = k} = ∅ := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨C, hC, _⟩; exact h ⟨C, hC⟩
  rw [minCoverSize_def, hemp, Nat.sInf_empty]

/-- If `H` is coverable and `1 ≤ H.numElems`, then `1 ≤ H.minCoverSize`. -/
theorem one_le_minCoverSize {H : SetCoverInstance} (hcov : H.IsCoverable)
    (hne : 1 ≤ H.numElems) : 1 ≤ H.minCoverSize := by
  obtain ⟨C, hC, hcard⟩ := H.exists_isCover_card_eq_minCoverSize hcov
  obtain ⟨j, hj, _⟩ := hC ⟨0, hne⟩
  rw [← hcard]
  exact Finset.card_pos.mpr ⟨j, hj⟩

end SetCoverInstance

/-! ### Section 2: Row-Major Encoding and Polynomial-Time Extractors -/

/-- Row-major incidence bit-string of `H : SetCoverInstance` of length `H.numSets * H.numElems`,
listing for each `j : Fin H.numSets` and `v : Fin H.numElems` whether `v ∈ H.sets j`. -/
def setCoverBits (H : SetCoverInstance) : List Bool :=
  (List.finRange H.numSets).flatMap fun j ↦
    (List.finRange H.numElems).map fun v ↦ decide (v ∈ H.sets j)

lemma setCoverBits_def (H : SetCoverInstance) :
    setCoverBits H =
      ((List.finRange H.numSets).flatMap fun j ↦
        (List.finRange H.numElems).map fun v ↦ decide (v ∈ H.sets j)) := rfl

@[simp, grind =]
lemma length_setCoverBits (H : SetCoverInstance) :
    (setCoverBits H).length = H.numSets * H.numElems := by
  rw [setCoverBits_def, List.length_flatMap]
  simp [List.map_const']

private lemma getElem?_flatMap_const_sc {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const_sc hf as k j hj

/-- Indexed bit lookup in `setCoverBits H`: entry `j * H.numElems + v` equals
`decide (v ∈ H.sets j)`. -/
theorem setCoverBits_getD_entry (H : SetCoverInstance) (j : Fin H.numSets)
    (v : Fin H.numElems) :
    (setCoverBits H).getD (j.val * H.numElems + v.val) false = decide (v ∈ H.sets j) := by
  rw [List.getD_eq_getElem?_getD, setCoverBits_def]
  rw [getElem?_flatMap_const_sc (m := H.numElems) (fun _ ↦ by simp) _ j.val v.val v.isLt]
  simp [j.isLt, v.isLt]

/-- Canonical finite-alphabet encoding of `H : SetCoverInstance`, pairing `(H.numElems, H.numSets)`
in unary with the row-major incidence bit-string `setCoverBits H`. -/
def encodeSetCover (H : SetCoverInstance) : List ((Unit ⊕ Unit) ⊕ Bool) :=
  encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
    ((H.numElems, H.numSets), setCoverBits H)

lemma encodeSetCover_def (H : SetCoverInstance) :
    encodeSetCover H =
      encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool)
        ((H.numElems, H.numSets), setCoverBits H) := rfl

@[simp, grind =]
lemma length_encodeSetCover (H : SetCoverInstance) :
    (encodeSetCover H).length = H.numElems + H.numSets + H.numSets * H.numElems := by
  simp [encodeSetCover_def, Nat.add_assoc]

private lemma prodList_injective {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    (hea : Function.Injective ea) (heb : Function.Injective eb) :
    Function.Injective (encodeProdList ea eb) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  have ha : ea a₁ = ea a₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hb : eb b₁ = eb b₂ := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeProdList_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (hea ha) (heb hb)

private lemma unaryUnit_injective : Function.Injective unaryUnit := fun _ _ h ↦ by
  simpa [unaryUnit_def] using congrArg List.length h

private lemma unaryProd_injective :
    Function.Injective (encodeProdList unaryUnit unaryUnit) :=
  prodList_injective unaryUnit_injective unaryUnit_injective

/-- `encodeSetCover` is injective on `SetCoverInstance`. -/
theorem encodeSetCover_injective : Function.Injective encodeSetCover := by
  intro H₁ H₂ h
  have hpair := prodList_injective unaryProd_injective Function.injective_id h
  injection hpair with hdims hbits
  injection hdims with hn hm
  cases H₁ with | mk n₁ m₁ s₁ =>
  cases H₂ with | mk n₂ m₂ s₂ =>
  dsimp only at hn hm hbits
  subst hn; subst hm
  congr
  funext j
  ext v
  have hent₁ := setCoverBits_getD_entry ⟨n₁, m₁, s₁⟩ j v
  have hent₂ := setCoverBits_getD_entry ⟨n₁, m₁, s₂⟩ j v
  rw [hbits] at hent₁
  exact decide_eq_decide.mp (hent₁.symm.trans hent₂)

/-- Canonical carrier for the Set Cover decision problem: a `SetCoverInstance` paired with a unary
target cover budget `k : ℕ`. -/
abbrev SetCoverDecisionInstance : Type := SetCoverInstance × ℕ

/-- Canonical encoding of `(H, k) : SetCoverDecisionInstance`. -/
def encodeSetCoverDecision : SetCoverDecisionInstance → List (((Unit ⊕ Unit) ⊕ Bool) ⊕ Unit) :=
  encodeProdList encodeSetCover unaryUnit

lemma encodeSetCoverDecision_def (I : SetCoverDecisionInstance) :
    encodeSetCoverDecision I = encodeProdList encodeSetCover unaryUnit I := rfl

@[simp, grind =]
lemma length_encodeSetCoverDecision (I : SetCoverDecisionInstance) :
    (encodeSetCoverDecision I).length =
      I.1.numElems + I.1.numSets + I.1.numSets * I.1.numElems + I.2 := by
  simp [encodeSetCoverDecision_def]

/-- `encodeSetCoverDecision` is injective on `SetCoverDecisionInstance`. -/
theorem encodeSetCoverDecision_injective : Function.Injective encodeSetCoverDecision :=
  prodList_injective encodeSetCover_injective fun _ _ h ↦ by
    simpa [unaryUnit_def] using congrArg List.length h

section PolyExtractors

private lemma rawPair_setCover :
    ComputableInPolyTime encodeSetCover
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      (fun H : SetCoverInstance ↦ ((H.numElems, H.numSets), setCoverBits H)) :=
  (computableInPolyTime_id
    (id : List ((Unit ⊕ Unit) ⊕ Bool) → List ((Unit ⊕ Unit) ⊕ Bool))).reencode fun _ ↦ rfl

/-- Extracting `H.numElems` in unary from `encodeSetCover H` is computable in polynomial time. -/
theorem computableInPolyTime_numElems_setCover :
    ComputableInPolyTime encodeSetCover unaryUnit SetCoverInstance.numElems :=
  (rawPair_setCover.comp
    (computableInPolyTime_fst (encodeProdList unaryUnit unaryUnit)
      (id : List Bool → List Bool))).comp
    (computableInPolyTime_fst unaryUnit unaryUnit)

/-- Extracting `H.numSets` in unary from `encodeSetCover H` is computable in polynomial time. -/
theorem computableInPolyTime_numSets_setCover :
    ComputableInPolyTime encodeSetCover unaryUnit SetCoverInstance.numSets :=
  (rawPair_setCover.comp
    (computableInPolyTime_fst (encodeProdList unaryUnit unaryUnit)
      (id : List Bool → List Bool))).comp
    (computableInPolyTime_snd unaryUnit unaryUnit)

/-- Extracting the row-major incidence bit-string `setCoverBits H` from `encodeSetCover H` is
computable in polynomial time. -/
theorem computableInPolyTime_bits_setCover :
    ComputableInPolyTime encodeSetCover (id : List Bool → List Bool) setCoverBits :=
  rawPair_setCover.comp
    (computableInPolyTime_snd (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))

/-- Testing incidence `(H, j, v) ↦ decide (j < H.numSets ∧ v < H.numElems ∧ ...)` via
`(setCoverBits H).getD (j * H.numElems + v) false` is computable in polynomial time. -/
theorem computableInPolyTime_mem_setCover :
    ComputableInPolyTime (encodeProdList (encodeProdList encodeSetCover unaryUnit) unaryUnit)
      encodeBool
      (fun q : (SetCoverInstance × ℕ) × ℕ ↦
        decide (q.1.2 < q.1.1.numSets) &&
          (decide (q.2 < q.1.1.numElems) &&
            (setCoverBits q.1.1).getD (q.1.2 * q.1.1.numElems + q.2) false)) := by
  let enc1 := encodeProdList encodeSetCover unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hH : ComputableInPolyTime enc2 encodeSetCover
      (fun q : (SetCoverInstance × ℕ) × ℕ ↦ q.1.1) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst encodeSetCover unaryUnit)
  have hj : ComputableInPolyTime enc2 unaryUnit
      (fun q : (SetCoverInstance × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_snd encodeSetCover unaryUnit)
  have hv : ComputableInPolyTime enc2 unaryUnit
      (fun q : (SetCoverInstance × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd enc1 unaryUnit
  have hn := hH.comp computableInPolyTime_numElems_setCover
  have hm := hH.comp computableInPolyTime_numSets_setCover
  have hbits := hH.comp computableInPolyTime_bits_setCover
  have hjlt := (hj.prodMk hm).comp computableInPolyTime_lt_unary
  have hvlt := (hv.prodMk hn).comp computableInPolyTime_lt_unary
  have hidx := (((hj.prodMk hn).comp computableInPolyTime_mul_unary).prodMk hv).comp
    computableInPolyTime_add_unary
  have hbit := (hbits.prodMk hidx).comp computableInPolyTime_list_getD
  exact hjlt.and (hvlt.and hbit)

end PolyExtractors

/-! ### Section 3: Set Cover Decision Language, `NP` Membership, and `NP`-Completeness -/

/-- Canonical Set Cover decision language: pairs `(H, k)` where `H` admits a valid set cover of
cardinality at most `k`. -/
def setCoverLanguage : Set SetCoverDecisionInstance :=
  {I | ∃ C : Finset (Fin I.1.numSets), I.1.IsCover C ∧ C.card ≤ I.2}

lemma setCoverLanguage_def :
    setCoverLanguage =
      {I : SetCoverDecisionInstance |
        ∃ C : Finset (Fin I.1.numSets), I.1.IsCover C ∧ C.card ≤ I.2} := rfl

@[simp, grind =]
lemma mem_setCoverLanguage_iff {I : SetCoverDecisionInstance} :
    I ∈ setCoverLanguage ↔ ∃ C : Finset (Fin I.1.numSets), I.1.IsCover C ∧ C.card ≤ I.2 :=
  Iff.rfl

/-- Characterization of `setCoverLanguage` via coverability and `minCoverSize` (guarding the
unbounded `sInf ∅ = 0` default on uncoverable instances!). -/
theorem mem_setCoverLanguage_iff_isCoverable_and_le (I : SetCoverDecisionInstance) :
    I ∈ setCoverLanguage ↔ I.1.IsCoverable ∧ I.1.minCoverSize ≤ I.2 := by
  constructor
  · rintro ⟨C, hC, hcard⟩
    exact ⟨⟨C, hC⟩, (I.1.minCoverSize_le_card hC).trans hcard⟩
  · rintro ⟨hcov, hle⟩
    obtain ⟨C, hC, hcard⟩ := I.1.exists_isCover_card_eq_minCoverSize hcov
    exact ⟨C, hC, hcard.le.trans hle⟩

private lemma count_range_finset_filter_sc (n : ℕ) (p : Fin n → Bool) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext x; simp
  rw [← hlen]
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  congr 1
  exact List.filter_congr fun u _ ↦ by simp [u.isLt]

/-- `setCoverLanguage` belongs to `InNP encodeSetCoverDecision`. -/
theorem setCoverLanguage_inNP : InNP encodeSetCoverDecision setCoverLanguage := by
  let enc := encodeProdList encodeSetCoverDecision (id : List Bool → List Bool)
  let encV := encodeProdList enc unaryUnit
  let encVJ := encodeProdList encV unaryUnit
  have hI : ComputableInPolyTime enc encodeSetCoverDecision Prod.fst :=
    computableInPolyTime_fst encodeSetCoverDecision (id : List Bool → List Bool)
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool) Prod.snd :=
    computableInPolyTime_snd encodeSetCoverDecision (id : List Bool → List Bool)
  have hH : ComputableInPolyTime enc encodeSetCover (fun p ↦ p.1.1) :=
    hI.comp (computableInPolyTime_fst encodeSetCover unaryUnit)
  have hk : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.2) :=
    hI.comp (computableInPolyTime_snd encodeSetCover unaryUnit)
  have hn : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.numElems) :=
    hH.comp computableInPolyTime_numElems_setCover
  have hm : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.numSets) :=
    hH.comp computableInPolyTime_numSets_setCover
  have hwJ : ComputableInPolyTime (encodeProdList enc unaryUnit) encodeBool
      (fun q : (SetCoverDecisionInstance × List Bool) × ℕ ↦ q.1.2.getD q.2 false) :=
    (((computableInPolyTime_fst enc unaryUnit).comp hw).prodMk
      (computableInPolyTime_snd enc unaryUnit)).comp computableInPolyTime_list_getD
  have hcnt : ComputableInPolyTime enc unaryUnit
      (fun p : SetCoverDecisionInstance × List Bool ↦
        ((List.range p.1.1.numSets).filter (fun j ↦ p.2.getD j false)).length) :=
    hm.count_lt hwJ
  have hchkCard : ComputableInPolyTime enc encodeBool
      (fun p : SetCoverDecisionInstance × List Bool ↦
        decide (((List.range p.1.1.numSets).filter (fun j ↦ p.2.getD j false)).length ≤ p.1.2)) :=
    (hcnt.prodMk hk).comp computableInPolyTime_le_unary
  have hHVJ : ComputableInPolyTime encVJ encodeSetCover (fun q ↦ q.1.1.1.1) :=
    ((computableInPolyTime_fst encV unaryUnit).comp
      (computableInPolyTime_fst enc unaryUnit)).comp hH
  have hwVJ : ComputableInPolyTime encVJ (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    ((computableInPolyTime_fst encV unaryUnit).comp
      (computableInPolyTime_fst enc unaryUnit)).comp hw
  have hvVJ : ComputableInPolyTime encVJ unaryUnit
      (fun q : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst encV unaryUnit).comp (computableInPolyTime_snd enc unaryUnit)
  have hjVJ : ComputableInPolyTime encVJ unaryUnit
      (fun q : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd encV unaryUnit
  have hselJ : ComputableInPolyTime encVJ encodeBool
      (fun q : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦ q.1.1.2.getD q.2 false) :=
    (hwVJ.prodMk hjVJ).comp computableInPolyTime_list_getD
  have hmemJ : ComputableInPolyTime encVJ encodeBool
      (fun q : ((SetCoverDecisionInstance × List Bool) × ℕ) × ℕ ↦
        decide (q.2 < q.1.1.1.1.numSets) &&
          (decide (q.1.2 < q.1.1.1.1.numElems) &&
            (setCoverBits q.1.1.1.1).getD (q.2 * q.1.1.1.1.numElems + q.1.2) false)) :=
    ((hHVJ.prodMk hjVJ).prodMk hvVJ).comp computableInPolyTime_mem_setCover
  have hexJ := ((computableInPolyTime_fst enc unaryUnit).comp hm).exists_lt (hselJ.and hmemJ)
  have hchkCov := hn.forall_lt hexJ
  refine inNP_iff.mpr ⟨Polynomial.X, _, hchkCard.and hchkCov, fun I ↦ ?_⟩
  simp only [mem_setCoverLanguage_iff, Polynomial.eval_X, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.any_eq_true, List.mem_range]
  constructor
  · rintro ⟨C, hC, hcard⟩
    let w : List Bool := (List.finRange I.1.numSets).map fun j ↦ decide (j ∈ C)
    have hw_len : w.length ≤ (encodeSetCoverDecision I).length := by
      rw [length_encodeSetCoverDecision]
      simp only [w, List.length_map, List.length_finRange]; omega
    refine ⟨w, hw_len, ?_, fun v hv ↦ ?_⟩
    · have hcnt_eq :
          ((List.range I.1.numSets).filter (fun j ↦ w.getD j false)).length = C.card := by
        have hflt : (List.range I.1.numSets).filter (fun j ↦ w.getD j false) =
            (List.range I.1.numSets).filter
              (fun j ↦ if h : j < I.1.numSets then decide (⟨j, h⟩ ∈ C) else false) :=
          List.filter_congr fun j hj ↦ by
            have hlt : j < I.1.numSets := List.mem_range.mp hj
            simp [w, List.getD_eq_getElem?_getD, hlt]
        rw [hflt, count_range_finset_filter_sc I.1.numSets (fun x ↦ decide (x ∈ C))]
        congr 1; ext x; simp
      rw [hcnt_eq]; exact hcard
    · obtain ⟨j, hjC, hvj⟩ := hC ⟨v, hv⟩
      refine ⟨j.val, j.isLt, ?_, j.isLt, hv, ?_⟩
      · simp [w, List.getD_eq_getElem?_getD, j.isLt, hjC]
      · rw [setCoverBits_getD_entry I.1 j ⟨v, hv⟩]
        exact decide_eq_true hvj
  · rintro ⟨w, _, hcard, hcov⟩
    let C : Finset (Fin I.1.numSets) :=
      Finset.univ.filter fun j ↦ w.getD j.val false = true
    have hC_card : C.card ≤ I.2 := by
      have hcnt_eq :
          ((List.range I.1.numSets).filter (fun j ↦ w.getD j false)).length = C.card := by
        have hflt : (List.range I.1.numSets).filter (fun j ↦ w.getD j false) =
            (List.range I.1.numSets).filter
              (fun j ↦ if h : j < I.1.numSets then w.getD (⟨j, h⟩ : Fin I.1.numSets).val false
                else false) :=
          List.filter_congr fun j hj ↦ by simp [List.mem_range.mp hj]
        rw [hflt, count_range_finset_filter_sc I.1.numSets (fun x ↦ w.getD x.val false)]
      exact hcnt_eq ▸ hcard
    refine ⟨C, fun v ↦ ?_, hC_card⟩
    obtain ⟨j, hj, hwj, _, _, hbit⟩ := hcov v.val v.isLt
    rw [setCoverBits_getD_entry I.1 ⟨j, hj⟩ v] at hbit
    exact ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩, of_decide_eq_true hbit⟩

/-! ### Section 4: Karp Reduction from Independent Set and NP-Completeness -/

/-- Vertex-cover-complement Karp reduction from `IndependentSetInstance` to
`SetCoverDecisionInstance`.

Given `(⟨n, G⟩, k)`:
- If `n < k`, outputs the uncoverable instance `(⟨1, 0, Fin.elim0⟩, 0)`.
- If `k ≤ n`, outputs ground universe `Fin (n * n + 1)` (representing ordered vertex pairs in
  `Fin n × Fin n` together with a sentinel element `n * n`), `n + 1` candidate sets (where set `0`
  covers `n * n` and all non-edges, while set `u + 1` covers all ordered pairs incident to vertex
  `u`), and budget `(n - k) + 1`. -/
noncomputable def independentSetToSetCover (I : IndependentSetInstance) :
    SetCoverDecisionInstance :=
  let n := I.1.1
  let G := I.1.2
  let k := I.2
  if k ≤ n then
    let _ := Classical.decRel G.Adj
    (⟨n * n + 1, n + 1, fun j ↦
      if j.val = 0 then
        Finset.univ.filter fun x : Fin (n * n + 1) ↦
          x.val = n * n ∨
            ∃ hn : 0 < n, ¬ G.Adj ⟨(x.val / n) % n, Nat.mod_lt _ hn⟩ ⟨x.val % n, Nat.mod_lt _ hn⟩
      else
        Finset.univ.filter fun x : Fin (n * n + 1) ↦
          x.val < n * n ∧ (x.val / n = j.val - 1 ∨ x.val % n = j.val - 1)⟩,
     (n - k) + 1)
  else
    (⟨1, 0, Fin.elim0⟩, 0)

/-- Exact soundness and completeness of the vertex-cover-complement Karp reduction from
`independentSetLanguage` to `setCoverLanguage`. -/
theorem independentSetToSetCover_mem_iff (I : IndependentSetInstance) :
    independentSetToSetCover I ∈ setCoverLanguage ↔ I ∈ independentSetLanguage := by
  classical
  rcases I with ⟨⟨n, G⟩, k⟩
  dsimp only [independentSetToSetCover]
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte, mem_setCoverLanguage_iff,
      mem_independentSetLanguage_iff_exists_isIndepSet_le]
    constructor
    · rintro ⟨C, hC, hcard⟩
      obtain ⟨j_last, hj_last, hmem_last⟩ := hC ⟨n * n, Nat.lt_succ_self _⟩
      have hj0 : j_last = ⟨0, Nat.zero_lt_succ n⟩ := by
        by_contra hne
        have hj0' : j_last.val ≠ 0 := fun h ↦ hne (Fin.ext h)
        simp only [hj0', ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hmem_last
        exact Nat.lt_irrefl (n * n) hmem_last.1
      have h0C : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ∈ C := hj0 ▸ hj_last
      let emb : Fin n ↪ Fin (n + 1) :=
        ⟨fun u ↦ ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩, fun u₁ u₂ h ↦ by
          injection h with hv; exact Fin.ext (by omega)⟩
      let S : Finset (Fin n) := Finset.univ.filter fun u ↦ emb u ∈ C
      have hsub : insert (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) (S.map emb) ⊆ C := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact h0C
        · rcases Finset.mem_map.mp hj' with ⟨u, hu, rfl⟩
          exact (Finset.mem_filter.mp hu).2
      have h0_not_mem : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ∉ S.map emb := by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨u, _, hu0⟩
        have hv : u.val + 1 = 0 := congrArg Fin.val hu0
        omega
      have hScard : S.card ≤ n - k := by
        have hc := (Finset.card_le_card hsub).trans hcard
        rw [Finset.card_insert_of_notMem h0_not_mem, Finset.card_map] at hc
        omega
      let T : Finset (Fin n) := Finset.univ \ S
      have hTcard : k ≤ T.card := by
        have h1 : T.card = n - S.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      refine ⟨T, fun u hu v hv _ hadj ↦ ?_, hTcard⟩
      have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) u.isLt
      have hx_lt : u.val * n + v.val < n * n := by
        have hu1 : u.val + 1 ≤ n := u.isLt
        have hv1 : v.val < n := v.isLt
        calc u.val * n + v.val < u.val * n + n := Nat.add_lt_add_left hv1 _
          _ = (u.val + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n hu1
      have hdiv : (u.val * n + v.val) / n = u.val := by
        rw [Nat.mul_comm u.val n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt v.isLt, add_zero]
      have hmod : (u.val * n + v.val) % n = v.val := by
        rw [Nat.mul_comm u.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
      obtain ⟨j, hjC, hxj⟩ := hC ⟨u.val * n + v.val, Nat.lt_succ_of_lt hx_lt⟩
      by_cases hjz : j.val = 0
      · simp only [hjz, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hxj
        rcases hxj with heq | ⟨_, hnotadj⟩
        · exact absurd heq (ne_of_lt hx_lt)
        · refine hnotadj ?_
          have hu_eq : (⟨((u.val * n + v.val) / n) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = u :=
            Fin.ext (by dsimp only; rw [hdiv, Nat.mod_eq_of_lt u.isLt])
          have hv_eq : (⟨(u.val * n + v.val) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = v :=
            Fin.ext (by dsimp only; exact hmod)
          rwa [hu_eq, hv_eq]
      · simp only [hjz, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and] at hxj
        have hj2 : j.val < n + 1 := j.isLt
        have hj_lt : j.val - 1 < n := by omega
        let w : Fin n := ⟨j.val - 1, hj_lt⟩
        have hw_emb : emb w = j := Fin.ext (by change (j.val - 1) + 1 = j.val; omega)
        have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_emb ▸ hjC⟩
        rcases hxj.2 with huw | hvw
        · have rfl_u : u = w := Fin.ext (hdiv.symm.trans huw)
          exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hu)).2 (rfl_u ▸ hwS)
        · have rfl_v : v = w := Fin.ext (hmod.symm.trans hvw)
          exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hv)).2 (rfl_v ▸ hwS)
    · rintro ⟨T, hTind, hTcard⟩
      let emb : Fin n ↪ Fin (n + 1) :=
        ⟨fun u ↦ ⟨u.val + 1, Nat.succ_lt_succ u.isLt⟩, fun u₁ u₂ h ↦ by
          injection h with hv; exact Fin.ext (by omega)⟩
      let S : Finset (Fin n) := Finset.univ \ T
      let C : Finset (Fin (n + 1)) := insert ⟨0, Nat.zero_lt_succ n⟩ (S.map emb)
      have hCcard : C.card ≤ (n - k) + 1 := by
        have hle1 : C.card ≤ S.card + 1 := by
          have hc := Finset.card_insert_le (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) (S.map emb)
          rwa [Finset.card_map] at hc
        have hS_eq : S.card = n - T.card := by
          rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
        omega
      refine ⟨C, fun x ↦ ?_, hCcard⟩
      by_cases hx_eq : x.val = n * n
      · refine ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_insert_self _ _, ?_⟩
        simp [hx_eq]
      · have hx2 : x.val < n * n + 1 := x.isLt
        have hx_lt : x.val < n * n := by omega
        have hn_pos : 0 < n := by
          by_contra hn0; simp [Nat.eq_zero_of_not_pos hn0] at hx_lt
        have hdiv_lt : x.val / n < n := Nat.div_lt_of_lt_mul hx_lt
        let u : Fin n := ⟨x.val / n, hdiv_lt⟩
        let v : Fin n := ⟨x.val % n, Nat.mod_lt _ hn_pos⟩
        by_cases hadj : G.Adj u v
        · have hnot_both : ¬ (u ∈ T ∧ v ∈ T) := fun ⟨huT, hvT⟩ ↦
            hTind huT hvT (G.ne_of_adj hadj) hadj
          have hor : u ∈ S ∨ v ∈ S := by
            by_cases huT : u ∈ T
            · right; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvT ↦ hnot_both ⟨huT, hvT⟩⟩
            · left; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huT⟩
          rcases hor with huS | hvS
          · refine ⟨emb u, Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb huS), ?_⟩
            have hemb_ne : (emb u).val ≠ 0 := Nat.succ_ne_zero u.val
            simp only [hemb_ne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hx_lt, Or.inl rfl⟩
          · refine ⟨emb v, Finset.mem_insert_of_mem (Finset.mem_map_of_mem emb hvS), ?_⟩
            have hemb_ne : (emb v).val ≠ 0 := Nat.succ_ne_zero v.val
            simp only [hemb_ne, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hx_lt, Or.inr rfl⟩
        · refine ⟨⟨0, Nat.zero_lt_succ n⟩, Finset.mem_insert_self _ _, ?_⟩
          simp only [↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
          refine Or.inr ⟨hn_pos, ?_⟩
          have hu_eq : (⟨(x.val / n) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = u :=
            Fin.ext (Nat.mod_eq_of_lt hdiv_lt)
          rwa [hu_eq]
  · simp only [hkn, ↓reduceIte, mem_setCoverLanguage_iff, mem_independentSetLanguage_iff]
    constructor
    · rintro ⟨C, hC, _⟩
      obtain ⟨j, _, _⟩ := hC ⟨0, Nat.zero_lt_one⟩
      exact Fin.elim0 j
    · rintro ⟨s, hs⟩
      have hle : s.card ≤ n := (Finset.card_le_univ s).trans_eq (Fintype.card_fin n)
      have hsk : s.card = k := hs.card_eq
      omega

private lemma flatMap_finRange_eq_range_sc {β : Type*} (n : ℕ) (f : Fin n → List β)
    (g : ℕ → List β) (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range_sc {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private lemma encodeFinGraph_getD_div_mod (G : SimpleGraph.FinGraph) {x : ℕ}
    (hx : x < G.1 * G.1) :
    (SimpleGraph.encodeFinGraph G).getD x false =
      let _ := Classical.decRel G.2.Adj
      have hn : 0 < G.1 := by
        by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hx
      decide (G.2.Adj ⟨x / G.1, Nat.div_lt_of_lt_mul hx⟩ ⟨x % G.1, Nat.mod_lt _ hn⟩) := by
  have hn : 0 < G.1 := by
    by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hx
  let u : Fin G.1 := ⟨x / G.1, Nat.div_lt_of_lt_mul hx⟩
  let v : Fin G.1 := ⟨x % G.1, Nat.mod_lt _ hn⟩
  have hx_eq : u.val * G.1 + v.val = x := by
    dsimp [u, v]; rw [Nat.mul_comm, Nat.div_add_mod]
  calc
    (SimpleGraph.encodeFinGraph G).getD x false
      = (SimpleGraph.encodeFinGraph G)[u.val * G.1 + v.val]?.getD false := by
        rw [List.getD_eq_getElem?_getD, hx_eq]
    _ = (let _ := Classical.decRel G.2.Adj; decide (G.2.Adj u v)) := by
        rw [SimpleGraph.encodeFinGraph_def,
          getElem?_flatMap_const_sc (m := G.1) (fun _ ↦ by simp) _ u.val v.val v.isLt]
        simp [u.isLt, v.isLt]
    _ = _ := rfl

/-- `independentSetToSetCover` is computable in polynomial time from `encodeIndependentSet` to
`encodeSetCoverDecision`. -/
theorem computableInPolyTime_independentSetToSetCover :
    ComputableInPolyTime encodeIndependentSet encodeSetCoverDecision independentSetToSetCover := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn0 := computableInPolyTime_numVertices_independentSet
  have hk0 := computableInPolyTime_target_independentSet
  have hgbits0 := computableInPolyTime_graph_independentSet.comp hbits0
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1.1.1) :=
    ((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst encodeIndependentSet unaryUnit)).comp hn0
  have hgbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1.1) :=
    ((computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_fst encodeIndependentSet unaryUnit)).comp hgbits0
  have hj2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst enc1 unaryUnit).comp
      (computableInPolyTime_snd encodeIndependentSet unaryUnit)
  have hx2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2) :=
    computableInPolyTime_snd enc1 unaryUnit
  have hnn2 := (hn2.prodMk hn2).comp computableInPolyTime_mul_unary
  have hj0 := (hj2.prodMk (computableInPolyTime_const enc2 unaryUnit 0)).comp
    computableInPolyTime_eq_unary
  have hxeq := (hx2.prodMk hnn2).comp computableInPolyTime_eq_unary
  have hxlt := (hx2.prodMk hnn2).comp computableInPolyTime_lt_unary
  have hadj_x := (hgbits2.prodMk hx2).comp computableInPolyTime_list_getD
  have hcase0 := hxeq.or hadj_x.not
  have hjpred := (hj2.prodMk (computableInPolyTime_const enc2 unaryUnit 1)).comp
    computableInPolyTime_sub_unary
  have hxdiv := (hx2.prodMk hn2).comp computableInPolyTime_div_unary
  have hxmod := (hx2.prodMk hn2).comp computableInPolyTime_mod_unary
  have hcasePos := hxlt.and
    (((hxdiv.prodMk hjpred).comp computableInPolyTime_eq_unary).or
      ((hxmod.prodMk hjpred).comp computableInPolyTime_eq_unary))
  have hentry := ComputableInPolyTime.ite hj0 hcase0 hcasePos
  have hnn1_bound1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : IndependentSetInstance × ℕ ↦ p.1.1.1 * p.1.1.1 + 1) :=
    ((((computableInPolyTime_fst encodeIndependentSet unaryUnit).comp hn0).prodMk
      ((computableInPolyTime_fst encodeIndependentSet unaryUnit).comp hn0)).comp
        computableInPolyTime_mul_unary).comp computableInPolyTime_succ_unary
  have hrow := hnn1_bound1.build_bool_list hentry
  have hn1_bound0 : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ I.1.1 + 1) :=
    hn0.comp computableInPolyTime_succ_unary
  have hsc_bits := hn1_bound0.build_flatMap_bool hrow
  have hnn1_0 : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ I.1.1 * I.1.1 + 1) :=
    ((hn0.prodMk hn0).comp computableInPolyTime_mul_unary).comp computableInPolyTime_succ_unary
  have hbud_0 : ComputableInPolyTime encodeIndependentSet unaryUnit
      (fun I : IndependentSetInstance ↦ (I.1.1 - I.2) + 1) :=
    ((hn0.prodMk hk0).comp computableInPolyTime_sub_unary).comp computableInPolyTime_succ_unary
  let rawEnc :=
    encodeProdList
      (encodeProdList (encodeProdList unaryUnit unaryUnit) (id : List Bool → List Bool))
      unaryUnit
  have hbranch_yes : ComputableInPolyTime encodeIndependentSet rawEnc
      (fun I : IndependentSetInstance ↦
        (((I.1.1 * I.1.1 + 1, I.1.1 + 1),
          (List.range (I.1.1 + 1)).flatMap fun j ↦
            (List.range (I.1.1 * I.1.1 + 1)).map fun x ↦
              if decide (j = 0) then
                decide (x = I.1.1 * I.1.1) || !((SimpleGraph.encodeFinGraph I.1).getD x false)
              else
                decide (x < I.1.1 * I.1.1) &&
                  (decide (x / I.1.1 = j - 1) || decide (x % I.1.1 = j - 1))),
         (I.1.1 - I.2) + 1)) :=
    (((hnn1_0.prodMk hn1_bound0).prodMk hsc_bits).prodMk hbud_0)
  have hbranch_no : ComputableInPolyTime encodeIndependentSet rawEnc
      (fun _ : IndependentSetInstance ↦ (((1, 0), []), 0)) :=
    computableInPolyTime_const encodeIndependentSet rawEnc (((1, 0), []), 0)
  have hcond := (hk0.prodMk hn0).comp computableInPolyTime_le_unary
  have hraw := ComputableInPolyTime.ite hcond hbranch_yes hbranch_no
  rcases computableInPolyTime_iff.mp hraw with ⟨M⟩
  refine computableInPolyTime_iff.mpr
    ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
       time := M.time, outputsFun := fun I ↦ ?_ }⟩
  have hout := M.outputsFun I
  have heq_enc : encodeSetCoverDecision (independentSetToSetCover I) =
      rawEnc
        (if decide (I.2 ≤ I.1.1) then
          (((I.1.1 * I.1.1 + 1, I.1.1 + 1),
            (List.range (I.1.1 + 1)).flatMap fun j ↦
              (List.range (I.1.1 * I.1.1 + 1)).map fun x ↦
                if decide (j = 0) then
                  decide (x = I.1.1 * I.1.1) || !((SimpleGraph.encodeFinGraph I.1).getD x false)
                else
                  decide (x < I.1.1 * I.1.1) &&
                    (decide (x / I.1.1 = j - 1) || decide (x % I.1.1 = j - 1))),
           (I.1.1 - I.2) + 1)
        else (((1, 0), []), 0)) := by
    have hraw_eq : ∀ p : SetCoverDecisionInstance,
        encodeSetCoverDecision p = rawEnc (((p.1.numElems, p.1.numSets), setCoverBits p.1), p.2) :=
      fun ⟨H, k⟩ ↦ by
        dsimp only [rawEnc]
        rw [encodeSetCoverDecision_def, encodeProdList_apply, encodeProdList_apply,
          encodeSetCover_def]
    rw [hraw_eq]
    apply congrArg rawEnc
    dsimp only [independentSetToSetCover]
    by_cases hkn : I.2 ≤ I.1.1
    · simp only [hkn, decide_true, ↓reduceIte]
      refine Prod.ext (Prod.ext rfl ?_) rfl
      rw [setCoverBits_def]
      refine flatMap_finRange_eq_range_sc (I.1.1 + 1) _ _ fun j ↦ ?_
      refine map_finRange_eq_range_sc (I.1.1 * I.1.1 + 1) _ _ fun x ↦ ?_
      classical
      by_cases hjz : j.val = 0
      · simp only [hjz, decide_true, ↓reduceIte]
        by_cases hxe : x.val = I.1.1 * I.1.1
        · simp [hxe]
        · have hx_lt : x.val < I.1.1 * I.1.1 := by
            have hx2 : x.val < I.1.1 * I.1.1 + 1 := x.isLt; omega
          have hn_pos : 0 < I.1.1 := by
            by_contra h0; simp [Nat.eq_zero_of_not_pos h0] at hx_lt
          have hdiv_lt : x.val / I.1.1 < I.1.1 := Nat.div_lt_of_lt_mul hx_lt
          rw [encodeFinGraph_getD_div_mod I.1 hx_lt]
          apply Bool.eq_iff_iff.mpr
          simp [hxe, hn_pos, Nat.mod_eq_of_lt hdiv_lt]
      · simp only [hjz, decide_false, Bool.false_eq_true, ↓reduceIte]
        apply Bool.eq_iff_iff.mpr
        simp
    · simp only [hkn, decide_false, Bool.false_eq_true, ↓reduceIte]
      rfl
  simpa [heq_enc] using hout

/-- Polynomial-time many-one reduction from `independentSetLanguage` to `setCoverLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_setCover :
    PolyTimeManyOneReducible encodeIndependentSet encodeSetCoverDecision
      independentSetLanguage setCoverLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToSetCover, computableInPolyTime_independentSetToSetCover,
     fun I ↦ (independentSetToSetCover_mem_iff I).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `setCoverLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_setCover :
    PolyTimeManyOneReducible encodeThreeSAT encodeSetCoverDecision
      threeSATLanguage setCoverLanguage :=
  polyTimeManyOneReducible_threeSAT_independentSet.trans
    polyTimeManyOneReducible_independentSet_setCover

/-- `setCoverLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeSetCoverDecision`. -/
theorem setCoverLanguage_isNPHard : IsNPHard encodeSetCoverDecision setCoverLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_setCover

/-- `setCoverLanguage` is unconditionally $\mathrm{NP}$-complete under `encodeSetCoverDecision`. -/
theorem setCoverLanguage_isNPComplete : IsNPComplete encodeSetCoverDecision setCoverLanguage :=
  IsNPComplete.of_threeSAT_reducible setCoverLanguage_inNP
    polyTimeManyOneReducible_threeSAT_setCover

/-- Cook–Karp $\mathrm{P} = \mathrm{NP}$ collapse criterion for Set Cover. -/
theorem inP_setCoverLanguage_iff_eq :
    InP encodeSetCoverDecision setCoverLanguage ↔
      {S : Set SetCoverDecisionInstance | InP encodeSetCoverDecision S} =
        {S : Set SetCoverDecisionInstance | InNP encodeSetCoverDecision S} :=
  setCoverLanguage_isNPComplete.inP_iff_eq

/-! ### Section 5: Base-Case and Hypothesis-Sharpness Witnesses -/

/-- Concrete yes-instance of Set Cover: 2 elements covered by 1 universal set with budget `1`. -/
def yesWitnessSetCover : SetCoverDecisionInstance :=
  (⟨2, 1, fun _ ↦ Finset.univ⟩, 1)

/-- Concrete no-instance of Set Cover: 2 elements covered only by 2 disjoint singletons with
budget `1`. -/
def noWitnessSetCover : SetCoverDecisionInstance :=
  (⟨2, 2, fun j ↦ {j}⟩, 1)

/-- Sharpness witness for the `IsCoverable` guard in `mem_setCoverLanguage_iff_isCoverable_and_le`:
an uncoverable instance (`1` element, `0` sets) satisfies `minCoverSize = 0 ≤ 0` yet does **not**
belong to `setCoverLanguage`. -/
def uncoverableWitnessSetCover : SetCoverDecisionInstance :=
  (⟨1, 0, Fin.elim0⟩, 0)

theorem yesWitnessSetCover_mem : yesWitnessSetCover ∈ setCoverLanguage := by
  rw [mem_setCoverLanguage_iff]
  dsimp only [yesWitnessSetCover]
  exact ⟨{⟨0, Nat.zero_lt_one⟩},
    fun v ↦ ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_singleton_self _, Finset.mem_univ v⟩, by decide⟩

theorem noWitnessSetCover_not_mem : noWitnessSetCover ∉ setCoverLanguage := by
  rw [mem_setCoverLanguage_iff]
  dsimp only [noWitnessSetCover]
  rintro ⟨C, hC, hcard⟩
  obtain ⟨j₀, hj₀, h0⟩ := hC ⟨0, by decide⟩
  obtain ⟨j₁, hj₁, h1⟩ := hC ⟨1, by decide⟩
  rw [Finset.mem_singleton] at h0 h1
  subst h0; subst h1
  have hsub : ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 2)) ⊆ C := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hj₀
    · rw [Finset.mem_singleton.mp hx']; exact hj₁
  have h2 : 2 ≤ C.card :=
    (by decide : 2 ≤ ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 2)).card).trans
      (Finset.card_le_card hsub)
  omega

theorem uncoverableWitnessSetCover_minCoverSize_eq_zero_and_not_mem :
    uncoverableWitnessSetCover.1.minCoverSize = 0 ∧
      uncoverableWitnessSetCover ∉ setCoverLanguage := by
  have hnotcov : ¬ uncoverableWitnessSetCover.1.IsCoverable := by
    rintro ⟨C, hC⟩
    obtain ⟨j, _, _⟩ := hC ⟨0, Nat.zero_lt_one⟩
    exact Fin.elim0 j
  exact ⟨SetCoverInstance.minCoverSize_eq_zero_of_not_isCoverable hnotcov,
    fun h ↦ hnotcov ((mem_setCoverLanguage_iff_isCoverable_and_le _).mp h).1⟩

/-- Non-vacuity and non-tautology witness for `setCoverLanguage`. -/
theorem exists_mem_and_not_mem_setCoverLanguage :
    ∃ I₁ I₂ : SetCoverDecisionInstance,
      I₁ ∈ setCoverLanguage ∧ I₂ ∉ setCoverLanguage :=
  ⟨yesWitnessSetCover, noWitnessSetCover, yesWitnessSetCover_mem, noWitnessSetCover_not_mem⟩

end Computability
