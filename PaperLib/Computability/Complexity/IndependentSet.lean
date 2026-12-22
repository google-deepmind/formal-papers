module

public import PaperLib.Computability.Complexity.ThreeSAT
public import Mathlib.Combinatorics.SimpleGraph.Clique

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Canonical Independent Set, $\mathrm{NP}$ Membership, and Unconditional $\mathrm{NP}$-Completeness

Formalizes the canonical Independent Set decision problem
(`Computability.IndependentSetInstance`, `Computability.independentSetLanguage`) with row-major
graph-plus-unary encoding (`Computability.encodeIndependentSet`), proves its characterization via
`SimpleGraph.indepNum`, establishes `Computability.independentSetLanguage_inNP` using bounded
`ArrayMachine` combinators, constructs Karp's polynomial-time reduction
`Computability.threeSATToIndependentSet` from 3-SAT, and proves unconditional
$\mathrm{NP}$-completeness (`Computability.independentSetLanguage_isNPComplete`) and the
$\mathrm{P} = \mathrm{NP}$ collapse criterion (`Computability.inP_independentSetLanguage_iff_eq`)
strictly under standard Lean axioms.

## Main declarations

- **Carrier, encoding, & witnesses**: `Computability.IndependentSetInstance`,
  `Computability.encodeIndependentSet`, `Computability.encodeIndependentSet_injective`,
  `Computability.length_encodeIndependentSet`, `Computability.independentSetLanguage`,
  `Computability.mem_independentSetLanguage_iff_le_indepNum`,
  `Computability.mem_independentSetLanguage_iff_exists_isIndepSet_le`,
  `Computability.zero_mem_independentSetLanguage`, `Computability.yesWitnessIndependentSet`,
  `Computability.noWitnessIndependentSet`,
  `Computability.exists_mem_and_not_mem_independentSetLanguage`.
- **Token extractors & $\mathrm{NP}$ membership**:
  `Computability.computableInPolyTime_graph_independentSet`,
  `Computability.computableInPolyTime_target_independentSet`,
  `Computability.computableInPolyTime_numVertices_independentSet`,
  `Computability.independentSetLanguage_inNP`.
- **Karp reduction & $\mathrm{NP}$-completeness**: `Computability.threeSATToIndependentSet`,
  `Computability.threeSATToIndependentSet_mem_iff`,
  `Computability.computableInPolyTime_threeSATToIndependentSet`,
  `Computability.polyTimeManyOneReducible_threeSAT_independentSet`,
  `Computability.independentSetLanguage_isNPHard`,
  `Computability.independentSetLanguage_isNPComplete`,
  `Computability.inP_independentSetLanguage_iff_eq`,
  `Computability.threeSATToIndependentSet_satWitness_mem`,
  `Computability.threeSATToIndependentSet_unsatWitness_not_mem`.

## References

* Zahed Shahmoradi, Taewoo Lee, *Quantile Inverse Optimization: Improving Stability in Inverse
  Linear Programming*, arXiv:1908.02376 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

/-! ### Section 1: Carrier, Encoding, Language, and Non-Vacuity Witnesses -/

/-- Canonical carrier for the Independent Set decision problem: a finite simple graph
`⟨n, G⟩ : SimpleGraph.FinGraph` paired with a target independent-set cardinality `k : ℕ`. -/
abbrev IndependentSetInstance : Type := SimpleGraph.FinGraph × ℕ

/-- Canonical bit-and-unary encoding of `(G, k) : IndependentSetInstance`, pairing the row-major
adjacency-matrix bit-string `SimpleGraph.encodeFinGraph G` with `unaryUnit k`. -/
noncomputable def encodeIndependentSet : IndependentSetInstance → List (Bool ⊕ Unit) :=
  encodeProdList SimpleGraph.encodeFinGraph unaryUnit

lemma encodeIndependentSet_def (I : IndependentSetInstance) :
    encodeIndependentSet I = encodeProdList SimpleGraph.encodeFinGraph unaryUnit I := rfl

@[simp, grind =]
lemma encodeIndependentSet_apply (G : SimpleGraph.FinGraph) (k : ℕ) :
    encodeIndependentSet (G, k) =
      (SimpleGraph.encodeFinGraph G).map Sum.inl ++ (unaryUnit k).map Sum.inr :=
  encodeProdList_apply SimpleGraph.encodeFinGraph unaryUnit G k

@[simp, grind =]
lemma length_encodeIndependentSet (I : IndependentSetInstance) :
    (encodeIndependentSet I).length = I.1.1 * I.1.1 + I.2 := by
  simp [encodeIndependentSet_def]

/-- `encodeIndependentSet` is injective on `IndependentSetInstance`. -/
theorem encodeIndependentSet_injective : Function.Injective encodeIndependentSet := by
  rintro ⟨G₁, k₁⟩ ⟨G₂, k₂⟩ h
  have hG : SimpleGraph.encodeFinGraph G₁ = SimpleGraph.encodeFinGraph G₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeIndependentSet_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hk : k₁ = k₂ := by
    have hflt := congrArg (fun l : List (Bool ⊕ Unit) ↦ (l.filterMap Sum.getRight?).length) h
    simpa [encodeIndependentSet_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (SimpleGraph.encodeFinGraph_injective hG) hk

/-- The canonical Independent Set decision language: pairs `(⟨n, G⟩, k)` such that `G` contains
an independent vertex subset of cardinality `k`. -/
def independentSetLanguage : Set IndependentSetInstance :=
  {I | ∃ s : Finset (Fin I.1.1), I.1.2.IsNIndepSet I.2 s}

lemma independentSetLanguage_def :
    independentSetLanguage =
      {I : IndependentSetInstance | ∃ s : Finset (Fin I.1.1), I.1.2.IsNIndepSet I.2 s} := rfl

@[simp, grind =]
lemma mem_independentSetLanguage_iff {I : IndependentSetInstance} :
    I ∈ independentSetLanguage ↔ ∃ s : Finset (Fin I.1.1), I.1.2.IsNIndepSet I.2 s := Iff.rfl

/-- Characterization of `independentSetLanguage` in terms of `SimpleGraph.indepNum`: `(G, k)`
belongs to `independentSetLanguage` if and only if `k ≤ G.2.indepNum`. -/
theorem mem_independentSetLanguage_iff_le_indepNum (I : IndependentSetInstance) :
    I ∈ independentSetLanguage ↔ I.2 ≤ I.1.2.indepNum := by
  constructor
  · rintro ⟨s, hs⟩
    exact hs.card_eq ▸ hs.isIndepSet.card_le_indepNum
  · intro hle
    obtain ⟨s, hs⟩ := I.1.2.exists_isNIndepSet_indepNum
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (hle.trans_eq hs.card_eq.symm)
    exact ⟨t, ⟨hs.isIndepSet.mono (Finset.coe_subset.mpr hts), htcard⟩⟩

/-- Downward-closed subset formulation of `independentSetLanguage`: `I ∈ independentSetLanguage`
if and only if `G` admits an independent set of cardinality at least `I.2`. -/
theorem mem_independentSetLanguage_iff_exists_isIndepSet_le (I : IndependentSetInstance) :
    I ∈ independentSetLanguage ↔
      ∃ s : Finset (Fin I.1.1), I.1.2.IsIndepSet (s : Set (Fin I.1.1)) ∧ I.2 ≤ s.card := by
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s, hs.isIndepSet, hs.card_eq.ge⟩
  · rintro ⟨s, hs, hcard⟩
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨t, ⟨hs.mono (Finset.coe_subset.mpr hts), htcard⟩⟩

/-- Every finite graph admits an independent set of cardinality `0`. -/
theorem zero_mem_independentSetLanguage (G : SimpleGraph.FinGraph) :
    (G, 0) ∈ independentSetLanguage :=
  ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩

/-- Concrete positive Independent Set witness: a 3-vertex graph with single edge `{0, 1}` and
target `k = 2` (witnessed by `{0, 2}`). -/
def yesWitnessIndependentSet : IndependentSetInstance :=
  (⟨3,
    { Adj := fun u v ↦ (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h0, h1⟩ ↦ Or.inr ⟨h1, h0⟩)
        (fun ⟨h1, h0⟩ ↦ Or.inl ⟨h0, h1⟩)⟩
      loopless := ⟨fun u h ↦ by rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> omega⟩ }⟩, 2)

/-- Concrete negative Independent Set witness: the complete graph $K_2$ with target `k = 2`. -/
def noWitnessIndependentSet : IndependentSetInstance := (⟨2, ⊤⟩, 2)

/-- `yesWitnessIndependentSet` belongs to `independentSetLanguage`. -/
theorem yesWitnessIndependentSet_mem : yesWitnessIndependentSet ∈ independentSetLanguage := by
  rw [mem_independentSetLanguage_iff]
  dsimp only [yesWitnessIndependentSet]
  refine ⟨{0, 2}, ?_⟩
  rw [SimpleGraph.isNIndepSet_iff]
  refine ⟨?_, by decide⟩
  intro u hu v hv huv
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · simp
  · simp
  · exact (huv rfl).elim

/-- `noWitnessIndependentSet` does not belong to `independentSetLanguage`. -/
theorem noWitnessIndependentSet_not_mem : noWitnessIndependentSet ∉ independentSetLanguage := by
  rw [mem_independentSetLanguage_iff]
  dsimp only [noWitnessIndependentSet]
  rintro ⟨s, hs⟩
  rw [SimpleGraph.isNIndepSet_iff] at hs
  have hsub : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs.2)
  have h0 : (0 : Fin 2) ∈ (s : Set (Fin 2)) := by simp [hsub]
  have h1 : (1 : Fin 2) ∈ (s : Set (Fin 2)) := by simp [hsub]
  exact hs.1 h0 h1 (by decide) (by simp)

/-- Non-vacuity: `independentSetLanguage` is nontrivial (contains both yes- and no-instances). -/
theorem exists_mem_and_not_mem_independentSetLanguage :
    ∃ I₁ I₂ : IndependentSetInstance,
      I₁ ∈ independentSetLanguage ∧ I₂ ∉ independentSetLanguage :=
  ⟨yesWitnessIndependentSet, noWitnessIndependentSet,
    yesWitnessIndependentSet_mem, noWitnessIndependentSet_not_mem⟩

/-! ### Section 2: Polynomial-Time Token Extractors and $\mathrm{NP}$ Membership -/

section LocalCombinators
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

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD
end LocalCombinators

/-- Extracting the underlying graph `I.1 : SimpleGraph.FinGraph` from `I : IndependentSetInstance`
is computable in polynomial time. -/
theorem computableInPolyTime_graph_independentSet :
    ComputableInPolyTime encodeIndependentSet SimpleGraph.encodeFinGraph Prod.fst :=
  computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting the target independence size `I.2 : ℕ` (in unary) from
`I : IndependentSetInstance` is computable in polynomial time. -/
theorem computableInPolyTime_target_independentSet :
    ComputableInPolyTime encodeIndependentSet unaryUnit Prod.snd :=
  computableInPolyTime_snd SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting the vertex count `I.1.1 : ℕ` (in unary) from `I : IndependentSetInstance` via
`Nat.sqrt` on the adjacency-matrix bit-length is computable in polynomial time. -/
theorem computableInPolyTime_numVertices_independentSet :
    ComputableInPolyTime encodeIndependentSet unaryUnit (fun I ↦ I.1.1) :=
  (computableInPolyTime_graph_independentSet.comp
    ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary)).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma encodeFinGraph_getD_entry (G : SimpleGraph.FinGraph) (i j : Fin G.1) :
    (SimpleGraph.encodeFinGraph G).getD (i.val * G.1 + j.val) false =
      let _ := Classical.decRel G.2.Adj; decide (G.2.Adj i j) := by
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def]
  rw [getElem?_flatMap_const (m := G.1) (fun _ ↦ by simp) _ i.val j.val j.isLt]
  simp [i.isLt, j.isLt]

private lemma count_range_finset_filter (n : ℕ) (p : Fin n → Bool) :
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

/-- `independentSetLanguage` belongs to `InNP encodeIndependentSet`. -/
theorem independentSetLanguage_inNP : InNP encodeIndependentSet independentSetLanguage := by
  let enc := encodeProdList encodeIndependentSet (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit
  let encUV := encodeProdList encU unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : IndependentSetInstance × List Bool ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    (pfst.comp computableInPolyTime_graph_independentSet).comp hbits0
  have hn : ComputableInPolyTime enc unaryUnit
      (fun p : IndependentSetInstance × List Bool ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_numVertices_independentSet
  have hk : ComputableInPolyTime enc unaryUnit
      (fun p : IndependentSetInstance × List Bool ↦ p.1.2) :=
    pfst.comp computableInPolyTime_target_independentSet
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : IndependentSetInstance × List Bool ↦ p.2) := psnd
  have hwlen : ComputableInPolyTime enc unaryUnit
      (fun p : IndependentSetInstance × List Bool ↦ p.2.length) :=
    hw.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hchkLen := ple hn hwlen
  have hcnt : ComputableInPolyTime enc unaryUnit
      (fun p : IndependentSetInstance × List Bool ↦
        ((List.range p.1.1.1).filter (fun u ↦ p.2.getD u false)).length) :=
    hn.count_lt (pgetD (pfst.comp hw) psnd)
  have hchkCard := ple hk hcnt
  have hbitsV : ComputableInPolyTime encUV (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1.1) := (pfst.comp pfst).comp hbits
  have hnV : ComputableInPolyTime encUV unaryUnit (fun q ↦ q.1.1.1.1.1) :=
    (pfst.comp pfst).comp hn
  have hwV : ComputableInPolyTime encUV (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp hw
  have huV : ComputableInPolyTime encUV unaryUnit
      (fun q : ((IndependentSetInstance × List Bool) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hvV : ComputableInPolyTime encUV unaryUnit
      (fun q : ((IndependentSetInstance × List Bool) × ℕ) × ℕ ↦ q.2) := psnd
  have hadjUV := pgetD hbitsV (padd (pmul huV hnV) hvV)
  have hpairUV := ((hadjUV.and (pgetD hwV huV)).and (pgetD hwV hvV)).not
  have hinner := (pfst.comp hn).forall_lt hpairUV
  have hchkIndep := hn.forall_lt hinner
  refine inNP_iff.mpr ⟨Polynomial.X, _, (hchkLen.and hchkCard).and hchkIndep, fun I ↦ ?_⟩
  simp only [mem_independentSetLanguage_iff, Polynomial.eval_X, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff, Function.comp_apply]
  constructor
  · rintro ⟨s, hs⟩
    let w : List Bool := (List.finRange I.1.1).map fun u ↦ decide (u ∈ s)
    have hw_len : w.length = I.1.1 := by simp [w]
    have hle_enc : w.length ≤ (encodeIndependentSet I).length := by
      rw [hw_len, length_encodeIndependentSet]
      have hsq : I.1.1 ≤ I.1.1 * I.1.1 := Nat.le_mul_self I.1.1
      omega
    refine ⟨w, hle_enc, ⟨hw_len.ge, ?_⟩, fun u hu v hv ↦ ?_⟩
    · have hcnt_eq :
          ((List.range I.1.1).filter (fun idx ↦ w.getD idx false)).length = s.card := by
        have hflt : (List.range I.1.1).filter (fun idx ↦ w.getD idx false) =
            (List.range I.1.1).filter
              (fun idx ↦ if h : idx < I.1.1 then decide (⟨idx, h⟩ ∈ s) else false) := by
          refine List.filter_congr fun idx hidx ↦ ?_
          have hlt : idx < I.1.1 := List.mem_range.mp hidx
          simp [w, List.getD_eq_getElem?_getD, hlt]
        rw [hflt, count_range_finset_filter I.1.1 (fun x ↦ decide (x ∈ s))]
        congr 1; ext x; simp
      rw [hcnt_eq, hs.card_eq]
    · by_cases hadj : (SimpleGraph.encodeFinGraph I.1).getD (u * I.1.1 + v) false = true
      · have hbit := encodeFinGraph_getD_entry I.1 ⟨u, hu⟩ ⟨v, hv⟩
        change (SimpleGraph.encodeFinGraph I.1).getD (u * I.1.1 + v) false = _ at hbit
        rw [hbit] at hadj
        let _ := Classical.decRel I.1.2.Adj
        have hadjG : I.1.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := of_decide_eq_true hadj
        have hne : (⟨u, hu⟩ : Fin I.1.1) ≠ ⟨v, hv⟩ := I.1.2.ne_of_adj hadjG
        by_cases hwu : w.getD u false = true
        · right
          by_contra hwv
          have hwvt : w.getD v false = true := by
            cases h : w.getD v false <;> simp_all
          have hu_mem : (⟨u, hu⟩ : Fin I.1.1) ∈ (s : Set (Fin I.1.1)) := by
            simpa [w, List.getD_eq_getElem?_getD, hu] using hwu
          have hv_mem : (⟨v, hv⟩ : Fin I.1.1) ∈ (s : Set (Fin I.1.1)) := by
            simpa [w, List.getD_eq_getElem?_getD, hv] using hwvt
          exact hs.isIndepSet hu_mem hv_mem hne hadjG
        · left; right; exact Bool.eq_false_iff.mpr hwu
      · left; left; exact Bool.eq_false_iff.mpr hadj
  · rintro ⟨w, _, ⟨_, hcard⟩, hindep⟩
    let s : Finset (Fin I.1.1) :=
      (Finset.univ : Finset (Fin I.1.1)).filter fun u ↦ w.getD u.val false = true
    have hs_card : I.2 ≤ s.card := by
      have hcnt_eq :
          ((List.range I.1.1).filter (fun idx ↦ w.getD idx false)).length = s.card := by
        have hflt : (List.range I.1.1).filter (fun idx ↦ w.getD idx false) =
            (List.range I.1.1).filter
              (fun idx ↦ if h : idx < I.1.1 then w.getD (⟨idx, h⟩ : Fin I.1.1).val false
                else false) := by
          refine List.filter_congr fun idx hidx ↦ ?_
          simp [List.mem_range.mp hidx]
        rw [hflt, count_range_finset_filter I.1.1 (fun x ↦ w.getD x.val false)]
      exact hcard.trans_eq hcnt_eq
    have hs_indep : I.1.2.IsIndepSet (s : Set (Fin I.1.1)) := by
      intro u hu v hv _ hadjG
      simp only [Finset.mem_coe, s, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      have hbit := encodeFinGraph_getD_entry I.1 u v
      change (SimpleGraph.encodeFinGraph I.1).getD (u.val * I.1.1 + v.val) false = _ at hbit
      let _ := Classical.decRel I.1.2.Adj
      have hadj_bit :
          (SimpleGraph.encodeFinGraph I.1).getD (u.val * I.1.1 + v.val) false = true := by
        rw [hbit]; exact decide_eq_true hadjG
      rcases hindep u.val u.isLt v.val v.isLt with (h | h) | h
      · exact Bool.noConfusion (h.symm.trans hadj_bit)
      · exact Bool.noConfusion (h.symm.trans hu)
      · exact Bool.noConfusion (h.symm.trans hv)
    exact (mem_independentSetLanguage_iff_exists_isIndepSet_le I).mpr ⟨s, hs_indep, hs_card⟩

/-! ### Section 3: Karp's Polynomial-Time Reduction from 3-SAT to Independent Set -/

private def clauseSlotVar (Φ : ThreeSATInstance) (j r : ℕ) : ℕ :=
  if r = 0 then clauseLit1Var Φ j else if r = 1 then clauseLit2Var Φ j else clauseLit3Var Φ j

private def clauseSlotPol (Φ : ThreeSATInstance) (j r : ℕ) : Bool :=
  if r = 0 then clauseLit1Pol Φ j else if r = 1 then clauseLit2Pol Φ j else clauseLit3Pol Φ j

private lemma clauseSlotVar_lt {Φ : ThreeSATInstance} {j : ℕ} (hj : j < Φ.clauses.length)
    (r : ℕ) : clauseSlotVar Φ j r < Φ.numVars := by
  by_cases hr0 : r = 0
  · simp [clauseSlotVar, hr0, hj]
  · by_cases hr1 : r = 1
    · simp [clauseSlotVar, hr1, hj]
    · simp [clauseSlotVar, hr0, hr1, hj]

private lemma clause_satisfies_of_slot {Φ : ThreeSATInstance} {j : ℕ} (hj : j < Φ.clauses.length)
    (r : ℕ) (τ : Fin Φ.numVars → Bool)
    (h : τ ⟨clauseSlotVar Φ j r, clauseSlotVar_lt hj r⟩ = clauseSlotPol Φ j r) :
    (Φ.clauses[j]'hj).Satisfies τ := by
  rw [ThreeSATClause.satisfies_iff]
  by_cases hr0 : r = 0
  · left
    simpa [clauseSlotVar, clauseSlotPol, hr0, hj] using h
  · by_cases hr1 : r = 1
    · right; left
      simpa [clauseSlotVar, clauseSlotPol, hr0, hr1, hj] using h
    · right; right
      simpa [clauseSlotVar, clauseSlotPol, hr0, hr1, hj] using h

private lemma exists_slot_of_clause_satisfies {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) {τ : Fin Φ.numVars → Bool}
    (hsat : (Φ.clauses[j]'hj).Satisfies τ) :
    ∃ r : Fin 3, τ ⟨clauseSlotVar Φ j r.val, clauseSlotVar_lt hj r.val⟩ =
        clauseSlotPol Φ j r.val := by
  rw [ThreeSATClause.satisfies_iff] at hsat
  rcases hsat with h | h | h
  · exact ⟨0, by simpa [clauseSlotVar, clauseSlotPol, hj] using h⟩
  · exact ⟨1, by simpa [clauseSlotVar, clauseSlotPol, hj] using h⟩
  · exact ⟨2, by simpa [clauseSlotVar, clauseSlotPol, hj] using h⟩

/-- Karp's polynomial-time reduction mapping a 3-SAT instance `Φ` with `m = Φ.clauses.length`
clauses to an Independent Set instance `(⟨3 * m, G⟩, m)`. Vertex `u = 3 * j + r` (`r < 3`)
represents the `r`-th literal of clause `j`; edges join distinct vertices from the same clause or
bearing conflicting literals (`var₁ = var₂` with opposite polarities). -/
def threeSATToIndependentSet (Φ : ThreeSATInstance) : IndependentSetInstance :=
  let varOf (j r : ℕ) : ℕ :=
    if r = 0 then clauseLit1Var Φ j else if r = 1 then clauseLit2Var Φ j else clauseLit3Var Φ j
  let polOf (j r : ℕ) : Bool :=
    if r = 0 then clauseLit1Pol Φ j else if r = 1 then clauseLit2Pol Φ j else clauseLit3Pol Φ j
  (⟨3 * Φ.clauses.length,
    { Adj := fun u v ↦
        u ≠ v ∧
        (u.val / 3 = v.val / 3 ∨
          (varOf (u.val / 3) (u.val % 3) = varOf (v.val / 3) (v.val % 3) ∧
           polOf (u.val / 3) (u.val % 3) ≠ polOf (v.val / 3) (v.val % 3)))
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun heq ↦ Or.inl heq.symm)
        fun ⟨hv, hp⟩ ↦ Or.inr ⟨hv.symm, hp.symm⟩⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩, Φ.clauses.length)

lemma threeSATToIndependentSet_def (Φ : ThreeSATInstance) :
    threeSATToIndependentSet Φ =
      (let varOf (j r : ℕ) : ℕ :=
        if r = 0 then clauseLit1Var Φ j else if r = 1 then clauseLit2Var Φ j else clauseLit3Var Φ j
      let polOf (j r : ℕ) : Bool :=
        if r = 0 then clauseLit1Pol Φ j else if r = 1 then clauseLit2Pol Φ j else clauseLit3Pol Φ j
      (⟨3 * Φ.clauses.length,
        { Adj := fun u v ↦
            u ≠ v ∧
            (u.val / 3 = v.val / 3 ∨
              (varOf (u.val / 3) (u.val % 3) = varOf (v.val / 3) (v.val % 3) ∧
               polOf (u.val / 3) (u.val % 3) ≠ polOf (v.val / 3) (v.val % 3)))
          symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun heq ↦ Or.inl heq.symm)
            fun ⟨hv, hp⟩ ↦ Or.inr ⟨hv.symm, hp.symm⟩⟩⟩
          loopless := ⟨fun _ h ↦ h.1 rfl⟩ }⟩, Φ.clauses.length)) := rfl

@[simp, grind =]
lemma threeSATToIndependentSet_numVertices (Φ : ThreeSATInstance) :
    (threeSATToIndependentSet Φ).1.1 = 3 * Φ.clauses.length := rfl

@[simp, grind =]
lemma threeSATToIndependentSet_target (Φ : ThreeSATInstance) :
    (threeSATToIndependentSet Φ).2 = Φ.clauses.length := rfl

private lemma threeSATToIndependentSet_adj_iff (Φ : ThreeSATInstance)
    (u v : Fin (3 * Φ.clauses.length)) :
    (threeSATToIndependentSet Φ).1.2.Adj u v ↔
      u ≠ v ∧
      (u.val / 3 = v.val / 3 ∨
        (clauseSlotVar Φ (u.val / 3) (u.val % 3) = clauseSlotVar Φ (v.val / 3) (v.val % 3) ∧
         clauseSlotPol Φ (u.val / 3) (u.val % 3) ≠ clauseSlotPol Φ (v.val / 3) (v.val % 3))) :=
             Iff.rfl

/-- Exact soundness and completeness of Karp's 3-SAT-to-Independent-Set reduction:
`threeSATToIndependentSet Φ ∈ independentSetLanguage` if and only if `Φ ∈ threeSATLanguage`. -/
theorem threeSATToIndependentSet_mem_iff (Φ : ThreeSATInstance) :
    threeSATToIndependentSet Φ ∈ independentSetLanguage ↔ Φ ∈ threeSATLanguage := by
  rw [mem_independentSetLanguage_iff, mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  dsimp only [threeSATToIndependentSet]
  constructor
  · rintro ⟨s, hs⟩
    let clauseOf : Fin (3 * Φ.clauses.length) → Fin Φ.clauses.length :=
      fun u ↦ ⟨u.val / 3, by omega⟩
    have hinj : Set.InjOn clauseOf s := by
      intro u hu v hv heq
      by_contra hne
      have hadj : (threeSATToIndependentSet Φ).1.2.Adj u v :=
        (threeSATToIndependentSet_adj_iff Φ u v).mpr
          ⟨hne, Or.inl (congrArg Fin.val heq)⟩
      exact hs.isIndepSet hu hv hne hadj
    have hcard_img : (s.image clauseOf).card = Φ.clauses.length := by
      rw [Finset.card_image_of_injOn hinj]
      exact hs.card_eq
    have himg_univ : s.image clauseOf = Finset.univ :=
      Finset.eq_univ_of_card (s.image clauseOf) (by simpa using hcard_img)
    classical
    let τ : Fin Φ.numVars → Bool := fun v ↦
      decide (∃ u ∈ s, clauseSlotVar Φ (u.val / 3) (u.val % 3) = v.val ∧
        clauseSlotPol Φ (u.val / 3) (u.val % 3) = true)
    refine ⟨τ, fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hj_mem : (⟨j, hj⟩ : Fin Φ.clauses.length) ∈ s.image clauseOf := by
      simp [himg_univ]
    obtain ⟨u, hus, hu_eq⟩ := Finset.mem_image.mp hj_mem
    have hu_div : u.val / 3 = j := congrArg Fin.val hu_eq
    let v_u : Fin Φ.numVars :=
      ⟨clauseSlotVar Φ j (u.val % 3), clauseSlotVar_lt hj (u.val % 3)⟩
    have htau_eq : τ v_u = clauseSlotPol Φ j (u.val % 3) := by
      cases hp : clauseSlotPol Φ j (u.val % 3)
      · rw [decide_eq_false_iff_not]
        rintro ⟨u', hu's, hv', hp'⟩
        have hne : u' ≠ u := by
          rintro rfl
          rw [hu_div, hp] at hp'; cases hp'
        have hadj : (threeSATToIndependentSet Φ).1.2.Adj u' u := by
          rw [threeSATToIndependentSet_adj_iff]
          refine ⟨hne, Or.inr ⟨?_, ?_⟩⟩
          · rw [hu_div]; exact hv'
          · rw [hu_div, hp, hp']; decide
        exact hs.isIndepSet hu's hus hne hadj
      · rw [decide_eq_true_iff]
        exact ⟨u, hus, by rw [hu_div], by rw [hu_div, hp]⟩
    exact clause_satisfies_of_slot hj (u.val % 3) τ htau_eq
  · rintro ⟨τ, hτ⟩
    classical
    let pickSlot : Fin Φ.clauses.length → Fin 3 := fun j ↦
      Classical.choose (exists_slot_of_clause_satisfies j.isLt
        (hτ (Φ.clauses[j.val]'j.isLt) (List.getElem_mem j.isLt)))
    have hpickSlot : ∀ j : Fin Φ.clauses.length,
        τ ⟨clauseSlotVar Φ j.val (pickSlot j).val, clauseSlotVar_lt j.isLt (pickSlot j).val⟩ =
          clauseSlotPol Φ j.val (pickSlot j).val := fun j ↦
      Classical.choose_spec (exists_slot_of_clause_satisfies j.isLt
        (hτ (Φ.clauses[j.val]'j.isLt) (List.getElem_mem j.isLt)))
    let pickVertex : Fin Φ.clauses.length → Fin (3 * Φ.clauses.length) :=
      fun j ↦ ⟨3 * j.val + (pickSlot j).val, by omega⟩
    have hinj : Function.Injective pickVertex := by
      intro j₁ j₂ h
      have hv := congrArg Fin.val h
      dsimp only [pickVertex] at hv
      have hj1 := (pickSlot j₁).isLt
      have hj2 := (pickSlot j₂).isLt
      exact Fin.ext (by omega)
    let s : Finset (Fin (3 * Φ.clauses.length)) := Finset.univ.image pickVertex
    refine ⟨s, ⟨?_, ?_⟩⟩
    · intro u₁ hu₁ u₂ hu₂ hne
      obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu₁)
      obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu₂)
      have hjne : j₁ ≠ j₂ := fun h ↦ hne (congrArg pickVertex h)
      have hdiv1 : (pickVertex j₁).val / 3 = j₁.val := by
        dsimp only [pickVertex]; have := (pickSlot j₁).isLt; omega
      have hdiv2 : (pickVertex j₂).val / 3 = j₂.val := by
        dsimp only [pickVertex]; have := (pickSlot j₂).isLt; omega
      have hmod1 : (pickVertex j₁).val % 3 = (pickSlot j₁).val := by
        dsimp only [pickVertex]; have := (pickSlot j₁).isLt; omega
      have hmod2 : (pickVertex j₂).val % 3 = (pickSlot j₂).val := by
        dsimp only [pickVertex]; have := (pickSlot j₂).isLt; omega
      dsimp only
      rintro ⟨_, hdiv | ⟨hvar, hpol⟩⟩
      · rw [hdiv1, hdiv2] at hdiv
        exact hjne (Fin.ext hdiv)
      · rw [hdiv1, hdiv2, hmod1, hmod2] at hvar hpol
        have hfin : (⟨clauseSlotVar Φ j₁.val (pickSlot j₁).val,
            clauseSlotVar_lt j₁.isLt (pickSlot j₁).val⟩ : Fin Φ.numVars) =
            ⟨clauseSlotVar Φ j₂.val (pickSlot j₂).val, clauseSlotVar_lt j₂.isLt
                (pickSlot j₂).val⟩ :=
          Fin.ext hvar
        have h1 := hpickSlot j₁
        have h2 := hpickSlot j₂
        rw [hfin, h2] at h1
        exact hpol h1.symm
    · change (Finset.univ.image pickVertex).card = Φ.clauses.length
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.flatMap_map]; exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).map f = (List.range n).map g := by
  have hfin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [← hfin, List.map_map]; exact List.map_congr_left fun i _ ↦ h i

private lemma poly_clauseSlotVar {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fj fr : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hj : ComputableInPolyTime ea unaryUnit fj)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ clauseSlotVar (fΦ x) (fj x) (fr x)) :=
  (ComputableInPolyTime.ite (peq hr (pconst 0))
    ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Var)
    (ComputableInPolyTime.ite (peq hr (pconst 1))
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Var)
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Var))).of_eq fun x ↦ by
    simp [clauseSlotVar]

private lemma poly_clauseSlotPol {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fΦ : α → ThreeSATInstance} {fj fr : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hj : ComputableInPolyTime ea unaryUnit fj)
    (hr : ComputableInPolyTime ea unaryUnit fr) :
    ComputableInPolyTime ea encodeBool (fun x ↦ clauseSlotPol (fΦ x) (fj x) (fr x)) :=
  (ComputableInPolyTime.ite (peq hr (pconst 0))
    ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Pol)
    (ComputableInPolyTime.ite (peq hr (pconst 1))
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Pol)
      ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Pol))).of_eq fun x ↦ by
    simp [clauseSlotPol]

/-- `threeSATToIndependentSet` is computable in polynomial time from `encodeThreeSAT` to
`encodeIndependentSet`. -/
theorem computableInPolyTime_threeSATToIndependentSet :
    ComputableInPolyTime encodeThreeSAT encodeIndependentSet threeSATToIndependentSet := by
  let enc1 := encodeProdList encodeThreeSAT unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hΦ : ComputableInPolyTime enc2 encodeThreeSAT (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.1) :=
    pfst.comp pfst
  have hu : ComputableInPolyTime enc2 unaryUnit (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.1.2) :=
    pfst.comp psnd
  have hv : ComputableInPolyTime enc2 unaryUnit (fun q : (ThreeSATInstance × ℕ) × ℕ ↦ q.2) :=
    psnd
  have hju := pdiv hu (pconst 3)
  have hru := pmod hu (pconst 3)
  have hjv := pdiv hv (pconst 3)
  have hrv := pmod hv (pconst 3)
  have hne := (peq hu hv).not
  have hsame := peq hju hjv
  have hvar := peq (poly_clauseSlotVar hΦ hju hru) (poly_clauseSlotVar hΦ hjv hrv)
  have hpol := ((poly_clauseSlotPol hΦ hju hru).beq_bool (poly_clauseSlotPol hΦ hjv hrv)).not
  have hedge : ComputableInPolyTime enc2 encodeBool
      (fun q : (ThreeSATInstance × ℕ) × ℕ ↦
        decide (q.1.2 ≠ q.2) &&
          (decide (q.1.2 / 3 = q.2 / 3) ||
            (decide (clauseSlotVar q.1.1 (q.1.2 / 3) (q.1.2 % 3) =
              clauseSlotVar q.1.1 (q.2 / 3) (q.2 % 3)) &&
             !(clauseSlotPol q.1.1 (q.1.2 / 3) (q.1.2 % 3) ==
               clauseSlotPol q.1.1 (q.2 / 3) (q.2 % 3))))) :=
    hne.and (hsame.or (hvar.and hpol))
  have hbound3m1 : ComputableInPolyTime enc1 unaryUnit
      (fun p : ThreeSATInstance × ℕ ↦ 3 * p.1.clauses.length) :=
    pmul (pconst 3) (pfst.comp computableInPolyTime_numClauses_threeSAT)
  have hrow := hbound3m1.build_bool_list hedge
  have hbound3m : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ : ThreeSATInstance ↦ 3 * Φ.clauses.length) :=
    pmul (pconst 3) computableInPolyTime_numClauses_threeSAT
  have hbits := hbound3m.build_flatMap_bool hrow
  have hg : ComputableInPolyTime encodeThreeSAT (id : List (Bool ⊕ Unit) → List (Bool ⊕ Unit))
      (fun Φ ↦
        ((List.range (3 * Φ.clauses.length)).flatMap fun u ↦
          (List.range (3 * Φ.clauses.length)).map fun v ↦
            decide (u ≠ v) &&
              (decide (u / 3 = v / 3) ||
                (decide (clauseSlotVar Φ (u / 3) (u % 3) = clauseSlotVar Φ (v / 3) (v % 3)) &&
                 !(clauseSlotPol Φ (u / 3) (u % 3) ==
                   clauseSlotPol Φ (v / 3) (v % 3))))).map
            Sum.inl ++
          (unaryUnit Φ.clauses.length).map Sum.inr) := by
    rcases computableInPolyTime_iff.mp
      (hbits.prodMk computableInPolyTime_numClauses_threeSAT) with ⟨M⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
         time := M.time, outputsFun := fun Φ ↦ by
           simpa [encodeProdList_apply] using M.outputsFun Φ }⟩
  refine hg.of_encode_eq fun Φ ↦ ?_
  rw [encodeIndependentSet_apply, threeSATToIndependentSet_target]
  congr 2
  rw [SimpleGraph.encodeFinGraph_def]
  dsimp only [threeSATToIndependentSet]
  refine flatMap_finRange_eq_range (3 * Φ.clauses.length) _ _ fun u ↦ ?_
  refine map_finRange_eq_range (3 * Φ.clauses.length) _ _ fun v ↦ ?_
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, ne_eq, Fin.ext_iff]
  dsimp only [clauseSlotVar, clauseSlotPol]
  exact Iff.rfl

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `independentSetLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_independentSet :
    PolyTimeManyOneReducible encodeThreeSAT encodeIndependentSet
      threeSATLanguage independentSetLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToIndependentSet, computableInPolyTime_threeSATToIndependentSet,
      fun Φ ↦ (threeSATToIndependentSet_mem_iff Φ).symm⟩

/-- **Karp's Theorem**: `independentSetLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeIndependentSet`. -/
theorem independentSetLanguage_isNPHard :
    IsNPHard encodeIndependentSet independentSetLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_independentSet

/-- **Karp's Theorem**: `independentSetLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeIndependentSet`. -/
theorem independentSetLanguage_isNPComplete :
    IsNPComplete encodeIndependentSet independentSetLanguage :=
  IsNPComplete.of_threeSAT_reducible independentSetLanguage_inNP
    polyTimeManyOneReducible_threeSAT_independentSet

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for Independent Set**: `independentSetLanguage`
belongs to `InP encodeIndependentSet` if and only if `InP encodeIndependentSet` and
`InNP encodeIndependentSet` coincide on all decision languages over `IndependentSetInstance`. -/
theorem inP_independentSetLanguage_iff_eq :
    InP encodeIndependentSet independentSetLanguage ↔
      {S : Set IndependentSetInstance | InP encodeIndependentSet S} =
        {S : Set IndependentSetInstance | InNP encodeIndependentSet S} :=
  independentSetLanguage_isNPComplete.inP_iff_eq

/-- Concrete yes-instance witness under Karp's reduction:
`threeSATToIndependentSet satWitnessThreeSAT ∈ independentSetLanguage`. -/
theorem threeSATToIndependentSet_satWitness_mem :
    threeSATToIndependentSet satWitnessThreeSAT ∈ independentSetLanguage :=
  (threeSATToIndependentSet_mem_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem

/-- Concrete no-instance witness under Karp's reduction:
`threeSATToIndependentSet unsatWitnessThreeSAT ∉ independentSetLanguage`. -/
theorem threeSATToIndependentSet_unsatWitness_not_mem :
    threeSATToIndependentSet unsatWitnessThreeSAT ∉ independentSetLanguage :=
  fun h ↦
    unsatWitnessThreeSAT_not_mem ((threeSATToIndependentSet_mem_iff unsatWitnessThreeSAT).mp h)

end Computability
