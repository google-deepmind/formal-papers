module

public import PaperLib.Computability.Complexity.IndependentSet
public import PaperLib.Computability.Complexity.PvsNP

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Canonical Clique, $\mathrm{NP}$-Completeness, and Search-to-Decision Self-Reducibility

Develops the canonical `Clique` decision problem (`Computability.CliqueInstance`,
`Computability.encodeClique`, `Computability.cliqueLanguage`) together with polynomial-time mask
verifiers and graph-complement duality with `IndependentSet`, establishes unconditional
$\mathrm{NP}$-completeness of `Clique` (`Computability.cliqueLanguage_isNPComplete`,
`Computability.inP_cliqueLanguage_iff_pEqNP`) relative to
`PaperLib.Computability.Complexity.PEqNP`, and
proves deterministic polynomial-time search-to-decision self-reducibility for `Clique` under
`PEqNP` (`Computability.exists_polyTime_clique_finder_of_pEqNP`) under standard Lean axioms.

## Main declarations

- **Canonical `Clique` carrier, encoding, language, & witnesses**:
  `Computability.CliqueInstance`, `Computability.encodeClique`,
  `Computability.encodeClique_injective`, `Computability.length_encodeClique`,
  `Computability.computableInPolyTime_graph_clique`,
  `Computability.computableInPolyTime_target_clique`,
  `Computability.computableInPolyTime_numVertices_clique`,
  `Computability.cliqueLanguage`, `Computability.mem_cliqueLanguage_iff_le_cliqueNum`,
  `Computability.mem_cliqueLanguage_iff_exists_isClique_le`,
  `Computability.zero_mem_cliqueLanguage`, `Computability.yesWitnessClique`,
  `Computability.noWitnessClique`, `Computability.exists_mem_and_not_mem_cliqueLanguage`.
- **Polynomial-time `Clique` mask verifiers, complement duality, & $\mathrm{NP}$-completeness**:
  `Computability.computableInPolyTime_decide_isNClique_mask`,
  `Computability.computableInPolyTime_decide_isClique_ge_mask`,
  `Computability.cliqueToIndependentSet`, `Computability.independentSetToClique`,
  `Computability.cliqueToIndependentSet_mem_iff`,
  `Computability.independentSetToClique_mem_iff`,
  `Computability.computableInPolyTime_cliqueToIndependentSet`,
  `Computability.computableInPolyTime_independentSetToClique`,
  `Computability.polyTimeManyOneReducible_clique_independentSet`,
  `Computability.polyTimeManyOneReducible_independentSet_clique`,
  `Computability.cliqueLanguage_inNP`, `Computability.cliqueLanguage_isNPHard`,
  `Computability.cliqueLanguage_isNPComplete`, `Computability.inP_cliqueLanguage_iff_pEqNP`,
  `Computability.inP_cliqueLanguage_iff_eq`.
- **Search-to-decision self-reducibility**:
  `Computability.exists_polyTime_clique_finder_of_pEqNP`.

## References

* Amir Ali Ahmadi, Georgina Hall, *On Approximate Computation of Critical Points*,
  arXiv:2601.21917 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability

open PaperLib.Computability.Complexity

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

private lemma pgetD {f : α → List Bool} {g : α → ℕ} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

end LocalCombinators

/-! ### Section 1: Canonical `Clique` Carrier, Encoding, Language, and Witnesses -/

/-- Canonical carrier for the `Clique` decision problem: a finite simple graph
`⟨n, G⟩ : SimpleGraph.FinGraph` paired with a target clique cardinality `k : ℕ`. -/
abbrev CliqueInstance : Type := SimpleGraph.FinGraph × ℕ

/-- Canonical bit-and-unary encoding of `(G, k) : CliqueInstance`, pairing the row-major
adjacency-matrix bit-string `SimpleGraph.encodeFinGraph G` with `unaryUnit k`. -/
noncomputable def encodeClique : CliqueInstance → List (Bool ⊕ Unit) :=
  encodeProdList SimpleGraph.encodeFinGraph unaryUnit

lemma encodeClique_def (I : CliqueInstance) :
    encodeClique I = encodeProdList SimpleGraph.encodeFinGraph unaryUnit I := rfl

@[simp, grind =]
lemma encodeClique_apply (G : SimpleGraph.FinGraph) (k : ℕ) :
    encodeClique (G, k) =
      (SimpleGraph.encodeFinGraph G).map Sum.inl ++ (unaryUnit k).map Sum.inr :=
  encodeProdList_apply SimpleGraph.encodeFinGraph unaryUnit G k

@[simp, grind =]
lemma length_encodeClique (I : CliqueInstance) :
    (encodeClique I).length = I.1.1 * I.1.1 + I.2 := by
  simp [encodeClique_def]

/-- `encodeClique` is injective on `CliqueInstance`. -/
theorem encodeClique_injective : Function.Injective encodeClique := by
  rintro ⟨G₁, k₁⟩ ⟨G₂, k₂⟩ h
  have hG : SimpleGraph.encodeFinGraph G₁ = SimpleGraph.encodeFinGraph G₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeClique_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hk : k₁ = k₂ := by
    have hflt := congrArg (fun l : List (Bool ⊕ Unit) ↦ (l.filterMap Sum.getRight?).length) h
    simpa [encodeClique_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (SimpleGraph.encodeFinGraph_injective hG) hk

/-- Extracting the underlying graph `I.1 : SimpleGraph.FinGraph` from `I : CliqueInstance` is
computable in polynomial time. -/
theorem computableInPolyTime_graph_clique :
    ComputableInPolyTime encodeClique SimpleGraph.encodeFinGraph Prod.fst :=
  computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting the target clique size `I.2 : ℕ` (in unary) from `I : CliqueInstance` is computable
in polynomial time. -/
theorem computableInPolyTime_target_clique :
    ComputableInPolyTime encodeClique unaryUnit Prod.snd :=
  computableInPolyTime_snd SimpleGraph.encodeFinGraph unaryUnit

private lemma finGraph_bits_poly :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma finGraph_numVertices_poly :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun G ↦ G.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun G ↦ by
    dsimp only [Function.comp_apply]; rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

/-- Extracting the vertex count `I.1.1 : ℕ` (in unary) from `I : CliqueInstance` via `Nat.sqrt` on
the adjacency-matrix bit-length is computable in polynomial time. -/
theorem computableInPolyTime_numVertices_clique :
    ComputableInPolyTime encodeClique unaryUnit (fun I ↦ I.1.1) :=
  computableInPolyTime_graph_clique.comp finGraph_numVertices_poly

/-- The canonical `Clique` decision language: pairs `(⟨n, G⟩, k)` such that `G` contains a clique
of cardinality `k`. -/
def cliqueLanguage : Set CliqueInstance := {I | ∃ s : Finset (Fin I.1.1), I.1.2.IsNClique I.2 s}

lemma cliqueLanguage_def :
    cliqueLanguage = {I : CliqueInstance | ∃ s : Finset (Fin I.1.1), I.1.2.IsNClique I.2 s} := rfl

@[simp, grind =]
lemma mem_cliqueLanguage_iff {I : CliqueInstance} :
    I ∈ cliqueLanguage ↔ ∃ s : Finset (Fin I.1.1), I.1.2.IsNClique I.2 s := Iff.rfl

/-- Characterization of `cliqueLanguage` in terms of `SimpleGraph.cliqueNum`: `(G, k)` belongs to
`cliqueLanguage` if and only if `k ≤ G.2.cliqueNum`. -/
theorem mem_cliqueLanguage_iff_le_cliqueNum (I : CliqueInstance) :
    I ∈ cliqueLanguage ↔ I.2 ≤ I.1.2.cliqueNum :=
  ⟨fun ⟨_, hs⟩ ↦ hs.card_eq ▸ hs.isClique.card_le_cliqueNum, fun hle ↦ by
    obtain ⟨s, hs⟩ := I.1.2.exists_isNClique_cliqueNum
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq (hle.trans_eq hs.card_eq.symm)
    exact ⟨t, ⟨hs.isClique.subset (Finset.coe_subset.mpr hts), htcard⟩⟩⟩

/-- Downward-closed subset formulation of `cliqueLanguage`: `I ∈ cliqueLanguage` if and only if `G`
admits a clique of cardinality at least `I.2`. -/
theorem mem_cliqueLanguage_iff_exists_isClique_le (I : CliqueInstance) :
    I ∈ cliqueLanguage ↔
      ∃ s : Finset (Fin I.1.1), I.1.2.IsClique (s : Set (Fin I.1.1)) ∧ I.2 ≤ s.card :=
  ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs.isClique, hs.card_eq.ge⟩, fun ⟨_, hs, hcard⟩ ↦ by
    obtain ⟨t, hts, htcard⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨t, ⟨hs.subset (Finset.coe_subset.mpr hts), htcard⟩⟩⟩

/-- Every finite graph admits a clique of cardinality `0`. -/
theorem zero_mem_cliqueLanguage (G : SimpleGraph.FinGraph) : (G, 0) ∈ cliqueLanguage :=
  ⟨∅, by simp⟩

/-- Concrete positive `Clique` witness: a 3-vertex graph with single edge `{0, 1}` and target
`k = 2` (witnessed by `{0, 1}`). -/
def yesWitnessClique : CliqueInstance :=
  (⟨3,
    { Adj := fun u v ↦ (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)
      symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h0, h1⟩ ↦ Or.inr ⟨h1, h0⟩)
        (fun ⟨h1, h0⟩ ↦ Or.inl ⟨h0, h1⟩)⟩
      loopless := ⟨fun _ h ↦ by rcases h with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> omega⟩ }⟩, 2)

/-- Concrete negative `Clique` witness: a 3-vertex graph with single edge `{0, 1}` and target
`k = 3`. -/
def noWitnessClique : CliqueInstance := (yesWitnessClique.1, 3)

/-- `yesWitnessClique` belongs to `cliqueLanguage`. -/
theorem yesWitnessClique_mem : yesWitnessClique ∈ cliqueLanguage := by
  rw [mem_cliqueLanguage_iff]; dsimp only [yesWitnessClique]
  refine ⟨{0, 1}, ⟨fun u hu v hv huv ↦ ?_, by decide⟩⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact (huv rfl).elim
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact (huv rfl).elim

/-- `noWitnessClique` does not belong to `cliqueLanguage`. -/
theorem noWitnessClique_not_mem : noWitnessClique ∉ cliqueLanguage := by
  rw [mem_cliqueLanguage_iff]; dsimp only [noWitnessClique, yesWitnessClique]
  rintro ⟨s, hs⟩; rw [SimpleGraph.isNClique_iff] at hs
  have hsub : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hs.2)
  rcases hs.1 (by simp [hsub] : (0 : Fin 3) ∈ (s : Set (Fin 3)))
      (by simp [hsub] : (2 : Fin 3) ∈ (s : Set (Fin 3))) (by decide) with ⟨_, h⟩ | ⟨h, _⟩ <;>
    exact absurd h (by decide)

/-- Non-vacuity: `cliqueLanguage` is nontrivial (contains both yes- and no-instances). -/
theorem exists_mem_and_not_mem_cliqueLanguage :
    ∃ I₁ I₂ : CliqueInstance, I₁ ∈ cliqueLanguage ∧ I₂ ∉ cliqueLanguage :=
  ⟨yesWitnessClique, noWitnessClique, yesWitnessClique_mem, noWitnessClique_not_mem⟩

/-! ### Section 3: `Clique` Mask Verifiers and Complement $\mathrm{NP}$-Completeness -/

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
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
    congr 1; ext x; simp
  rw [← hlen, show List.range n = (List.finRange n).map Fin.val from
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.filter_map, List.length_map]
  congr 1; exact List.filter_congr fun u _ ↦ by simp [u.isLt]

private lemma count_range_getD_eq_filter_card (n : ℕ) (w : List Bool) :
    ((List.range n).filter (fun u ↦ w.getD u false)).length =
      ((Finset.univ : Finset (Fin n)).filter (fun v : Fin n ↦ w.getD v.val false = true)).card := by
  rw [show (List.range n).filter (fun u ↦ w.getD u false) = (List.range n).filter
      (fun u ↦ if h : u < n then w.getD (⟨u, h⟩ : Fin n).val false else false) from
    List.filter_congr fun u hu ↦ by simp [List.mem_range.mp hu]]
  exact count_range_finset_filter n (fun v ↦ w.getD v.val false)

section CliqueMaskVerifiers

private lemma poly_decide_isClique_mask :
    ComputableInPolyTime (encodeProdList encodeClique (id : List Bool → List Bool)) encodeBool
      (fun p : CliqueInstance × List Bool ↦
        @decide (p.1.1.2.IsClique
          ↑(Finset.univ.filter fun v : Fin p.1.1.1 ↦ p.2.getD v.val false = true))
          (Classical.propDecidable _)) := by
  classical
  let enc := encodeProdList encodeClique (id : List Bool → List Bool)
  let encUV := encodeProdList (encodeProdList enc unaryUnit) unaryUnit
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : CliqueInstance × List Bool ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    (pfst.comp computableInPolyTime_graph_clique).comp finGraph_bits_poly
  have hn : ComputableInPolyTime enc unaryUnit (fun p : CliqueInstance × List Bool ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_numVertices_clique
  have hbitsV : ComputableInPolyTime encUV (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1.1) := (pfst.comp pfst).comp hbits
  have hnV : ComputableInPolyTime encUV unaryUnit (fun q ↦ q.1.1.1.1.1) := (pfst.comp pfst).comp hn
  have hwV : ComputableInPolyTime encUV (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have huV : ComputableInPolyTime encUV unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hvV : ComputableInPolyTime encUV unaryUnit Prod.snd := psnd
  have hpairUV := (((pgetD hwV huV).not.or (pgetD hwV hvV).not).or (peq huV hvV)).or
    (pgetD hbitsV (padd (pmul huV hnV) hvV))
  refine (hn.forall_lt ((pfst.comp hn).forall_lt hpairUV)).of_eq fun ⟨I, w⟩ ↦ ?_
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, Function.comp_apply]
  refine ⟨fun hall u hu v hv hne ↦ ?_, fun hcl u hu v hv ↦ ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have hbit := encodeFinGraph_getD_entry I.1 u v
    change (SimpleGraph.encodeFinGraph I.1).getD (u.val * I.1.1 + v.val) false = _ at hbit
    rcases hall u.val u.isLt v.val v.isLt with ((h | h) | h) | h
    · exact Bool.noConfusion (h.symm.trans hu)
    · exact Bool.noConfusion (h.symm.trans hv)
    · exact (hne (Fin.ext h)).elim
    · rw [hbit] at h; exact of_decide_eq_true h
  · by_cases hwu : w.getD u false = true
    · by_cases hwv : w.getD v false = true
      · by_cases heq : u = v
        · left; right; exact heq
        · right
          have hbit := encodeFinGraph_getD_entry I.1 ⟨u, hu⟩ ⟨v, hv⟩
          change (SimpleGraph.encodeFinGraph I.1).getD (u * I.1.1 + v) false = _ at hbit
          rw [hbit]
          exact decide_eq_true (hcl
            (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu⟩))
            (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv⟩))
            fun h ↦ heq (congrArg Fin.val h))
      · left; left; right; exact Bool.eq_false_iff.mpr hwv
    · left; left; left; exact Bool.eq_false_iff.mpr hwu

/-- Deciding whether the vertex subset selected by a Boolean bit-mask `w : List Bool` forms an exact
`I.2`-clique of `I.1` is computable in polynomial time. -/
theorem computableInPolyTime_decide_isNClique_mask :
    ComputableInPolyTime (encodeProdList encodeClique (id : List Bool → List Bool)) encodeBool
      (fun p : CliqueInstance × List Bool ↦
        @decide (p.1.1.2.IsNClique p.1.2
          (Finset.univ.filter fun v : Fin p.1.1.1 ↦ p.2.getD v.val false = true))
          (Classical.propDecidable _)) := by
  have hn :=
    (pfst (eb := (id : List Bool → List Bool))).comp computableInPolyTime_numVertices_clique
  have hk := (pfst (eb := (id : List Bool → List Bool))).comp computableInPolyTime_target_clique
  refine (poly_decide_isClique_mask.and (peq (hn.count_lt (pgetD (pfst.comp psnd) psnd)) hk)).of_eq
    fun ⟨I, w⟩ ↦ Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply, SimpleGraph.isNClique_iff,
    count_range_getD_eq_filter_card]

/-- Deciding whether the vertex subset selected by a Boolean bit-mask `w : List Bool` is a clique
of `I.1` of cardinality at least `I.2` is computable in polynomial time. -/
theorem computableInPolyTime_decide_isClique_ge_mask :
    ComputableInPolyTime (encodeProdList encodeClique (id : List Bool → List Bool)) encodeBool
      (fun p : CliqueInstance × List Bool ↦
        @decide (p.1.1.2.IsClique
            ↑(Finset.univ.filter fun v : Fin p.1.1.1 ↦ p.2.getD v.val false = true) ∧
          p.1.2 ≤ (Finset.univ.filter fun v : Fin p.1.1.1 ↦ p.2.getD v.val false = true).card)
          (Classical.propDecidable _)) := by
  have hn :=
    (pfst (eb := (id : List Bool → List Bool))).comp computableInPolyTime_numVertices_clique
  have hk := (pfst (eb := (id : List Bool → List Bool))).comp computableInPolyTime_target_clique
  refine (poly_decide_isClique_mask.and (ple hk (hn.count_lt (pgetD (pfst.comp psnd) psnd)))).of_eq
    fun ⟨I, w⟩ ↦ Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, Function.comp_apply,
    count_range_getD_eq_filter_card]

/-- `cliqueLanguage` belongs to `InNP encodeClique`. -/
theorem cliqueLanguage_inNP : InNP encodeClique cliqueLanguage := by
  classical
  refine inNP_iff.mpr ⟨Polynomial.X, _, computableInPolyTime_decide_isNClique_mask, fun I ↦ ?_⟩
  simp only [mem_cliqueLanguage_iff, Polynomial.eval_X, decide_eq_true_eq]
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun ⟨_, _, hw⟩ ↦ ⟨_, hw⟩⟩
  let w : List Bool := (List.finRange I.1.1).map fun v ↦ decide (v ∈ s)
  have hw_len : w.length ≤ (encodeClique I).length := by
    rw [List.length_map, List.length_finRange, length_encodeClique]
    have := Nat.le_mul_self I.1.1; omega
  have hset : (Finset.univ.filter fun v : Fin I.1.1 ↦ w.getD v.val false = true) = s := by
    ext v; simp [w, List.getD_eq_getElem?_getD]
  exact ⟨w, hw_len, hset.symm ▸ hs⟩

end CliqueMaskVerifiers

/-- Graph-complement involution mapping a `CliqueInstance` `(⟨n, G⟩, k)` to the dual
`IndependentSetInstance` `(⟨n, Gᶜ⟩, k)`. -/
def cliqueToIndependentSet : CliqueInstance → IndependentSetInstance :=
  fun ⟨⟨n, G⟩, k⟩ ↦ (⟨n, Gᶜ⟩, k)

lemma cliqueToIndependentSet_def (I : CliqueInstance) :
    cliqueToIndependentSet I = (⟨I.1.1, I.1.2ᶜ⟩, I.2) := by rcases I with ⟨⟨_, _⟩, _⟩; rfl

@[simp, grind =]
lemma cliqueToIndependentSet_apply (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ) :
    cliqueToIndependentSet (⟨n, G⟩, k) = (⟨n, Gᶜ⟩, k) := rfl

/-- Graph-complement involution mapping an `IndependentSetInstance` `(⟨n, G⟩, k)` to the dual
`CliqueInstance` `(⟨n, Gᶜ⟩, k)`. -/
def independentSetToClique : IndependentSetInstance → CliqueInstance :=
  fun ⟨⟨n, G⟩, k⟩ ↦ (⟨n, Gᶜ⟩, k)

lemma independentSetToClique_def (I : IndependentSetInstance) :
    independentSetToClique I = (⟨I.1.1, I.1.2ᶜ⟩, I.2) := by rcases I with ⟨⟨_, _⟩, _⟩; rfl

@[simp, grind =]
lemma independentSetToClique_apply (n : ℕ) (G : SimpleGraph (Fin n)) (k : ℕ) :
    independentSetToClique (⟨n, G⟩, k) = (⟨n, Gᶜ⟩, k) := rfl

@[simp, grind =]
lemma independentSetToClique_cliqueToIndependentSet (I : CliqueInstance) :
    independentSetToClique (cliqueToIndependentSet I) = I := by rcases I with ⟨⟨_, _⟩, _⟩; simp

@[simp, grind =]
lemma cliqueToIndependentSet_independentSetToClique (I : IndependentSetInstance) :
    cliqueToIndependentSet (independentSetToClique I) = I := by rcases I with ⟨⟨_, _⟩, _⟩; simp

/-- Complement duality between `cliqueLanguage` and `independentSetLanguage`:
`cliqueToIndependentSet I ∈ independentSetLanguage` iff `I ∈ cliqueLanguage`. -/
theorem cliqueToIndependentSet_mem_iff (I : CliqueInstance) :
    cliqueToIndependentSet I ∈ independentSetLanguage ↔ I ∈ cliqueLanguage := by
  rcases I with ⟨⟨_, _⟩, _⟩; simp [mem_independentSetLanguage_iff, mem_cliqueLanguage_iff]

/-- Complement duality between `independentSetLanguage` and `cliqueLanguage`:
`independentSetToClique I ∈ cliqueLanguage` iff `I ∈ independentSetLanguage`. -/
theorem independentSetToClique_mem_iff (I : IndependentSetInstance) :
    independentSetToClique I ∈ cliqueLanguage ↔ I ∈ independentSetLanguage := by
  rcases I with ⟨⟨_, _⟩, _⟩; simp [mem_cliqueLanguage_iff, mem_independentSetLanguage_iff]

private lemma flatMap_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → List β) (g : ℕ → List β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).flatMap f = (List.range n).flatMap g := by
  rw [← show (List.finRange n).map Fin.val = List.range n from
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.flatMap_map]
  exact List.flatMap_congr fun i _ ↦ h i

private lemma map_finRange_eq_range {β : Type*} (n : ℕ) (f : Fin n → β) (g : ℕ → β)
    (h : ∀ i : Fin n, f i = g i.val) :
    (List.finRange n).map f = (List.range n).map g := by
  rw [← show (List.finRange n).map Fin.val = List.range n from
    List.ext_getElem (by simp) fun _ _ _ ↦ by simp, List.map_map]
  exact List.map_congr_left fun i _ ↦ h i

private lemma computableInPolyTime_complFinGraph :
    ComputableInPolyTime SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph
      (fun G : SimpleGraph.FinGraph ↦ (⟨G.1, G.2ᶜ⟩ : SimpleGraph.FinGraph)) := by
  let enc2 := encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1) :=
    (pfst.comp pfst).comp finGraph_bits_poly
  have hn2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.1.1) :=
    (pfst.comp pfst).comp finGraph_numVertices_poly
  have hu2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hentry := (peq hu2 psnd).not.and (pgetD hbits2 (padd (pmul hu2 hn2) psnd)).not
  refine (finGraph_numVertices_poly.build_flatMap_bool
    ((pfst.comp finGraph_numVertices_poly).build_bool_list hentry)).of_encode_eq fun ⟨n, G⟩ ↦ ?_
  rw [SimpleGraph.encodeFinGraph_def]; dsimp only
  refine flatMap_finRange_eq_range n _ _ fun i ↦ map_finRange_eq_range n _ _ fun j ↦ ?_
  have hbit := encodeFinGraph_getD_entry ⟨n, G⟩ i j
  change (SimpleGraph.encodeFinGraph ⟨n, G⟩).getD (i.val * n + j.val) false = _ at hbit
  rw [hbit]; classical exact Bool.eq_iff_iff.mpr (by simp [SimpleGraph.compl_adj, Fin.ext_iff])

/-- `cliqueToIndependentSet` is computable in polynomial time. -/
theorem computableInPolyTime_cliqueToIndependentSet :
    ComputableInPolyTime encodeClique encodeIndependentSet cliqueToIndependentSet :=
  ((computableInPolyTime_graph_clique.comp computableInPolyTime_complFinGraph).prodMk
    computableInPolyTime_target_clique).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- `independentSetToClique` is computable in polynomial time. -/
theorem computableInPolyTime_independentSetToClique :
    ComputableInPolyTime encodeIndependentSet encodeClique independentSetToClique :=
  ((computableInPolyTime_graph_independentSet.comp computableInPolyTime_complFinGraph).prodMk
    computableInPolyTime_target_independentSet).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- Polynomial-time many-one reduction from `cliqueLanguage` to `independentSetLanguage`. -/
theorem polyTimeManyOneReducible_clique_independentSet :
    PolyTimeManyOneReducible encodeClique encodeIndependentSet
      cliqueLanguage independentSetLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨cliqueToIndependentSet,
    computableInPolyTime_cliqueToIndependentSet, fun I ↦ (cliqueToIndependentSet_mem_iff I).symm⟩

/-- Polynomial-time many-one reduction from `independentSetLanguage` to `cliqueLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_clique :
    PolyTimeManyOneReducible encodeIndependentSet encodeClique
      independentSetLanguage cliqueLanguage :=
  polyTimeManyOneReducible_iff.mpr ⟨independentSetToClique,
    computableInPolyTime_independentSetToClique, fun I ↦ (independentSetToClique_mem_iff I).symm⟩

/-- **Karp's Theorem**: `cliqueLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeClique`. -/
theorem cliqueLanguage_isNPHard : IsNPHard encodeClique cliqueLanguage :=
  IsNPHard.of_threeSAT_reducible
    (polyTimeManyOneReducible_threeSAT_independentSet.trans
      polyTimeManyOneReducible_independentSet_clique)

/-- **Karp's Theorem**: `cliqueLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeClique`. -/
theorem cliqueLanguage_isNPComplete : IsNPComplete encodeClique cliqueLanguage :=
  isNPComplete_iff.mpr ⟨cliqueLanguage_inNP, cliqueLanguage_isNPHard⟩

/-- `cliqueLanguage` belongs to `InP encodeClique` if and only if `PEqNP` holds. -/
theorem inP_cliqueLanguage_iff_pEqNP : InP encodeClique cliqueLanguage ↔ PEqNP :=
  ⟨fun hP ↦ pEqNP_iff_inP_threeSATLanguage.mpr
    (InP.of_manyOneReducible
      (polyTimeManyOneReducible_threeSAT_independentSet.trans
        polyTimeManyOneReducible_independentSet_clique) hP),
   fun h ↦ h _ _ cliqueLanguage_inNP⟩

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for `Clique`**: `cliqueLanguage` belongs to
`InP encodeClique` if and only if `InP encodeClique` and `InNP encodeClique` coincide on all
decision languages over `CliqueInstance`. -/
theorem inP_cliqueLanguage_iff_eq :
    InP encodeClique cliqueLanguage ↔
      {S : Set CliqueInstance | InP encodeClique S} =
        {S : Set CliqueInstance | InNP encodeClique S} :=
  cliqueLanguage_isNPComplete.inP_iff_eq

/-! ### Section 3: Deterministic Polynomial-Time Search-to-Decision Self-Reducibility -/

private def restrictFinGraph (G : SimpleGraph.FinGraph) (alive : List Bool) :
    SimpleGraph.FinGraph :=
  ⟨G.1,
    { Adj := fun u w ↦
        G.2.Adj u w ∧ alive.getD u.val false = true ∧ alive.getD w.val false = true
      symm := ⟨fun _ _ ⟨hadj, hu, hw⟩ ↦ ⟨hadj.symm, hw, hu⟩⟩
      loopless := ⟨fun _ h ↦ G.2.ne_of_adj h.1 rfl⟩ }⟩

private lemma isNClique_restrictFinGraph_iff {G : SimpleGraph.FinGraph} {alive : List Bool}
    {k : ℕ} (hk : 2 ≤ k) (s : Finset (Fin G.1)) :
    (restrictFinGraph G alive).2.IsNClique k s ↔
      G.2.IsNClique k s ∧
        s ⊆ Finset.univ.filter (fun v : Fin G.1 ↦ alive.getD v.val false = true) := by
  constructor
  · intro hs
    have hsubG : (restrictFinGraph G alive).2 ≤ G.2 := fun _ _ h ↦ h.1
    refine ⟨hs.mono hsubG, fun u hu ↦ ?_⟩
    have hcard : 0 < (s.erase u).card := by
      have hsc : s.card = k := hs.card_eq; have her := Finset.card_erase_of_mem hu; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
    obtain ⟨hwne, hws⟩ := Finset.mem_erase.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (hs.isClique hu hws hwne.symm).2.1⟩
  · rintro ⟨hs, hsub⟩
    exact ⟨fun u hu w hw hne ↦ ⟨hs.isClique hu hw hne,
      (Finset.mem_filter.mp (hsub hu)).2, (Finset.mem_filter.mp (hsub hw)).2⟩, hs.card_eq⟩

private def aliveInit (I : CliqueInstance) : List Bool := List.replicate I.1.1 true

private def aliveStep (d : CliqueInstance → Bool) (p : (CliqueInstance × ℕ) × List Bool) :
    List Bool :=
  let cand := p.2.set p.1.2 false
  if d (restrictFinGraph p.1.1.1 cand, p.1.1.2) then cand else p.2

private lemma getD_set_false_imp {L : List Bool} {idx u : ℕ}
    (h : (L.set idx false).getD u false = true) : L.getD u false = true := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_set] at h
  by_cases heq : idx = u
  · by_cases hlt : u < L.length <;> simp [heq, hlt] at h
  · simpa [heq, List.getD_eq_getElem?_getD] using h

private lemma length_iterUnary_aliveStep (d : CliqueInstance → Bool) (I : CliqueInstance)
    (j : ℕ) : (iterUnary (aliveStep d) aliveInit I j).length = I.1.1 := by
  induction j with
  | zero => simp [aliveInit]
  | succ j ih => rw [iterUnary_succ]; dsimp only [aliveStep]; split_ifs <;> simp [ih]

private lemma getD_iterUnary_aliveStep_mono (d : CliqueInstance → Bool) (I : CliqueInstance)
    {i j : ℕ} (hij : i ≤ j) {u : ℕ}
    (h : (iterUnary (aliveStep d) aliveInit I j).getD u false = true) :
    (iterUnary (aliveStep d) aliveInit I i).getD u false = true := by
  induction j with
  | zero => obtain rfl : i = 0 := by omega
            exact h
  | succ j ih =>
    by_cases hi : i = j + 1
    · subst hi; exact h
    · refine ih (by omega) ?_; rw [iterUnary_succ] at h; dsimp only [aliveStep] at h
      split_ifs at h <;> [exact getD_set_false_imp h; exact h]

private lemma mem_cliqueLanguage_iterUnary_aliveStep {d : CliqueInstance → Bool}
    (hdL : ∀ J, J ∈ cliqueLanguage ↔ d J = true) {I : CliqueInstance}
    (hI : I ∈ cliqueLanguage) (hk : 2 ≤ I.2) (j : ℕ) :
    (restrictFinGraph I.1 (iterUnary (aliveStep d) aliveInit I j), I.2) ∈ cliqueLanguage := by
  induction j with
  | zero =>
    rw [iterUnary_zero]; obtain ⟨s, hs⟩ := hI
    refine mem_cliqueLanguage_iff.mpr
      ⟨s, (isNClique_restrictFinGraph_iff (G := I.1) (alive := aliveInit I) hk s).mpr
        ⟨hs, fun _ _ ↦ by simp [aliveInit, List.getD_eq_getElem?_getD]⟩⟩
  | succ j ih =>
    rw [iterUnary_succ]; dsimp only [aliveStep]
    split_ifs with hd <;> [exact (hdL _).mpr hd; exact ih]

private lemma computableInPolyTime_restrictFinGraph :
    ComputableInPolyTime
      (encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool))
      SimpleGraph.encodeFinGraph
      (fun p : SimpleGraph.FinGraph × List Bool ↦ restrictFinGraph p.1 p.2) := by
  let enc0 := encodeProdList SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
  let enc2 := encodeProdList (encodeProdList enc0 unaryUnit) unaryUnit
  have hn0 : ComputableInPolyTime enc0 unaryUnit
      (fun p : SimpleGraph.FinGraph × List Bool ↦ p.1.1) :=
    pfst.comp finGraph_numVertices_poly
  have hbits2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦
        SimpleGraph.encodeFinGraph q.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp finGraph_bits_poly
  have halive2 : ComputableInPolyTime enc2 (id : List Bool → List Bool)
      (fun q : ((SimpleGraph.FinGraph × List Bool) × ℕ) × ℕ ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hn2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.1.1.1) := (pfst.comp pfst).comp hn0
  have hu2 : ComputableInPolyTime enc2 unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have hentry :=
    ((pgetD hbits2 (padd (pmul hu2 hn2) psnd)).and (pgetD halive2 hu2)).and (pgetD halive2 psnd)
  refine (hn0.build_flatMap_bool ((pfst.comp hn0).build_bool_list hentry)).of_encode_eq
    fun ⟨G, alive⟩ ↦ ?_
  rw [SimpleGraph.encodeFinGraph_def]; dsimp only [restrictFinGraph]
  refine flatMap_finRange_eq_range G.1 _ _ fun i ↦ map_finRange_eq_range G.1 _ _ fun j ↦ ?_
  have hbit := encodeFinGraph_getD_entry G i j
  change (SimpleGraph.encodeFinGraph G).getD (i.val * G.1 + j.val) false = _ at hbit
  rw [hbit]; classical exact Bool.eq_iff_iff.mpr (by simp [and_assoc])

/-- **Deterministic Polynomial-Time Search-to-Decision Self-Reducibility for `Clique`**: under
`PEqNP`, there exists a deterministic polynomial-time witness-finding algorithm `finder` that, on
every yes-instance `I = (⟨n, G⟩, k) ∈ cliqueLanguage`, outputs a length-`n` Boolean indicator mask
selecting an exact `k`-clique of `G`. -/
theorem exists_polyTime_clique_finder_of_pEqNP (h : PEqNP) :
    ∃ finder : CliqueInstance → List Bool,
      ComputableInPolyTime encodeClique (id : List Bool → List Bool) finder ∧
      ∀ I : CliqueInstance, I ∈ cliqueLanguage →
        (finder I).length = I.1.1 ∧
        I.1.2.IsNClique I.2
          (Finset.univ.filter fun v : Fin I.1.1 ↦ (finder I).getD v.val false = true) := by
  obtain ⟨d, hdL, hdP⟩ :=
    inP_iff.mp (h _ _ cliqueLanguage_inNP)
  let finder : CliqueInstance → List Bool := fun I ↦
    if decide (I.2 = 0) then List.replicate I.1.1 false
    else if decide (I.2 = 1) then
      if decide (I.1.1 = 0) then [] else true :: List.replicate (I.1.1 - 1) false
    else iterUnary (aliveStep d) aliveInit I I.1.1
  have hn := computableInPolyTime_numVertices_clique
  have hk := computableInPolyTime_target_clique
  have hinit : ComputableInPolyTime encodeClique (id : List Bool → List Bool) aliveInit :=
    (hn.prodMk (pconst true)).comp computableInPolyTime_list_replicate
  let encStep :=
    encodeProdList (encodeProdList encodeClique unaryUnit) (id : List Bool → List Bool)
  have hcand : ComputableInPolyTime encStep (id : List Bool → List Bool)
      (fun p : (CliqueInstance × ℕ) × List Bool ↦ p.2.set p.1.2 false) :=
    ((psnd.prodMk (pfst.comp psnd)).prodMk (pconst false)).comp computableInPolyTime_list_set
  have hGstep := (((pfst.comp pfst).comp computableInPolyTime_graph_clique).prodMk hcand).comp
    computableInPolyTime_restrictFinGraph
  have hstep : ComputableInPolyTime encStep (id : List Bool → List Bool) (aliveStep d) :=
    ComputableInPolyTime.ite ((hGstep.prodMk ((pfst.comp pfst).comp hk)).comp hdP) hcand psnd
  have hiter : ComputableInPolyTime encodeClique (id : List Bool → List Bool)
      (fun I ↦ iterUnary (aliveStep d) aliveInit I I.1.1) :=
    hn.iterate_unary hinit hstep Polynomial.X fun I _ _ ↦ by
      rw [length_iterUnary_aliveStep, Polynomial.eval_X, length_encodeClique]
      have := Nat.le_mul_self I.1.1; omega
  have hk0Branch := (hn.prodMk (pconst false)).comp computableInPolyTime_list_replicate
  have hk1Nonzero := ((pconst true).prodMk
    (((psub hn (pconst 1)).prodMk (pconst false)).comp computableInPolyTime_list_replicate)).comp
      computableInPolyTime_list_cons
  have hfinderP : ComputableInPolyTime encodeClique (id : List Bool → List Bool) finder :=
    ComputableInPolyTime.ite (peq hk (pconst 0)) hk0Branch
      (ComputableInPolyTime.ite (peq hk (pconst 1))
        (ComputableInPolyTime.ite (peq hn (pconst 0)) (pconst []) hk1Nonzero) hiter)
  refine ⟨finder, hfinderP, fun I hI ↦ ?_⟩
  by_cases hk0 : I.2 = 0
  · have hfn : finder I = List.replicate I.1.1 false := by simp [finder, hk0]
    rw [hfn, hk0]; refine ⟨List.length_replicate, ?_⟩
    have hempty : (Finset.univ.filter fun v : Fin I.1.1 ↦
        (List.replicate I.1.1 false).getD v.val false = true) = ∅ := by
      ext v; simp [List.getD_eq_getElem?_getD]
    rw [hempty]; simp
  · by_cases hk1 : I.2 = 1
    · obtain ⟨s₀, hs₀⟩ := hI
      have hn_pos : 0 < I.1.1 := by
        have hle := Finset.card_le_univ s₀; rw [hs₀.card_eq, Fintype.card_fin] at hle; omega
      have hfn : finder I = true :: List.replicate (I.1.1 - 1) false := by
        simp [finder, hk1, show I.1.1 ≠ 0 by omega]
      rw [hfn, hk1]; refine ⟨by simp; omega, ?_⟩
      have hsing : (Finset.univ.filter fun v : Fin I.1.1 ↦
          (true :: List.replicate (I.1.1 - 1) false).getD v.val false = true) = {⟨0, hn_pos⟩} := by
        ext ⟨v, hv⟩; cases v with
        | zero => simp
        | succ m => simp [List.getD_eq_getElem?_getD, show m < I.1.1 - 1 by omega]
      rw [hsing, SimpleGraph.isNClique_singleton]
    · have hk2 : 2 ≤ I.2 := by omega
      have hfn : finder I = iterUnary (aliveStep d) aliveInit I I.1.1 := by simp [finder, hk0, hk1]
      rw [hfn]; refine ⟨length_iterUnary_aliveStep d I I.1.1, ?_⟩
      obtain ⟨s, hs⟩ :=
        mem_cliqueLanguage_iff.mp (mem_cliqueLanguage_iterUnary_aliveStep hdL hI hk2 I.1.1)
      dsimp only at hs
      obtain ⟨hs_clq, hs_sub⟩ :=
        (isNClique_restrictFinGraph_iff (G := I.1)
          (alive := iterUnary (aliveStep d) aliveInit I I.1.1) hk2 s).mp hs
      have hset_eq : s = (Finset.univ.filter fun v : Fin I.1.1 ↦
          (iterUnary (aliveStep d) aliveInit I I.1.1).getD v.val false = true) := by
        refine Finset.Subset.antisymm hs_sub fun v hv ↦ ?_
        by_contra hv_not_mem
        have hv_succ : (iterUnary (aliveStep d) aliveInit I (v.val + 1)).getD v.val false = true :=
          getD_iterUnary_aliveStep_mono d I v.isLt (Finset.mem_filter.mp hv).2
        let cand := (iterUnary (aliveStep d) aliveInit I v.val).set v.val false
        have hcand_false : cand.getD v.val false = false := by
          have hlen : v.val < (iterUnary (aliveStep d) aliveInit I v.val).length := by
            rw [length_iterUnary_aliveStep]; exact v.isLt
          simp [cand, List.getD_eq_getElem?_getD, hlen]
        have hd_false : d (restrictFinGraph I.1 cand, I.2) = false := by
          cases hd_val : d (restrictFinGraph I.1 cand, I.2) with
          | false => rfl
          | true =>
            rw [iterUnary_succ] at hv_succ; dsimp only [aliveStep] at hv_succ
            rw [hd_val] at hv_succ; simp only [↓reduceIte] at hv_succ
            exact Bool.noConfusion (hcand_false.symm.trans hv_succ)
        have hnot_mem : (restrictFinGraph I.1 cand, I.2) ∉ cliqueLanguage :=
          fun hc ↦ Bool.noConfusion (((hdL _).mp hc).symm.trans hd_false)
        refine hnot_mem (mem_cliqueLanguage_iff.mpr
          ⟨s, (isNClique_restrictFinGraph_iff (G := I.1) (alive := cand) hk2 s).mpr
            ⟨hs_clq, fun u hu ↦ ?_⟩⟩)
        have hune : u.val ≠ v.val := fun heq ↦ hv_not_mem (Fin.ext heq ▸ hu)
        have hu_v : (iterUnary (aliveStep d) aliveInit I v.val).getD u.val false = true :=
          getD_iterUnary_aliveStep_mono d I v.isLt.le (Finset.mem_filter.mp (hs_sub hu)).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cand, List.getD_eq_getElem?_getD,
          List.getElem?_set, show ¬(v.val = u.val) from hune.symm, ↓reduceIte]
        rwa [← List.getD_eq_getElem?_getD]
      rwa [← hset_eq]

end Computability
