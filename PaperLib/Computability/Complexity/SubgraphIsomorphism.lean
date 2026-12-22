module

public import PaperLib.Computability.Complexity.IndependentSet
public import Mathlib.Combinatorics.SimpleGraph.Copy

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Canonical Subgraph Isomorphism and Unconditional $\mathrm{NP}$-Completeness

Formalizes the canonical Subgraph Isomorphism decision problem
(`Computability.SubgraphIsoInstance`, `Computability.subgraphIsoLanguage`) over paired row-major
adjacency-matrix encodings (`Computability.encodeSubgraphIso`), proves equivalent characterizations
via `SimpleGraph.Copy`, subgraph isomorphisms, and adjacency-preserving vertex injections,
establishes deterministic polynomial-time tractability on edgeless pattern graphs
(`Computability.inP_edgelessPattern_subgraphIso`) alongside general $\mathrm{NP}$ membership
(`Computability.subgraphIsoLanguage_inNP`), and constructs the clique-in-complement Karp reduction
(`Computability.independentSetToSubgraphIso`) from `Computability.independentSetLanguage` to prove
unconditional $\mathrm{NP}$-completeness (`Computability.subgraphIsoLanguage_isNPComplete`) and the
$\mathrm{P} = \mathrm{NP}$ collapse criterion (`Computability.inP_subgraphIsoLanguage_iff_eq`)
under standard Lean axioms.

## Main declarations

- **Carrier, encoding, characterizations, & witnesses**:
  `Computability.SubgraphIsoInstance`, `Computability.encodeSubgraphIso`,
  `Computability.length_encodeSubgraphIso`, `Computability.encodeSubgraphIso_injective`,
  `Computability.subgraphIsoLanguage`,
  `Computability.mem_subgraphIsoLanguage_iff_nonempty_copy`,
  `Computability.mem_subgraphIsoLanguage_iff_exists_iso_subgraph`,
  `Computability.mem_subgraphIsoLanguage_iff_exists_injective`,
  `Computability.refl_mem_subgraphIsoLanguage`,
  `Computability.bot_mem_subgraphIsoLanguage_iff_le`,
  `Computability.yesWitnessSubgraphIso`, `Computability.noWitnessSubgraphIso`,
  `Computability.exists_mem_and_not_mem_subgraphIsoLanguage`.
- **Token extractors, tractable edgeless base case, & $\mathrm{NP}$ membership**:
  `Computability.computableInPolyTime_fst_subgraphIso`,
  `Computability.computableInPolyTime_snd_subgraphIso`,
  `Computability.computableInPolyTime_numVertices1_subgraphIso`,
  `Computability.computableInPolyTime_numVertices2_subgraphIso`,
  `Computability.inP_edgelessPattern_subgraphIso`,
  `Computability.subgraphIsoLanguage_inNP`.
- **Karp reduction & unconditional $\mathrm{NP}$-completeness**:
  `Computability.independentSetToSubgraphIso`,
  `Computability.independentSetToSubgraphIso_mem_iff`,
  `Computability.computableInPolyTime_independentSetToSubgraphIso`,
  `Computability.polyTimeManyOneReducible_independentSet_subgraphIso`,
  `Computability.polyTimeManyOneReducible_threeSAT_subgraphIso`,
  `Computability.subgraphIsoLanguage_isNPHard`,
  `Computability.subgraphIsoLanguage_isNPComplete`,
  `Computability.inP_subgraphIsoLanguage_iff_eq`,
  `Computability.independentSetToSubgraphIso_yesWitness_mem`,
  `Computability.independentSetToSubgraphIso_noWitness_not_mem`.
-/

public section

namespace Computability

open scoped SimpleGraph

/-! ### Section 1: Carrier, Encoding, Decision Language, and Characterizations -/

/-- Canonical carrier for the Subgraph Isomorphism decision problem: an ordered pair `(G₁, G₂)` of
finite simple graphs where `G₁` is the host graph and `G₂` is the pattern graph. -/
abbrev SubgraphIsoInstance : Type := SimpleGraph.FinGraph × SimpleGraph.FinGraph

/-- Canonical finite-alphabet encoding of `(G₁, G₂) : SubgraphIsoInstance`, pairing the row-major
adjacency-matrix bit-strings `SimpleGraph.encodeFinGraph G₁` and
`SimpleGraph.encodeFinGraph G₂`. -/
noncomputable def encodeSubgraphIso : SubgraphIsoInstance → List (Bool ⊕ Bool) :=
  encodeProdList SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph

lemma encodeSubgraphIso_def (I : SubgraphIsoInstance) :
    encodeSubgraphIso I =
      encodeProdList SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph I := by
  rfl

@[simp, grind =]
lemma encodeSubgraphIso_apply (G₁ G₂ : SimpleGraph.FinGraph) :
    encodeSubgraphIso (G₁, G₂) =
      (SimpleGraph.encodeFinGraph G₁).map Sum.inl ++
        (SimpleGraph.encodeFinGraph G₂).map Sum.inr := by
  exact encodeProdList_apply SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph G₁ G₂

@[simp, grind =]
lemma length_encodeSubgraphIso (I : SubgraphIsoInstance) :
    (encodeSubgraphIso I).length = I.1.1 * I.1.1 + I.2.1 * I.2.1 := by
  simp [encodeSubgraphIso_def]

/-- `encodeSubgraphIso` is injective on `SubgraphIsoInstance`. -/
theorem encodeSubgraphIso_injective : Function.Injective encodeSubgraphIso := by
  rintro ⟨G₁, H₁⟩ ⟨G₂, H₂⟩ h
  have hG : SimpleGraph.encodeFinGraph G₁ = SimpleGraph.encodeFinGraph G₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeSubgraphIso_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hH : SimpleGraph.encodeFinGraph H₁ = SimpleGraph.encodeFinGraph H₂ := by
    have hflt := congrArg (List.filterMap Sum.getRight?) h
    simpa [encodeSubgraphIso_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (SimpleGraph.encodeFinGraph_injective hG)
    (SimpleGraph.encodeFinGraph_injective hH)

/-- The canonical Subgraph Isomorphism decision language: pairs `(G₁, G₂)` such that the pattern
graph `G₂.2` is isomorphic to a subgraph of the host graph `G₁.2` (`G₂.2 ⊑ G₁.2`). -/
def subgraphIsoLanguage : Set SubgraphIsoInstance :=
  {I | I.2.2 ⊑ I.1.2}

lemma subgraphIsoLanguage_def :
    subgraphIsoLanguage = {I : SubgraphIsoInstance | I.2.2 ⊑ I.1.2} := by
  rfl

@[simp, grind =]
lemma mem_subgraphIsoLanguage_iff {I : SubgraphIsoInstance} :
    I ∈ subgraphIsoLanguage ↔ I.2.2 ⊑ I.1.2 := by
  rfl

/-- `I ∈ subgraphIsoLanguage` if and only if `I.2.2.Copy I.1.2` is nonempty. -/
theorem mem_subgraphIsoLanguage_iff_nonempty_copy (I : SubgraphIsoInstance) :
    I ∈ subgraphIsoLanguage ↔ Nonempty (I.2.2.Copy I.1.2) := by
  rfl

/-- `I ∈ subgraphIsoLanguage` if and only if `I.1.2` has a subgraph isomorphic to `I.2.2`. -/
theorem mem_subgraphIsoLanguage_iff_exists_iso_subgraph (I : SubgraphIsoInstance) :
    I ∈ subgraphIsoLanguage ↔ ∃ H : I.1.2.Subgraph, Nonempty (I.2.2 ≃g H.coe) := by
  rw [mem_subgraphIsoLanguage_iff, SimpleGraph.isContained_iff_exists_iso_subgraph]

/-- Explicit vertex-injection characterization: `I ∈ subgraphIsoLanguage` if and only if there is
an injective map `f : Fin I.2.1 → Fin I.1.1` preserving adjacency from `I.2.2` to `I.1.2`. -/
theorem mem_subgraphIsoLanguage_iff_exists_injective (I : SubgraphIsoInstance) :
    I ∈ subgraphIsoLanguage ↔
      ∃ f : Fin I.2.1 → Fin I.1.1,
        Function.Injective f ∧ ∀ u v, I.2.2.Adj u v → I.1.2.Adj (f u) (f v) := by
  rw [mem_subgraphIsoLanguage_iff_nonempty_copy]
  constructor
  · rintro ⟨c⟩
    exact ⟨c, c.injective, fun _ _ h ↦ c.toHom.map_adj h⟩
  · rintro ⟨f, hinj, hadj⟩
    exact ⟨⟨⟨f, @hadj⟩, hinj⟩⟩

/-- Reflexivity base case: every finite simple graph contains itself as a subgraph. -/
theorem refl_mem_subgraphIsoLanguage (G : SimpleGraph.FinGraph) :
    (G, G) ∈ subgraphIsoLanguage := by
  exact SimpleGraph.IsContained.refl G.2

/-- Edgeless-pattern base case: `(G, ⟨k, ⊥⟩)` belongs to `subgraphIsoLanguage` if and only if
`k ≤ G.1`. -/
theorem bot_mem_subgraphIsoLanguage_iff_le (G : SimpleGraph.FinGraph) (k : ℕ) :
    (G, ⟨k, ⊥⟩) ∈ subgraphIsoLanguage ↔ k ≤ G.1 := by
  rw [mem_subgraphIsoLanguage_iff, SimpleGraph.bot_isContained_iff_card_le]
  simp

/-- Concrete positive Subgraph Isomorphism witness: host $K_3$ contains pattern $K_2$. -/
def yesWitnessSubgraphIso : SubgraphIsoInstance := (⟨3, ⊤⟩, ⟨2, ⊤⟩)

/-- Concrete negative Subgraph Isomorphism witness: edgeless host $\overline{K}_2$ does not contain
pattern $K_2$. -/
def noWitnessSubgraphIso : SubgraphIsoInstance := (⟨2, ⊥⟩, ⟨2, ⊤⟩)

/-- `yesWitnessSubgraphIso` belongs to `subgraphIsoLanguage`. -/
theorem yesWitnessSubgraphIso_mem : yesWitnessSubgraphIso ∈ subgraphIsoLanguage := by
  rw [mem_subgraphIsoLanguage_iff_exists_injective]
  dsimp only [yesWitnessSubgraphIso]
  refine ⟨fun i ↦ ⟨i.val, by omega⟩, fun i j h ↦ ?_, fun u v huv ↦ ?_⟩
  · injection h with hv
    exact Fin.ext hv
  · simp only [SimpleGraph.top_adj, ne_eq, Fin.ext_iff] at huv ⊢
    exact huv

/-- `noWitnessSubgraphIso` does not belong to `subgraphIsoLanguage`. -/
theorem noWitnessSubgraphIso_not_mem : noWitnessSubgraphIso ∉ subgraphIsoLanguage := by
  rw [mem_subgraphIsoLanguage_iff_exists_injective]
  dsimp only [noWitnessSubgraphIso]
  rintro ⟨f, _, hadj⟩
  exact hadj 0 1 (by decide)

/-- Non-vacuity: `subgraphIsoLanguage` contains both positive and negative instances. -/
theorem exists_mem_and_not_mem_subgraphIsoLanguage :
    ∃ I₁ I₂ : SubgraphIsoInstance,
      I₁ ∈ subgraphIsoLanguage ∧ I₂ ∉ subgraphIsoLanguage :=
  ⟨yesWitnessSubgraphIso, noWitnessSubgraphIso,
    yesWitnessSubgraphIso_mem, noWitnessSubgraphIso_not_mem⟩

/-! ### Section 2: Polynomial-Time Projections and $\mathrm{NP}$ Membership -/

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

/-- Projecting `I : SubgraphIsoInstance` to the host graph `I.1` is computable in polynomial
time. -/
theorem computableInPolyTime_fst_subgraphIso :
    ComputableInPolyTime encodeSubgraphIso SimpleGraph.encodeFinGraph Prod.fst := by
  exact computableInPolyTime_fst SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph

/-- Projecting `I : SubgraphIsoInstance` to the pattern graph `I.2` is computable in polynomial
time. -/
theorem computableInPolyTime_snd_subgraphIso :
    ComputableInPolyTime encodeSubgraphIso SimpleGraph.encodeFinGraph Prod.snd := by
  exact computableInPolyTime_snd SimpleGraph.encodeFinGraph SimpleGraph.encodeFinGraph

/-- Extracting the host vertex count `I.1.1` in unary via `Nat.sqrt` of the host bit-string length
is computable in polynomial time. -/
theorem computableInPolyTime_numVertices1_subgraphIso :
    ComputableInPolyTime encodeSubgraphIso unaryUnit (fun I ↦ I.1.1) :=
  (computableInPolyTime_fst_subgraphIso.comp
    ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary)).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

/-- Extracting the pattern vertex count `I.2.1` in unary via `Nat.sqrt` of the pattern bit-string
length is computable in polynomial time. -/
theorem computableInPolyTime_numVertices2_subgraphIso :
    ComputableInPolyTime encodeSubgraphIso unaryUnit (fun I ↦ I.2.1) :=
  (computableInPolyTime_snd_subgraphIso.comp
    ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
      computableInPolyTime_isqrt_unary)).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

/-- Tractable base case: restricting Subgraph Isomorphism to edgeless pattern graphs `(G, ⟨k, ⊥⟩)`
yields a decision language in deterministic polynomial time `InP`. -/
theorem inP_edgelessPattern_subgraphIso :
    InP encodeIndependentSet
      {p : IndependentSetInstance | (p.1, ⟨p.2, ⊥⟩) ∈ subgraphIsoLanguage} := by
  have hdec : ComputableInPolyTime encodeIndependentSet encodeBool
      (fun p : IndependentSetInstance ↦ decide (p.2 ≤ p.1.1)) :=
    ple computableInPolyTime_target_independentSet computableInPolyTime_numVertices_independentSet
  have hP := InP.of_bool_computableInPolyTime _ hdec
  have heq : {p : IndependentSetInstance | decide (p.2 ≤ p.1.1) = true} =
      {p : IndependentSetInstance | (p.1, ⟨p.2, ⊥⟩) ∈ subgraphIsoLanguage} := by
    ext p
    simp [SimpleGraph.bot_isContained_iff_card_le]
  exact heq ▸ hP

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

private lemma oneHotMatrix_getD_entry {n₁ n₂ : ℕ} (f : Fin n₂ → Fin n₁) (i : Fin n₂)
    (j : Fin n₁) :
    ((List.finRange n₂).flatMap fun r ↦
      (List.finRange n₁).map fun c ↦ decide (f r = c)).getD (i.val * n₁ + j.val) false =
      decide (f i = j) := by
  rw [List.getD_eq_getElem?_getD]
  rw [getElem?_flatMap_const (m := n₁) (fun _ ↦ by simp) _ i.val j.val j.isLt]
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

private lemma count_range_eq_card_filter (n : ℕ) (g : ℕ → Bool) :
    ((List.range n).filter g).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ g u.val = true)).card := by
  have hflt : (List.range n).filter g =
      (List.range n).filter (fun u ↦ if h : u < n then g (⟨u, h⟩ : Fin n).val else false) :=
    List.filter_congr fun u hu ↦ by simp [List.mem_range.mp hu]
  rw [hflt, count_range_finset_filter n (fun u ↦ g u.val)]

/-- `subgraphIsoLanguage` belongs unconditionally to `InNP encodeSubgraphIso`. -/
theorem subgraphIsoLanguage_inNP : InNP encodeSubgraphIso subgraphIsoLanguage := by
  let enc := encodeProdList encodeSubgraphIso (id : List Bool → List Bool)
  let encA := encodeProdList enc unaryUnit
  let encB := encodeProdList encA unaryUnit
  let encC := encodeProdList encB unaryUnit
  let encD := encodeProdList encC unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits1 : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : SubgraphIsoInstance × List Bool ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    (pfst.comp computableInPolyTime_fst_subgraphIso).comp hbits0
  have hbits2 : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : SubgraphIsoInstance × List Bool ↦ SimpleGraph.encodeFinGraph p.1.2) :=
    (pfst.comp computableInPolyTime_snd_subgraphIso).comp hbits0
  have hn1 : ComputableInPolyTime enc unaryUnit
      (fun p : SubgraphIsoInstance × List Bool ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_numVertices1_subgraphIso
  have hn2 : ComputableInPolyTime enc unaryUnit
      (fun p : SubgraphIsoInstance × List Bool ↦ p.1.2.1) :=
    pfst.comp computableInPolyTime_numVertices2_subgraphIso
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : SubgraphIsoInstance × List Bool ↦ p.2) := psnd
  have hwlen : ComputableInPolyTime enc unaryUnit
      (fun p : SubgraphIsoInstance × List Bool ↦ p.2.length) :=
    hw.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hchkLen := peq hwlen (pmul hn2 hn1)
  have hbitRow : ComputableInPolyTime encB encodeBool
      (fun q : ((SubgraphIsoInstance × List Bool) × ℕ) × ℕ ↦
        q.1.1.2.getD (q.1.2 * q.1.1.1.1.1 + q.2) false) :=
    pgetD ((pfst.comp pfst).comp hw)
      (padd (pmul (pfst.comp psnd) ((pfst.comp pfst).comp hn1)) psnd)
  have hchkRow := hn2.forall_lt (peq ((pfst.comp hn1).count_lt hbitRow) (pconst 1))
  have hbitCol : ComputableInPolyTime encB encodeBool
      (fun q : ((SubgraphIsoInstance × List Bool) × ℕ) × ℕ ↦
        q.1.1.2.getD (q.2 * q.1.1.1.1.1 + q.1.2) false) :=
    pgetD ((pfst.comp pfst).comp hw)
      (padd (pmul psnd ((pfst.comp pfst).comp hn1)) (pfst.comp psnd))
  have hchkCol := hn1.forall_lt (ple ((pfst.comp hn2).count_lt hbitCol) (pconst 1))
  have pbase : ComputableInPolyTime encD enc
      (fun q : ((((SubgraphIsoInstance × List Bool) × ℕ) × ℕ) × ℕ) × ℕ ↦ q.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have pi1 : ComputableInPolyTime encD unaryUnit (fun q ↦ q.1.1.1.2) :=
    ((pfst.comp pfst).comp pfst).comp psnd
  have pi2 : ComputableInPolyTime encD unaryUnit (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have pj1 : ComputableInPolyTime encD unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
  have pj2 : ComputableInPolyTime encD unaryUnit (fun q ↦ q.2) := psnd
  have hadj2 := pgetD (pbase.comp hbits2) (padd (pmul pi1 (pbase.comp hn2)) pi2)
  have hwi1 := pgetD (pbase.comp hw) (padd (pmul pi1 (pbase.comp hn1)) pj1)
  have hwi2 := pgetD (pbase.comp hw) (padd (pmul pi2 (pbase.comp hn1)) pj2)
  have hadj1 := pgetD (pbase.comp hbits1) (padd (pmul pj1 (pbase.comp hn1)) pj2)
  have hbody := (((hadj2.and hwi1).and hwi2).not).or hadj1
  have hl3 := (((pfst.comp pfst).comp pfst).comp hn1).forall_lt hbody
  have hl2 := ((pfst.comp pfst).comp hn1).forall_lt hl3
  have hl1 := (pfst.comp hn2).forall_lt hl2
  have hchkHom := hn2.forall_lt hl1
  refine inNP_iff.mpr
    ⟨Polynomial.X, _, ((hchkLen.and hchkRow).and hchkCol).and hchkHom, fun I ↦ ?_⟩
  simp only [mem_subgraphIsoLanguage_iff_exists_injective, Polynomial.eval_X, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨f, hinj, hadj⟩
    let w : List Bool :=
      (List.finRange I.2.1).flatMap fun i ↦ (List.finRange I.1.1).map fun j ↦ decide (f i = j)
    have hw_len : w.length = I.2.1 * I.1.1 := by
      simp [w, List.length_flatMap, List.map_const']
    have hw_le : w.length ≤ (encodeSubgraphIso I).length := by
      rw [hw_len, length_encodeSubgraphIso]
      rcases le_total I.2.1 I.1.1 with h | h <;> nlinarith
    refine ⟨w, hw_le, ⟨⟨hw_len, fun i hi ↦ ?_⟩, fun j hj ↦ ?_⟩,
      fun i₁ hi₁ i₂ hi₂ j₁ hj₁ j₂ hj₂ ↦ ?_⟩
    · rw [count_range_eq_card_filter]
      have hflt : (Finset.univ : Finset (Fin I.1.1)).filter
          (fun j ↦ w.getD (i * I.1.1 + j.val) false = true) = {f ⟨i, hi⟩} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        have hent := oneHotMatrix_getD_entry f ⟨i, hi⟩ j
        change w.getD (i * I.1.1 + j.val) false = decide (f ⟨i, hi⟩ = j) at hent
        rw [hent, decide_eq_true_eq, eq_comm]
      rw [hflt, Finset.card_singleton]
    · rw [count_range_eq_card_filter]
      refine Finset.card_le_one.mpr fun i₁ h1 i₂ h2 ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      have hent1 := oneHotMatrix_getD_entry f i₁ ⟨j, hj⟩
      have hent2 := oneHotMatrix_getD_entry f i₂ ⟨j, hj⟩
      change w.getD (i₁.val * I.1.1 + j) false = decide (f i₁ = ⟨j, hj⟩) at hent1
      change w.getD (i₂.val * I.1.1 + j) false = decide (f i₂ = ⟨j, hj⟩) at hent2
      rw [hent1, decide_eq_true_eq] at h1
      rw [hent2, decide_eq_true_eq] at h2
      exact hinj (h1.trans h2.symm)
    · by_cases hpre :
          ((SimpleGraph.encodeFinGraph I.2).getD (i₁ * I.2.1 + i₂) false = true ∧
           w.getD (i₁ * I.1.1 + j₁) false = true) ∧
          w.getD (i₂ * I.1.1 + j₂) false = true
      · right
        rcases hpre with ⟨⟨he2, hw1⟩, hw2⟩
        have hbit2 := encodeFinGraph_getD_entry I.2 ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩
        change (SimpleGraph.encodeFinGraph I.2).getD (i₁ * I.2.1 + i₂) false = _ at hbit2
        rw [hbit2] at he2
        let _ := Classical.decRel I.2.2.Adj
        have hadj2' : I.2.2.Adj ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ := of_decide_eq_true he2
        have hent1 := oneHotMatrix_getD_entry f ⟨i₁, hi₁⟩ ⟨j₁, hj₁⟩
        have hent2 := oneHotMatrix_getD_entry f ⟨i₂, hi₂⟩ ⟨j₂, hj₂⟩
        change w.getD (i₁ * I.1.1 + j₁) false = _ at hent1
        change w.getD (i₂ * I.1.1 + j₂) false = _ at hent2
        rw [hent1, decide_eq_true_eq] at hw1
        rw [hent2, decide_eq_true_eq] at hw2
        have hadj1' : I.1.2.Adj ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ := hw1 ▸ hw2 ▸ hadj _ _ hadj2'
        have hbit1 := encodeFinGraph_getD_entry I.1 ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
        change (SimpleGraph.encodeFinGraph I.1).getD (j₁ * I.1.1 + j₂) false = _ at hbit1
        rw [hbit1]
        let _ := Classical.decRel I.1.2.Adj
        exact decide_eq_true hadj1'
      · left
        rcases not_and_or.mp hpre with h12 | h3
        · left
          rcases not_and_or.mp h12 with h1 | h2
          · left; exact Bool.eq_false_iff.mpr h1
          · right; exact Bool.eq_false_iff.mpr h2
        · right; exact Bool.eq_false_iff.mpr h3
  · rintro ⟨w, _, ⟨⟨_, hrow⟩, hcol⟩, hhom⟩
    have hex : ∀ i : Fin I.2.1, ∃ j : Fin I.1.1, w.getD (i.val * I.1.1 + j.val) false = true := by
      intro i
      have hcard := hrow i.val i.isLt
      rw [count_range_eq_card_filter] at hcard
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (hcard.symm ▸ Nat.zero_lt_one)
      exact ⟨j, (Finset.mem_filter.mp hj).2⟩
    let f : Fin I.2.1 → Fin I.1.1 := fun i ↦ Classical.choose (hex i)
    have hf : ∀ i : Fin I.2.1, w.getD (i.val * I.1.1 + (f i).val) false = true :=
      fun i ↦ Classical.choose_spec (hex i)
    have hinj : Function.Injective f := by
      intro i₁ i₂ heq
      have hle := hcol (f i₁).val (f i₁).isLt
      rw [count_range_eq_card_filter] at hle
      exact Finset.card_le_one.mp hle
        i₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf i₁⟩)
        i₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hf i₂⟩)
    refine ⟨f, hinj, fun u v huv ↦ ?_⟩
    have hbit2 := encodeFinGraph_getD_entry I.2 u v
    let _ := Classical.decRel I.2.2.Adj
    have he2 : (SimpleGraph.encodeFinGraph I.2).getD (u.val * I.2.1 + v.val) false = true := by
      rw [hbit2]; exact decide_eq_true huv
    rcases hhom u.val u.isLt v.val v.isLt (f u).val (f u).isLt (f v).val (f v).isLt with
        ((h | h) | h) | he1
    · exact Bool.noConfusion (h.symm.trans he2)
    · exact Bool.noConfusion (h.symm.trans (hf u))
    · exact Bool.noConfusion (h.symm.trans (hf v))
    · have hbit1 := encodeFinGraph_getD_entry I.1 (f u) (f v)
      rw [hbit1] at he1
      let _ := Classical.decRel I.1.2.Adj
      exact of_decide_eq_true he1

/-! ### Section 3: Karp Reduction from Independent Set and $\mathrm{NP}$-Completeness -/

/-- Clique-in-complement Karp reduction from `IndependentSetInstance` to `SubgraphIsoInstance`:
maps `(⟨n, G⟩, k)` to `(⟨n, Gᶜ⟩, ⟨k, ⊤⟩)`, asking whether the $k$-clique embeds into the
complement graph `Gᶜ`. -/
def independentSetToSubgraphIso (I : IndependentSetInstance) : SubgraphIsoInstance :=
  (⟨I.1.1, I.1.2ᶜ⟩, ⟨I.2, ⊤⟩)

lemma independentSetToSubgraphIso_def (I : IndependentSetInstance) :
    independentSetToSubgraphIso I = (⟨I.1.1, I.1.2ᶜ⟩, ⟨I.2, ⊤⟩) := by
  rfl

@[simp, grind =]
lemma independentSetToSubgraphIso_fst (I : IndependentSetInstance) :
    (independentSetToSubgraphIso I).1 = ⟨I.1.1, I.1.2ᶜ⟩ := by
  rfl

@[simp, grind =]
lemma independentSetToSubgraphIso_snd (I : IndependentSetInstance) :
    (independentSetToSubgraphIso I).2 = ⟨I.2, ⊤⟩ := by
  rfl

/-- Exact soundness and completeness of the clique-in-complement reduction across all `(⟨n, G⟩, k)`
(including `k = 0` and `k > n`): `independentSetToSubgraphIso I ∈ subgraphIsoLanguage` if and only
if `I ∈ independentSetLanguage`. -/
theorem independentSetToSubgraphIso_mem_iff (I : IndependentSetInstance) :
    independentSetToSubgraphIso I ∈ subgraphIsoLanguage ↔ I ∈ independentSetLanguage := by
  rcases I with ⟨⟨n, G⟩, k⟩
  rw [mem_subgraphIsoLanguage_iff_exists_injective, mem_independentSetLanguage_iff]
  dsimp only [independentSetToSubgraphIso]
  constructor
  · rintro ⟨f, hinj, hadj⟩
    refine ⟨Finset.univ.map ⟨f, hinj⟩, ⟨?_, by simp⟩⟩
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and] at hx hy
    rcases hx with ⟨u, rfl⟩
    rcases hy with ⟨v, rfl⟩
    have huv : u ≠ v := fun h ↦ hxy (congrArg f h)
    have htop : (⊤ : SimpleGraph (Fin k)).Adj u v := by simpa using huv
    exact ((SimpleGraph.compl_adj G (f u) (f v)).mp (hadj u v htop)).2
  · rintro ⟨s, hs⟩
    let e : Fin k ≃ s := (Finset.equivFinOfCardEq hs.card_eq).symm
    let f : Fin k → Fin n := fun i ↦ (e i).val
    have hinj : Function.Injective f := Subtype.val_injective.comp e.injective
    refine ⟨f, hinj, fun u v huv ↦ ?_⟩
    have hne : u ≠ v := by simpa using huv
    refine (SimpleGraph.compl_adj G (f u) (f v)).mpr ⟨hinj.ne hne, ?_⟩
    exact hs.isIndepSet (e u).property (e v).property (hinj.ne hne)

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

/-- `independentSetToSubgraphIso` is computable in polynomial time from `encodeIndependentSet` to
`encodeSubgraphIso`. -/
theorem computableInPolyTime_independentSetToSubgraphIso :
    ComputableInPolyTime encodeIndependentSet encodeSubgraphIso independentSetToSubgraphIso := by
  let enc1 := encodeProdList encodeIndependentSet unaryUnit
  let enc2 := encodeProdList enc1 unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hn0 := computableInPolyTime_numVertices_independentSet
  have hk0 := computableInPolyTime_target_independentSet
  have hgbits0 := computableInPolyTime_graph_independentSet.comp hbits0
  have hI2 : ComputableInPolyTime enc2 encodeIndependentSet
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.1) := pfst.comp pfst
  have hu2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hv2 : ComputableInPolyTime enc2 unaryUnit
      (fun q : (IndependentSetInstance × ℕ) × ℕ ↦ q.2) := psnd
  have hne2 := (peq hu2 hv2).not
  have hadjG := pgetD (hI2.comp hgbits0) (padd (pmul hu2 (hI2.comp hn0)) hv2)
  have hcomplEntry := hne2.and hadjG.not
  have hn1 : ComputableInPolyTime enc1 unaryUnit (fun p : IndependentSetInstance × ℕ ↦ p.1.1.1) :=
    pfst.comp hn0
  have hcomplBits := hn0.build_flatMap_bool (hn1.build_bool_list hcomplEntry)
  have hk1 : ComputableInPolyTime enc1 unaryUnit (fun p : IndependentSetInstance × ℕ ↦ p.1.2) :=
    pfst.comp hk0
  have hcliqueBits := hk0.build_flatMap_bool (hk1.build_bool_list hne2)
  have hg : ComputableInPolyTime encodeIndependentSet
      (id : List (Bool ⊕ Bool) → List (Bool ⊕ Bool))
      (fun I ↦
        ((List.range I.1.1).flatMap fun u ↦
          (List.range I.1.1).map fun v ↦
            decide (u ≠ v) &&
              !((SimpleGraph.encodeFinGraph I.1).getD (u * I.1.1 + v) false)).map Sum.inl ++
        ((List.range I.2).flatMap fun u ↦
          (List.range I.2).map fun v ↦ decide (u ≠ v)).map Sum.inr) := by
    rcases computableInPolyTime_iff.mp (hcomplBits.prodMk hcliqueBits) with ⟨M⟩
    exact computableInPolyTime_iff.mpr
      ⟨{ tm := M.tm, inputAlphabet := M.inputAlphabet, outputAlphabet := M.outputAlphabet,
         time := M.time, outputsFun := fun I ↦ by
           simpa [encodeProdList_apply] using M.outputsFun I }⟩
  refine hg.of_encode_eq fun I ↦ ?_
  rw [independentSetToSubgraphIso_def, encodeSubgraphIso_apply]
  congr 1
  · congr 1
    rw [SimpleGraph.encodeFinGraph_def]
    refine flatMap_finRange_eq_range I.1.1 _ _ fun u ↦ ?_
    refine map_finRange_eq_range I.1.1 _ _ fun v ↦ ?_
    classical
    have hbit := encodeFinGraph_getD_entry I.1 u v
    change (SimpleGraph.encodeFinGraph I.1).getD (u.val * I.1.1 + v.val) false = _ at hbit
    rw [hbit]
    apply Bool.eq_iff_iff.mpr
    simp [SimpleGraph.compl_adj, Fin.ext_iff]
  · congr 1
    rw [SimpleGraph.encodeFinGraph_def]
    refine flatMap_finRange_eq_range I.2 _ _ fun u ↦ ?_
    refine map_finRange_eq_range I.2 _ _ fun v ↦ ?_
    classical
    apply Bool.eq_iff_iff.mpr
    simp [SimpleGraph.top_adj, Fin.ext_iff]

/-- Polynomial-time many-one reduction from `independentSetLanguage` to `subgraphIsoLanguage`. -/
theorem polyTimeManyOneReducible_independentSet_subgraphIso :
    PolyTimeManyOneReducible encodeIndependentSet encodeSubgraphIso
      independentSetLanguage subgraphIsoLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨independentSetToSubgraphIso, computableInPolyTime_independentSetToSubgraphIso,
      fun I ↦ (independentSetToSubgraphIso_mem_iff I).symm⟩

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `subgraphIsoLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_subgraphIso :
    PolyTimeManyOneReducible encodeThreeSAT encodeSubgraphIso
      threeSATLanguage subgraphIsoLanguage :=
  polyTimeManyOneReducible_threeSAT_independentSet.trans
    polyTimeManyOneReducible_independentSet_subgraphIso

/-- **Cook–Karp Theorem**: `subgraphIsoLanguage` is unconditionally $\mathrm{NP}$-hard under
`encodeSubgraphIso`. -/
theorem subgraphIsoLanguage_isNPHard : IsNPHard encodeSubgraphIso subgraphIsoLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_subgraphIso

/-- **Cook–Karp Theorem**: `subgraphIsoLanguage` is unconditionally $\mathrm{NP}$-complete under
`encodeSubgraphIso`. -/
theorem subgraphIsoLanguage_isNPComplete : IsNPComplete encodeSubgraphIso subgraphIsoLanguage :=
  IsNPComplete.of_threeSAT_reducible subgraphIsoLanguage_inNP
    polyTimeManyOneReducible_threeSAT_subgraphIso

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for Subgraph Isomorphism**:
`subgraphIsoLanguage` belongs to `InP encodeSubgraphIso` if and only if `InP encodeSubgraphIso`
and `InNP encodeSubgraphIso` coincide across all decision languages over `SubgraphIsoInstance`. -/
theorem inP_subgraphIsoLanguage_iff_eq :
    InP encodeSubgraphIso subgraphIsoLanguage ↔
      {S : Set SubgraphIsoInstance | InP encodeSubgraphIso S} =
        {S : Set SubgraphIsoInstance | InNP encodeSubgraphIso S} :=
  subgraphIsoLanguage_isNPComplete.inP_iff_eq

/-- Concrete yes-instance witness under the Karp reduction from Independent Set. -/
theorem independentSetToSubgraphIso_yesWitness_mem :
    independentSetToSubgraphIso yesWitnessIndependentSet ∈ subgraphIsoLanguage :=
  (independentSetToSubgraphIso_mem_iff yesWitnessIndependentSet).mpr yesWitnessIndependentSet_mem

/-- Concrete no-instance witness under the Karp reduction from Independent Set. -/
theorem independentSetToSubgraphIso_noWitness_not_mem :
    independentSetToSubgraphIso noWitnessIndependentSet ∉ subgraphIsoLanguage :=
  fun h ↦ noWitnessIndependentSet_not_mem
    ((independentSetToSubgraphIso_mem_iff noWitnessIndependentSet).mp h)

end Computability
