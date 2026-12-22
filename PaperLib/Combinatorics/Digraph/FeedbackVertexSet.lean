module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.FeedbackArcSet
public import PaperLib.Combinatorics.Digraph.Graded
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card

/-!
# Directed Feedback Vertex Sets, Induced Maximum Total Degree, and Oriented-Graph Extremal Bounds

This module develops the foundational theory of feedback vertex sets and additional maximum total
degree bounds for directed graphs (`Digraph V`) on arbitrary and finite vertex types, building on
`PaperLib.Combinatorics.Digraph.Acyclic`, `PaperLib.Combinatorics.Digraph.Components`,
`PaperLib.Combinatorics.Digraph.FeedbackArcSet`, `PaperLib.Combinatorics.Digraph.Graded`,
and `PaperLib.Combinatorics.Digraph.RobustExpander`:

1. **Maximum total degree complements**: `Digraph.maxTotalDegree_of_isEmpty`, induced-subdigraph
   bounds (`Digraph.totalDegree_induce_le`, `Digraph.maxTotalDegree_induce_le`), and the
   handshaking identity and bound (`Digraph.sum_totalDegree_eq_two_mul_arcCount`,
   `Digraph.two_mul_arcCount_le_maxTotalDegree_mul_card`) complementing `Digraph.maxTotalDegree`
   from `PaperLib.Combinatorics.Digraph.Graded`.
2. **Feedback vertex sets and feedback vertex number**: `Digraph.IsFeedbackVertexSet` (`S ⊆ V`
   whose removal leaves `D.induce Sᶜ` acyclic) and `Digraph.feedbackVertexNumber` (minimum size of
   a finite feedback vertex set), together with superset monotonicity, subgraph antimonotonicity,
   converse and isomorphism invariance, attainment on finite types, decomposition across weakly
   connected components (`Digraph.feedbackVertexNumber_eq_sum_wcc`) and strongly connected
   components (`Digraph.feedbackVertexNumber_eq_sum_scc`), deletion/vertex-cover bounds, and the
   bridge from a feedback arc set `E` and vertex cover of `(ofArcSet E).toSimpleGraphInclusive` to
   a feedback vertex set of `D`.
3. **Extremal oriented-graph ratio and open conjectures**: `Digraph.orientedMaxDegreeFvsSup k`
   (the supremum of `fvs(D) / |V(D)|` over finite nonempty oriented graphs `D` of maximum total
   degree at most `k`), together with the canonical open conjecture predicates
   `Digraph.AsymptoticOrientedMaxDegreeFvsConjecture` and
   `Digraph.OrientedMaxDegreeSixFvsConjecture`.
4. **Concrete witnesses**: exact evaluations on the directed 3-cycle and directed 2-arc path on
   `Fin 3`.

## Main declarations

- `Digraph.maxTotalDegree_of_isEmpty`, `Digraph.totalDegree_induce_le`,
  `Digraph.maxTotalDegree_induce_le`, `Digraph.sum_totalDegree_eq_two_mul_arcCount`,
  `Digraph.two_mul_arcCount_le_maxTotalDegree_mul_card`
- `Digraph.IsFeedbackVertexSet`, `Digraph.isFeedbackVertexSet_iff`,
  `Digraph.IsFeedbackVertexSet.of_feedbackArcSet_vertexCover`,
  `Digraph.feedbackVertexNumber`, `Digraph.exists_isFeedbackVertexSet_ncard_eq`,
  `Digraph.feedbackVertexNumber_eq_zero_iff`, `Digraph.Iso.feedbackVertexNumber_eq`,
  `Digraph.feedbackVertexNumber_eq_sum_wcc`, `Digraph.feedbackVertexNumber_eq_sum_scc`,
  `Digraph.feedbackVertexNumber_le_add_of_sdiff_induce`
- `Digraph.orientedMaxDegreeFvsSup`, `Digraph.AsymptoticOrientedMaxDegreeFvsConjecture`,
  `Digraph.OrientedMaxDegreeSixFvsConjecture`

## Formalization notes

None.

## References

* Jiangdong Ai, Gregory Gutin, Xiangzhou Liu, Anders Yeo, Yacong Zhou, *Feedback vertex sets of
  digraphs with bounded maximum degree*, arXiv:2512.01676 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Finset Function Relation

namespace Digraph

/-! ### Section 1: Maximum Total Degree Complements -/

section MaxTotalDegree

variable {V W : Type*}

/-- On an empty vertex type, the maximum total degree is `0`. -/
@[simp] theorem maxTotalDegree_of_isEmpty [Fintype V] [IsEmpty V] (D : Digraph V) :
    D.maxTotalDegree = 0 :=
  Nat.eq_zero_of_le_zero (maxTotalDegree_le_iff.mpr fun v ↦ isEmptyElim v)

/-- Every induced subdigraph has vertex total degree bounded by that of the ambient digraph. -/
theorem totalDegree_induce_le [Fintype V] (D : Digraph V) (S : Set V) [Fintype S] (v : S) :
    (D.induce S).totalDegree v ≤ D.totalDegree v.val := by
  classical
  have hout : (D.induce S).outDegree v ≤ D.outDegree v.val := by
    rw [outDegree_eq_card_filter, outDegree_eq_card_filter]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
    · intro w hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        induce_adj] at hw ⊢
      exact hw
    · intro a _ b _ h; exact Subtype.ext h
  have hin : (D.induce S).inDegree v ≤ D.inDegree v.val := by
    rw [inDegree_eq_card_filter, inDegree_eq_card_filter]
    refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
    · intro u hu
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        induce_adj] at hu ⊢
      exact hu
    · intro a _ b _ h; exact Subtype.ext h
  rw [totalDegree_def, totalDegree_def]
  exact Nat.add_le_add hout hin

/-- Inducing a subdigraph does not increase `maxTotalDegree`. -/
theorem maxTotalDegree_induce_le [Fintype V] (D : Digraph V) (S : Set V) [Fintype S] :
    (D.induce S).maxTotalDegree ≤ D.maxTotalDegree :=
  maxTotalDegree_le_iff.mpr fun v ↦
    (D.totalDegree_induce_le S v).trans (D.totalDegree_le_maxTotalDegree v.val)

/-- Twice the arc count of a finite digraph equals the sum of total degrees. -/
theorem sum_totalDegree_eq_two_mul_arcCount [Fintype V] (D : Digraph V) :
    ∑ v : V, D.totalDegree v = 2 * D.arcCount := by
  simp only [totalDegree_def, Finset.sum_add_distrib, sum_outDegree_eq_arcCount,
    sum_inDegree_eq_arcCount, two_mul]

/-- The arc count of a finite digraph satisfies `2 * |A(D)| ≤ Δ(D) * |V(D)|`. -/
theorem two_mul_arcCount_le_maxTotalDegree_mul_card [Fintype V] (D : Digraph V) :
    2 * D.arcCount ≤ D.maxTotalDegree * Fintype.card V := by
  rw [← sum_totalDegree_eq_two_mul_arcCount]
  calc
    ∑ v : V, D.totalDegree v ≤ ∑ _v : V, D.maxTotalDegree :=
      Finset.sum_le_sum fun v _ ↦ D.totalDegree_le_maxTotalDegree v
    _ = Fintype.card V * D.maxTotalDegree := by simp
    _ = D.maxTotalDegree * Fintype.card V := Nat.mul_comm _ _

end MaxTotalDegree

/-! ### Section 2: Feedback Vertex Sets -/

section FeedbackVertexSet

variable {V W : Type*}

/-- A subset `S ⊆ V` is a *feedback vertex set* of a digraph `D` if deleting `S` leaves an acyclic
induced subdigraph `D.induce Sᶜ`. -/
def IsFeedbackVertexSet (D : Digraph V) (S : Set V) : Prop :=
  (D.induce Sᶜ).IsAcyclic

/-- Definitional unfolding of `Digraph.IsFeedbackVertexSet`. -/
lemma isFeedbackVertexSet_def (D : Digraph V) (S : Set V) :
    D.IsFeedbackVertexSet S = (D.induce Sᶜ).IsAcyclic := by rfl

/-- Characterization of `Digraph.IsFeedbackVertexSet`. -/
@[grind =] theorem isFeedbackVertexSet_iff {D : Digraph V} {S : Set V} :
    D.IsFeedbackVertexSet S ↔ (D.induce Sᶜ).IsAcyclic := by rfl

/-- The empty set is a feedback vertex set of `D` if and only if `D` is acyclic. -/
@[simp] theorem isFeedbackVertexSet_empty_iff {D : Digraph V} :
    D.IsFeedbackVertexSet ∅ ↔ D.IsAcyclic := by
  rw [isFeedbackVertexSet_iff, Set.compl_empty]
  let φ : (D.induce (Set.univ : Set V)).Iso D :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, Set.mem_univ v⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by intro a b; exact induce_adj.symm }
  exact φ.isAcyclic_iff

/-- The full vertex set `Set.univ` is always a feedback vertex set. -/
@[simp] theorem isFeedbackVertexSet_univ (D : Digraph V) :
    D.IsFeedbackVertexSet Set.univ := by
  rw [isFeedbackVertexSet_iff, Set.compl_univ]
  exact isAcyclic_of_isEmpty _

/-- Every vertex subset is a feedback vertex set of the empty digraph `⊥`. -/
@[simp] theorem isFeedbackVertexSet_bot (S : Set V) :
    (⊥ : Digraph V).IsFeedbackVertexSet S := by
  rw [isFeedbackVertexSet_iff]
  have hbot : (⊥ : Digraph V).induce Sᶜ = ⊥ := by ext a b; simp
  rw [hbot]
  exact isAcyclic_bot

/-- Any superset of a feedback vertex set is a feedback vertex set. -/
theorem IsFeedbackVertexSet.subset {D : Digraph V} {S T : Set V}
    (hST : S ⊆ T) (hS : D.IsFeedbackVertexSet S) : D.IsFeedbackVertexSet T := by
  rw [isFeedbackVertexSet_iff] at hS ⊢
  let φ : (D.induce Tᶜ).Hom (D.induce Sᶜ) :=
    { toFun := fun v ↦ ⟨v.val, fun hv ↦ v.property (hST hv)⟩
      map_rel' := fun hadj ↦ by
        rw [induce_adj] at hadj ⊢
        exact hadj }
  exact Hom.isAcyclic_of_codomain φ hS

/-- Any feedback vertex set of a superdigraph `D₂` is a feedback vertex set of `D₁ ≤ D₂`. -/
theorem IsFeedbackVertexSet.anti {D₁ D₂ : Digraph V} {S : Set V}
    (hle : D₁ ≤ D₂) (hS : D₂.IsFeedbackVertexSet S) : D₁.IsFeedbackVertexSet S := by
  rw [isFeedbackVertexSet_iff] at hS ⊢
  exact hS.anti fun a b hab ↦ induce_adj.mpr (hle (induce_adj.mp hab))

/-- Reversing all arcs preserves and reflects feedback vertex sets. -/
@[simp] theorem isFeedbackVertexSet_reverse_iff {D : Digraph V} {S : Set V} :
    D.reverse.IsFeedbackVertexSet S ↔ D.IsFeedbackVertexSet S := by
  rw [isFeedbackVertexSet_iff, isFeedbackVertexSet_iff, ← reverse_induce, isAcyclic_reverse_iff]

/-- Pulling back a feedback vertex set along a digraph homomorphism yields a feedback vertex set. -/
theorem Hom.isFeedbackVertexSet_preimage {D : Digraph V} {E : Digraph W} (φ : D.Hom E)
    {S : Set W} (hS : E.IsFeedbackVertexSet S) : D.IsFeedbackVertexSet (φ ⁻¹' S) := by
  rw [isFeedbackVertexSet_iff] at hS ⊢
  let ψ : (D.induce (φ ⁻¹' S)ᶜ).Hom (E.induce Sᶜ) :=
    { toFun := fun v ↦ ⟨φ v.val, v.property⟩
      map_rel' := fun hadj ↦ by
        rw [induce_adj] at hadj ⊢
        exact φ.map_rel hadj }
  exact Hom.isAcyclic_of_codomain ψ hS

/-- Digraph isomorphisms preserve feedback vertex sets under preimage. -/
@[simp] theorem Iso.isFeedbackVertexSet_preimage_iff {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {S : Set W} :
    D.IsFeedbackVertexSet (φ ⁻¹' S) ↔ E.IsFeedbackVertexSet S := by
  refine ⟨fun h ↦ ?_, fun h ↦ Hom.isFeedbackVertexSet_preimage φ.toRelEmbedding.toRelHom h⟩
  have hpre : φ.symm ⁻¹' (φ ⁻¹' S) = S := by ext w; simp
  rw [← hpre]
  exact Hom.isFeedbackVertexSet_preimage φ.symm.toRelEmbedding.toRelHom h

/-- Digraph isomorphisms preserve feedback vertex sets under image. -/
@[simp] theorem Iso.isFeedbackVertexSet_image_iff {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {S : Set V} :
    E.IsFeedbackVertexSet (φ '' S) ↔ D.IsFeedbackVertexSet S := by
  rw [← φ.isFeedbackVertexSet_preimage_iff, Set.preimage_image_eq _ φ.injective]

/-- If `E` is a feedback arc set of a loopless digraph `D` and `S` is a vertex cover of the
underlying simple graph of `ofArcSet E`, then `S` is a feedback vertex set of `D`. -/
theorem IsFeedbackVertexSet.of_feedbackArcSet_vertexCover {D : Digraph V} (hD : D.IsLoopless)
    {E : Set (V × V)} (hE : D.IsFeedbackArcSet E) {S : Set V}
    (hS : (ofArcSet E).toSimpleGraphInclusive.IsVertexCover S) :
    D.IsFeedbackVertexSet S := by
  rw [isFeedbackVertexSet_iff]
  have hle : D.induce Sᶜ ≤ (D \ ofArcSet E).induce Sᶜ := by
    intro a b hab
    rw [induce_adj] at hab ⊢
    refine ⟨hab, ?_⟩
    rw [ofArcSet_adj]
    intro hmem
    have hne : a.val ≠ b.val := hD.ne_of_adj hab
    have hadj : (ofArcSet E).toSimpleGraphInclusive.Adj a.val b.val :=
      ⟨hne, Or.inl hmem⟩
    rcases hS hadj with ha | hb
    · exact a.property ha
    · exact b.property hb
  exact (hE.isAcyclic_sdiff.induce Sᶜ).anti hle

/-- If `D.IsFeedbackVertexSet S` and `T` is a set of vertices, then `S ∪ T` is a feedback vertex
set of `D`, and conversely deleting `T` restricts feedback vertex sets to `D.induce Tᶜ`. -/
theorem isFeedbackVertexSet_union_iff_induce {D : Digraph V} {S T : Set V} :
    D.IsFeedbackVertexSet (S ∪ T) ↔
      (D.induce Tᶜ).IsFeedbackVertexSet (Subtype.val ⁻¹' S) := by
  rw [isFeedbackVertexSet_iff, isFeedbackVertexSet_iff]
  let φ : (D.induce (S ∪ T)ᶜ).Iso ((D.induce Tᶜ).induce (Subtype.val ⁻¹' S)ᶜ) :=
    { toFun := fun v ↦ ⟨⟨v.val, fun hT ↦ v.property (Or.inr hT)⟩, fun hS ↦ v.property (Or.inl hS)⟩
      invFun := fun v ↦ ⟨v.val.val, fun hST ↦ hST.elim v.property v.val.property⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_rel_iff' := by intro a b; simp [induce_adj] }
  exact φ.isAcyclic_iff

/-- A vertex set `S` is a feedback vertex set of `D` if and only if its restriction to every
weakly connected component of `D` is a feedback vertex set of that component. -/
theorem isFeedbackVertexSet_iff_forall_wcc {D : Digraph V} {S : Set V} :
    D.IsFeedbackVertexSet S ↔
      ∀ W : D.WCC, (D.induce W.carrier).IsFeedbackVertexSet (Subtype.val ⁻¹' S) := by
  constructor
  · intro hS W
    rw [isFeedbackVertexSet_iff] at hS ⊢
    let φ : ((D.induce W.carrier).induce (Subtype.val ⁻¹' S)ᶜ).Hom (D.induce Sᶜ) :=
      { toFun := fun v ↦ ⟨v.val.val, v.property⟩
        map_rel' := fun hadj ↦ by
          rw [induce_adj, induce_adj] at hadj
          exact induce_adj.mpr hadj }
    exact Hom.isAcyclic_of_codomain φ hS
  · intro hW
    rw [isFeedbackVertexSet_iff]
    intro v hvv
    have hlift_base : ∀ {a b : (Sᶜ : Set V)},
        TransGen (D.induce Sᶜ).Adj a b → TransGen D.Adj a.val b.val := by
      intro a b hab
      induction hab with
      | single h => exact .single (induce_adj.mp h)
      | tail _ h ih => exact ih.tail (induce_adj.mp h)
    have hlift : ∀ {a b : (Sᶜ : Set V)},
        (hab : TransGen (D.induce Sᶜ).Adj a b) →
        (ha : a.val ∈ (D.toWCC v.val).carrier) →
        TransGen ((D.induce (D.toWCC v.val).carrier).induce (Subtype.val ⁻¹' S)ᶜ).Adj
          ⟨⟨a.val, ha⟩, a.property⟩
          ⟨⟨b.val, (toWCC_eq_of_reflTransGen (hlift_base hab).to_reflTransGen).symm.trans ha⟩,
            b.property⟩ := by
      intro a b hab ha
      induction hab with
      | @single y h =>
        have hadj : ((D.induce (D.toWCC v.val).carrier).induce (Subtype.val ⁻¹' S)ᶜ).Adj
            ⟨⟨a.val, ha⟩, a.property⟩
            ⟨⟨y.val, (toWCC_eq_of_adj (induce_adj.mp h)).symm.trans ha⟩, y.property⟩ := by
          rw [induce_adj, induce_adj]
          exact induce_adj (D := D) (S := Sᶜ) |>.mp h
        exact .single hadj
      | @tail y z h1 h2 ih =>
        have hadj : ((D.induce (D.toWCC v.val).carrier).induce (Subtype.val ⁻¹' S)ᶜ).Adj
            ⟨⟨y.val, (toWCC_eq_of_reflTransGen
                (hlift_base h1).to_reflTransGen).symm.trans ha⟩, y.property⟩
            ⟨⟨z.val, (toWCC_eq_of_reflTransGen
              (hlift_base (h1.tail h2)).to_reflTransGen).symm.trans ha⟩, z.property⟩ := by
          rw [induce_adj, induce_adj]
          exact induce_adj (D := D) (S := Sᶜ) |>.mp h2
        exact ih.tail hadj
    exact hW (D.toWCC v.val) ⟨⟨v.val, rfl⟩, v.property⟩ (hlift hvv rfl)

/-- A vertex set `S` is a feedback vertex set of `D` if and only if its restriction to every
strongly connected component of `D` is a feedback vertex set of that component. -/
theorem isFeedbackVertexSet_iff_forall_scc {D : Digraph V} {S : Set V} :
    D.IsFeedbackVertexSet S ↔
      ∀ C : D.SCC, (D.induce C.carrier).IsFeedbackVertexSet (Subtype.val ⁻¹' S) := by
  constructor
  · intro hS C
    rw [isFeedbackVertexSet_iff] at hS ⊢
    let φ : ((D.induce C.carrier).induce (Subtype.val ⁻¹' S)ᶜ).Hom (D.induce Sᶜ) :=
      { toFun := fun v ↦ ⟨v.val.val, v.property⟩
        map_rel' := fun hadj ↦ by
          rw [induce_adj, induce_adj] at hadj
          exact induce_adj.mpr hadj }
    exact Hom.isAcyclic_of_codomain φ hS
  · intro hC
    rw [isFeedbackVertexSet_iff]
    intro v hvv
    have hlift_base : ∀ {a b : (Sᶜ : Set V)},
        TransGen (D.induce Sᶜ).Adj a b → TransGen D.Adj a.val b.val := by
      intro a b hab
      induction hab with
      | single h => exact .single (induce_adj.mp h)
      | tail _ h ih => exact ih.tail (induce_adj.mp h)
    have hpath : ∀ {a b : (Sᶜ : Set V)},
        (hab : TransGen (D.induce Sᶜ).Adj a b) →
        (ha : a.val ∈ (D.toSCC v.val).carrier) →
        (hbv : ReflTransGen D.Adj b.val v.val) →
        TransGen ((D.induce (D.toSCC v.val).carrier).induce (Subtype.val ⁻¹' S)ᶜ).Adj
          ⟨⟨a.val, ha⟩, a.property⟩
          ⟨⟨b.val, SCC.mem_carrier_of_reflTransGen_between ha (SCC.mem_carrier_self D v.val)
            (hlift_base hab).to_reflTransGen hbv⟩, b.property⟩ := by
      intro a b hab
      induction hab with
      | @single y h =>
        intro ha hyv
        have hadj : ((D.induce (D.toSCC v.val).carrier).induce (Subtype.val ⁻¹' S)ᶜ).Adj
            ⟨⟨a.val, ha⟩, a.property⟩
            ⟨⟨y.val, SCC.mem_carrier_of_reflTransGen_between ha (SCC.mem_carrier_self D v.val)
              (hlift_base (.single h)).to_reflTransGen hyv⟩, y.property⟩ := by
          rw [induce_adj, induce_adj]
          exact induce_adj (D := D) (S := Sᶜ) |>.mp h
        exact .single hadj
      | @tail y z h1 h2 ih =>
        intro ha hzv
        have hyv : ReflTransGen D.Adj y.val v.val := ReflTransGen.head (induce_adj.mp h2) hzv
        have hadj : ((D.induce (D.toSCC v.val).carrier).induce (Subtype.val ⁻¹' S)ᶜ).Adj
            ⟨⟨y.val, SCC.mem_carrier_of_reflTransGen_between ha (SCC.mem_carrier_self D v.val)
              (hlift_base h1).to_reflTransGen hyv⟩, y.property⟩
            ⟨⟨z.val, SCC.mem_carrier_of_reflTransGen_between ha (SCC.mem_carrier_self D v.val)
              (hlift_base (h1.tail h2)).to_reflTransGen hzv⟩, z.property⟩ := by
          rw [induce_adj, induce_adj]
          exact induce_adj (D := D) (S := Sᶜ) |>.mp h2
        exact (ih ha hyv).tail hadj
    exact hC (D.toSCC v.val) ⟨⟨v.val, SCC.mem_carrier_self D v.val⟩, v.property⟩
      (hpath hvv (SCC.mem_carrier_self D v.val) .refl)

end FeedbackVertexSet

/-! ### Section 3: Feedback Vertex Number and Component Decompositions -/

section FeedbackVertexNumber

variable {V W : Type*}

/-- The feedback vertex number `fvs(D)`: the minimum cardinality of a finite feedback vertex set
of `D` (returning `0` if no finite feedback vertex set exists). -/
noncomputable def feedbackVertexNumber (D : Digraph V) : ℕ :=
  sInf {n : ℕ | ∃ S : Set V, S.Finite ∧ D.IsFeedbackVertexSet S ∧ S.ncard = n}

/-- Definitional unfolding of `Digraph.feedbackVertexNumber`. -/
lemma feedbackVertexNumber_def (D : Digraph V) :
    D.feedbackVertexNumber =
      sInf {n : ℕ | ∃ S : Set V, S.Finite ∧ D.IsFeedbackVertexSet S ∧ S.ncard = n} := by rfl

/-- Every finite digraph admits a feedback vertex set attaining `D.feedbackVertexNumber`. -/
theorem exists_isFeedbackVertexSet_ncard_eq [Finite V] (D : Digraph V) :
    ∃ S : Set V, D.IsFeedbackVertexSet S ∧ S.ncard = D.feedbackVertexNumber := by
  have hne : {n : ℕ | ∃ S : Set V, S.Finite ∧ D.IsFeedbackVertexSet S ∧ S.ncard = n}.Nonempty :=
    ⟨(Set.univ : Set V).ncard, Set.univ, Set.finite_univ, D.isFeedbackVertexSet_univ, rfl⟩
  obtain ⟨S, -, hS, hcard⟩ := Nat.sInf_mem hne
  exact ⟨S, hS, hcard⟩

/-- Any feedback vertex set of a finite digraph has cardinality at least
`D.feedbackVertexNumber`. -/
theorem feedbackVertexNumber_le_of_isFeedbackVertexSet [Finite V] {D : Digraph V} {S : Set V}
    (hS : D.IsFeedbackVertexSet S) : D.feedbackVertexNumber ≤ S.ncard :=
  Nat.sInf_le ⟨S, Set.toFinite S, hS, rfl⟩

/-- Any `Finset` feedback vertex set bounds `D.feedbackVertexNumber`. -/
theorem feedbackVertexNumber_le_card_of_isFeedbackVertexSet [Finite V] {D : Digraph V}
    {S : Finset V} (hS : D.IsFeedbackVertexSet (S : Set V)) :
    D.feedbackVertexNumber ≤ S.card := by
  simpa [Set.ncard_coe_finset] using feedbackVertexNumber_le_of_isFeedbackVertexSet hS

/-- The feedback vertex number never exceeds the number of vertices. -/
theorem feedbackVertexNumber_le_card [Fintype V] (D : Digraph V) :
    D.feedbackVertexNumber ≤ Fintype.card V := by
  have h := feedbackVertexNumber_le_of_isFeedbackVertexSet D.isFeedbackVertexSet_univ
  simpa using h

/-- A finite digraph has feedback vertex number `0` if and only if it is acyclic. -/
theorem feedbackVertexNumber_eq_zero_iff [Finite V] {D : Digraph V} :
    D.feedbackVertexNumber = 0 ↔ D.IsAcyclic := by
  constructor
  · intro h0
    obtain ⟨S, hS, hcard⟩ := D.exists_isFeedbackVertexSet_ncard_eq
    rw [h0, Set.ncard_eq_zero (Set.toFinite S)] at hcard
    rw [hcard] at hS
    exact isFeedbackVertexSet_empty_iff.mp hS
  · intro hacyc
    exact Nat.eq_zero_of_le_zero <| by
      simpa using feedbackVertexNumber_le_of_isFeedbackVertexSet
        (isFeedbackVertexSet_empty_iff.mpr hacyc)

/-- The empty digraph `⊥` has feedback vertex number `0`. -/
@[simp] theorem feedbackVertexNumber_bot : (⊥ : Digraph V).feedbackVertexNumber = 0 := by
  rw [feedbackVertexNumber_def]
  exact Nat.eq_zero_of_le_zero <|
    Nat.sInf_le (m := 0) ⟨∅, Set.finite_empty, isFeedbackVertexSet_bot ∅, Set.ncard_empty _⟩

/-- Every digraph on an empty vertex type has feedback vertex number `0`. -/
@[simp] theorem feedbackVertexNumber_of_isEmpty [IsEmpty V] (D : Digraph V) :
    D.feedbackVertexNumber = 0 :=
  feedbackVertexNumber_eq_zero_iff.mpr (isAcyclic_of_isEmpty D)

/-- Feedback vertex number is monotone under spanning subdigraph inclusion. -/
@[gcongr] theorem feedbackVertexNumber_mono [Finite V] {D₁ D₂ : Digraph V} (h : D₁ ≤ D₂) :
    D₁.feedbackVertexNumber ≤ D₂.feedbackVertexNumber := by
  obtain ⟨S, hS, hcard⟩ := D₂.exists_isFeedbackVertexSet_ncard_eq
  rw [← hcard]
  exact feedbackVertexNumber_le_of_isFeedbackVertexSet (hS.anti h)

/-- Arc reversal preserves the feedback vertex number. -/
@[simp] theorem feedbackVertexNumber_reverse [Finite V] (D : Digraph V) :
    D.reverse.feedbackVertexNumber = D.feedbackVertexNumber := by
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := D.exists_isFeedbackVertexSet_ncard_eq
    rw [← hcard]
    exact feedbackVertexNumber_le_of_isFeedbackVertexSet (isFeedbackVertexSet_reverse_iff.mpr hS)
  · obtain ⟨S, hS, hcard⟩ := D.reverse.exists_isFeedbackVertexSet_ncard_eq
    rw [← hcard]
    exact feedbackVertexNumber_le_of_isFeedbackVertexSet (isFeedbackVertexSet_reverse_iff.mp hS)

/-- Digraph isomorphisms preserve the feedback vertex number. -/
theorem Iso.feedbackVertexNumber_eq [Finite V] [Finite W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : E.feedbackVertexNumber = D.feedbackVertexNumber := by
  apply le_antisymm
  · obtain ⟨S, hS, hcard⟩ := D.exists_isFeedbackVertexSet_ncard_eq
    rw [← hcard, ← Set.ncard_image_of_injective S φ.injective]
    exact feedbackVertexNumber_le_of_isFeedbackVertexSet
      (φ.isFeedbackVertexSet_image_iff.mpr hS)
  · obtain ⟨S, hS, hcard⟩ := E.exists_isFeedbackVertexSet_ncard_eq
    rw [← hcard, ← Set.ncard_image_of_injective S φ.symm.injective]
    exact feedbackVertexNumber_le_of_isFeedbackVertexSet
      ((Iso.isFeedbackVertexSet_image_iff (D := E) (E := D) φ.symm).mpr hS)

/-- Inducing a subdigraph does not increase `feedbackVertexNumber`. -/
theorem feedbackVertexNumber_induce_le [Finite V] (D : Digraph V) (S : Set V) :
    (D.induce S).feedbackVertexNumber ≤ D.feedbackVertexNumber := by
  obtain ⟨F, hF, hcard⟩ := D.exists_isFeedbackVertexSet_ncard_eq
  have hpre : (D.induce S).IsFeedbackVertexSet (Subtype.val ⁻¹' F) := by
    let φ : (D.induce S).Hom D :=
      { toFun := Subtype.val
        map_rel' := fun hadj ↦ induce_adj.mp hadj }
    exact Hom.isFeedbackVertexSet_preimage φ hF
  calc
    (D.induce S).feedbackVertexNumber ≤ (Subtype.val ⁻¹' F : Set S).ncard :=
      feedbackVertexNumber_le_of_isFeedbackVertexSet hpre
    _ = (Subtype.val '' (Subtype.val ⁻¹' F : Set S)).ncard :=
      (Set.ncard_image_of_injective _ Subtype.val_injective).symm
    _ ≤ F.ncard := Set.ncard_le_ncard (Set.image_preimage_subset _ _) (Set.toFinite F)
    _ = D.feedbackVertexNumber := hcard

/-- Deleting a set `T` reduces `fvs(D)` by at most `|T|`. -/
theorem feedbackVertexNumber_le_add_of_sdiff_induce [Finite V] (D : Digraph V) (T : Set V) :
    D.feedbackVertexNumber ≤ (D.induce Tᶜ).feedbackVertexNumber + T.ncard := by
  obtain ⟨F, hF, hcard⟩ := (D.induce Tᶜ).exists_isFeedbackVertexSet_ncard_eq
  have hF' : D.IsFeedbackVertexSet ((Subtype.val '' F) ∪ T) := by
    rw [isFeedbackVertexSet_union_iff_induce]
    simpa [Set.preimage_image_eq _ Subtype.val_injective] using hF
  calc
    D.feedbackVertexNumber ≤ ((Subtype.val '' F) ∪ T).ncard :=
      feedbackVertexNumber_le_of_isFeedbackVertexSet hF'
    _ ≤ (Subtype.val '' F).ncard + T.ncard := Set.ncard_union_le _ _
    _ = F.ncard + T.ncard := by rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    _ = (D.induce Tᶜ).feedbackVertexNumber + T.ncard := by rw [hcard]

/-- Helper for finite union cardinality upper bound. -/
private lemma ncard_biUnion_le_sum {ι α : Type*}
    (s : Finset ι) (f : ι → Set α) :
    (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- Helper for pairwise-disjoint finite union cardinality equality. -/
private lemma ncard_biUnion_eq_sum {ι α : Type*} [Finite α]
    (s : Finset ι) (f : ι → Set α)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (f i) (f j)) :
    (⋃ i ∈ s, f i).ncard = ∑ i ∈ s, (f i).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hat,
      Set.ncard_union_eq _ (Set.toFinite _) (Set.toFinite _)]
    · rw [ih (fun i hi j hj hne ↦ hdisj i (Finset.mem_insert_of_mem hi)
        j (Finset.mem_insert_of_mem hj) hne)]
    · rw [Set.disjoint_iUnion_right]
      intro j
      rw [Set.disjoint_iUnion_right]
      intro hj
      exact hdisj a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj)
        (fun h ↦ hat (h ▸ hj))

/-- Helper for additive decomposition of `feedbackVertexNumber` over a finite partition into
subdigraphs whose restrictions characterize `IsFeedbackVertexSet`. -/
private lemma feedbackVertexNumber_eq_sum_partition [Finite V] {ι : Type*} [Fintype ι]
    (D : Digraph V) (P : ι → Set V)
    (hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j))
    (hcov : (⋃ i, P i) = Set.univ)
    (hchar : ∀ S : Set V, D.IsFeedbackVertexSet S ↔
      ∀ i : ι, (D.induce (P i)).IsFeedbackVertexSet (Subtype.val ⁻¹' S)) :
    D.feedbackVertexNumber = ∑ i : ι, (D.induce (P i)).feedbackVertexNumber := by
  classical
  apply le_antisymm
  · have hchoose : ∀ i : ι, ∃ F : Set (P i),
        (D.induce (P i)).IsFeedbackVertexSet F ∧ F.ncard = (D.induce (P i)).feedbackVertexNumber :=
      fun i ↦ (D.induce (P i)).exists_isFeedbackVertexSet_ncard_eq
    choose F hF hcard using hchoose
    let S : Set V := ⋃ i : ι, Subtype.val '' F i
    have hpre : ∀ i : ι, (Subtype.val ⁻¹' S : Set (P i)) = F i := by
      intro i
      ext ⟨v, hv⟩
      simp only [S, Set.mem_preimage, Set.mem_iUnion, Set.mem_image]
      constructor
      · rintro ⟨j, ⟨⟨x, hx⟩, hxF, hxv⟩⟩
        have hxv' : x = v := hxv
        have hij : j = i := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) hx (hxv' ▸ hv)
        subst hij
        have heq : (⟨x, hx⟩ : P j) = ⟨v, hv⟩ := Subtype.ext hxv'
        rwa [← heq]
      · intro hvF
        exact ⟨i, ⟨v, hv⟩, hvF, rfl⟩
    have hS : D.IsFeedbackVertexSet S := (hchar S).mpr fun i ↦ by
      rw [hpre i]; exact hF i
    have hS_card : S.ncard ≤ ∑ i : ι, (D.induce (P i)).feedbackVertexNumber := by
      calc
        S.ncard = (⋃ i ∈ (Finset.univ : Finset ι), Subtype.val '' F i).ncard := by
          congr 1; ext v; simp [S]
        _ ≤ ∑ i ∈ (Finset.univ : Finset ι), (Subtype.val '' F i).ncard :=
          ncard_biUnion_le_sum Finset.univ (fun i ↦ Subtype.val '' F i)
        _ = ∑ i : ι, (D.induce (P i)).feedbackVertexNumber := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Set.ncard_image_of_injective _ Subtype.val_injective, hcard i]
    exact (feedbackVertexNumber_le_of_isFeedbackVertexSet hS).trans hS_card
  · obtain ⟨S, hS, hScard⟩ := D.exists_isFeedbackVertexSet_ncard_eq
    have hS_i := (hchar S).mp hS
    have hle : ∑ i : ι, (D.induce (P i)).feedbackVertexNumber ≤
        ∑ i : ι, (Subtype.val ⁻¹' S : Set (P i)).ncard :=
      Finset.sum_le_sum fun i _ ↦ feedbackVertexNumber_le_of_isFeedbackVertexSet (hS_i i)
    have hsum_eq : ∑ i : ι, (Subtype.val ⁻¹' S : Set (P i)).ncard = S.ncard := by
      have hpart : S = ⋃ i ∈ (Finset.univ : Finset ι), (S ∩ P i) := by
        ext v
        simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_inter_iff]
        constructor
        · intro hv
          have hv' : v ∈ (⋃ i, P i) := by rw [hcov]; trivial
          obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv'
          exact ⟨i, trivial, hv, hi⟩
        · rintro ⟨_, _, hv, _⟩; exact hv
      have hterm : ∀ i : ι, (Subtype.val ⁻¹' S : Set (P i)).ncard = (S ∩ P i).ncard := by
        intro i
        rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
        congr 1
        ext v
        simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Subtype.exists]
        exact ⟨fun ⟨x, hx, hxS, hxv⟩ ↦ hxv ▸ ⟨hxS, hx⟩, fun ⟨hvS, hvP⟩ ↦ ⟨v, hvP, hvS, rfl⟩⟩
      simp_rw [hterm]
      calc
        ∑ i : ι, (S ∩ P i).ncard = (⋃ i ∈ (Finset.univ : Finset ι), (S ∩ P i)).ncard := by
          symm
          refine ncard_biUnion_eq_sum Finset.univ (fun i ↦ S ∩ P i) fun i _ j _ hne ↦ ?_
          exact (hdisj hne).mono Set.inter_subset_right Set.inter_subset_right
        _ = S.ncard := by rw [← hpart]
    exact hle.trans_eq (hsum_eq.trans hScard)

/-- The feedback vertex number of a finite digraph is the sum of the feedback vertex numbers of
its weakly connected components. -/
theorem feedbackVertexNumber_eq_sum_wcc [Finite V] (D : Digraph V) [Fintype D.WCC] :
    D.feedbackVertexNumber = ∑ W : D.WCC, (D.induce W.carrier).feedbackVertexNumber :=
  feedbackVertexNumber_eq_sum_partition D (fun W : D.WCC ↦ W.carrier)
    (WCC.pairwise_disjoint_carrier D) (WCC.iUnion_carrier D)
    (fun _ ↦ isFeedbackVertexSet_iff_forall_wcc)

/-- The feedback vertex number of a finite digraph is the sum of the feedback vertex numbers of
its strongly connected components. -/
theorem feedbackVertexNumber_eq_sum_scc [Finite V] (D : Digraph V) [Fintype D.SCC] :
    D.feedbackVertexNumber = ∑ C : D.SCC, (D.induce C.carrier).feedbackVertexNumber :=
  feedbackVertexNumber_eq_sum_partition D (fun C : D.SCC ↦ C.carrier)
    (SCC.pairwise_disjoint_carrier D) (SCC.iUnion_carrier D)
    (fun _ ↦ isFeedbackVertexSet_iff_forall_scc)

end FeedbackVertexNumber

/-! ### Section 4: Extremal Oriented-Graph Ratio and Open Conjectures -/

section ExtremalRatio

/-- The supremum `f(k)` of `fvs(D) / |V(D)|` taken over all finite nonempty oriented graphs `D`
on `Fin n` (`n ≥ 1`) with maximum total degree at most `k`. -/
noncomputable def orientedMaxDegreeFvsSup (k : ℕ) : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (D : Digraph (Fin n)),
    D.IsOriented ∧ D.maxTotalDegree ≤ k ∧ r = (D.feedbackVertexNumber : ℝ) / (n : ℝ)}

/-- Definitional unfolding of `Digraph.orientedMaxDegreeFvsSup`. -/
lemma orientedMaxDegreeFvsSup_def (k : ℕ) :
    orientedMaxDegreeFvsSup k =
      sSup {r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (D : Digraph (Fin n)),
        D.IsOriented ∧ D.maxTotalDegree ≤ k ∧ r = (D.feedbackVertexNumber : ℝ) / (n : ℝ)} := by
  rfl

/-- The set of realized ratios `fvs(D) / n` for oriented graphs with `Δ(D) ≤ k` is nonempty. -/
theorem orientedMaxDegreeFvsSup_set_nonempty (k : ℕ) :
    {r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (D : Digraph (Fin n)),
      D.IsOriented ∧ D.maxTotalDegree ≤ k ∧ r = (D.feedbackVertexNumber : ℝ) / (n : ℝ)}.Nonempty :=
  ⟨0, 1, Nat.one_pos, ⊥, isOriented_bot, by simp, by simp⟩

/-- The set of realized ratios `fvs(D) / n` is bounded above by `1`. -/
theorem orientedMaxDegreeFvsSup_set_bddAbove (k : ℕ) :
    BddAbove {r : ℝ | ∃ (n : ℕ) (_ : 0 < n) (D : Digraph (Fin n)),
      D.IsOriented ∧ D.maxTotalDegree ≤ k ∧ r = (D.feedbackVertexNumber : ℝ) / (n : ℝ)} := by
  refine ⟨1, ?_⟩
  rintro r ⟨n, hn, D, -, -, rfl⟩
  rw [div_le_one (Nat.cast_pos.mpr hn)]
  exact_mod_cast (D.feedbackVertexNumber_le_card.trans_eq (Fintype.card_fin n))

/-- Any finite nonempty oriented graph `D` with `Δ(D) ≤ k` gives a lower bound on
`orientedMaxDegreeFvsSup k`. -/
theorem le_orientedMaxDegreeFvsSup {V : Type*} [Fintype V] [Nonempty V] {D : Digraph V} {k : ℕ}
    (hor : D.IsOriented) (hdeg : D.maxTotalDegree ≤ k) :
    (D.feedbackVertexNumber : ℝ) / (Fintype.card V : ℝ) ≤ orientedMaxDegreeFvsSup k := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let D' : Digraph (Fin (Fintype.card V)) := D.mapEquiv e
  let φ : D.Iso D' := D.isoMapEquiv e
  refine le_csSup (orientedMaxDegreeFvsSup_set_bddAbove k) ?_
  refine ⟨Fintype.card V, Fintype.card_pos, D', φ.isOriented_iff.mp hor,
    φ.maxTotalDegree_eq.le.trans hdeg, ?_⟩
  rw [φ.feedbackVertexNumber_eq]

/-- If every finite oriented graph with `Δ(D) ≤ k` satisfies `fvs(D) / |V(D)| ≤ c`, then
`orientedMaxDegreeFvsSup k ≤ c`. -/
theorem orientedMaxDegreeFvsSup_le {k : ℕ} {c : ℝ}
    (hc : ∀ (n : ℕ) (_ : 0 < n) (D : Digraph (Fin n)),
      D.IsOriented → D.maxTotalDegree ≤ k → (D.feedbackVertexNumber : ℝ) / (n : ℝ) ≤ c) :
    orientedMaxDegreeFvsSup k ≤ c := by
  rw [orientedMaxDegreeFvsSup_def]
  refine csSup_le (orientedMaxDegreeFvsSup_set_nonempty k) ?_
  rintro r ⟨n, hn, D, hor, hdeg, rfl⟩
  exact hc n hn D hor hdeg

/-- `orientedMaxDegreeFvsSup` is monotone in the maximum degree bound `k`. -/
@[gcongr] theorem orientedMaxDegreeFvsSup_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    orientedMaxDegreeFvsSup k₁ ≤ orientedMaxDegreeFvsSup k₂ :=
  orientedMaxDegreeFvsSup_le fun n hn D hor hdeg ↦ by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simpa [Fintype.card_fin] using
      le_orientedMaxDegreeFvsSup (D := D) hor (hdeg.trans hk)

/-- Open conjecture (Ai–Gutin–Liu–Yeo–Zhou): there exists a constant `θ > 0` such that for all
`k ≥ 3`, `orientedMaxDegreeFvsSup k ≤ 1 - θ * log₂(k) / k`. -/
def AsymptoticOrientedMaxDegreeFvsConjecture : Prop :=
  ∃ θ : ℝ, 0 < θ ∧ ∀ k : ℕ, 3 ≤ k →
    orientedMaxDegreeFvsSup k ≤ 1 - θ * (Real.logb 2 (k : ℝ) / (k : ℝ))

/-- Definitional unfolding of `Digraph.AsymptoticOrientedMaxDegreeFvsConjecture`. -/
lemma asymptoticOrientedMaxDegreeFvsConjecture_def :
    AsymptoticOrientedMaxDegreeFvsConjecture =
      ∃ θ : ℝ, 0 < θ ∧ ∀ k : ℕ, 3 ≤ k →
        orientedMaxDegreeFvsSup k ≤ 1 - θ * (Real.logb 2 (k : ℝ) / (k : ℝ)) := by rfl

/-- Characterization of `Digraph.AsymptoticOrientedMaxDegreeFvsConjecture`. -/
@[grind =] theorem asymptoticOrientedMaxDegreeFvsConjecture_iff :
    AsymptoticOrientedMaxDegreeFvsConjecture ↔
      ∃ θ : ℝ, 0 < θ ∧ ∀ k : ℕ, 3 ≤ k →
        orientedMaxDegreeFvsSup k ≤ 1 - θ * (Real.logb 2 (k : ℝ) / (k : ℝ)) := by rfl

/-- Open conjecture (Ai–Gutin–Liu–Yeo–Zhou): for oriented graphs of maximum total degree at most
`6`, the extremal feedback vertex set ratio equals `4 / 7`. -/
def OrientedMaxDegreeSixFvsConjecture : Prop :=
  orientedMaxDegreeFvsSup 6 = 4 / 7

/-- Definitional unfolding of `Digraph.OrientedMaxDegreeSixFvsConjecture`. -/
lemma orientedMaxDegreeSixFvsConjecture_def :
    OrientedMaxDegreeSixFvsConjecture = (orientedMaxDegreeFvsSup 6 = 4 / 7) := by rfl

/-- Characterization of `Digraph.OrientedMaxDegreeSixFvsConjecture`. -/
@[grind =] theorem orientedMaxDegreeSixFvsConjecture_iff :
    OrientedMaxDegreeSixFvsConjecture ↔ orientedMaxDegreeFvsSup 6 = 4 / 7 := by rfl

end ExtremalRatio

/-! ### Section 5: Concrete Witnesses -/

section Witnesses

/-- The directed 3-cycle on `Fin 3` has feedback vertex number `1` and maximum total degree `2`. -/
theorem feedbackVertexNumber_cycle_fin_three :
    let C : Digraph (Fin 3) := ofArcSet {(0, 1), (1, 2), (2, 0)}
    C.IsOriented ∧ C.maxTotalDegree = 2 ∧ C.feedbackVertexNumber = 1 := by
  intro C
  have hC_adj : ∀ u v : Fin 3, C.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) :=
    fun u v ↦ by simp [C, ofArcSet_adj]
  have hor : C.IsOriented := by
    intro u v huv hvu
    rw [hC_adj] at huv hvu
    omega
  have hdeg : C.maxTotalDegree = 2 := by
    have hall : ∀ v : Fin 3, C.totalDegree v = 2 := by
      intro v
      have hout : C.outDegree v = 1 := by
        rw [outDegree_eq_ncard]
        fin_cases v
        · have : C.outNeighborSet 0 = {1} := by ext w; simp [mem_outNeighborSet_iff, hC_adj]
          simp [this]
        · have : C.outNeighborSet 1 = {2} := by ext w; simp [mem_outNeighborSet_iff, hC_adj]
          simp [this]
        · have : C.outNeighborSet 2 = {0} := by ext w; simp [mem_outNeighborSet_iff, hC_adj]
          simp [this]
      have hin : C.inDegree v = 1 := by
        rw [inDegree_eq_ncard]
        fin_cases v
        · have : C.inNeighborSet 0 = {2} := by ext w; simp [mem_inNeighborSet_iff, hC_adj]
          simp [this]
        · have : C.inNeighborSet 1 = {0} := by ext w; simp [mem_inNeighborSet_iff, hC_adj]
          simp [this]
        · have : C.inNeighborSet 2 = {1} := by ext w; simp [mem_inNeighborSet_iff, hC_adj]
          simp [this]
      rw [totalDegree_def, hout, hin]
    apply le_antisymm
    · exact maxTotalDegree_le_iff.mpr fun v ↦ (hall v).le
    · rw [← hall 0]; exact C.totalDegree_le_maxTotalDegree 0
  have hnot_acyc : ¬ C.IsAcyclic := by
    intro hacyc
    have h01 : C.Adj 0 1 := (hC_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
    have h12 : C.Adj 1 2 := (hC_adj 1 2).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have h20 : C.Adj 2 0 := (hC_adj 2 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    exact hacyc 0 (((TransGen.single h01).tail h12).tail h20)
  have hfvs_ge : 1 ≤ C.feedbackVertexNumber := by
    by_contra hlt
    have h0 : C.feedbackVertexNumber = 0 := by omega
    exact hnot_acyc (feedbackVertexNumber_eq_zero_iff.mp h0)
  have hfvs_le : C.feedbackVertexNumber ≤ 1 := by
    have h0fvs : C.IsFeedbackVertexSet ({0} : Set (Fin 3)) := by
      rw [isFeedbackVertexSet_iff]
      intro v hvv
      have hstep : ∀ {a b : ({0}ᶜ : Set (Fin 3))},
          (C.induce {0}ᶜ).Adj a b → a.val.val < b.val.val := by
        intro a b hab
        rw [induce_adj, hC_adj] at hab
        have ha : a.val ≠ 0 := a.property
        have hb : b.val ≠ 0 := b.property
        omega
      have htrans : ∀ {a b : ({0}ᶜ : Set (Fin 3))},
          TransGen (C.induce {0}ᶜ).Adj a b → a.val.val < b.val.val := by
        intro a b hab
        induction hab with
        | single h => exact hstep h
        | tail _ h ih => exact ih.trans (hstep h)
      exact lt_irrefl _ (htrans hvv)
    simpa using feedbackVertexNumber_le_of_isFeedbackVertexSet h0fvs
  exact ⟨hor, hdeg, le_antisymm hfvs_le hfvs_ge⟩

/-- The directed 2-arc path on `Fin 3` is acyclic, has feedback vertex number `0`, and has
maximum total degree `2`. -/
theorem feedbackVertexNumber_path_fin_three :
    let P : Digraph (Fin 3) := ofArcSet {(0, 1), (1, 2)}
    P.IsAcyclic ∧ P.maxTotalDegree = 2 ∧ P.feedbackVertexNumber = 0 := by
  intro P
  have hP_adj : ∀ u v : Fin 3, P.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) :=
    fun u v ↦ by simp [P, ofArcSet_adj]
  have hacyc : P.IsAcyclic := by
    intro v hvv
    have htrans : ∀ {a b : Fin 3}, TransGen P.Adj a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h => rw [hP_adj] at h; omega
      | tail _ h ih => rw [hP_adj] at h; omega
    exact lt_irrefl _ (htrans hvv)
  have hdeg : P.maxTotalDegree = 2 := by
    have h0 : P.totalDegree 0 = 1 := by
      rw [totalDegree_def, outDegree_eq_ncard, inDegree_eq_ncard]
      have ho : P.outNeighborSet 0 = {1} := by ext w; simp [mem_outNeighborSet_iff, hP_adj]
      have hi : P.inNeighborSet 0 = ∅ := by ext w; simp [mem_inNeighborSet_iff, hP_adj]
      simp [ho, hi]
    have h1 : P.totalDegree 1 = 2 := by
      rw [totalDegree_def, outDegree_eq_ncard, inDegree_eq_ncard]
      have ho : P.outNeighborSet 1 = {2} := by ext w; simp [mem_outNeighborSet_iff, hP_adj]
      have hi : P.inNeighborSet 1 = {0} := by ext w; simp [mem_inNeighborSet_iff, hP_adj]
      simp [ho, hi]
    have h2 : P.totalDegree 2 = 1 := by
      rw [totalDegree_def, outDegree_eq_ncard, inDegree_eq_ncard]
      have ho : P.outNeighborSet 2 = ∅ := by ext w; simp [mem_outNeighborSet_iff, hP_adj]
      have hi : P.inNeighborSet 2 = {1} := by ext w; simp [mem_inNeighborSet_iff, hP_adj]
      simp [ho, hi]
    have hall : ∀ v : Fin 3, P.totalDegree v ≤ 2 := by
      intro v
      fin_cases v
      · simpa using h0.le.trans (by decide : 1 ≤ 2)
      · simpa using h1.le
      · simpa using h2.le.trans (by decide : 1 ≤ 2)
    apply le_antisymm (maxTotalDegree_le_iff.mpr hall)
    rw [← h1]; exact P.totalDegree_le_maxTotalDegree 1
  exact ⟨hacyc, hdeg, feedbackVertexNumber_eq_zero_iff.mpr hacyc⟩

/-- Combined concrete witness on `Fin 3` separating cyclic and acyclic oriented digraphs. -/
theorem exists_fin_three_fvs_witnesses :
    (∃ C : Digraph (Fin 3), C.IsOriented ∧ C.maxTotalDegree = 2 ∧ C.feedbackVertexNumber = 1) ∧
    (∃ P : Digraph (Fin 3), P.IsAcyclic ∧ P.maxTotalDegree = 2 ∧ P.feedbackVertexNumber = 0) :=
  ⟨⟨_, feedbackVertexNumber_cycle_fin_three⟩, ⟨_, feedbackVertexNumber_path_fin_three⟩⟩

end Witnesses

end Digraph
