module

public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph
public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import Mathlib.Data.Set.Card

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Balanced Vertex Separators, Encoding, and NP Membership of Vertex Bisection

Formalizes balanced vertex separators (`SimpleGraph.IsBalancedVertexSeparator`) and the vertex
bisection number (`SimpleGraph.vertexBisectionNum`) on arbitrary simple graphs, proves exact
formulas on edgeless and complete finite graphs as well as graph-isomorphism invariance, defines
the canonical decision problem (`Computability.VertexBisectionInstance`,
`Computability.encodeVertexBisection`, `Computability.vertexBisectionLanguage`), and establishes
membership in `Computability.InNP` via bounded `ArrayMachine` combinators under standard Lean
axioms.

## Main declarations

- **Balanced separators & bisection number**: `SimpleGraph.IsBalancedVertexSeparator`,
  `SimpleGraph.isBalancedVertexSeparator_def`, `SimpleGraph.isBalancedVertexSeparator_iff`,
  `SimpleGraph.IsBalancedVertexSeparator.symm`,
  `SimpleGraph.isBalancedVertexSeparator_empty_empty_univ`,
  `SimpleGraph.IsBalancedVertexSeparator.ncard_sum_eq`,
  `SimpleGraph.Iso.isBalancedVertexSeparator_iff`, `SimpleGraph.vertexBisectionNum`,
  `SimpleGraph.vertexBisectionNum_def`, `SimpleGraph.exists_isBalancedVertexSeparator_ncard_eq`,
  `SimpleGraph.IsBalancedVertexSeparator.vertexBisectionNum_le`,
  `SimpleGraph.vertexBisectionNum_le_iff`, `SimpleGraph.vertexBisectionNum_le_card`,
  `SimpleGraph.vertexBisectionNum_mono`, `SimpleGraph.Iso.vertexBisectionNum_eq`,
  `SimpleGraph.vertexBisectionNum_bot`, `SimpleGraph.vertexBisectionNum_top`.
- **Decision language, witnesses, & NP membership**:
  `Computability.VertexBisectionInstance`, `Computability.encodeVertexBisection`,
  `Computability.encodeVertexBisection_def`, `Computability.encodeVertexBisection_apply`,
  `Computability.length_encodeVertexBisection`, `Computability.encodeVertexBisection_injective`,
  `Computability.vertexBisectionLanguage`, `Computability.vertexBisectionLanguage_def`,
  `Computability.mem_vertexBisectionLanguage_iff`,
  `Computability.mem_vertexBisectionLanguage_iff_exists`,
  `Computability.yesWitnessVertexBisection`, `Computability.noWitnessVertexBisection`,
  `Computability.yesWitnessVertexBisection_mem`, `Computability.noWitnessVertexBisection_not_mem`,
  `Computability.exists_mem_and_not_mem_vertexBisectionLanguage`,
  `Computability.vertexBisectionLanguage_inNP`.

## References

* Walid Ben-Ameur, Harmender Gahlawat, Alessandro Maddaloni, *Hunting a rabbit: complexity,
  approximability and some characterizations*, arXiv:2502.15982 (2025) (source licensed under CC
  BY 4.0).
-/

public section

namespace SimpleGraph

section VertexBisection

variable {V W : Type*}

/-- A tripartition `(A, B, C)` of `V` is a *balanced vertex separator* of `G` if `A`, `B`, `C`
are pairwise disjoint with union `Set.univ`, satisfy `|A| ≤ |B| + 1` and `|B| ≤ |A| + 1` via
`Set.ncard`, and have no edge of `G` joining `A` to `B`. -/
def IsBalancedVertexSeparator (G : SimpleGraph V) (A B C : Set V) : Prop :=
  Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.univ ∧
    A.ncard ≤ B.ncard + 1 ∧ B.ncard ≤ A.ncard + 1 ∧
    ∀ ⦃u : V⦄, u ∈ A → ∀ ⦃v : V⦄, v ∈ B → ¬ G.Adj u v

/-- Definitional unfolding of `SimpleGraph.IsBalancedVertexSeparator`. -/
lemma isBalancedVertexSeparator_def (G : SimpleGraph V) (A B C : Set V) :
    G.IsBalancedVertexSeparator A B C =
      (Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.univ ∧
        A.ncard ≤ B.ncard + 1 ∧ B.ncard ≤ A.ncard + 1 ∧
        ∀ ⦃u : V⦄, u ∈ A → ∀ ⦃v : V⦄, v ∈ B → ¬ G.Adj u v) := by rfl

/-- Characterization of `SimpleGraph.IsBalancedVertexSeparator`. -/
@[simp, grind =]
lemma isBalancedVertexSeparator_iff {G : SimpleGraph V} {A B C : Set V} :
    G.IsBalancedVertexSeparator A B C ↔
      Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧ A ∪ B ∪ C = Set.univ ∧
        A.ncard ≤ B.ncard + 1 ∧ B.ncard ≤ A.ncard + 1 ∧
        ∀ ⦃u : V⦄, u ∈ A → ∀ ⦃v : V⦄, v ∈ B → ¬ G.Adj u v := Iff.rfl

/-- Symmetry of `IsBalancedVertexSeparator` when swapping the two balanced sides `A` and `B`. -/
theorem IsBalancedVertexSeparator.symm {G : SimpleGraph V} {A B C : Set V}
    (h : G.IsBalancedVertexSeparator A B C) : G.IsBalancedVertexSeparator B A C := by
  refine ⟨h.1.symm, h.2.2.1, h.2.1, ?_, h.2.2.2.2.2.1, h.2.2.2.2.1, fun u hu v hv hadj ↦ ?_⟩
  · rw [Set.union_comm B A]
    exact h.2.2.2.1
  · exact h.2.2.2.2.2.2 hv hu hadj.symm

/-- Every simple graph admits the trivial balanced vertex separator `(∅, ∅, Set.univ)`. -/
theorem isBalancedVertexSeparator_empty_empty_univ (G : SimpleGraph V) :
    G.IsBalancedVertexSeparator ∅ ∅ Set.univ := by
  simp [isBalancedVertexSeparator_iff]

/-- For a balanced vertex separator `(A, B, C)` on a finite vertex type `V`, the `Set.ncard`
cardinalities sum to `Nat.card V`. -/
theorem IsBalancedVertexSeparator.ncard_sum_eq [Finite V] {G : SimpleGraph V} {A B C : Set V}
    (h : G.IsBalancedVertexSeparator A B C) :
    A.ncard + B.ncard + C.ncard = Nat.card V := by
  have hAB : (A ∪ B).ncard = A.ncard + B.ncard := Set.ncard_union_eq h.1
  have hABC : (A ∪ B ∪ C).ncard = (A ∪ B).ncard + C.ncard :=
    Set.ncard_union_eq (Set.disjoint_union_left.mpr ⟨h.2.1, h.2.2.1⟩)
  rw [← hAB, ← hABC, h.2.2.2.1, Set.ncard_univ]

/-- Graph isomorphism invariance of `IsBalancedVertexSeparator`. -/
theorem Iso.isBalancedVertexSeparator_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) {A B C : Set W} :
    G.IsBalancedVertexSeparator (e '' A) (e '' B) (e '' C) ↔
      H.IsBalancedVertexSeparator A B C := by
  simp only [SimpleGraph.isBalancedVertexSeparator_iff, Set.disjoint_image_iff e.injective,
    Set.ncard_image_of_injective _ e.injective]
  have huniv : e '' A ∪ e '' B ∪ e '' C = Set.univ ↔ A ∪ B ∪ C = Set.univ := by
    rw [← Set.image_union, ← Set.image_union]
    refine ⟨fun h ↦ Set.eq_univ_iff_forall.mpr fun w ↦ ?_, fun h ↦ by
      rw [h, Set.image_univ, e.surjective.range_eq]⟩
    obtain ⟨u, hu, heq⟩ := Set.eq_univ_iff_forall.mp h (e w)
    exact e.injective heq ▸ hu
  have hadj : (∀ ⦃u : V⦄, u ∈ e '' A → ∀ ⦃v : V⦄, v ∈ e '' B → ¬ G.Adj u v) ↔
      (∀ ⦃u : W⦄, u ∈ A → ∀ ⦃v : W⦄, v ∈ B → ¬ H.Adj u v) := by
    refine ⟨fun h u hu v hv ↦ ?_, fun h u hu v hv ↦ ?_⟩
    · have := h ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      rwa [e.map_adj_iff] at this
    · rcases hu with ⟨u', hu', rfl⟩
      rcases hv with ⟨v', hv', rfl⟩
      rw [e.map_adj_iff]
      exact h hu' hv'
  rw [huniv, hadj]

/-- The *vertex bisection number* (balanced vertex separator size) of a finite simple graph `G`:
the minimum cardinality `|C|` over all balanced vertex separators `(A, B, C)` of `G`. -/
noncomputable def vertexBisectionNum [Finite V] (G : SimpleGraph V) : ℕ :=
  let _ := Fintype.ofFinite V
  sInf {k : ℕ | ∃ A B C : Finset V,
    G.IsBalancedVertexSeparator (A : Set V) (B : Set V) (C : Set V) ∧
      A.card + B.card + C.card = (Finset.univ : Finset V).card ∧ C.card = k}

/-- Definitional unfolding of `SimpleGraph.vertexBisectionNum`. -/
lemma vertexBisectionNum_def [Finite V] (G : SimpleGraph V) :
    G.vertexBisectionNum =
      let _ := Fintype.ofFinite V
      sInf {k : ℕ | ∃ A B C : Finset V,
        G.IsBalancedVertexSeparator (A : Set V) (B : Set V) (C : Set V) ∧
          A.card + B.card + C.card = (Finset.univ : Finset V).card ∧ C.card = k} := by rfl

/-- Every finite simple graph `G` attains `G.vertexBisectionNum` at some balanced vertex
separator `(A, B, C)`. -/
theorem exists_isBalancedVertexSeparator_ncard_eq [Finite V] (G : SimpleGraph V) :
    ∃ A B C : Set V, G.IsBalancedVertexSeparator A B C ∧ C.ncard = G.vertexBisectionNum := by
  let _ := Fintype.ofFinite V
  have hne : {k : ℕ | ∃ A B C : Finset V,
      G.IsBalancedVertexSeparator (A : Set V) (B : Set V) (C : Set V) ∧
        A.card + B.card + C.card = (Finset.univ : Finset V).card ∧ C.card = k}.Nonempty :=
    ⟨(Finset.univ : Finset V).card, ∅, ∅, Finset.univ, by simp [isBalancedVertexSeparator_iff],
      by simp, rfl⟩
  obtain ⟨A, B, C, hsep, -, hcard⟩ := Nat.sInf_mem hne
  exact ⟨(A : Set V), (B : Set V), (C : Set V), hsep, (Set.ncard_coe_finset C).trans hcard⟩

/-- Any balanced vertex separator `(A, B, C)` of `G` witnesses `G.vertexBisectionNum ≤ C.ncard`. -/
theorem IsBalancedVertexSeparator.vertexBisectionNum_le [Finite V] {G : SimpleGraph V}
    {A B C : Set V} (h : G.IsBalancedVertexSeparator A B C) :
    G.vertexBisectionNum ≤ C.ncard := by
  let _ := Fintype.ofFinite V
  have hcA : ((Set.toFinite A).toFinset).card = A.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hcB : ((Set.toFinite B).toFinset).card = B.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hcC : ((Set.toFinite C).toFinset).card = C.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  refine Nat.sInf_le ⟨(Set.toFinite A).toFinset, (Set.toFinite B).toFinset,
    (Set.toFinite C).toFinset, ?_, ?_, hcC⟩
  · simpa [Set.Finite.coe_toFinset] using h
  · rw [hcA, hcB, hcC, h.ncard_sum_eq, Finset.card_univ, Nat.card_eq_fintype_card]

/-- Characterization of `G.vertexBisectionNum ≤ k` in terms of an explicit balanced separator. -/
theorem vertexBisectionNum_le_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.vertexBisectionNum ≤ k ↔
      ∃ A B C : Set V, G.IsBalancedVertexSeparator A B C ∧ C.ncard ≤ k := by
  constructor
  · intro hle
    obtain ⟨A, B, C, hsep, hC⟩ := G.exists_isBalancedVertexSeparator_ncard_eq
    exact ⟨A, B, C, hsep, hC.symm ▸ hle⟩
  · rintro ⟨A, B, C, hsep, hCk⟩
    exact hsep.vertexBisectionNum_le.trans hCk

/-- Trivial upper bound: `G.vertexBisectionNum ≤ Nat.card V` for every finite graph `G`. -/
theorem vertexBisectionNum_le_card [Finite V] (G : SimpleGraph V) :
    G.vertexBisectionNum ≤ Nat.card V :=
  (isBalancedVertexSeparator_empty_empty_univ G).vertexBisectionNum_le.trans_eq (Set.ncard_univ V)

/-- Monotonicity of `vertexBisectionNum` under subgraph inclusion `G ≤ H`. -/
theorem vertexBisectionNum_mono [Finite V] {G H : SimpleGraph V} (hGH : G ≤ H) :
    G.vertexBisectionNum ≤ H.vertexBisectionNum := by
  obtain ⟨A, B, C, hsep, hC⟩ := H.exists_isBalancedVertexSeparator_ncard_eq
  rw [← hC]
  exact IsBalancedVertexSeparator.vertexBisectionNum_le
    ⟨hsep.1, hsep.2.1, hsep.2.2.1, hsep.2.2.2.1, hsep.2.2.2.2.1, hsep.2.2.2.2.2.1,
      fun u hu v hv hadj ↦ hsep.2.2.2.2.2.2 hu hv (hGH hadj)⟩

/-- Graph isomorphism invariance of `vertexBisectionNum`. -/
theorem Iso.vertexBisectionNum_eq [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ≃g G) : H.vertexBisectionNum = G.vertexBisectionNum := by
  apply le_antisymm
  · obtain ⟨A, B, C, hsep, hC⟩ := G.exists_isBalancedVertexSeparator_ncard_eq
    rw [← hC]
    have hsep' := (e.symm.isBalancedVertexSeparator_iff).mpr hsep
    simpa [Set.ncard_image_of_injective _ e.symm.injective] using hsep'.vertexBisectionNum_le
  · obtain ⟨A, B, C, hsep, hC⟩ := H.exists_isBalancedVertexSeparator_ncard_eq
    rw [← hC]
    have hsep' := (e.isBalancedVertexSeparator_iff).mpr hsep
    simpa [Set.ncard_image_of_injective _ e.injective] using hsep'.vertexBisectionNum_le

/-- The edgeless graph `(⊥ : SimpleGraph V)` on any finite vertex type has vertex bisection number
`0`. -/
@[simp]
theorem vertexBisectionNum_bot [Finite V] : (⊥ : SimpleGraph V).vertexBisectionNum = 0 := by
  let n := Nat.card V
  let e : V ≃ Fin n := Finite.equivFin V
  let fA : Fin (n / 2) → V := fun i ↦ e.symm ⟨i.val, by omega⟩
  let fB : Fin (n - n / 2) → V := fun i ↦ e.symm ⟨n / 2 + i.val, by omega⟩
  have hfA : Function.Injective fA := fun i j hij ↦ Fin.ext (by
    have := congrArg (fun v ↦ (e v).val) hij
    simpa [fA] using this)
  have hfB : Function.Injective fB := fun i j hij ↦ Fin.ext (by
    have := congrArg (fun v ↦ (e v).val) hij
    simp only [fB, Equiv.apply_symm_apply] at this
    omega)
  let A := Set.range fA
  let B := Set.range fB
  have hAB : Disjoint A B := by
    rw [Set.disjoint_iff]
    rintro v ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩
    have := congrArg (fun w ↦ (e w).val) hj
    simp only [fA, fB, Equiv.apply_symm_apply] at this
    omega
  have huniv : A ∪ B ∪ ∅ = Set.univ := by
    ext v
    simp only [Set.union_empty, Set.mem_union, Set.mem_univ, iff_true]
    by_cases hv : (e v).val < n / 2
    · left
      refine ⟨⟨(e v).val, hv⟩, ?_⟩
      simp [fA]
    · right
      refine ⟨⟨(e v).val - n / 2, by omega⟩, ?_⟩
      apply e.injective
      ext
      simp [fB]
      omega
  have hcA : A.ncard = n / 2 := by
    rw [Set.ncard_range_of_injective hfA, Nat.card_fin]
  have hcB : B.ncard = n - n / 2 := by
    rw [Set.ncard_range_of_injective hfB, Nat.card_fin]
  have hsep : (⊥ : SimpleGraph V).IsBalancedVertexSeparator A B ∅ :=
    ⟨hAB, disjoint_bot_right, disjoint_bot_right, huniv,
      by omega, by omega, fun _ _ _ _ h ↦ h⟩
  exact Nat.le_zero.mp (hsep.vertexBisectionNum_le.trans_eq (Set.ncard_empty V))

/-- The complete graph `(⊤ : SimpleGraph V)` on any finite vertex type has vertex bisection number
`Nat.card V - 1`. -/
@[simp]
theorem vertexBisectionNum_top [Finite V] :
    (⊤ : SimpleGraph V).vertexBisectionNum = Nat.card V - 1 := by
  apply le_antisymm
  · rcases isEmpty_or_nonempty V with hV | hV
    · simpa [Nat.card_of_isEmpty] using (⊤ : SimpleGraph V).vertexBisectionNum_le_card
    · let v₀ : V := Classical.arbitrary V
      have hsep : (⊤ : SimpleGraph V).IsBalancedVertexSeparator {v₀} ∅ ({v₀}ᶜ) := by
        refine ⟨disjoint_bot_right, disjoint_compl_right,
          disjoint_bot_left, ?_, ?_, ?_, ?_⟩
        · ext x
          simp
        · simp
        · simp
        · intro _ _ _ h
          exact h.elim
      refine hsep.vertexBisectionNum_le.trans_eq ?_
      rw [Set.ncard_compl, Set.ncard_singleton]
  · obtain ⟨A, B, C, hsep, hC⟩ := (⊤ : SimpleGraph V).exists_isBalancedVertexSeparator_ncard_eq
    have hsum := hsep.ncard_sum_eq
    have hle1 : A.ncard + B.ncard ≤ 1 := by
      by_cases hA : A = ∅
      · have h1 := hsep.2.2.2.2.2.1
        rw [hA, Set.ncard_empty] at h1 ⊢
        omega
      · obtain ⟨u, hu⟩ := Set.ne_empty_iff_nonempty.mp hA
        have hB : B = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro v hv
          have hne : u ≠ v := fun h ↦ Set.disjoint_left.mp hsep.1 hu (h ▸ hv)
          exact hsep.2.2.2.2.2.2 hu hv hne
        have h1 := hsep.2.2.2.2.1
        rw [hB, Set.ncard_empty] at h1 ⊢
        omega
    omega

end VertexBisection

end SimpleGraph

namespace Computability

/-! ### Section 1: Decision Carrier, Encoding, Language, and Non-Vacuity Witnesses -/

/-- Canonical carrier for the Vertex Bisection decision problem: a finite simple graph
`⟨n, G⟩ : SimpleGraph.FinGraph` paired with a target separator cardinality `k : ℕ`. -/
abbrev VertexBisectionInstance : Type := SimpleGraph.FinGraph × ℕ

/-- Canonical bit-and-unary encoding of `(G, k) : VertexBisectionInstance`, pairing the row-major
adjacency-matrix bit-string `SimpleGraph.encodeFinGraph G` with `unaryUnit k`. -/
noncomputable def encodeVertexBisection : VertexBisectionInstance → List (Bool ⊕ Unit) :=
  encodeProdList SimpleGraph.encodeFinGraph unaryUnit

/-- Definitional unfolding of `Computability.encodeVertexBisection`. -/
lemma encodeVertexBisection_def (I : VertexBisectionInstance) :
    encodeVertexBisection I = encodeProdList SimpleGraph.encodeFinGraph unaryUnit I := by rfl

@[simp, grind =]
lemma encodeVertexBisection_apply (G : SimpleGraph.FinGraph) (k : ℕ) :
    encodeVertexBisection (G, k) =
      (SimpleGraph.encodeFinGraph G).map Sum.inl ++ (unaryUnit k).map Sum.inr :=
  encodeProdList_apply SimpleGraph.encodeFinGraph unaryUnit G k

@[simp, grind =]
lemma length_encodeVertexBisection (I : VertexBisectionInstance) :
    (encodeVertexBisection I).length = I.1.1 * I.1.1 + I.2 := by
  simp [encodeVertexBisection_def]

/-- `encodeVertexBisection` is injective on `VertexBisectionInstance`. -/
theorem encodeVertexBisection_injective : Function.Injective encodeVertexBisection := by
  rintro ⟨G₁, k₁⟩ ⟨G₂, k₂⟩ h
  have hG : SimpleGraph.encodeFinGraph G₁ = SimpleGraph.encodeFinGraph G₂ := by
    have hflt := congrArg (List.filterMap Sum.getLeft?) h
    simpa [encodeVertexBisection_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  have hk : k₁ = k₂ := by
    have hflt := congrArg (fun l : List (Bool ⊕ Unit) ↦ (l.filterMap Sum.getRight?).length) h
    simpa [encodeVertexBisection_apply, List.filterMap_append, List.filterMap_map,
      Function.comp_def] using hflt
  exact Prod.ext (SimpleGraph.encodeFinGraph_injective hG) hk

/-- The canonical Vertex Bisection decision language: pairs `(⟨n, G⟩, k)` such that
`G.vertexBisectionNum ≤ k`. -/
def vertexBisectionLanguage : Set VertexBisectionInstance :=
  {I | I.1.2.vertexBisectionNum ≤ I.2}

/-- Definitional unfolding of `Computability.vertexBisectionLanguage`. -/
lemma vertexBisectionLanguage_def :
    vertexBisectionLanguage =
      {I : VertexBisectionInstance | I.1.2.vertexBisectionNum ≤ I.2} := by rfl

@[simp, grind =]
lemma mem_vertexBisectionLanguage_iff {I : VertexBisectionInstance} :
    I ∈ vertexBisectionLanguage ↔ I.1.2.vertexBisectionNum ≤ I.2 := Iff.rfl

/-- Existential separator characterization of `Computability.vertexBisectionLanguage`. -/
theorem mem_vertexBisectionLanguage_iff_exists {I : VertexBisectionInstance} :
    I ∈ vertexBisectionLanguage ↔
      ∃ A B C : Set (Fin I.1.1),
        I.1.2.IsBalancedVertexSeparator A B C ∧ C.ncard ≤ I.2 :=
  SimpleGraph.vertexBisectionNum_le_iff I.1.2 I.2

/-- Concrete positive Vertex Bisection witness: the edgeless $2$-vertex graph with budget `0`. -/
def yesWitnessVertexBisection : VertexBisectionInstance := (⟨2, ⊥⟩, 0)

/-- Concrete negative Vertex Bisection witness: the triangle $K_3$ with budget `1`. -/
def noWitnessVertexBisection : VertexBisectionInstance := (⟨3, ⊤⟩, 1)

/-- `yesWitnessVertexBisection` belongs to `vertexBisectionLanguage`. -/
theorem yesWitnessVertexBisection_mem : yesWitnessVertexBisection ∈ vertexBisectionLanguage := by
  simp [yesWitnessVertexBisection]

/-- `noWitnessVertexBisection` does not belong to `vertexBisectionLanguage`. -/
theorem noWitnessVertexBisection_not_mem : noWitnessVertexBisection ∉ vertexBisectionLanguage := by
  simp [noWitnessVertexBisection]

/-- Non-vacuity: `vertexBisectionLanguage` contains both yes- and no-instances. -/
theorem exists_mem_and_not_mem_vertexBisectionLanguage :
    ∃ I₁ I₂ : VertexBisectionInstance,
      I₁ ∈ vertexBisectionLanguage ∧ I₂ ∉ vertexBisectionLanguage :=
  ⟨yesWitnessVertexBisection, noWitnessVertexBisection,
    yesWitnessVertexBisection_mem, noWitnessVertexBisection_not_mem⟩

/-! ### Section 2: Local `ArrayMachine` Combinators and $\mathrm{NP}$ Membership -/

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

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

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

/-- Extracting the underlying graph `I.1 : SimpleGraph.FinGraph` from `I : VertexBisectionInstance`
is computable in polynomial time. -/
theorem computableInPolyTime_graph_vertexBisection :
    ComputableInPolyTime encodeVertexBisection SimpleGraph.encodeFinGraph Prod.fst :=
  computableInPolyTime_fst SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting the target separator size `I.2 : ℕ` (in unary) from
`I : VertexBisectionInstance` is computable in polynomial time. -/
theorem computableInPolyTime_target_vertexBisection :
    ComputableInPolyTime encodeVertexBisection unaryUnit Prod.snd :=
  computableInPolyTime_snd SimpleGraph.encodeFinGraph unaryUnit

/-- Extracting the vertex count `I.1.1 : ℕ` (in unary) from `I : VertexBisectionInstance` via
`Nat.sqrt` on the adjacency-matrix bit-length is computable in polynomial time. -/
theorem computableInPolyTime_numVertices_vertexBisection :
    ComputableInPolyTime encodeVertexBisection unaryUnit (fun I ↦ I.1.1) :=
  (computableInPolyTime_graph_vertexBisection.comp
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

private lemma encodeFinGraph_getD_linear (G : SimpleGraph.FinGraph) {p : ℕ} (hp : p < G.1 * G.1) :
    (SimpleGraph.encodeFinGraph G).getD p false =
      let _ := Classical.decRel G.2.Adj
      let hpos : 0 < G.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp
      decide (G.2.Adj ⟨p / G.1, Nat.div_lt_of_lt_mul hp⟩ ⟨p % G.1, Nat.mod_lt p hpos⟩) := by
  have hpos : 0 < G.1 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hp
  have hdiv : p / G.1 * G.1 + p % G.1 = p := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod p G.1
  have h := encodeFinGraph_getD_entry G ⟨p / G.1, Nat.div_lt_of_lt_mul hp⟩
    ⟨p % G.1, Nat.mod_lt p hpos⟩
  simpa [hdiv] using h

private lemma count_range_set_ncard (n : ℕ) (p : Fin n → Bool) (S : Set (Fin n))
    (hS : ∀ u : Fin n, p u = true ↔ u ∈ S) :
    ((List.range n).filter (fun u ↦ if h : u < n then p ⟨u, h⟩ else false)).length = S.ncard := by
  have hlen : ((List.finRange n).filter p).length =
      ((Finset.univ : Finset (Fin n)).filter (fun u ↦ p u = true)).card := by
    have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter p
    rw [← List.toFinset_card_of_nodup hnodup]
    congr 1; ext x; simp
  have hmap : List.range n = (List.finRange n).map Fin.val :=
    List.ext_getElem (by simp) fun i hi _ ↦ by simp
  rw [hmap, List.filter_map, List.length_map]
  have hflt : (List.finRange n).filter
      ((fun u ↦ if h : u < n then p ⟨u, h⟩ else false) ∘ Fin.val) =
      (List.finRange n).filter p := by
    refine List.filter_congr fun u _ ↦ ?_
    simp [u.isLt]
  rw [hflt, hlen, ← Set.ncard_coe_finset]
  congr 1
  ext u
  simp [hS u]

/-- `vertexBisectionLanguage` belongs to `InNP encodeVertexBisection`. -/
theorem vertexBisectionLanguage_inNP :
    InNP encodeVertexBisection vertexBisectionLanguage := by
  let enc := encodeProdList encodeVertexBisection (id : List Bool → List Bool)
  let encU := encodeProdList enc unaryUnit
  let encUV := encodeProdList encU unaryUnit
  have hbits0 : ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
    (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl
  have hbits : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : VertexBisectionInstance × List Bool ↦ SimpleGraph.encodeFinGraph p.1.1) :=
    (pfst.comp computableInPolyTime_graph_vertexBisection).comp hbits0
  have hn : ComputableInPolyTime enc unaryUnit
      (fun p : VertexBisectionInstance × List Bool ↦ p.1.1.1) :=
    pfst.comp computableInPolyTime_numVertices_vertexBisection
  have hk : ComputableInPolyTime enc unaryUnit
      (fun p : VertexBisectionInstance × List Bool ↦ p.1.2) :=
    pfst.comp computableInPolyTime_target_vertexBisection
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun p : VertexBisectionInstance × List Bool ↦ p.2) := psnd
  have hwlen : ComputableInPolyTime enc unaryUnit
      (fun p : VertexBisectionInstance × List Bool ↦ p.2.length) :=
    hw.comp (computableInPolyTime_length (id : List Bool → List Bool))
  have hchkLen := ple (pmul (pconst 2) hn) hwlen
  have hdisj := hn.forall_lt
    (((pgetD (pfst.comp hw) psnd).and (pgetD (pfst.comp hw) (padd (pfst.comp hn) psnd))).not)
  have hcntA : ComputableInPolyTime enc unaryUnit
      (fun p : VertexBisectionInstance × List Bool ↦
        ((List.range p.1.1.1).filter (fun u ↦ p.2.getD u false)).length) :=
    hn.count_lt (pgetD (pfst.comp hw) psnd)
  have hcntB : ComputableInPolyTime enc unaryUnit
      (fun p : VertexBisectionInstance × List Bool ↦
        ((List.range p.1.1.1).filter (fun u ↦ p.2.getD (p.1.1.1 + u) false)).length) :=
    hn.count_lt (pgetD (pfst.comp hw) (padd (pfst.comp hn) psnd))
  have hbal := (ple hcntA (padd hcntB (pconst 1))).and (ple hcntB (padd hcntA (pconst 1)))
  have hcut := ple hn (padd (padd hcntA hcntB) hk)
  have hbitsV : ComputableInPolyTime encUV (id : List Bool → List Bool)
      (fun q ↦ SimpleGraph.encodeFinGraph q.1.1.1.1) := (pfst.comp pfst).comp hbits
  have hnV : ComputableInPolyTime encUV unaryUnit (fun q ↦ q.1.1.1.1.1) :=
    (pfst.comp pfst).comp hn
  have hwV : ComputableInPolyTime encUV (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
    (pfst.comp pfst).comp hw
  have huV : ComputableInPolyTime encUV unaryUnit
      (fun q : ((VertexBisectionInstance × List Bool) × ℕ) × ℕ ↦ q.1.2) := pfst.comp psnd
  have hvV : ComputableInPolyTime encUV unaryUnit
      (fun q : ((VertexBisectionInstance × List Bool) × ℕ) × ℕ ↦ q.2) := psnd
  have hadjUV := pgetD hbitsV (padd (pmul huV hnV) hvV)
  have hpairUV := ((hadjUV.and (pgetD hwV huV)).and (pgetD hwV (padd hnV hvV))).not
  have hchkSep := hn.forall_lt ((pfst.comp hn).forall_lt hpairUV)
  refine inNP_iff.mpr ⟨Polynomial.C 2 * Polynomial.X + Polynomial.C 2, _,
    (((hchkLen.and hdisj).and (hbal.and hcut)).and hchkSep), fun I ↦ ?_⟩
  simp only [mem_vertexBisectionLanguage_iff_exists, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, length_encodeVertexBisection, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_iff, Function.comp_apply]
  constructor
  · rintro ⟨A, B, C, hsep, hCk⟩
    classical
    let wA : List Bool := (List.finRange I.1.1).map fun u ↦ decide (u ∈ A)
    let wB : List Bool := (List.finRange I.1.1).map fun u ↦ decide (u ∈ B)
    let w : List Bool := wA ++ wB
    have hwA_len : wA.length = I.1.1 := by simp [wA]
    have hw_len : w.length = 2 * I.1.1 := by simp [w, wA, wB]; omega
    have hle_enc : w.length ≤ 2 * (I.1.1 * I.1.1 + I.2) + 2 := by
      rw [hw_len]
      rcases I.1.1 with _ | _ | m <;> nlinarith
    have hw_getA : ∀ {u : ℕ} (hu : u < I.1.1),
        w.getD u false = decide ((⟨u, hu⟩ : Fin I.1.1) ∈ A) := fun hu ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hwA_len]; exact hu)]
      simp [wA, hu]
    have hw_getB : ∀ {u : ℕ} (hu : u < I.1.1),
        w.getD (I.1.1 + u) false = decide ((⟨u, hu⟩ : Fin I.1.1) ∈ B) := fun {u} hu ↦ by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hwA_len]; omega),
        hwA_len, show I.1.1 + u - I.1.1 = u by omega]
      simp [wB, hu]
    have hcntA_eq :
        ((List.range I.1.1).filter (fun idx ↦ w.getD idx false)).length = A.ncard := by
      have hflt : (List.range I.1.1).filter (fun idx ↦ w.getD idx false) =
          (List.range I.1.1).filter
            (fun idx ↦ if h : idx < I.1.1 then decide (⟨idx, h⟩ ∈ A) else false) :=
        List.filter_congr fun idx hidx ↦ by
          have hlt := List.mem_range.mp hidx
          rw [hw_getA hlt]
          simp [hlt]
      rw [hflt]
      exact count_range_set_ncard I.1.1 (fun u ↦ decide (u ∈ A)) A (fun u ↦ by simp)
    have hcntB_eq :
        ((List.range I.1.1).filter (fun idx ↦ w.getD (I.1.1 + idx) false)).length = B.ncard := by
      have hflt : (List.range I.1.1).filter (fun idx ↦ w.getD (I.1.1 + idx) false) =
          (List.range I.1.1).filter
            (fun idx ↦ if h : idx < I.1.1 then decide (⟨idx, h⟩ ∈ B) else false) :=
        List.filter_congr fun idx hidx ↦ by
          have hlt := List.mem_range.mp hidx
          rw [hw_getB hlt]
          simp [hlt]
      rw [hflt]
      exact count_range_set_ncard I.1.1 (fun u ↦ decide (u ∈ B)) B (fun u ↦ by simp)
    have hsum := hsep.ncard_sum_eq
    rw [Nat.card_fin] at hsum
    refine ⟨w, hle_enc, ⟨⟨⟨by omega, fun u hu ↦ ?_⟩,
        ⟨by rw [hcntA_eq, hcntB_eq]; exact hsep.2.2.2.2.1,
          by rw [hcntA_eq, hcntB_eq]; exact hsep.2.2.2.2.2.1⟩,
        by rw [hcntA_eq, hcntB_eq]; omega⟩, fun u hu v hv ↦ ?_⟩⟩
    · rw [hw_getA hu, hw_getB hu]
      by_cases huA : (⟨u, hu⟩ : Fin I.1.1) ∈ A
      · right; simp [Set.disjoint_left.mp hsep.1 huA]
      · left; simp [huA]
    · by_cases hadj : (SimpleGraph.encodeFinGraph I.1).getD (u * I.1.1 + v) false = true
      · rw [encodeFinGraph_getD_entry I.1 ⟨u, hu⟩ ⟨v, hv⟩] at hadj
        let _ := Classical.decRel I.1.2.Adj
        have hadjG : I.1.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := of_decide_eq_true hadj
        by_cases huA : (⟨u, hu⟩ : Fin I.1.1) ∈ A
        · right
          rw [hw_getB hv]
          have hvB : (⟨v, hv⟩ : Fin I.1.1) ∉ B := fun hvB ↦ hsep.2.2.2.2.2.2 huA hvB hadjG
          simp [hvB]
        · left; right; rw [hw_getA hu]; simp [huA]
      · left; left; exact Bool.eq_false_iff.mpr hadj
  · rintro ⟨w, _, ⟨⟨⟨_, hdisj⟩, ⟨hbal1, hbal2⟩, hcut⟩, hadj⟩⟩
    classical
    let A : Set (Fin I.1.1) := {u | w.getD u.val false = true}
    let B : Set (Fin I.1.1) := {u | w.getD (I.1.1 + u.val) false = true}
    let C : Set (Fin I.1.1) := (A ∪ B)ᶜ
    have hAB : Disjoint A B := by
      rw [Set.disjoint_left]
      intro u huA huB
      rcases hdisj u.val u.isLt with h | h
      · exact Bool.noConfusion (h.symm.trans huA)
      · exact Bool.noConfusion (h.symm.trans huB)
    have hcntA_eq :
        ((List.range I.1.1).filter (fun idx ↦ w.getD idx false)).length = A.ncard := by
      have hflt : (List.range I.1.1).filter (fun idx ↦ w.getD idx false) =
          (List.range I.1.1).filter
            (fun idx ↦ if h : idx < I.1.1 then w.getD
                (⟨idx, h⟩ : Fin I.1.1).val false else false) :=
        List.filter_congr fun idx hidx ↦ by simp [List.mem_range.mp hidx]
      rw [hflt]
      exact count_range_set_ncard I.1.1 (fun u ↦ w.getD u.val false) A (fun _ ↦ Iff.rfl)
    have hcntB_eq :
        ((List.range I.1.1).filter (fun idx ↦ w.getD (I.1.1 + idx) false)).length = B.ncard := by
      have hflt : (List.range I.1.1).filter (fun idx ↦ w.getD (I.1.1 + idx) false) =
          (List.range I.1.1).filter
            (fun idx ↦ if h : idx < I.1.1 then w.getD (I.1.1 + (⟨idx, h⟩ : Fin I.1.1).val) false
              else false) :=
        List.filter_congr fun idx hidx ↦ by simp [List.mem_range.mp hidx]
      rw [hflt]
      exact count_range_set_ncard I.1.1 (fun u ↦ w.getD (I.1.1 + u.val) false) B
        (fun _ ↦ Iff.rfl)
    rw [hcntA_eq, hcntB_eq] at hbal1 hbal2 hcut
    have hsep : I.1.2.IsBalancedVertexSeparator A B C := by
      refine ⟨hAB, disjoint_compl_right.mono_left Set.subset_union_left,
        disjoint_compl_right.mono_left Set.subset_union_right, ?_, hbal1, hbal2, ?_⟩
      · exact Set.union_compl_self (A ∪ B)
      · intro u hu v hv hadjG
        have hbit : (SimpleGraph.encodeFinGraph I.1).getD (u.val * I.1.1 + v.val) false = true := by
          rw [encodeFinGraph_getD_entry I.1 u v]
          let _ := Classical.decRel I.1.2.Adj
          exact decide_eq_true hadjG
        rcases hadj u.val u.isLt v.val v.isLt with (h | h) | h
        · exact Bool.noConfusion (h.symm.trans hbit)
        · exact Bool.noConfusion (h.symm.trans hu)
        · exact Bool.noConfusion (h.symm.trans hv)
    have hsum := hsep.ncard_sum_eq
    rw [Nat.card_fin] at hsum
    exact ⟨A, B, C, hsep, by omega⟩

end Computability
