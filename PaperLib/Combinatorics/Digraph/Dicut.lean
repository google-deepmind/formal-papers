module

public import PaperLib.Combinatorics.Digraph.Components

/-!
# Directed Cuts, Dijoins, Packing Duality, and Condensation Invariance

This module develops the theory of directed cuts (dicuts), dijoins, and fractional-capacity-one /
integer-weighted dijoin packings on finite and arbitrary directed graphs (`Digraph V`, permitting
self-loops unless excluded), alongside the Edmonds–Giles and Woodall conjectures as canonical
Layer 3 `Prop` predicates, building on `PaperLib.Combinatorics.Digraph.Components`:

1. **Directed cut operators, dicuts, and dijoins (`outArcSet`, `inArcSet`, `cutArcSet`,
   `IsDicutOf`, `IsDicut`, `IsDijoin`, `IsDijoinPacking`)**:
   the outgoing arc set $\delta^+(U) = \{(u, v) \in A(D) \mid u \in U,\; v \notin U\}$, incoming
   arc set $\delta^-(U) = \delta^+(U^{\mathrm{c}})$, and undirected boundary $\delta(U)$, with
   complete membership, monotonicity, complement, empty/univ, and converse `@[simp]` APIs; the
   dicut predicates `D.IsDicutOf U` ($U \neq \emptyset$, $U \neq V$, $\delta^-(U) = \emptyset$) and
   `D.IsDicut F` ($F = \delta^+(U)$ for such $U$); uncrossing of dicut shores under intersection
   and union (`IsDicutOf.inter`, `IsDicutOf.union`); vertex-set dijoins `D.IsDijoin J` intersecting
   every dicut; and indexed/compact (`(𝒥, λ)` multiplicity) dijoin packings `D.IsDijoinPacking`
   and `D.IsCompactDijoinPacking`.
2. **Minimum dicut weight, weak duality, and canonical open conjectures**:
   `D.dicutWeight w U`, the `ℕ∞`-valued minimum dicut weight `D.minDicutWeight w := ⨅ (U : Set V)
   (_ : D.IsDicutOf U), (D.dicutWeight w U : ℕ∞)` (which equals `⊤` on empty, singleton, or
   strongly connected digraphs so vacuity is prevented), `Digraph.HasEdmondsGilesProperty`, weak
   duality `IsDijoinPacking.le_minDicutWeight`, acyclicity cut-existence
   `IsAcyclic.exists_isDicutOf_of_adj`, and the canonical conjectures
   `Digraph.EdmondsGilesConjecture` (refuted in general by Schrijver's 1980 counterexample) and
   `Digraph.WoodallConjecture` (open).
3. **SCC condensation invariance (`condensationPreimage`, `condensationImage`,
   `isDicutOf_condensation_iff`, `condensation_hasEdmondsGilesProperty_iff`)**:
   proof that dicuts of `D` biject with dicuts of its condensation `D.condensation`, that every
   arc lying inside a single strongly connected component avoids all dicuts, and that transporting
   a weight function `w` to `w.condensation` preserves `minDicutWeight` and
   `HasEdmondsGilesProperty`.
4. **Concrete non-vacuity and separation witnesses**:
   empty/singleton boundary instances, and a `Fin 3` weighted acyclic digraph realizing a minimal
   dicut of weight `2` alongside a packing of `2` dijoins.

## Main declarations

- `Digraph.outArcSet`, `Digraph.inArcSet`, `Digraph.cutArcSet`, `Digraph.IsDicutOf`,
  `Digraph.IsDicut`, `Digraph.IsDijoin`, `Digraph.IsDijoinPacking`,
  `Digraph.IsCompactDijoinPacking`
- `Digraph.dicutWeight`, `Digraph.minDicutWeight`, `Digraph.HasEdmondsGilesProperty`,
  `Digraph.EdmondsGilesConjecture`, `Digraph.WoodallConjecture`
- `Digraph.IsDijoinPacking.le_minDicutWeight`, `Digraph.IsDicutOf.inter`,
  `Digraph.IsDicutOf.union`, `Digraph.IsAcyclic.exists_isDicutOf_of_adj`
- `Digraph.IsDicutOf.condensationPreimage`, `Digraph.isDicutOf_condensation_iff`,
  `Digraph.condensation_minDicutWeight_eq`, `Digraph.condensation_hasEdmondsGilesProperty_iff`
- `Digraph.finThreeDicutWitness`

## References

* Gérard Cornuéjols, Siyue Liu, R. Ravi, *A Min-Max Relation on Dicuts and Dijoins in Weighted
  Chordal Digraphs*, arXiv:2501.10918 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Directed Cut Sets, Dicuts, Dijoins, and Packings -/

section BasicDefs

variable {V : Type*}

/-- The set of directed arcs of `D` leaving a vertex subset `U : Set V`:
`{(u, v) | D.Adj u v ∧ u ∈ U ∧ v ∉ U}`. -/
def outArcSet (D : Digraph V) (U : Set V) : Set (V × V) :=
  {e | D.Adj e.1 e.2 ∧ e.1 ∈ U ∧ e.2 ∉ U}

/-- Definitional unfolding of `Digraph.outArcSet`. -/
lemma outArcSet_def (D : Digraph V) (U : Set V) :
    D.outArcSet U = {e | D.Adj e.1 e.2 ∧ e.1 ∈ U ∧ e.2 ∉ U} := rfl

/-- Membership characterization of `Digraph.outArcSet`. -/
@[simp, grind =] theorem mem_outArcSet_iff {D : Digraph V} {U : Set V} {e : V × V} :
    e ∈ D.outArcSet U ↔ D.Adj e.1 e.2 ∧ e.1 ∈ U ∧ e.2 ∉ U := .rfl

/-- The set of directed arcs of `D` entering a vertex subset `U : Set V`:
`{(u, v) | D.Adj u v ∧ u ∉ U ∧ v ∈ U}`. -/
def inArcSet (D : Digraph V) (U : Set V) : Set (V × V) :=
  {e | D.Adj e.1 e.2 ∧ e.1 ∉ U ∧ e.2 ∈ U}

/-- Definitional unfolding of `Digraph.inArcSet`. -/
lemma inArcSet_def (D : Digraph V) (U : Set V) :
    D.inArcSet U = {e | D.Adj e.1 e.2 ∧ e.1 ∉ U ∧ e.2 ∈ U} := rfl

/-- Membership characterization of `Digraph.inArcSet`. -/
@[simp, grind =] theorem mem_inArcSet_iff {D : Digraph V} {U : Set V} {e : V × V} :
    e ∈ D.inArcSet U ↔ D.Adj e.1 e.2 ∧ e.1 ∉ U ∧ e.2 ∈ U := .rfl

/-- The set of all directed arcs of `D` crossing between `U` and `Uᶜ`. -/
def cutArcSet (D : Digraph V) (U : Set V) : Set (V × V) :=
  D.outArcSet U ∪ D.inArcSet U

/-- Definitional unfolding of `Digraph.cutArcSet`. -/
lemma cutArcSet_def (D : Digraph V) (U : Set V) :
    D.cutArcSet U = D.outArcSet U ∪ D.inArcSet U := rfl

/-- Membership characterization of `Digraph.cutArcSet`. -/
@[simp, grind =] theorem mem_cutArcSet_iff {D : Digraph V} {U : Set V} {e : V × V} :
    e ∈ D.cutArcSet U ↔ D.Adj e.1 e.2 ∧ ((e.1 ∈ U ∧ e.2 ∉ U) ∨ (e.1 ∉ U ∧ e.2 ∈ U)) := by
  simp only [cutArcSet_def, Set.mem_union, mem_outArcSet_iff, mem_inArcSet_iff]
  tauto

@[simp] theorem outArcSet_compl (D : Digraph V) (U : Set V) :
    D.outArcSet Uᶜ = D.inArcSet U := by
  ext e; simp [and_comm]

@[simp] theorem inArcSet_compl (D : Digraph V) (U : Set V) :
    D.inArcSet Uᶜ = D.outArcSet U := by
  ext e; simp [and_comm]

@[simp] theorem cutArcSet_compl (D : Digraph V) (U : Set V) :
    D.cutArcSet Uᶜ = D.cutArcSet U := by
  simp [cutArcSet_def, Set.union_comm]

@[simp] theorem outArcSet_empty (D : Digraph V) : D.outArcSet ∅ = ∅ := by
  ext e; simp

@[simp] theorem inArcSet_empty (D : Digraph V) : D.inArcSet ∅ = ∅ := by
  ext e; simp

@[simp] theorem cutArcSet_empty (D : Digraph V) : D.cutArcSet ∅ = ∅ := by
  simp [cutArcSet_def]

@[simp] theorem outArcSet_univ (D : Digraph V) : D.outArcSet Set.univ = ∅ := by
  ext e; simp

@[simp] theorem inArcSet_univ (D : Digraph V) : D.inArcSet Set.univ = ∅ := by
  ext e; simp

@[simp] theorem cutArcSet_univ (D : Digraph V) : D.cutArcSet Set.univ = ∅ := by
  simp [cutArcSet_def]

@[simp] theorem outArcSet_bot (U : Set V) : (⊥ : Digraph V).outArcSet U = ∅ := by
  ext e; simp

@[simp] theorem inArcSet_bot (U : Set V) : (⊥ : Digraph V).inArcSet U = ∅ := by
  ext e; simp

theorem outArcSet_subset_arcSet (D : Digraph V) (U : Set V) :
    D.outArcSet U ⊆ D.arcSet := fun _ h ↦ h.1

theorem inArcSet_subset_arcSet (D : Digraph V) (U : Set V) :
    D.inArcSet U ⊆ D.arcSet := fun _ h ↦ h.1

theorem cutArcSet_subset_arcSet (D : Digraph V) (U : Set V) :
    D.cutArcSet U ⊆ D.arcSet := fun _ h ↦ h.elim (fun h ↦ h.1) fun h ↦ h.1

theorem outArcSet_mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (U : Set V) :
    D₁.outArcSet U ⊆ D₂.outArcSet U := fun _ h ↦ ⟨hle h.1, h.2⟩

theorem inArcSet_mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (U : Set V) :
    D₁.inArcSet U ⊆ D₂.inArcSet U := fun _ h ↦ ⟨hle h.1, h.2⟩

@[simp] theorem outArcSet_reverse (D : Digraph V) (U : Set V) :
    D.reverse.outArcSet U = Prod.swap ⁻¹' D.inArcSet U := by
  ext e; simp [and_comm]

@[simp] theorem inArcSet_reverse (D : Digraph V) (U : Set V) :
    D.reverse.inArcSet U = Prod.swap ⁻¹' D.outArcSet U := by
  ext e; simp [and_comm]

/-- On an isolated vertex `v`, `D.cutArcSet {v} = D.outArcSet {v}` iff no arc enters `v`. -/
theorem cutArcSet_singleton_eq_outArcSet_iff {D : Digraph V} {v : V} :
    D.cutArcSet {v} = D.outArcSet {v} ↔ D.inArcSet {v} = ∅ := by
  constructor
  · intro h
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    intro he
    have hmem : e ∈ D.outArcSet {v} := h ▸ Or.inr he
    exact he.2.1 hmem.2.1
  · intro h
    simp [cutArcSet_def, h]

/-- A proper nonempty vertex subset `U` defines a *directed cut shore* (`D.IsDicutOf U`) if no
arc of `D` enters `U` (`D.inArcSet U = ∅`). -/
def IsDicutOf (D : Digraph V) (U : Set V) : Prop :=
  U.Nonempty ∧ U ≠ Set.univ ∧ D.inArcSet U = ∅

/-- Definitional unfolding of `Digraph.IsDicutOf`. -/
lemma isDicutOf_def (D : Digraph V) (U : Set V) :
    D.IsDicutOf U = (U.Nonempty ∧ U ≠ Set.univ ∧ D.inArcSet U = ∅) := rfl

/-- Characterization of `Digraph.IsDicutOf`. -/
@[simp, grind =] theorem isDicutOf_iff {D : Digraph V} {U : Set V} :
    D.IsDicutOf U ↔ U.Nonempty ∧ U ≠ Set.univ ∧ D.inArcSet U = ∅ := .rfl

/-- Elementwise characterization of `Digraph.IsDicutOf`. -/
theorem isDicutOf_iff_forall_not_adj {D : Digraph V} {U : Set V} :
    D.IsDicutOf U ↔
      (∃ u, u ∈ U) ∧ (∃ v, v ∉ U) ∧ ∀ ⦃u v : V⦄, u ∉ U → v ∈ U → ¬ D.Adj u v := by
  rw [isDicutOf_iff]
  refine and_congr .rfl (and_congr
    ⟨fun h ↦ not_forall.mp fun hall ↦ h (Set.eq_univ_of_forall hall),
     fun ⟨v, hv⟩ heq ↦ hv (heq ▸ trivial)⟩
    ⟨fun h u v hu hv hadj ↦ ?_, fun h ↦ ?_⟩)
  · have : (u, v) ∈ D.inArcSet U := ⟨hadj, hu, hv⟩
    rw [h] at this
    exact this
  · ext ⟨u, v⟩
    simp only [mem_inArcSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hadj hu hv ↦ h hu hv hadj

/-- Every dicut shore `U` satisfies `D.cutArcSet U = D.outArcSet U`. -/
theorem IsDicutOf.cutArcSet_eq_outArcSet {D : Digraph V} {U : Set V} (hU : D.IsDicutOf U) :
    D.cutArcSet U = D.outArcSet U := by
  simp [cutArcSet_def, hU.2.2]

/-- No vertex outside a dicut shore `U` has an arc into `U`. -/
theorem IsDicutOf.not_adj_of_notMem_mem {D : Digraph V} {U : Set V} (hU : D.IsDicutOf U)
    {u v : V} (hu : u ∉ U) (hv : v ∈ U) : ¬ D.Adj u v :=
  (isDicutOf_iff_forall_not_adj.mp hU).2.2 hu hv

/-- A dicut shore `U` is closed under backward reachability in `D`. -/
theorem IsDicutOf.mem_of_reflTransGen {D : Digraph V} {U : Set V} (hU : D.IsDicutOf U)
    {u v : V} (hv : v ∈ U) (huv : ReflTransGen D.Adj u v) : u ∈ U := by
  induction huv with
  | refl => exact hv
  | @tail y z _ hyz ih =>
    refine ih ?_
    by_contra hy
    exact hU.not_adj_of_notMem_mem hy hv hyz

/-- No arc can enter `U` from outside when `U` is a dicut shore of `D`. -/
theorem IsDicutOf.anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {U : Set V} (hU : D₂.IsDicutOf U) :
    D₁.IsDicutOf U :=
  ⟨hU.1, hU.2.1, Set.eq_empty_of_subset_empty (hU.2.2 ▸ inArcSet_mono hle U)⟩

/-- Arc reversal sends dicut shores of `D` to complements of dicut shores. -/
theorem isDicutOf_reverse_compl_iff {D : Digraph V} {U : Set V} :
    D.reverse.IsDicutOf Uᶜ ↔ D.IsDicutOf U := by
  rw [isDicutOf_iff_forall_not_adj, isDicutOf_iff_forall_not_adj]
  simp only [Set.mem_compl_iff, not_not, reverse_adj]
  tauto

/-- Uncrossing of dicut shores under intersection (when `U₁ ∩ U₂` is nonempty). -/
theorem IsDicutOf.inter {D : Digraph V} {U₁ U₂ : Set V} (h₁ : D.IsDicutOf U₁)
    (h₂ : D.IsDicutOf U₂) (hne : (U₁ ∩ U₂).Nonempty) : D.IsDicutOf (U₁ ∩ U₂) := by
  rw [isDicutOf_iff_forall_not_adj]
  obtain ⟨v, hv⟩ := (isDicutOf_iff_forall_not_adj.mp h₁).2.1
  refine ⟨hne, ⟨v, fun h ↦ hv h.1⟩, fun u v hu hv hadj ↦ ?_⟩
  by_cases hu₁ : u ∈ U₁
  · exact h₂.not_adj_of_notMem_mem (fun hu₂ ↦ hu ⟨hu₁, hu₂⟩) hv.2 hadj
  · exact h₁.not_adj_of_notMem_mem hu₁ hv.1 hadj

/-- Uncrossing of dicut shores under union (when `U₁ ∪ U₂ ≠ Set.univ`). -/
theorem IsDicutOf.union {D : Digraph V} {U₁ U₂ : Set V} (h₁ : D.IsDicutOf U₁)
    (h₂ : D.IsDicutOf U₂) (hnu : U₁ ∪ U₂ ≠ Set.univ) : D.IsDicutOf (U₁ ∪ U₂) := by
  rw [isDicutOf_iff_forall_not_adj]
  obtain ⟨u, hu⟩ := h₁.1
  obtain ⟨v, hv⟩ := not_forall.mp fun hall ↦ hnu (Set.eq_univ_of_forall hall)
  refine ⟨⟨u, .inl hu⟩, ⟨v, hv⟩, fun x y hx hy hadj ↦ ?_⟩
  rcases hy with hy₁ | hy₂
  · exact h₁.not_adj_of_notMem_mem (fun hx₁ ↦ hx (.inl hx₁)) hy₁ hadj
  · exact h₂.not_adj_of_notMem_mem (fun hx₂ ↦ hx (.inr hx₂)) hy₂ hadj

/-- Outgoing arcs from an intersection or union of two dicut shores lie in the union of their
outgoing arc sets. -/
theorem outArcSet_inter_union_outArcSet_union_subset (D : Digraph V) (U₁ U₂ : Set V) :
    D.outArcSet (U₁ ∩ U₂) ⊆ D.outArcSet U₁ ∪ D.outArcSet U₂ ∧
      D.outArcSet (U₁ ∪ U₂) ⊆ D.outArcSet U₁ ∪ D.outArcSet U₂ := by
  constructor
  · rintro ⟨u, v⟩ ⟨hadj, ⟨hu₁, hu₂⟩, hv⟩
    by_cases hv₁ : v ∈ U₁
    · exact .inr ⟨hadj, hu₂, fun hv₂ ↦ hv ⟨hv₁, hv₂⟩⟩
    · exact .inl ⟨hadj, hu₁, hv₁⟩
  · rintro ⟨u, v⟩ ⟨hadj, hu, hv⟩
    rcases hu with hu₁ | hu₂
    · exact .inl ⟨hadj, hu₁, fun hv₁ ↦ hv (.inl hv₁)⟩
    · exact .inr ⟨hadj, hu₂, fun hv₂ ↦ hv (.inr hv₂)⟩

/-- A strongly connected digraph has no dicut shores. -/
theorem IsStronglyConnected.not_isDicutOf {D : Digraph V} (h : D.IsStronglyConnected)
    (U : Set V) : ¬ D.IsDicutOf U := by
  intro hU
  obtain ⟨u, hu⟩ := (isDicutOf_iff_forall_not_adj.mp hU).1
  obtain ⟨v, hv⟩ := (isDicutOf_iff_forall_not_adj.mp hU).2.1
  exact hv (hU.mem_of_reflTransGen hu (h v u))

/-- Every digraph on a subsingleton vertex type has no dicut shores. -/
theorem not_isDicutOf_of_subsingleton [Subsingleton V] (D : Digraph V) (U : Set V) :
    ¬ D.IsDicutOf U :=
  (isStronglyConnected_of_subsingleton D).not_isDicutOf U

/-- A set of arcs `F : Set (V × V)` is a *dicut* of `D` if `F = D.outArcSet U` for some dicut
shore `U` (`D.IsDicutOf U`). -/
def IsDicut (D : Digraph V) (F : Set (V × V)) : Prop :=
  ∃ U : Set V, D.IsDicutOf U ∧ F = D.outArcSet U

/-- Definitional unfolding of `Digraph.IsDicut`. -/
lemma isDicut_def (D : Digraph V) (F : Set (V × V)) :
    D.IsDicut F = ∃ U : Set V, D.IsDicutOf U ∧ F = D.outArcSet U := rfl

/-- Characterization of `Digraph.IsDicut`. -/
@[simp, grind =] theorem isDicut_iff {D : Digraph V} {F : Set (V × V)} :
    D.IsDicut F ↔ ∃ U : Set V, D.IsDicutOf U ∧ F = D.outArcSet U := .rfl

/-- Every dicut of `D` is a subset of `D.arcSet`. -/
theorem IsDicut.subset_arcSet {D : Digraph V} {F : Set (V × V)} (hF : D.IsDicut F) :
    F ⊆ D.arcSet := by
  obtain ⟨U, -, rfl⟩ := hF
  exact D.outArcSet_subset_arcSet U

/-- A dicut shore `U` gives a dicut `D.outArcSet U`. -/
theorem IsDicutOf.isDicut_outArcSet {D : Digraph V} {U : Set V} (hU : D.IsDicutOf U) :
    D.IsDicut (D.outArcSet U) := ⟨U, hU, rfl⟩

/-- A set of arcs `J : Set (V × V)` is a *dijoin* of `D` (`D.IsDijoin J`) if `J ⊆ D.arcSet` and
`J` intersects every dicut `D.outArcSet U` of `D`. -/
def IsDijoin (D : Digraph V) (J : Set (V × V)) : Prop :=
  J ⊆ D.arcSet ∧ ∀ ⦃U : Set V⦄, D.IsDicutOf U → (J ∩ D.outArcSet U).Nonempty

/-- Definitional unfolding of `Digraph.IsDijoin`. -/
lemma isDijoin_def (D : Digraph V) (J : Set (V × V)) :
    D.IsDijoin J =
      (J ⊆ D.arcSet ∧ ∀ ⦃U : Set V⦄, D.IsDicutOf U → (J ∩ D.outArcSet U).Nonempty) := rfl

/-- Characterization of `Digraph.IsDijoin`. -/
@[simp, grind =] theorem isDijoin_iff {D : Digraph V} {J : Set (V × V)} :
    D.IsDijoin J ↔
      J ⊆ D.arcSet ∧ ∀ ⦃U : Set V⦄, D.IsDicutOf U → (J ∩ D.outArcSet U).Nonempty := .rfl

/-- `D.IsDijoin J` equivalently asks that `J ⊆ D.arcSet` meets every `F` with `D.IsDicut F`. -/
theorem isDijoin_iff_forall_isDicut {D : Digraph V} {J : Set (V × V)} :
    D.IsDijoin J ↔ J ⊆ D.arcSet ∧ ∀ ⦃F : Set (V × V)⦄, D.IsDicut F → (J ∩ F).Nonempty := by
  refine and_congr_right fun _ ↦ ⟨?_, fun h U hU ↦ h ⟨U, hU, rfl⟩⟩
  rintro h F ⟨U, hU, rfl⟩
  exact h hU

/-- Any superset of a dijoin inside `D.arcSet` is also a dijoin. -/
theorem IsDijoin.mono {D : Digraph V} {J₁ J₂ : Set (V × V)} (hJ₁ : D.IsDijoin J₁)
    (hsub : J₁ ⊆ J₂) (harc : J₂ ⊆ D.arcSet) : D.IsDijoin J₂ :=
  ⟨harc, fun _ hU ↦ (hJ₁.2 hU).mono (Set.inter_subset_inter_left _ hsub)⟩

/-- On a strongly connected digraph (in particular on any subsingleton vertex type), even `∅` is a
dijoin. -/
theorem IsStronglyConnected.isDijoin_empty {D : Digraph V} (h : D.IsStronglyConnected) :
    D.IsDijoin ∅ :=
  ⟨Set.empty_subset _, fun U hU ↦ (h.not_isDicutOf U hU).elim⟩

/-- The full arc set `D.arcSet` is a dijoin iff every dicut of `D` is nonempty. -/
theorem isDijoin_arcSet_iff {D : Digraph V} :
    D.IsDijoin D.arcSet ↔ ∀ ⦃U : Set V⦄, D.IsDicutOf U → (D.outArcSet U).Nonempty := by
  simp [isDijoin_iff, Set.inter_eq_right.mpr (D.outArcSet_subset_arcSet _)]

/-- On a finite vertex type, a family of `k` dijoins `J : Fin k → Set (V × V)` is a *packing of
`k` dijoins* under weight `w : V × V → ℕ` if every arc `e ∈ D.arcSet` lies in at most `w e` of
the dijoins. -/
def IsDijoinPacking (D : Digraph V) (w : V × V → ℕ) (k : ℕ)
    (J : Fin k → Set (V × V)) : Prop :=
  (∀ i : Fin k, D.IsDijoin (J i)) ∧
    ∀ e ∈ D.arcSet, {i : Fin k | e ∈ J i}.ncard ≤ w e

/-- Definitional unfolding of `Digraph.IsDijoinPacking`. -/
lemma isDijoinPacking_def (D : Digraph V) (w : V × V → ℕ) (k : ℕ)
    (J : Fin k → Set (V × V)) :
    D.IsDijoinPacking w k J =
      ((∀ i : Fin k, D.IsDijoin (J i)) ∧
        ∀ e ∈ D.arcSet, {i : Fin k | e ∈ J i}.ncard ≤ w e) := rfl

/-- Characterization of `Digraph.IsDijoinPacking`. -/
@[simp, grind =] theorem isDijoinPacking_iff {D : Digraph V} {w : V × V → ℕ} {k : ℕ}
    {J : Fin k → Set (V × V)} :
    D.IsDijoinPacking w k J ↔
      (∀ i : Fin k, D.IsDijoin (J i)) ∧
        ∀ e ∈ D.arcSet, {i : Fin k | e ∈ J i}.ncard ≤ w e := .rfl

/-- A compact weighted dijoin packing `(𝒥, λ)` of total multiplicity `k`: a finite family `𝒥` of
distinct dijoins together with a multiplicity `lam : Set (V × V) → ℕ` summing to `k` on `𝒥` and
covering every arc `e` at most `w e` times. -/
def IsCompactDijoinPacking (D : Digraph V) (w : V × V → ℕ) (k : ℕ)
    (𝒥 : Finset (Set (V × V))) (lam : Set (V × V) → ℕ) : Prop :=
  (∀ J ∈ 𝒥, D.IsDijoin J) ∧
    (∑ J ∈ 𝒥, lam J = k) ∧
    ∀ e ∈ D.arcSet, (∑ J ∈ 𝒥, Set.indicator J (fun _ ↦ lam J) e) ≤ w e

/-- Definitional unfolding of `Digraph.IsCompactDijoinPacking`. -/
lemma isCompactDijoinPacking_def (D : Digraph V) (w : V × V → ℕ) (k : ℕ)
    (𝒥 : Finset (Set (V × V))) (lam : Set (V × V) → ℕ) :
    D.IsCompactDijoinPacking w k 𝒥 lam =
      ((∀ J ∈ 𝒥, D.IsDijoin J) ∧ (∑ J ∈ 𝒥, lam J = k) ∧
        ∀ e ∈ D.arcSet, (∑ J ∈ 𝒥, Set.indicator J (fun _ ↦ lam J) e) ≤ w e) := rfl

/-- Characterization of `Digraph.IsCompactDijoinPacking`. -/
@[simp, grind =] theorem isCompactDijoinPacking_iff {D : Digraph V} {w : V × V → ℕ} {k : ℕ}
    {𝒥 : Finset (Set (V × V))} {lam : Set (V × V) → ℕ} :
    D.IsCompactDijoinPacking w k 𝒥 lam ↔
      (∀ J ∈ 𝒥, D.IsDijoin J) ∧ (∑ J ∈ 𝒥, lam J = k) ∧
        ∀ e ∈ D.arcSet, (∑ J ∈ 𝒥, Set.indicator J (fun _ ↦ lam J) e) ≤ w e := .rfl

/-- Expanding a compact multiplicity packing `(𝒥, lam)` of total weight `k` into an indexed
packing `Fin k → Set (V × V)`. -/
theorem IsCompactDijoinPacking.exists_isDijoinPacking {D : Digraph V} {w : V × V → ℕ} {k : ℕ}
    {𝒥 : Finset (Set (V × V))} {lam : Set (V × V) → ℕ}
    (h : D.IsCompactDijoinPacking w k 𝒥 lam) :
    ∃ J : Fin k → Set (V × V), D.IsDijoinPacking w k J := by
  classical
  let slots := 𝒥.sigma fun S ↦ Finset.univ (α := Fin (lam S))
  have hcard : Fintype.card slots = k := by
    rw [Fintype.card_coe, Finset.card_sigma]
    simpa [Fintype.card_fin] using h.2.1
  let eEquiv : Fin k ≃ slots := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ (eEquiv i).val.1,
    fun i ↦ h.1 _ (Finset.mem_sigma.mp (eEquiv i).property).1, fun a ha ↦ ?_⟩
  let S : Finset (Fin k) := Finset.univ.filter (fun i ↦ a ∈ (eEquiv i).val.1)
  have hcoe : (S : Set (Fin k)) = {i : Fin k | a ∈ (eEquiv i).val.1} := by
    ext i; simp [S]
  rw [← hcoe, Set.ncard_coe_finset]
  have hbij : S.card = #{p ∈ slots | a ∈ p.1} := by
    refine Finset.card_bij (fun i _ ↦ (eEquiv i).val) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(eEquiv i).property, (Finset.mem_filter.mp hi).2⟩
    · intro i₁ _ i₂ _ heq
      exact eEquiv.injective (Subtype.ext heq)
    · intro p hp
      obtain ⟨hp_slots, hp_a⟩ := Finset.mem_filter.mp hp
      refine ⟨eEquiv.symm ⟨p, hp_slots⟩, ?_, ?_⟩
      · simp [S, Finset.mem_filter, hp_a]
      · simp
  rw [hbij]
  have hsum_eq : #{p ∈ slots | a ∈ p.1} = ∑ J ∈ 𝒥, Set.indicator J (fun _ ↦ lam J) a := by
    rw [show {p ∈ slots | a ∈ p.1} =
        (𝒥.filter (a ∈ ·)).sigma (fun _ ↦ Finset.univ) by
      ext ⟨J, j⟩
      simp [slots, and_comm]]
    rw [Finset.card_sigma, Finset.sum_filter]
    simp [Set.indicator_apply]
  rw [hsum_eq]
  exact h.2.2 a ha

/-- Compressing an indexed packing `J : Fin k → Set (V × V)` into a compact `(𝒥, lam)` packing. -/
theorem IsDijoinPacking.exists_isCompactDijoinPacking {D : Digraph V} {w : V × V → ℕ} {k : ℕ}
    {J : Fin k → Set (V × V)} (h : D.IsDijoinPacking w k J) :
    ∃ (𝒥 : Finset (Set (V × V))) (lam : Set (V × V) → ℕ),
      D.IsCompactDijoinPacking w k 𝒥 lam ∧ 𝒥.card ≤ k := by
  classical
  let 𝒥 : Finset (Set (V × V)) := Finset.univ.image J
  let lam : Set (V × V) → ℕ := fun S ↦ #{i : Fin k | J i = S}
  refine ⟨𝒥, lam, ⟨fun S hS ↦ ?_, ?_, fun e he ↦ ?_⟩, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hS
    exact h.1 i
  · calc
      ∑ S ∈ 𝒥, lam S
          = ∑ S ∈ Finset.univ.image J, #{i : Fin k | J i = S} := rfl
      _ = (Finset.univ : Finset (Fin k)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := J) (t := 𝒥)]
        intro i _; exact Finset.mem_image_of_mem J (Finset.mem_univ i)
      _ = k := Fintype.card_fin k
  · have hsum : (∑ S ∈ 𝒥, Set.indicator S (fun _ ↦ lam S) e) = #{i : Fin k | e ∈ J i} := by
      simp only [Set.indicator_apply]
      rw [← Finset.sum_filter]
      have hmaps : Set.MapsTo J ({i : Fin k | e ∈ J i} : Finset (Fin k))
          (𝒥.filter (e ∈ ·)) := by
        intro i hi
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem J (Finset.mem_univ i), hi⟩
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have heS : e ∈ S := (Finset.mem_filter.mp hS).2
      refine congrArg Finset.card ?_
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h ▸ heS, h⟩, fun h ↦ h.2⟩
    rw [hsum]
    let S : Finset (Fin k) := Finset.univ.filter (fun i ↦ e ∈ J i)
    have hcard : ({i : Fin k | e ∈ J i} : Set (Fin k)).ncard = S.card := by
      convert Set.ncard_coe_finset S using 1; simp [S]
    rw [← hcard]
    exact h.2 e he
  · simpa [𝒥] using Finset.card_image_le (f := J) (s := (Finset.univ : Finset (Fin k)))

/-- Converting an isomorphism preserves dicut shores, dicuts, dijoins, and packings. -/
theorem Iso.isDicutOf_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {U : Set V} : E.IsDicutOf (φ '' U) ↔ D.IsDicutOf U := by
  rw [isDicutOf_iff_forall_not_adj, isDicutOf_iff_forall_not_adj]
  refine ⟨fun ⟨⟨y, hy⟩, ⟨z, hz⟩, h⟩ ↦ ?_, fun ⟨⟨x, hx⟩, ⟨w, hw⟩, h⟩ ↦ ?_⟩
  · obtain ⟨x, hxU, rfl⟩ := hy
    obtain ⟨w, rfl⟩ := φ.surjective z
    refine ⟨⟨x, hxU⟩, ⟨w, fun hwU ↦ hz ⟨w, hwU, rfl⟩⟩, fun u v hu hv hadj ↦ ?_⟩
    exact h (fun ⟨u', hu', heq⟩ ↦ hu (φ.injective heq ▸ hu')) ⟨v, hv, rfl⟩ (φ.map_rel_iff.mpr hadj)
  · refine ⟨⟨φ x, x, hx, rfl⟩, ⟨φ w, fun ⟨w', hw', heq⟩ ↦ hw (φ.injective heq ▸ hw')⟩,
      fun y z hy hz hadj ↦ ?_⟩
    obtain ⟨u, rfl⟩ := φ.surjective y
    obtain ⟨v, hv, heqv⟩ := hz
    subst heqv
    exact h (fun huU ↦ hy ⟨u, huU, rfl⟩) hv (φ.map_rel_iff.mp hadj)

end BasicDefs

/-! ### 2. Dicut Weights, Weak Duality, and Canonical Conjectures -/

section WeightsAndDuality

variable {V : Type*} [Fintype V]

/-- The total integer weight of the directed cut leaving `U : Set V` in a finite digraph `D` under
arc weights `w : V × V → ℕ`: `∑ e ∈ {e : V × V | D.Adj e.1 e.2 ∧ e.1 ∈ U ∧ e.2 ∉ U}, w e`. -/
noncomputable def dicutWeight (D : Digraph V) (w : V × V → ℕ) (U : Set V) : ℕ := by
  classical exact ∑ e : V × V with D.Adj e.1 e.2 ∧ e.1 ∈ U ∧ e.2 ∉ U, w e

/-- Definitional unfolding of `Digraph.dicutWeight`. -/
lemma dicutWeight_def (D : Digraph V) (w : V × V → ℕ) (U : Set V) :
    D.dicutWeight w U = by
      classical exact ∑ e : V × V with D.Adj e.1 e.2 ∧ e.1 ∈ U ∧ e.2 ∉ U, w e := rfl

/-- On an explicit finset expression, `dicutWeight` sums `w e` over `outArcSet U`. -/
theorem dicutWeight_eq_sum_filter (D : Digraph V) [DecidableRel D.Adj]
    (w : V × V → ℕ) (U : Set V) [DecidablePred (· ∈ U)] :
    D.dicutWeight w U =
      ∑ e ∈ Finset.univ.filter (fun e : V × V ↦ D.Adj e.1 e.2 ∧ e.1 ∈ U ∧ e.2 ∉ U), w e := by
  classical rw [dicutWeight_def]; congr

/-- `D.dicutWeight w U` as a sum over `Finset.filter (· ∈ D.outArcSet U)`. -/
theorem dicutWeight_eq_sum_outArcSet (D : Digraph V) (w : V × V → ℕ) (U : Set V) :
    D.dicutWeight w U = by
      classical exact ∑ e ∈ Finset.univ.filter (· ∈ D.outArcSet U), w e := by
  classical
  rw [dicutWeight_def]
  congr 1; ext e; simp

/-- Under uniform unit weights `fun _ ↦ 1`, `dicutWeight` equals the cardinality of `outArcSet U`.
-/
theorem dicutWeight_const_one (D : Digraph V) (U : Set V) :
    D.dicutWeight (fun _ ↦ 1) U = (D.outArcSet U).ncard := by
  classical
  rw [dicutWeight_eq_sum_outArcSet, Finset.sum_const, smul_eq_mul, mul_one, ← Set.ncard_coe_finset]
  congr 1; ext e; simp

/-- Monotonicity of `dicutWeight` with respect to pointwise weight inequalities. -/
theorem dicutWeight_mono {D : Digraph V} {w₁ w₂ : V × V → ℕ} (hle : ∀ e ∈ D.arcSet, w₁ e ≤ w₂ e)
    (U : Set V) : D.dicutWeight w₁ U ≤ D.dicutWeight w₂ U := by
  classical
  rw [dicutWeight_def, dicutWeight_def]
  exact Finset.sum_le_sum fun e he ↦ hle e (Finset.mem_filter.mp he).2.1

/-- Weight of a dicut shore `U` depends only on `w` restricted to `D.outArcSet U`. -/
theorem dicutWeight_congr {D : Digraph V} {w₁ w₂ : V × V → ℕ} {U : Set V}
    (h : ∀ e ∈ D.outArcSet U, w₁ e = w₂ e) :
    D.dicutWeight w₁ U = D.dicutWeight w₂ U := by
  classical
  rw [dicutWeight_eq_sum_outArcSet, dicutWeight_eq_sum_outArcSet]
  exact Finset.sum_congr rfl fun e he ↦ h e (Finset.mem_filter.mp he).2

/-- Weak duality for a single dicut shore: any packing of `k` dijoins satisfies
`k ≤ D.dicutWeight w U`. -/
theorem IsDijoinPacking.le_dicutWeight {D : Digraph V} {w : V × V → ℕ} {k : ℕ}
    {J : Fin k → Set (V × V)} (hJ : D.IsDijoinPacking w k J)
    {U : Set V} (hU : D.IsDicutOf U) : k ≤ D.dicutWeight w U := by
  classical
  let cutFin : Finset (V × V) := Finset.univ.filter (· ∈ D.outArcSet U)
  have hwitness : ∀ i : Fin k, ∃ e ∈ cutFin, e ∈ J i := fun i ↦ by
    obtain ⟨e, heJ, heOut⟩ := (hJ.1 i).2 hU
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, heOut⟩, heJ⟩
  have hsum : (Finset.univ : Finset (Fin k)).card ≤
      ∑ e ∈ cutFin, #{i : Fin k | e ∈ J i} := by
    calc
      (Finset.univ : Finset (Fin k)).card
          = ∑ i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, #{e ∈ cutFin | e ∈ J i} := Finset.sum_le_sum fun i _ ↦ by
        obtain ⟨e, heC, heJ⟩ := hwitness i
        exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heC, heJ⟩⟩
      _ = ∑ e ∈ cutFin, #{i : Fin k | e ∈ J i} := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  refine hsum.trans ?_
  rw [dicutWeight_eq_sum_outArcSet]
  refine Finset.sum_le_sum fun e he ↦ ?_
  let S : Finset (Fin k) := Finset.univ.filter (fun i ↦ e ∈ J i)
  have hcard : ({i : Fin k | e ∈ J i} : Set (Fin k)).ncard = S.card := by
    convert Set.ncard_coe_finset S using 1; simp [S]
  rw [← hcard]
  exact hJ.2 e (D.outArcSet_subset_arcSet U (Finset.mem_filter.mp he).2)

/-- The extended minimum dicut weight `τ(D, w) ∈ ℕ∞` of a finite weighted digraph `(D, w)`,
defined as `⨅ (U : Set V) (_ : D.IsDicutOf U), (D.dicutWeight w U : ℕ∞)`. Equals `⊤` when `D` has no
dicuts (e.g. empty, singleton, or strongly connected digraphs). -/
noncomputable def minDicutWeight (D : Digraph V) (w : V × V → ℕ) : ℕ∞ :=
  ⨅ (U : Set V) (_ : D.IsDicutOf U), (D.dicutWeight w U : ℕ∞)

/-- Definitional unfolding of `Digraph.minDicutWeight`. -/
lemma minDicutWeight_def (D : Digraph V) (w : V × V → ℕ) :
    D.minDicutWeight w = ⨅ (U : Set V) (_ : D.IsDicutOf U), (D.dicutWeight w U : ℕ∞) := rfl

/-- Characterization of lower bounds on `D.minDicutWeight w`. -/
@[simp] theorem le_minDicutWeight_iff {D : Digraph V} {w : V × V → ℕ} {n : ℕ∞} :
    n ≤ D.minDicutWeight w ↔ ∀ ⦃U : Set V⦄, D.IsDicutOf U → n ≤ D.dicutWeight w U := by
  simp [minDicutWeight_def]

/-- Every dicut shore `U` satisfies `D.minDicutWeight w ≤ D.dicutWeight w U`. -/
theorem minDicutWeight_le_dicutWeight {D : Digraph V} {w : V × V → ℕ} {U : Set V}
    (hU : D.IsDicutOf U) : D.minDicutWeight w ≤ D.dicutWeight w U :=
  iInf₂_le U hU

/-- `D.minDicutWeight w = ⊤` iff `D` has no dicuts. -/
theorem minDicutWeight_eq_top_iff {D : Digraph V} {w : V × V → ℕ} :
    D.minDicutWeight w = ⊤ ↔ ∀ U : Set V, ¬ D.IsDicutOf U := by
  rw [eq_top_iff, le_minDicutWeight_iff]
  simp only [top_le_iff, ENat.natCast_ne_top]

/-- Any strongly connected digraph has `minDicutWeight = ⊤`. -/
@[simp] theorem IsStronglyConnected.minDicutWeight_eq_top {D : Digraph V}
    (h : D.IsStronglyConnected) (w : V × V → ℕ) : D.minDicutWeight w = ⊤ :=
  minDicutWeight_eq_top_iff.mpr h.not_isDicutOf

/-- Any digraph on a subsingleton vertex type has `minDicutWeight = ⊤`. -/
@[simp] theorem minDicutWeight_eq_top_of_subsingleton [Subsingleton V] (D : Digraph V)
    (w : V × V → ℕ) : D.minDicutWeight w = ⊤ :=
  (isStronglyConnected_of_subsingleton D).minDicutWeight_eq_top w

/-- Weak duality against `minDicutWeight`: any `k`-dijoin packing implies `k ≤ D.minDicutWeight w`.
-/
theorem IsDijoinPacking.le_minDicutWeight {D : Digraph V} {w : V × V → ℕ} {k : ℕ}
    {J : Fin k → Set (V × V)} (hJ : D.IsDijoinPacking w k J) :
    (k : ℕ∞) ≤ D.minDicutWeight w :=
  le_minDicutWeight_iff.mpr fun _ hU ↦ Nat.cast_le.mpr (hJ.le_dicutWeight hU)

/-- **Edmonds–Giles property** for a weighted finite digraph `(D, w)`: every natural number `k`
bounded by the minimum dicut weight `D.minDicutWeight w` admits a packing of `k` dijoins under `w`
(equivalently, when dicuts exist, a packing of size equal to the minimum dicut weight). -/
def HasEdmondsGilesProperty (D : Digraph V) (w : V × V → ℕ) : Prop :=
  ∀ k : ℕ, (k : ℕ∞) ≤ D.minDicutWeight w ↔ ∃ J : Fin k → Set (V × V), D.IsDijoinPacking w k J

/-- Definitional unfolding of `Digraph.HasEdmondsGilesProperty`. -/
lemma hasEdmondsGilesProperty_def (D : Digraph V) (w : V × V → ℕ) :
    D.HasEdmondsGilesProperty w =
      ∀ k : ℕ, (k : ℕ∞) ≤ D.minDicutWeight w ↔
        ∃ J : Fin k → Set (V × V), D.IsDijoinPacking w k J := rfl

/-- Characterization of `HasEdmondsGilesProperty` using weak duality for the reverse direction. -/
theorem hasEdmondsGilesProperty_iff {D : Digraph V} {w : V × V → ℕ} :
    D.HasEdmondsGilesProperty w ↔
      ∀ k : ℕ, (k : ℕ∞) ≤ D.minDicutWeight w → ∃ J : Fin k → Set (V × V), D.IsDijoinPacking w k J :=
  ⟨fun h k hk ↦ (h k).mp hk, fun h k ↦ ⟨h k, fun ⟨_, hJ⟩ ↦ hJ.le_minDicutWeight⟩⟩

/-- Every digraph on a subsingleton vertex type (in particular `Empty` and `Fin 1`) trivially
satisfies `HasEdmondsGilesProperty`, witnessed by `fun _ ↦ ∅`. -/
@[simp] theorem hasEdmondsGilesProperty_of_subsingleton [Subsingleton V] (D : Digraph V)
    (w : V × V → ℕ) : D.HasEdmondsGilesProperty w := by
  rw [hasEdmondsGilesProperty_iff]
  intro k _
  exact ⟨fun _ ↦ ∅, fun _ ↦ (isStronglyConnected_of_subsingleton D).isDijoin_empty,
    fun _ _ ↦ by simp⟩

/-- If `w` satisfies `HasEdmondsGilesProperty`, then `D` packs `(D.minDicutWeight w).toNat` dijoins.
-/
theorem HasEdmondsGilesProperty.exists_packing_minDicutWeight {D : Digraph V} {w : V × V → ℕ}
    (hEG : D.HasEdmondsGilesProperty w) :
    ∃ J : Fin (D.minDicutWeight w).toNat → Set (V × V),
      D.IsDijoinPacking w (D.minDicutWeight w).toNat J := by
  have hle : ((D.minDicutWeight w).toNat : ℕ∞) ≤ D.minDicutWeight w :=
    ENat.natCast_toNat_le_self _
  exact (hEG _).mp hle

/-- Conversely, if `D` has a dicut shore `U` and admits a packing of `(D.minDicutWeight w).toNat`
dijoins, then `HasEdmondsGilesProperty` holds for all `k ≤ τ` by restriction. -/
theorem hasEdmondsGilesProperty_of_exists_packing {D : Digraph V} {w : V × V → ℕ}
    {U : Set V} (hU : D.IsDicutOf U)
    (hpack : ∃ J : Fin (D.minDicutWeight w).toNat → Set (V × V),
      D.IsDijoinPacking w (D.minDicutWeight w).toNat J) :
    D.HasEdmondsGilesProperty w := by
  rw [hasEdmondsGilesProperty_iff]
  obtain ⟨J, hJ⟩ := hpack
  have hne_top : D.minDicutWeight w ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (minDicutWeight_le_dicutWeight hU)
  intro k hk
  have hk_le : k ≤ (D.minDicutWeight w).toNat := by
    rwa [← ENat.natCast_toNat hne_top, Nat.cast_le] at hk
  refine ⟨fun i ↦ J ⟨i.val, i.isLt.trans_le hk_le⟩, fun i ↦ hJ.1 _, fun e he ↦ ?_⟩
  refine le_trans ?_ (hJ.2 e he)
  refine Set.ncard_le_ncard_of_injOn (fun i ↦ ⟨i.val, i.isLt.trans_le hk_le⟩)
    (fun i hi ↦ hi) (fun i₁ _ i₂ _ heq ↦ Fin.ext (Fin.mk.inj heq))

/-- **The Edmonds–Giles Conjecture** (Edmonds–Giles 1977; refuted in general by Schrijver 1980):
every finite weighted digraph satisfies `HasEdmondsGilesProperty D w`. -/
def EdmondsGilesConjecture : Prop :=
  ∀ {V : Type} [Fintype V] (D : Digraph V) (w : V × V → ℕ), D.HasEdmondsGilesProperty w

/-- **Woodall's Conjecture** (Woodall 1978; open in general): in every finite digraph, the minimum
size of a dicut equals the maximum number of arc-disjoint dijoins (`w ≡ 1`). -/
def WoodallConjecture : Prop :=
  ∀ {V : Type} [Fintype V] (D : Digraph V), D.HasEdmondsGilesProperty (fun _ ↦ 1)

/-- The Edmonds–Giles conjecture implies Woodall's conjecture (`w ≡ 1`). -/
theorem EdmondsGilesConjecture.woodall (h : EdmondsGilesConjecture) : WoodallConjecture :=
  fun D ↦ h D (fun _ ↦ 1)

omit [Fintype V] in
/-- In an acyclic digraph, for every arc `D.Adj u v`, there exists a dicut shore `U`
containing `u` and excluding `v` (specifically, `{x | ReflTransGen D.Adj x u}`). -/
theorem IsAcyclic.exists_isDicutOf_of_adj {D : Digraph V} (h : D.IsAcyclic) {u v : V}
    (huv : D.Adj u v) :
    ∃ U : Set V, D.IsDicutOf U ∧ u ∈ U ∧ v ∉ U ∧ (u, v) ∈ D.outArcSet U := by
  let U : Set V := {x | ReflTransGen D.Adj x u}
  have huU : u ∈ U := .refl
  have hvU : v ∉ U := fun (hvu : ReflTransGen D.Adj v u) ↦ h v (.tail' hvu huv)
  refine ⟨U, ?_, huU, hvU, huv, huU, hvU⟩
  rw [isDicutOf_iff_forall_not_adj]
  exact ⟨⟨u, huU⟩, ⟨v, hvU⟩, fun x y hx hy hxy ↦ hx (.head hxy hy)⟩

omit [Fintype V] in
/-- In an acyclic digraph, the union of all dicuts equals `D.arcSet`. -/
theorem IsAcyclic.outArcSet_biUnion_eq_arcSet {D : Digraph V} (h : D.IsAcyclic) :
    (⋃ (U : Set V) (_ : D.IsDicutOf U), D.outArcSet U) = D.arcSet := by
  ext ⟨u, v⟩
  refine ⟨fun hmem ↦ ?_, fun huv ↦ ?_⟩
  · simp only [Set.mem_iUnion, mem_outArcSet_iff] at hmem
    obtain ⟨_, _, h1, -⟩ := hmem
    exact h1
  · obtain ⟨U, hU, _, _, huvU⟩ := h.exists_isDicutOf_of_adj huv
    exact Set.mem_iUnion₂.mpr ⟨U, hU, huvU⟩

end WeightsAndDuality

/-! ### 3. SCC Condensation Reduction for Dicuts and Dijoin Packings -/

section CondensationReduction

variable {V : Type*}

/-- Preimage of a vertex subset of `D.SCC` under `D.toSCC`. -/
def condensationPreimage (D : Digraph V) (S : Set D.SCC) : Set V :=
  D.toSCC ⁻¹' S

/-- Image of a vertex subset of `V` under `D.toSCC`. -/
def condensationImage (D : Digraph V) (U : Set V) : Set D.SCC :=
  D.toSCC '' U

@[simp] theorem mem_condensationPreimage {D : Digraph V} {S : Set D.SCC} {v : V} :
    v ∈ D.condensationPreimage S ↔ D.toSCC v ∈ S := .rfl

@[simp] theorem mem_condensationImage {D : Digraph V} {U : Set V} {C : D.SCC} :
    C ∈ D.condensationImage U ↔ ∃ v ∈ U, D.toSCC v = C := .rfl

/-- Any dicut shore `U` of `D` is a union of strongly connected components of `D`. -/
theorem IsDicutOf.mem_of_toSCC_eq {D : Digraph V} {U : Set V} (hU : D.IsDicutOf U)
    {u v : V} (hu : u ∈ U) (heq : D.toSCC u = D.toSCC v) : v ∈ U :=
  hU.mem_of_reflTransGen hu (toSCC_eq_iff.mp heq).2

/-- A dicut shore `U` satisfies `D.condensationPreimage (D.condensationImage U) = U`. -/
theorem IsDicutOf.condensationPreimage_condensationImage {D : Digraph V} {U : Set V}
    (hU : D.IsDicutOf U) : D.condensationPreimage (D.condensationImage U) = U := by
  ext v
  refine ⟨fun ⟨u, hu, heq⟩ ↦ hU.mem_of_toSCC_eq hu heq, fun hv ↦ ⟨v, hv, rfl⟩⟩

/-- No arc whose endpoints lie in the same SCC of `D` belongs to any dicut of `D`. -/
theorem IsDicutOf.notMem_outArcSet_of_toSCC_eq {D : Digraph V} {U : Set V} (hU : D.IsDicutOf U)
    {u v : V} (heq : D.toSCC u = D.toSCC v) : (u, v) ∉ D.outArcSet U := fun ⟨_, hu, hv⟩ ↦
  hv (hU.mem_of_toSCC_eq hu heq)

/-- Dicut shores of `D.condensation` correspond bijectively via `condensationPreimage` to dicut
shores of `D`. -/
theorem isDicutOf_condensation_iff {D : Digraph V} {S : Set D.SCC} :
    D.condensation.IsDicutOf S ↔ D.IsDicutOf (D.condensationPreimage S) := by
  rw [isDicutOf_iff_forall_not_adj, isDicutOf_iff_forall_not_adj]
  refine ⟨fun ⟨⟨C₁, hC₁⟩, ⟨C₂, hC₂⟩, hnot⟩ ↦ ?_, fun ⟨⟨u, hu⟩, ⟨v, hv⟩, hnot⟩ ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := D.toSCC_surjective C₁
    obtain ⟨v, rfl⟩ := D.toSCC_surjective C₂
    refine ⟨⟨u, hC₁⟩, ⟨v, hC₂⟩, fun x y hx hy hxy ↦ ?_⟩
    have hne : D.toSCC x ≠ D.toSCC y := fun heq ↦
      hx (show D.toSCC x ∈ S from heq ▸ hy)
    exact hnot hx hy ⟨hne, x, y, rfl, rfl, hxy⟩
  · refine ⟨⟨D.toSCC u, hu⟩, ⟨D.toSCC v, hv⟩, ?_⟩
    rintro C₁ C₂ hC₁ hC₂ ⟨hne, x, y, rfl, rfl, hxy⟩
    exact hnot hC₁ hC₂ hxy

/-- Image of a dicut shore of `D` under `D.toSCC` is a dicut shore of `D.condensation`. -/
theorem IsDicutOf.condensationImage {D : Digraph V} {U : Set V} (hU : D.IsDicutOf U) :
    D.condensation.IsDicutOf (D.condensationImage U) := by
  rw [isDicutOf_condensation_iff, hU.condensationPreimage_condensationImage]
  exact hU

/-- Aggregated weight function on arcs of `D.condensation`: sums `w (u, v)` over all arcs `(u, v)`
of `D` mapping to `(C₁, C₂)`. -/
noncomputable def condensationWeight [Fintype V] (D : Digraph V) (w : V × V → ℕ)
    (e : D.SCC × D.SCC) : ℕ := by
  classical
  exact ∑ a : V × V with D.Adj a.1 a.2 ∧ D.toSCC a.1 = e.1 ∧ D.toSCC a.2 = e.2, w a

/-- Definitional unfolding of `Digraph.condensationWeight`. -/
lemma condensationWeight_def [Fintype V] (D : Digraph V) (w : V × V → ℕ)
    (e : D.SCC × D.SCC) :
    D.condensationWeight w e = by
      classical
      exact ∑ a : V × V with D.Adj a.1 a.2 ∧ D.toSCC a.1 = e.1 ∧ D.toSCC a.2 = e.2, w a := rfl

private theorem dicutWeight_condensationPreimage [Fintype V]
    (D : Digraph V) (w : V × V → ℕ) (S : Set D.SCC) :
    let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
    D.condensation.dicutWeight (D.condensationWeight w) S =
      D.dicutWeight w (D.condensationPreimage S) := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  dsimp only
  rw [dicutWeight_def, dicutWeight_def]
  simp_rw [condensationWeight_def]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
  · rintro ⟨⟨C₁, C₂⟩, ⟨u, v⟩⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1,
      hp.2.2.1 ▸ hp.1.2.1, hp.2.2.2 ▸ hp.1.2.2⟩
  · rintro ⟨⟨C₁, C₂⟩, a₁⟩ hp₁ ⟨⟨C₃, C₄⟩, a₂⟩ hp₂ heq
    dsimp at heq
    subst heq
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    have h1 : C₁ = C₃ := hp₁.2.2.1.symm.trans hp₂.2.2.1
    have h2 : C₂ = C₄ := hp₁.2.2.2.symm.trans hp₂.2.2.2
    subst h1; subst h2; rfl
  · rintro ⟨u, v⟩ huv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huv
    have hne : D.toSCC u ≠ D.toSCC v := fun heq ↦
      huv.2.2 (show D.toSCC v ∈ S from heq ▸ huv.2.1)
    refine ⟨⟨(D.toSCC u, D.toSCC v), (u, v)⟩, Finset.mem_sigma.mpr ⟨?_, ?_⟩, rfl⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨hne, u, v, rfl, rfl, huv.1⟩, huv.2.1, huv.2.2⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self, and_true]
      exact huv.1
  · intro _ _; rfl

/-- Dicut weight is preserved across SCC condensation for every `S : Set D.SCC`. -/
theorem dicutWeight_condensation_eq [Fintype V]
    (D : Digraph V) (w : V × V → ℕ) (S : Set D.SCC) :
    let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
    D.condensation.dicutWeight (D.condensationWeight w) S =
      D.dicutWeight w (D.condensationPreimage S) :=
  dicutWeight_condensationPreimage D w S

/-- The minimum dicut weight of `(D, w)` equals the minimum dicut weight of
`(D.condensation, D.condensationWeight w)`. -/
theorem condensation_minDicutWeight_eq [Fintype V]
    (D : Digraph V) (w : V × V → ℕ) :
    let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
    D.condensation.minDicutWeight (D.condensationWeight w) = D.minDicutWeight w := by
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  dsimp only
  apply le_antisymm
  · rw [le_minDicutWeight_iff]
    intro U hU
    have hS : D.condensation.IsDicutOf (D.condensationImage U) := hU.condensationImage
    have hle := minDicutWeight_le_dicutWeight (w := D.condensationWeight w) hS
    rwa [dicutWeight_condensation_eq, hU.condensationPreimage_condensationImage] at hle
  · rw [le_minDicutWeight_iff]
    intro S hS
    have hU : D.IsDicutOf (D.condensationPreimage S) := isDicutOf_condensation_iff.mp hS
    have hle := minDicutWeight_le_dicutWeight (w := w) hU
    rwa [← dicutWeight_condensation_eq] at hle

/-- Lifting a dijoin `J'` of `D.condensation` to a dijoin of `D`: for each condensation arc
`(C₁, C₂) ∈ J'`, choose one representative arc `(u, v)` of `D` between `C₁` and `C₂` (with at most
`condensationWeight w (C₁, C₂)` total copies). -/
theorem condensation_isDijoinPacking_iff [Fintype V]
    (D : Digraph V) (w : V × V → ℕ) (k : ℕ) :
    (∃ J : Fin k → Set (V × V), D.IsDijoinPacking w k J) ↔
      ∃ J' : Fin k → Set (D.SCC × D.SCC),
        D.condensation.IsDijoinPacking (D.condensationWeight w) k J' := by
  classical
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  constructor
  · rintro ⟨J, hJ⟩
    let φ : V × V → D.SCC × D.SCC := fun e ↦ (D.toSCC e.1, D.toSCC e.2)
    refine ⟨fun i ↦ D.condensation.arcSet ∩ (φ '' J i), fun i ↦ ?_, fun c hc ↦ ?_⟩
    · refine ⟨Set.inter_subset_left, fun S hS ↦ ?_⟩
      have hU : D.IsDicutOf (D.condensationPreimage S) := isDicutOf_condensation_iff.mp hS
      obtain ⟨⟨u, v⟩, huvJ, huvOut⟩ := (hJ.1 i).2 hU
      have hne : D.toSCC u ≠ D.toSCC v := fun heq ↦
        huvOut.2.2 (show D.toSCC v ∈ S from heq ▸ huvOut.2.1)
      have hadj : D.condensation.Adj (D.toSCC u) (D.toSCC v) :=
        ⟨hne, u, v, rfl, rfl, huvOut.1⟩
      exact ⟨(D.toSCC u, D.toSCC v), ⟨hadj, ⟨(u, v), huvJ, rfl⟩⟩, hadj, huvOut.2.1, huvOut.2.2⟩
    · dsimp only
      let S₀ : Finset (Fin k) :=
        Finset.univ.filter (fun i ↦ c ∈ D.condensation.arcSet ∩ (φ '' J i))
      have hcoe : (S₀ : Set (Fin k)) =
          {i : Fin k | c ∈ D.condensation.arcSet ∩ (φ '' J i)} := by
        ext i; simp [S₀]
      rw [← hcoe, Set.ncard_coe_finset]
      have hle : S₀.card ≤
          ∑ a ∈ Finset.univ.filter (fun a : V × V ↦ D.Adj a.1 a.2 ∧ φ a = c),
            #{i : Fin k | a ∈ J i} := by
        let fiber : Finset (V × V) :=
          Finset.univ.filter (fun a : V × V ↦ D.Adj a.1 a.2 ∧ φ a = c)
        calc
          S₀.card ≤ ∑ i : Fin k, #{a ∈ fiber | a ∈ J i} := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs with hi
            · obtain ⟨a, haJ, rfl⟩ := hi.2
              have ha_adj : D.Adj a.1 a.2 := (hJ.1 i).1 haJ
              exact Finset.card_pos.mpr
                ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_adj, rfl⟩,
                  haJ⟩⟩
            · exact Nat.zero_le _
          _ = ∑ a ∈ fiber, #{i : Fin k | a ∈ J i} := by
            simp only [Finset.card_filter]; exact Finset.sum_comm
      refine hle.trans ?_
      rw [condensationWeight_def]
      refine Finset.sum_le_sum fun a ha ↦ ?_
      let Sa : Finset (Fin k) := Finset.univ.filter (fun i ↦ a ∈ J i)
      have hcard : ({i : Fin k | a ∈ J i} : Set (Fin k)).ncard = Sa.card := by
        convert Set.ncard_coe_finset Sa using 1; simp [Sa]
      rw [← hcard]
      exact hJ.2 a (Finset.mem_filter.mp ha).2.1
  · rintro ⟨J', hJ'⟩
    let idxOf : ∀ (c : D.SCC × D.SCC), Fin k → ℕ := fun c i ↦
      #{j : Fin k | j < i ∧ c ∈ J' j}
    have hidxOf_lt : ∀ c (i : Fin k), c ∈ J' i → idxOf c i < #{j : Fin k | c ∈ J' j} := by
      intro c i hi
      refine Finset.card_lt_card ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩
      · have hi_in : i ∈ Finset.univ.filter (fun j : Fin k ↦ c ∈ J' j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        exact (Finset.mem_filter.mp (hsub hi_in)).2.1.false
    have hidxOf_inj : ∀ c ⦃i₁ i₂ : Fin k⦄, c ∈ J' i₁ → c ∈ J' i₂ →
        idxOf c i₁ = idxOf c i₂ → i₁ = i₂ := by
      intro c i₁ i₂ hi₁ hi₂ heq
      rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
      · have hssub : (Finset.univ.filter fun j : Fin k ↦ j < i₁ ∧ c ∈ J' j) ⊂
            (Finset.univ.filter fun j : Fin k ↦ j < i₂ ∧ c ∈ J' j) := by
          refine ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩
          · obtain ⟨_, hj1, hjc⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1.trans hlt, hjc⟩
          · exact (Finset.mem_filter.mp
              (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hi₁⟩))).2.1.false
        exact absurd heq (Finset.card_lt_card hssub).ne
      · rfl
      · have hssub : (Finset.univ.filter fun j : Fin k ↦ j < i₂ ∧ c ∈ J' j) ⊂
            (Finset.univ.filter fun j : Fin k ↦ j < i₁ ∧ c ∈ J' j) := by
          refine ⟨fun j hj ↦ ?_, fun hsub ↦ ?_⟩
          · obtain ⟨_, hj1, hjc⟩ := Finset.mem_filter.mp hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1.trans hgt, hjc⟩
          · exact (Finset.mem_filter.mp
              (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hi₂⟩))).2.1.false
        exact absurd heq.symm (Finset.card_lt_card hssub).ne
    have hsplit : ∀ c : D.SCC × D.SCC, c ∈ D.condensation.arcSet →
        ∃ f : Fin #{i : Fin k | c ∈ J' i} → V × V,
          (∀ r, D.Adj (f r).1 (f r).2 ∧ D.toSCC (f r).1 = c.1 ∧ D.toSCC (f r).2 = c.2) ∧
          ∀ a : V × V, #{r | f r = a} ≤ w a := by
      intro c hc
      let fiber : Finset (V × V) :=
        Finset.univ.filter (fun a : V × V ↦ D.Adj a.1 a.2 ∧ D.toSCC a.1 = c.1 ∧ D.toSCC a.2 = c.2)
      have hcard_le : #{i : Fin k | c ∈ J' i} ≤ ∑ a ∈ fiber, w a := by
        have h2 := hJ'.2 c hc
        let Sc : Finset (Fin k) := Finset.univ.filter (fun i ↦ c ∈ J' i)
        have hcoe : (Sc : Set (Fin k)) = {i : Fin k | c ∈ J' i} := by
          ext i; simp [Sc]
        rw [← hcoe, Set.ncard_coe_finset] at h2
        simpa only [condensationWeight_def, fiber, Sc] using h2
      let slots : Finset ((V × V) × ℕ) :=
        fiber.biUnion fun a ↦ (Finset.range (w a)).image (a, ·)
      have hslots_card : Fintype.card slots = ∑ a ∈ fiber, w a := by
        rw [Fintype.card_coe, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.card_image_of_injective _ (fun x y h ↦ congrArg Prod.snd h),
            Finset.card_range]
        · intro a₁ _ a₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          rintro p hp₁ hp₂
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
          obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
          exact hne (congrArg Prod.fst heq).symm
      let g : Fin #{i : Fin k | c ∈ J' i} → Fin (Fintype.card slots) :=
        Fin.castLE (hcard_le.trans_eq hslots_card.symm)
      let eSlots : Fin (Fintype.card slots) ≃ slots := (Fintype.equivFin slots).symm
      refine ⟨fun r ↦ (eSlots (g r)).val.1, fun r ↦ ?_, fun a ↦ ?_⟩
      · dsimp only
        have hp : (eSlots (g r)).val ∈ slots := (eSlots (g r)).property
        obtain ⟨a, ha_fib, ha_img⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨t, _, ht⟩ := Finset.mem_image.mp ha_img
        have hfib := (Finset.mem_filter.mp ha_fib).2
        have hfst : (eSlots (g r)).val.1 = a := by rw [← ht]
        rw [hfst]; exact hfib
      · dsimp only
        refine (Finset.card_le_card_of_injOn (fun r ↦ (eSlots (g r)).val.2)
          (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ heq ↦ ?_)).trans_eq (Finset.card_range _)
        · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr
          have hp : (eSlots (g r)).val ∈ slots := (eSlots (g r)).property
          obtain ⟨a', _, ha'_img⟩ := Finset.mem_biUnion.mp hp
          obtain ⟨t, ht, hpair⟩ := Finset.mem_image.mp ha'_img
          have h1 : a' = (eSlots (g r)).val.1 := congrArg Prod.fst hpair
          have h2 : t = (eSlots (g r)).val.2 := congrArg Prod.snd hpair
          dsimp only
          rw [Finset.mem_coe, Finset.mem_range, ← h2, ← hr, ← h1]
          exact Finset.mem_range.mp ht
        · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hr₁ hr₂
          apply Fin.castLE_injective (hcard_le.trans_eq hslots_card.symm)
          apply eSlots.injective
          apply Subtype.ext
          exact Prod.ext (hr₁.trans hr₂.symm) heq
    let choiceFn : ∀ c : D.SCC × D.SCC, c ∈ D.condensation.arcSet →
        Fin #{i : Fin k | c ∈ J' i} → V × V := fun c hc ↦ (hsplit c hc).choose
    have hchoice_spec : ∀ (c : D.SCC × D.SCC) (hc : c ∈ D.condensation.arcSet),
        (∀ r, D.Adj (choiceFn c hc r).1 (choiceFn c hc r).2 ∧
          D.toSCC (choiceFn c hc r).1 = c.1 ∧ D.toSCC (choiceFn c hc r).2 = c.2) ∧
        ∀ a : V × V, #{r | choiceFn c hc r = a} ≤ w a :=
      fun c hc ↦ (hsplit c hc).choose_spec
    let J : Fin k → Set (V × V) := fun i ↦
      {a | ∃ (c : D.SCC × D.SCC) (hc : c ∈ J' i),
        choiceFn c ((hJ'.1 i).1 hc) ⟨idxOf c i, hidxOf_lt c i hc⟩ = a}
    refine ⟨J, fun i ↦ ⟨?_, fun U hU ↦ ?_⟩, fun a ha ↦ ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact ((hchoice_spec c ((hJ'.1 i).1 hc)).1 _).1
    · have hS : D.condensation.IsDicutOf (D.condensationImage U) := hU.condensationImage
      obtain ⟨c, hcJ', hcOut⟩ := (hJ'.1 i).2 hS
      let a := choiceFn c ((hJ'.1 i).1 hcJ') ⟨idxOf c i, hidxOf_lt c i hcJ'⟩
      have hspec := (hchoice_spec c ((hJ'.1 i).1 hcJ')).1 ⟨idxOf c i, hidxOf_lt c i hcJ'⟩
      refine ⟨a, ⟨c, hcJ', rfl⟩, hspec.1, ?_, ?_⟩
      · obtain ⟨u, huU, hu_eq⟩ := hcOut.2.1
        exact hU.mem_of_toSCC_eq huU (hu_eq.trans hspec.2.1.symm)
      · intro hvU
        exact hcOut.2.2 ⟨_, hvU, hspec.2.2⟩
    · by_cases hac : (D.toSCC a.1, D.toSCC a.2) ∈ D.condensation.arcSet
      · let c₀ : D.SCC × D.SCC := (D.toSCC a.1, D.toSCC a.2)
        have huniq : ∀ i : Fin k, a ∈ J i →
            ∃ hc : c₀ ∈ J' i,
              choiceFn c₀ ((hJ'.1 i).1 hc) ⟨idxOf c₀ i, hidxOf_lt c₀ i hc⟩ = a := by
          rintro i ⟨c, hcJ', hlift⟩
          have hspec := (hchoice_spec c ((hJ'.1 i).1 hcJ')).1 ⟨idxOf c i, hidxOf_lt c i hcJ'⟩
          have hc_eq : c = c₀ := Prod.ext
            (by dsimp only [c₀]; rw [← hlift]; exact hspec.2.1.symm)
            (by dsimp only [c₀]; rw [← hlift]; exact hspec.2.2.symm)
          subst hc_eq
          exact ⟨hcJ', hlift⟩
        let Sa : Finset (Fin k) := Finset.univ.filter (fun i ↦ a ∈ J i)
        rw [show ({i : Fin k | a ∈ J i} : Set (Fin k)) = (Sa : Set (Fin k)) by ext i; simp [Sa],
          Set.ncard_coe_finset]
        refine le_trans ?_ ((hchoice_spec c₀ hac).2 a)
        let imgFinset : Finset ℕ :=
          (Finset.univ.filter (fun r : Fin #{i | c₀ ∈ J' i} ↦
            choiceFn c₀ hac r = a)).image Fin.val
        have himg_card : imgFinset.card =
            #{r : Fin #{i | c₀ ∈ J' i} | choiceFn c₀ hac r = a} :=
          Finset.card_image_of_injective _ Fin.val_injective
        refine (Finset.card_le_card_of_injOn (fun i ↦ idxOf c₀ i)
          (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)).trans_eq himg_card
        · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Sa] at hi
          obtain ⟨hc, hlift⟩ := huniq i hi
          refine Finset.mem_coe.mpr (Finset.mem_image.mpr
            ⟨⟨idxOf c₀ i, hidxOf_lt c₀ i hc⟩, ?_, rfl⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift⟩
        · simp only [Finset.coe_filter, Finset.mem_univ, true_and,
            Set.mem_ofPred_eq, Sa] at hi₁ hi₂
          obtain ⟨hc₁, _⟩ := huniq i₁ hi₁
          obtain ⟨hc₂, _⟩ := huniq i₂ hi₂
          exact hidxOf_inj c₀ hc₁ hc₂ heq
      · have hempty : {i : Fin k | a ∈ J i} = ∅ := by
          ext i
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨c, hcJ', hlift⟩
          have hspec := (hchoice_spec c ((hJ'.1 i).1 hcJ')).1 ⟨idxOf c i, hidxOf_lt c i hcJ'⟩
          have hc_eq : c = (D.toSCC a.1, D.toSCC a.2) := Prod.ext
            (by rw [← hlift]; exact hspec.2.1.symm)
            (by rw [← hlift]; exact hspec.2.2.symm)
          exact hac (hc_eq ▸ (hJ'.1 i).1 hcJ')
        simp [hempty]

/-- **Condensation invariance of the Edmonds–Giles property**: `(D, w)` satisfies the Edmonds–Giles
property iff `(D.condensation, D.condensationWeight w)` does. -/
theorem condensation_hasEdmondsGilesProperty_iff [Fintype V]
    (D : Digraph V) (w : V × V → ℕ) :
    let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
    D.HasEdmondsGilesProperty w ↔
      D.condensation.HasEdmondsGilesProperty (D.condensationWeight w) := by
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  dsimp only
  rw [hasEdmondsGilesProperty_def]
  simp only [condensation_minDicutWeight_eq, condensation_isDijoinPacking_iff,
    hasEdmondsGilesProperty_def]

end CondensationReduction

/-! ### 4. Concrete Witnesses -/

section Witnesses

/-- Acyclic `Fin 3` digraph `0 → 1 → 2` with parallel-capacity weight `w (0, 1) = 2`,
`w (1, 2) = 3`, showing `minDicutWeight = 2` and realizing a packing of `2` dijoins. -/
def finThreeDicutDigraph : Digraph (Fin 3) :=
  ofArcSet {(0, 1), (1, 2)}

@[simp, grind =] theorem finThreeDicutDigraph_adj (u v : Fin 3) :
    finThreeDicutDigraph.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by
  simp [finThreeDicutDigraph, ofArcSet_adj, Prod.mk.injEq]

/-- Weight function `w` on `finThreeDicutDigraph` assigning weight `2` to `(0, 1)` and `3` to
`(1, 2)`. -/
def finThreeDicutWeight : Fin 3 × Fin 3 → ℕ
  | (0, 1) => 2
  | (1, 2) => 3
  | _ => 0

@[simp] theorem finThreeDicutWeight_zero_one : finThreeDicutWeight (0, 1) = 2 := rfl

@[simp] theorem finThreeDicutWeight_one_two : finThreeDicutWeight (1, 2) = 3 := rfl

/-- Joint non-vacuity witness on `Fin 3`: `finThreeDicutDigraph` is acyclic, `{0}` is a dicut shore
of weight `2`, `minDicutWeight = 2`, and `HasEdmondsGilesProperty` holds via a 2-dijoin packing. -/
theorem finThreeDicutWitness :
    finThreeDicutDigraph.IsAcyclic ∧
      finThreeDicutDigraph.IsDicutOf ({0} : Set (Fin 3)) ∧
      finThreeDicutDigraph.minDicutWeight finThreeDicutWeight = 2 ∧
      finThreeDicutDigraph.HasEdmondsGilesProperty finThreeDicutWeight := by
  have hacyc : finThreeDicutDigraph.IsAcyclic :=
    isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun u v h ↦ by
      rcases (finThreeDicutDigraph_adj u v).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide⟩
  have hU0 : finThreeDicutDigraph.IsDicutOf ({0} : Set (Fin 3)) := by
    rw [isDicutOf_iff_forall_not_adj]
    refine ⟨⟨0, rfl⟩, ⟨1, by decide⟩, fun u v hu hv hadj ↦ ?_⟩
    rcases (finThreeDicutDigraph_adj u v).mp hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hu rfl
    · exact by simp at hv
  have hmin_le : finThreeDicutDigraph.minDicutWeight finThreeDicutWeight ≤ 2 := by
    have hw0 : finThreeDicutDigraph.dicutWeight finThreeDicutWeight ({0} : Set (Fin 3)) = 2 := by
      classical
      rw [dicutWeight_eq_sum_outArcSet]
      have hsub : (Finset.univ.filter fun e : Fin 3 × Fin 3 ↦
          e ∈ finThreeDicutDigraph.outArcSet ({0} : Set (Fin 3))) = {(0, 1)} := by
        ext ⟨a, b⟩
        fin_cases a <;> fin_cases b <;> simp [finThreeDicutDigraph_adj]
      rw [hsub, Finset.sum_singleton]
      rfl
    exact (Nat.cast_le.mpr hw0.le).trans' (minDicutWeight_le_dicutWeight hU0)
  have hJ : finThreeDicutDigraph.IsDijoinPacking finThreeDicutWeight 2
      (fun _ ↦ {(0, 1), (1, 2)}) := by
    refine ⟨fun _ ↦ ⟨fun e he ↦ ?_, fun U hU ↦ ?_⟩, fun e he ↦ ?_⟩
    · rcases he with rfl | rfl <;> simp [finThreeDicutDigraph_adj]
    · by_cases h1 : (1 : Fin 3) ∈ U
      · obtain ⟨v, hv⟩ := (isDicutOf_iff_forall_not_adj.mp hU).2.1
        have hv0 : v ≠ 0 := fun h0 ↦ hv (hU.mem_of_reflTransGen h1 (h0 ▸ .single (by simp)))
        have hv1 : v ≠ 1 := fun h1' ↦ hv (h1' ▸ h1)
        have hv2 : v = 2 := by fin_cases v <;> simp_all
        subst hv2
        exact ⟨(1, 2), .inr rfl, by simp, h1, hv⟩
      · obtain ⟨u, hu⟩ := hU.1
        have hu1 : u ≠ 1 := fun h1' ↦ h1 (h1' ▸ hu)
        have hu2 : u ≠ 2 := fun h2' ↦ h1 (hU.mem_of_reflTransGen (h2' ▸ hu) (.single (by simp)))
        have hu0 : u = 0 := by fin_cases u <;> simp_all
        subst hu0
        exact ⟨(0, 1), .inl rfl, by simp, hu, h1⟩
    · rcases (finThreeDicutDigraph_adj e.1 e.2).mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have heq : e = (0, 1) := Prod.ext h1 h2
        subst heq; simp [finThreeDicutWeight]
      · have heq : e = (1, 2) := Prod.ext h1 h2
        subst heq; simp [finThreeDicutWeight]
  refine ⟨hacyc, hU0, le_antisymm hmin_le hJ.le_minDicutWeight,
    hasEdmondsGilesProperty_of_exists_packing hU0 ?_⟩
  have htau : (finThreeDicutDigraph.minDicutWeight finThreeDicutWeight).toNat = 2 := by
    rw [le_antisymm hmin_le hJ.le_minDicutWeight]; rfl
  exact htau ▸ ⟨_, hJ⟩

end Witnesses

end Digraph
