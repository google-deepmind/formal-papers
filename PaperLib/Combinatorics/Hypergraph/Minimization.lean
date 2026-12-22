module

public import PaperLib.Combinatorics.Hypergraph.EdgeInduced
public import PaperLib.Combinatorics.Hypergraph.SpernerDuality

/-!
# Hypergraph Minimization and Transversal Invariance

Given a hypergraph `H`, its *minimization* `min(H)` retains only the inclusion-minimal hyperedges of
`H`. Every minimization is a Sperner hypergraph (an inclusion antichain), and when every hyperedge
of `H` is finite, replacing `H` by `min(H)` preserves both the family of hitting sets (vertex
covers) and the family of inclusion-minimal hitting sets (`Tr(min(H)) = Tr(H)`).

All results in this module are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Hypergraph.minimization`: the spanning subhypergraph of `H : Hypergraph V` whose
  hyperedges are the inclusion-minimal elements of `E(H)`.
- `PaperLib.Hypergraph.finsetMinimization`: computable minimization of a finite hyperedge family
  `H : Finset (Finset V)`.

## Main results

- `PaperLib.Hypergraph.isSperner_minimization`: the minimization of any hypergraph is Sperner.
- `PaperLib.Hypergraph.minimization_eq_self_of_isSperner`: a Sperner hypergraph coincides with its
  minimization.
- `PaperLib.Hypergraph.exists_mem_minimization_subset`: every finite hyperedge of `H` contains an
  inclusion-minimal hyperedge in `minimization H`.
- `PaperLib.Hypergraph.isVertexCover_minimization_iff`,
  `PaperLib.Hypergraph.isMinimalVertexCover_minimization_iff`: invariance of vertex covers and
  inclusion-minimal vertex covers under minimization when hyperedges are finite.
- `PaperLib.Hypergraph.isAntichain_finsetMinimization`,
  `PaperLib.Hypergraph.isTransversal_finsetMinimization_iff`,
  `PaperLib.Hypergraph.isMinimalTransversal_finsetMinimization_iff`,
  `PaperLib.Hypergraph.transversalDual_finsetMinimization_eq`: finite-family Sperner and
  transversal-duality invariance `Tr(min(H)) = Tr(H)`.

## References

- C. Berge, *Hypergraphs: Combinatorics of Finite Sets*, North-Holland Mathematical Library 45,
  North-Holland, Amsterdam, 1989, ISBN 0-444-87489-5.
- T. Eiter and G. Gottlob, *Identifying the minimal transversals of a hypergraph and related
  problems*, SIAM Journal on Computing 24 (1995), 1278–1304, doi:10.1137/S0097539793250299.
* Thomas Bläsius, Tobias Friedrich, Martin Schirneck, *The Complexity of Dependency Detection
  and Discovery in Relational Databases*, arXiv:2103.13331 (2022) (source licensed under CC BY
  4.0).

## Tags

hypergraph, minimization, Sperner hypergraph, clutter, transversal, hitting set
-/

public section

open scoped Hypergraph
open Hypergraph

namespace PaperLib.Hypergraph

section SetHypergraph

variable {V : Type*}

/-- The *minimization* `min(H)` of a hypergraph `H : Hypergraph V`: the spanning subhypergraph on
`V(H)` whose hyperedges are the inclusion-minimal elements of `E(H)`. -/
def minimization (H : Hypergraph V) : Hypergraph V where
  vertexSet := V(H)
  edgeSet := {e | Minimal (· ∈ E(H)) e}
  subset_vertexSet_of_mem_edgeSet' _ he := H.subset_vertexSet_of_mem_edgeSet he.prop

/-- The vertex set of `minimization H` equals `V(H)`. -/
@[simp]
theorem minimization_vertexSet (H : Hypergraph V) : V(minimization H) = V(H) := by
  simp [minimization]

/-- Membership in `E(minimization H)` is `Minimal (· ∈ E(H))`. -/
theorem mem_minimization_edgeSet_iff {H : Hypergraph V} {e : Set V} :
    e ∈ E(minimization H) ↔ Minimal (· ∈ E(H)) e := Iff.rfl

/-- Inclusion characterization of `e ∈ E(minimization H)`. -/
theorem mem_minimization_edgeSet_iff_subset {H : Hypergraph V} {e : Set V} :
    e ∈ E(minimization H) ↔ e ∈ E(H) ∧ ∀ ⦃e'⦄, e' ∈ E(H) → e' ⊆ e → e = e' :=
  minimal_subset_iff

/-- Every hyperedge of `minimization H` is a hyperedge of `H`. -/
theorem minimization_edgeSet_subset (H : Hypergraph V) : E(minimization H) ⊆ E(H) :=
  fun _ he ↦ he.prop

/-- `minimization H` is a spanning subhypergraph of `H`. -/
theorem isSubhypergraph_minimization (H : Hypergraph V) :
    (minimization H).IsSubhypergraph H :=
  ⟨Set.Subset.rfl, minimization_edgeSet_subset H⟩

/-- The hyperedge set of `minimization H` forms an antichain under `⊆`. -/
theorem isAntichain_minimization_edgeSet (H : Hypergraph V) :
    IsAntichain (· ⊆ ·) E(minimization H) :=
  fun _ h₁ _ h₂ hne hsub ↦ hne (h₂.eq_of_superset h₁.prop hsub).symm

/-- **Minimization is always Sperner.** For every hypergraph `H`, `minimization H` is Sperner. -/
instance instIsSpernerMinimization (H : Hypergraph V) : (minimization H).IsSperner :=
  ⟨isAntichain_minimization_edgeSet H⟩

/-- Named theorem form of `instIsSpernerMinimization`. -/
theorem isSperner_minimization (H : Hypergraph V) : (minimization H).IsSperner :=
  inferInstance

/-- A hypergraph equals its minimization if and only if it is Sperner. -/
theorem minimization_eq_self_iff {H : Hypergraph V} :
    minimization H = H ↔ H.IsSperner := by
  constructor
  · intro h
    rw [← h]
    exact inferInstance
  · intro hS
    ext v
    · rfl
    · simp only [mem_minimization_edgeSet_iff_subset]
      exact ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, fun e' he' hsub ↦ (hS.eq_of_subset he' hv hsub).symm⟩⟩

/-- Every Sperner hypergraph coincides with its minimization. -/
theorem minimization_eq_self_of_isSperner (H : Hypergraph V) [H.IsSperner] :
    minimization H = H :=
  minimization_eq_self_iff.mpr inferInstance

/-- Minimization is idempotent: `min(min(H)) = min(H)`. -/
@[simp]
theorem minimization_minimization (H : Hypergraph V) :
    minimization (minimization H) = minimization H :=
  minimization_eq_self_of_isSperner (minimization H)

/-- Every finite hyperedge `e ∈ E(H)` contains an inclusion-minimal hyperedge
`e' ∈ E(minimization H)` with `e' ⊆ e`. -/
theorem exists_mem_minimization_subset {H : Hypergraph V} {e : Set V}
    (he : e ∈ E(H)) (hfin : e.Finite) :
    ∃ e' ∈ E(minimization H), e' ⊆ e := by
  let S : Set (Set V) := {d | d ∈ E(H) ∧ d ⊆ e}
  have hSfin : S.Finite := hfin.powerset.subset fun _ hd ↦ hd.2
  have hSne : S.Nonempty := ⟨e, he, Set.Subset.rfl⟩
  obtain ⟨e', he'⟩ := hSfin.exists_minimal hSne
  refine ⟨e', mem_minimization_edgeSet_iff_subset.mpr ⟨he'.prop.1, fun d hd hsub ↦ ?_⟩,
    he'.prop.2⟩
  exact he'.eq_of_superset ⟨hd, hsub.trans he'.prop.2⟩ hsub

/-- `minimization H` has nonempty hyperedges if and only if `H` has nonempty hyperedges. -/
theorem hasNonemptyEdges_minimization_iff {H : Hypergraph V} :
    (minimization H).HasNonemptyEdges ↔ H.HasNonemptyEdges := by
  rw [hasNonemptyEdges_iff_empty_notMem, hasNonemptyEdges_iff_empty_notMem]
  refine ⟨fun h hemp ↦ ?_, fun h hemp ↦ h (minimization_edgeSet_subset H hemp)⟩
  obtain ⟨e', he', hsub⟩ := exists_mem_minimization_subset hemp Set.finite_empty
  exact h (Set.subset_empty_iff.mp hsub ▸ he')

/-- **Hitting-set invariance under minimization.** When every hyperedge of `H` is finite, a subset
`T : Set V` covers `minimization H` if and only if `T` covers `H`. -/
theorem isVertexCover_minimization_iff {H : Hypergraph V}
    (hfin : ∀ e ∈ E(H), e.Finite) {T : Set V} :
    (minimization H).IsVertexCover T ↔ H.IsVertexCover T := by
  rw [isVertexCover_iff, isVertexCover_iff]
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ h e (minimization_edgeSet_subset H he)⟩
  obtain ⟨e', he', hsub⟩ := exists_mem_minimization_subset he (hfin e he)
  exact (h e' he').mono (Set.inter_subset_inter_left T hsub)

/-- **Transversal-hypergraph invariance under minimization (`Tr(min(H)) = Tr(H)`).** When every
hyperedge of `H` is finite, `T` is an inclusion-minimal vertex cover of `minimization H` if and only
if `T` is an inclusion-minimal vertex cover of `H`. -/
theorem isMinimalVertexCover_minimization_iff {H : Hypergraph V}
    (hfin : ∀ e ∈ E(H), e.Finite) {T : Set V} :
    (minimization H).IsMinimalVertexCover T ↔ H.IsMinimalVertexCover T := by
  simp only [isMinimalVertexCover_iff, isVertexCover_minimization_iff hfin]

end SetHypergraph

section FinsetHypergraph

variable {V : Type*} [DecidableEq V]

/-- Computable minimization `min(H)` of a finite hyperedge family `H : Finset (Finset V)`, retaining
those hyperedges `E ∈ H` that properly contain no other hyperedge of `H`. -/
def finsetMinimization (H : Finset (Finset V)) : Finset (Finset V) :=
  H.filter fun E ↦ ∀ E' ∈ H, E' ⊆ E → E = E'

/-- Membership characterization for `finsetMinimization H`. -/
theorem mem_finsetMinimization_iff {H : Finset (Finset V)} {E : Finset V} :
    E ∈ finsetMinimization H ↔ E ∈ H ∧ ∀ E' ∈ H, E' ⊆ E → E = E' :=
  Finset.mem_filter

/-- The minimization of the empty family is empty. -/
@[simp]
theorem finsetMinimization_empty : finsetMinimization (∅ : Finset (Finset V)) = ∅ := by
  simp [finsetMinimization]

/-- Every hyperedge in `finsetMinimization H` belongs to `H`. -/
theorem finsetMinimization_subset (H : Finset (Finset V)) : finsetMinimization H ⊆ H :=
  Finset.filter_subset _ H

/-- `finsetMinimization H` is an antichain under `⊆` (Sperner). -/
theorem isAntichain_finsetMinimization (H : Finset (Finset V)) :
    IsAntichain (· ⊆ ·) (finsetMinimization H : Set (Finset V)) := by
  intro E₁ h₁ E₂ h₂ hne hsub
  rw [Finset.mem_coe, mem_finsetMinimization_iff] at h₁ h₂
  exact hne (h₂.2 E₁ h₁.1 hsub).symm

/-- `finsetMinimization H = H` if and only if `H` is an antichain under `⊆`. -/
theorem finsetMinimization_eq_self_iff {H : Finset (Finset V)} :
    finsetMinimization H = H ↔ IsAntichain (· ⊆ ·) (H : Set (Finset V)) := by
  constructor
  · intro h
    rw [← h]
    exact isAntichain_finsetMinimization H
  · intro hA
    ext E
    rw [mem_finsetMinimization_iff]
    exact ⟨fun h ↦ h.1, fun hE ↦ ⟨hE, fun E' hE' hsub ↦ (hA.eq hE' hE hsub).symm⟩⟩

/-- Minimization on finite families is idempotent. -/
@[simp]
theorem finsetMinimization_finsetMinimization (H : Finset (Finset V)) :
    finsetMinimization (finsetMinimization H) = finsetMinimization H :=
  finsetMinimization_eq_self_iff.mpr (isAntichain_finsetMinimization H)

/-- Every hyperedge `E ∈ H` contains a minimal hyperedge `E' ∈ finsetMinimization H` with
`E' ⊆ E`. -/
theorem exists_mem_finsetMinimization_subset {H : Finset (Finset V)} {E : Finset V}
    (hE : E ∈ H) : ∃ E' ∈ finsetMinimization H, E' ⊆ E := by
  let S := H.filter (· ⊆ E)
  have hSne : S.Nonempty := ⟨E, Finset.mem_filter.mpr ⟨hE, Finset.Subset.rfl⟩⟩
  obtain ⟨E', hE'S, hmin⟩ := S.exists_min_image Finset.card hSne
  rw [Finset.mem_filter] at hE'S
  refine ⟨E', mem_finsetMinimization_iff.mpr ⟨hE'S.1, fun E'' hE'' hsub ↦ ?_⟩, hE'S.2⟩
  have hE''S : E'' ∈ S := Finset.mem_filter.mpr ⟨hE'', hsub.trans hE'S.2⟩
  exact (Finset.eq_of_subset_of_card_le hsub (hmin E'' hE''S)).symm

/-- Bridge between `finsetMinimization` and `minimization` via `Finset.toSimpleHypergraph`. -/
theorem toSimpleHypergraph_finsetMinimization (H : Finset (Finset V)) :
    (finsetMinimization H).toSimpleHypergraph = minimization H.toSimpleHypergraph := by
  ext v
  · rfl
  · simp only [Finset.toSimpleHypergraph_edgeSet, mem_minimization_edgeSet_iff_subset]
    constructor
    · rintro ⟨E, hE, rfl⟩
      rw [mem_finsetMinimization_iff] at hE
      refine ⟨⟨E, hE.1, rfl⟩, ?_⟩
      rintro _ ⟨E', hE', rfl⟩ hsub
      exact congrArg (fun S : Finset V ↦ (S : Set V))
        (hE.2 E' hE' (Finset.coe_subset.mp hsub))
    · rintro ⟨⟨E, hE, rfl⟩, hmin⟩
      refine ⟨E, mem_finsetMinimization_iff.mpr ⟨hE, fun E' hE' hsub ↦ ?_⟩, rfl⟩
      exact Finset.coe_injective (hmin ⟨E', hE', rfl⟩ (Finset.coe_subset.mpr hsub))

/-- A subset `T : Finset V` is a transversal of `finsetMinimization H` if and only if `T` is a
transversal of `H`. -/
theorem isTransversal_finsetMinimization_iff {H : Finset (Finset V)} {T : Finset V} :
    (finsetMinimization H).IsTransversal T ↔ H.IsTransversal T := by
  simp only [Finset.isTransversal_iff]
  refine ⟨fun h E hE ↦ ?_, fun h E hE ↦ h E (finsetMinimization_subset H hE)⟩
  obtain ⟨E', hE', hsub⟩ := exists_mem_finsetMinimization_subset hE
  exact (h E' hE').mono (Finset.inter_subset_inter_left hsub)

/-- A subset `T : Finset V` is an inclusion-minimal transversal of `finsetMinimization H` if and
only if `T` is an inclusion-minimal transversal of `H`. -/
theorem isMinimalTransversal_finsetMinimization_iff {H : Finset (Finset V)} {T : Finset V} :
    (finsetMinimization H).IsMinimalTransversal T ↔ H.IsMinimalTransversal T := by
  simp only [Finset.isMinimalTransversal_iff, isTransversal_finsetMinimization_iff]

/-- **Transversal duality invariance (`Tr(min(H)) = Tr(H)`).** On a finite ground type `V`, the
transversal dual of `finsetMinimization H` equals the transversal dual of `H`. -/
@[simp]
theorem transversalDual_finsetMinimization_eq [Fintype V] (H : Finset (Finset V)) :
    (finsetMinimization H).transversalDual = H.transversalDual := by
  ext T
  simp only [Finset.mem_transversalDual_iff, isMinimalTransversal_finsetMinimization_iff]

end FinsetHypergraph

section Witnesses

private theorem nonSperner_minimization_example :
    ∃ H : Finset (Finset (Fin 3)),
      ¬ IsAntichain (· ⊆ ·) (H : Set (Finset (Fin 3))) ∧
      finsetMinimization H = {{0, 1}} ∧
      (finsetMinimization H).transversalDual = H.transversalDual := by
  let H : Finset (Finset (Fin 3)) := {{0, 1}, {0, 1, 2}}
  refine ⟨H, ?_, ?_, transversalDual_finsetMinimization_eq H⟩
  · intro hA
    have h1 : ({0, 1} : Finset (Fin 3)) ∈ (H : Set (Finset (Fin 3))) := by simp [H]
    have h2 : ({0, 1, 2} : Finset (Fin 3)) ∈ (H : Set (Finset (Fin 3))) := by simp [H]
    exact hA h1 h2 (by decide) (by decide)
  · decide

end Witnesses

end PaperLib.Hypergraph
