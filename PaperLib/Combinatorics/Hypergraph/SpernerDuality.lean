module

public import PaperLib.Combinatorics.Hypergraph.MinimalTransversal

/-!
# Complement, Transversal Duality, and Closure Operators on Finite Hypergraphs

This module develops complementation (`complFamily`), weak independent sets (`IsIndepFamily`,
`IsMaxIndepFamily`, `maxIndepFamily`), finite transversals and minimal transversals
(`IsTransversal`, `IsMinimalTransversal`, `transversalDual`), the bridge to `Hypergraph V` via
`toSimpleHypergraph`, the Sperner antichain involution theorem for `transversalDual`, elementwise
hitting-set lemmas, and intersection/union closure operators (`interClosure`, `unionClosure`) on
finite set families `H : Finset (Finset V)`.

## Main declarations

- `Finset.complFamily`, `Finset.mem_complFamily_iff`, `Finset.card_complFamily`,
  `Finset.complFamily_complFamily`, `Finset.isAntichain_complFamily_iff`: complement family
  operator `Hᶜ` and its involutive and antichain-preserving API.
- `Finset.IsIndepFamily`, `Finset.IsMaxIndepFamily`, `Finset.maxIndepFamily`: weak hypergraph
  independent sets (containing no hyperedge of `H`) and inclusion-maximal independent sets.
- `Finset.IsTransversal`, `Finset.IsMinimalTransversal`, `Finset.transversalDual`,
  `Finset.isAntichain_transversalDual`, `Finset.isAntichain_maxIndepFamily`,
  `Finset.exists_isMinimalTransversal_subset_of_isTransversal`,
  `Finset.isTransversal_iff_isIndepFamily_compl`,
  `Finset.transversalDual_complFamily_eq_maxIndepFamily`,
  `Finset.mem_complFamily_transversalDual_iff`: transversal duality `Hᵈ`, `Hᵈᶜ`, and `Hᶜᵈ`.
- `Finset.toSimpleHypergraph`, `Finset.transversalDual_eq_minimalVertexCoversFinset`: canonical
  embedding of `Finset (Finset V)` into `Hypergraph V` and identification of `H.transversalDual`
  with `H.toSimpleHypergraph.minimalVertexCoversFinset`.
- `Finset.transversalDual_transversalDual_of_isAntichain`,
  `Finset.transversalDual_transversalDual_eq_iff_isAntichain`,
  `Finset.transversalDual_compl_compl_transversalDual_of_isAntichain`,
  `Finset.compl_transversalDual_transversalDual_compl_of_isAntichain`,
  `Finset.exists_mem_transversalDual_mem_of_isAntichain`,
  `Finset.exists_mem_transversalDual_complFamily_notMem_of_isAntichain`: the Sperner
  transversal-duality involution theorem `Hᵈᵈ = H`, its `Hᵈᶜᶜᵈ = H` and `Hᶜᵈᵈᶜ = H`
  corollaries, and elementwise transversal existence on antichains.
- `Finset.unionClosure`, `Finset.interClosure`, `Finset.mem_unionClosure_iff`,
  `Finset.mem_interClosure_iff`, `Finset.empty_mem_unionClosure`,
  `Finset.univ_mem_interClosure`, `Finset.subset_unionClosure`, `Finset.subset_interClosure`,
  `Finset.union_mem_unionClosure`, `Finset.inter_mem_interClosure`,
  `Finset.mem_interClosure_iff_inf_filter_eq`: finite union and intersection closures.
- `Finset.isAntichain_sperner_pair_fin_three`, `Finset.transversalDual_sperner_pair_fin_three`,
  `Finset.transversalDual_transversalDual_sperner_pair_fin_three`,
  `Finset.not_isAntichain_chain_fin_three`,
  `Finset.transversalDual_transversalDual_ne_chain_fin_three`: positive and negative `[Nontrivial]`
  witnesses on `Fin 3`.

## References

* Kristóf Bérczi, Endre Boros, Kazuhisa Makino, *Hypergraph Horn functions*, arXiv:2301.05461
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace Finset

section ComplFamily

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The *complement family* `Hᶜ` of a finite hypergraph `H : Finset (Finset V)`, obtained by
replacing every hyperedge `E ∈ H` with its complement `Eᶜ` in `V`. -/
def complFamily (H : Finset (Finset V)) : Finset (Finset V) :=
  H.image (·ᶜ)

/-- Definitional unfolding of `Finset.complFamily`. -/
lemma complFamily_def (H : Finset (Finset V)) :
    H.complFamily = H.image (·ᶜ) := rfl

/-- Membership in `H.complFamily` is equivalent to membership of the complement in `H`. -/
@[simp, grind =]
theorem mem_complFamily_iff {H : Finset (Finset V)} {A : Finset V} :
    A ∈ H.complFamily ↔ Aᶜ ∈ H := by
  rw [complFamily_def, Finset.mem_image]
  exact ⟨fun ⟨E, hE, hEA⟩ ↦ hEA ▸ (compl_compl E).symm ▸ hE,
    fun hAc ↦ ⟨Aᶜ, hAc, compl_compl A⟩⟩

/-- The complement family of the empty family is empty. -/
@[simp]
theorem complFamily_empty : (∅ : Finset (Finset V)).complFamily = ∅ := by
  simp [complFamily_def]

/-- The complement family of a singleton `{E}` is `{Eᶜ}`. -/
@[simp]
theorem complFamily_singleton (E : Finset V) :
    ({E} : Finset (Finset V)).complFamily = {Eᶜ} := by
  simp [complFamily_def]

/-- Complementation preserves the number of hyperedges. -/
theorem card_complFamily (H : Finset (Finset V)) :
    H.complFamily.card = H.card :=
  Finset.card_image_of_injective H compl_injective

/-- Complementation is an involution on finite hypergraphs: `Hᶜᶜ = H`. -/
@[simp]
theorem complFamily_complFamily (H : Finset (Finset V)) :
    H.complFamily.complFamily = H := by
  ext A
  simp

/-- Complementation preserves the Sperner antichain property under inclusion. -/
theorem isAntichain_complFamily_iff {H : Finset (Finset V)} :
    IsAntichain (· ⊆ ·) (H.complFamily : Set (Finset V)) ↔
      IsAntichain (· ⊆ ·) (H : Set (Finset V)) := by
  constructor
  · intro hc A hA B hB hne hsub
    exact hc (mem_complFamily_iff.mpr (by simpa using hB))
      (mem_complFamily_iff.mpr (by simpa using hA))
      (compl_injective.ne hne.symm) (compl_subset_compl.mpr hsub)
  · intro h A hA B hB hne hsub
    rw [Finset.mem_coe, mem_complFamily_iff] at hA hB
    exact h hB hA (fun heq ↦ hne (compl_injective heq).symm) (compl_subset_compl.mpr hsub)

end ComplFamily

section IndepAndHypergraph

variable {V : Type*}

/-- A subset `I : Finset V` is *independent* with respect to `H : Finset (Finset V)` if `I`
contains no hyperedge `E ∈ H`. -/
def IsIndepFamily (H : Finset (Finset V)) (I : Finset V) : Prop :=
  ∀ E ∈ H, ¬ E ⊆ I

/-- Definitional unfolding of `Finset.IsIndepFamily`. -/
lemma isIndepFamily_def (H : Finset (Finset V)) (I : Finset V) :
    H.IsIndepFamily I ↔ ∀ E ∈ H, ¬ E ⊆ I := Iff.rfl

/-- Characterization of `Finset.IsIndepFamily` via containment of no hyperedge of `H`. -/
@[grind =]
theorem isIndepFamily_iff {H : Finset (Finset V)} {I : Finset V} :
    H.IsIndepFamily I ↔ ∀ E ∈ H, ¬ E ⊆ I := Iff.rfl

/-- Downward closure of independent sets under inclusion. -/
theorem IsIndepFamily.anti {H : Finset (Finset V)} {I' I : Finset V}
    (hsub : I' ⊆ I) (hI : H.IsIndepFamily I) : H.IsIndepFamily I' :=
  fun E hE hEI' ↦ hI E hE (hEI'.trans hsub)

/-- A subset `I : Finset V` is an *inclusion-maximal independent set* with respect to `H` if it
is independent and no strict superset of `I` is independent. -/
def IsMaxIndepFamily (H : Finset (Finset V)) (I : Finset V) : Prop :=
  H.IsIndepFamily I ∧ ∀ I' : Finset V, I ⊂ I' → ¬ H.IsIndepFamily I'

/-- Definitional unfolding of `Finset.IsMaxIndepFamily`. -/
lemma isMaxIndepFamily_def (H : Finset (Finset V)) (I : Finset V) :
    H.IsMaxIndepFamily I ↔ H.IsIndepFamily I ∧ ∀ I' : Finset V, I ⊂ I' → ¬ H.IsIndepFamily I' :=
  Iff.rfl

/-- Characterization of `Finset.IsMaxIndepFamily`. -/
@[grind =]
theorem isMaxIndepFamily_iff {H : Finset (Finset V)} {I : Finset V} :
    H.IsMaxIndepFamily I ↔ H.IsIndepFamily I ∧ ∀ I' : Finset V, I ⊂ I' → ¬ H.IsIndepFamily I' :=
  Iff.rfl

/-- Every inclusion-maximal independent set is independent. -/
theorem IsMaxIndepFamily.isIndepFamily {H : Finset (Finset V)} {I : Finset V}
    (hI : H.IsMaxIndepFamily I) : H.IsIndepFamily I :=
  hI.1

/-- The simple hypergraph `Hypergraph V` associated with a finite hyperedge family
`H : Finset (Finset V)`, having vertex set `Set.univ` and coerced hyperedges. -/
def toSimpleHypergraph (H : Finset (Finset V)) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e | ∃ E ∈ H, (E : Set V) = e}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

/-- The vertex set of `H.toSimpleHypergraph` is `Set.univ`. -/
@[simp]
theorem toSimpleHypergraph_vertexSet (H : Finset (Finset V)) :
    H.toSimpleHypergraph.vertexSet = Set.univ := rfl

/-- The hyperedge set of `H.toSimpleHypergraph` consists of the coerced elements of `H`. -/
theorem toSimpleHypergraph_edgeSet (H : Finset (Finset V)) :
    H.toSimpleHypergraph.edgeSet = {e | ∃ E ∈ H, (E : Set V) = e} := rfl

/-- A coerced finset `(E : Set V)` is a hyperedge of `H.toSimpleHypergraph` if and only if
`E ∈ H`. -/
@[simp, grind =]
theorem coe_mem_edgeSet_toSimpleHypergraph_iff {H : Finset (Finset V)} {E : Finset V} :
    (E : Set V) ∈ H.toSimpleHypergraph.edgeSet ↔ E ∈ H := by
  rw [toSimpleHypergraph_edgeSet]
  exact ⟨fun ⟨F, hF, hFE⟩ ↦ Finset.coe_injective hFE ▸ hF, fun hE ↦ ⟨E, hE, rfl⟩⟩

end IndepAndHypergraph

section MaxIndepFamily

variable {V : Type*} [Fintype V]

/-- The finite family of all inclusion-maximal independent sets of `H : Finset (Finset V)`. -/
noncomputable def maxIndepFamily (H : Finset (Finset V)) : Finset (Finset V) :=
  @Finset.filter (Finset V) H.IsMaxIndepFamily (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Finset.maxIndepFamily`. -/
lemma maxIndepFamily_def (H : Finset (Finset V)) :
    H.maxIndepFamily =
      @Finset.filter (Finset V) H.IsMaxIndepFamily (Classical.decPred _) Finset.univ := rfl

/-- Membership in `H.maxIndepFamily` is equivalent to `H.IsMaxIndepFamily`. -/
@[simp, grind =]
theorem mem_maxIndepFamily_iff {H : Finset (Finset V)} {I : Finset V} :
    I ∈ H.maxIndepFamily ↔ H.IsMaxIndepFamily I := by
  simp [maxIndepFamily_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- The family `H.maxIndepFamily` of maximal independent sets is an antichain under inclusion. -/
theorem isAntichain_maxIndepFamily (H : Finset (Finset V)) :
    IsAntichain (· ⊆ ·) (H.maxIndepFamily : Set (Finset V)) := by
  intro I₁ hI₁ I₂ hI₂ hne hsub
  rw [Finset.mem_coe, mem_maxIndepFamily_iff] at hI₁ hI₂
  exact hI₁.2 I₂ (hsub.ssubset_of_ne hne) hI₂.1

end MaxIndepFamily

section Transversal

variable {V : Type*} [DecidableEq V]

/-- A subset `T : Finset V` is a *transversal* (or *hitting set*) of `H : Finset (Finset V)` if
`T` intersects every hyperedge `E ∈ H`. -/
def IsTransversal (H : Finset (Finset V)) (T : Finset V) : Prop :=
  ∀ E ∈ H, (T ∩ E).Nonempty

/-- Definitional unfolding of `Finset.IsTransversal`. -/
lemma isTransversal_def (H : Finset (Finset V)) (T : Finset V) :
    H.IsTransversal T ↔ ∀ E ∈ H, (T ∩ E).Nonempty := Iff.rfl

/-- Characterization of `Finset.IsTransversal`. -/
@[grind =]
theorem isTransversal_iff {H : Finset (Finset V)} {T : Finset V} :
    H.IsTransversal T ↔ ∀ E ∈ H, (T ∩ E).Nonempty := Iff.rfl

/-- Upward closure of transversals under inclusion. -/
theorem IsTransversal.mono {H : Finset (Finset V)} {T T' : Finset V}
    (hsub : T ⊆ T') (hT : H.IsTransversal T) : H.IsTransversal T' :=
  fun E hE ↦ (hT E hE).mono (Finset.inter_subset_inter hsub Subset.rfl)

/-- A subset `T : Finset V` is an *inclusion-minimal transversal* of `H : Finset (Finset V)` if
`T` is a transversal of `H` and no strict subset of `T` is a transversal of `H`. -/
def IsMinimalTransversal (H : Finset (Finset V)) (T : Finset V) : Prop :=
  H.IsTransversal T ∧ ∀ T' : Finset V, T' ⊂ T → ¬ H.IsTransversal T'

/-- Definitional unfolding of `Finset.IsMinimalTransversal`. -/
lemma isMinimalTransversal_def (H : Finset (Finset V)) (T : Finset V) :
    H.IsMinimalTransversal T ↔
      H.IsTransversal T ∧ ∀ T' : Finset V, T' ⊂ T → ¬ H.IsTransversal T' := Iff.rfl

/-- Characterization of `Finset.IsMinimalTransversal`. -/
@[grind =]
theorem isMinimalTransversal_iff {H : Finset (Finset V)} {T : Finset V} :
    H.IsMinimalTransversal T ↔
      H.IsTransversal T ∧ ∀ T' : Finset V, T' ⊂ T → ¬ H.IsTransversal T' := Iff.rfl

/-- Every inclusion-minimal transversal of `H` is a transversal of `H`. -/
theorem IsMinimalTransversal.isTransversal {H : Finset (Finset V)} {T : Finset V}
    (hT : H.IsMinimalTransversal T) : H.IsTransversal T :=
  hT.1

/-- Every transversal `T` of `H` contains an inclusion-minimal transversal `T' ⊆ T` of `H`. -/
theorem exists_isMinimalTransversal_subset_of_isTransversal {H : Finset (Finset V)}
    {T : Finset V} (hT : H.IsTransversal T) :
    ∃ T' ⊆ T, H.IsMinimalTransversal T' := by
  classical
  let S : Finset (Finset V) := T.powerset.filter H.IsTransversal
  have hSne : S.Nonempty := ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hT⟩⟩
  obtain ⟨T', hT'S, hT'min⟩ := S.exists_min_image Finset.card hSne
  rw [Finset.mem_filter, Finset.mem_powerset] at hT'S
  refine ⟨T', hT'S.1, hT'S.2, fun T'' hssub hT'' ↦ ?_⟩
  have hT''S : T'' ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hssub.subset.trans hT'S.1), hT''⟩
  exact Nat.not_lt_of_ge (hT'min T'' hT''S) (Finset.card_lt_card hssub)

/-- Vertex covers of `H.toSimpleHypergraph` coerced from `Finset V` coincide with transversals of
`H`. -/
theorem isVertexCover_toSimpleHypergraph_iff {H : Finset (Finset V)} {T : Finset V} :
    H.toSimpleHypergraph.IsVertexCover (T : Set V) ↔ H.IsTransversal T := by
  rw [Hypergraph.isVertexCover_iff, isTransversal_iff]
  constructor
  · intro h E hE
    obtain ⟨x, hxE, hxT⟩ := h (E : Set V) (coe_mem_edgeSet_toSimpleHypergraph_iff.mpr hE)
    exact ⟨x, Finset.mem_inter.mpr ⟨hxT, hxE⟩⟩
  · rintro h e ⟨E, hE, rfl⟩
    obtain ⟨x, hx⟩ := h E hE
    rw [Finset.mem_inter] at hx
    exact ⟨x, hx.2, hx.1⟩

/-- Inclusion-minimal vertex covers of `H.toSimpleHypergraph` coerced from `Finset V` coincide
with inclusion-minimal transversals of `H`. -/
theorem isMinimalVertexCover_toSimpleHypergraph_iff {H : Finset (Finset V)} {T : Finset V} :
    H.toSimpleHypergraph.IsMinimalVertexCover (T : Set V) ↔ H.IsMinimalTransversal T := by
  classical
  rw [Hypergraph.isMinimalVertexCover_iff, isVertexCover_toSimpleHypergraph_iff,
    isMinimalTransversal_iff]
  refine and_congr_right fun _ ↦ ⟨fun h T' hssub hT' ↦ ?_, fun h S hS hST ↦ ?_⟩
  · have hEq : (T : Set V) = (T' : Set V) :=
      h (isVertexCover_toSimpleHypergraph_iff.mpr hT') (Finset.coe_subset.mpr hssub.subset)
    exact hssub.ne (Finset.coe_injective hEq).symm
  · let T' : Finset V := T.filter (· ∈ S)
    have hT'coe : (T' : Set V) = S := by
      ext x
      simp only [T', Finset.coe_filter, Set.mem_ofPred_eq]
      exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨hST hx, hx⟩⟩
    have hT'sub : T' ⊆ T := Finset.filter_subset _ _
    have hT'tr : H.IsTransversal T' :=
      isVertexCover_toSimpleHypergraph_iff.mp (hT'coe.symm ▸ hS)
    by_contra hne
    have hssub : T' ⊂ T := hT'sub.ssubset_of_ne fun heq ↦ hne (by rw [← hT'coe, heq])
    exact h T' hssub hT'tr

end Transversal

section TransversalDuality

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The *transversal dual* (or *blocker*) `Hᵈ` of `H : Finset (Finset V)`, consisting of all
inclusion-minimal transversals of `H`. -/
noncomputable def transversalDual (H : Finset (Finset V)) : Finset (Finset V) :=
  @Finset.filter (Finset V) H.IsMinimalTransversal (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `Finset.transversalDual`. -/
lemma transversalDual_def (H : Finset (Finset V)) :
    H.transversalDual =
      @Finset.filter (Finset V) H.IsMinimalTransversal (Classical.decPred _) Finset.univ := rfl

/-- Membership in `H.transversalDual` is equivalent to `H.IsMinimalTransversal`. -/
@[simp, grind =]
theorem mem_transversalDual_iff {H : Finset (Finset V)} {T : Finset V} :
    T ∈ H.transversalDual ↔ H.IsMinimalTransversal T := by
  simp [transversalDual_def, @Finset.mem_filter _ _ (Classical.decPred _)]

/-- The transversal dual `H.transversalDual` is an antichain under inclusion. -/
theorem isAntichain_transversalDual (H : Finset (Finset V)) :
    IsAntichain (· ⊆ ·) (H.transversalDual : Set (Finset V)) := by
  intro T₁ hT₁ T₂ hT₂ hne hsub
  rw [Finset.mem_coe, mem_transversalDual_iff] at hT₁ hT₂
  exact hT₂.2 T₁ (hsub.ssubset_of_ne hne) hT₁.1

/-- A subset `T : Finset V` is a transversal of `H` if and only if its complement `Tᶜ` is an
independent set of `H`. -/
theorem isTransversal_iff_isIndepFamily_compl {H : Finset (Finset V)} {T : Finset V} :
    H.IsTransversal T ↔ H.IsIndepFamily Tᶜ := by
  rw [isTransversal_iff, isIndepFamily_iff]
  refine forall₂_congr fun E _ ↦ ?_
  rw [← Finset.ne_empty_iff_nonempty, Finset.inter_comm]
  constructor
  · intro hne hsub
    apply hne
    ext x
    simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
    intro hxE hxT
    exact (Finset.mem_compl.mp (hsub hxE)) hxT
  · intro hnot hemp
    apply hnot
    intro x hxE
    rw [Finset.mem_compl]
    intro hxT
    have hx : x ∈ E ∩ T := Finset.mem_inter.mpr ⟨hxE, hxT⟩
    rw [hemp] at hx
    exact Finset.notMem_empty x hx

/-- A subset `T : Finset V` is an inclusion-minimal transversal of `H` if and only if its
complement `Tᶜ` is an inclusion-maximal independent set of `H`. -/
theorem isMinimalTransversal_iff_isMaxIndepFamily_compl {H : Finset (Finset V)} {T : Finset V} :
    H.IsMinimalTransversal T ↔ H.IsMaxIndepFamily Tᶜ := by
  rw [isMinimalTransversal_iff, isMaxIndepFamily_iff, isTransversal_iff_isIndepFamily_compl]
  refine and_congr_right fun _ ↦ ⟨fun h I' hssub ↦ ?_, fun h T' hssub ↦ ?_⟩
  · have hT' : I'ᶜ ⊂ T := by
      simpa using compl_ssubset_compl.mpr hssub
    simpa [isTransversal_iff_isIndepFamily_compl] using h I'ᶜ hT'
  · have hI' : Tᶜ ⊂ T'ᶜ := compl_ssubset_compl.mpr hssub
    exact (isTransversal_iff_isIndepFamily_compl).not.mpr (h T'ᶜ hI')

/-- Complementing the transversal dual yields the maximal independent sets: `Hᵈᶜ = MaxInd(H)`. -/
theorem transversalDual_complFamily_eq_maxIndepFamily (H : Finset (Finset V)) :
    H.transversalDual.complFamily = H.maxIndepFamily := by
  ext I
  rw [mem_complFamily_iff, mem_transversalDual_iff, mem_maxIndepFamily_iff,
    isMinimalTransversal_iff_isMaxIndepFamily_compl, compl_compl]

/-- Characterization of `Hᶜᵈ`: a set `S` is a minimal transversal of `Hᶜ` if and only if `S` is
contained in no hyperedge of `H` while every strict subset of `S` is contained in some hyperedge
of `H`. -/
theorem mem_complFamily_transversalDual_iff {H : Finset (Finset V)} {S : Finset V} :
    S ∈ H.complFamily.transversalDual ↔
      (∀ E ∈ H, ¬ S ⊆ E) ∧ ∀ S' ⊂ S, ∃ E ∈ H, S' ⊆ E := by
  rw [mem_transversalDual_iff, isMinimalTransversal_iff]
  have htr : ∀ X : Finset V, H.complFamily.IsTransversal X ↔ ∀ E ∈ H, ¬ X ⊆ E := by
    intro X
    rw [isTransversal_iff]
    constructor
    · intro h E hE hXE
      obtain ⟨x, hx⟩ := h Eᶜ (mem_complFamily_iff.mpr (by simpa using hE))
      rw [Finset.mem_inter, Finset.mem_compl] at hx
      exact hx.2 (hXE hx.1)
    · intro h F hF
      rw [mem_complFamily_iff] at hF
      by_contra hemp
      apply h Fᶜ hF
      intro x hxX
      by_contra hxFc
      have hxF : x ∈ F := by simpa using hxFc
      exact hemp ⟨x, Finset.mem_inter.mpr ⟨hxX, hxF⟩⟩
  rw [htr S]
  refine and_congr_right fun _ ↦ ?_
  simp only [htr, not_forall, not_not, exists_prop]

/-- Identification of `H.transversalDual` with `H.toSimpleHypergraph.minimalVertexCoversFinset`. -/
theorem transversalDual_eq_minimalVertexCoversFinset (H : Finset (Finset V)) :
    H.transversalDual = H.toSimpleHypergraph.minimalVertexCoversFinset := by
  ext T
  rw [mem_transversalDual_iff, Hypergraph.mem_minimalVertexCoversFinset_iff,
    isMinimalVertexCover_toSimpleHypergraph_iff]

/-- The transversal dual of the empty hypergraph is `{∅}`. -/
@[simp]
theorem transversalDual_empty : (∅ : Finset (Finset V)).transversalDual = {∅} := by
  ext T
  rw [mem_transversalDual_iff, isMinimalTransversal_iff, Finset.mem_singleton]
  have hall : ∀ X : Finset V, (∅ : Finset (Finset V)).IsTransversal X := fun _ _ hE ↦
    False.elim (Finset.notMem_empty _ hE)
  refine ⟨fun ⟨_, hmin⟩ ↦ ?_, fun hT ↦ ⟨hall T, fun T' hssub _ ↦ ?_⟩⟩
  · by_contra hne
    exact hmin ∅ (Finset.empty_ssubset.mpr (Finset.ne_empty_iff_nonempty.mp hne)) (hall ∅)
  · subst hT
    exact Finset.not_ssubset_empty T' hssub

/-- The transversal dual of `{∅}` is `∅`. -/
@[simp]
theorem transversalDual_singleton_empty : ({∅} : Finset (Finset V)).transversalDual = ∅ := by
  ext T
  simp only [mem_transversalDual_iff, isMinimalTransversal_iff, isTransversal_iff,
    Finset.mem_singleton, forall_eq, Finset.inter_empty, Finset.not_nonempty_empty, false_and,
    Finset.notMem_empty]

/-- For every finite hypergraph `H`, the double transversal dual `Hᵈᵈ` is contained in `H`. -/
theorem transversalDual_transversalDual_subset (H : Finset (Finset V)) :
    H.transversalDual.transversalDual ⊆ H := by
  intro A hA
  rw [mem_transversalDual_iff, isMinimalTransversal_iff] at hA
  by_contra hAnH
  by_cases hex : ∃ E ∈ H, E ⊆ A
  · obtain ⟨E, hEH, hEA⟩ := hex
    have hEssub : E ⊂ A := hEA.ssubset_of_ne fun hEq ↦ hAnH (hEq ▸ hEH)
    have hEtr : H.transversalDual.IsTransversal E := by
      intro T hT
      rw [mem_transversalDual_iff] at hT
      rw [Finset.inter_comm]
      exact hT.1 E hEH
    exact hA.2 E hEssub hEtr
  · push Not at hex
    have hAc : H.IsTransversal Aᶜ := isTransversal_iff_isIndepFamily_compl.mpr
      (by simpa [isIndepFamily_iff] using hex)
    obtain ⟨T, hTAc, hTmin⟩ := exists_isMinimalTransversal_subset_of_isTransversal hAc
    have hTmem : T ∈ H.transversalDual := mem_transversalDual_iff.mpr hTmin
    obtain ⟨x, hx⟩ := hA.1 T hTmem
    rw [Finset.mem_inter] at hx
    exact (Finset.mem_compl.mp (hTAc hx.2)) hx.1

/-- **Sperner involution theorem.** If `H : Finset (Finset V)` is an antichain under inclusion,
then `H.transversalDual.transversalDual = H`. -/
theorem transversalDual_transversalDual_of_isAntichain {H : Finset (Finset V)}
    (hH : IsAntichain (· ⊆ ·) (H : Set (Finset V))) :
    H.transversalDual.transversalDual = H := by
  refine Finset.Subset.antisymm (transversalDual_transversalDual_subset H) fun E hEH ↦ ?_
  rw [mem_transversalDual_iff, isMinimalTransversal_iff]
  refine ⟨fun T hT ↦ ?_, fun E' hssub hE'tr ↦ ?_⟩
  · rw [mem_transversalDual_iff] at hT
    rw [Finset.inter_comm]
    exact hT.1 E hEH
  · have hE'c : H.IsTransversal E'ᶜ := by
      rw [isTransversal_iff_isIndepFamily_compl, compl_compl, isIndepFamily_iff]
      intro F hFH hFE'
      have hFE : F ⊆ E := hFE'.trans hssub.subset
      have hEq : F = E := hH.eq hFH hEH hFE
      exact hssub.not_subset (hEq ▸ hFE')
    obtain ⟨T, hTE'c, hTmin⟩ := exists_isMinimalTransversal_subset_of_isTransversal hE'c
    obtain ⟨x, hx⟩ := hE'tr T (mem_transversalDual_iff.mpr hTmin)
    rw [Finset.mem_inter] at hx
    exact (Finset.mem_compl.mp (hTE'c hx.2)) hx.1

/-- The double transversal dual equals `H` if and only if `H` is a Sperner antichain under
inclusion. -/
theorem transversalDual_transversalDual_eq_iff_isAntichain {H : Finset (Finset V)} :
    H.transversalDual.transversalDual = H ↔ IsAntichain (· ⊆ ·) (H : Set (Finset V)) :=
  ⟨fun hEq ↦ hEq ▸ isAntichain_transversalDual H.transversalDual,
    transversalDual_transversalDual_of_isAntichain⟩

/-- For any Sperner antichain `H`, `(Hᵈᶜ)ᶜᵈ = H` (`Hᵈᶜᶜᵈ = H`). -/
theorem transversalDual_compl_compl_transversalDual_of_isAntichain {H : Finset (Finset V)}
    (hH : IsAntichain (· ⊆ ·) (H : Set (Finset V))) :
    H.transversalDual.complFamily.complFamily.transversalDual = H := by
  rw [complFamily_complFamily, transversalDual_transversalDual_of_isAntichain hH]

/-- For any Sperner antichain `H`, `((Hᶜ)ᵈ)ᵈᶜ = H` (`Hᶜᵈᵈᶜ = H`). -/
theorem compl_transversalDual_transversalDual_compl_of_isAntichain {H : Finset (Finset V)}
    (hH : IsAntichain (· ⊆ ·) (H : Set (Finset V))) :
    H.complFamily.transversalDual.transversalDual.complFamily = H := by
  rw [transversalDual_transversalDual_of_isAntichain (isAntichain_complFamily_iff.mpr hH),
    complFamily_complFamily]

/-- **Elementwise transversal hitting lemma.** On a Sperner antichain `F`, for any hyperedge
`B ∈ F` and any vertex `u ∈ B`, there exists a minimal transversal `K ∈ F.transversalDual`
containing `u`. -/
theorem exists_mem_transversalDual_mem_of_isAntichain {F : Finset (Finset V)}
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset V))) {B : Finset V} (hB : B ∈ F) {u : V}
    (hu : u ∈ B) :
    ∃ K ∈ F.transversalDual, u ∈ K := by
  have htr : F.IsTransversal (Bᶜ ∪ {u}) := by
    intro E hE
    by_cases hEB : E = B
    · subst hEB
      exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self u), hu⟩⟩
    · have hnot : ¬ E ⊆ B := fun hsub ↦ hEB (hF.eq hE hB hsub)
      rw [Finset.not_subset] at hnot
      obtain ⟨x, hxE, hxB⟩ := hnot
      exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_union_left _ (Finset.mem_compl.mpr hxB), hxE⟩⟩
  obtain ⟨K, hKsub, hKmin⟩ := exists_isMinimalTransversal_subset_of_isTransversal htr
  refine ⟨K, mem_transversalDual_iff.mpr hKmin, ?_⟩
  obtain ⟨x, hx⟩ := hKmin.1 B hB
  rw [Finset.mem_inter] at hx
  rcases Finset.mem_union.mp (hKsub hx.1) with hxc | hxu
  · exact absurd hx.2 (Finset.mem_compl.mp hxc)
  · rw [Finset.mem_singleton] at hxu
    exact hxu ▸ hx.1

/-- On a Sperner antichain `F`, for any hyperedge `B ∈ F` and any vertex `u ∈ B`, there exists a
maximal independent set `T ∈ F.transversalDual.complFamily` avoiding `u`. -/
theorem exists_mem_transversalDual_complFamily_notMem_of_isAntichain {F : Finset (Finset V)}
    (hF : IsAntichain (· ⊆ ·) (F : Set (Finset V))) {B : Finset V} (hB : B ∈ F) {u : V}
    (hu : u ∈ B) :
    ∃ T ∈ F.transversalDual.complFamily, u ∉ T := by
  obtain ⟨K, hK, huK⟩ := exists_mem_transversalDual_mem_of_isAntichain hF hB hu
  refine ⟨Kᶜ, mem_complFamily_iff.mpr (by simpa using hK), ?_⟩
  simpa using huK

end TransversalDuality

section UnionClosure

variable {V : Type*} [DecidableEq V]

/-- The *union closure* `H^∪` of a finite family `H : Finset (Finset V)`, consisting of all finite
unions of subfamilies of `H` (including `∅` as the empty union). -/
def unionClosure (H : Finset (Finset V)) : Finset (Finset V) :=
  H.powerset.image (fun F ↦ F.sup id)

/-- Definitional unfolding of `Finset.unionClosure`. -/
lemma unionClosure_def (H : Finset (Finset V)) :
    H.unionClosure = H.powerset.image (fun F ↦ F.sup id) := rfl

/-- Membership in `H.unionClosure` means being the union of a subfamily `F ⊆ H`. -/
@[simp, grind =]
theorem mem_unionClosure_iff {H : Finset (Finset V)} {S : Finset V} :
    S ∈ H.unionClosure ↔ ∃ F ⊆ H, F.sup id = S := by
  simp [unionClosure_def]

/-- The empty set belongs to `H.unionClosure` (as the empty union). -/
theorem empty_mem_unionClosure (H : Finset (Finset V)) : ∅ ∈ H.unionClosure :=
  mem_unionClosure_iff.mpr ⟨∅, Finset.empty_subset H, Finset.sup_empty⟩

/-- Every hyperedge of `H` belongs to `H.unionClosure`. -/
theorem subset_unionClosure (H : Finset (Finset V)) : H ⊆ H.unionClosure := fun E hE ↦
  mem_unionClosure_iff.mpr ⟨{E}, Finset.singleton_subset_iff.mpr hE, Finset.sup_singleton⟩

/-- `H.unionClosure` is closed under binary union. -/
theorem union_mem_unionClosure {H : Finset (Finset V)} {S₁ S₂ : Finset V}
    (h₁ : S₁ ∈ H.unionClosure) (h₂ : S₂ ∈ H.unionClosure) : S₁ ∪ S₂ ∈ H.unionClosure := by
  rw [mem_unionClosure_iff] at h₁ h₂ ⊢
  obtain ⟨F₁, hF₁, rfl⟩ := h₁
  obtain ⟨F₂, hF₂, rfl⟩ := h₂
  refine ⟨F₁ ∪ F₂, Finset.union_subset hF₁ hF₂, ?_⟩
  exact Finset.sup_union

/-- `S` belongs to `H.unionClosure` if and only if `S` equals the union of all hyperedges in `H`
contained in `S`. -/
theorem mem_unionClosure_iff_sup_filter_eq {H : Finset (Finset V)} {S : Finset V} :
    S ∈ H.unionClosure ↔ (H.filter (fun E ↦ E ⊆ S)).sup id = S := by
  constructor
  · intro hS
    obtain ⟨F, hFH, rfl⟩ := mem_unionClosure_iff.mp hS
    refine Finset.Subset.antisymm ?_ ?_
    · refine Finset.sup_le fun E hE ↦ ?_
      exact (Finset.mem_filter.mp hE).2
    · refine Finset.sup_mono fun E hEF ↦ Finset.mem_filter.mpr ⟨hFH hEF, ?_⟩
      exact Finset.le_sup (f := id) hEF
  · intro hEq
    exact mem_unionClosure_iff.mpr ⟨H.filter (fun E ↦ E ⊆ S), Finset.filter_subset _ _, hEq⟩

end UnionClosure

section InterClosure

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The *intersection closure* `H^∩` of a finite family `H : Finset (Finset V)`, consisting of all
finite intersections of subfamilies of `H` (including `Finset.univ` as the empty intersection). -/
def interClosure (H : Finset (Finset V)) : Finset (Finset V) :=
  H.powerset.image (fun F ↦ F.inf id)

/-- Definitional unfolding of `Finset.interClosure`. -/
lemma interClosure_def (H : Finset (Finset V)) :
    H.interClosure = H.powerset.image (fun F ↦ F.inf id) := rfl

/-- Membership in `H.interClosure` means being the intersection of a subfamily `F ⊆ H`. -/
@[simp, grind =]
theorem mem_interClosure_iff {H : Finset (Finset V)} {S : Finset V} :
    S ∈ H.interClosure ↔ ∃ F ⊆ H, F.inf id = S := by
  simp [interClosure_def]

/-- The ambient vertex set `Finset.univ` belongs to `H.interClosure` (as the empty intersection).
-/
theorem univ_mem_interClosure (H : Finset (Finset V)) : Finset.univ ∈ H.interClosure :=
  mem_interClosure_iff.mpr ⟨∅, Finset.empty_subset H, Finset.inf_empty⟩

/-- Every hyperedge of `H` belongs to `H.interClosure`. -/
theorem subset_interClosure (H : Finset (Finset V)) : H ⊆ H.interClosure := fun E hE ↦
  mem_interClosure_iff.mpr ⟨{E}, Finset.singleton_subset_iff.mpr hE, Finset.inf_singleton⟩

/-- `H.interClosure` is closed under binary intersection. -/
theorem inter_mem_interClosure {H : Finset (Finset V)} {S₁ S₂ : Finset V}
    (h₁ : S₁ ∈ H.interClosure) (h₂ : S₂ ∈ H.interClosure) : S₁ ∩ S₂ ∈ H.interClosure := by
  rw [mem_interClosure_iff] at h₁ h₂ ⊢
  obtain ⟨F₁, hF₁, rfl⟩ := h₁
  obtain ⟨F₂, hF₂, rfl⟩ := h₂
  refine ⟨F₁ ∪ F₂, Finset.union_subset hF₁ hF₂, ?_⟩
  exact Finset.inf_union

/-- `S` belongs to `H.interClosure` if and only if `S` equals the intersection of all hyperedges
in `H` containing `S`. -/
theorem mem_interClosure_iff_inf_filter_eq {H : Finset (Finset V)} {S : Finset V} :
    S ∈ H.interClosure ↔ (H.filter (fun E ↦ S ⊆ E)).inf id = S := by
  constructor
  · intro hS
    obtain ⟨F, hFH, rfl⟩ := mem_interClosure_iff.mp hS
    refine Finset.Subset.antisymm ?_ ?_
    · refine Finset.inf_mono fun E hEF ↦ Finset.mem_filter.mpr ⟨hFH hEF, ?_⟩
      exact Finset.inf_le hEF
    · refine Finset.le_inf fun E hE ↦ ?_
      exact (Finset.mem_filter.mp hE).2
  · intro hEq
    exact mem_interClosure_iff.mpr ⟨H.filter (fun E ↦ S ⊆ E), Finset.filter_subset _ _, hEq⟩

/-- Complementing the intersection closure of `H` gives the union closure of `H.complFamily`. -/
theorem complFamily_interClosure (H : Finset (Finset V)) :
    H.interClosure.complFamily = H.complFamily.unionClosure := by
  ext S
  rw [mem_complFamily_iff, mem_interClosure_iff, mem_unionClosure_iff]
  constructor
  · rintro ⟨F, hFH, hFinf⟩
    refine ⟨F.complFamily, ?_, ?_⟩
    · intro A hA
      rw [mem_complFamily_iff] at hA
      exact mem_complFamily_iff.mpr (hFH hA)
    · rw [complFamily_def, Finset.sup_image]
      have hcomp : (F.inf id)ᶜ = S := by
        rw [hFinf, compl_compl]
      rw [← hcomp, Finset.compl_inf F id]
      rfl
  · rintro ⟨G, hGc, hGsup⟩
    refine ⟨G.complFamily, ?_, ?_⟩
    · intro E hE
      rw [mem_complFamily_iff] at hE
      simpa using mem_complFamily_iff.mp (hGc hE)
    · rw [complFamily_def, Finset.inf_image]
      rw [← hGsup, Finset.compl_sup G id]
      rfl

/-- Complementing the union closure of `H` gives the intersection closure of `H.complFamily`. -/
theorem complFamily_unionClosure (H : Finset (Finset V)) :
    H.unionClosure.complFamily = H.complFamily.interClosure := by
  have h := complFamily_interClosure H.complFamily
  rw [complFamily_complFamily] at h
  exact (congrArg complFamily h).symm.trans (complFamily_complFamily _)

end InterClosure

section SpernerWitnesses

private lemma isTransversal_sperner_pair_fin_three_iff (T : Finset (Fin 3)) :
    ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))).IsTransversal T ↔
      (1 : Fin 3) ∈ T ∨ ((0 : Fin 3) ∈ T ∧ (2 : Fin 3) ∈ T) := by
  rw [isTransversal_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq,
    Finset.Nonempty, Finset.mem_inter]
  constructor
  · rintro ⟨⟨x, hxT, hx01⟩, ⟨y, hyT, hy12⟩⟩
    rcases hx01 with rfl | rfl
    · rcases hy12 with rfl | rfl
      · exact Or.inl hyT
      · exact Or.inr ⟨hxT, hyT⟩
    · exact Or.inl hxT
  · rintro (h1 | ⟨h0, h2⟩)
    · exact ⟨⟨1, h1, by simp⟩, ⟨1, h1, by simp⟩⟩
    · exact ⟨⟨0, h0, by simp⟩, ⟨2, h2, by simp⟩⟩

/-- Positive `[Nontrivial]` witness on `Fin 3`: the hypergraph `{{0, 1}, {1, 2}}` is a Sperner
antichain under inclusion. -/
theorem isAntichain_sperner_pair_fin_three :
    IsAntichain (· ⊆ ·) (({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))) := by
  intro A hA B hB hne hsub
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact hne rfl
  · have h0 : (0 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)) := hsub (by simp)
    simp at h0
  · have h2 : (2 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) := hsub (by simp)
    simp at h2
  · exact hne rfl

/-- Explicit transversal dual of `{{0, 1}, {1, 2}}` on `Fin 3`: `{{1}, {0, 2}}`. -/
theorem transversalDual_sperner_pair_fin_three :
    ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))).transversalDual = {{1}, {0, 2}} := by
  ext T
  rw [mem_transversalDual_iff, isMinimalTransversal_iff,
    isTransversal_sperner_pair_fin_three_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h1 | ⟨h0, h2⟩, hmin⟩
    · refine Or.inl (Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr h1))
      by_contra hnsub
      have hssub : ({1} : Finset (Fin 3)) ⊂ T :=
        (Finset.singleton_subset_iff.mpr h1).ssubset_of_ne fun heq ↦ hnsub (heq ▸ Subset.rfl)
      exact hmin {1} hssub ((isTransversal_sperner_pair_fin_three_iff {1}).mpr (Or.inl (by simp)))
    · refine Or.inr (Finset.Subset.antisymm ?_ ?_)
      · by_contra hnsub
        have hsub : ({0, 2} : Finset (Fin 3)) ⊆ T := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx2
          · exact h0
          · rw [Finset.mem_singleton] at hx2
            exact hx2 ▸ h2
        have hssub : ({0, 2} : Finset (Fin 3)) ⊂ T :=
          hsub.ssubset_of_ne fun heq ↦ hnsub (heq ▸ Subset.rfl)
        exact hmin {0, 2} hssub
          ((isTransversal_sperner_pair_fin_three_iff {0, 2}).mpr (Or.inr ⟨by simp, by simp⟩))
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact h0
        · rw [Finset.mem_singleton] at hx2
          exact hx2 ▸ h2
  · rintro (rfl | rfl)
    · refine ⟨Or.inl (by simp), fun T' hssub hT' ↦ ?_⟩
      rw [isTransversal_sperner_pair_fin_three_iff] at hT'
      rcases hT' with h1 | ⟨h0, _⟩
      · exact hssub.ne (Finset.Subset.antisymm hssub.subset (Finset.singleton_subset_iff.mpr h1))
      · have h01 : (0 : Fin 3) ∈ ({1} : Finset (Fin 3)) := hssub.subset h0
        simp at h01
    · refine ⟨Or.inr ⟨by simp, by simp⟩, fun T' hssub hT' ↦ ?_⟩
      rw [isTransversal_sperner_pair_fin_three_iff] at hT'
      rcases hT' with h1 | ⟨h0, h2⟩
      · have h102 : (1 : Fin 3) ∈ ({0, 2} : Finset (Fin 3)) := hssub.subset h1
        simp at h102
      · refine hssub.ne (Finset.Subset.antisymm hssub.subset fun x hx ↦ ?_)
        rcases Finset.mem_insert.mp hx with rfl | hx2
        · exact h0
        · rw [Finset.mem_singleton] at hx2
          exact hx2 ▸ h2

/-- Positive involution witness on `Fin 3`: `{{0, 1}, {1, 2}}ᵈᵈ = {{0, 1}, {1, 2}}`. -/
theorem transversalDual_transversalDual_sperner_pair_fin_three :
    ({{0, 1}, {1, 2}} : Finset (Finset (Fin 3))).transversalDual.transversalDual =
      {{0, 1}, {1, 2}} :=
  transversalDual_transversalDual_of_isAntichain isAntichain_sperner_pair_fin_three

/-- Negative `[Nontrivial]` witness on `Fin 3`: `{{0}, {0, 1}}` is not an antichain under
inclusion. -/
theorem not_isAntichain_chain_fin_three :
    ¬ IsAntichain (· ⊆ ·) (({{0}, {0, 1}} : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))) := by
  intro h
  have hne : ({0} : Finset (Fin 3)) ≠ {0, 1} := by
    intro heq
    have h1 : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) :=
      heq ▸ (by simp : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))
    simp at h1
  exact h (by simp : ({0} : Finset (Fin 3)) ∈ _)
    (by simp : ({0, 1} : Finset (Fin 3)) ∈ _) hne
    (Finset.singleton_subset_iff.mpr (by simp))

/-- Negative involution witness on `Fin 3`: `{{0}, {0, 1}}ᵈᵈ ≠ {{0}, {0, 1}}`. -/
theorem transversalDual_transversalDual_ne_chain_fin_three :
    ({{0}, {0, 1}} : Finset (Finset (Fin 3))).transversalDual.transversalDual ≠
      {{0}, {0, 1}} := by
  intro heq
  exact not_isAntichain_chain_fin_three
    (transversalDual_transversalDual_eq_iff_isAntichain.mp heq)

end SpernerWitnesses

end Finset
