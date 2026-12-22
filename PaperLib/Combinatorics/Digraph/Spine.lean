module

public import PaperLib.Combinatorics.Digraph.Copy
public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest

/-!
# Terminal-Component Perturbation Calculus and Spines of Directed Graphs

This module develops the perturbation calculus for sink (terminal) strongly connected components
under subdigraph inclusion and single-arc edits, together with spanning spines (in-forests
directing every vertex toward a unique root in each terminal component) on finite directed graphs,
reusing `PaperLib.Combinatorics.Digraph.{Components, OutForest, RootedForest, Copy}`:

1. **Sink-component carriers and count (`Digraph.sinkSCCCarriers`, `Digraph.sinkSCCCount`)**:
   the set of vertex carriers of terminal strongly connected components and its cardinality on
   finite vertex types, with union identity `Digraph.sUnion_sinkSCCCarriers`, cardinality bridge
   `Digraph.sinkSCCCount_eq_ncard_sinkSCCCarriers`, empty/strongly-connected evaluations, and
   isomorphism invariance.
2. **Terminal-component perturbation calculus**:
   - Subdigraph monotonicity (`Digraph.exists_isSink_carrier_subset_of_le`,
     `Digraph.sinkSCCCount_le_of_le`) and strict decrease when two distinct sink components become
     connected (`Digraph.sinkSCCCount_lt_of_le_of_reachable`).
   - Deleting an arc inside a sink component (`Digraph.reflTransGen_deleteArc_target`,
     `Digraph.reflTransGen_deleteArc_of_mem_carrier`,
     `Digraph.deleteArc_isSink_and_carrier_of_isSink`,
     `Digraph.deleteArc_sinkSCCCarriers_of_isSink`,
     `Digraph.deleteArc_unique_isSink_subset_of_isSink`,
     `Digraph.sinkSCCCount_deleteArc_of_isSink`).
   - Deleting an arc from an inessential vertex while preserving reachability to some terminal
     component (`Digraph.sinkSCCCarriers_deleteArc_of_not_isSink`,
     `Digraph.sinkSCCCount_deleteArc_of_not_isSink`,
     `Digraph.essentialSet_deleteArc_of_not_isSink`).
   - Inserting an arc from an inessential vertex (`Digraph.reflTransGen_of_insertArc_target`,
     `Digraph.sinkSCCCarriers_insertArc_of_not_isSink`,
     `Digraph.sinkSCCCount_insertArc_of_not_isSink`,
     `Digraph.essentialSet_insertArc_of_not_isSink`).
   - Inserting an arc from a singleton sink component
     (`Digraph.reflTransGen_insertArc_of_singleton_isSink`,
     `Digraph.insertArc_of_singleton_isSink`,
     `Digraph.insertArc_of_singleton_isSink_essentialSet_ncard_lt`).
3. **Spines (`Digraph.IsSpine`) and root existence (`Digraph.exists_isSpine_with_roots`)**:
   a spanning oriented forest `H ≤ D` with out-degree `1` at every inessential vertex, out-degree
   at most `1` on every sink component, and at most one (hence unique) out-degree-`0` root per
   sink component, characterized equivalently via directed acyclicity or reverse out-forests, with
   directed walks from every vertex to a terminal component and existence for any prescribed choice
   of one root per sink component via breadth-first parent pointers.
4. **Nontrivial witnesses on `Fin 3`**: concrete positive and negative spine witnesses on
   `Digraph.cycleFinThree` and `Digraph.twoCycleWithTailFinThree` establishing non-vacuity and
   independence of the spine axioms.

### Boundary regimes
On an empty vertex type, `D.sinkSCCCarriers = ∅`, `D.sinkSCCCount = 0`, and `D.IsSpine ⊥` holds
vacuously. Because `Digraph V` permits self-loops and antiparallel 2-cycles while
`toSimpleGraphInclusive` forgets both, `IsSpine` requires `H.IsOrientedForest` (which under
out-degree `≤ 1` is equivalent to `H.IsAcyclic` and to `H.reverse.IsOutForest`). The witness
`twoCycleWithTailFinThree` has an acyclic underlying simple graph (`2 - 0 - 1`) yet fails
`IsSpine` on itself because of the directed 2-cycle `0 ↔ 1`.

## Main declarations

- `Digraph.sinkSCCCarriers`, `Digraph.sUnion_sinkSCCCarriers`, `Digraph.sinkSCCCount`,
  `Digraph.sinkSCCCount_eq_ncard_sinkSCCCarriers`, `Digraph.sinkSCCCount_pos`,
  `Digraph.sinkSCCCount_eq_one_of_isStronglyConnected`, `Digraph.sinkSCCCount_bot`,
  `Digraph.Iso.sinkSCCCarriers_image`, `Digraph.Iso.sinkSCCCount_eq`
- `Digraph.exists_isSink_carrier_subset_of_le`, `Digraph.sinkSCCCount_le_of_le`,
  `Digraph.sinkSCCCount_lt_of_le_of_reachable`
- `Digraph.reflTransGen_deleteArc_target`, `Digraph.reflTransGen_deleteArc_of_mem_carrier`,
  `Digraph.deleteArc_isSink_and_carrier_of_isSink`,
  `Digraph.deleteArc_sinkSCCCarriers_of_isSink`,
  `Digraph.deleteArc_unique_isSink_subset_of_isSink`,
  `Digraph.deleteArc_mem_sinkSCCCarriers_of_ne_of_isSink`,
  `Digraph.sinkSCCCount_deleteArc_of_isSink`
- `Digraph.sinkSCCCarriers_deleteArc_of_not_isSink`,
  `Digraph.sinkSCCCount_deleteArc_of_not_isSink`,
  `Digraph.essentialSet_deleteArc_of_not_isSink`
- `Digraph.reflTransGen_of_insertArc_target`,
  `Digraph.sinkSCCCarriers_insertArc_of_not_isSink`,
  `Digraph.sinkSCCCount_insertArc_of_not_isSink`,
  `Digraph.essentialSet_insertArc_of_not_isSink`
- `Digraph.reflTransGen_insertArc_of_singleton_isSink`,
  `Digraph.insertArc_of_singleton_isSink`,
  `Digraph.insertArc_of_singleton_isSink_essentialSet_ncard_lt`
- `Digraph.IsSpine`, `Digraph.isSpine_iff_isAcyclic`, `Digraph.IsSpine.isOutForest_reverse`,
  `Digraph.IsSpine.existsUnique_root_in_isSink`, `Digraph.IsSpine.exists_reflTransGen_to_isSink`,
  `Digraph.IsSpine.exists_arrowWalk_to_isSink`, `Digraph.exists_isSpine_with_roots`,
  `Digraph.exists_isSpine`
- `Digraph.isSpine_cycleFinThree_deleteArc`, `Digraph.isSpine_twoCycleWithTailFinThree_deleteArc`,
  `Digraph.not_isSpine_cycleFinThree_self`, `Digraph.not_isSpine_twoCycleWithTailFinThree_self`,
  `Digraph.not_isSpine_cycleFinThree_bot`,
  `Digraph.not_isSpine_twoCycleWithTailFinThree_missingTail`

## References

* Micha Christoph, Anders Martinsson, Raphael Steiner, Yuval Wigderson, *Resolution of the
  Kohayakawa-Kreuter conjecture*, arXiv:2402.03045 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

section SinkComponents
variable {V : Type*}

/-- The set of vertex carriers of all sink (terminal) strongly connected components of `D`. -/
def sinkSCCCarriers (D : Digraph V) : Set (Set V) :=
  {S | ∃ C : D.SCC, C.IsSink ∧ C.carrier = S}

/-- Definitional unfolding of `Digraph.sinkSCCCarriers`. -/
lemma sinkSCCCarriers_def (D : Digraph V) :
    D.sinkSCCCarriers = {S | ∃ C : D.SCC, C.IsSink ∧ C.carrier = S} := rfl

@[simp, grind =] theorem mem_sinkSCCCarriers_iff {D : Digraph V} {S : Set V} :
    S ∈ D.sinkSCCCarriers ↔ ∃ C : D.SCC, C.IsSink ∧ C.carrier = S := .rfl

/-- An SCC carrier lies in `D.sinkSCCCarriers` if and only if the SCC is a sink component. -/
@[grind =] theorem carrier_mem_sinkSCCCarriers_iff {D : Digraph V} {C : D.SCC} :
    C.carrier ∈ D.sinkSCCCarriers ↔ C.IsSink := by
  refine ⟨?_, fun h ↦ ⟨C, h, rfl⟩⟩
  rintro ⟨C', hC', hcar⟩
  exact (SCC.carrier_injective D hcar) ▸ hC'

/-- `D.sinkSCCCarriers` is the image of the sink SCCs under `SCC.carrier`. -/
theorem sinkSCCCarriers_eq_image (D : Digraph V) :
    D.sinkSCCCarriers = SCC.carrier '' {C : D.SCC | C.IsSink} := rfl

/-- The union of all sink SCC carriers equals the set of essential vertices `D.essentialSet`. -/
@[simp] theorem sUnion_sinkSCCCarriers (D : Digraph V) :
    ⋃₀ D.sinkSCCCarriers = D.essentialSet := by
  ext v
  simp only [Set.mem_sUnion, mem_sinkSCCCarriers_iff, mem_essentialSet_iff,
    isEssential_iff_isSink_toSCC]
  refine ⟨?_, fun h ↦ ⟨(D.toSCC v).carrier, ⟨D.toSCC v, h, rfl⟩, rfl⟩⟩
  rintro ⟨S, ⟨C, hC, rfl⟩, hv⟩
  exact (show D.toSCC v = C from hv) ▸ hC

/-- Digraphs with the same sink SCC carriers have the same essential vertex set. -/
theorem essentialSet_eq_of_sinkSCCCarriers_eq {D₁ D₂ : Digraph V}
    (h : D₁.sinkSCCCarriers = D₂.sinkSCCCarriers) : D₁.essentialSet = D₂.essentialSet := by
  rw [← sUnion_sinkSCCCarriers, ← sUnion_sinkSCCCarriers, h]

/-- Every member of `D.sinkSCCCarriers` is nonempty. -/
theorem nonempty_of_mem_sinkSCCCarriers {D : Digraph V} {S : Set V}
    (hS : S ∈ D.sinkSCCCarriers) : S.Nonempty := by
  obtain ⟨C, -, rfl⟩ := hS; exact C.carrier_nonempty

/-- Distinct sink SCC carriers are disjoint. -/
theorem disjoint_of_mem_sinkSCCCarriers {D : Digraph V} {S₁ S₂ : Set V}
    (h₁ : S₁ ∈ D.sinkSCCCarriers) (h₂ : S₂ ∈ D.sinkSCCCarriers) (hne : S₁ ≠ S₂) :
    Disjoint S₁ S₂ := by
  obtain ⟨C₁, -, rfl⟩ := h₁; obtain ⟨C₂, -, rfl⟩ := h₂
  exact SCC.disjoint_carrier_of_ne (fun h ↦ hne (congrArg SCC.carrier h))

/-- The number of sink (terminal) strongly connected components of a digraph `D`. -/
noncomputable def sinkSCCCount (D : Digraph V) : ℕ :=
  Nat.card {C : D.SCC // C.IsSink}

/-- Definitional unfolding of `Digraph.sinkSCCCount`. -/
lemma sinkSCCCount_def (D : Digraph V) :
    D.sinkSCCCount = Nat.card {C : D.SCC // C.IsSink} := rfl

/-- `D.sinkSCCCount` equals the cardinality of `D.sinkSCCCarriers`. -/
theorem sinkSCCCount_eq_ncard_sinkSCCCarriers (D : Digraph V) :
    D.sinkSCCCount = D.sinkSCCCarriers.ncard := by
  rw [sinkSCCCount_def, sinkSCCCarriers_eq_image,
    Set.ncard_image_of_injective _ (SCC.carrier_injective D), ← Nat.card_coe_set_eq]
  rfl

/-- Digraphs with identical sink SCC carriers have the same `sinkSCCCount`. -/
theorem sinkSCCCount_eq_of_sinkSCCCarriers_eq {D₁ D₂ : Digraph V}
    (h : D₁.sinkSCCCarriers = D₂.sinkSCCCarriers) : D₁.sinkSCCCount = D₂.sinkSCCCount := by
  rw [sinkSCCCount_eq_ncard_sinkSCCCarriers, sinkSCCCount_eq_ncard_sinkSCCCarriers, h]

/-- Every finite digraph on a nonempty vertex type has at least one sink SCC. -/
theorem sinkSCCCount_pos [Finite V] [Nonempty V] (D : Digraph V) : 0 < D.sinkSCCCount := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨S, hS, -⟩ := D.exists_isSink_le (D.toSCC v)
  have : Nonempty {C : D.SCC // C.IsSink} := ⟨⟨S, hS⟩⟩
  rw [sinkSCCCount_def]
  exact Nat.card_pos

/-- A strongly connected digraph on a nonempty vertex type has exactly one sink SCC. -/
theorem sinkSCCCount_eq_one_of_isStronglyConnected [Nonempty V] {D : Digraph V}
    (hD : D.IsStronglyConnected) : D.sinkSCCCount = 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have hcar : (D.toSCC v).carrier = Set.univ := by
    ext u; simp only [SCC.mem_carrier, Set.mem_univ, iff_true, toSCC_eq_iff]
    exact ⟨hD u v, hD v u⟩
  have hsink : (D.toSCC v).IsSink := by
    rw [SCC.isSink_iff_forall_adj, hcar]; intro _ _ _ _; trivial
  have hset : D.sinkSCCCarriers = {Set.univ} := by
    ext S; simp only [mem_sinkSCCCarriers_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨D.toSCC v, hsink, hcar.trans h.symm⟩⟩
    rintro ⟨C, -, rfl⟩
    obtain ⟨u, hu⟩ := C.carrier_nonempty
    have hEq : C = D.toSCC v := by
      rw [← show D.toSCC u = C from hu, toSCC_eq_iff]; exact ⟨hD u v, hD v u⟩
    rw [hEq, hcar]
  rw [sinkSCCCount_eq_ncard_sinkSCCCarriers, hset, Set.ncard_singleton]

/-- In the empty digraph `⊥` on a finite type, every vertex forms a singleton sink SCC. -/
@[simp] theorem sinkSCCCount_bot [Fintype V] : (⊥ : Digraph V).sinkSCCCount = Fintype.card V := by
  have hbot_car : ∀ v : V, ((⊥ : Digraph V).toSCC v).carrier = {v} := fun v ↦ by
    ext u; simp only [SCC.mem_carrier, toSCC_eq_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨huv, _⟩ ↦ ?_, fun h ↦ h ▸ ⟨.refl, .refl⟩⟩
    cases huv with
    | refl => rfl
    | tail _ h => exact h.elim
  have hset : (⊥ : Digraph V).sinkSCCCarriers = Set.range (fun v : V ↦ ({v} : Set V)) := by
    ext S; simp only [mem_sinkSCCCarriers_iff, Set.mem_range]
    constructor
    · rintro ⟨C, -, rfl⟩
      obtain ⟨v, hv⟩ := C.carrier_nonempty
      exact ⟨v, by rw [← show (⊥ : Digraph V).toSCC v = C from hv, hbot_car]⟩
    · rintro ⟨v, rfl⟩
      refine ⟨(⊥ : Digraph V).toSCC v, ?_, hbot_car v⟩
      rw [SCC.isSink_iff_forall_adj]; intro _ _ _ h; exact h.elim
  rw [sinkSCCCount_eq_ncard_sinkSCCCarriers, hset,
    Set.ncard_range_of_injective Set.singleton_injective, Nat.card_eq_fintype_card]

private lemma iso_reflTransGen_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    {u v : V} : ReflTransGen E.Adj (φ u) (φ v) ↔ ReflTransGen D.Adj u v := by
  constructor
  · intro h
    have haux : ∀ {x y : W}, ReflTransGen E.Adj x y →
        ReflTransGen D.Adj (φ.symm x) (φ.symm y) := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hab ih => exact ih.tail (φ.symm.map_rel_iff.mpr hab)
    simpa only [RelIso.symm_apply_apply] using haux h
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hab ih => exact ih.tail (φ.map_rel_iff.mpr hab)

private lemma iso_image_mem_sinkSCCCarriers {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {S : Set V} (hS : S ∈ D.sinkSCCCarriers) : φ '' S ∈ E.sinkSCCCarriers := by
  obtain ⟨C, hC, rfl⟩ := hS
  obtain ⟨v, hv⟩ := C.carrier_nonempty
  have hstrong : ∀ a ∈ φ '' C.carrier, ∀ b ∈ φ '' C.carrier, ReflTransGen E.Adj a b := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (iso_reflTransGen_iff φ).mpr (SCC.reflTransGen_of_mem_carrier hx hy)
  have hclosed : ∀ a ∈ φ '' C.carrier, ∀ b : W, E.Adj a b → b ∈ φ '' C.carrier := by
    rintro _ ⟨x, hx, rfl⟩ b hab
    refine ⟨φ.symm b, hC.mem_carrier_of_adj hx ?_, φ.apply_symm_apply b⟩
    exact φ.map_rel_iff.mp (by simpa only [RelIso.apply_symm_apply] using hab)
  obtain ⟨hcar, hsink⟩ := isSink_of_closed_adj hstrong hclosed ⟨v, hv, rfl⟩
  exact ⟨E.toSCC (φ v), hsink, hcar⟩

/-- Digraph isomorphisms transport `sinkSCCCarriers` by forward image. -/
theorem Iso.sinkSCCCarriers_image {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    (fun S : Set V ↦ φ '' S) '' D.sinkSCCCarriers = E.sinkSCCCarriers := by
  ext T; simp only [Set.mem_image]
  refine ⟨fun ⟨S, hS, hST⟩ ↦ hST ▸ iso_image_mem_sinkSCCCarriers φ hS,
    fun hT ↦ ⟨φ.symm '' T, iso_image_mem_sinkSCCCarriers φ.symm hT, ?_⟩⟩
  ext y; simp only [Set.mem_image]
  exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzy⟩ ↦ by rw [← hzy, RelIso.apply_symm_apply]; exact hz,
    fun hy ↦ ⟨φ.symm y, ⟨y, hy, rfl⟩, φ.apply_symm_apply y⟩⟩

/-- Digraph isomorphisms preserve `sinkSCCCount`. -/
theorem Iso.sinkSCCCount_eq {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : E.sinkSCCCount = D.sinkSCCCount := by
  rw [sinkSCCCount_eq_ncard_sinkSCCCarriers, sinkSCCCount_eq_ncard_sinkSCCCarriers,
    ← φ.sinkSCCCarriers_image, Set.ncard_image_of_injective _ (Set.image_injective.mpr φ.injective)]

end SinkComponents

section SinkPerturbation
variable {V : Type*}

private lemma reflTransGen_mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {u v : V}
    (h : ReflTransGen D₁.Adj u v) : ReflTransGen D₂.Adj u v :=
  ReflTransGen.mono (fun _ _ hab ↦ hle hab) _ _ h

/-- **Subdigraph monotonicity of sink SCCs (containment)**: if `D₁ ≤ D₂` on a finite vertex type,
every sink SCC of `D₂` contains a sink SCC of `D₁`. -/
theorem exists_isSink_carrier_subset_of_le [Finite V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    {C₂ : D₂.SCC} (hC₂ : C₂.IsSink) :
    ∃ C₁ : D₁.SCC, C₁.IsSink ∧ C₁.carrier ⊆ C₂.carrier := by
  obtain ⟨v, hv⟩ := C₂.carrier_nonempty
  obtain ⟨C₁, hC₁, hle₁⟩ := D₁.exists_isSink_le (D₁.toSCC v)
  refine ⟨C₁, hC₁, fun u hu ↦ ?_⟩
  exact hC₂.mem_carrier_of_reflTransGen hv
    (reflTransGen_mono hle (toSCC_le_iff.mp (hu.symm ▸ hle₁)))

/-- **Subdigraph monotonicity of `sinkSCCCount`**: adding arcs to a finite digraph cannot increase
its number of sink strongly connected components. -/
theorem sinkSCCCount_le_of_le [Finite V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) :
    D₂.sinkSCCCount ≤ D₁.sinkSCCCount := by
  have hch : ∀ C₂ : {C : D₂.SCC // C.IsSink},
      ∃ C₁ : {C : D₁.SCC // C.IsSink}, C₁.val.carrier ⊆ C₂.val.carrier := fun C₂ ↦ by
    obtain ⟨C₁, hC₁, hsub⟩ := exists_isSink_carrier_subset_of_le hle C₂.property
    exact ⟨⟨C₁, hC₁⟩, hsub⟩
  choose f hf using hch
  have hinj : Injective f := fun C₂ C₂' heq ↦ by
    obtain ⟨x, hx⟩ := (f C₂).val.carrier_nonempty
    exact Subtype.ext ((hf C₂ hx).symm.trans (hf C₂' (heq ▸ hx)))
  rw [sinkSCCCount_def, sinkSCCCount_def]
  exact Nat.card_le_card_of_injective f hinj

/-- **Strict decrease under connecting distinct sink SCCs**: if `D₁ ≤ D₂` on a finite vertex type
and two distinct sink SCCs `U, W` of `D₁` admit a directed walk in `D₂` from `U` to `W`, then
`D₂.sinkSCCCount < D₁.sinkSCCCount`. -/
theorem sinkSCCCount_lt_of_le_of_reachable [Finite V] {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂)
    {U W : D₁.SCC} (hU : U.IsSink) (hW : W.IsSink) (hne : U ≠ W)
    {u w : V} (hu : u ∈ U.carrier) (hw : w ∈ W.carrier) (hreach : ReflTransGen D₂.Adj u w) :
    D₂.sinkSCCCount < D₁.sinkSCCCount := by
  have hch : ∀ C₂ : {C : D₂.SCC // C.IsSink},
      ∃ C₁ : {C : D₁.SCC // C.IsSink}, C₁.val.carrier ⊆ C₂.val.carrier := fun C₂ ↦ by
    obtain ⟨C₁, hC₁, hsub⟩ := exists_isSink_carrier_subset_of_le hle C₂.property
    exact ⟨⟨C₁, hC₁⟩, hsub⟩
  choose f hf using hch
  have hinj : Injective f := fun C₂ C₂' heq ↦ by
    obtain ⟨x, hx⟩ := (f C₂).val.carrier_nonempty
    exact Subtype.ext ((hf C₂ hx).symm.trans (hf C₂' (heq ▸ hx)))
  have hnot_surj : ¬ Surjective f := by
    intro hsurj
    obtain ⟨CU, hCU⟩ := hsurj ⟨U, hU⟩
    obtain ⟨CW, hCW⟩ := hsurj ⟨W, hW⟩
    have hwCU : w ∈ CU.val.carrier :=
        CU.property.mem_carrier_of_reflTransGen (hf CU (hCU.symm ▸ hu)) hreach
    have hEqC : CU = CW := Subtype.ext (hwCU.symm.trans (hf CW (hCW.symm ▸ hw)))
    exact hne (congrArg Subtype.val (hCU.symm.trans ((congrArg f hEqC).trans hCW)))
  rw [sinkSCCCount_def, sinkSCCCount_def]
  let _ : Fintype {C : D₁.SCC // C.IsSink} := Fintype.ofFinite _
  let _ : Fintype {C : D₂.SCC // C.IsSink} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_not_surjective f hinj hnot_surj

/-- Deleting an outgoing arc `(u, v)` from `u` never destroys directed reachability into `u`:
stopping at the first visit to `u` avoids all outgoing arcs from `u`. -/
theorem reflTransGen_deleteArc_target {D : Digraph V} {u v x : V}
    (h : ReflTransGen D.Adj x u) : ReflTransGen (D.deleteArc u v).Adj x u := by
  refine ReflTransGen.head_induction_on h .refl ?_
  intro a b hab _ ih
  by_cases hau : a = u
  · subst hau; exact .refl
  · exact ReflTransGen.head ⟨hab, fun h' ↦ hau h'.1⟩ ih

/-- Deleting an arc `(u, v)` between vertices of the same strongly connected component `X` leaves
`u` still reachable from `v`. -/
theorem reflTransGen_deleteArc_of_mem_carrier {D : Digraph V} {X : D.SCC} {u v : V}
    (hu : u ∈ X.carrier) (hv : v ∈ X.carrier) : ReflTransGen (D.deleteArc u v).Adj v u :=
  reflTransGen_deleteArc_target (SCC.reflTransGen_of_mem_carrier hv hu)

/-- A sink SCC of `D` not containing `u` remains a sink SCC of `D.deleteArc u v` with the exact
same vertex carrier. -/
private lemma mem_sinkSCCCarriers_deleteArc_of_notMem {D : Digraph V} {Y : D.SCC} (hY : Y.IsSink)
    {u : V} (huY : u ∉ Y.carrier) (v : V) : Y.carrier ∈ (D.deleteArc u v).sinkSCCCarriers := by
  have hstrong : ∀ a ∈ Y.carrier, ∀ b ∈ Y.carrier, ReflTransGen (D.deleteArc u v).Adj a b := by
    intro a ha b hb
    have haux : ∀ {x : V}, ReflTransGen D.Adj x b → x ∈ Y.carrier →
        ReflTransGen (D.deleteArc u v).Adj x b := by
      intro x hxb
      refine ReflTransGen.head_induction_on hxb (fun _ ↦ .refl) ?_
      intro c d hcd _ ih hc
      have hcu : c ≠ u := fun hcu ↦ huY (hcu ▸ hc)
      exact ReflTransGen.head ⟨hcd, fun h' ↦ hcu h'.1⟩ (ih (hY.mem_carrier_of_adj hc hcd))
    exact haux (SCC.reflTransGen_of_mem_carrier ha hb) ha
  have hclosed : ∀ a ∈ Y.carrier, ∀ b : V, (D.deleteArc u v).Adj a b → b ∈ Y.carrier :=
    fun a ha b hab ↦ hY.mem_carrier_of_adj ha hab.1
  obtain ⟨y, hy⟩ := Y.carrier_nonempty
  obtain ⟨hcar, hsink⟩ := isSink_of_closed_adj hstrong hclosed hy
  exact ⟨(D.deleteArc u v).toSCC y, hsink, hcar⟩

/-- If `C'` is a sink SCC of `D.deleteArc u v` not containing `u`, then `C'.carrier` is already a
sink SCC carrier of `D`. -/
private lemma mem_sinkSCCCarriers_of_deleteArc_of_notMem {D : Digraph V} {u v : V}
    {C' : (D.deleteArc u v).SCC} (hC' : C'.IsSink) (huC : u ∉ C'.carrier) :
    C'.carrier ∈ D.sinkSCCCarriers := by
  have hstrong : ∀ a ∈ C'.carrier, ∀ b ∈ C'.carrier, ReflTransGen D.Adj a b :=
    fun a ha b hb ↦ reflTransGen_mono (D.deleteArc_le u v) (SCC.reflTransGen_of_mem_carrier ha hb)
  have hclosed : ∀ a ∈ C'.carrier, ∀ b : V, D.Adj a b → b ∈ C'.carrier := by
    intro a ha b hab
    have hau : a ≠ u := fun hau ↦ huC (hau ▸ ha)
    exact hC'.mem_carrier_of_adj ha ⟨hab, fun h' ↦ hau h'.1⟩
  obtain ⟨w, hw⟩ := C'.carrier_nonempty
  obtain ⟨hcar, hsink⟩ := isSink_of_closed_adj hstrong hclosed hw
  exact ⟨D.toSCC w, hsink, hcar⟩

/-- **Deleting an arc inside a sink SCC (new sink component at `u`)**: if `X` is a sink SCC of `D`
and `u ∈ X.carrier`, then `{w | ReflTransGen (D.deleteArc u v).Adj u w}` is the carrier of the
sink SCC of `u` in `D.deleteArc u v`, and is contained in `X.carrier`. -/
theorem deleteArc_isSink_and_carrier_of_isSink {D : Digraph V} {X : D.SCC} (hX : X.IsSink)
    {u : V} (hu : u ∈ X.carrier) (v : V) :
    ((D.deleteArc u v).toSCC u).carrier = {w | ReflTransGen (D.deleteArc u v).Adj u w} ∧
      ((D.deleteArc u v).toSCC u).IsSink ∧
      {w | ReflTransGen (D.deleteArc u v).Adj u w} ⊆ X.carrier := by
  let S : Set V := {w | ReflTransGen (D.deleteArc u v).Adj u w}
  have hsub : S ⊆ X.carrier := fun w hw ↦
    hX.mem_carrier_of_reflTransGen hu (reflTransGen_mono (D.deleteArc_le u v) hw)
  have hstrong : ∀ a ∈ S, ∀ b ∈ S, ReflTransGen (D.deleteArc u v).Adj a b := fun a ha b hb ↦
    (reflTransGen_deleteArc_target (SCC.reflTransGen_of_mem_carrier (hsub ha) hu)).trans hb
  have hclosed : ∀ a ∈ S, ∀ b : V, (D.deleteArc u v).Adj a b → b ∈ S :=
    fun _ ha _ hab ↦ ha.tail hab
  obtain ⟨hcar, hsink⟩ := isSink_of_closed_adj hstrong hclosed (v := u) .refl
  exact ⟨hcar, hsink, hsub⟩

/-- **Deleting an arc outside a sink SCC**: every sink SCC `Y ≠ X` of `D` remains a sink SCC of
`D.deleteArc u v` with the same vertex carrier whenever `u ∈ X.carrier`. -/
theorem deleteArc_mem_sinkSCCCarriers_of_ne_of_isSink {D : Digraph V} {X Y : D.SCC}
    (hY : Y.IsSink) (hne : Y ≠ X) {u : V} (hu : u ∈ X.carrier) (v : V) :
    Y.carrier ∈ (D.deleteArc u v).sinkSCCCarriers :=
  mem_sinkSCCCarriers_deleteArc_of_notMem hY (fun huY ↦ hne (huY.symm.trans hu)) v

/-- **Deleting an arc inside a sink SCC (exact carrier formula)**: deleting `(u, v)` at `u ∈ X` for
a sink SCC `X` replaces `X.carrier` in `sinkSCCCarriers` by the `(D.deleteArc u v)`-reachable set
from `u`, leaving all other sink SCC carriers unchanged. -/
theorem deleteArc_sinkSCCCarriers_of_isSink {D : Digraph V} {X : D.SCC} (hX : X.IsSink)
    {u : V} (hu : u ∈ X.carrier) (v : V) :
    (D.deleteArc u v).sinkSCCCarriers =
      insert {w | ReflTransGen (D.deleteArc u v).Adj u w} (D.sinkSCCCarriers \ {X.carrier}) := by
  obtain ⟨hcar, hsink, -⟩ := deleteArc_isSink_and_carrier_of_isSink hX hu v
  ext S; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨C', hC', rfl⟩
    by_cases hhit : ∃ w ∈ C'.carrier, w ∈ X.carrier
    · obtain ⟨w, hwC, hwX⟩ := hhit
      have huC : u ∈ C'.carrier := hC'.mem_carrier_of_reflTransGen hwC
        (reflTransGen_deleteArc_target (SCC.reflTransGen_of_mem_carrier hwX hu))
      exact .inl (by rw [show C' = (D.deleteArc u v).toSCC u from huC.symm, hcar])
    · push Not at hhit
      have huC : u ∉ C'.carrier := fun huC ↦ hhit u huC hu
      exact .inr ⟨mem_sinkSCCCarriers_of_deleteArc_of_notMem hC' huC, fun hEq ↦ huC (hEq.symm ▸ hu)⟩
  · rintro (rfl | ⟨⟨Y, hY, rfl⟩, hne⟩)
    · exact ⟨(D.deleteArc u v).toSCC u, hsink, hcar⟩
    · exact mem_sinkSCCCarriers_deleteArc_of_notMem hY
        (fun huY ↦ hne (congrArg SCC.carrier (huY.symm.trans hu))) v

/-- **Deleting an arc inside a sink SCC (uniqueness inside `X`)**: the vertex set reachable from
`u` in `D.deleteArc u v` is the unique sink SCC carrier of `D.deleteArc u v` contained in
`X.carrier`, and it contains `u`. -/
theorem deleteArc_unique_isSink_subset_of_isSink {D : Digraph V} {X : D.SCC} (hX : X.IsSink)
    {u : V} (hu : u ∈ X.carrier) (v : V) :
    ∃! S : Set V, S ∈ (D.deleteArc u v).sinkSCCCarriers ∧ S ⊆ X.carrier := by
  obtain ⟨hcar, hsink, hsub⟩ := deleteArc_isSink_and_carrier_of_isSink hX hu v
  refine ⟨{w | ReflTransGen (D.deleteArc u v).Adj u w},
    ⟨⟨(D.deleteArc u v).toSCC u, hsink, hcar⟩, hsub⟩, ?_⟩
  rintro S ⟨⟨C', hC', rfl⟩, hSX⟩
  obtain ⟨w, hwC⟩ := C'.carrier_nonempty
  have huC : u ∈ C'.carrier := hC'.mem_carrier_of_reflTransGen hwC
    (reflTransGen_deleteArc_target (SCC.reflTransGen_of_mem_carrier (hSX hwC) hu))
  rw [show C' = (D.deleteArc u v).toSCC u from huC.symm, hcar]

/-- **Deleting an arc inside a sink SCC preserves `sinkSCCCount`**: on a finite vertex type,
deleting any arc `(u, v)` whose tail `u` lies in a sink SCC leaves `sinkSCCCount` unchanged. -/
theorem sinkSCCCount_deleteArc_of_isSink [Finite V] {D : Digraph V} {X : D.SCC} (hX : X.IsSink)
    {u : V} (hu : u ∈ X.carrier) (v : V) :
    (D.deleteArc u v).sinkSCCCount = D.sinkSCCCount := by
  let S : Set V := {w | ReflTransGen (D.deleteArc u v).Adj u w}
  have hnotmem : S ∉ D.sinkSCCCarriers \ {X.carrier} := by
    rintro ⟨⟨Y, -, hY⟩, hne⟩
    have huY : u ∈ Y.carrier := hY ▸ (show u ∈ S from .refl)
    exact hne (hY.symm.trans (congrArg SCC.carrier (huY.symm.trans hu)))
  have hXmem : X.carrier ∈ D.sinkSCCCarriers := carrier_mem_sinkSCCCarriers_iff.mpr hX
  rw [sinkSCCCount_eq_ncard_sinkSCCCarriers, sinkSCCCount_eq_ncard_sinkSCCCarriers,
    deleteArc_sinkSCCCarriers_of_isSink hX hu v,
    Set.ncard_insert_of_notMem hnotmem (Set.toFinite _),
    Set.ncard_sdiff_singleton_add_one hXmem (Set.toFinite _)]

/-- **Deleting an arc at an inessential vertex**: if `u` is inessential in `D` and still reaches
some sink SCC of `D` in `D.deleteArc u v`, then all sink SCC carriers are unchanged. -/
theorem sinkSCCCarriers_deleteArc_of_not_isSink {D : Digraph V} {u v : V}
    (hu : ¬ (D.toSCC u).IsSink)
    (hreach : ∃ w, (D.toSCC w).IsSink ∧ ReflTransGen (D.deleteArc u v).Adj u w) :
    (D.deleteArc u v).sinkSCCCarriers = D.sinkSCCCarriers := by
  ext S
  constructor
  · rintro ⟨C', hC', rfl⟩
    have huC : u ∉ C'.carrier := by
      intro huC
      obtain ⟨w, hw, huw⟩ := hreach
      have hwC : w ∈ C'.carrier := hC'.mem_carrier_of_reflTransGen huC huw
      have hwu : ReflTransGen D.Adj w u :=
        reflTransGen_mono (D.deleteArc_le u v) (SCC.reflTransGen_of_mem_carrier hwC huC)
      exact hu ((show D.toSCC u = D.toSCC w from hw.mem_carrier_of_reflTransGen rfl hwu) ▸ hw)
    exact mem_sinkSCCCarriers_of_deleteArc_of_notMem hC' huC
  · rintro ⟨Y, hY, rfl⟩
    exact mem_sinkSCCCarriers_deleteArc_of_notMem hY
      (fun huY ↦ hu ((show D.toSCC u = Y from huY) ▸ hY)) v

/-- Deleting an arc at an inessential vertex while preserving reachability to a sink SCC preserves
`sinkSCCCount`. -/
theorem sinkSCCCount_deleteArc_of_not_isSink {D : Digraph V} {u v : V}
    (hu : ¬ (D.toSCC u).IsSink)
    (hreach : ∃ w, (D.toSCC w).IsSink ∧ ReflTransGen (D.deleteArc u v).Adj u w) :
    (D.deleteArc u v).sinkSCCCount = D.sinkSCCCount :=
  sinkSCCCount_eq_of_sinkSCCCarriers_eq (sinkSCCCarriers_deleteArc_of_not_isSink hu hreach)

/-- Deleting an arc at an inessential vertex while preserving reachability to a sink SCC preserves
`essentialSet`. -/
theorem essentialSet_deleteArc_of_not_isSink {D : Digraph V} {u v : V}
    (hu : ¬ (D.toSCC u).IsSink)
    (hreach : ∃ w, (D.toSCC w).IsSink ∧ ReflTransGen (D.deleteArc u v).Adj u w) :
    (D.deleteArc u v).essentialSet = D.essentialSet :=
  essentialSet_eq_of_sinkSCCCarriers_eq (sinkSCCCarriers_deleteArc_of_not_isSink hu hreach)

/-- Inserting an outgoing arc `(u, v)` from `u` never creates new directed reachability into `u`:
stopping at the first visit to `u` avoids the inserted arc `(u, v)`. -/
theorem reflTransGen_of_insertArc_target {D : Digraph V} {u v x : V}
    (h : ReflTransGen (D.insertArc u v).Adj x u) : ReflTransGen D.Adj x u := by
  refine ReflTransGen.head_induction_on h .refl ?_
  intro a b hab _ ih
  by_cases hau : a = u
  · subst hau; exact .refl
  · rcases hab with hD | ⟨rfl, rfl⟩
    · exact ReflTransGen.head hD ih
    · exact (hau rfl).elim

/-- A sink SCC of `D` not containing `u` remains a sink SCC of `D.insertArc u v` with the exact
same vertex carrier. -/
private lemma mem_sinkSCCCarriers_insertArc_of_notMem {D : Digraph V} {Y : D.SCC} (hY : Y.IsSink)
    {u : V} (huY : u ∉ Y.carrier) (v : V) : Y.carrier ∈ (D.insertArc u v).sinkSCCCarriers := by
  have hstrong : ∀ a ∈ Y.carrier, ∀ b ∈ Y.carrier, ReflTransGen (D.insertArc u v).Adj a b :=
    fun a ha b hb ↦ reflTransGen_mono (D.le_insertArc u v) (SCC.reflTransGen_of_mem_carrier ha hb)
  have hclosed : ∀ a ∈ Y.carrier, ∀ b : V, (D.insertArc u v).Adj a b → b ∈ Y.carrier := by
    intro a ha b hab
    rcases hab with hD | ⟨rfl, rfl⟩
    · exact hY.mem_carrier_of_adj ha hD
    · exact (huY ha).elim
  obtain ⟨y, hy⟩ := Y.carrier_nonempty
  obtain ⟨hcar, hsink⟩ := isSink_of_closed_adj hstrong hclosed hy
  exact ⟨(D.insertArc u v).toSCC y, hsink, hcar⟩

/-- If `C'` is a sink SCC of `D.insertArc u v` not containing `u`, then `C'.carrier` is already a
sink SCC carrier of `D`. -/
private lemma mem_sinkSCCCarriers_of_insertArc_of_notMem {D : Digraph V} {u v : V}
    {C' : (D.insertArc u v).SCC} (hC' : C'.IsSink) (huC : u ∉ C'.carrier) :
    C'.carrier ∈ D.sinkSCCCarriers := by
  have hstrong : ∀ a ∈ C'.carrier, ∀ b ∈ C'.carrier, ReflTransGen D.Adj a b := by
    intro a ha b hb
    have haux : ∀ {x : V}, ReflTransGen (D.insertArc u v).Adj x b → x ∈ C'.carrier →
        ReflTransGen D.Adj x b := by
      intro x hxb
      refine ReflTransGen.head_induction_on hxb (fun _ ↦ .refl) ?_
      intro c d hcd _ ih hc
      rcases hcd with hD | ⟨rfl, rfl⟩
      · exact ReflTransGen.head hD (ih (hC'.mem_carrier_of_adj hc (.inl hD)))
      · exact (huC hc).elim
    exact haux (SCC.reflTransGen_of_mem_carrier ha hb) ha
  have hclosed : ∀ a ∈ C'.carrier, ∀ b : V, D.Adj a b → b ∈ C'.carrier :=
    fun a ha b hab ↦ hC'.mem_carrier_of_adj ha (.inl hab)
  obtain ⟨w, hw⟩ := C'.carrier_nonempty
  obtain ⟨hcar, hsink⟩ := isSink_of_closed_adj hstrong hclosed hw
  exact ⟨D.toSCC w, hsink, hcar⟩

/-- **Inserting an arc from an inessential vertex**: adding any arc `(u, v)` whose tail `u` is
inessential in `D` leaves `sinkSCCCarriers` completely unchanged. -/
theorem sinkSCCCarriers_insertArc_of_not_isSink {D : Digraph V} {u : V}
    (hu : ¬ (D.toSCC u).IsSink) (v : V) :
    (D.insertArc u v).sinkSCCCarriers = D.sinkSCCCarriers := by
  ext S
  constructor
  · rintro ⟨C', hC', rfl⟩
    have huC : u ∉ C'.carrier := by
      intro huC
      apply hu
      rw [← isEssential_iff_isSink_toSCC, isEssential_iff]
      intro w huw
      have hwC : w ∈ C'.carrier :=
        hC'.mem_carrier_of_reflTransGen huC (reflTransGen_mono (D.le_insertArc u v) huw)
      exact reflTransGen_of_insertArc_target (SCC.reflTransGen_of_mem_carrier hwC huC)
    exact mem_sinkSCCCarriers_of_insertArc_of_notMem hC' huC
  · rintro ⟨Y, hY, rfl⟩
    exact mem_sinkSCCCarriers_insertArc_of_notMem hY
      (fun huY ↦ hu ((show D.toSCC u = Y from huY) ▸ hY)) v

/-- Inserting an arc from an inessential vertex preserves `sinkSCCCount`. -/
theorem sinkSCCCount_insertArc_of_not_isSink {D : Digraph V} {u : V}
    (hu : ¬ (D.toSCC u).IsSink) (v : V) :
    (D.insertArc u v).sinkSCCCount = D.sinkSCCCount :=
  sinkSCCCount_eq_of_sinkSCCCarriers_eq (sinkSCCCarriers_insertArc_of_not_isSink hu v)

/-- Inserting an arc from an inessential vertex preserves `essentialSet`. -/
theorem essentialSet_insertArc_of_not_isSink {D : Digraph V} {u : V}
    (hu : ¬ (D.toSCC u).IsSink) (v : V) :
    (D.insertArc u v).essentialSet = D.essentialSet :=
  essentialSet_eq_of_sinkSCCCarriers_eq (sinkSCCCarriers_insertArc_of_not_isSink hu v)

/-- When `{u}` is a singleton sink SCC of `D`, reachability from `u` in `D.insertArc u v` consists
precisely of `u` together with all vertices reachable from `v` in `D`. -/
theorem reflTransGen_insertArc_of_singleton_isSink {D : Digraph V} {u : V}
    (hu : (D.toSCC u).IsSink) (hsing : (D.toSCC u).carrier = {u}) (v x : V) :
    ReflTransGen (D.insertArc u v).Adj u x ↔ x = u ∨ ReflTransGen D.Adj v x := by
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | @tail y z _ hyz ih =>
      rcases hyz with hD | ⟨_, hzv⟩
      · rcases ih with hyu | hvy
        · have hz : z ∈ (D.toSCC u).carrier := hu.mem_carrier_of_adj rfl (hyu ▸ hD)
          rw [hsing, Set.mem_singleton_iff] at hz
          exact .inl hz
        · exact .inr (hvy.tail hD)
      · exact .inr (hzv ▸ .refl)
  · rintro (rfl | hvx)
    · exact .refl
    · exact ReflTransGen.head (.inr ⟨rfl, rfl⟩) (reflTransGen_mono (D.le_insertArc u v) hvx)

/-- **Inserting an arc from a singleton sink SCC**: if `{u}` is a singleton sink SCC of a finite
digraph `D`, then inserting `(u, v)` either strictly decreases `sinkSCCCount`, or preserves
`sinkSCCCount`, keeps every sink SCC carrier of `D` other than `{u}`, and creates a sink SCC
carrier `W` containing `{u, v}` that is distinct from all sink SCC carriers of `D` other than
`{u}`. -/
theorem insertArc_of_singleton_isSink [Finite V] {D : Digraph V} {u : V}
    (hu : (D.toSCC u).IsSink) (hsing : (D.toSCC u).carrier = {u}) (v : V) :
    (D.insertArc u v).sinkSCCCount < D.sinkSCCCount ∨
      ((D.insertArc u v).sinkSCCCount = D.sinkSCCCount ∧
        (∀ S ∈ D.sinkSCCCarriers, S ≠ {u} → S ∈ (D.insertArc u v).sinkSCCCarriers) ∧
        ∃ W ∈ (D.insertArc u v).sinkSCCCarriers,
          ({u, v} : Set V) ⊆ W ∧ ∀ S ∈ D.sinkSCCCarriers, S ≠ {u} → S ≠ W) := by
  by_cases hother : ∃ Y : D.SCC, Y.IsSink ∧ Y ≠ D.toSCC u ∧ D.toSCC v ≤ Y
  · obtain ⟨Y, hY, hne, hleY⟩ := hother
    obtain ⟨w, hw⟩ := Y.carrier_nonempty
    have hvw : ReflTransGen D.Adj v w := toSCC_le_iff.mp (hw.symm ▸ hleY)
    have huw : ReflTransGen (D.insertArc u v).Adj u w :=
      ReflTransGen.head (.inr ⟨rfl, rfl⟩) (reflTransGen_mono (D.le_insertArc u v) hvw)
    exact .inl (sinkSCCCount_lt_of_le_of_reachable (le_insertArc D u v) hu hY hne.symm rfl hw huw)
  · push Not at hother
    let W : Set V := {x | ReflTransGen (D.insertArc u v).Adj u x}
    have hW_reach_u : ∀ x ∈ W, ReflTransGen (D.insertArc u v).Adj x u := by
      intro x hx
      rw [show x ∈ W ↔ ReflTransGen (D.insertArc u v).Adj u x from .rfl,
        reflTransGen_insertArc_of_singleton_isSink hu hsing] at hx
      rcases hx with rfl | hvx
      · exact .refl
      · obtain ⟨Y, hY, hxY⟩ := D.exists_isSink_le (D.toSCC x)
        have hYeq : Y = D.toSCC u := by
          by_contra hne
          exact hother Y hY hne ((toSCC_le_iff.mpr hvx).trans hxY)
        exact reflTransGen_mono (D.le_insertArc u v) (toSCC_le_iff.mp (hYeq ▸ hxY))
    have hstrong : ∀ a ∈ W, ∀ b ∈ W, ReflTransGen (D.insertArc u v).Adj a b :=
      fun a ha b hb ↦ (hW_reach_u a ha).trans hb
    have hclosed : ∀ a ∈ W, ∀ b : V, (D.insertArc u v).Adj a b → b ∈ W :=
      fun _ ha _ hab ↦ ha.tail hab
    obtain ⟨hcarW, hsinkW⟩ := isSink_of_closed_adj hstrong hclosed (v := u) .refl
    have hWmem : W ∈ (D.insertArc u v).sinkSCCCarriers := ⟨(D.insertArc u v).toSCC u, hsinkW, hcarW⟩
    have hkeep : ∀ S ∈ D.sinkSCCCarriers, S ≠ {u} → S ∈ (D.insertArc u v).sinkSCCCarriers := by
      rintro S ⟨Y, hY, rfl⟩ hne
      have huY : u ∉ Y.carrier := fun huY ↦
        hne (by rw [← hsing]; exact congrArg SCC.carrier huY.symm)
      exact mem_sinkSCCCarriers_insertArc_of_notMem hY huY v
    have hcar_eq : (D.insertArc u v).sinkSCCCarriers =
        insert W (D.sinkSCCCarriers \ {{u}}) := by
      ext S; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨C', hC', rfl⟩
        by_cases huC : u ∈ C'.carrier
        · exact .inl (by rw [show C' = (D.insertArc u v).toSCC u from huC.symm, hcarW])
        · exact .inr ⟨mem_sinkSCCCarriers_of_insertArc_of_notMem hC' huC,
            fun hEq ↦ huC (hEq ▸ Set.mem_singleton u)⟩
      · rintro (rfl | ⟨hS, hne⟩); exacts [hWmem, hkeep S hS hne]
    have hWnotmem : W ∉ D.sinkSCCCarriers \ {{u}} := by
      rintro ⟨⟨Y, -, hY⟩, hne⟩
      have huY : u ∈ Y.carrier := hY ▸ (show u ∈ W from .refl)
      exact hne (hY.symm.trans (by rw [← hsing]; exact congrArg SCC.carrier huY.symm))
    have humem : ({u} : Set V) ∈ D.sinkSCCCarriers := ⟨D.toSCC u, hu, hsing⟩
    have hcount : (D.insertArc u v).sinkSCCCount = D.sinkSCCCount := by
      rw [sinkSCCCount_eq_ncard_sinkSCCCarriers, sinkSCCCount_eq_ncard_sinkSCCCarriers,
        hcar_eq, Set.ncard_insert_of_notMem hWnotmem (Set.toFinite _),
        Set.ncard_sdiff_singleton_add_one humem (Set.toFinite _)]
    have huvW : ({u, v} : Set V) ⊆ W := fun x hx ↦ by
      rcases hx with rfl | rfl; exacts [.refl, .single (.inr ⟨rfl, rfl⟩)]
    refine .inr ⟨hcount, hkeep, W, hWmem, huvW, fun S hS hne hSW ↦ hWnotmem ⟨hSW ▸ hS, hSW ▸ hne⟩⟩

/-- In the count-preserving branch of inserting `(u, v)` (`v ≠ u`) from a singleton sink SCC `{u}`,
strictly more vertices lie in sink SCCs (`D.essentialSet.ncard <
(D.insertArc u v).essentialSet.ncard`). -/
theorem insertArc_of_singleton_isSink_essentialSet_ncard_lt [Finite V] {D : Digraph V} {u v : V}
    (hu : (D.toSCC u).IsSink) (hsing : (D.toSCC u).carrier = {u}) (hne : v ≠ u)
    (heq : (D.insertArc u v).sinkSCCCount = D.sinkSCCCount) :
    D.essentialSet.ncard < (D.insertArc u v).essentialSet.ncard := by
  rcases insertArc_of_singleton_isSink hu hsing v with hlt | ⟨-, hkeep, W, hWmem, huvW, -⟩
  · exact (hlt.ne heq).elim
  · have hsub : D.essentialSet ⊆ (D.insertArc u v).essentialSet := by
      intro x hx
      rw [← sUnion_sinkSCCCarriers, Set.mem_sUnion] at hx ⊢
      obtain ⟨S, hS, hxS⟩ := hx
      by_cases hSu : S = {u}
      · subst hSu; exact ⟨W, hWmem, huvW (.inl hxS)⟩
      · exact ⟨S, hkeep S hS hSu, hxS⟩
    have hv_new : v ∈ (D.insertArc u v).essentialSet := by
      rw [← sUnion_sinkSCCCarriers, Set.mem_sUnion]; exact ⟨W, hWmem, huvW (.inr rfl)⟩
    have hv_old : v ∉ D.essentialSet := by
      intro hv
      rw [mem_essentialSet_iff, isEssential_iff_isSink_toSCC] at hv
      have hne_scc : D.toSCC v ≠ D.toSCC u := fun h ↦ by
        have hv' : v ∈ (D.toSCC u).carrier := h
        rw [hsing, Set.mem_singleton_iff] at hv'; exact hne hv'
      exact (sinkSCCCount_lt_of_le_of_reachable (le_insertArc D u v) hu hv hne_scc.symm rfl rfl
        (.single (.inr ⟨rfl, rfl⟩))).ne heq
    exact Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr
      ⟨hsub, fun hEq ↦ hv_old (hEq ▸ hv_new)⟩) (Set.toFinite _)

end SinkPerturbation

section Spines
variable {V : Type*}

/-- A spanning subdigraph `H` of a finite digraph `D` is a **spine** of `D` if `H` is an oriented
forest (`H.IsOrientedForest`) with out-degree `1` at every inessential vertex of `D`, out-degree
at most `1` on every sink SCC of `D`, and at most one out-degree-`0` vertex in each sink SCC of
`D`. -/
def IsSpine [Fintype V] (D H : Digraph V) : Prop :=
  H ≤ D ∧
    (∀ v : V, ¬ (D.toSCC v).IsSink → H.outDegree v = 1) ∧
    (∀ C : D.SCC, C.IsSink →
      (∀ v ∈ C.carrier, H.outDegree v ≤ 1) ∧ {v ∈ C.carrier | H.outDegree v = 0}.Subsingleton) ∧
    H.IsOrientedForest

/-- Definitional unfolding of `Digraph.IsSpine`. -/
lemma isSpine_def [Fintype V] (D H : Digraph V) :
    D.IsSpine H =
      (H ≤ D ∧
        (∀ v : V, ¬ (D.toSCC v).IsSink → H.outDegree v = 1) ∧
        (∀ C : D.SCC, C.IsSink →
          (∀ v ∈ C.carrier, H.outDegree v ≤ 1) ∧
          {v ∈ C.carrier | H.outDegree v = 0}.Subsingleton) ∧
        H.IsOrientedForest) := rfl

@[grind =] theorem isSpine_iff [Fintype V] {D H : Digraph V} :
    D.IsSpine H ↔
      H ≤ D ∧
        (∀ v : V, ¬ (D.toSCC v).IsSink → H.outDegree v = 1) ∧
        (∀ C : D.SCC, C.IsSink →
          (∀ v ∈ C.carrier, H.outDegree v ≤ 1) ∧
          {v ∈ C.carrier | H.outDegree v = 0}.Subsingleton) ∧
        H.IsOrientedForest := .rfl

/-- Every spine of `D` is a spanning subdigraph of `D`. -/
theorem IsSpine.le [Fintype V] {D H : Digraph V} (h : D.IsSpine H) : H ≤ D := h.1

/-- Every spine of `D` is an oriented forest. -/
theorem IsSpine.isOrientedForest [Fintype V] {D H : Digraph V} (h : D.IsSpine H) :
    H.IsOrientedForest := h.2.2.2

/-- Every spine of `D` is oriented (asymmetric). -/
theorem IsSpine.isOriented [Fintype V] {D H : Digraph V} (h : D.IsSpine H) : H.IsOriented :=
  h.isOrientedForest.isOriented

/-- Every spine of `D` is loopless. -/
theorem IsSpine.isLoopless [Fintype V] {D H : Digraph V} (h : D.IsSpine H) : H.IsLoopless :=
  h.isOrientedForest.isLoopless

/-- The inclusive underlying simple graph of a spine is acyclic. -/
theorem IsSpine.isAcyclic_toSimpleGraphInclusive [Fintype V] {D H : Digraph V} (h : D.IsSpine H) :
    H.toSimpleGraphInclusive.IsAcyclic := h.isOrientedForest.isAcyclic_toSimpleGraphInclusive

/-- Every spine of `D` is directed-acyclic (`H.IsAcyclic`). -/
theorem IsSpine.isAcyclic [Fintype V] {D H : Digraph V} (h : D.IsSpine H) : H.IsAcyclic :=
  h.isOrientedForest.isAcyclic

/-- Every inessential vertex of `D` has out-degree `1` in a spine `H`. -/
theorem IsSpine.outDegree_eq_one_of_not_isSink [Fintype V] {D H : Digraph V} (h : D.IsSpine H)
    {v : V} (hv : ¬ (D.toSCC v).IsSink) : H.outDegree v = 1 := h.2.1 v hv

/-- Every vertex has out-degree at most `1` in a spine `H`. -/
theorem IsSpine.outDegree_le_one [Fintype V] {D H : Digraph V} (h : D.IsSpine H) (v : V) :
    H.outDegree v ≤ 1 := by
  by_cases hv : (D.toSCC v).IsSink
  · exact (h.2.2.1 (D.toSCC v) hv).1 v rfl
  · exact (h.outDegree_eq_one_of_not_isSink hv).le

/-- In each sink SCC `C` of `D`, at most one vertex has out-degree `0` in a spine `H`. -/
theorem IsSpine.subsingleton_sink_outDegree_zero [Fintype V] {D H : Digraph V} (h : D.IsSpine H)
    {C : D.SCC} (hC : C.IsSink) : {v ∈ C.carrier | H.outDegree v = 0}.Subsingleton :=
  (h.2.2.1 C hC).2

/-- Every spine `H` is an in-forest, i.e., its arc reversal `H.reverse` is an out-forest. -/
theorem IsSpine.isOutForest_reverse [Fintype V] {D H : Digraph V} (h : D.IsSpine H) :
    H.reverse.IsOutForest := by
  rw [isOutForest_iff_isAcyclic_and_inDegree_le_one]
  exact ⟨isAcyclic_reverse_iff.mpr h.isAcyclic,
    fun v ↦ by rw [inDegree_reverse]; exact h.outDegree_le_one v⟩

/-- Equivalent characterization of `Digraph.IsSpine` replacing `H.IsOrientedForest` by directed
acyclicity `H.IsAcyclic` (automatically upgrading via `IsOutForest` on `H.reverse`). -/
theorem isSpine_iff_isAcyclic [Fintype V] {D H : Digraph V} :
    D.IsSpine H ↔
      H ≤ D ∧
        (∀ v : V, ¬ (D.toSCC v).IsSink → H.outDegree v = 1) ∧
        (∀ C : D.SCC, C.IsSink →
          (∀ v ∈ C.carrier, H.outDegree v ≤ 1) ∧
          {v ∈ C.carrier | H.outDegree v = 0}.Subsingleton) ∧
        H.IsAcyclic := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.isAcyclic⟩, fun ⟨hle, hiness, hsink, hacyc⟩ ↦ ?_⟩
  have hout : ∀ v : V, H.outDegree v ≤ 1 := fun v ↦ by
    by_cases hv : (D.toSCC v).IsSink
    · exact (hsink (D.toSCC v) hv).1 v rfl
    · exact (hiness v hv).le
  have hrev : H.reverse.IsOutForest := by
    rw [isOutForest_iff_isAcyclic_and_inDegree_le_one]
    exact ⟨isAcyclic_reverse_iff.mpr hacyc, fun v ↦ by rw [inDegree_reverse]; exact hout v⟩
  have hsimp : H.toSimpleGraphInclusive.IsAcyclic := by
    rw [← toSimpleGraphInclusive_reverse]; exact hrev.isAcyclic_toSimpleGraphInclusive
  exact ⟨hle, hiness, hsink, ⟨hacyc.isOriented, hsimp⟩⟩

/-- Every inessential vertex of `D` has an outgoing arc in any spine `H`. -/
theorem IsSpine.exists_out_arc_of_not_isSink [Fintype V] {D H : Digraph V} (h : D.IsSpine H)
    {v : V} (hv : ¬ (D.toSCC v).IsSink) : ∃ w : V, H.Adj v w :=
  outDegree_pos_iff.mp (by rw [h.outDegree_eq_one_of_not_isSink hv]; omega)

/-- Every sink (out-degree-`0` vertex) of a spine `H` lies in a sink SCC of `D`. -/
theorem IsSpine.isSink_toSCC_of_outDegree_eq_zero [Fintype V] {D H : Digraph V} (h : D.IsSpine H)
    {v : V} (hv : H.outDegree v = 0) : (D.toSCC v).IsSink := by
  by_contra hnot
  have h1 := h.outDegree_eq_one_of_not_isSink hnot
  omega

/-- Every sink SCC `C` of `D` contains a unique root (out-degree-`0` vertex) in any spine `H`. -/
theorem IsSpine.existsUnique_root_in_isSink [Fintype V] {D H : Digraph V} (h : D.IsSpine H)
    {C : D.SCC} (hC : C.IsSink) : ∃! r : V, r ∈ C.carrier ∧ H.outDegree r = 0 := by
  have : Nonempty C.carrier := C.carrier_nonempty.to_subtype
  obtain ⟨⟨r, hrC⟩, hrsink⟩ := (h.isAcyclic.induce C.carrier).exists_isSink
  have hr0 : H.outDegree r = 0 := by
    rw [outDegree_eq_zero_iff]
    intro w hrw
    exact hrsink ⟨w, hC.mem_carrier_of_adj hrC (h.le hrw)⟩ (induce_adj.mpr hrw)
  exact ⟨r, ⟨hrC, hr0⟩, fun r' ⟨hr'C, hr'0⟩ ↦
    h.subsingleton_sink_outDegree_zero hC ⟨hr'C, hr'0⟩ ⟨hrC, hr0⟩⟩

/-- Every vertex `v` of `D` reaches an out-degree-`0` root lying in some sink SCC of `D` along
`Relation.ReflTransGen H.Adj` in any spine `H`. -/
theorem IsSpine.exists_reflTransGen_to_isSink [Fintype V] {D H : Digraph V} (h : D.IsSpine H)
    (v : V) : ∃ r : V, (D.toSCC r).IsSink ∧ H.outDegree r = 0 ∧ ReflTransGen H.Adj v r := by
  obtain ⟨r, hrsink, hvr⟩ := h.isAcyclic.exists_isSink_reflTransGen v
  have hr0 : H.outDegree r = 0 := isSink_iff_outDegree_eq_zero.mp hrsink
  exact ⟨r, h.isSink_toSCC_of_outDegree_eq_zero hr0, hr0, hvr⟩

/-- Every vertex `v` of `D` has a directed walk in any spine `H` to some vertex lying in a sink
SCC of `D`. -/
theorem IsSpine.exists_arrowWalk_to_isSink [Fintype V] {D H : Digraph V} (h : D.IsSpine H)
    (v : V) : ∃ w : V, (D.toSCC w).IsSink ∧ Nonempty (TauCeti.ArrowWalk H.AdjHom v w) := by
  obtain ⟨r, hr, -, hvr⟩ := h.exists_reflTransGen_to_isSink v
  exact ⟨r, hr, nonempty_arrowWalk_iff_reflTransGen.mpr hvr⟩

private def ReachIn (D : Digraph V) : ℕ → V → V → Prop
  | 0, u, v => u = v
  | n + 1, u, v => ∃ w : V, D.Adj u w ∧ ReachIn D n w v

private lemma exists_reachIn_of_reflTransGen {D : Digraph V} {u v : V}
    (h : ReflTransGen D.Adj u v) : ∃ n : ℕ, ReachIn D n u v := by
  refine ReflTransGen.head_induction_on h ⟨0, rfl⟩ ?_
  rintro a b hab _ ⟨n, hn⟩; exact ⟨n + 1, b, hab, hn⟩

/-- **Existence of a spine with prescribed terminal roots**: given a finite digraph `D` and a set
`R` meeting each sink SCC of `D` in a unique vertex, there exists a spine `H` of `D` whose
out-degree-`0` vertices are precisely `{v ∈ R | (D.toSCC v).IsSink}` (in particular,
`H.outDegree v = 1` for every `v ∉ R` and `H.outDegree v = 0` for every `v ∈ R` in a sink SCC). -/
theorem exists_isSpine_with_roots [Fintype V] (D : Digraph V) (R : Set V)
    (hR : ∀ C : D.SCC, C.IsSink → ∃! r : V, r ∈ R ∧ r ∈ C.carrier) :
    ∃ H : Digraph V, D.IsSpine H ∧
      (∀ v : V, v ∉ R → H.outDegree v = 1) ∧
      (∀ v ∈ R, (D.toSCC v).IsSink → H.outDegree v = 0) := by
  classical
  let R' : Set V := {v | v ∈ R ∧ (D.toSCC v).IsSink}
  have hex : ∀ v : V, ∃ n : ℕ, ∃ r ∈ R', ReachIn D n v r := fun v ↦ by
    obtain ⟨C, hC, hle⟩ := D.exists_isSink_le (D.toSCC v)
    obtain ⟨r, ⟨hrR, hrC⟩, -⟩ := hR C hC
    obtain ⟨n, hn⟩ := exists_reachIn_of_reflTransGen (toSCC_le_iff.mp (hrC.symm ▸ hle))
    exact ⟨n, r, ⟨hrR, (show D.toSCC r = C from hrC) ▸ hC⟩, hn⟩
  let dist : V → ℕ := fun v ↦ Nat.find (hex v)
  have hstep : ∀ v : V, v ∉ R' → ∃ w : V, D.Adj v w ∧ dist w < dist v := fun v hv ↦ by
    obtain ⟨r, hr, hreach⟩ := Nat.find_spec (hex v)
    change ReachIn D (dist v) v r at hreach
    cases hd : dist v with
    | zero => rw [hd] at hreach; exact (hv (hreach ▸ hr)).elim
    | succ k =>
      rw [hd] at hreach
      obtain ⟨w, hvw, hwr⟩ := hreach
      exact ⟨w, hvw, Nat.lt_succ_of_le (Nat.find_min' (hex w) ⟨r, hr, hwr⟩)⟩
  let parent : V → V := fun v ↦ if hv : v ∉ R' then Classical.choose (hstep v hv) else v
  have hparent_spec : ∀ {v : V}, v ∉ R' → D.Adj v (parent v) ∧ dist (parent v) < dist v := by
    intro v hv
    simp only [parent, hv, not_false_eq_true, dite_true]
    exact Classical.choose_spec (hstep v hv)
  let H : Digraph V := ⟨fun x y ↦ x ∉ R' ∧ y = parent x⟩
  have hle : H ≤ D := fun x y ⟨hx, hy⟩ ↦ hy ▸ (hparent_spec hx).1
  have hdeg_mem : ∀ {v : V}, v ∈ R' → H.outDegree v = 0 := fun {v} hv ↦
    outDegree_eq_zero_iff.mpr fun _ ⟨hnot, _⟩ ↦ hnot hv
  have hdeg_notMem : ∀ {v : V}, v ∉ R' → H.outDegree v = 1 := fun {v} hv ↦ by
    rw [outDegree_def]
    have hset : H.outNeighborSet v = {parent v} := by ext w; simp [H, hv]
    rw [hset, Set.ncard_singleton]
  have hdist_lt : ∀ {x y : V}, TransGen H.Adj x y → dist y < dist x := by
    intro x y hxy
    induction hxy with
    | single hab => exact hab.2 ▸ (hparent_spec hab.1).2
    | tail _ hbc ih => exact (hbc.2 ▸ (hparent_spec hbc.1).2).trans ih
  have hacyc : H.IsAcyclic := fun x hxx ↦ Nat.lt_irrefl (dist x) (hdist_lt hxx)
  have hspine : D.IsSpine H := by
    rw [isSpine_iff_isAcyclic]
    refine ⟨hle, fun v hv ↦ hdeg_notMem (fun h ↦ hv h.2), fun C hC ↦ ⟨?_, ?_⟩, hacyc⟩
    · intro v _; by_cases hv : v ∈ R' <;> simp [hdeg_mem, hdeg_notMem, hv]
    · intro a ⟨haC, ha0⟩ b ⟨hbC, hb0⟩
      have haR' : a ∈ R' := by by_contra hnot; have := hdeg_notMem hnot; omega
      have hbR' : b ∈ R' := by by_contra hnot; have := hdeg_notMem hnot; omega
      obtain ⟨r, -, hr_uniq⟩ := hR C hC
      exact (hr_uniq a ⟨haR'.1, haC⟩).trans (hr_uniq b ⟨hbR'.1, hbC⟩).symm
  exact ⟨H, hspine, fun v hv ↦ hdeg_notMem (fun h ↦ hv h.1),
    fun v hvR hvS ↦ hdeg_mem ⟨hvR, hvS⟩⟩

/-- **Existence of a spine**: every finite directed graph admits a spine. -/
theorem exists_isSpine [Fintype V] (D : Digraph V) : ∃ H : Digraph V, D.IsSpine H := by
  choose f hf using fun C : D.SCC ↦ C.carrier_nonempty
  let R : Set V := {v | ∃ C : D.SCC, C.IsSink ∧ v = f C}
  have hR : ∀ C : D.SCC, C.IsSink → ∃! r : V, r ∈ R ∧ r ∈ C.carrier := fun C hC ↦
    ⟨f C, ⟨⟨C, hC, rfl⟩, hf C⟩, fun _ ⟨⟨C', _, hEq⟩, hrC⟩ ↦
      hEq ▸ congrArg f ((hf C').symm.trans (hEq ▸ hrC))⟩
  obtain ⟨H, hH, -, -⟩ := exists_isSpine_with_roots D R hR
  exact ⟨H, hH⟩

end Spines

section Witnesses

private lemma toSCC_twoCycleWithTailFinThree_zero_carrier :
    (twoCycleWithTailFinThree.toSCC 0).carrier = {0, 1} ∧
      (twoCycleWithTailFinThree.toSCC 0).IsSink := by
  let S : Set (Fin 3) := {0, 1}
  have hstrong : ∀ u ∈ S, ∀ w ∈ S, ReflTransGen twoCycleWithTailFinThree.Adj u w := by
    intro u hu w hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    exacts [.refl, .single (by simp), .single (by simp), .refl]
  have hclosed : ∀ u ∈ S, ∀ w : Fin 3, twoCycleWithTailFinThree.Adj u w → w ∈ S := by
    intro u hu w huw
    rcases hu with rfl | rfl <;>
    · simp only [twoCycleWithTailFinThree_adj] at huw
      rcases huw with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, _⟩ <;>
        first | exact .inl rfl | exact .inr rfl | exact absurd h (by decide)
  exact isSink_of_closed_adj hstrong hclosed (v := (0 : Fin 3)) (.inl rfl)

/-- `cycleFinThree` has a single sink strongly connected component. -/
theorem sinkSCCCount_cycleFinThree : cycleFinThree.sinkSCCCount = 1 :=
  sinkSCCCount_eq_one_of_isStronglyConnected isStronglyConnected_cycleFinThree

/-- `twoCycleWithTailFinThree` has a single sink strongly connected component (`{0, 1}`). -/
theorem sinkSCCCount_twoCycleWithTailFinThree : twoCycleWithTailFinThree.sinkSCCCount = 1 := by
  obtain ⟨hcar0, hsink0⟩ := toSCC_twoCycleWithTailFinThree_zero_carrier
  have hnot_sink2 : ¬ (twoCycleWithTailFinThree.toSCC 2).IsSink := fun hs2 ↦ by
    have h0 : (0 : Fin 3) ∈ (twoCycleWithTailFinThree.toSCC 2).carrier :=
      hs2.mem_carrier_of_adj rfl (by simp)
    have h2 : (2 : Fin 3) ∈ (twoCycleWithTailFinThree.toSCC 0).carrier := h0.symm
    rw [hcar0] at h2; simp at h2
  have hset : twoCycleWithTailFinThree.sinkSCCCarriers = {{0, 1}} := by
    ext S; simp only [mem_sinkSCCCarriers_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun h ↦ ⟨twoCycleWithTailFinThree.toSCC 0, hsink0, hcar0.trans h.symm⟩⟩
    rintro ⟨C, hC, rfl⟩
    obtain ⟨v, hv⟩ := C.carrier_nonempty
    have hv' : twoCycleWithTailFinThree.toSCC v = C := hv
    fin_cases v
    · rw [← hv']; exact hcar0
    · have h10 : twoCycleWithTailFinThree.toSCC 1 = twoCycleWithTailFinThree.toSCC 0 := by
        rw [← SCC.mem_carrier, hcar0]; exact .inr rfl
      rw [← hv']; exact (congrArg SCC.carrier h10).trans hcar0
    · exact (hnot_sink2 (hv' ▸ hC)).elim
  rw [sinkSCCCount_eq_ncard_sinkSCCCarriers, hset, Set.ncard_singleton]

/-- Deleting one arc `(2, 0)` from `cycleFinThree` yields a spine `0 → 1 → 2` rooted at `2`. -/
theorem isSpine_cycleFinThree_deleteArc :
    cycleFinThree.IsSpine (cycleFinThree.deleteArc 2 0) := by
  have hadj : ∀ x y : Fin 3,
      (cycleFinThree.deleteArc 2 0).Adj x y ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) := fun x y ↦ by
    simp only [deleteArc_adj, cycleFinThree_adj]
    fin_cases x <;> fin_cases y <;> decide
  have hdeg : ∀ v : Fin 3, (cycleFinThree.deleteArc 2 0).outDegree v = if v = 2 then 0 else 1 := by
    intro v
    fin_cases v
    · rw [outDegree_def]
      have hset : (cycleFinThree.deleteArc 2 0).outNeighborSet 0 = {1} := by ext w; simp
      simp [hset]
    · rw [outDegree_def]
      have hset : (cycleFinThree.deleteArc 2 0).outNeighborSet 1 = {2} := by ext w; simp
      simp [hset]
    · change (cycleFinThree.deleteArc 2 0).outDegree 2 = 0
      rw [outDegree_eq_zero_iff]; intro w; simp
  have hlt : ∀ {x y : Fin 3},
      TransGen (cycleFinThree.deleteArc 2 0).Adj x y → (x : ℕ) < (y : ℕ) := by
    intro x y hxy
    induction hxy with
    | single hab => rw [hadj] at hab; rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | tail _ hbc ih => rw [hadj] at hbc; rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hsink_all : ∀ v : Fin 3, (cycleFinThree.toSCC v).IsSink := fun v ↦ by
    have hcar : (cycleFinThree.toSCC v).carrier = Set.univ := by
      ext u; simp only [SCC.mem_carrier, Set.mem_univ, iff_true, toSCC_eq_iff]
      exact ⟨isStronglyConnected_cycleFinThree u v, isStronglyConnected_cycleFinThree v u⟩
    rw [SCC.isSink_iff_forall_adj, hcar]; intro _ _ _ _; trivial
  rw [isSpine_iff_isAcyclic]
  refine ⟨cycleFinThree.deleteArc_le 2 0, fun v hv ↦ (hv (hsink_all v)).elim,
    fun C _ ↦ ⟨fun v _ ↦ by rw [hdeg v]; split_ifs <;> omega, fun a ⟨_, ha0⟩ b ⟨_, hb0⟩ ↦ ?_⟩,
    fun x hxx ↦ Nat.lt_irrefl (x : ℕ) (hlt hxx)⟩
  rw [hdeg a] at ha0; rw [hdeg b] at hb0
  by_cases ha2 : a = 2 <;> by_cases hb2 : b = 2 <;> simp_all

/-- Deleting `(0, 1)` from `twoCycleWithTailFinThree` yields a spine (`1 → 0`, `2 → 0`) rooted at
`0`. -/
theorem isSpine_twoCycleWithTailFinThree_deleteArc :
    twoCycleWithTailFinThree.IsSpine (twoCycleWithTailFinThree.deleteArc 0 1) := by
  have hadj : ∀ x y : Fin 3,
      (twoCycleWithTailFinThree.deleteArc 0 1).Adj x y ↔
        (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 0) := fun x y ↦ by
    simp only [deleteArc_adj, twoCycleWithTailFinThree_adj]
    fin_cases x <;> fin_cases y <;> decide
  have hdeg : ∀ v : Fin 3,
      (twoCycleWithTailFinThree.deleteArc 0 1).outDegree v = if v = 0 then 0 else 1 := by
    intro v
    fin_cases v
    · change (twoCycleWithTailFinThree.deleteArc 0 1).outDegree 0 = 0
      rw [outDegree_eq_zero_iff]; intro w; simp
    · rw [outDegree_def]
      have hset : (twoCycleWithTailFinThree.deleteArc 0 1).outNeighborSet 1 = {0} := by
        ext w; simp
      simp [hset]
    · rw [outDegree_def]
      have hset : (twoCycleWithTailFinThree.deleteArc 0 1).outNeighborSet 2 = {0} := by
        ext w; simp
      simp [hset]
  have hlt : ∀ {x y : Fin 3},
      TransGen (twoCycleWithTailFinThree.deleteArc 0 1).Adj x y → (y : ℕ) < (x : ℕ) := by
    intro x y hxy
    induction hxy with
    | single hab => rw [hadj] at hab; rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    | tail _ hbc ih => rw [hadj] at hbc; rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  obtain ⟨-, hsink0⟩ := toSCC_twoCycleWithTailFinThree_zero_carrier
  rw [isSpine_iff_isAcyclic]
  refine ⟨twoCycleWithTailFinThree.deleteArc_le 0 1, fun v hv ↦ ?_,
    fun C _ ↦ ⟨fun v _ ↦ by rw [hdeg v]; split_ifs <;> omega, fun a ⟨_, ha0⟩ b ⟨_, hb0⟩ ↦ ?_⟩,
    fun x hxx ↦ Nat.lt_irrefl (x : ℕ) (hlt hxx)⟩
  · have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ hsink0)
    rw [hdeg v, ite_eq_right_iff.mpr (fun h ↦ (hv0 h).elim)]
  · rw [hdeg a] at ha0; rw [hdeg b] at hb0
    by_cases ha0' : a = 0 <;> by_cases hb0' : b = 0 <;> simp_all

/-- Negative witness (sharpness of acyclicity): `cycleFinThree` is not a spine of itself. -/
theorem not_isSpine_cycleFinThree_self : ¬ cycleFinThree.IsSpine cycleFinThree := fun h ↦
  h.isAcyclic 0
    (((TransGen.single (by simp : cycleFinThree.Adj 0 1)).tail
      (by simp : cycleFinThree.Adj 1 2)).tail (by simp : cycleFinThree.Adj 2 0))

/-- Negative witness (sharpness of orientation / 2-cycle exclusion): `twoCycleWithTailFinThree` is
not a spine of itself, even though its underlying simple graph is a 3-vertex path. -/
theorem not_isSpine_twoCycleWithTailFinThree_self :
    ¬ twoCycleWithTailFinThree.IsSpine twoCycleWithTailFinThree := fun h ↦
  h.isOriented (by simp : twoCycleWithTailFinThree.Adj 0 1)
    (by simp : twoCycleWithTailFinThree.Adj 1 0)

/-- Negative witness (sharpness of unique sink root): `⊥` is not a spine of `cycleFinThree` since
all three vertices in the single sink SCC have out-degree `0`. -/
theorem not_isSpine_cycleFinThree_bot : ¬ cycleFinThree.IsSpine ⊥ := fun h ↦ by
  have hsink : (cycleFinThree.toSCC 0).IsSink := by
    have hcar : (cycleFinThree.toSCC 0).carrier = Set.univ := by
      ext u; simp only [SCC.mem_carrier, Set.mem_univ, iff_true, toSCC_eq_iff]
      exact ⟨isStronglyConnected_cycleFinThree u 0, isStronglyConnected_cycleFinThree 0 u⟩
    rw [SCC.isSink_iff_forall_adj, hcar]; intro _ _ _ _; trivial
  have h1 : (1 : Fin 3) ∈ (cycleFinThree.toSCC 0).carrier := by
    rw [SCC.mem_carrier, toSCC_eq_iff]
    exact ⟨isStronglyConnected_cycleFinThree 1 0, isStronglyConnected_cycleFinThree 0 1⟩
  have heq : (0 : Fin 3) = 1 :=
    h.subsingleton_sink_outDegree_zero hsink ⟨rfl, outDegree_bot 0⟩ ⟨h1, outDegree_bot 1⟩
  exact absurd heq (by decide)

/-- Negative witness (sharpness of inessential out-degree `1`): deleting the tail arc `(2, 0)` from
the spine of `twoCycleWithTailFinThree` violates `outDegree 2 = 1`. -/
theorem not_isSpine_twoCycleWithTailFinThree_missingTail :
    ¬ twoCycleWithTailFinThree.IsSpine ((twoCycleWithTailFinThree.deleteArc 0 1).deleteArc 2 0) :=
  fun h ↦ by
    obtain ⟨hcar0, -⟩ := toSCC_twoCycleWithTailFinThree_zero_carrier
    have hnot_sink2 : ¬ (twoCycleWithTailFinThree.toSCC 2).IsSink := fun hs2 ↦ by
      have h0 : (0 : Fin 3) ∈ (twoCycleWithTailFinThree.toSCC 2).carrier :=
        hs2.mem_carrier_of_adj rfl (by simp)
      have h2 : (2 : Fin 3) ∈ (twoCycleWithTailFinThree.toSCC 0).carrier := h0.symm
      rw [hcar0] at h2; simp at h2
    have hdeg1 := h.outDegree_eq_one_of_not_isSink hnot_sink2
    have hdeg0 : ((twoCycleWithTailFinThree.deleteArc 0 1).deleteArc 2 0).outDegree 2 = 0 := by
      rw [outDegree_eq_zero_iff]
      intro w hw
      simp only [deleteArc_adj, twoCycleWithTailFinThree_adj] at hw
      fin_cases w <;> simp at hw
    omega

end Witnesses

end Digraph
