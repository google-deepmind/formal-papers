module

public import PaperLib.Combinatorics.GrundyDomination.Bridges
public import PaperLib.Combinatorics.SimpleGraph.ConflictFreeColoring

/-!
# Conflict-Free Hypergraph Colorings and Graph Neighborhood Hypergraphs

General, reusable theory of partial and total conflict-free vertex colorings, active-palette
normalizations, conflict-free chromatic numbers, and edge and neighborhood hypergraphs of simple
graphs on `Hypergraph V` and `SimpleGraph V`, following Even–Lotker–Ron–Smorodinsky (2003),
Pach–Tardos (2009), and Smorodinsky (2013).

## Main declarations

- `Hypergraph.HasUniquePartialColorOn`, `Hypergraph.IsPartialCFColoring`,
  `Hypergraph.IsTotalCFColoring`, `Hypergraph.IsPartialCFColorable`,
  `Hypergraph.IsTotalCFColorable`, `Hypergraph.partialUsedColors`,
  `Hypergraph.partialUsedColorsUniv`, `Hypergraph.cfChromaticNumber`,
  `Hypergraph.totalCFChromaticNumber`, `Hypergraph.cfChromaticNumber_le_totalCFChromaticNumber`,
  `Hypergraph.totalCFChromaticNumber_le_cfChromaticNumber_add_one`,
  `Hypergraph.cfChromaticNumber_ne_top_iff_hasNonemptyEdges`,
  `Hypergraph.totalCFChromaticNumber_ne_top_iff_hasNonemptyEdges`.
- `SimpleGraph.toEdgeHypergraph`, `SimpleGraph.totalCFChromaticNumber_toEdgeHypergraph`,
  `SimpleGraph.isTotalCFColoring_closedNeighborhoodHypergraph_iff`,
  `SimpleGraph.totalCFChromaticNumber_closedNeighborhoodHypergraph`,
  `SimpleGraph.hasNonemptyEdges_openNeighborhoodHypergraph_iff`.
- `Hypergraph.cfChromaticNumber_top_toEdgeHypergraph_fin2`,
  `Hypergraph.totalCFChromaticNumber_top_toEdgeHypergraph_fin2`,
  `Hypergraph.threeAntennaHypergraph`, `Hypergraph.cfChromaticNumber_threeAntennaHypergraph`,
  `Hypergraph.totalCFChromaticNumber_threeAntennaHypergraph`.

## References

* Mauro Lucci, Graciela Nasini, Paola Tolomei, Luis Miguel Torres, *Double-Partition Coloring
  problem: a unified approach for conflict-free coloring of hypergraphs and other coloring
  problems in graphs*, arXiv:2610.09154 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Hypergraph

section PartialAndTotalCFColorings

variable {V α β : Type*}

/-- A vertex `v` *has a unique partial color on `e`* under `c : V → Option α` if `v ∈ e` and `c v`
is a non-`none` color `some a` occurring at no other vertex of `e`. -/
def HasUniquePartialColorOn (e : Set V) (c : V → Option α) (v : V) : Prop :=
  v ∈ e ∧ ∃ a : α, c v = some a ∧ ∀ w ∈ e, c w = some a → w = v

lemma hasUniquePartialColorOn_def (e : Set V) (c : V → Option α) (v : V) :
    HasUniquePartialColorOn e c v =
      (v ∈ e ∧ ∃ a : α, c v = some a ∧ ∀ w ∈ e, c w = some a → w = v) := rfl

@[simp, grind =]
theorem hasUniquePartialColorOn_iff {e : Set V} {c : V → Option α} {v : V} :
    HasUniquePartialColorOn e c v ↔
      v ∈ e ∧ ∃ a : α, c v = some a ∧ ∀ w ∈ e, c w = some a → w = v := Iff.rfl

/-- Finite multiplicity characterization of `HasUniquePartialColorOn` when `c v = some a`. -/
theorem hasUniquePartialColorOn_iff_card_filter_eq_one [DecidableEq α] (ef : Finset V)
    (c : V → Option α) {v : V} {a : α} (hcv : c v = some a) :
    HasUniquePartialColorOn (ef : Set V) c v ↔
      v ∈ ef ∧ (ef.filter fun w ↦ c w = c v).card = 1 := by
  rw [hasUniquePartialColorOn_iff, Finset.card_eq_one]
  refine ⟨fun ⟨hv, a', hcv', huniq⟩ ↦ ?_, fun ⟨hv, u, hu⟩ ↦ ?_⟩
  · have ha : a' = a := Option.some.inj (hcv'.symm.trans hcv); subst ha
    refine ⟨Finset.mem_coe.mp hv, v, ?_⟩
    ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hw, hcw⟩ ↦ huniq w (Finset.mem_coe.mpr hw) (hcw.trans hcv),
      fun h ↦ by subst h; exact ⟨Finset.mem_coe.mp hv, rfl⟩⟩
  · have hvu : v = u := Finset.mem_singleton.mp (hu ▸ Finset.mem_filter.mpr ⟨hv, rfl⟩); subst hvu
    exact ⟨Finset.mem_coe.mpr hv, a, hcv, fun w hw hcw ↦ Finset.mem_singleton.mp
      (hu ▸ Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hw, hcw.trans hcv.symm⟩)⟩

/-- `c : V → Option α` is a *partial conflict-free coloring* of `H` if every `e ∈ E(H)` contains a
vertex with a unique non-`none` color on `e`. -/
def IsPartialCFColoring (H : Hypergraph V) (c : V → Option α) : Prop :=
  ∀ e ∈ E(H), ∃ v, HasUniquePartialColorOn e c v

lemma isPartialCFColoring_def (H : Hypergraph V) (c : V → Option α) :
    H.IsPartialCFColoring c = ∀ e ∈ E(H), ∃ v, HasUniquePartialColorOn e c v := rfl

@[simp, grind =]
theorem isPartialCFColoring_iff {H : Hypergraph V} {c : V → Option α} :
    H.IsPartialCFColoring c ↔ ∀ e ∈ E(H), ∃ v, HasUniquePartialColorOn e c v := Iff.rfl

/-- Every witness vertex of a partial conflict-free coloring on `e ∈ E(H)` belongs to `V(H)`. -/
theorem HasUniquePartialColorOn.mem_vertexSet {H : Hypergraph V} {e : Set V}
    {c : V → Option α} {v : V} (he : e ∈ E(H)) (h : HasUniquePartialColorOn e c v) : v ∈ V(H) :=
  H.mem_vertexSet_of_mem_edgeSet he h.1

/-- Any partial conflict-free coloring of `H` forces every hyperedge of `H` to be nonempty. -/
theorem IsPartialCFColoring.hasNonemptyEdges {H : Hypergraph V} {c : V → Option α}
    (hc : H.IsPartialCFColoring c) : H.HasNonemptyEdges :=
  fun e he ↦ let ⟨v, hv⟩ := hc e he; ⟨v, hv.1⟩

/-- Two partial colorings agreeing on `V(H)` have the same conflict-freeness on `H`. -/
theorem IsPartialCFColoring.congr {H : Hypergraph V} {c₁ c₂ : V → Option α}
    (hc : H.IsPartialCFColoring c₁) (heq : Set.EqOn c₁ c₂ V(H)) :
    H.IsPartialCFColoring c₂ := fun e he ↦ by
  obtain ⟨v, hve, a, hcv, huniq⟩ := hc e he
  exact ⟨v, hve, a, (heq (H.mem_vertexSet_of_mem_edgeSet he hve)).symm.trans hcv,
    fun w hwe hw ↦ huniq w hwe ((heq (H.mem_vertexSet_of_mem_edgeSet he hwe)).trans hw)⟩

/-- Restricting a partial coloring outside `V(H)` to `none` preserves `IsPartialCFColoring`. -/
theorem isPartialCFColoring_restrict_vertexSet (H : Hypergraph V) [DecidablePred (· ∈ V(H))]
    (c : V → Option α) :
    H.IsPartialCFColoring (fun v ↦ if v ∈ V(H) then c v else none) ↔ H.IsPartialCFColoring c :=
  ⟨fun h ↦ h.congr fun _ hv ↦ by simp [hv], fun h ↦ h.congr fun _ hv ↦ by simp [hv]⟩

/-- Post-composing a partial CF coloring with `Option.map f` for injective `f` preserves CF-ness. -/
theorem IsPartialCFColoring.comp_of_injective {H : Hypergraph V} {c : V → Option α} {f : α → β}
    (hc : H.IsPartialCFColoring c) (hf : Function.Injective f) :
    H.IsPartialCFColoring (fun v ↦ Option.map f (c v)) := fun e he ↦ by
  obtain ⟨v, hve, a, hcv, huniq⟩ := hc e he
  refine ⟨v, hve, f a, by simp [hcv], fun w hwe hcw ↦ huniq w hwe ?_⟩
  rcases h : c w with _ | b
  · simp [h] at hcw
  · simp only [h, Option.map_some, Option.some.injEq] at hcw; exact congrArg some (hf hcw)

/-- `c : V → α` is a *total conflict-free coloring* of `H` if every `e ∈ E(H)` contains a vertex
`v ∈ e` whose color `c v` occurs at no other vertex of `e`. -/
def IsTotalCFColoring (H : Hypergraph V) (c : V → α) : Prop :=
  ∀ e ∈ E(H), ∃ v ∈ e, ∀ w ∈ e, c w = c v → w = v

lemma isTotalCFColoring_def (H : Hypergraph V) (c : V → α) :
    H.IsTotalCFColoring c = ∀ e ∈ E(H), ∃ v ∈ e, ∀ w ∈ e, c w = c v → w = v := rfl

@[simp, grind =]
theorem isTotalCFColoring_iff {H : Hypergraph V} {c : V → α} :
    H.IsTotalCFColoring c ↔ ∀ e ∈ E(H), ∃ v ∈ e, ∀ w ∈ e, c w = c v → w = v := Iff.rfl

/-- Lifting `c : V → α` via `some` yields a partial CF coloring iff `c` is a total CF coloring. -/
theorem isPartialCFColoring_some_iff {H : Hypergraph V} {c : V → α} :
    H.IsPartialCFColoring (fun v ↦ some (c v)) ↔ H.IsTotalCFColoring c := by
  simp only [isPartialCFColoring_iff, hasUniquePartialColorOn_iff, Option.some.injEq,
    exists_eq_left', isTotalCFColoring_iff]

/-- Post-composing a total CF coloring with an injective map preserves conflict-freeness. -/
theorem IsTotalCFColoring.comp_of_injective {H : Hypergraph V} {c : V → α} {f : α → β}
    (hc : H.IsTotalCFColoring c) (hf : Function.Injective f) : H.IsTotalCFColoring (f ∘ c) :=
  fun e he ↦ let ⟨v, hv, huniq⟩ := hc e he; ⟨v, hv, fun w hw heq ↦ huniq w hw (hf heq)⟩

/-- Any total conflict-free coloring of `H` forces every hyperedge of `H` to be nonempty. -/
theorem IsTotalCFColoring.hasNonemptyEdges {H : Hypergraph V} {c : V → α}
    (hc : H.IsTotalCFColoring c) : H.HasNonemptyEdges :=
  (isPartialCFColoring_some_iff.mpr hc).hasNonemptyEdges

/-- `H` is *partially `k`-CF-colorable* if it admits a partial CF coloring into `Option (Fin k)`. -/
def IsPartialCFColorable (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ c : V → Option (Fin k), H.IsPartialCFColoring c

lemma isPartialCFColorable_def (H : Hypergraph V) (k : ℕ) :
    H.IsPartialCFColorable k = ∃ c : V → Option (Fin k), H.IsPartialCFColoring c := rfl

@[grind =]
theorem isPartialCFColorable_iff {H : Hypergraph V} {k : ℕ} :
    H.IsPartialCFColorable k ↔ ∃ c : V → Option (Fin k), H.IsPartialCFColoring c := Iff.rfl

/-- Increasing the palette size preserves partial conflict-free colorability. -/
theorem IsPartialCFColorable.mono {H : Hypergraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : H.IsPartialCFColorable k₁) : H.IsPartialCFColorable k₂ :=
  let ⟨c, hc⟩ := h
  ⟨fun v ↦ Option.map (Fin.castLE hle) (c v), hc.comp_of_injective (Fin.castLE_injective hle)⟩

/-- A hypergraph is partially `0`-CF-colorable if and only if its hyperedge set is empty. -/
@[simp]
theorem isPartialCFColorable_zero_iff {H : Hypergraph V} :
    H.IsPartialCFColorable 0 ↔ E(H) = ∅ := by
  refine ⟨fun ⟨c, hc⟩ ↦ Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_,
    fun hE ↦ ⟨fun _ ↦ none, fun e he ↦ False.elim (by simp [hE] at he)⟩⟩
  obtain ⟨_, _, a, _, _⟩ := hc e he; exact a.elim0

/-- `H` is *totally `k`-CF-colorable* if it admits a total CF coloring `V → Fin k`. -/
def IsTotalCFColorable (H : Hypergraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, H.IsTotalCFColoring c

lemma isTotalCFColorable_def (H : Hypergraph V) (k : ℕ) :
    H.IsTotalCFColorable k = ∃ c : V → Fin k, H.IsTotalCFColoring c := rfl

@[grind =]
theorem isTotalCFColorable_iff {H : Hypergraph V} {k : ℕ} :
    H.IsTotalCFColorable k ↔ ∃ c : V → Fin k, H.IsTotalCFColoring c := Iff.rfl

/-- Increasing the palette size preserves total conflict-free colorability. -/
theorem IsTotalCFColorable.mono {H : Hypergraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : H.IsTotalCFColorable k₁) : H.IsTotalCFColorable k₂ :=
  let ⟨c, hc⟩ := h; ⟨Fin.castLE hle ∘ c, hc.comp_of_injective (Fin.castLE_injective hle)⟩

/-- A hypergraph is totally `0`-CF-colorable if and only if `V` is empty and `E(H) = ∅`. -/
@[simp]
theorem isTotalCFColorable_zero_iff (H : Hypergraph V) :
    H.IsTotalCFColorable 0 ↔ IsEmpty V ∧ E(H) = ∅ := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨⟨fun v ↦ (c v).elim0⟩,
      Set.eq_empty_iff_forall_notMem.mpr fun e he ↦ ?_⟩,
    fun ⟨hV, hE⟩ ↦ ⟨fun v ↦ hV.false v |>.elim, fun e he ↦ False.elim (by simp [hE] at he)⟩⟩
  obtain ⟨v, _, _⟩ := hc e he; exact (c v).elim0

/-- Active colors used on `V(H)` by a partial coloring `c : V → Option α`. -/
def partialUsedColors (H : Hypergraph V) (c : V → Option α) : Set α :=
  {a : α | ∃ v ∈ V(H), c v = some a}

lemma partialUsedColors_def (H : Hypergraph V) (c : V → Option α) :
    H.partialUsedColors c = {a : α | ∃ v ∈ V(H), c v = some a} := rfl

@[simp, grind =]
theorem mem_partialUsedColors_iff {H : Hypergraph V} {c : V → Option α} {a : α} :
    a ∈ H.partialUsedColors c ↔ ∃ v ∈ V(H), c v = some a := Iff.rfl

/-- Active colors used anywhere on `V` by `c : V → Option α`. -/
def partialUsedColorsUniv (c : V → Option α) : Set α := {a : α | ∃ v : V, c v = some a}

lemma partialUsedColorsUniv_def (c : V → Option α) :
    partialUsedColorsUniv c = {a : α | ∃ v : V, c v = some a} := rfl

@[simp, grind =]
theorem mem_partialUsedColorsUniv_iff {c : V → Option α} {a : α} :
    a ∈ partialUsedColorsUniv c ↔ ∃ v : V, c v = some a := Iff.rfl

/-- Active colors on `V(H)` form a subset of active colors on `V`. -/
theorem partialUsedColors_subset_partialUsedColorsUniv (H : Hypergraph V) (c : V → Option α) :
    H.partialUsedColors c ⊆ partialUsedColorsUniv c := fun _ ⟨v, _, hv⟩ ↦ ⟨v, hv⟩

private lemma isPartialCFColorable_of_partialUsedColorsUniv_le {H : Hypergraph V} {c : V → Option α}
    {k : ℕ} (hc : H.IsPartialCFColoring c) (hfin : (partialUsedColorsUniv c).Finite)
    (hle : (partialUsedColorsUniv c).ncard ≤ k) : H.IsPartialCFColorable k := by
  classical
  let _ : Fintype (partialUsedColorsUniv c) := hfin.fintype
  have hcard : Fintype.card (partialUsedColorsUniv c) ≤ k := by
    rwa [Set.ncard_eq_toFinset_card (partialUsedColorsUniv c) hfin, Set.Finite.card_toFinset] at hle
  let eqv := Fintype.equivFin (partialUsedColorsUniv c)
  let c' : V → Option (Fin k) := fun v ↦
    if h : (c v).isSome then
      some (Fin.castLE hcard (eqv ⟨(c v).get h, ⟨v, (Option.some_get h).symm⟩⟩))
    else none
  refine ⟨c', fun e he ↦ ?_⟩
  obtain ⟨v, hve, a, hcv, huniq⟩ := hc e he
  have hsome : (c v).isSome := by simp [hcv]
  refine ⟨v, hve, Fin.castLE hcard (eqv ⟨(c v).get hsome, ⟨v, (Option.some_get hsome).symm⟩⟩),
    by simp [c', hsome], fun w hwe hcw ↦ huniq w hwe ?_⟩
  dsimp only [c'] at hcw; split_ifs at hcw with hwsome
  simp only [Option.some.injEq] at hcw
  have hab := congrArg Subtype.val (eqv.injective (Fin.castLE_injective hcard hcw))
  dsimp only at hab
  exact (Option.some_get hwsome).symm.trans
    ((congrArg some hab).trans ((Option.some_get hsome).trans hcv))

/-- **Ambient active-palette characterization of partial `k`-CF-colorability.** -/
theorem isPartialCFColorable_iff_exists_partialUsedColorsUniv_ncard_le {H : Hypergraph V} {k : ℕ} :
    H.IsPartialCFColorable k ↔
      ∃ c : V → Option ℕ, H.IsPartialCFColoring c ∧
        (partialUsedColorsUniv c).Finite ∧ (partialUsedColorsUniv c).ncard ≤ k := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c, hc, hfin, hle⟩ ↦
    isPartialCFColorable_of_partialUsedColorsUniv_le hc hfin hle⟩
  refine ⟨fun v ↦ Option.map Fin.val (c v), hc.comp_of_injective Fin.val_injective, ?_⟩
  have hsub : partialUsedColorsUniv (fun v ↦ Option.map Fin.val (c v)) ⊆ ↑(Finset.range k) := by
    rintro n ⟨v, hv⟩; rcases h : c v with _ | a
    · simp [h] at hv
    · simp only [h, Option.map_some, Option.some.injEq] at hv
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (hv ▸ a.isLt))
  refine ⟨(Finset.finite_toSet _).subset hsub,
    (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans_eq ?_⟩
  rw [Set.ncard_coe_finset, Finset.card_range]

/-- **Vertex-set active-palette characterization of partial `k`-CF-colorability.** -/
theorem isPartialCFColorable_iff_exists_partialUsedColors_ncard_le {H : Hypergraph V} {k : ℕ} :
    H.IsPartialCFColorable k ↔
      ∃ c : V → Option ℕ, H.IsPartialCFColoring c ∧
        (H.partialUsedColors c).Finite ∧ (H.partialUsedColors c).ncard ≤ k := by
  classical
  refine ⟨fun h ↦ ?_, fun ⟨c, hc, hfin, hle⟩ ↦ ?_⟩
  · obtain ⟨c, hc, hfin, hle⟩ :=
      isPartialCFColorable_iff_exists_partialUsedColorsUniv_ncard_le.mp h
    have hsub := H.partialUsedColors_subset_partialUsedColorsUniv c
    exact ⟨c, hc, hfin.subset hsub, (Set.ncard_le_ncard hsub hfin).trans hle⟩
  · let c' : V → Option ℕ := fun v ↦ if v ∈ V(H) then c v else none
    have hc' : H.IsPartialCFColoring c' := (H.isPartialCFColoring_restrict_vertexSet c).mpr hc
    have heq : partialUsedColorsUniv c' = H.partialUsedColors c := by
      ext a; simp only [mem_partialUsedColorsUniv_iff, mem_partialUsedColors_iff, c']
      refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun ⟨v, hvV, hcv⟩ ↦ ⟨v, by simp [hvV, hcv]⟩⟩
      by_cases hvV : v ∈ V(H)
      · simp only [hvV, ↓reduceIte] at hv; exact ⟨v, hvV, hv⟩
      · simp [hvV] at hv
    exact isPartialCFColorable_of_partialUsedColorsUniv_le hc' (heq ▸ hfin) (heq ▸ hle)

end PartialAndTotalCFColorings

section CFChromaticNumbers

variable {V : Type*}

/-- The *partial conflict-free chromatic number* `H.cfChromaticNumber : ℕ∞`. -/
noncomputable def cfChromaticNumber (H : Hypergraph V) : ℕ∞ :=
  ⨅ k ∈ {k : ℕ | H.IsPartialCFColorable k}, (k : ℕ∞)

lemma cfChromaticNumber_def (H : Hypergraph V) :
    H.cfChromaticNumber = ⨅ k ∈ {k : ℕ | H.IsPartialCFColorable k}, (k : ℕ∞) := rfl

/-- The *total conflict-free chromatic number* `H.totalCFChromaticNumber : ℕ∞`. -/
noncomputable def totalCFChromaticNumber (H : Hypergraph V) : ℕ∞ :=
  ⨅ k ∈ {k : ℕ | H.IsTotalCFColorable k}, (k : ℕ∞)

lemma totalCFChromaticNumber_def (H : Hypergraph V) :
    H.totalCFChromaticNumber = ⨅ k ∈ {k : ℕ | H.IsTotalCFColorable k}, (k : ℕ∞) := rfl

/-- If `H` is partially `k`-CF-colorable, then `H.cfChromaticNumber ≤ k`. -/
theorem IsPartialCFColorable.cfChromaticNumber_le {H : Hypergraph V} {k : ℕ}
    (h : H.IsPartialCFColorable k) : H.cfChromaticNumber ≤ k := iInf₂_le k h

/-- If `H` is totally `k`-CF-colorable, then `H.totalCFChromaticNumber ≤ k`. -/
theorem IsTotalCFColorable.totalCFChromaticNumber_le {H : Hypergraph V} {k : ℕ}
    (h : H.IsTotalCFColorable k) : H.totalCFChromaticNumber ≤ k := iInf₂_le k h

/-- `H.cfChromaticNumber ≠ ⊤` iff `H` is partially `k`-CF-colorable for some `k : ℕ`. -/
theorem cfChromaticNumber_ne_top_iff_exists (H : Hypergraph V) :
    H.cfChromaticNumber ≠ ⊤ ↔ ∃ k : ℕ, H.IsPartialCFColorable k := by simp [cfChromaticNumber_def]

/-- `H.totalCFChromaticNumber ≠ ⊤` iff `H` is totally `k`-CF-colorable for some `k : ℕ`. -/
theorem totalCFChromaticNumber_ne_top_iff_exists (H : Hypergraph V) :
    H.totalCFChromaticNumber ≠ ⊤ ↔ ∃ k : ℕ, H.IsTotalCFColorable k := by
  simp [totalCFChromaticNumber_def]

private lemma cfChromaticNumber_eq_natCast_sInf {H : Hypergraph V}
    (hex : ∃ k : ℕ, H.IsPartialCFColorable k) :
    H.cfChromaticNumber = ((sInf {k : ℕ | H.IsPartialCFColorable k} : ℕ) : ℕ∞) :=
  le_antisymm (Nat.sInf_mem (s := {k : ℕ | H.IsPartialCFColorable k}) hex).cfChromaticNumber_le
    (by rw [cfChromaticNumber_def]; exact le_iInf₂ fun _ hk ↦ Nat.cast_le.mpr (Nat.sInf_le hk))

private lemma totalCFChromaticNumber_eq_natCast_sInf {H : Hypergraph V}
    (hex : ∃ k : ℕ, H.IsTotalCFColorable k) :
    H.totalCFChromaticNumber = ((sInf {k : ℕ | H.IsTotalCFColorable k} : ℕ) : ℕ∞) :=
  le_antisymm (Nat.sInf_mem (s := {k : ℕ | H.IsTotalCFColorable k}) hex).totalCFChromaticNumber_le
    (by rw [totalCFChromaticNumber_def]; exact le_iInf₂ fun _ hk ↦ Nat.cast_le.mpr (Nat.sInf_le hk))

/-- For every `k : ℕ`, `H.cfChromaticNumber ≤ k` iff `H.IsPartialCFColorable k`. -/
theorem cfChromaticNumber_le_iff_isPartialCFColorable (H : Hypergraph V) (k : ℕ) :
    H.cfChromaticNumber ≤ k ↔ H.IsPartialCFColorable k := by
  refine ⟨fun hle ↦ ?_, IsPartialCFColorable.cfChromaticNumber_le⟩
  obtain ⟨m, hm⟩ :=
    H.cfChromaticNumber_ne_top_iff_exists.mp (hle.trans_lt (ENat.natCast_lt_top k)).ne
  rw [cfChromaticNumber_eq_natCast_sInf ⟨m, hm⟩, Nat.cast_le] at hle
  exact (Nat.sInf_mem (s := {n : ℕ | H.IsPartialCFColorable n}) ⟨m, hm⟩).mono hle

/-- For every `k : ℕ`, `H.totalCFChromaticNumber ≤ k` iff `H.IsTotalCFColorable k`. -/
theorem totalCFChromaticNumber_le_iff_isTotalCFColorable (H : Hypergraph V) (k : ℕ) :
    H.totalCFChromaticNumber ≤ k ↔ H.IsTotalCFColorable k := by
  refine ⟨fun hle ↦ ?_, IsTotalCFColorable.totalCFChromaticNumber_le⟩
  obtain ⟨m, hm⟩ :=
    H.totalCFChromaticNumber_ne_top_iff_exists.mp (hle.trans_lt (ENat.natCast_lt_top k)).ne
  rw [totalCFChromaticNumber_eq_natCast_sInf ⟨m, hm⟩, Nat.cast_le] at hle
  exact (Nat.sInf_mem (s := {n : ℕ | H.IsTotalCFColorable n}) ⟨m, hm⟩).mono hle

/-- Exact value characterization of `H.cfChromaticNumber = k` in `ℕ∞`. -/
theorem cfChromaticNumber_eq_iff (H : Hypergraph V) (k : ℕ) :
    H.cfChromaticNumber = k ↔ H.IsPartialCFColorable k ∧ ∀ m < k, ¬ H.IsPartialCFColorable m :=
  ⟨fun h ↦ ⟨(H.cfChromaticNumber_le_iff_isPartialCFColorable k).mp h.le,
    fun _ hm hcm ↦ hm.not_ge (Nat.cast_le.mp (h ▸ hcm.cfChromaticNumber_le))⟩,
   fun ⟨hk, hmin⟩ ↦ le_antisymm hk.cfChromaticNumber_le (by
    rw [cfChromaticNumber_def]
    exact le_iInf₂ fun m hm ↦ Nat.cast_le.mpr (not_lt.mp fun hlt ↦ hmin m hlt hm))⟩

/-- Successor characterization of `H.cfChromaticNumber = k + 1`. -/
theorem cfChromaticNumber_eq_succ_iff (H : Hypergraph V) (k : ℕ) :
    H.cfChromaticNumber = (k + 1 : ℕ) ↔
      H.IsPartialCFColorable (k + 1) ∧ ¬ H.IsPartialCFColorable k := by
  rw [cfChromaticNumber_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 k (Nat.lt_succ_self k)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ hm hmcol ↦ h2 (hmcol.mono (Nat.lt_succ_iff.mp hm))⟩⟩

/-- Exact value characterization of `H.totalCFChromaticNumber = k` in `ℕ∞`. -/
theorem totalCFChromaticNumber_eq_iff (H : Hypergraph V) (k : ℕ) :
    H.totalCFChromaticNumber = k ↔ H.IsTotalCFColorable k ∧ ∀ m < k, ¬ H.IsTotalCFColorable m :=
  ⟨fun h ↦ ⟨(H.totalCFChromaticNumber_le_iff_isTotalCFColorable k).mp h.le,
    fun _ hm hcm ↦ hm.not_ge (Nat.cast_le.mp (h ▸ hcm.totalCFChromaticNumber_le))⟩,
   fun ⟨hk, hmin⟩ ↦ le_antisymm hk.totalCFChromaticNumber_le (by
    rw [totalCFChromaticNumber_def]
    exact le_iInf₂ fun m hm ↦ Nat.cast_le.mpr (not_lt.mp fun hlt ↦ hmin m hlt hm))⟩

/-- Successor characterization of `H.totalCFChromaticNumber = k + 1`. -/
theorem totalCFChromaticNumber_eq_succ_iff (H : Hypergraph V) (k : ℕ) :
    H.totalCFChromaticNumber = (k + 1 : ℕ) ↔
      H.IsTotalCFColorable (k + 1) ∧ ¬ H.IsTotalCFColorable k := by
  rw [totalCFChromaticNumber_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 k (Nat.lt_succ_self k)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ hm hmcol ↦ h2 (hmcol.mono (Nat.lt_succ_iff.mp hm))⟩⟩

/-- **Every totally `k`-CF-colorable hypergraph is partially `k`-CF-colorable.** -/
theorem IsTotalCFColorable.isPartialCFColorable {H : Hypergraph V} {k : ℕ}
    (h : H.IsTotalCFColorable k) : H.IsPartialCFColorable k :=
  let ⟨c, hc⟩ := h; ⟨fun v ↦ some (c v), isPartialCFColoring_some_iff.mpr hc⟩

/-- **Every partially `k`-CF-colorable hypergraph is totally `(k + 1)`-CF-colorable** by assigning
the reserve color `Fin.last k` to all uncolored vertices. -/
theorem IsPartialCFColorable.isTotalCFColorable_succ {H : Hypergraph V} {k : ℕ}
    (h : H.IsPartialCFColorable k) : H.IsTotalCFColorable (k + 1) := by
  obtain ⟨c, hc⟩ := h
  let cTot : V → Fin (k + 1) := fun v ↦
    match c v with | some a => Fin.castSucc a | none => Fin.last k
  refine ⟨cTot, fun e he ↦ ?_⟩
  obtain ⟨v, hve, a, hcv, huniq⟩ := hc e he
  refine ⟨v, hve, fun w hwe hcw ↦ huniq w hwe ?_⟩
  have hcv_tot : cTot v = Fin.castSucc a := by simp [cTot, hcv]
  rw [hcv_tot] at hcw; dsimp only [cTot] at hcw
  split at hcw
  · rename_i b hcw_eq; exact hcw_eq.trans (congrArg some (Fin.castSucc_inj.mp hcw))
  · exact absurd hcw (Fin.castSucc_ne_last a).symm

/-- **Partial CF chromatic number never exceeds total CF chromatic number.** -/
theorem cfChromaticNumber_le_totalCFChromaticNumber (H : Hypergraph V) :
    H.cfChromaticNumber ≤ H.totalCFChromaticNumber := by
  rw [totalCFChromaticNumber_def]
  exact le_iInf₂ fun _ hk ↦ hk.isPartialCFColorable.cfChromaticNumber_le

/-- **Total CF chromatic number exceeds partial CF chromatic number by at most `1`.** -/
theorem totalCFChromaticNumber_le_cfChromaticNumber_add_one (H : Hypergraph V) :
    H.totalCFChromaticNumber ≤ H.cfChromaticNumber + 1 := by
  by_cases htop : H.cfChromaticNumber = ⊤
  · simp [htop]
  · obtain ⟨k, hk⟩ := H.cfChromaticNumber_ne_top_iff_exists.mp htop
    have hm := Nat.sInf_mem (s := {n : ℕ | H.IsPartialCFColorable n}) ⟨k, hk⟩
    rw [cfChromaticNumber_eq_natCast_sInf ⟨k, hk⟩, ← Nat.cast_add_one]
    exact hm.isTotalCFColorable_succ.totalCFChromaticNumber_le

/-- If `∅ ∈ E(H)`, then `H.cfChromaticNumber = ⊤`. -/
theorem cfChromaticNumber_eq_top_of_empty_mem {H : Hypergraph V} (hemp : ∅ ∈ E(H)) :
    H.cfChromaticNumber = ⊤ := by
  by_contra hne
  obtain ⟨_, _, hc⟩ := H.cfChromaticNumber_ne_top_iff_exists.mp hne
  exact (hc.hasNonemptyEdges ∅ hemp).ne_empty rfl

/-- If `∅ ∈ E(H)`, then `H.totalCFChromaticNumber = ⊤`. -/
theorem totalCFChromaticNumber_eq_top_of_empty_mem {H : Hypergraph V} (hemp : ∅ ∈ E(H)) :
    H.totalCFChromaticNumber = ⊤ := by
  by_contra hne
  obtain ⟨_, _, hc⟩ := H.totalCFChromaticNumber_ne_top_iff_exists.mp hne
  exact (hc.hasNonemptyEdges ∅ hemp).ne_empty rfl

/-- When `V(H)` is finite and `H` has nonempty hyperedges, `H` is partially `H.order`-CF-colorable
by coloring `V(H)` injectively and leaving `V \ V(H)` uncolored. -/
theorem HasNonemptyEdges.isPartialCFColorable_order {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) : H.IsPartialCFColorable H.order := by
  classical
  let _ : Fintype V(H) := hV.fintype
  have hord : Fintype.card V(H) = H.order := by
    rw [order_def, Set.ncard_eq_toFinset_card V(H) hV, Set.Finite.card_toFinset]
  let eqv : V(H) ≃ Fin H.order := hord ▸ Fintype.equivFin V(H)
  let c : V → Option (Fin H.order) := fun v ↦ if hv : v ∈ V(H) then some (eqv ⟨v, hv⟩) else none
  refine ⟨c, fun e he ↦ ?_⟩
  obtain ⟨v, hve⟩ := hne e he
  have hvV : v ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hve
  refine ⟨v, hve, eqv ⟨v, hvV⟩, by simp [c, hvV], fun w hwe hcw ↦ ?_⟩
  have hwV : w ∈ V(H) := H.mem_vertexSet_of_mem_edgeSet he hwe
  simp only [c, hwV, ↓reduceDIte, Option.some.injEq] at hcw
  exact congrArg Subtype.val (eqv.injective hcw)

/-- When `V(H)` is finite and `H` has nonempty hyperedges, `H.cfChromaticNumber ≤ H.order`. -/
theorem HasNonemptyEdges.cfChromaticNumber_le_order {H : Hypergraph V} (hV : V(H).Finite)
    (hne : H.HasNonemptyEdges) : H.cfChromaticNumber ≤ H.order :=
  (hne.isPartialCFColorable_order hV).cfChromaticNumber_le

/-- **Finite feasibility characterization for partial CF-coloring.** -/
theorem cfChromaticNumber_ne_top_iff_hasNonemptyEdges {H : Hypergraph V} (hV : V(H).Finite) :
    H.cfChromaticNumber ≠ ⊤ ↔ H.HasNonemptyEdges :=
  ⟨fun hne ↦ let ⟨_, _, hc⟩ := H.cfChromaticNumber_ne_top_iff_exists.mp hne; hc.hasNonemptyEdges,
    fun hne ↦ ((hne.cfChromaticNumber_le_order hV).trans_lt (ENat.natCast_lt_top H.order)).ne⟩

/-- **Finite feasibility characterization for total CF-coloring.** -/
theorem totalCFChromaticNumber_ne_top_iff_hasNonemptyEdges {H : Hypergraph V} (hV : V(H).Finite) :
    H.totalCFChromaticNumber ≠ ⊤ ↔ H.HasNonemptyEdges :=
  ⟨fun hne ↦ let ⟨_, _, hc⟩ := H.totalCFChromaticNumber_ne_top_iff_exists.mp hne;
      hc.hasNonemptyEdges,
    fun hne ↦ ((hne.isPartialCFColorable_order hV).isTotalCFColorable_succ.totalCFChromaticNumber_le
      |>.trans_lt (ENat.natCast_lt_top (H.order + 1))).ne⟩

end CFChromaticNumbers

end Hypergraph

namespace SimpleGraph

section GraphHypergraphs

variable {V : Type*}

/-- The *`2`-uniform edge hypergraph* of `G`: vertex set `Set.univ`, hyperedges `{{u, v} | Adj}`. -/
def toEdgeHypergraph (G : SimpleGraph V) : Hypergraph V where
  vertexSet := Set.univ
  edgeSet := {e : Set V | ∃ u v : V, G.Adj u v ∧ e = {u, v}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma toEdgeHypergraph_def (G : SimpleGraph V) :
    G.toEdgeHypergraph = ⟨Set.univ, {e | ∃ u v, G.Adj u v ∧ e = {u, v}},
      fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp]
theorem toEdgeHypergraph_vertexSet (G : SimpleGraph V) :
    G.toEdgeHypergraph.vertexSet = Set.univ := rfl

theorem toEdgeHypergraph_edgeSet (G : SimpleGraph V) :
    G.toEdgeHypergraph.edgeSet = {e : Set V | ∃ u v : V, G.Adj u v ∧ e = {u, v}} := rfl

@[simp, grind =]
theorem mem_toEdgeHypergraph_edgeSet_iff {G : SimpleGraph V} {e : Set V} :
    e ∈ G.toEdgeHypergraph.edgeSet ↔ ∃ u v : V, G.Adj u v ∧ e = {u, v} := Iff.rfl

/-- Every edge hypergraph `G.toEdgeHypergraph` is `2`-uniform. -/
theorem isUniform_toEdgeHypergraph (G : SimpleGraph V) : G.toEdgeHypergraph.IsUniform 2 := by
  rintro _ ⟨u, v, hadj, rfl⟩; exact ⟨(Set.finite_singleton v).insert u, Set.ncard_pair hadj.ne⟩

/-- Every edge hypergraph `G.toEdgeHypergraph` has nonempty hyperedges. -/
theorem hasNonemptyEdges_toEdgeHypergraph (G : SimpleGraph V) :
    G.toEdgeHypergraph.HasNonemptyEdges :=
  G.isUniform_toEdgeHypergraph.hasNonemptyEdges (by decide)

/-- On a finite decidable graph, `G.toEdgeHypergraph = G.toUniformHypergraph.toHypergraph`. -/
theorem toEdgeHypergraph_eq_toUniformHypergraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toEdgeHypergraph = G.toUniformHypergraph.toHypergraph := by
  ext x
  · simp
  · rw [mem_toEdgeHypergraph_edgeSet_iff, TauCeti.UniformHypergraph.toHypergraph_edgeSet]
    refine ⟨fun ⟨u, v, hadj, h⟩ ↦ ⟨{u, v}, G.insert_mem_toUniformHypergraph_edges.mpr hadj, by
      simpa using h.symm⟩, ?_⟩
    rintro ⟨f, hf, rfl⟩
    obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp (G.toUniformHypergraph.edge_card f hf)
    exact ⟨u, v, G.insert_mem_toUniformHypergraph_edges.mp hf, by simp⟩

/-- **Total CF colorings of `G.toEdgeHypergraph` are proper vertex colorings of `G`.** -/
theorem isTotalCFColoring_toEdgeHypergraph_iff {α : Type*} (G : SimpleGraph V) (c : V → α) :
    G.toEdgeHypergraph.IsTotalCFColoring c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  rw [Hypergraph.isTotalCFColoring_iff]
  refine ⟨fun hc u v hadj heq ↦ ?_, fun hprop e he ↦ ?_⟩
  · obtain ⟨w, hw, huniq⟩ := hc {u, v} ⟨u, v, hadj, rfl⟩
    rcases hw with rfl | hwu
    · exact hadj.ne (huniq v (Or.inr rfl) heq.symm).symm
    · have hwv : w = v := hwu; subst hwv; exact hadj.ne (huniq u (Or.inl rfl) heq)
  · obtain ⟨u, v, hadj, rfl⟩ := he
    refine ⟨u, Or.inl rfl, fun w hw heq ↦ ?_⟩
    rcases hw with rfl | hwu
    · rfl
    · have hwv : w = v := hwu; subst hwv; exact absurd heq.symm (hprop hadj)

/-- **Total `k`-CF-colorability of `G.toEdgeHypergraph` coincides with `G.Colorable k`.** -/
@[simp]
theorem isTotalCFColorable_toEdgeHypergraph_iff (G : SimpleGraph V) (k : ℕ) :
    G.toEdgeHypergraph.IsTotalCFColorable k ↔ G.Colorable k := by
  rw [Hypergraph.isTotalCFColorable_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨Coloring.mk c fun hadj ↦
      (G.isTotalCFColoring_toEdgeHypergraph_iff c).mp hc hadj⟩,
    fun ⟨C⟩ ↦ ⟨C, (G.isTotalCFColoring_toEdgeHypergraph_iff C).mpr fun _ _ h ↦ C.valid h⟩⟩

/-- **The total CF chromatic number of `G.toEdgeHypergraph` equals `G.chromaticNumber`.** -/
@[simp]
theorem totalCFChromaticNumber_toEdgeHypergraph (G : SimpleGraph V) :
    G.toEdgeHypergraph.totalCFChromaticNumber = G.chromaticNumber := by
  refine le_antisymm ?_ ?_
  · rw [chromaticNumber_eq_biInf]
    exact le_iInf₂ fun k hk ↦
      ((G.isTotalCFColorable_toEdgeHypergraph_iff k).mpr hk).totalCFChromaticNumber_le
  · rw [Hypergraph.totalCFChromaticNumber_def]
    exact le_iInf₂ fun k hk ↦ by
      rw [chromaticNumber_eq_biInf]
      exact iInf₂_le k ((G.isTotalCFColorable_toEdgeHypergraph_iff k).mp hk)

/-- **Total CF colorings of `G.closedNeighborhoodHypergraph` equal `G.IsClosedCFColoring`.** -/
theorem isTotalCFColoring_closedNeighborhoodHypergraph_iff {α : Type*} (G : SimpleGraph V)
    (c : V → α) : G.closedNeighborhoodHypergraph.IsTotalCFColoring c ↔ G.IsClosedCFColoring c := by
  simp [Hypergraph.isTotalCFColoring_iff, isClosedCFColoring_iff,
    closedNeighborhoodHypergraph_edgeSet]

/-- **Total `k`-CF-colorability of `G.closedNeighborhoodHypergraph` equals
`G.IsClosedCFColorable k`.** -/
@[simp]
theorem isTotalCFColorable_closedNeighborhoodHypergraph_iff (G : SimpleGraph V) (k : ℕ) :
    G.closedNeighborhoodHypergraph.IsTotalCFColorable k ↔ G.IsClosedCFColorable k := by
  simp [Hypergraph.isTotalCFColorable_iff, isClosedCFColorable_iff]

/-- **Total CF chromatic number of `G.closedNeighborhoodHypergraph` equals
`G.closedCFChromaticNumber`.** -/
@[simp]
theorem totalCFChromaticNumber_closedNeighborhoodHypergraph (G : SimpleGraph V) :
    G.closedNeighborhoodHypergraph.totalCFChromaticNumber = G.closedCFChromaticNumber := by
  refine le_antisymm ?_ ?_
  · rw [closedCFChromaticNumber_def]
    exact le_iInf₂ fun k hk ↦
      ((G.isTotalCFColorable_closedNeighborhoodHypergraph_iff k).mpr hk).totalCFChromaticNumber_le
  · rw [Hypergraph.totalCFChromaticNumber_def]
    exact le_iInf₂ fun k hk ↦
      ((G.isTotalCFColorable_closedNeighborhoodHypergraph_iff k).mp hk).closedCFChromaticNumber_le

/-- **`G.openNeighborhoodHypergraph` has nonempty hyperedges iff `G` has no isolated vertices.** -/
theorem hasNonemptyEdges_openNeighborhoodHypergraph_iff (G : SimpleGraph V) :
    G.openNeighborhoodHypergraph.HasNonemptyEdges ↔ ∀ v : V, ∃ w : V, G.Adj v w := by
  rw [Hypergraph.hasNonemptyEdges_def, openNeighborhoodHypergraph_edgeSet]
  refine ⟨fun h v ↦ ?_, fun h e he ↦ ?_⟩
  · obtain ⟨w, hw⟩ := h (G.neighborSet v) ⟨v, rfl⟩; exact ⟨w, hw⟩
  · obtain ⟨v, rfl⟩ := he; obtain ⟨w, hw⟩ := h v; exact ⟨w, hw⟩

end GraphHypergraphs

end SimpleGraph

namespace Hypergraph

section Witnesses

/-- **Single-edge partial CF chromatic number (`Fin 2`).** -/
theorem cfChromaticNumber_top_toEdgeHypergraph_fin2 :
    (⊤ : SimpleGraph (Fin 2)).toEdgeHypergraph.cfChromaticNumber = 1 := by
  rw [show (1 : ℕ∞) = ((0 + 1 : ℕ) : ℕ∞) by rfl, cfChromaticNumber_eq_succ_iff]
  refine ⟨⟨fun | 0 => some 0 | 1 => none, ?_⟩, ?_⟩
  · rintro _ ⟨u, v, hadj, rfl⟩; refine ⟨0, ?_, 0, rfl, fun w _ hcw ↦ ?_⟩
    · fin_cases u <;> fin_cases v <;> simp_all
    · fin_cases w <;> simp_all
  · rw [isPartialCFColorable_zero_iff]; intro hemp
    have hmem : ({(0 : Fin 2), 1} : Set (Fin 2)) ∈
        (⊤ : SimpleGraph (Fin 2)).toEdgeHypergraph.edgeSet := ⟨0, 1, by decide, rfl⟩
    rw [hemp] at hmem; exact hmem

/-- **Single-edge total CF chromatic number (`Fin 2`)**, witnessing sharpness of `≤ + 1`. -/
theorem totalCFChromaticNumber_top_toEdgeHypergraph_fin2 :
    (⊤ : SimpleGraph (Fin 2)).toEdgeHypergraph.totalCFChromaticNumber = 2 := by
  rw [SimpleGraph.totalCFChromaticNumber_toEdgeHypergraph, SimpleGraph.chromaticNumber_top]; rfl

/-- **Smorodinsky's `3`-antenna hypergraph** on `Fin 3`, with hyperedge set
`{{0}, {1}, {2}, {0, 1}, {1, 2}, {0, 1, 2}}`. -/
def threeAntennaHypergraph : Hypergraph (Fin 3) where
  vertexSet := Set.univ
  edgeSet := {{0}, {1}, {2}, {0, 1}, {1, 2}, {0, 1, 2}}
  subset_vertexSet_of_mem_edgeSet' _ _ := Set.subset_univ _

lemma threeAntennaHypergraph_def :
    threeAntennaHypergraph =
      ⟨Set.univ, {{0}, {1}, {2}, {0, 1}, {1, 2}, {0, 1, 2}}, fun _ _ ↦ Set.subset_univ _⟩ := rfl

@[simp]
theorem threeAntennaHypergraph_vertexSet : V(threeAntennaHypergraph) = Set.univ := rfl

theorem threeAntennaHypergraph_edgeSet :
    E(threeAntennaHypergraph) = {{0}, {1}, {2}, {0, 1}, {1, 2}, {0, 1, 2}} := rfl

/-- The primal graph of `threeAntennaHypergraph` is the complete graph `⊤` (`K_3`). -/
theorem primalGraph_threeAntennaHypergraph : threeAntennaHypergraph.primalGraph = ⊤ := by
  ext u v; simp only [primalGraph_adj, SimpleGraph.top_adj]
  refine ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, huv, {0, 1, 2}, ?_, ?_, ?_⟩⟩
  · simp [threeAntennaHypergraph_edgeSet]
  · fin_cases u <;> simp
  · fin_cases v <;> simp

/-- The primal graph of `threeAntennaHypergraph` has ordinary chromatic number `3`. -/
theorem chromaticNumber_primalGraph_threeAntennaHypergraph :
    threeAntennaHypergraph.primalGraph.chromaticNumber = 3 := by
  rw [primalGraph_threeAntennaHypergraph, SimpleGraph.chromaticNumber_top]; rfl

private lemma isTotalCFColorable_two_threeAntennaHypergraph :
    threeAntennaHypergraph.IsTotalCFColorable 2 := by
  let c : Fin 3 → Fin 2 := ![0, 1, 0]
  refine ⟨c, ?_⟩
  rw [isTotalCFColoring_iff, threeAntennaHypergraph_edgeSet]
  rintro e (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨0, by simp, fun w hw _ ↦ by simpa using hw⟩
  · exact ⟨1, by simp, fun w hw _ ↦ by simpa using hw⟩
  · exact ⟨2, by simp, fun w hw _ ↦ by simpa using hw⟩
  · refine ⟨0, by simp, fun w hw hcw ↦ ?_⟩; fin_cases w <;> simp [c] at hw hcw ⊢
  · refine ⟨1, by simp, fun w hw hcw ↦ ?_⟩; fin_cases w <;> simp [c] at hw hcw ⊢
  · refine ⟨1, by simp, fun w _ hcw ↦ ?_⟩; fin_cases w <;> simp [c] at hcw ⊢

private lemma not_isPartialCFColorable_one_threeAntennaHypergraph :
    ¬ threeAntennaHypergraph.IsPartialCFColorable 1 := by
  rintro ⟨c, hc⟩
  have hsing : ∀ i : Fin 3, {i} ∈ E(threeAntennaHypergraph) := fun i ↦ by
    fin_cases i <;> simp [threeAntennaHypergraph_edgeSet]
  have hci : ∀ i : Fin 3, c i = some 0 := fun i ↦ by
    obtain ⟨v, hv, a, hcv, _⟩ := hc {i} (hsing i)
    have hvi : v = i := Set.mem_singleton_iff.mp hv; subst hvi
    exact hcv.trans (congrArg some (Subsingleton.elim a 0))
  obtain ⟨v, _, a, _, huniq⟩ := hc {0, 1} (by simp [threeAntennaHypergraph_edgeSet])
  have ha0 : a = 0 := Subsingleton.elim a 0; subst ha0
  exact absurd ((huniq 0 (by simp) (hci 0)).trans (huniq 1 (by simp) (hci 1)).symm) (by decide)

/-- **Smorodinsky's `3`-antenna hypergraph has partial CF chromatic number `2`.** -/
theorem cfChromaticNumber_threeAntennaHypergraph :
    threeAntennaHypergraph.cfChromaticNumber = 2 := by
  rw [show (2 : ℕ∞) = ((1 + 1 : ℕ) : ℕ∞) by rfl, cfChromaticNumber_eq_succ_iff]
  exact ⟨isTotalCFColorable_two_threeAntennaHypergraph.isPartialCFColorable,
    not_isPartialCFColorable_one_threeAntennaHypergraph⟩

/-- **Smorodinsky's `3`-antenna hypergraph has total CF chromatic number `2`.** -/
theorem totalCFChromaticNumber_threeAntennaHypergraph :
    threeAntennaHypergraph.totalCFChromaticNumber = 2 := by
  rw [show (2 : ℕ∞) = ((1 + 1 : ℕ) : ℕ∞) by rfl, totalCFChromaticNumber_eq_succ_iff]
  exact ⟨isTotalCFColorable_two_threeAntennaHypergraph,
    fun h1 ↦ not_isPartialCFColorable_one_threeAntennaHypergraph h1.isPartialCFColorable⟩

end Witnesses

end Hypergraph
