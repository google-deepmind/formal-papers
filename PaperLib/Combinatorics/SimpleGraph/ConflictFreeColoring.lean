module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring

/-!
# Closed-Neighborhood Conflict-Free Colorings on Simple Graphs

Reusable Layer-3 theory of improper closed-neighborhood conflict-free vertex colorings on canonical
Mathlib `SimpleGraph` carriers:

- **Colorings (`SimpleGraph.IsClosedCFColoring`)**: a map `c : V → α` such that every closed
  neighborhood `G.closedNeighborSet v` contains a vertex whose color occurs uniquely within that
  closed neighborhood. Includes proper-coloring embedding (`Coloring.isClosedCFColoring`),
  injective recoloring, isomorphism invariance, finite `Finset` equivalence, and computable
  decidability on finite graphs.
- **Colorability (`SimpleGraph.IsClosedCFColorable`)**: existence of a closed-neighborhood
  conflict-free coloring with `Fin k`, monotonicity in `k`, bridge from `SimpleGraph.Colorable`,
  isomorphism invariance, exact characterizations at `k = 0` and `k = 1`, finite upper bound
  `Nat.card V`, the complete-graph bound `k = 2`, vertex-deletion and edge-deletion equivalences,
  and computable decidability on finite graphs.
- **Chromatic parameter (`SimpleGraph.closedCFChromaticNumber`)**: `ℕ∞`-valued infimum
  $\chi_{\mathrm{iCFc}}(G) = \inf \{k \in \mathbb{N} \mid G \text{ is } k\text{-CF-colorable}\}$,
  matching Mathlib's `SimpleGraph.chromaticNumber`, with `≤` characterization, upper bound
  $\chi_{\mathrm{iCFc}}(G) \le \chi(G)$, guarded `.toNat` realization, isomorphism invariance,
  and exact values on `⊥` and `⊤`.
- **Criticality (`SimpleGraph.IsClosedCFColorCritical`)**: `k`-criticality requiring
  $\chi_{\mathrm{iCFc}}(G) = k$ and strict drop under every single-vertex deletion and every
  single-edge deletion, with isomorphism invariance and explicit characterizations at `k + 1` and
  `k = 4`.
- **Under standard Lean axioms, concrete witnesses and sharpness**: nontrivial positive/negative
  witnesses on `Fin 2`,
  criticality witness $K_2$, and the chorded $5$-cycle `SimpleGraph.c5ChordGraph` ($C_5 + e$),
  proved unconditionally to be straight-line planar, topologically planar, and to satisfy
  $\chi_{\mathrm{iCFc}}(C_5 + e) = 3$ while failing $3$-criticality.
- **Planar upper bounds (`@[megatheorem_corollary]`)**: Four-Color consequences yielding
  `IsClosedCFColorable 4`, `closedCFChromaticNumber ≤ 4`, `closedCFChromaticNumber = 4 ↔ ¬ ... 3`,
  and `4`-criticality characterizations for Wagner-planar, topologically planar, and straight-line
  planar graphs.

## Main declarations

- **Colorings**: `SimpleGraph.IsClosedCFColoring`, `SimpleGraph.isClosedCFColoring_def`,
  `SimpleGraph.isClosedCFColoring_iff`, `SimpleGraph.IsClosedCFColoring.comp_of_injective`,
  `SimpleGraph.Iso.isClosedCFColoring_comp_iff`, `SimpleGraph.Coloring.isClosedCFColoring`,
  `SimpleGraph.isClosedCFColoring_iff_closedNeighborFinset`,
  `SimpleGraph.decidableIsClosedCFColoring`.
- **Colorability & deletions**: `SimpleGraph.IsClosedCFColorable`,
  `SimpleGraph.isClosedCFColorable_def`, `SimpleGraph.isClosedCFColorable_iff`,
  `SimpleGraph.IsClosedCFColorable.mono`, `SimpleGraph.Colorable.isClosedCFColorable`,
  `SimpleGraph.Iso.isClosedCFColorable_iff`, `SimpleGraph.isClosedCFColorable_zero_iff`,
  `SimpleGraph.isClosedCFColorable_one_iff`, `SimpleGraph.isClosedCFColorable_bot`,
  `SimpleGraph.isClosedCFColorable_of_finite`, `SimpleGraph.isClosedCFColorable_two_top`,
  `SimpleGraph.not_isClosedCFColorable_one_top_of_nontrivial`,
  `SimpleGraph.decidableIsClosedCFColorable`, `SimpleGraph.induceComplSingletonIso`,
  `SimpleGraph.isClosedCFColorable_induce_complSingleton_iff`,
  `SimpleGraph.isClosedCFColorable_induce_complSingleton_iff_exists`,
  `SimpleGraph.mem_closedNeighborSet_deleteEdges_singleton`,
  `SimpleGraph.forall_deleteEdges_isClosedCFColorable_iff`.
- **Chromatic number**: `SimpleGraph.closedCFChromaticNumber`,
  `SimpleGraph.closedCFChromaticNumber_def`,
  `SimpleGraph.IsClosedCFColorable.closedCFChromaticNumber_le`,
  `SimpleGraph.closedCFChromaticNumber_ne_top_iff_exists`,
  `SimpleGraph.closedCFChromaticNumber_le_iff_isClosedCFColorable`,
  `SimpleGraph.closedCFChromaticNumber_le_chromaticNumber`,
  `SimpleGraph.Iso.closedCFChromaticNumber_eq`,
  `SimpleGraph.exists_isClosedCFColorable_closedCFChromaticNumber_toNat`,
  `SimpleGraph.isClosedCFColorable_closedCFChromaticNumber_toNat_of_finite`,
  `SimpleGraph.closedCFChromaticNumber_eq_iff`,
  `SimpleGraph.closedCFChromaticNumber_eq_succ_iff`,
  `SimpleGraph.closedCFChromaticNumber_eq_zero_iff`,
  `SimpleGraph.closedCFChromaticNumber_bot_of_nonempty`,
  `SimpleGraph.closedCFChromaticNumber_top_of_nontrivial`.
- **Criticality**: `SimpleGraph.IsClosedCFColorCritical`,
  `SimpleGraph.isClosedCFColorCritical_def`, `SimpleGraph.isClosedCFColorCritical_iff`,
  `SimpleGraph.Iso.isClosedCFColorCritical_iff`, `SimpleGraph.isClosedCFColorCritical_succ_iff`,
  `SimpleGraph.isClosedCFColorCritical_four_iff`.
- **Witnesses (under standard Lean axioms) & sharpness**:
  `SimpleGraph.exists_nontrivial_isClosedCFColorable`,
  `SimpleGraph.exists_nontrivial_not_isClosedCFColorable_one`,
  `SimpleGraph.isClosedCFColorCritical_two_top_fin2`,
  `SimpleGraph.not_isClosedCFColorCritical_two_bot_fin2`,
  `SimpleGraph.exists_nontrivial_isClosedCFColorCritical`,
  `SimpleGraph.exists_nontrivial_not_isClosedCFColorCritical`,
  `SimpleGraph.c5ChordGraph`, `SimpleGraph.isClosedCFColorable_three_c5ChordGraph`,
  `SimpleGraph.not_isClosedCFColorable_two_c5ChordGraph`,
  `SimpleGraph.closedCFChromaticNumber_c5ChordGraph`,
  `SimpleGraph.isStraightLinePlanar_c5ChordGraph`,
  `SimpleGraph.isTopologicallyPlanar_c5ChordGraph`,
  `SimpleGraph.exists_nontrivial_not_isClosedCFColorable_two`,
  `SimpleGraph.not_isClosedCFColorCritical_three_c5ChordGraph`.
- **Planar upper bounds (`@[megatheorem_corollary]`)**:
  `SimpleGraph.IsWagnerPlanar.isClosedCFColorable_four`,
  `SimpleGraph.IsTopologicallyPlanar.isClosedCFColorable_four`,
  `SimpleGraph.IsStraightLinePlanar.isClosedCFColorable_four`,
  `SimpleGraph.IsWagnerPlanar.closedCFChromaticNumber_le_four`,
  `SimpleGraph.IsTopologicallyPlanar.closedCFChromaticNumber_le_four`,
  `SimpleGraph.IsStraightLinePlanar.closedCFChromaticNumber_le_four`,
  `SimpleGraph.IsWagnerPlanar.closedCFChromaticNumber_eq_four_iff`,
  `SimpleGraph.IsTopologicallyPlanar.closedCFChromaticNumber_eq_four_iff`,
  `SimpleGraph.IsStraightLinePlanar.closedCFChromaticNumber_eq_four_iff`,
  `SimpleGraph.IsWagnerPlanar.isClosedCFColorCritical_four_iff`,
  `SimpleGraph.IsTopologicallyPlanar.isClosedCFColorCritical_four_iff`,
  `SimpleGraph.IsStraightLinePlanar.isClosedCFColorCritical_four_iff`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Closed-Neighborhood Conflict-Free Colorings -/

section ClosedCFColoring

variable {V W α β : Type*}

/-- A vertex coloring `c : V → α` of a simple graph `G` is **closed-neighborhood conflict-free**
if every closed neighborhood $N_G[v]$ contains a vertex $u \in N_G[v]$ whose color $c(u)$ appears
uniquely on $N_G[v]$. The coloring need not be proper. -/
def IsClosedCFColoring (G : SimpleGraph V) (c : V → α) : Prop :=
  ∀ v : V, ∃ u ∈ G.closedNeighborSet v, ∀ w ∈ G.closedNeighborSet v, c w = c u → w = u

/-- Definitional expansion of `SimpleGraph.IsClosedCFColoring`. -/
lemma isClosedCFColoring_def (G : SimpleGraph V) (c : V → α) :
    G.IsClosedCFColoring c =
      (∀ v : V, ∃ u ∈ G.closedNeighborSet v, ∀ w ∈ G.closedNeighborSet v, c w = c u → w = u) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsClosedCFColoring`. -/
@[simp, grind =]
lemma isClosedCFColoring_iff (G : SimpleGraph V) (c : V → α) :
    G.IsClosedCFColoring c ↔
      ∀ v : V, ∃ u ∈ G.closedNeighborSet v, ∀ w ∈ G.closedNeighborSet v, c w = c u → w = u :=
  Iff.rfl

/-- Post-composing a closed-neighborhood conflict-free coloring with an injective map on colors
preserves conflict-freeness. -/
theorem IsClosedCFColoring.comp_of_injective {G : SimpleGraph V} {c : V → α} {f : α → β}
    (hc : G.IsClosedCFColoring c) (hf : Function.Injective f) :
    G.IsClosedCFColoring (f ∘ c) := fun v ↦
  let ⟨u, hu, huniq⟩ := hc v
  ⟨u, hu, fun w hw heq ↦ huniq w hw (hf heq)⟩

/-- Graph isomorphisms preserve and reflect closed-neighborhood conflict-free colorings. -/
theorem Iso.isClosedCFColoring_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (c : W → α) : G.IsClosedCFColoring (c ∘ e) ↔ H.IsClosedCFColoring c := by
  refine ⟨fun h w ↦ ?_, fun h v ↦ ?_⟩
  · obtain ⟨u, hu, huniq⟩ := h (e.symm w)
    refine ⟨e u, ?_, fun x hx heq ↦ ?_⟩
    · have : e u ∈ e '' G.closedNeighborSet (e.symm w) := ⟨u, hu, rfl⟩
      simpa [e.image_closedNeighborSet] using this
    · have hx' : e.symm x ∈ G.closedNeighborSet (e.symm w) := by
        have hmem : x ∈ e '' G.closedNeighborSet (e.symm w) := by
          simpa [e.image_closedNeighborSet] using hx
        obtain ⟨y, hy, rfl⟩ := hmem
        simpa using hy
      have hxu : e.symm x = u := huniq (e.symm x) hx' (by simpa using heq)
      exact (e.apply_symm_apply x).symm.trans (congrArg e hxu)
  · obtain ⟨u, hu, huniq⟩ := h (e v)
    have hmem : u ∈ e '' G.closedNeighborSet v := by
      simpa [e.image_closedNeighborSet] using hu
    obtain ⟨u', hu', rfl⟩ := hmem
    refine ⟨u', hu', fun w hw heq ↦ ?_⟩
    have hw' : e w ∈ H.closedNeighborSet (e v) := by
      rw [← e.image_closedNeighborSet]; exact ⟨w, hw, rfl⟩
    exact e.injective (huniq (e w) hw' heq)

/-- Every proper vertex coloring `c : G.Coloring α` is a closed-neighborhood conflict-free coloring
of `G`, since `c v` occurs uniquely at `v` in `G.closedNeighborSet v`. -/
theorem Coloring.isClosedCFColoring {G : SimpleGraph V} (c : G.Coloring α) :
    G.IsClosedCFColoring c := fun v ↦
  ⟨v, G.self_mem_closedNeighborSet v, fun w hw heq ↦ by
    rcases (G.mem_closedNeighborSet v w).mp hw with rfl | hadj
    · rfl
    · exact absurd heq.symm (c.valid hadj)⟩

/-- Any vertex coloring of the edgeless graph `⊥` is closed-neighborhood conflict-free. -/
lemma isClosedCFColoring_bot (c : V → α) : (⊥ : SimpleGraph V).IsClosedCFColoring c := fun v ↦
  ⟨v, by simp, fun w hw _ ↦ by simpa using hw⟩

/-- Finite `Finset` formulation of `SimpleGraph.IsClosedCFColoring` via
`SimpleGraph.closedNeighborFinset`. -/
theorem isClosedCFColoring_iff_closedNeighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (c : V → α) :
    G.IsClosedCFColoring c ↔
      ∀ v : V, ∃ u ∈ G.closedNeighborFinset v,
        ∀ w ∈ G.closedNeighborFinset v, c w = c u → w = u := by
  simp only [isClosedCFColoring_iff, mem_closedNeighborSet, mem_closedNeighborFinset]

/-- Computable decidability of `SimpleGraph.IsClosedCFColoring` on finite decidable graphs. -/
instance decidableIsClosedCFColoring [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableEq α] (c : V → α) : Decidable (G.IsClosedCFColoring c) :=
  decidable_of_iff'
    (∀ v : V, ∃ u : V, (u = v ∨ G.Adj v u) ∧ ∀ w : V, (w = v ∨ G.Adj v w) → c w = c u → w = u)
    (by simp [isClosedCFColoring_iff])

/-- Membership in the closed neighborhood after deleting a single edge `s(a, b)`. -/
lemma mem_closedNeighborSet_deleteEdges_singleton (G : SimpleGraph V) (a b v w : V) :
    w ∈ (G.deleteEdges {s(a, b)}).closedNeighborSet v ↔
      w = v ∨ (G.Adj v w ∧ s(v, w) ≠ s(a, b)) := by
  simp [mem_closedNeighborSet, deleteEdges_adj]

end ClosedCFColoring

/-! ### 2. Closed-Neighborhood Conflict-Free Colorability -/

section ClosedCFColorable

variable {V W : Type*}

/-- A simple graph `G` is **`k`-closed-neighborhood conflict-free colorable** if there exists a
closed-neighborhood conflict-free coloring `c : V → Fin k`. -/
def IsClosedCFColorable (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : V → Fin k, G.IsClosedCFColoring c

/-- Definitional expansion of `SimpleGraph.IsClosedCFColorable`. -/
lemma isClosedCFColorable_def (G : SimpleGraph V) (k : ℕ) :
    G.IsClosedCFColorable k = ∃ c : V → Fin k, G.IsClosedCFColoring c := rfl

-- `@[simp]` omitted so `isClosedCFColorable_zero_iff` and `isClosedCFColorable_one_iff` stay in
-- `simpNF`.
/-- Logical characterization of `SimpleGraph.IsClosedCFColorable`. -/
@[grind =]
lemma isClosedCFColorable_iff (G : SimpleGraph V) (k : ℕ) :
    G.IsClosedCFColorable k ↔ ∃ c : V → Fin k, G.IsClosedCFColoring c := Iff.rfl

/-- Increasing the palette size preserves closed-neighborhood conflict-free colorability. -/
theorem IsClosedCFColorable.mono {G : SimpleGraph V} {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    (h : G.IsClosedCFColorable k₁) : G.IsClosedCFColorable k₂ :=
  let ⟨c, hc⟩ := h
  ⟨Fin.castLE hle ∘ c, hc.comp_of_injective (Fin.castLE_injective hle)⟩

/-- Every properly `k`-colorable graph is `k`-closed-neighborhood conflict-free colorable. -/
theorem Colorable.isClosedCFColorable {G : SimpleGraph V} {k : ℕ} (h : G.Colorable k) :
    G.IsClosedCFColorable k :=
  let ⟨c⟩ := h
  ⟨c, c.isClosedCFColoring⟩

/-- Graph isomorphisms preserve and reflect `k`-closed-neighborhood conflict-free colorability. -/
theorem Iso.isClosedCFColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.IsClosedCFColorable k ↔ H.IsClosedCFColorable k := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c ∘ e.symm, ?_⟩,
    fun ⟨c, hc⟩ ↦ ⟨c ∘ e, (e.isClosedCFColoring_comp_iff c).mpr hc⟩⟩
  exact (e.symm.isClosedCFColoring_comp_iff c).mpr hc

/-- A graph admits a `0`-closed-neighborhood conflict-free coloring if and only if its vertex type
is empty. -/
@[simp]
theorem isClosedCFColorable_zero_iff (G : SimpleGraph V) :
    G.IsClosedCFColorable 0 ↔ IsEmpty V :=
  ⟨fun ⟨c, _⟩ ↦ ⟨fun v ↦ (c v).elim0⟩, fun _ ↦ ⟨isEmptyElim, fun v ↦ isEmptyElim v⟩⟩

/-- A graph admits a `1`-closed-neighborhood conflict-free coloring if and only if it is
edgeless. -/
@[simp]
theorem isClosedCFColorable_one_iff (G : SimpleGraph V) :
    G.IsClosedCFColorable 1 ↔ G = ⊥ := by
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun _ ↦ 0, isClosedCFColoring_bot _⟩⟩
  ext v w
  simp only [bot_adj, iff_false]
  intro hadj
  obtain ⟨u, _, huniq⟩ := hc v
  by_cases huv : u = v
  · subst huv
    exact hadj.ne (huniq w ((G.mem_closedNeighborSet u w).mpr (Or.inr hadj))
      (Subsingleton.elim _ _)).symm
  · exact huv (huniq v (G.self_mem_closedNeighborSet v) (Subsingleton.elim _ _)).symm

/-- The edgeless graph `⊥` is `k`-closed-neighborhood conflict-free colorable for every `1 ≤ k`. -/
theorem isClosedCFColorable_bot {k : ℕ} (hk : 1 ≤ k) :
    (⊥ : SimpleGraph V).IsClosedCFColorable k :=
  ((isClosedCFColorable_one_iff (⊥ : SimpleGraph V)).mpr rfl).mono hk

/-- Every finite simple graph on `V` is `(Nat.card V)`-closed-neighborhood conflict-free
colorable. -/
theorem isClosedCFColorable_of_finite [Finite V] (G : SimpleGraph V) :
    G.IsClosedCFColorable (Nat.card V) := by
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact G.colorable_of_fintype.isClosedCFColorable

/-- Every complete graph `⊤` (on an arbitrary vertex type `V`, finite or infinite) is
`2`-closed-neighborhood conflict-free colorable. -/
theorem isClosedCFColorable_two_top : (⊤ : SimpleGraph V).IsClosedCFColorable 2 := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨v₀⟩ := hV
    refine ⟨fun v ↦ if v = v₀ then 0 else 1, fun v ↦ ⟨v₀, by simp, fun w _ heq ↦ ?_⟩⟩
    by_cases hw : w = v₀
    · exact hw
    · simp [hw] at heq
  · have : IsEmpty V := not_nonempty_iff.mp hV
    exact ((isClosedCFColorable_zero_iff (⊤ : SimpleGraph V)).mpr this).mono (Nat.zero_le 2)

/-- A complete graph `⊤` on a nontrivial vertex type is not `1`-closed-neighborhood conflict-free
colorable. -/
theorem not_isClosedCFColorable_one_top_of_nontrivial [Nontrivial V] :
    ¬ (⊤ : SimpleGraph V).IsClosedCFColorable 1 := by
  rw [isClosedCFColorable_one_iff]
  intro h
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hadj : (⊤ : SimpleGraph V).Adj u v := huv
  rw [h] at hadj
  exact (bot_adj u v).mp hadj

/-- Computable decidability of `SimpleGraph.IsClosedCFColorable` on finite decidable graphs. -/
instance decidableIsClosedCFColorable [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) : Decidable (G.IsClosedCFColorable k) :=
  decidable_of_iff' (∃ c : V → Fin k, G.IsClosedCFColoring c) (G.isClosedCFColorable_iff k)

/-- Canonical graph isomorphism between the single-vertex deletion `G.induce ({v}ᶜ : Set V)` and
the pullback along the subtype inclusion `{w : V // w ≠ v} → V`. -/
def induceComplSingletonIso (G : SimpleGraph V) (v : V) :
    G.induce ({v}ᶜ : Set V) ≃g G.comap (Subtype.val : {w : V // w ≠ v} → V) where
  toEquiv := Equiv.subtypeEquivRight fun _ ↦ by simp
  map_rel_iff' := Iff.rfl

@[simp]
lemma induceComplSingletonIso_apply (G : SimpleGraph V) (v : V) (x : ({v}ᶜ : Set V)) :
    (G.induceComplSingletonIso v x).val = x.val := rfl

@[simp]
lemma induceComplSingletonIso_symm_apply (G : SimpleGraph V) (v : V) (x : {w : V // w ≠ v}) :
    ((G.induceComplSingletonIso v).symm x).val = x.val := rfl

/-- Single-vertex deletion `G.induce ({v}ᶜ : Set V)` has the same closed-neighborhood conflict-free
colorability as `G.comap (Subtype.val : {w : V // w ≠ v} → V)`. -/
theorem isClosedCFColorable_induce_complSingleton_iff (G : SimpleGraph V) (v : V) (k : ℕ) :
    (G.induce ({v}ᶜ : Set V)).IsClosedCFColorable k ↔
      (G.comap (Subtype.val : {w : V // w ≠ v} → V)).IsClosedCFColorable k :=
  (G.induceComplSingletonIso v).isClosedCFColorable_iff k

/-- Ambient-coloring characterization of `(G.induce ({v}ᶜ : Set V)).IsClosedCFColorable k` when
`1 ≤ k` (allowing any coloring on `V` whose restriction to `{v}ᶜ` is conflict-free). -/
theorem isClosedCFColorable_induce_complSingleton_iff_exists (G : SimpleGraph V) (v : V) {k : ℕ}
    (hk : 1 ≤ k) :
    (G.induce ({v}ᶜ : Set V)).IsClosedCFColorable k ↔
      ∃ c : V → Fin k, ∀ u : V, u ≠ v →
        ∃ x ∈ G.closedNeighborSet u, x ≠ v ∧
          ∀ w ∈ G.closedNeighborSet u, w ≠ v → c w = c x → w = x := by
  classical
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · refine ⟨fun x ↦ if hx : x = v then ⟨0, hk⟩ else c ⟨x, hx⟩, fun u hu ↦ ?_⟩
    obtain ⟨⟨x, hx⟩, hxu, huniq⟩ := hc ⟨u, hu⟩
    have hxv : x ≠ v := hx
    have hxu' : x ∈ G.closedNeighborSet u := by
      rcases (mem_closedNeighborSet _ _ _).mp hxu with h | h
      · exact (G.mem_closedNeighborSet u x).mpr (Or.inl (congrArg Subtype.val h))
      · exact (G.mem_closedNeighborSet u x).mpr (Or.inr h)
    refine ⟨x, hxu', hxv, fun w hw hwv heq ↦ ?_⟩
    have hw' : (⟨w, hwv⟩ : ({v}ᶜ : Set V)) ∈
        (G.induce ({v}ᶜ : Set V)).closedNeighborSet ⟨u, hu⟩ := by
      rcases (G.mem_closedNeighborSet u w).mp hw with rfl | hadj
      · exact (mem_closedNeighborSet _ _ _).mpr (Or.inl rfl)
      · exact (mem_closedNeighborSet _ _ _).mpr (Or.inr hadj)
    have hcx : c ⟨w, hwv⟩ = c ⟨x, hx⟩ := by simpa [hwv, hxv] using heq
    exact congrArg Subtype.val (huniq ⟨w, hwv⟩ hw' hcx)
  · refine ⟨fun x ↦ c x.val, fun ⟨u, hu⟩ ↦ ?_⟩
    obtain ⟨x, hxu, hxv, huniq⟩ := hc u hu
    have hxu' : (⟨x, hxv⟩ : ({v}ᶜ : Set V)) ∈
        (G.induce ({v}ᶜ : Set V)).closedNeighborSet ⟨u, hu⟩ := by
      rcases (G.mem_closedNeighborSet u x).mp hxu with rfl | hadj
      · exact (mem_closedNeighborSet _ _ _).mpr (Or.inl rfl)
      · exact (mem_closedNeighborSet _ _ _).mpr (Or.inr hadj)
    refine ⟨⟨x, hxv⟩, hxu', fun ⟨w, hwv⟩ hw heq ↦ Subtype.ext (huniq w ?_ hwv heq)⟩
    rcases (mem_closedNeighborSet _ _ _).mp hw with h | h
    · exact (G.mem_closedNeighborSet u w).mpr (Or.inl (congrArg Subtype.val h))
    · exact (G.mem_closedNeighborSet u w).mpr (Or.inr h)

/-- Quantifying single-edge deletion colorability over `G.edgeSet` is equivalent to quantifying over
adjacent vertex pairs `G.Adj u v`. -/
theorem forall_deleteEdges_isClosedCFColorable_iff (G : SimpleGraph V) (k : ℕ) :
    (∀ e ∈ G.edgeSet, (G.deleteEdges {e}).IsClosedCFColorable k) ↔
      ∀ u v : V, G.Adj u v → (G.deleteEdges {s(u, v)}).IsClosedCFColorable k := by
  refine ⟨fun h u v huv ↦ h s(u, v) huv, fun h e he ↦ ?_⟩
  induction e using Sym2.ind with
  | _ u v => exact h u v he

end ClosedCFColorable

/-! ### 3. Closed-Neighborhood Conflict-Free Chromatic Number -/

section ClosedCFChromaticNumber

variable {V W : Type*}

/-- The **closed-neighborhood conflict-free chromatic number** $\chi_{\mathrm{iCFc}}(G) \in
\mathbb{N}_\infty$: the least `k : ℕ` for which `G` admits a closed-neighborhood conflict-free
coloring with `Fin k`, or `⊤` if no finite closed-neighborhood conflict-free coloring exists. -/
noncomputable def closedCFChromaticNumber (G : SimpleGraph V) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : G.IsClosedCFColorable k), (k : ℕ∞)

/-- Definitional expansion of `SimpleGraph.closedCFChromaticNumber`. -/
lemma closedCFChromaticNumber_def (G : SimpleGraph V) :
    G.closedCFChromaticNumber = ⨅ (k : ℕ) (_ : G.IsClosedCFColorable k), (k : ℕ∞) := rfl

/-- If `G` is `k`-closed-neighborhood conflict-free colorable, then
`G.closedCFChromaticNumber ≤ k`. -/
theorem IsClosedCFColorable.closedCFChromaticNumber_le {G : SimpleGraph V} {k : ℕ}
    (h : G.IsClosedCFColorable k) : G.closedCFChromaticNumber ≤ k :=
  iInf₂_le k h

/-- `G.closedCFChromaticNumber ≠ ⊤` if and only if `G` admits a finite closed-neighborhood
conflict-free coloring. -/
theorem closedCFChromaticNumber_ne_top_iff_exists (G : SimpleGraph V) :
    G.closedCFChromaticNumber ≠ ⊤ ↔ ∃ k : ℕ, G.IsClosedCFColorable k := by
  rw [closedCFChromaticNumber_def]
  simp

private lemma closedCFChromaticNumber_eq_natCast_sInf {G : SimpleGraph V}
    (hex : ∃ k : ℕ, G.IsClosedCFColorable k) :
    G.closedCFChromaticNumber = ((sInf {k : ℕ | G.IsClosedCFColorable k} : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · have hmem : G.IsClosedCFColorable (sInf {k : ℕ | G.IsClosedCFColorable k}) :=
      Nat.sInf_mem (s := {k : ℕ | G.IsClosedCFColorable k}) hex
    exact hmem.closedCFChromaticNumber_le
  · simp only [closedCFChromaticNumber_def, le_iInf_iff, Nat.cast_le]
    exact fun k hk ↦ Nat.sInf_le hk

/-- For every `k : ℕ`, `G.closedCFChromaticNumber ≤ k` if and only if
`G.IsClosedCFColorable k`. -/
theorem closedCFChromaticNumber_le_iff_isClosedCFColorable (G : SimpleGraph V) (k : ℕ) :
    G.closedCFChromaticNumber ≤ k ↔ G.IsClosedCFColorable k := by
  refine ⟨fun hle ↦ ?_, IsClosedCFColorable.closedCFChromaticNumber_le⟩
  have hne : G.closedCFChromaticNumber ≠ ⊤ := (hle.trans_lt (ENat.natCast_lt_top k)).ne
  obtain ⟨m, hm⟩ := (G.closedCFChromaticNumber_ne_top_iff_exists).mp hne
  have hsInf : G.closedCFChromaticNumber = ((sInf {n : ℕ | G.IsClosedCFColorable n} : ℕ) : ℕ∞) :=
    closedCFChromaticNumber_eq_natCast_sInf ⟨m, hm⟩
  rw [hsInf, Nat.cast_le] at hle
  have hmem : G.IsClosedCFColorable (sInf {n : ℕ | G.IsClosedCFColorable n}) :=
    Nat.sInf_mem (s := {n : ℕ | G.IsClosedCFColorable n}) ⟨m, hm⟩
  exact hmem.mono hle

/-- The closed-neighborhood conflict-free chromatic number never exceeds the proper chromatic
number: $\chi_{\mathrm{iCFc}}(G) \le \chi(G)$. -/
theorem closedCFChromaticNumber_le_chromaticNumber (G : SimpleGraph V) :
    G.closedCFChromaticNumber ≤ G.chromaticNumber := by
  rw [chromaticNumber_eq_biInf]
  simp only [Set.mem_ofPred_eq, le_iInf_iff]
  exact fun k hk ↦ hk.isClosedCFColorable.closedCFChromaticNumber_le

/-- Graph isomorphisms preserve `SimpleGraph.closedCFChromaticNumber`. -/
theorem Iso.closedCFChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.closedCFChromaticNumber = H.closedCFChromaticNumber := by
  simp only [closedCFChromaticNumber_def, e.isClosedCFColorable_iff]

/-- Whenever `G` admits some finite closed-neighborhood conflict-free coloring, its `.toNat`
closed-neighborhood conflict-free chromatic number is attained. -/
theorem exists_isClosedCFColorable_closedCFChromaticNumber_toNat {G : SimpleGraph V}
    (hex : ∃ k : ℕ, G.IsClosedCFColorable k) :
    G.IsClosedCFColorable G.closedCFChromaticNumber.toNat := by
  rw [closedCFChromaticNumber_eq_natCast_sInf hex, ENat.toNat_natCast]
  exact Nat.sInf_mem (s := {n : ℕ | G.IsClosedCFColorable n}) hex

/-- Every finite graph attains its `.toNat` closed-neighborhood conflict-free chromatic number. -/
theorem isClosedCFColorable_closedCFChromaticNumber_toNat_of_finite [Finite V] (G : SimpleGraph V) :
    G.IsClosedCFColorable G.closedCFChromaticNumber.toNat :=
  exists_isClosedCFColorable_closedCFChromaticNumber_toNat
    ⟨Nat.card V, G.isClosedCFColorable_of_finite⟩

/-- Exact value characterization of `G.closedCFChromaticNumber = k` in `ℕ∞`. -/
theorem closedCFChromaticNumber_eq_iff (G : SimpleGraph V) (k : ℕ) :
    G.closedCFChromaticNumber = k ↔
      G.IsClosedCFColorable k ∧ ∀ m < k, ¬ G.IsClosedCFColorable m := by
  refine ⟨fun h ↦ ⟨(G.closedCFChromaticNumber_le_iff_isClosedCFColorable k).mp h.le,
    fun m hm hcm ↦ ?_⟩, fun ⟨hk, hmin⟩ ↦ ?_⟩
  · have hle : (k : ℕ∞) ≤ m := h ▸ hcm.closedCFChromaticNumber_le
    exact hm.not_ge (Nat.cast_le.mp hle)
  · refine le_antisymm hk.closedCFChromaticNumber_le ?_
    simp only [closedCFChromaticNumber_def, le_iInf_iff, Nat.cast_le]
    intro m hm
    by_contra hlt
    exact hmin m (Nat.lt_of_not_ge hlt) hm

/-- Successor characterization: `G.closedCFChromaticNumber = k + 1` if and only if `G` is
`(k + 1)`-CF-colorable and not `k`-CF-colorable. -/
theorem closedCFChromaticNumber_eq_succ_iff (G : SimpleGraph V) (k : ℕ) :
    G.closedCFChromaticNumber = (k + 1 : ℕ) ↔
      G.IsClosedCFColorable (k + 1) ∧ ¬ G.IsClosedCFColorable k := by
  rw [closedCFChromaticNumber_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2 k (Nat.lt_succ_self k)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun m hm hmcol ↦ h2 (hmcol.mono (Nat.lt_succ_iff.mp hm))⟩⟩

/-- `G.closedCFChromaticNumber = 0` if and only if the vertex type `V` is empty. -/
@[simp]
theorem closedCFChromaticNumber_eq_zero_iff (G : SimpleGraph V) :
    G.closedCFChromaticNumber = 0 ↔ IsEmpty V := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, closedCFChromaticNumber_le_iff_isClosedCFColorable,
    isClosedCFColorable_zero_iff]

/-- Every edgeless graph on a nonempty vertex type has closed-neighborhood conflict-free chromatic
number `1`. -/
theorem closedCFChromaticNumber_bot_of_nonempty [Nonempty V] :
    (⊥ : SimpleGraph V).closedCFChromaticNumber = 1 := by
  rw [show (1 : ℕ∞) = ((0 + 1 : ℕ) : ℕ∞) by rfl, closedCFChromaticNumber_eq_succ_iff]
  exact ⟨isClosedCFColorable_bot le_rfl, by simp [not_isEmpty_of_nonempty]⟩

/-- Every complete graph `⊤` on a nontrivial vertex type has closed-neighborhood conflict-free
chromatic number `2`. -/
theorem closedCFChromaticNumber_top_of_nontrivial [Nontrivial V] :
    (⊤ : SimpleGraph V).closedCFChromaticNumber = 2 := by
  rw [show (2 : ℕ∞) = ((1 + 1 : ℕ) : ℕ∞) by rfl, closedCFChromaticNumber_eq_succ_iff]
  exact ⟨isClosedCFColorable_two_top, not_isClosedCFColorable_one_top_of_nontrivial⟩

end ClosedCFChromaticNumber

/-! ### 4. Closed-Neighborhood Conflict-Free Color-Critical Graphs -/

section ClosedCFColorCritical

variable {V W : Type*}

/-- A simple graph `G` is **`k`-closed-neighborhood conflict-free color-critical** if
$\chi_{\mathrm{iCFc}}(G) = k$ while deleting any single vertex or any single edge strictly reduces
the closed-neighborhood conflict-free chromatic number below `k`. -/
def IsClosedCFColorCritical (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.closedCFChromaticNumber = k ∧
    (∀ v : V, (G.induce ({v}ᶜ : Set V)).closedCFChromaticNumber < k) ∧
    (∀ e ∈ G.edgeSet, (G.deleteEdges {e}).closedCFChromaticNumber < k)

/-- Definitional expansion of `SimpleGraph.IsClosedCFColorCritical`. -/
lemma isClosedCFColorCritical_def (G : SimpleGraph V) (k : ℕ) :
    G.IsClosedCFColorCritical k =
      (G.closedCFChromaticNumber = k ∧
        (∀ v : V, (G.induce ({v}ᶜ : Set V)).closedCFChromaticNumber < k) ∧
        (∀ e ∈ G.edgeSet, (G.deleteEdges {e}).closedCFChromaticNumber < k)) := rfl

/-- Logical characterization of `SimpleGraph.IsClosedCFColorCritical`. -/
@[grind =]
lemma isClosedCFColorCritical_iff (G : SimpleGraph V) (k : ℕ) :
    G.IsClosedCFColorCritical k ↔
      G.closedCFChromaticNumber = k ∧
        (∀ v : V, (G.induce ({v}ᶜ : Set V)).closedCFChromaticNumber < k) ∧
        (∀ e ∈ G.edgeSet, (G.deleteEdges {e}).closedCFChromaticNumber < k) := Iff.rfl

private def isoInduceComplSingleton {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    G.induce ({v}ᶜ : Set V) ≃g H.induce ({e v}ᶜ : Set W) where
  toEquiv :=
    { toFun := fun x ↦ ⟨e x.val, fun h ↦ x.property (e.injective h)⟩
      invFun := fun y ↦ ⟨e.symm y.val, fun h ↦ y.property (by simpa using congrArg e h)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  map_rel_iff' := e.map_rel_iff

private def isoDeleteEdgesSingleton {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (a : Sym2 V) : G.deleteEdges {a} ≃g H.deleteEdges {Sym2.map e a} where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp only [deleteEdges_adj, Set.mem_singleton_iff]
    have hadj : H.Adj (e.toEquiv u) (e.toEquiv v) ↔ G.Adj u v := e.map_rel_iff
    have hmap : s(e.toEquiv u, e.toEquiv v) = Sym2.map e a ↔ s(u, v) = a := by
      change Sym2.map e s(u, v) = Sym2.map e a ↔ s(u, v) = a
      exact (Sym2.map.injective e.injective).eq_iff
    rw [hadj, hmap]

private lemma isClosedCFColorCritical_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} (h : G.IsClosedCFColorCritical k) : H.IsClosedCFColorCritical k := by
  refine ⟨e.closedCFChromaticNumber_eq.symm.trans h.1, fun w ↦ ?_, fun a ha ↦ ?_⟩
  · have hiso := isoInduceComplSingleton e (e.symm w)
    rw [e.apply_symm_apply w] at hiso
    rw [← hiso.closedCFChromaticNumber_eq]
    exact h.2.1 (e.symm w)
  · have ha' : Sym2.map e.symm a ∈ G.edgeSet := e.symm.map_mem_edgeSet_iff.mpr ha
    have hiso := isoDeleteEdgesSingleton e (Sym2.map e.symm a)
    have hEq : Sym2.map e (Sym2.map e.symm a) = a := by
      induction a using Sym2.ind with
      | _ x y => simp
    rw [hEq] at hiso
    rw [← hiso.closedCFChromaticNumber_eq]
    exact h.2.2 (Sym2.map e.symm a) ha'

/-- Graph isomorphisms preserve and reflect `SimpleGraph.IsClosedCFColorCritical`. -/
theorem Iso.isClosedCFColorCritical_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) : G.IsClosedCFColorCritical k ↔ H.IsClosedCFColorCritical k :=
  ⟨isClosedCFColorCritical_of_iso e, isClosedCFColorCritical_of_iso e.symm⟩

/-- Characterization of `(k + 1)`-closed-neighborhood conflict-free color-criticality in terms of
colorability predicates. -/
theorem isClosedCFColorCritical_succ_iff (G : SimpleGraph V) (k : ℕ) :
    G.IsClosedCFColorCritical (k + 1) ↔
      G.IsClosedCFColorable (k + 1) ∧ ¬ G.IsClosedCFColorable k ∧
        (∀ v : V, (G.induce ({v}ᶜ : Set V)).IsClosedCFColorable k) ∧
        (∀ e ∈ G.edgeSet, (G.deleteEdges {e}).IsClosedCFColorable k) := by
  rw [isClosedCFColorCritical_iff, closedCFChromaticNumber_eq_succ_iff]
  simp only [Nat.cast_add_one, ENat.lt_natCast_add_one_iff,
    closedCFChromaticNumber_le_iff_isClosedCFColorable, and_assoc]

/-- Under a `4`-closed-neighborhood conflict-free colorability hypothesis, `4`-criticality reduces
to non-`3`-CF-colorability together with `3`-CF-colorability of every single-vertex and single-edge
deletion. -/
theorem isClosedCFColorCritical_four_iff {G : SimpleGraph V} (h4 : G.IsClosedCFColorable 4) :
    G.IsClosedCFColorCritical 4 ↔
      ¬ G.IsClosedCFColorable 3 ∧
        (∀ v : V, (G.induce ({v}ᶜ : Set V)).IsClosedCFColorable 3) ∧
        (∀ e ∈ G.edgeSet, (G.deleteEdges {e}).IsClosedCFColorable 3) := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, isClosedCFColorCritical_succ_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h4, h⟩⟩

end ClosedCFColorCritical

/-! ### 5. standard Lean axioms Concrete Witnesses and Sharpness -/

section Witnesses

/-- Nontrivial positive witness for `SimpleGraph.IsClosedCFColorable`: `K₂` on `Fin 2` is
`2`-closed-neighborhood conflict-free colorable. -/
theorem exists_nontrivial_isClosedCFColorable :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), G.IsClosedCFColorable 2 :=
  ⟨Fin 2, inferInstance, ⊤, isClosedCFColorable_two_top⟩

/-- Nontrivial negative witness for `SimpleGraph.IsClosedCFColorable`: `K₂` on `Fin 2` is not
`1`-closed-neighborhood conflict-free colorable. -/
theorem exists_nontrivial_not_isClosedCFColorable_one :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), ¬ G.IsClosedCFColorable 1 :=
  ⟨Fin 2, inferInstance, ⊤, not_isClosedCFColorable_one_top_of_nontrivial⟩

/-- Concrete (under standard Lean axioms) criticality witness: $K_2$ on `Fin 2` is
`2`-closed-neighborhood
conflict-free color-critical. -/
theorem isClosedCFColorCritical_two_top_fin2 :
    (⊤ : SimpleGraph (Fin 2)).IsClosedCFColorCritical 2 := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, isClosedCFColorCritical_succ_iff]
  refine ⟨isClosedCFColorable_two_top, not_isClosedCFColorable_one_top_of_nontrivial, ?_, ?_⟩
  · intro v
    rw [isClosedCFColorable_one_iff]
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [induce_adj, top_adj, bot_adj, iff_false, not_ne_iff]
    fin_cases v <;> fin_cases x <;> fin_cases y <;> simp_all
  · rw [forall_deleteEdges_isClosedCFColorable_iff]
    intro u v huv
    rw [isClosedCFColorable_one_iff]
    ext x y
    simp only [deleteEdges_adj, top_adj, Set.mem_singleton_iff, bot_adj, iff_false]
    fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y <;> simp_all

/-- Concrete (under standard Lean axioms) non-criticality witness: the edgeless graph on `Fin 2` is
not
`2`-closed-neighborhood conflict-free color-critical. -/
theorem not_isClosedCFColorCritical_two_bot_fin2 :
    ¬ (⊥ : SimpleGraph (Fin 2)).IsClosedCFColorCritical 2 := by
  intro h
  have h1 : (⊥ : SimpleGraph (Fin 2)).closedCFChromaticNumber = 1 :=
    closedCFChromaticNumber_bot_of_nonempty
  have h2 := h.1
  rw [h1] at h2
  norm_num at h2

/-- Nontrivial positive witness for `SimpleGraph.IsClosedCFColorCritical`. -/
theorem exists_nontrivial_isClosedCFColorCritical :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), G.IsClosedCFColorCritical 2 :=
  ⟨Fin 2, inferInstance, ⊤, isClosedCFColorCritical_two_top_fin2⟩

/-- Nontrivial negative witness for `SimpleGraph.IsClosedCFColorCritical`. -/
theorem exists_nontrivial_not_isClosedCFColorCritical :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), ¬ G.IsClosedCFColorCritical 2 :=
  ⟨Fin 2, inferInstance, ⊥, not_isClosedCFColorCritical_two_bot_fin2⟩

/-- The $5$-cycle on `Fin 5` with a single chord `s(0, 2)`: a planar sharpness witness attaining
$\chi_{\mathrm{iCFc}}(C_5 + e) = 3$. -/
def c5ChordGraph : SimpleGraph (Fin 5) :=
  cycleGraph 5 ⊔ SimpleGraph.fromEdgeSet {s((0 : Fin 5), 2)}

/-- Definitional expansion of `SimpleGraph.c5ChordGraph`. -/
lemma c5ChordGraph_def :
    c5ChordGraph = cycleGraph 5 ⊔ SimpleGraph.fromEdgeSet {s((0 : Fin 5), 2)} := rfl

/-- Adjacency characterization of `SimpleGraph.c5ChordGraph`. -/
@[simp, grind =]
lemma c5ChordGraph_adj (u v : Fin 5) :
    c5ChordGraph.Adj u v ↔
      (cycleGraph 5).Adj u v ∨ (s(u, v) = s((0 : Fin 5), 2) ∧ u ≠ v) := by
  simp [c5ChordGraph_def, SimpleGraph.fromEdgeSet_adj]

/-- Computable adjacency decidability for `SimpleGraph.c5ChordGraph`. -/
instance instDecidableRelC5ChordGraphAdj : DecidableRel c5ChordGraph.Adj := fun u v ↦
  decidable_of_iff'
    ((cycleGraph 5).Adj u v ∨ (s(u, v) = s((0 : Fin 5), 2) ∧ u ≠ v))
    (c5ChordGraph_adj u v)

/-- `SimpleGraph.c5ChordGraph` is `3`-closed-neighborhood conflict-free colorable (in fact,
properly `3`-colorable). -/
theorem isClosedCFColorable_three_c5ChordGraph : c5ChordGraph.IsClosedCFColorable 3 := by
  refine ⟨fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 0 | 4 => 1, ?_⟩
  decide

/-- `SimpleGraph.c5ChordGraph` is not `2`-closed-neighborhood conflict-free colorable. -/
theorem not_isClosedCFColorable_two_c5ChordGraph : ¬ c5ChordGraph.IsClosedCFColorable 2 := by
  decide

/-- The chorded $5$-cycle `SimpleGraph.c5ChordGraph` has closed-neighborhood conflict-free chromatic
number `3`. -/
theorem closedCFChromaticNumber_c5ChordGraph : c5ChordGraph.closedCFChromaticNumber = 3 := by
  rw [show (3 : ℕ∞) = ((2 + 1 : ℕ) : ℕ∞) by rfl, closedCFChromaticNumber_eq_succ_iff]
  exact ⟨isClosedCFColorable_three_c5ChordGraph, not_isClosedCFColorable_two_c5ChordGraph⟩

/-- Nontrivial witness of a finite graph requiring at least `3` colors in any closed-neighborhood
conflict-free coloring. -/
theorem exists_nontrivial_not_isClosedCFColorable_two :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), ¬ G.IsClosedCFColorable 2 :=
  ⟨Fin 5, inferInstance, c5ChordGraph, not_isClosedCFColorable_two_c5ChordGraph⟩

private def c5ChordVertex : Fin 5 → ℂ
  | 0 => 0
  | 1 => 1 + Complex.I
  | 2 => 2
  | 3 => 2 - 2 * Complex.I
  | 4 => -(2 * Complex.I)

private def c5ChordRe : Fin 5 → ℝ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 0

private def c5ChordIm : Fin 5 → ℝ
  | 0 => 0 | 1 => 1 | 2 => 0 | 3 => -2 | 4 => -2

private lemma c5ChordVertex_re (i : Fin 5) : (c5ChordVertex i).re = c5ChordRe i := by
  fin_cases i <;> simp [c5ChordVertex, c5ChordRe]

private lemma c5ChordVertex_im (i : Fin 5) : (c5ChordVertex i).im = c5ChordIm i := by
  fin_cases i <;> simp [c5ChordVertex, c5ChordIm]

private lemma injective_c5ChordVertex : Function.Injective c5ChordVertex := by
  intro i j hij
  have hre := (c5ChordVertex_re i).symm.trans ((congrArg Complex.re hij).trans (c5ChordVertex_re j))
  have him := (c5ChordVertex_im i).symm.trans ((congrArg Complex.im hij).trans (c5ChordVertex_im j))
  fin_cases i <;> fin_cases j <;> simp [c5ChordRe, c5ChordIm] at hre him <;> rfl

private lemma c5ChordGraph_adj_cases {u v : Fin 5} (h : c5ChordGraph.Adj u v) :
    (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
    (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 4) ∨
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  revert u v h
  decide

private def c5ChordEdgeSpec : Fin 6 → Sym2 (Fin 5)
  | 0 => s(0, 1)
  | 1 => s(1, 2)
  | 2 => s(2, 3)
  | 3 => s(3, 4)
  | 4 => s(4, 0)
  | 5 => s(0, 2)

private lemma c5Chord_exists_edgeSpec {u v : Fin 5} (h : c5ChordGraph.Adj u v) :
    ∃ k : Fin 6, s(u, v) = c5ChordEdgeSpec k := by
  rcases c5ChordGraph_adj_cases h with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨0, rfl⟩
  · exact ⟨0, Sym2.eq_swap⟩
  · exact ⟨1, rfl⟩
  · exact ⟨1, Sym2.eq_swap⟩
  · exact ⟨2, rfl⟩
  · exact ⟨2, Sym2.eq_swap⟩
  · exact ⟨3, rfl⟩
  · exact ⟨3, Sym2.eq_swap⟩
  · exact ⟨4, rfl⟩
  · exact ⟨4, Sym2.eq_swap⟩
  · exact ⟨5, rfl⟩
  · exact ⟨5, Sym2.eq_swap⟩

private lemma c5Chord_open_segment_coords {u v : Fin 5} {z : ℂ}
    (hz : z ∈ _root_.Path.segment (c5ChordVertex u) (c5ChordVertex v) '' Set.Ioo 0 1) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      z.re = (1 - t) * c5ChordRe u + t * c5ChordRe v ∧
      z.im = (1 - t) * c5ChordIm u + t * c5ChordIm v := by
  obtain ⟨t, ht, rfl⟩ := hz
  refine ⟨t, ht.1, ht.2, ?_, ?_⟩
  · rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    simp [c5ChordVertex_re]
  · rw [_root_.Path.segment_apply, AffineMap.lineMap_apply_module]
    simp [c5ChordVertex_im]

private def c5ChordSegProp (k : Fin 6) (x y : ℝ) : Prop :=
  match k with
  | 0 => 0 < x ∧ x < 1 ∧ y = x
  | 1 => 1 < x ∧ x < 2 ∧ y = 2 - x
  | 2 => x = 2 ∧ -2 < y ∧ y < 0
  | 3 => 0 < x ∧ x < 2 ∧ y = -2
  | 4 => x = 0 ∧ -2 < y ∧ y < 0
  | 5 => 0 < x ∧ x < 2 ∧ y = 0

private lemma c5Chord_segProp_of_mem {u v : Fin 5} {k : Fin 6}
    (hk : s(u, v) = c5ChordEdgeSpec k) {z : ℂ}
    (hz : z ∈ _root_.Path.segment (c5ChordVertex u) (c5ChordVertex v) '' Set.Ioo 0 1) :
    c5ChordSegProp k z.re z.im := by
  obtain ⟨t, ht0, ht1, hre, him⟩ := c5Chord_open_segment_coords hz
  fin_cases k
  all_goals
    simp only [c5ChordEdgeSpec, Sym2.eq_iff] at hk
    rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      simp [c5ChordRe, c5ChordIm] at hre him
      simp only [c5ChordSegProp]
      exact ⟨by linarith, by linarith, by linarith⟩

private lemma c5Chord_segProp_not_vertex (k : Fin 6) (w : Fin 5) :
    ¬ c5ChordSegProp k (c5ChordRe w) (c5ChordIm w) := by
  fin_cases k <;> fin_cases w <;> simp [c5ChordSegProp, c5ChordRe, c5ChordIm]
  norm_num

private lemma c5Chord_segProp_disjoint {k₁ k₂ : Fin 6} (hne : k₁ ≠ k₂) {x y : ℝ}
    (h1 : c5ChordSegProp k₁ x y) (h2 : c5ChordSegProp k₂ x y) : False := by
  fin_cases k₁ <;> fin_cases k₂
  all_goals first
    | exact hne rfl
    | (simp only [c5ChordSegProp] at h1 h2; linarith)

/-- Under standard Lean axioms, straight-line planarity of the chorded $5$-cycle
`SimpleGraph.c5ChordGraph`. -/
theorem isStraightLinePlanar_c5ChordGraph : c5ChordGraph.IsStraightLinePlanar := by
  refine ⟨c5ChordVertex, isPlanarDrawing_iff.mpr ⟨injective_c5ChordVertex,
    fun _ _ h ↦ _root_.Path.segment_injective_of_ne (injective_c5ChordVertex.ne h.ne),
    ?_, ?_, ?_⟩⟩
  · intro _ _ _; rw [← _root_.Path.segment_symm, _root_.Path.symm_range]
  · intro u v h w hw
    obtain ⟨k, hk⟩ := c5Chord_exists_edgeSpec h
    have hprop := c5Chord_segProp_of_mem hk hw
    rw [c5ChordVertex_re, c5ChordVertex_im] at hprop
    exact c5Chord_segProp_not_vertex k w hprop
  · intro u v u' v' h h' hne
    refine Set.disjoint_left.mpr fun z hz1 hz2 ↦ ?_
    obtain ⟨k₁, hk₁⟩ := c5Chord_exists_edgeSpec h
    obtain ⟨k₂, hk₂⟩ := c5Chord_exists_edgeSpec h'
    have hkne : k₁ ≠ k₂ := fun heq ↦ hne (hk₁.trans (heq ▸ hk₂.symm))
    exact c5Chord_segProp_disjoint hkne (c5Chord_segProp_of_mem hk₁ hz1)
      (c5Chord_segProp_of_mem hk₂ hz2)

/-- Under standard Lean axioms, topological planarity of the chorded $5$-cycle
`SimpleGraph.c5ChordGraph`. -/
theorem isTopologicallyPlanar_c5ChordGraph : c5ChordGraph.IsTopologicallyPlanar :=
  isStraightLinePlanar_c5ChordGraph.isTopologicallyPlanar

/-- Non-criticality witness at `k = 3`: although `c5ChordGraph` has closed-neighborhood
conflict-free chromatic number `3`, deleting the edge `s(3, 4)` leaves a graph that is still not
`2`-closed-neighborhood conflict-free colorable, so `c5ChordGraph` is not `3`-critical. -/
theorem not_isClosedCFColorCritical_three_c5ChordGraph :
    ¬ c5ChordGraph.IsClosedCFColorCritical 3 := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, isClosedCFColorCritical_succ_iff]
  rintro ⟨_, _, _, hedge⟩
  have h34 : s((3 : Fin 5), 4) ∈ c5ChordGraph.edgeSet := by
    change c5ChordGraph.Adj 3 4
    decide
  obtain ⟨c, hc⟩ := hedge _ h34
  have hpred : ∀ v : Fin 5, ∃ u : Fin 5,
      (u = v ∨ (c5ChordGraph.Adj v u ∧ s(v, u) ≠ s((3 : Fin 5), 4))) ∧
      ∀ w : Fin 5, (w = v ∨ (c5ChordGraph.Adj v w ∧ s(v, w) ≠ s((3 : Fin 5), 4))) →
        c w = c u → w = u := by
    intro v
    obtain ⟨u, hu, huniq⟩ := hc v
    rw [mem_closedNeighborSet_deleteEdges_singleton] at hu
    refine ⟨u, hu, fun w hw heq ↦ huniq w ?_ heq⟩
    rwa [mem_closedNeighborSet_deleteEdges_singleton]
  have hno : ∀ f : Fin 5 → Fin 2, ¬ ∀ v : Fin 5, ∃ u : Fin 5,
      (u = v ∨ (c5ChordGraph.Adj v u ∧ s(v, u) ≠ s((3 : Fin 5), 4))) ∧
      ∀ w : Fin 5, (w = v ∨ (c5ChordGraph.Adj v w ∧ s(v, w) ≠ s((3 : Fin 5), 4))) →
        f w = f u → w = u := by
    decide
  exact hno c hpred

end Witnesses

/-! ### 6. Planar Upper Bounds (`@[megatheorem_corollary]`) -/

section PlanarUpperBounds

variable {V : Type*}

/-- Every Wagner-planar simple graph on an arbitrary vertex type `V` is `4`-closed-neighborhood
conflict-free colorable (from the Four Color Theorem). -/
@[megatheorem_corollary]
theorem IsWagnerPlanar.isClosedCFColorable_four {G : SimpleGraph V} (hG : G.IsWagnerPlanar) :
    G.IsClosedCFColorable 4 :=
  (PaperLib.FourColor.IsWagnerPlanar.colorable_four_general hG).isClosedCFColorable

/-- Every topologically planar simple graph on an arbitrary vertex type `V` is
`4`-closed-neighborhood conflict-free colorable (from the Four Color Theorem). -/
@[megatheorem_corollary]
theorem IsTopologicallyPlanar.isClosedCFColorable_four {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.IsClosedCFColorable 4 :=
  hG.colorable_four.isClosedCFColorable

/-- Every straight-line planar simple graph on an arbitrary vertex type `V` is
`4`-closed-neighborhood conflict-free colorable (from the Four Color Theorem). -/
@[megatheorem_corollary]
theorem IsStraightLinePlanar.isClosedCFColorable_four {G : SimpleGraph V}
    (hG : G.IsStraightLinePlanar) : G.IsClosedCFColorable 4 :=
  hG.colorable_four.isClosedCFColorable

/-- Every Wagner-planar simple graph satisfies $\chi_{\mathrm{iCFc}}(G) \le 4$ in `ℕ∞`. -/
@[megatheorem_corollary]
theorem IsWagnerPlanar.closedCFChromaticNumber_le_four {G : SimpleGraph V} (hG : G.IsWagnerPlanar) :
    G.closedCFChromaticNumber ≤ 4 :=
  hG.isClosedCFColorable_four.closedCFChromaticNumber_le

/-- Every topologically planar simple graph satisfies $\chi_{\mathrm{iCFc}}(G) \le 4$ in `ℕ∞`. -/
@[megatheorem_corollary]
theorem IsTopologicallyPlanar.closedCFChromaticNumber_le_four {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.closedCFChromaticNumber ≤ 4 :=
  hG.isClosedCFColorable_four.closedCFChromaticNumber_le

/-- Every straight-line planar simple graph satisfies $\chi_{\mathrm{iCFc}}(G) \le 4$ in `ℕ∞`. -/
@[megatheorem_corollary]
theorem IsStraightLinePlanar.closedCFChromaticNumber_le_four {G : SimpleGraph V}
    (hG : G.IsStraightLinePlanar) : G.closedCFChromaticNumber ≤ 4 :=
  hG.isClosedCFColorable_four.closedCFChromaticNumber_le

/-- A Wagner-planar simple graph has $\chi_{\mathrm{iCFc}}(G) = 4$ if and only if it is not
`3`-closed-neighborhood conflict-free colorable. -/
@[megatheorem_corollary]
theorem IsWagnerPlanar.closedCFChromaticNumber_eq_four_iff {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) : G.closedCFChromaticNumber = 4 ↔ ¬ G.IsClosedCFColorable 3 := by
  rw [show (4 : ℕ∞) = ((3 + 1 : ℕ) : ℕ∞) by rfl, closedCFChromaticNumber_eq_succ_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hG.isClosedCFColorable_four, h⟩⟩

/-- A topologically planar simple graph has $\chi_{\mathrm{iCFc}}(G) = 4$ if and only if it is not
`3`-closed-neighborhood conflict-free colorable. -/
@[megatheorem_corollary]
theorem IsTopologicallyPlanar.closedCFChromaticNumber_eq_four_iff {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) : G.closedCFChromaticNumber = 4 ↔ ¬ G.IsClosedCFColorable 3 := by
  rw [show (4 : ℕ∞) = ((3 + 1 : ℕ) : ℕ∞) by rfl, closedCFChromaticNumber_eq_succ_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hG.isClosedCFColorable_four, h⟩⟩

/-- A straight-line planar simple graph has $\chi_{\mathrm{iCFc}}(G) = 4$ if and only if it is not
`3`-closed-neighborhood conflict-free colorable. -/
@[megatheorem_corollary]
theorem IsStraightLinePlanar.closedCFChromaticNumber_eq_four_iff {G : SimpleGraph V}
    (hG : G.IsStraightLinePlanar) : G.closedCFChromaticNumber = 4 ↔ ¬ G.IsClosedCFColorable 3 :=
  hG.isTopologicallyPlanar.closedCFChromaticNumber_eq_four_iff

/-- A Wagner-planar simple graph is `4`-closed-neighborhood conflict-free color-critical if and only
if it is not `3`-CF-colorable while every single-vertex and single-edge deletion is
`3`-CF-colorable. -/
@[megatheorem_corollary]
theorem IsWagnerPlanar.isClosedCFColorCritical_four_iff {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) :
    G.IsClosedCFColorCritical 4 ↔
      ¬ G.IsClosedCFColorable 3 ∧
        (∀ v : V, (G.induce ({v}ᶜ : Set V)).IsClosedCFColorable 3) ∧
        (∀ e ∈ G.edgeSet, (G.deleteEdges {e}).IsClosedCFColorable 3) :=
  SimpleGraph.isClosedCFColorCritical_four_iff hG.isClosedCFColorable_four

/-- A topologically planar simple graph is `4`-closed-neighborhood conflict-free color-critical if
and only if it is not `3`-CF-colorable while every single-vertex and single-edge deletion is
`3`-CF-colorable. -/
@[megatheorem_corollary]
theorem IsTopologicallyPlanar.isClosedCFColorCritical_four_iff {G : SimpleGraph V}
    (hG : G.IsTopologicallyPlanar) :
    G.IsClosedCFColorCritical 4 ↔
      ¬ G.IsClosedCFColorable 3 ∧
        (∀ v : V, (G.induce ({v}ᶜ : Set V)).IsClosedCFColorable 3) ∧
        (∀ e ∈ G.edgeSet, (G.deleteEdges {e}).IsClosedCFColorable 3) :=
  SimpleGraph.isClosedCFColorCritical_four_iff hG.isClosedCFColorable_four

/-- A straight-line planar simple graph is `4`-closed-neighborhood conflict-free color-critical if
and only if it is not `3`-CF-colorable while every single-vertex and single-edge deletion is
`3`-CF-colorable. -/
@[megatheorem_corollary]
theorem IsStraightLinePlanar.isClosedCFColorCritical_four_iff {G : SimpleGraph V}
    (hG : G.IsStraightLinePlanar) :
    G.IsClosedCFColorCritical 4 ↔
      ¬ G.IsClosedCFColorable 3 ∧
        (∀ v : V, (G.induce ({v}ᶜ : Set V)).IsClosedCFColorable 3) ∧
        (∀ e ∈ G.edgeSet, (G.deleteEdges {e}).IsClosedCFColorable 3) :=
  SimpleGraph.isClosedCFColorCritical_four_iff hG.isClosedCFColorable_four

end PlanarUpperBounds

end SimpleGraph
