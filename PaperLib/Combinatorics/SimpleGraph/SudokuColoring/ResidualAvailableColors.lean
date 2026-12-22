module

public import PaperLib.Combinatorics.SimpleGraph.SudokuColoring.CycleListMultiplicity

/-!
# Residual Available-Color Obstruction Bridge for Partial Colorings

Given a proper coloring `c : G.Coloring α` taking values in a finite palette `C : Finset α` and a
clue set `S : Set V`, `G.availableColors C S c v` collects the colors of `C` absent from the
neighbors of `v` inside `S`. Gluing `c` on `S` with any available-color list coloring on
`G.induce Sᶜ` (`G.glueAvailableColors`) produces a proper `C`-valued coloring extending `c|_S`.
Combined with path and cycle $2$-list multiplicity (`CycleListMultiplicity`), this yields immediate
non-uniqueness obstructions whenever `G.induce Sᶜ` is isomorphic to a nonempty path or (for
`C.card ≤ 3`) a nonempty cycle with at least `2` available colors per uncolored vertex.

## Main declarations

- **Residual available colors**: `SimpleGraph.availableColors`, `SimpleGraph.availableColors_def`,
  `SimpleGraph.mem_availableColors_iff`, `SimpleGraph.availableColors_subset`,
  `SimpleGraph.self_mem_availableColors`,
  `SimpleGraph.respectsList_comap_induce_availableColors`,
  `SimpleGraph.card_availableColors_eq`, `SimpleGraph.card_availableColors_ge`.
- **Gluing & induced-complement obstructions**: `SimpleGraph.glueAvailableColors`,
  `SimpleGraph.glueAvailableColors_def`, `SimpleGraph.glueAvailableColors_apply_of_mem`,
  `SimpleGraph.glueAvailableColors_apply_of_notMem`, `SimpleGraph.glueAvailableColors_mem`,
  `SimpleGraph.glueAvailableColors_ne_self`, `SimpleGraph.exists_ne_coloring_of_induce_compl`,
  `SimpleGraph.exists_ne_coloring_of_iso_pathGraph`,
  `SimpleGraph.exists_ne_coloring_of_iso_cycleGraph`.
- **Witnesses**: `SimpleGraph.exists_ne_coloring_cycleGraph_four_clue_zero`,
  `SimpleGraph.exists_ne_coloring_cycleGraph_four_empty_clues`.

## References

* Manju S Nair, Aparna Lakshmanan S, S Arumugam, *The k-Sudoku Number of Graphs*,
  arXiv:2505.04920 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Residual Available Colors and Gluing Construction -/

section ResidualAvailableColors

variable {V α : Type*} [Fintype V] [DecidableEq α]

/-- Given a finite simple graph `G`, a color palette `C : Finset α`, a vertex subset `S : Set V` of
fixed clues, and a proper coloring `c : G.Coloring α`, `G.availableColors C S c v` is the set of
colors in `C` not used by `c` on any neighbor of `v` belonging to `S`. -/
def availableColors (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset α)
    (S : Set V) [DecidablePred (· ∈ S)] (c : G.Coloring α) (v : V) : Finset α :=
  C \ ((G.neighborFinset v).filter (· ∈ S)).image c

/-- Definitional expansion of `SimpleGraph.availableColors`. -/
lemma availableColors_def (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset α)
    (S : Set V) [DecidablePred (· ∈ S)] (c : G.Coloring α) (v : V) :
    G.availableColors C S c v = C \ ((G.neighborFinset v).filter (· ∈ S)).image c := by
  unfold availableColors; rfl

/-- Membership characterization for `SimpleGraph.availableColors`: a color `a` is available at `v`
iff `a ∈ C` and every neighbor `u ∈ S` of `v` satisfies `c u ≠ a`. -/
@[simp, grind =]
theorem mem_availableColors_iff {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset α}
    {S : Set V} [DecidablePred (· ∈ S)] {c : G.Coloring α} {v : V} {a : α} :
    a ∈ G.availableColors C S c v ↔ a ∈ C ∧ ∀ u ∈ S, G.Adj v u → c u ≠ a := by
  simp only [availableColors_def, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
    mem_neighborFinset]
  exact ⟨fun ⟨ha, hnot⟩ ↦ ⟨ha, fun u huS hvu heq ↦ hnot ⟨u, ⟨hvu, huS⟩, heq⟩⟩,
    fun ⟨ha, hall⟩ ↦ ⟨ha, fun ⟨u, ⟨hvu, huS⟩, heq⟩ ↦ hall u huS hvu heq⟩⟩

/-- Every available color at `v` belongs to the ambient palette `C`. -/
theorem availableColors_subset (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset α)
    (S : Set V) [DecidablePred (· ∈ S)] (c : G.Coloring α) (v : V) :
    G.availableColors C S c v ⊆ C :=
  Finset.sdiff_subset

/-- If `c` takes values in `C`, then `c v` is available at `v` with respect to any clue set `S`. -/
theorem self_mem_availableColors {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset α}
    (S : Set V) [DecidablePred (· ∈ S)] {c : G.Coloring α} (hc : ∀ u, c u ∈ C) (v : V) :
    c v ∈ G.availableColors C S c v :=
  mem_availableColors_iff.mpr ⟨hc v, fun _ _ hvu heq ↦ c.valid hvu heq.symm⟩

/-- Restricting a `C`-valued proper coloring `c` to `G.induce Sᶜ` yields a list coloring for
`fun x ↦ G.availableColors C S c x.1`. -/
theorem respectsList_comap_induce_availableColors {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset α} (S : Set V) [DecidablePred (· ∈ S)] {c : G.Coloring α} (hc : ∀ u, c u ∈ C) :
    (c.comap (Embedding.induce Sᶜ).toHom).RespectsList
      (fun x : (Sᶜ : Set V) ↦ G.availableColors C S c x.val) :=
  Coloring.respectsList_iff.mpr fun x ↦ self_mem_availableColors S hc x.val

/-- Exact cardinality formula for `G.availableColors C S c v` when `c` takes values in `C` on all
`S`-neighbors of `v`. -/
theorem card_availableColors_eq {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset α}
    {S : Set V} [DecidablePred (· ∈ S)] {c : G.Coloring α} {v : V}
    (hc : ∀ u ∈ S, G.Adj v u → c u ∈ C) :
    (G.availableColors C S c v).card =
      C.card - (((G.neighborFinset v).filter (· ∈ S)).image c).card := by
  rw [availableColors_def]
  refine Finset.card_sdiff_of_subset fun a ha ↦ ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hvu, huS⟩ := Finset.mem_filter.mp hu
  exact hc u huS ((mem_neighborFinset G v u).mp hvu)

/-- Lower bound on `(G.availableColors C S c v).card` in terms of the number of neighbors of `v` in
`S`: at least `C.card - ((G.neighborFinset v).filter (· ∈ S)).card` colors remain available. -/
theorem card_availableColors_ge (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset α)
    (S : Set V) [DecidablePred (· ∈ S)] (c : G.Coloring α) (v : V) :
    C.card - ((G.neighborFinset v).filter (· ∈ S)).card ≤ (G.availableColors C S c v).card := by
  rw [availableColors_def]
  have h1 := Finset.card_image_le (f := c) (s := (G.neighborFinset v).filter (· ∈ S))
  have h2 := Finset.le_card_sdiff (((G.neighborFinset v).filter (· ∈ S)).image c) C
  omega

/-- Glue a proper coloring `c : G.Coloring α` on `S` with an available-color list coloring `c'` on
`G.induce Sᶜ` to form a proper coloring of `G`. -/
def glueAvailableColors (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset α}
    (S : Set V) [DecidablePred (· ∈ S)] (c : G.Coloring α) (c' : (G.induce Sᶜ).Coloring α)
    (hc' : c'.RespectsList (fun x : (Sᶜ : Set V) ↦ G.availableColors C S c x.val)) :
    G.Coloring α :=
  Coloring.mk (fun v ↦ if hv : v ∈ S then c v else c' ⟨v, hv⟩) fun {u v} huv ↦ by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp only [hu, hv, ↓reduceDIte]
    · exact c.valid huv
    · exact (mem_availableColors_iff.mp (Coloring.respectsList_iff.mp hc' ⟨v, hv⟩)).2 u hu huv.symm
    · exact ((mem_availableColors_iff.mp
        (Coloring.respectsList_iff.mp hc' ⟨u, hu⟩)).2 v hv huv).symm
    · exact c'.valid huv

/-- Definitional expansion of `SimpleGraph.glueAvailableColors`. -/
lemma glueAvailableColors_def (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset α}
    (S : Set V) [DecidablePred (· ∈ S)] (c : G.Coloring α) (c' : (G.induce Sᶜ).Coloring α)
    (hc' : c'.RespectsList (fun x : (Sᶜ : Set V) ↦ G.availableColors C S c x.val)) (v : V) :
    G.glueAvailableColors S c c' hc' v = if hv : v ∈ S then c v else c' ⟨v, hv⟩ := by
  unfold glueAvailableColors; rfl

/-- On any vertex `v ∈ S`, `G.glueAvailableColors S c c' hc'` agrees with `c`. -/
@[simp, grind =]
theorem glueAvailableColors_apply_of_mem (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset α}
    (S : Set V) [DecidablePred (· ∈ S)] (c : G.Coloring α) (c' : (G.induce Sᶜ).Coloring α)
    (hc' : c'.RespectsList (fun x : (Sᶜ : Set V) ↦ G.availableColors C S c x.val))
    {v : V} (hv : v ∈ S) :
    G.glueAvailableColors S c c' hc' v = c v := by
  rw [glueAvailableColors_def]; simp only [hv, ↓reduceDIte]

/-- On any vertex `v ∉ S`, `G.glueAvailableColors S c c' hc'` agrees with `c' ⟨v, hv⟩`. -/
@[simp, grind =]
theorem glueAvailableColors_apply_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset α}
    (S : Set V) [DecidablePred (· ∈ S)] (c : G.Coloring α) (c' : (G.induce Sᶜ).Coloring α)
    (hc' : c'.RespectsList (fun x : (Sᶜ : Set V) ↦ G.availableColors C S c x.val))
    {v : V} (hv : v ∉ S) :
    G.glueAvailableColors S c c' hc' v = c' ⟨v, hv⟩ := by
  rw [glueAvailableColors_def]; simp only [hv, ↓reduceDIte]

/-- If `c` takes values in `C`, then `G.glueAvailableColors S c c' hc'` also takes values in `C`
at every vertex. -/
theorem glueAvailableColors_mem (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset α}
    (S : Set V) [DecidablePred (· ∈ S)] {c : G.Coloring α} (hc : ∀ v, c v ∈ C)
    (c' : (G.induce Sᶜ).Coloring α)
    (hc' : c'.RespectsList (fun x : (Sᶜ : Set V) ↦ G.availableColors C S c x.val)) (v : V) :
    G.glueAvailableColors S c c' hc' v ∈ C := by
  by_cases hv : v ∈ S
  · rw [G.glueAvailableColors_apply_of_mem S c c' hc' hv]; exact hc v
  · rw [G.glueAvailableColors_apply_of_notMem S c c' hc' hv]
    exact (mem_availableColors_iff.mp (Coloring.respectsList_iff.mp hc' ⟨v, hv⟩)).1

/-- Whenever `c'` differs from the restriction `c.comap (Embedding.induce Sᶜ).toHom` on `Sᶜ`, the
glued coloring `G.glueAvailableColors S c c' hc'` differs from `c`. -/
theorem glueAvailableColors_ne_self (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset α}
    (S : Set V) [DecidablePred (· ∈ S)] (c : G.Coloring α) (c' : (G.induce Sᶜ).Coloring α)
    (hc' : c'.RespectsList (fun x : (Sᶜ : Set V) ↦ G.availableColors C S c x.val))
    (hne : c' ≠ c.comap (Embedding.induce Sᶜ).toHom) :
    G.glueAvailableColors S c c' hc' ≠ c := by
  intro heq; apply hne
  refine RelHom.ext fun ⟨v, hv⟩ ↦ ?_
  have hv' := DFunLike.congr_fun heq v
  rwa [G.glueAvailableColors_apply_of_notMem S c c' hc' hv] at hv'

/-- Gluing obstruction lemma: if `c : G.Coloring α` takes values in `C` and `c'` is an
available-color list coloring on `G.induce Sᶜ` distinct from `c.comap (Embedding.induce Sᶜ).toHom`,
then there exists a proper coloring `c₂ : G.Coloring α` with `c₂ ≠ c`, `∀ v, c₂ v ∈ C`, and
`∀ x : S, c₂ x.1 = c x.1`. -/
theorem exists_ne_coloring_of_induce_compl {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset α}
    (S : Set V) [DecidablePred (· ∈ S)] {c : G.Coloring α} (hc : ∀ v, c v ∈ C)
    {c' : (G.induce Sᶜ).Coloring α}
    (hc' : c'.RespectsList (fun x : (Sᶜ : Set V) ↦ G.availableColors C S c x.val))
    (hne : c' ≠ c.comap (Embedding.induce Sᶜ).toHom) :
    ∃ c₂ : G.Coloring α, c₂ ≠ c ∧ (∀ v, c₂ v ∈ C) ∧ ∀ x : S, c₂ x.val = c x.val :=
  ⟨G.glueAvailableColors S c c' hc', G.glueAvailableColors_ne_self S c c' hc' hne,
    G.glueAvailableColors_mem S hc c' hc',
    fun x ↦ G.glueAvailableColors_apply_of_mem S c c' hc' x.property⟩

/-- Residual path obstruction: if `c : G.Coloring α` takes values in `C`, the uncolored subgraph
`G.induce Sᶜ` is isomorphic to a nonempty path `pathGraph m` (`1 ≤ m`), and every vertex in `Sᶜ`
has at least `2` available colors in `C`, then `c` is not uniquely determined by its restriction to
`S` among `C`-valued proper colorings. -/
theorem exists_ne_coloring_of_iso_pathGraph {G : SimpleGraph V} [DecidableRel G.Adj] {C : Finset α}
    {S : Set V} [DecidablePred (· ∈ S)] {c : G.Coloring α} (hc : ∀ v, c v ∈ C)
    {m : ℕ} (hm : 1 ≤ m) (e : G.induce Sᶜ ≃g pathGraph m)
    (hcard : ∀ x : (Sᶜ : Set V), 2 ≤ (G.availableColors C S c x.val).card) :
    ∃ c₂ : G.Coloring α, c₂ ≠ c ∧ (∀ v, c₂ v ∈ C) ∧ ∀ x : S, c₂ x.val = c x.val := by
  let c₀ : (G.induce Sᶜ).Coloring α := c.comap (Embedding.induce Sᶜ).toHom
  have hc₀ : c₀.RespectsList (fun x : (Sᶜ : Set V) ↦ G.availableColors C S c x.val) :=
    respectsList_comap_induce_availableColors S hc
  let d₀ : (pathGraph m).Coloring α := c₀.comap e.symm.toHom
  obtain ⟨d', hd'_ne, hd'_resp⟩ :=
    exists_ne_respectsList_pathGraph hm (fun i ↦ hcard (e.symm i)) d₀ (hc₀.comap_iso e)
  let c' : (G.induce Sᶜ).Coloring α := d'.comap e.toHom
  have hc'_resp : c'.RespectsList (fun x : (Sᶜ : Set V) ↦ G.availableColors C S c x.val) :=
    Coloring.respectsList_iff.mpr fun x ↦ by
      simpa [c'] using Coloring.respectsList_iff.mp hd'_resp (e x)
  have hc'_ne : c' ≠ c₀ := fun heq ↦ hd'_ne (RelHom.ext fun i ↦ by
    simpa [c', d₀] using DFunLike.congr_fun heq (e.symm i))
  exact exists_ne_coloring_of_induce_compl S hc hc'_resp hc'_ne

/-- Residual `3`-color cycle obstruction: if `c : G.Coloring α` takes values in `C` with
`C.card ≤ 3`, the uncolored subgraph `G.induce Sᶜ` is isomorphic to a nonempty cycle `cycleGraph m`
(`1 ≤ m`), and every vertex in `Sᶜ` has at least `2` available colors in `C`, then `c` is not
uniquely determined by its restriction to `S` among `C`-valued proper colorings. -/
theorem exists_ne_coloring_of_iso_cycleGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {C : Finset α} (hC : C.card ≤ 3) {S : Set V} [DecidablePred (· ∈ S)]
    {c : G.Coloring α} (hc : ∀ v, c v ∈ C)
    {m : ℕ} (hm : 1 ≤ m) (e : G.induce Sᶜ ≃g cycleGraph m)
    (hcard : ∀ x : (Sᶜ : Set V), 2 ≤ (G.availableColors C S c x.val).card) :
    ∃ c₂ : G.Coloring α, c₂ ≠ c ∧ (∀ v, c₂ v ∈ C) ∧ ∀ x : S, c₂ x.val = c x.val := by
  let c₀ : (G.induce Sᶜ).Coloring α := c.comap (Embedding.induce Sᶜ).toHom
  have hc₀ : c₀.RespectsList (fun x : (Sᶜ : Set V) ↦ G.availableColors C S c x.val) :=
    respectsList_comap_induce_availableColors S hc
  let d₀ : (cycleGraph m).Coloring α := c₀.comap e.symm.toHom
  obtain ⟨d', hd'_ne, hd'_resp⟩ :=
    exists_ne_respectsList_cycleGraph_of_subset hm hC (fun i ↦ hcard (e.symm i))
      (fun i ↦ G.availableColors_subset C S c (e.symm i).val) d₀ (hc₀.comap_iso e)
  let c' : (G.induce Sᶜ).Coloring α := d'.comap e.toHom
  have hc'_resp : c'.RespectsList (fun x : (Sᶜ : Set V) ↦ G.availableColors C S c x.val) :=
    Coloring.respectsList_iff.mpr fun x ↦ by
      simpa [c'] using Coloring.respectsList_iff.mp hd'_resp (e x)
  have hc'_ne : c' ≠ c₀ := fun heq ↦ hd'_ne (RelHom.ext fun i ↦ by
    simpa [c', d₀] using DFunLike.congr_fun heq (e.symm i))
  exact exists_ne_coloring_of_induce_compl S hc hc'_resp hc'_ne

end ResidualAvailableColors

/-! ### 2. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` residual-obstruction witness on `cycleGraph 4`: fixing a single clue at
vertex `0` leaves an uncolored induced subgraph `(cycleGraph 4).induce ({0}ᶜ)` isomorphic to
`pathGraph 3` with at least `2` available colors in `Fin 3` at every uncolored vertex, yielding a
distinct `Fin 3`-coloring agreeing at vertex `0`. -/
theorem exists_ne_coloring_cycleGraph_four_clue_zero :
    ∃ c c₂ : (cycleGraph 4).Coloring (Fin 3),
      Nonempty (((cycleGraph 4).induce ({(0 : Fin 4)}ᶜ : Set (Fin 4))) ≃g pathGraph 3) ∧
        c₂ ≠ c ∧ c₂ 0 = c 0 := by
  have hvalid : ∀ u v : Fin 4, (cycleGraph 4).Adj u v →
      (if u.val % 2 = 0 then (0 : Fin 3) else 1) ≠ (if v.val % 2 = 0 then 0 else 1) := by
    decide
  let c : (cycleGraph 4).Coloring (Fin 3) :=
    Coloring.mk (fun i ↦ if i.val % 2 = 0 then 0 else 1) fun {u v} huv ↦ hvalid u v huv
  let toPath : ({(0 : Fin 4)}ᶜ : Set (Fin 4)) ≃ Fin 3 :=
    { toFun := fun x ↦ ⟨x.val.val - 1, by
        have hx : x.val ≠ 0 := x.property
        have hlt : x.val.val < 4 := x.val.isLt
        have hpos : 0 < x.val.val := Nat.pos_of_ne_zero fun h ↦ hx (Fin.ext h)
        omega⟩
      invFun := fun j ↦ ⟨⟨j.val + 1, by omega⟩, by
        change (⟨j.val + 1, _⟩ : Fin 4) ≠ 0
        intro h
        have hval : j.val + 1 = 0 := congrArg Fin.val h
        omega⟩
      left_inv := fun ⟨⟨v, hv⟩, hx⟩ ↦ by
        have hpos : 0 < v := Nat.pos_of_ne_zero fun h ↦ hx (Fin.ext h)
        ext; dsimp only; omega
      right_inv := fun ⟨j, hj⟩ ↦ by ext; dsimp only; omega }
  let e_symm : pathGraph 3 ≃g (cycleGraph 4).induce ({(0 : Fin 4)}ᶜ : Set (Fin 4)) :=
    { toPath.symm with
      map_rel_iff' := fun {j₁ j₂} ↦ by
        change (cycleGraph 4).Adj ⟨j₁.val + 1, _⟩ ⟨j₂.val + 1, _⟩ ↔ (pathGraph 3).Adj j₁ j₂
        fin_cases j₁ <;> fin_cases j₂ <;> decide }
  let e : (cycleGraph 4).induce ({(0 : Fin 4)}ᶜ : Set (Fin 4)) ≃g pathGraph 3 := e_symm.symm
  have hcard : ∀ x : ({(0 : Fin 4)}ᶜ : Set (Fin 4)),
      2 ≤ ((cycleGraph 4).availableColors Finset.univ {(0 : Fin 4)} c x.val).card := by
    rintro ⟨v, hv⟩
    have hge := (cycleGraph 4).card_availableColors_ge Finset.univ {(0 : Fin 4)} c v
    have hsub : ((cycleGraph 4).neighborFinset v).filter (· ∈ ({(0 : Fin 4)} : Set (Fin 4))) ⊆
        {0} := fun u hu ↦ by
      have hu0 : u = 0 := (Finset.mem_filter.mp hu).2
      exact Finset.mem_singleton.mpr hu0
    have hle : (((cycleGraph 4).neighborFinset v).filter
        (· ∈ ({(0 : Fin 4)} : Set (Fin 4)))).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    have huniv : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
    change 2 ≤ ((cycleGraph 4).availableColors Finset.univ {(0 : Fin 4)} c v).card
    omega
  obtain ⟨c₂, hne, _, hS⟩ :=
    exists_ne_coloring_of_iso_pathGraph (C := Finset.univ) (S := {(0 : Fin 4)}) (c := c)
      (fun _ ↦ Finset.mem_univ _) (by omega : 1 ≤ 3) e hcard
  exact ⟨c, c₂, ⟨e⟩, hne, hS ⟨0, rfl⟩⟩

/-- Concrete `[Nontrivial]` residual-obstruction witness for `exists_ne_coloring_of_iso_cycleGraph`
on `cycleGraph 4` with empty clue set `∅` and palette `Finset.univ : Finset (Fin 3)`. -/
theorem exists_ne_coloring_cycleGraph_four_empty_clues :
    ∃ c c₂ : (cycleGraph 4).Coloring (Fin 3),
      Nonempty (((cycleGraph 4).induce ((∅ : Set (Fin 4))ᶜ)) ≃g cycleGraph 4) ∧ c₂ ≠ c := by
  have hvalid : ∀ u v : Fin 4, (cycleGraph 4).Adj u v →
      (if u.val % 2 = 0 then (0 : Fin 3) else 1) ≠ (if v.val % 2 = 0 then 0 else 1) := by
    decide
  let c : (cycleGraph 4).Coloring (Fin 3) :=
    Coloring.mk (fun i ↦ if i.val % 2 = 0 then 0 else 1) fun {u v} huv ↦ hvalid u v huv
  let e : (cycleGraph 4).induce ((∅ : Set (Fin 4))ᶜ) ≃g cycleGraph 4 :=
    { toFun := fun x ↦ x.val
      invFun := fun i ↦ ⟨i, Set.notMem_empty i⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hcard : ∀ x : ((∅ : Set (Fin 4))ᶜ : Set (Fin 4)),
      2 ≤ ((cycleGraph 4).availableColors Finset.univ ∅ c x.val).card := by
    rintro ⟨v, _⟩
    have hge := (cycleGraph 4).card_availableColors_ge Finset.univ ∅ c v
    have hempty : ((cycleGraph 4).neighborFinset v).filter (· ∈ (∅ : Set (Fin 4))) = ∅ := by simp
    have huniv : (Finset.univ : Finset (Fin 3)).card = 3 := by simp
    change 2 ≤ ((cycleGraph 4).availableColors Finset.univ ∅ c v).card
    rw [hempty, Finset.card_empty] at hge
    omega
  have hC3 : (Finset.univ : Finset (Fin 3)).card ≤ 3 := by simp
  obtain ⟨c₂, hne, _, _⟩ :=
    exists_ne_coloring_of_iso_cycleGraph hC3 (S := (∅ : Set (Fin 4))) (c := c)
      (fun _ ↦ Finset.mem_univ _) (by omega : 1 ≤ 4) e hcard
  exact ⟨c, c₂, ⟨e⟩, hne⟩

end Witnesses

end SimpleGraph
