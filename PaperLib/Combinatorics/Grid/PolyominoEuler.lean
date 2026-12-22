module

public import PaperLib.Combinatorics.Grid.Polyomino
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.Grid.BoundaryConnectivity
import PaperLib.Combinatorics.Grid.EulerCharacteristic

/-!
# Simply Connected Polyominoes, No-Diagonal-Pinch, and Horizontal Run Trees

This module defines lattice rectangles and simply connected lattice polyominoes
$P \subseteq \mathbb{Z} \times \mathbb{Z}$ (connected finite cell configurations whose complement
$\mathbb{Z}^2 \setminus P$ is $4$-connected), proves the no-diagonal-pinch lemma via $\mathbb{F}_2$
unit-square cycle decomposition, and proves that the maximal horizontal run adjacency graph of any
simply connected polyomino is a finite tree via the planar cubical Euler characteristic.

## Main declarations

- `Combinatorics.Grid.rectFinset`, `Combinatorics.Grid.isPolyomino_rectFinset`: axis-aligned
  half-open integer lattice rectangles $[x_1, x_2) \times [y_1, y_2)$ and connectedness.
- `Combinatorics.Grid.IsSimplyConnectedPolyomino`,
  `Combinatorics.Grid.isSimplyConnectedPolyomino_map_iff`,
  `Combinatorics.Grid.isSimplyConnectedPolyomino_rectFinset`: simply connected polyominoes,
  lattice-automorphism invariance, and simple connectivity of rectangles.
- `Combinatorics.Grid.IsSimplyConnectedPolyomino.mem_or_mem_of_mem_diag_add_one`,
  `Combinatorics.Grid.IsSimplyConnectedPolyomino.mem_or_mem_of_mem_diag_sub_one`: no-diagonal-pinch
  lemmas via $\mathbb{F}_2$ unit-square cycle decomposition.
- `Combinatorics.Grid.IsHorizRun`, `Combinatorics.Grid.HorizRun`,
  `Combinatorics.Grid.horizRunGraph`, `Combinatorics.Grid.horizRun_eq_of_overlap`,
  `Combinatorics.Grid.exists_horizRun_of_cell`,
  `Combinatorics.Grid.IsPolyomino.connected_horizRunGraph`,
  `Combinatorics.Grid.IsSimplyConnectedPolyomino.isTree_horizRunGraph`: maximal horizontal runs
  and tree structure of the horizontal run graph via the planar cubical Euler formula.

## References

* David Ellison, Bertrand Jouve, Lewi Stone, *Switching checkerboards in (0,1)-matrices*,
  arXiv:2212.07706 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics.Grid

section RectanglesAndSimplyConnected

/-- The axis-aligned half-open lattice rectangle $[x_1, x_2) \times [y_1, y_2) \subseteq
\mathbb{Z} \times \mathbb{Z}$. -/
def rectFinset (x₁ x₂ y₁ y₂ : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Ico x₁ x₂ ×ˢ Finset.Ico y₁ y₂

/-- Definitional unfolding of `Combinatorics.Grid.rectFinset`. -/
lemma rectFinset_def (x₁ x₂ y₁ y₂ : ℤ) :
    rectFinset x₁ x₂ y₁ y₂ = Finset.Ico x₁ x₂ ×ˢ Finset.Ico y₁ y₂ := rfl

/-- Membership characterization for `Combinatorics.Grid.rectFinset`. -/
@[simp, grind =] lemma mem_rectFinset {x₁ x₂ y₁ y₂ : ℤ} {p : ℤ × ℤ} :
    p ∈ rectFinset x₁ x₂ y₁ y₂ ↔ x₁ ≤ p.1 ∧ p.1 < x₂ ∧ y₁ ≤ p.2 ∧ p.2 < y₂ := by
  simp only [rectFinset_def, Finset.mem_product, Finset.mem_Ico, and_assoc]

/-- A lattice rectangle `Combinatorics.Grid.rectFinset` $x_1\;x_2\;y_1\;y_2$ is nonempty if and
only if $x_1 < x_2$ and $y_1 < y_2$. -/
lemma rectFinset_nonempty_iff {x₁ x₂ y₁ y₂ : ℤ} :
    (rectFinset x₁ x₂ y₁ y₂).Nonempty ↔ x₁ < x₂ ∧ y₁ < y₂ := by
  constructor
  · rintro ⟨p, hp⟩
    obtain ⟨hx1, hx2, hy1, hy2⟩ := mem_rectFinset.mp hp
    exact ⟨by omega, by omega⟩
  · rintro ⟨hx, hy⟩
    exact ⟨(x₁, y₁), mem_rectFinset.mpr ⟨le_rfl, hx, le_rfl, hy⟩⟩

/-- Any horizontal lattice segment joining $(x_0, y)$ to $(x_1, y)$ inside $S \subseteq
\mathbb{Z}^2$ witnesses reachability in `Combinatorics.Grid.gridGraphZ2` induced on $S$. -/
lemma reachable_induce_gridGraphZ2_horiz (S : Set (ℤ × ℤ)) (x₀ x₁ y : ℤ)
    (h : ∀ x, min x₀ x₁ ≤ x → x ≤ max x₀ x₁ → (x, y) ∈ S) :
    (gridGraphZ2.induce S).Reachable
      ⟨(x₀, y), h x₀ (min_le_left _ _) (le_max_left _ _)⟩
      ⟨(x₁, y), h x₁ (min_le_right _ _) (le_max_right _ _)⟩ := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (x₁ - x₀).natAbs = k := ⟨_, rfl⟩
  induction k generalizing x₀ with
  | zero =>
    have hx : x₀ = x₁ := by omega
    subst hx; exact SimpleGraph.Reachable.rfl
  | succ k ih =>
    let step : ℤ := if x₀ < x₁ then 1 else -1
    have hstep : ∀ x, min (x₀ + step) x₁ ≤ x → x ≤ max (x₀ + step) x₁ → (x, y) ∈ S :=
      fun x hl hr ↦ h x (by dsimp [step] at hl; split_ifs at hl <;> omega)
        (by dsimp [step] at hr; split_ifs at hr <;> omega)
    have hadj : (gridGraphZ2.induce S).Adj
        ⟨(x₀, y), h x₀ (min_le_left _ _) (le_max_left _ _)⟩
        ⟨(x₀ + step, y), hstep (x₀ + step) (min_le_left _ _) (le_max_left _ _)⟩ := by
      rw [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, gridGraphZ2_adj]
      dsimp [step]; split_ifs <;> omega
    exact hadj.reachable.trans (ih (x₀ + step) hstep (by dsimp [step]; split_ifs <;> omega))

/-- Any vertical lattice segment joining $(x, y_0)$ to $(x, y_1)$ inside $S \subseteq
\mathbb{Z}^2$ witnesses reachability in `Combinatorics.Grid.gridGraphZ2` induced on $S$. -/
lemma reachable_induce_gridGraphZ2_vert (S : Set (ℤ × ℤ)) (x y₀ y₁ : ℤ)
    (h : ∀ y, min y₀ y₁ ≤ y → y ≤ max y₀ y₁ → (x, y) ∈ S) :
    (gridGraphZ2.induce S).Reachable
      ⟨(x, y₀), h y₀ (min_le_left _ _) (le_max_left _ _)⟩
      ⟨(x, y₁), h y₁ (min_le_right _ _) (le_max_right _ _)⟩ := by
  let S' : Set (ℤ × ℤ) := Prod.swap ⁻¹' S
  let f : gridGraphZ2.induce S' →g gridGraphZ2.induce S :=
    { toFun := fun v ↦ ⟨v.val.swap, v.property⟩
      map_rel' := fun {u v} huv ↦ by
        rw [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, gridGraphZ2_adj] at huv ⊢
        simpa [add_comm] using huv }
  have h' := (reachable_induce_gridGraphZ2_horiz S' y₀ y₁ x fun y hl hr ↦ h y hl hr).map f
  exact h'

/-- Every nonempty lattice rectangle $[x_1, x_2) \times [y_1, y_2)$ with $x_1 < x_2$ and $y_1 < y_2$
is a connected polyomino. -/
theorem isPolyomino_rectFinset {x₁ x₂ y₁ y₂ : ℤ} (hx : x₁ < x₂) (hy : y₁ < y₂) :
    IsPolyomino (rectFinset x₁ x₂ y₁ y₂) := by
  refine ⟨rectFinset_nonempty_iff.mpr ⟨hx, hy⟩, ?_⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  have hbase : (x₁, y₁) ∈ rectFinset x₁ x₂ y₁ y₂ := mem_rectFinset.mpr ⟨le_rfl, hx, le_rfl, hy⟩
  refine ⟨⟨(x₁, y₁), hbase⟩, fun ⟨⟨x, y⟩, hxy⟩ ↦ ?_⟩
  obtain ⟨hx1, hx2, _, _⟩ := mem_rectFinset.mp hxy
  have h1 := reachable_induce_gridGraphZ2_horiz (rectFinset x₁ x₂ y₁ y₂ : Set (ℤ × ℤ)) x₁ x y₁
    fun t _ _ ↦ Finset.mem_coe.mpr (mem_rectFinset.mpr ⟨by omega, by omega, le_rfl, hy⟩)
  have h2 := reachable_induce_gridGraphZ2_vert (rectFinset x₁ x₂ y₁ y₂ : Set (ℤ × ℤ)) x y₁ y
    fun t _ _ ↦ Finset.mem_coe.mpr (mem_rectFinset.mpr ⟨hx1, hx2, by omega, by omega⟩)
  exact h1.trans h2

/-- A finite lattice configuration $P \subseteq \mathbb{Z} \times \mathbb{Z}$ is a *simply
connected polyomino* if it is a connected polyomino whose complement $\mathbb{Z}^2 \setminus P$
induces a preconnected subgraph of `Combinatorics.Grid.gridGraphZ2`. -/
def IsSimplyConnectedPolyomino (P : Finset (ℤ × ℤ)) : Prop :=
  IsPolyomino P ∧ (gridGraphZ2.induce (Pᶜ : Set (ℤ × ℤ))).Preconnected

/-- Definitional unfolding of `Combinatorics.Grid.IsSimplyConnectedPolyomino`. -/
lemma isSimplyConnectedPolyomino_def (P : Finset (ℤ × ℤ)) :
    IsSimplyConnectedPolyomino P =
      (IsPolyomino P ∧ (gridGraphZ2.induce (Pᶜ : Set (ℤ × ℤ))).Preconnected) := rfl

/-- Logical characterization of `Combinatorics.Grid.IsSimplyConnectedPolyomino`. -/
@[simp, grind =] lemma isSimplyConnectedPolyomino_iff {P : Finset (ℤ × ℤ)} :
    IsSimplyConnectedPolyomino P ↔
      IsPolyomino P ∧ (gridGraphZ2.induce (Pᶜ : Set (ℤ × ℤ))).Preconnected := Iff.rfl

/-- Every simply connected polyomino is a polyomino. -/
lemma IsSimplyConnectedPolyomino.isPolyomino {P : Finset (ℤ × ℤ)}
    (hP : IsSimplyConnectedPolyomino P) : IsPolyomino P := hP.1

/-- The complement of a simply connected polyomino induces a preconnected subgraph of
`Combinatorics.Grid.gridGraphZ2`. -/
lemma IsSimplyConnectedPolyomino.preconnected_compl {P : Finset (ℤ × ℤ)}
    (hP : IsSimplyConnectedPolyomino P) :
    (gridGraphZ2.induce (Pᶜ : Set (ℤ × ℤ))).Preconnected := hP.2

private lemma mem_map_iso_iff (e : gridGraphZ2 ≃g gridGraphZ2) {P : Finset (ℤ × ℤ)}
    {p : ℤ × ℤ} : p ∈ P.map e.toEquiv.toEmbedding ↔ e.symm p ∈ P := by
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  exact ⟨fun ⟨q, hq, h⟩ ↦ h ▸ (e.symm_apply_apply q).symm ▸ hq,
    fun h ↦ ⟨e.symm p, h, e.apply_symm_apply p⟩⟩

/-- Automorphisms of `Combinatorics.Grid.gridGraphZ2` preserve
`Combinatorics.Grid.IsSimplyConnectedPolyomino`. -/
lemma isSimplyConnectedPolyomino_map_iff (e : gridGraphZ2 ≃g gridGraphZ2)
    (P : Finset (ℤ × ℤ)) :
    IsSimplyConnectedPolyomino (P.map e.toEquiv.toEmbedding) ↔ IsSimplyConnectedPolyomino P := by
  let iso : gridGraphZ2.induce (Pᶜ : Set (ℤ × ℤ)) ≃g
      gridGraphZ2.induce ((P.map e.toEquiv.toEmbedding : Finset (ℤ × ℤ))ᶜ : Set (ℤ × ℤ)) :=
    { toFun := fun v ↦ ⟨e v.val, fun hm ↦ by
        rcases Finset.mem_map.mp hm with ⟨w, hw, hwe⟩
        exact v.property (e.injective hwe ▸ hw)⟩
      invFun := fun v ↦ ⟨e.symm v.val, fun hm ↦
        v.property (Finset.mem_map.mpr ⟨e.symm v.val, hm, e.apply_symm_apply v.val⟩)⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.val)
      right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.val)
      map_rel_iff' := by
        simp only [Equiv.coe_fn_mk, SimpleGraph.comap_adj, Function.Embedding.coe_subtype,
          e.map_rel_iff, implies_true] }
  simp only [isSimplyConnectedPolyomino_iff, isPolyomino_map_iff, ← iso.preconnected_iff]

/-- Every cell outside a lattice rectangle $[x_1, x_2) \times [y_1, y_2)$ is reachable in the
complement grid graph from the exterior corner $(x_1 - 1, y_1 - 1)$. -/
lemma reachable_compl_rectFinset (x₁ x₂ y₁ y₂ : ℤ)
    {p : ℤ × ℤ} (hp : p ∈ ((rectFinset x₁ x₂ y₁ y₂ : Finset (ℤ × ℤ))ᶜ : Set (ℤ × ℤ))) :
    (gridGraphZ2.induce ((rectFinset x₁ x₂ y₁ y₂ : Finset (ℤ × ℤ))ᶜ : Set (ℤ × ℤ))).Reachable
      ⟨(x₁ - 1, y₁ - 1), by simp⟩ ⟨p, hp⟩ := by
  set S : Set (ℤ × ℤ) := ((rectFinset x₁ x₂ y₁ y₂ : Finset (ℤ × ℤ))ᶜ : Set (ℤ × ℤ))
  have hmem : ∀ a b : ℤ, (a < x₁ ∨ x₂ ≤ a ∨ b < y₁ ∨ y₂ ≤ b) → (a, b) ∈ S := fun a b h hm ↦ by
    simp only [Finset.mem_coe, mem_rectFinset] at hm; omega
  rcases p with ⟨x, y⟩
  have hxy : (x < x₁ ∨ x₂ ≤ x) ∨ (y < y₁ ∨ y₂ ≤ y) := by
    simp only [S, Set.mem_compl_iff, Finset.mem_coe, mem_rectFinset] at hp; omega
  rcases hxy with hx | hy
  · exact (reachable_induce_gridGraphZ2_horiz S (x₁ - 1) x (y₁ - 1)
      fun t _ _ ↦ hmem t (y₁ - 1) (Or.inr (Or.inr (Or.inl (by omega))))).trans
      (reachable_induce_gridGraphZ2_vert S x (y₁ - 1) y fun t _ _ ↦ hmem x t (by omega))
  · exact (reachable_induce_gridGraphZ2_vert S (x₁ - 1) (y₁ - 1) y
      fun t _ _ ↦ hmem (x₁ - 1) t (Or.inl (by omega))).trans
      (reachable_induce_gridGraphZ2_horiz S (x₁ - 1) x y fun t _ _ ↦ hmem t y (by omega))

/-- Every nonempty lattice rectangle $[x_1, x_2) \times [y_1, y_2)$ with $x_1 < x_2$ and $y_1 < y_2$
is a simply connected polyomino. -/
theorem isSimplyConnectedPolyomino_rectFinset {x₁ x₂ y₁ y₂ : ℤ} (hx : x₁ < x₂) (hy : y₁ < y₂) :
    IsSimplyConnectedPolyomino (rectFinset x₁ x₂ y₁ y₂) := by
  refine ⟨isPolyomino_rectFinset hx hy, fun u v ↦ ?_⟩
  exact (reachable_compl_rectFinset x₁ x₂ y₁ y₂ u.property).symm.trans
    (reachable_compl_rectFinset x₁ x₂ y₁ y₂ v.property)

end RectanglesAndSimplyConnected

section NoDiagonalPinch

private def z2ToFin2 (p : ℤ × ℤ) : Fin 2 → ℤ := fun i ↦ if i = 0 then p.1 else p.2

private def gridGraphZ2IsoIntLattice : gridGraphZ2 ≃g SimpleGraph.intLatticeGraph 2 where
  toFun := z2ToFin2
  invFun f := (f 0, f 1)
  left_inv p := by simp [z2ToFin2]
  right_inv f := funext fun i ↦ by fin_cases i <;> simp [z2ToFin2]
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, SimpleGraph.intLatticeGraph_adj, Fin.sum_univ_two, z2ToFin2,
      Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, gridGraphZ2_adj, ← Int.natCast_natAbs]
    omega

private lemma z2ToFin2_eq_iff {u v : ℤ × ℤ} : z2ToFin2 u = z2ToFin2 v ↔ u = v :=
  gridGraphZ2IsoIntLattice.injective.eq_iff

private def walkEdgeXor :
    ∀ {u v : Fin 2 → ℤ}, (SimpleGraph.intLatticeGraph 2).Walk u v → Finset (Sym2 (Fin 2 → ℤ))
  | _, _, .nil => ∅
  | u, _, @SimpleGraph.Walk.cons _ _ _ w _ _ p => symmDiff {s(u, w)} (walkEdgeXor p)

private lemma walkEdgeXor_append {u v w : Fin 2 → ℤ}
    (p : (SimpleGraph.intLatticeGraph 2).Walk u v)
    (q : (SimpleGraph.intLatticeGraph 2).Walk v w) :
    walkEdgeXor (p.append q) = symmDiff (walkEdgeXor p) (walkEdgeXor q) := by
  induction p with
  | nil => simp [walkEdgeXor, symmDiff_def]
  | cons _ _ ih => simp [walkEdgeXor, ih, symmDiff_assoc]

private lemma walkEdgeXor_subset_edges {u v : Fin 2 → ℤ}
    (p : (SimpleGraph.intLatticeGraph 2).Walk u v) {e : Sym2 (Fin 2 → ℤ)}
    (he : e ∈ walkEdgeXor p) : e ∈ p.edges := by
  induction p with
  | nil => simp [walkEdgeXor] at he
  | cons _ p ih =>
    simp only [walkEdgeXor, Finset.mem_symmDiff, Finset.mem_singleton] at he
    exact he.elim (fun h ↦ by simp [h.1]) (fun h ↦ List.mem_cons_of_mem _ (ih h.1))

private lemma even_card_filter_symmDiff_node {α : Type*} [DecidableEq α] (A B : Finset α)
    (P : α → Prop) [DecidablePred P] :
    Even ((symmDiff A B).filter P).card ↔
      (Even (A.filter P).card ↔ Even (B.filter P).card) := by
  have hfilt : (symmDiff A B).filter P = symmDiff (A.filter P) (B.filter P) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_symmDiff]; tauto
  rw [hfilt]; set X := A.filter P; set Y := B.filter P
  have hdisj : Disjoint (X \ Y) (Y \ X) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  have hcard : (symmDiff X Y).card + 2 * (X ∩ Y).card = X.card + Y.card := by
    rw [show symmDiff X Y = (X \ Y) ∪ (Y \ X) from rfl, Finset.card_union_of_disjoint hdisj]
    have h1 := Finset.card_sdiff_add_card_inter X Y
    have h2 := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm] at h2; omega
  rw [Nat.even_iff, Nat.even_iff, Nat.even_iff]; omega

private lemma even_card_filter_walkEdgeXor_iff {u v : Fin 2 → ℤ}
    (p : (SimpleGraph.intLatticeGraph 2).Walk u v) (w : Fin 2 → ℤ) :
    Even ((walkEdgeXor p).filter (w ∈ ·)).card ↔ (w = u ↔ w = v) := by
  induction p with
  | nil => simp [walkEdgeXor]
  | @cons a b _ hadj _ ih =>
    rw [walkEdgeXor, even_card_filter_symmDiff_node, ih]
    have hsing : Even (({s(a, b)} : Finset (Sym2 (Fin 2 → ℤ))).filter (w ∈ ·)).card ↔
        (w ≠ a ∧ w ≠ b) := by
      by_cases hw : w ∈ s(a, b)
      · simp only [Finset.filter_singleton, hw, ↓reduceIte, Finset.card_singleton]
        rw [Sym2.mem_iff] at hw
        exact ⟨fun h ↦ absurd h (by decide),
          fun ⟨_, _⟩ ↦ by rcases hw with rfl | rfl <;> contradiction⟩
      · simp only [Finset.filter_singleton, hw, ↓reduceIte, Finset.card_empty]
        rw [Sym2.mem_iff, not_or] at hw; exact ⟨fun _ ↦ hw, fun _ ↦ ⟨0, rfl⟩⟩
    rw [hsing]; by_cases hwa : w = a
    · subst hwa; simp [hadj.ne]
    · by_cases hwb : w = b
      · subst hwb; simp [hadj.ne.symm]
      · simp [hwa, hwb]

private def sqEdges (q : ℤ × ℤ) : Finset (Sym2 (Fin 2 → ℤ)) :=
  unitSquareEdges (z2ToFin2 q) 0 1 (by decide)

private lemma unitSquareEdges_fin2_eq_sqEdges (x : Fin 2 → ℤ) (i j : Fin 2) (hij : i ≠ j) :
    unitSquareEdges x i j hij = sqEdges (x 0, x 1) := by
  have hx : z2ToFin2 (x 0, x 1) = x := funext fun k ↦ by fin_cases k <;> simp [z2ToFin2]
  dsimp only [sqEdges]; rw [hx, unitSquareEdges_def, unitSquareEdges_def]
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rfl
  · ext e; simp only [Finset.mem_insert, Finset.mem_singleton]
    have h10 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
    have h00 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    rw [h10, h00, add_right_comm x (intAxisPoint 2 1 1) (intAxisPoint 2 0 1),
      Sym2.eq_swap (a := x + intAxisPoint 2 1 1) (b := x),
      Sym2.eq_swap (a := x + intAxisPoint 2 0 1 + intAxisPoint 2 1 1) (b := x + intAxisPoint 2 1 1),
      Sym2.eq_swap (a := x + intAxisPoint 2 0 1 + intAxisPoint 2 1 1) (b := x + intAxisPoint 2 0 1),
      Sym2.eq_swap (a := x + intAxisPoint 2 0 1) (b := x)]
    tauto
  · exact absurd rfl hij

private lemma mem_sqEdges_iff (q : ℤ × ℤ) (e : Sym2 (Fin 2 → ℤ)) :
    e ∈ sqEdges q ↔
      e = s(z2ToFin2 q, z2ToFin2 (q.1 + 1, q.2)) ∨
      e = s(z2ToFin2 (q.1 + 1, q.2), z2ToFin2 (q.1 + 1, q.2 + 1)) ∨
      e = s(z2ToFin2 (q.1 + 1, q.2 + 1), z2ToFin2 (q.1, q.2 + 1)) ∨
      e = s(z2ToFin2 (q.1, q.2 + 1), z2ToFin2 q) := by
  have h1 : z2ToFin2 q + intAxisPoint 2 0 1 = z2ToFin2 (q.1 + 1, q.2) :=
    funext fun k ↦ by fin_cases k <;> simp [z2ToFin2]
  have h2 : z2ToFin2 q + intAxisPoint 2 1 1 = z2ToFin2 (q.1, q.2 + 1) :=
    funext fun k ↦ by fin_cases k <;> simp [z2ToFin2]
  have h3 : z2ToFin2 q + intAxisPoint 2 0 1 + intAxisPoint 2 1 1 =
      z2ToFin2 (q.1 + 1, q.2 + 1) :=
    funext fun k ↦ by fin_cases k <;> simp [z2ToFin2]
  rw [sqEdges, unitSquareEdges_def, h3, h1, h2]
  simp only [Finset.mem_insert, Finset.mem_singleton]

private lemma mem_sqEdges_shared_vert (a b : ℤ) (q : ℤ × ℤ) :
    s(z2ToFin2 (a, b), z2ToFin2 (a, b + 1)) ∈ sqEdges q ↔ q = (a, b) ∨ q = (a - 1, b) := by
  simp only [mem_sqEdges_iff, Sym2.eq_iff, z2ToFin2_eq_iff, Prod.ext_iff]; omega

private lemma mem_sqEdges_shared_horiz (a b : ℤ) (q : ℤ × ℤ) :
    s(z2ToFin2 (a, b), z2ToFin2 (a + 1, b)) ∈ sqEdges q ↔ q = (a, b) ∨ q = (a, b - 1) := by
  simp only [mem_sqEdges_iff, Sym2.eq_iff, z2ToFin2_eq_iff, Prod.ext_iff]; omega

private lemma sqEdges_inj {q₁ q₂ : ℤ × ℤ} (h : sqEdges q₁ = sqEdges q₂) : q₁ = q₂ := by
  have hv := (mem_sqEdges_shared_vert q₁.1 q₁.2 q₂).mp
    (h ▸ (mem_sqEdges_shared_vert q₁.1 q₁.2 q₁).mpr (Or.inl rfl))
  have hh := (mem_sqEdges_shared_horiz q₁.1 q₁.2 q₂).mp
    (h ▸ (mem_sqEdges_shared_horiz q₁.1 q₁.2 q₁).mpr (Or.inl rfl))
  rcases hv with hv | h1
  · exact hv.symm
  · rcases hh with hh | h2
    · exact hh.symm
    · rw [h1, Prod.mk.injEq] at h2; omega

private def sqParity (L : List (Finset (Sym2 (Fin 2 → ℤ)))) (q : ℤ × ℤ) : Bool :=
  L.foldr (fun S b ↦ xor (decide (S = sqEdges q)) b) false

private lemma decide_mem_foldr_symmDiff_eq_xor
    (L : List (Finset (Sym2 (Fin 2 → ℤ)))) (e : Sym2 (Fin 2 → ℤ)) :
    decide (e ∈ L.foldr symmDiff ∅) =
      L.foldr (fun S b ↦ xor (decide (e ∈ S)) b) false := by
  classical
  induction L with
  | nil => simp
  | cons S L ih =>
    rw [List.foldr_cons, List.foldr_cons, ← ih]
    by_cases hS : e ∈ S <;> by_cases hL : e ∈ L.foldr symmDiff ∅ <;>
      simp [Finset.mem_symmDiff, hS, hL]

private lemma foldr_xor_mem_eq_xor_sqParity
    (L : List (Finset (Sym2 (Fin 2 → ℤ))))
    (hL : ∀ S ∈ L, ∃ q : ℤ × ℤ, S = sqEdges q)
    {e : Sym2 (Fin 2 → ℤ)} {q₁ q₂ : ℤ × ℤ} (hqne : q₁ ≠ q₂)
    (heq : ∀ q, e ∈ sqEdges q ↔ q = q₁ ∨ q = q₂) :
    L.foldr (fun S b ↦ xor (decide (e ∈ S)) b) false =
      xor (sqParity L q₁) (sqParity L q₂) := by
  classical
  induction L with
  | nil => simp [sqParity]
  | cons S L ih =>
    obtain ⟨q, rfl⟩ := hL S List.mem_cons_self
    have ih' := ih fun T hT ↦ hL T (List.mem_cons_of_mem _ hT)
    simp only [sqParity, List.foldr_cons] at ih' ⊢
    rw [ih']
    by_cases hq1 : q = q₁
    · subst hq1
      have hne2 : sqEdges q ≠ sqEdges q₂ := fun h ↦ hqne (sqEdges_inj h)
      simp [(heq q).mpr (Or.inl rfl), hne2]
    · by_cases hq2 : q = q₂
      · subst hq2
        have hne1 : sqEdges q ≠ sqEdges q₁ := fun h ↦ hq1 (sqEdges_inj h)
        simp [(heq q).mpr (Or.inr rfl), hne1]
      · have hne1 : sqEdges q ≠ sqEdges q₁ := fun h ↦ hq1 (sqEdges_inj h)
        have hne2 : sqEdges q ≠ sqEdges q₂ := fun h ↦ hq2 (sqEdges_inj h)
        have heS : e ∉ sqEdges q := fun h ↦ ((heq q).mp h).elim hq1 hq2
        simp [heS, hne1, hne2]

private lemma sqParity_xor_eq_decide
    (L : List (Finset (Sym2 (Fin 2 → ℤ)))) (hL : ∀ S ∈ L, ∃ q : ℤ × ℤ, S = sqEdges q)
    {e : Sym2 (Fin 2 → ℤ)} {q₁ q₂ : ℤ × ℤ} (hqne : q₁ ≠ q₂)
    (heq : ∀ q, e ∈ sqEdges q ↔ q = q₁ ∨ q = q₂) :
    xor (sqParity L q₁) (sqParity L q₂) = decide (e ∈ L.foldr symmDiff ∅) := by
  rw [decide_mem_foldr_symmDiff_eq_xor, foldr_xor_mem_eq_xor_sqParity L hL hqne heq]

private lemma sqParity_eq_of_edge_notMem
    (L : List (Finset (Sym2 (Fin 2 → ℤ)))) (hL : ∀ S ∈ L, ∃ q : ℤ × ℤ, S = sqEdges q)
    {e : Sym2 (Fin 2 → ℤ)} {q₁ q₂ : ℤ × ℤ} (hqne : q₁ ≠ q₂)
    (heq : ∀ q, e ∈ sqEdges q ↔ q = q₁ ∨ q = q₂) (heC : e ∉ L.foldr symmDiff ∅) :
    sqParity L q₁ = sqParity L q₂ := by
  have h1 := sqParity_xor_eq_decide L hL hqne heq
  rw [decide_eq_false heC] at h1
  cases hp1 : sqParity L q₁ <;> cases hp2 : sqParity L q₂ <;> simp_all

private lemma sqParity_ne_of_edge_mem
    (L : List (Finset (Sym2 (Fin 2 → ℤ)))) (hL : ∀ S ∈ L, ∃ q : ℤ × ℤ, S = sqEdges q)
    {e : Sym2 (Fin 2 → ℤ)} {q₁ q₂ : ℤ × ℤ} (hqne : q₁ ≠ q₂)
    (heq : ∀ q, e ∈ sqEdges q ↔ q = q₁ ∨ q = q₂) (heC : e ∈ L.foldr symmDiff ∅) :
    sqParity L q₁ ≠ sqParity L q₂ := by
  have h1 := sqParity_xor_eq_decide L hL hqne heq
  rw [decide_eq_true heC] at h1
  cases hp1 : sqParity L q₁ <;> cases hp2 : sqParity L q₂ <;> simp_all

private lemma sqParity_eq_add_one_fst
    {Q : Finset (ℤ × ℤ)} {L : List (Finset (Sym2 (Fin 2 → ℤ)))}
    (hL : ∀ S ∈ L, ∃ q : ℤ × ℤ, S = sqEdges q)
    (hedge : ∀ {a : ℤ × ℤ}, a ∉ Q → a ≠ (0, 1) →
      ∀ e : Sym2 (Fin 2 → ℤ), z2ToFin2 a ∈ e → e ∉ L.foldr symmDiff ∅)
    {x y : ℤ} (hQ : (x + 1, y) ∉ Q) (h01 : (x + 1, y) ≠ (0, 1)) :
    sqParity L (x, y) = sqParity L (x + 1, y) := by
  refine (sqParity_eq_of_edge_notMem L hL (by intro h; simp only [Prod.mk.injEq] at h; omega)
    (e := s(z2ToFin2 (x + 1, y), z2ToFin2 (x + 1, y + 1))) (fun q ↦ ?_)
    (hedge hQ h01 _ (Sym2.mem_mk_left _ _))).symm
  rw [mem_sqEdges_shared_vert, show (x + 1 - 1 : ℤ) = x by omega]

private lemma sqParity_eq_add_one_snd
    {Q : Finset (ℤ × ℤ)} {L : List (Finset (Sym2 (Fin 2 → ℤ)))}
    (hL : ∀ S ∈ L, ∃ q : ℤ × ℤ, S = sqEdges q)
    (hedge : ∀ {a : ℤ × ℤ}, a ∉ Q → a ≠ (0, 1) →
      ∀ e : Sym2 (Fin 2 → ℤ), z2ToFin2 a ∈ e → e ∉ L.foldr symmDiff ∅)
    {x y : ℤ} (hQ : (x, y + 1) ∉ Q) (h01 : (x, y + 1) ≠ (0, 1)) :
    sqParity L (x, y) = sqParity L (x, y + 1) := by
  refine (sqParity_eq_of_edge_notMem L hL (by intro h; simp only [Prod.mk.injEq] at h; omega)
    (e := s(z2ToFin2 (x, y + 1), z2ToFin2 (x + 1, y + 1))) (fun q ↦ ?_)
    (hedge hQ h01 _ (Sym2.mem_mk_left _ _))).symm
  rw [mem_sqEdges_shared_horiz, show (y + 1 - 1 : ℤ) = y by omega]

private lemma sqParity_eq_of_adj_compl
    {Q : Finset (ℤ × ℤ)} {L : List (Finset (Sym2 (Fin 2 → ℤ)))}
    (hL : ∀ S ∈ L, ∃ q : ℤ × ℤ, S = sqEdges q)
    (hedge : ∀ {a : ℤ × ℤ}, a ∉ Q → a ≠ (0, 1) →
      ∀ e : Sym2 (Fin 2 → ℤ), z2ToFin2 a ∈ e → e ∉ L.foldr symmDiff ∅)
    {a b : ℤ × ℤ} (haQ : a ∉ Q) (ha01 : a ≠ (0, 1)) (hbQ : b ∉ Q) (hb01 : b ≠ (0, 1))
    (hab : gridGraphZ2.Adj a b) : sqParity L a = sqParity L b := by
  rw [gridGraphZ2_adj_iff] at hab
  rcases hab with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩
  · have ha : a = (b.1, b.2 + 1) := Prod.ext hx hy
    exact ha ▸ (sqParity_eq_add_one_snd hL hedge (ha ▸ haQ) (ha ▸ ha01)).symm
  · have hb : b = (a.1, a.2 + 1) := Prod.ext hx.symm (by omega)
    exact hb ▸ sqParity_eq_add_one_snd hL hedge (hb ▸ hbQ) (hb ▸ hb01)
  · have ha : a = (b.1 + 1, b.2) := Prod.ext hx hy
    exact ha ▸ (sqParity_eq_add_one_fst hL hedge (ha ▸ haQ) (ha ▸ ha01)).symm
  · have hb : b = (a.1 + 1, a.2) := Prod.ext (by omega) hy.symm
    exact hb ▸ sqParity_eq_add_one_fst hL hedge (hb ▸ hbQ) (hb ▸ hb01)

private lemma sqParity_eq_of_walk_compl
    {Q : Finset (ℤ × ℤ)} {L : List (Finset (Sym2 (Fin 2 → ℤ)))}
    (hL : ∀ S ∈ L, ∃ q : ℤ × ℤ, S = sqEdges q)
    (hedge : ∀ {a : ℤ × ℤ}, a ∉ Q → a ≠ (0, 1) →
      ∀ e : Sym2 (Fin 2 → ℤ), z2ToFin2 a ∈ e → e ∉ L.foldr symmDiff ∅)
    (h01 : (0, 1) ∉ Q) {u v : (Qᶜ : Set (ℤ × ℤ))}
    (t : (gridGraphZ2.induce (Qᶜ : Set (ℤ × ℤ))).Walk u v)
    (ht : (⟨(0, 1), h01⟩ : (Qᶜ : Set (ℤ × ℤ))) ∉ t.support) :
    sqParity L u.val = sqParity L v.val := by
  induction t with
  | nil => rfl
  | @cons a b _ hab p ih =>
    have ha01 : a.val ≠ (0, 1) := fun h ↦ ht (by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]; exact Or.inl (Subtype.ext h.symm))
    have hb01 : b.val ≠ (0, 1) := fun h ↦ ht (by
      rw [SimpleGraph.Walk.support_cons, List.mem_cons]
      have hbeq : b = ⟨(0, 1), h01⟩ := Subtype.ext h
      exact Or.inr (hbeq ▸ p.start_mem_support))
    exact (sqParity_eq_of_adj_compl hL hedge a.property ha01 b.property hb01
      (SimpleGraph.comap_adj.mp hab)).trans (ih fun hm ↦ ht (List.mem_cons_of_mem a hm))

private lemma exists_intLattice_walk_of_polyomino {Q : Finset (ℤ × ℤ)}
    (hQ : IsPolyomino Q) {a b : ℤ × ℤ} (ha : a ∈ Q) (hb : b ∈ Q) :
    ∃ p : (SimpleGraph.intLatticeGraph 2).Walk (z2ToFin2 a) (z2ToFin2 b),
      ∀ e ∈ p.edges, ∀ v ∈ e, ∃ u ∈ Q, v = z2ToFin2 u := by
  obtain ⟨pP⟩ := hQ.connected ⟨a, ha⟩ ⟨b, hb⟩
  let toGrid : polyominoGraph Q →g gridGraphZ2 := ⟨Subtype.val, fun h ↦ polyominoGraph_adj.mp h⟩
  let pLat := (pP.map toGrid).map gridGraphZ2IsoIntLattice.toHom
  refine ⟨pLat.copy rfl rfl, fun e he v hv ↦ ?_⟩
  have hv_supp : v ∈ pLat.support := by
    rw [← SimpleGraph.Walk.support_copy pLat rfl rfl]
    exact SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨e, he, hv⟩)
  dsimp only [pLat] at hv_supp
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hv_supp
  obtain ⟨w, hw, rfl⟩ := hv_supp
  rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
  obtain ⟨⟨u, hu⟩, _, rfl⟩ := hw
  exact ⟨u, hu, rfl⟩

private lemma exists_cycle_sqEdges_origin {Q : Finset (ℤ × ℤ)} (hQ : IsPolyomino Q)
    (hQ00 : (0, 0) ∈ Q) (hQ11 : (1, 1) ∈ Q) (hQ01 : (0, 1) ∉ Q) :
    ∃ L : List (Finset (Sym2 (Fin 2 → ℤ))),
      (∀ S ∈ L, ∃ q : ℤ × ℤ, S = sqEdges q) ∧
      s(z2ToFin2 (0, 1), z2ToFin2 (1, 1)) ∈ L.foldr symmDiff ∅ ∧
      s(z2ToFin2 (0, 1), z2ToFin2 (0, 2)) ∉ L.foldr symmDiff ∅ ∧
      ∀ {a : ℤ × ℤ}, a ∉ Q → a ≠ (0, 1) →
        ∀ e : Sym2 (Fin 2 → ℤ), z2ToFin2 a ∈ e → e ∉ L.foldr symmDiff ∅ := by
  obtain ⟨pLat, hpLat_verts⟩ := exists_intLattice_walk_of_polyomino hQ hQ00 hQ11
  have hadj1 : (SimpleGraph.intLatticeGraph 2).Adj (z2ToFin2 (1, 1)) (z2ToFin2 (0, 1)) :=
    gridGraphZ2IsoIntLattice.map_rel_iff.mpr (by rw [gridGraphZ2_adj]; decide)
  have hadj2 : (SimpleGraph.intLatticeGraph 2).Adj (z2ToFin2 (0, 1)) (z2ToFin2 (0, 0)) :=
    gridGraphZ2IsoIntLattice.map_rel_iff.mpr (by rw [gridGraphZ2_adj]; decide)
  let wClose := SimpleGraph.Walk.cons hadj1 (SimpleGraph.Walk.cons hadj2 SimpleGraph.Walk.nil)
  let w := pLat.append wClose
  obtain ⟨L, hLsq, hCeq⟩ := exists_unitSquare_symmDiff_of_even_edges (walkEdgeXor w)
    (fun _ he ↦ w.edges_subset_edgeSet (walkEdgeXor_subset_edges w he))
    (fun v ↦ (even_card_filter_walkEdgeXor_iff w v).mpr Iff.rfl)
  have hL : ∀ S ∈ L, ∃ q : ℤ × ℤ, S = sqEdges q := fun S hS ↦ by
    obtain ⟨u, i, j, hij, rfl⟩ := hLsq S hS
    exact ⟨(u 0, u 1), unitSquareEdges_fin2_eq_sqEdges u i j hij⟩
  let e1 : Sym2 (Fin 2 → ℤ) := s(z2ToFin2 (0, 1), z2ToFin2 (1, 1))
  let e2 : Sym2 (Fin 2 → ℤ) := s(z2ToFin2 (0, 1), z2ToFin2 (0, 0))
  have he1_notP : e1 ∉ walkEdgeXor pLat := fun hm ↦ by
    obtain ⟨u, huQ, hu_eq⟩ := hpLat_verts e1 (walkEdgeXor_subset_edges pLat hm)
      (z2ToFin2 (0, 1)) (Sym2.mem_mk_left _ _)
    exact hQ01 ((gridGraphZ2IsoIntLattice.injective hu_eq.symm) ▸ huQ)
  have he1_ne_e2 : e1 ≠ e2 := fun h ↦ by
    simp only [e1, e2, Sym2.eq_iff, z2ToFin2_eq_iff, Prod.mk.injEq] at h; omega
  have hwC : walkEdgeXor wClose = {e1, e2} := by
    ext e
    simp only [wClose, walkEdgeXor, Finset.mem_symmDiff, Finset.mem_singleton,
      Finset.mem_insert, Finset.notMem_empty, not_false_eq_true, and_true, false_and, or_false]
    rw [Sym2.eq_swap (a := z2ToFin2 (1, 1)) (b := z2ToFin2 (0, 1))]
    change (e = e1 ∧ e ≠ e2 ∨ e = e2 ∧ e ≠ e1) ↔ e = e1 ∨ e = e2
    exact ⟨fun h ↦ h.elim (fun x ↦ Or.inl x.1) (fun x ↦ Or.inr x.1),
      fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨h1, h1 ▸ he1_ne_e2⟩)
        (fun h2 ↦ Or.inr ⟨h2, h2 ▸ he1_ne_e2.symm⟩)⟩
  have he1_C : e1 ∈ L.foldr symmDiff ∅ := by
    rw [← hCeq]; dsimp only [w]
    rw [walkEdgeXor_append, hwC, Finset.mem_symmDiff]
    exact Or.inr ⟨Finset.mem_insert_self _ _, he1_notP⟩
  have hnot_close : ∀ e ∈ L.foldr symmDiff ∅, e ∉ wClose.edges →
      ∀ v ∈ e, ∃ u ∈ Q, v = z2ToFin2 u := by
    intro e heL henc v hv
    rw [← hCeq] at heL
    have he_edges := walkEdgeXor_subset_edges w heL
    dsimp only [w] at he_edges
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at he_edges
    exact hpLat_verts e (he_edges.resolve_right henc) v hv
  refine ⟨L, hL, he1_C, fun hm ↦ ?_, fun {a} haQ ha01 e hae heL ↦ ?_⟩
  · have hnc : s(z2ToFin2 (0, 1), z2ToFin2 (0, 2)) ∉ wClose.edges := by
      simp only [wClose, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff, z2ToFin2_eq_iff, Prod.mk.injEq]
      omega
    obtain ⟨u, huQ, hu_eq⟩ := hnot_close _ hm hnc (z2ToFin2 (0, 1)) (Sym2.mem_mk_left _ _)
    exact hQ01 ((gridGraphZ2IsoIntLattice.injective hu_eq.symm) ▸ huQ)
  · have hnc : e ∉ wClose.edges := fun hm ↦ by
      simp only [wClose, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
        List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;> rw [Sym2.mem_iff] at hae <;>
        rcases hae with h | h <;> have hEq := gridGraphZ2IsoIntLattice.injective h <;>
        simp only [Prod.ext_iff] at hEq
      · exact haQ (by rw [show a = (1, 1) from Prod.ext hEq.1 hEq.2]; exact hQ11)
      · exact ha01 (Prod.ext hEq.1 hEq.2)
      · exact ha01 (Prod.ext hEq.1 hEq.2)
      · exact haQ (by rw [show a = (0, 0) from Prod.ext hEq.1 hEq.2]; exact hQ00)
    obtain ⟨u, huQ, hu_eq⟩ := hnot_close e heL hnc (z2ToFin2 a) hae
    exact haQ ((gridGraphZ2IsoIntLattice.injective hu_eq.symm) ▸ huQ)

private lemma no_diag_pinch_origin {Q : Finset (ℤ × ℤ)} (hQ : IsSimplyConnectedPolyomino Q)
    (hQ00 : (0, 0) ∈ Q) (hQ11 : (1, 1) ∈ Q) (hQ10 : (1, 0) ∉ Q) (hQ01 : (0, 1) ∉ Q) : False := by
  obtain ⟨L, hL, he1_L, he02_notL, hedge_notL⟩ :=
    exists_cycle_sqEdges_origin hQ.isPolyomino hQ00 hQ11 hQ01
  have h10_00 : sqParity L (1, 0) = sqParity L (0, 0) :=
    (sqParity_eq_add_one_fst (x := 0) (y := 0) hL hedge_notL hQ10 (by decide)).symm
  have h01_00 : sqParity L (0, 1) ≠ sqParity L (0, 0) := by
    refine sqParity_ne_of_edge_mem L hL (q₁ := (0, 1)) (q₂ := (0, 0)) (by decide)
      (e := s(z2ToFin2 (0, 1), z2ToFin2 (1, 1))) (fun q ↦ ?_) he1_L
    rw [show s(z2ToFin2 (0, 1), z2ToFin2 (1, 1)) = s(z2ToFin2 (0, 1), z2ToFin2 (0 + 1, 1)) from rfl,
      mem_sqEdges_shared_horiz]
    norm_num
  obtain ⟨qWalk⟩ := hQ.preconnected_compl ⟨(0, 1), hQ01⟩ ⟨(1, 0), hQ10⟩
  let qPath := qWalk.toPath
  have hne0110 : (⟨(0, 1), hQ01⟩ : (Qᶜ : Set (ℤ × ℤ))) ≠ ⟨(1, 0), hQ10⟩ := by
    intro h; have h' := congrArg Subtype.val h; simp only [Prod.mk.injEq] at h'; omega
  obtain ⟨z, hadj_z, tail, htail_eq⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hne0110 qPath.val
  have h01_not_tail : (⟨(0, 1), hQ01⟩ : (Qᶜ : Set (ℤ × ℤ))) ∉ tail.support := by
    have hnodup := qPath.property.support_nodup
    rw [htail_eq, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
    exact hnodup.1
  have hz_eq_10 : sqParity L z.val = sqParity L (1, 0) :=
    sqParity_eq_of_walk_compl hL hedge_notL hQ01 (u := z) (v := ⟨(1, 0), hQ10⟩) tail h01_not_tail
  rw [SimpleGraph.comap_adj, Function.Embedding.coe_subtype, ← mem_gridNeighbors,
    mem_gridNeighbors_iff] at hadj_z
  dsimp only at hadj_z; norm_num at hadj_z
  rcases hadj_z with hz | hz | hz | hz
  · exact False.elim (z.property (hz ▸ hQ11))
  · have h01_m11 : sqParity L (0, 1) = sqParity L (-1, 1) := by
      refine sqParity_eq_of_edge_notMem L hL (q₁ := (0, 1)) (q₂ := (-1, 1)) (by decide)
        (e := s(z2ToFin2 (0, 1), z2ToFin2 (0, 2))) (fun q ↦ ?_) he02_notL
      rw [show s(z2ToFin2 (0, 1), z2ToFin2 (0, 2)) =
        s(z2ToFin2 (0, 1), z2ToFin2 (0, 1 + 1)) from rfl, mem_sqEdges_shared_vert]
      norm_num
    exact h01_00 (h01_m11.trans ((hz ▸ hz_eq_10).trans h10_00))
  · have h02_01 : sqParity L (0, 2) = sqParity L (0, 1) :=
      (sqParity_eq_add_one_snd (x := 0) (y := 1) hL hedge_notL (hz ▸ z.property) (by decide)).symm
    exact h01_00 (h02_01.symm.trans ((hz ▸ hz_eq_10).trans h10_00))
  · exact False.elim (z.property (hz ▸ hQ00))

/-- **No-Diagonal-Pinch Lemma (NE–SW Diagonal)**: in a simply connected polyomino $P$, if
$(x, y) \in P$ and $(x + 1, y + 1) \in P$, then $(x + 1, y) \in P$ or $(x, y + 1) \in P$. -/
theorem IsSimplyConnectedPolyomino.mem_or_mem_of_mem_diag_add_one
    {P : Finset (ℤ × ℤ)} (hP : IsSimplyConnectedPolyomino P) {x y : ℤ}
    (h00 : (x, y) ∈ P) (h11 : (x + 1, y + 1) ∈ P) :
    (x + 1, y) ∈ P ∨ (x, y + 1) ∈ P := by
  by_contra hnone; rw [not_or] at hnone
  let iso := gridTranslateIso (-x, -y)
  let Q := P.map iso.toEquiv.toEmbedding
  have hQ00 : (0, 0) ∈ Q := (mem_map_iso_iff iso).mpr (by simpa [iso] using h00)
  have hQ11 : (1, 1) ∈ Q := (mem_map_iso_iff iso).mpr (by
    rwa [show iso.symm (1, 1) = (x + 1, y + 1) from
      Prod.ext (by dsimp [iso]; omega) (by dsimp [iso]; omega)])
  have hQ10 : (1, 0) ∉ Q := fun hm ↦ hnone.1 (by
    rw [mem_map_iso_iff] at hm
    rwa [show iso.symm (1, 0) = (x + 1, y) from
      Prod.ext (by dsimp [iso]; omega) (by dsimp [iso]; omega)] at hm)
  have hQ01 : (0, 1) ∉ Q := fun hm ↦ hnone.2 (by
    rw [mem_map_iso_iff] at hm
    rwa [show iso.symm (0, 1) = (x, y + 1) from
      Prod.ext (by dsimp [iso]; omega) (by dsimp [iso]; omega)] at hm)
  exact no_diag_pinch_origin ((isSimplyConnectedPolyomino_map_iff iso P).mpr hP)
    hQ00 hQ11 hQ10 hQ01

/-- **No-Diagonal-Pinch Lemma (NW–SE Diagonal)**: in a simply connected polyomino $P$, if
$(x + 1, y) \in P$ and $(x, y + 1) \in P$, then $(x, y) \in P$ or $(x + 1, y + 1) \in P$. -/
theorem IsSimplyConnectedPolyomino.mem_or_mem_of_mem_diag_sub_one
    {P : Finset (ℤ × ℤ)} (hP : IsSimplyConnectedPolyomino P) {x y : ℤ}
    (h10 : (x + 1, y) ∈ P) (h01 : (x, y + 1) ∈ P) :
    (x, y) ∈ P ∨ (x + 1, y + 1) ∈ P := by
  let Q := P.map gridReflectXIso.toEquiv.toEmbedding
  have hQ : IsSimplyConnectedPolyomino Q :=
    (isSimplyConnectedPolyomino_map_iff gridReflectXIso P).mpr hP
  have hQ00 : (-(x + 1), y) ∈ Q :=
    (mem_map_iso_iff gridReflectXIso).mpr (by simpa using h10)
  have hQ11 : (-(x + 1) + 1, y + 1) ∈ Q := (mem_map_iso_iff gridReflectXIso).mpr (by
    simpa [show -(-(x + 1) + 1) = x by omega] using h01)
  rcases hQ.mem_or_mem_of_mem_diag_add_one hQ00 hQ11 with hA | hB
  · left; rw [mem_map_iso_iff] at hA
    simpa [show -(-(x + 1) + 1) = x by omega] using hA
  · right; rw [mem_map_iso_iff] at hB
    simpa [show -(-(x + 1)) = x + 1 by omega] using hB

end NoDiagonalPinch

section HorizontalRuns

/-- A maximal contiguous horizontal run $[l, r) \times \{y\} \subseteq P$: $l < r$,
$(x, y) \in P$ for all $l \le x < r$, and $(l - 1, y), (r, y) \notin P$. -/
def IsHorizRun (P : Finset (ℤ × ℤ)) (y l r : ℤ) : Prop :=
  l < r ∧ (∀ x, l ≤ x ∧ x < r → (x, y) ∈ P) ∧ (l - 1, y) ∉ P ∧ (r, y) ∉ P

/-- Definitional unfolding of `Combinatorics.Grid.IsHorizRun`. -/
lemma isHorizRun_def (P : Finset (ℤ × ℤ)) (y l r : ℤ) :
    IsHorizRun P y l r =
      (l < r ∧ (∀ x, l ≤ x ∧ x < r → (x, y) ∈ P) ∧ (l - 1, y) ∉ P ∧ (r, y) ∉ P) := rfl

/-- Logical characterization of `Combinatorics.Grid.IsHorizRun`. -/
@[simp, grind =] lemma isHorizRun_iff {P : Finset (ℤ × ℤ)} {y l r : ℤ} :
    IsHorizRun P y l r ↔
      l < r ∧ (∀ x, l ≤ x ∧ x < r → (x, y) ∈ P) ∧ (l - 1, y) ∉ P ∧ (r, y) ∉ P := Iff.rfl

/-- Decidability of `Combinatorics.Grid.IsHorizRun`. -/
instance instDecidableIsHorizRun (P : Finset (ℤ × ℤ)) (y l r : ℤ) :
    Decidable (IsHorizRun P y l r) :=
  decidable_of_iff
    (l < r ∧ (∀ x ∈ Finset.Ico l r, (x, y) ∈ P) ∧ (l - 1, y) ∉ P ∧ (r, y) ∉ P)
    (by simp [isHorizRun_iff, Finset.mem_Ico])

/-- The finite subtype of maximal horizontal runs `(y, l, r)` in $P$. -/
def HorizRun (P : Finset (ℤ × ℤ)) : Type :=
  { I : ℤ × ℤ × ℤ // IsHorizRun P I.1 I.2.1 I.2.2 }

instance instDecidableEqHorizRun (P : Finset (ℤ × ℤ)) : DecidableEq (HorizRun P) :=
  Subtype.instDecidableEq

instance instFintypeHorizRun (P : Finset (ℤ × ℤ)) : Fintype (HorizRun P) :=
  show Fintype { I : ℤ × ℤ × ℤ // IsHorizRun P I.1 I.2.1 I.2.2 } from
  Fintype.subtype
    ((projY P ×ˢ (projX P ×ˢ (projX P).image (· + 1))).filter
      fun I ↦ IsHorizRun P I.1 I.2.1 I.2.2)
    fun I ↦ by
      rcases I with ⟨y, l, r⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, mem_projY, mem_projX,
        and_iff_right_iff_imp]
      rintro ⟨hlr, hmem, _, _⟩
      exact ⟨⟨l, hmem l ⟨le_rfl, hlr⟩⟩, ⟨y, hmem l ⟨le_rfl, hlr⟩⟩, r - 1,
        ⟨y, hmem (r - 1) ⟨by omega, by omega⟩⟩, by omega⟩

/-- The horizontal run adjacency graph on `Combinatorics.Grid.HorizRun` $P$, where runs $(y, l, r)$
and $(y', l', r')$ are adjacent iff $|y - y'| = 1$ and $[l, r) \cap [l', r') \ne \emptyset$. -/
def horizRunGraph (P : Finset (ℤ × ℤ)) : SimpleGraph (HorizRun P) where
  Adj I J :=
    (I.val.1 + 1 = J.val.1 ∨ J.val.1 + 1 = I.val.1) ∧
        max I.val.2.1 J.val.2.1 < min I.val.2.2 J.val.2.2
  symm := ⟨fun _ _ ⟨hy, hx⟩ ↦ ⟨hy.symm, by simpa only [max_comm, min_comm] using hx⟩⟩
  loopless := ⟨fun _ ⟨hy, _⟩ ↦ by omega⟩

/-- Definitional unfolding of `Combinatorics.Grid.horizRunGraph`. -/
lemma horizRunGraph_def (P : Finset (ℤ × ℤ)) :
    horizRunGraph P =
      { Adj := fun I J ↦
          (I.val.1 + 1 = J.val.1 ∨ J.val.1 + 1 = I.val.1) ∧
              max I.val.2.1 J.val.2.1 < min I.val.2.2 J.val.2.2
        symm := ⟨fun _ _ ⟨hy, hx⟩ ↦ ⟨hy.symm, by simpa only [max_comm, min_comm] using hx⟩⟩
        loopless := ⟨fun _ ⟨hy, _⟩ ↦ by omega⟩ } := rfl

/-- Adjacency characterization for `Combinatorics.Grid.horizRunGraph`. -/
@[simp, grind =] lemma horizRunGraph_adj {P : Finset (ℤ × ℤ)} {I J : HorizRun P} :
    (horizRunGraph P).Adj I J ↔
      (I.val.1 + 1 = J.val.1 ∨ J.val.1 + 1 = I.val.1) ∧
          max I.val.2.1 J.val.2.1 < min I.val.2.2 J.val.2.2 :=
  Iff.rfl

instance instDecidableRelHorizRunGraphAdj (P : Finset (ℤ × ℤ)) :
    DecidableRel (horizRunGraph P).Adj :=
  fun I J ↦ inferInstanceAs (Decidable ((I.val.1 + 1 = J.val.1 ∨ J.val.1 + 1 = I.val.1) ∧
    max I.val.2.1 J.val.2.1 < min I.val.2.2 J.val.2.2))

/-- Two maximal horizontal runs in `Combinatorics.Grid.HorizRun` $P$ on the same row $y$ with
overlapping intervals must coincide. -/
lemma horizRun_eq_of_overlap {P : Finset (ℤ × ℤ)} {I J : HorizRun P}
    (hy : I.val.1 = J.val.1) (hx : max I.val.2.1 J.val.2.1 < min I.val.2.2 J.val.2.2) : I = J := by
  rcases I with ⟨⟨y, l₁, r₁⟩, hI⟩; rcases J with ⟨⟨y', l₂, r₂⟩, hJ⟩
  dsimp only at hy hx hI hJ
  rcases hI with ⟨_, hm₁, hl₁, hr₁⟩; rcases hJ with ⟨_, hm₂, hl₂, hr₂⟩
  subst hy
  have hl : l₁ = l₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with _ | _
    · exact hl₂ (hm₁ (l₂ - 1) ⟨by omega, by omega⟩)
    · exact hl₁ (hm₂ (l₁ - 1) ⟨by omega, by omega⟩)
  have hr : r₁ = r₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with _ | _
    · exact hr₁ (hm₂ r₁ ⟨by omega, by omega⟩)
    · exact hr₂ (hm₁ r₂ ⟨by omega, by omega⟩)
  subst hl; subst hr; rfl

/-- Given a predicate $p : \mathbb{Z} \to \mathrm{Prop}$ holding at $k_0 \in [\mathrm{lo},
\mathrm{hi}]$ and failing at $\mathrm{lo} - 1$ and $\mathrm{hi} + 1$, there exists a maximal
contiguous interval $[a, b)$ containing $k_0$ on which $p$ holds. -/
lemma exists_max_int_interval (p : ℤ → Prop) (lo hi k₀ : ℤ)
    (hlo : lo ≤ k₀) (hhi : k₀ ≤ hi) (hk₀ : p k₀) (hblo : ¬ p (lo - 1)) (hbhi : ¬ p (hi + 1)) :
    ∃ a b : ℤ, a ≤ k₀ ∧ k₀ < b ∧ (∀ t, a ≤ t ∧ t < b → p t) ∧ ¬ p (a - 1) ∧ ¬ p b := by
  classical
  let L := (Finset.Icc lo k₀).filter fun a ↦ ∀ t ∈ Finset.Icc a k₀, p t
  let R := (Finset.Icc k₀ hi).filter fun b ↦ ∀ t ∈ Finset.Icc k₀ b, p t
  have hLk : k₀ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo, le_rfl⟩,
    fun t ht ↦ by obtain ⟨_, _⟩ := Finset.mem_Icc.mp ht; rw [show t = k₀ by omega]; exact hk₀⟩
  have hRk : k₀ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hhi⟩,
    fun t ht ↦ by obtain ⟨_, _⟩ := Finset.mem_Icc.mp ht; rw [show t = k₀ by omega]; exact hk₀⟩
  let a := L.min' ⟨k₀, hLk⟩; let b := R.max' ⟨k₀, hRk⟩ + 1
  obtain ⟨haIcc, haP⟩ := Finset.mem_filter.mp (Finset.min'_mem L ⟨k₀, hLk⟩)
  obtain ⟨hbIcc, hbP⟩ := Finset.mem_filter.mp (Finset.max'_mem R ⟨k₀, hRk⟩)
  obtain ⟨_, hak⟩ := Finset.mem_Icc.mp haIcc
  obtain ⟨_, _⟩ := Finset.mem_Icc.mp hbIcc
  refine ⟨a, b, hak, by omega, fun t ⟨ht1, ht2⟩ ↦ ?_, fun ha1 ↦ ?_, fun hb1 ↦ ?_⟩
  · by_cases htk : t ≤ k₀
    · exact haP t (Finset.mem_Icc.mpr ⟨ht1, htk⟩)
    · exact hbP t (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  · have hmemL : a - 1 ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨by by_contra hlt; rw [show a - 1 = lo - 1 by omega] at ha1; exact hblo ha1, by omega⟩,
      fun t ht ↦ by
        obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
        rcases eq_or_lt_of_le ht1 with rfl | _
        · exact ha1
        · exact haP t (Finset.mem_Icc.mpr ⟨by omega, ht2⟩)⟩
    have := Finset.min'_le L (a - 1) hmemL; omega
  · have hmemR : b ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨by omega, by by_contra hlt; rw [show b = hi + 1 by omega] at hb1; exact hbhi hb1⟩,
      fun t ht ↦ by
        obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
        rcases eq_or_lt_of_le ht2 with rfl | _
        · exact hb1
        · exact hbP t (Finset.mem_Icc.mpr ⟨ht1, by omega⟩)⟩
    have := Finset.le_max' R b hmemR; omega

/-- Every cell $p \in P$ lies in a unique maximal horizontal run
`Combinatorics.Grid.IsHorizRun` $P\;p.2\;l\;r$. -/
lemma exists_horizRun_of_cell (P : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (hp : p ∈ P) :
    ∃ l r : ℤ, l ≤ p.1 ∧ p.1 < r ∧ IsHorizRun P p.2 l r := by
  let xmin := (projX P).min' ⟨p.1, mem_projX.mpr ⟨p.2, hp⟩⟩
  let xmax := (projX P).max' ⟨p.1, mem_projX.mpr ⟨p.2, hp⟩⟩
  obtain ⟨l, r, hl, hr, hm, hbl, hbr⟩ := exists_max_int_interval (fun t ↦ (t, p.2) ∈ P)
    xmin xmax p.1
    (Finset.min'_le _ _ (mem_projX.mpr ⟨p.2, hp⟩))
    (Finset.le_max' _ _ (mem_projX.mpr ⟨p.2, hp⟩)) hp
    (fun hm ↦ by have h := Finset.min'_le _ _ (mem_projX.mpr ⟨p.2, hm⟩); omega)
    (fun hm ↦ by have h := Finset.le_max' _ _ (mem_projX.mpr ⟨p.2, hm⟩); omega)
  exact ⟨l, r, hl, hr, by omega, hm, hbl, hbr⟩

private noncomputable def horizRunOfCell (P : Finset (ℤ × ℤ)) (p : ℤ × ℤ) (hp : p ∈ P) :
    HorizRun P :=
  let hex := exists_horizRun_of_cell P p hp
  ⟨(p.2, hex.choose, hex.choose_spec.choose), hex.choose_spec.choose_spec.2.2⟩

private lemma horizRunOfCell_spec {P : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ P) :
    (horizRunOfCell P p hp).val.1 = p.2 ∧
      (horizRunOfCell P p hp).val.2.1 ≤ p.1 ∧ p.1 < (horizRunOfCell P p hp).val.2.2 := by
  classical
  have h := (exists_horizRun_of_cell P p hp).choose_spec.choose_spec
  exact ⟨rfl, h.1, h.2.1⟩

private lemma horizRunOfCell_congr {P : Finset (ℤ × ℤ)} {p q : ℤ × ℤ} (hp : p ∈ P) (hq : q ∈ P)
    (hpq : p = q) : horizRunOfCell P p hp = horizRunOfCell P q hq := by
  subst hpq; rfl

private lemma horizRunOfCell_unique {P : Finset (ℤ × ℤ)} {I : HorizRun P} {x : ℤ}
    (hx : I.val.2.1 ≤ x ∧ x < I.val.2.2) :
    horizRunOfCell P (x, I.val.1) (I.property.2.1 x hx) = I := by
  have hs := horizRunOfCell_spec (I.property.2.1 x hx)
  exact horizRun_eq_of_overlap hs.1 (by dsimp only at hs ⊢; omega)

private lemma horizRunGraph_reachable_of_walk {P : Finset (ℤ × ℤ)} {u v : P}
    (w : (polyominoGraph P).Walk u v) :
    (horizRunGraph P).Reachable (horizRunOfCell P u.val u.property)
        (horizRunOfCell P v.val v.property) := by
  induction w with
  | nil => rfl
  | @cons a b _ hab _ ih =>
    refine SimpleGraph.Reachable.trans ?_ ih
    have hadj : gridGraphZ2.Adj a.val b.val := polyominoGraph_adj.mp hab
    rw [gridGraphZ2_adj_iff] at hadj
    have ha := horizRunOfCell_spec a.property; have hb := horizRunOfCell_spec b.property
    rcases hadj with ⟨hx, hy | hy⟩ | ⟨hy, hx⟩
    · exact SimpleGraph.Adj.reachable (horizRunGraph_adj.mpr ⟨Or.inr (by omega), by omega⟩)
    · exact SimpleGraph.Adj.reachable (horizRunGraph_adj.mpr ⟨Or.inl (by omega), by omega⟩)
    · have hb_in : (horizRunOfCell P a.val a.property).val.2.1 ≤ b.val.1 ∧
          b.val.1 < (horizRunOfCell P a.val a.property).val.2.2 := by
        by_contra hnot
        rcases lt_or_ge b.val.1 (horizRunOfCell P a.val a.property).val.2.1 with hlt | hge
        · have heq : b.val.1 = (horizRunOfCell P a.val a.property).val.2.1 - 1 := by omega
          exact (horizRunOfCell P a.val a.property).property.2.2.1
            (by rw [← heq, ha.1, hy]; exact b.property)
        · have heq : b.val.1 = (horizRunOfCell P a.val a.property).val.2.2 := by omega
          exact (horizRunOfCell P a.val a.property).property.2.2.2
            (by rw [← heq, ha.1, hy]; exact b.property)
      have hb_eq : horizRunOfCell P b.val b.property = horizRunOfCell P a.val a.property := by
        rw [horizRunOfCell_congr b.property
            ((horizRunOfCell P a.val a.property).property.2.1 b.val.1 hb_in)
          (Prod.ext rfl (hy.symm.trans ha.1.symm)), horizRunOfCell_unique hb_in]
      rw [hb_eq]

/-- For any connected polyomino $P$, the horizontal run graph `Combinatorics.Grid.horizRunGraph` $P$
is connected. -/
theorem IsPolyomino.connected_horizRunGraph {P : Finset (ℤ × ℤ)} (hP : IsPolyomino P) :
    (horizRunGraph P).Connected := by
  obtain ⟨p₀, hp₀⟩ := hP.nonempty
  refine @SimpleGraph.Connected.mk _ _ (fun I J ↦ ?_) ⟨horizRunOfCell P p₀ hp₀⟩
  have hI : (I.val.2.1, I.val.1) ∈ P := I.property.2.1 I.val.2.1 ⟨le_rfl, I.property.1⟩
  have hJ : (J.val.2.1, J.val.1) ∈ P := J.property.2.1 J.val.2.1 ⟨le_rfl, J.property.1⟩
  obtain ⟨w⟩ := hP.connected ⟨(I.val.2.1, I.val.1), hI⟩ ⟨(J.val.2.1, J.val.1), hJ⟩
  have hr := horizRunGraph_reachable_of_walk w
  rwa [horizRunOfCell_unique ⟨le_rfl, I.property.1⟩, horizRunOfCell_unique ⟨le_rfl, J.property.1⟩]
      at hr

private def clampBox (M N : ℕ) (q : ℤ × ℤ) : Fin (M + 1) × Fin (N + 1) :=
  (⟨Int.toNat (max 0 (min (M : ℤ) q.1)), by omega⟩,
   ⟨Int.toNat (max 0 (min (N : ℤ) q.2)), by omega⟩)

private lemma clampBox_val_eq {M N : ℕ} {q : ℤ × ℤ} (hq1 : 0 ≤ q.1) (hq2 : q.1 ≤ M)
    (hq3 : 0 ≤ q.2) (hq4 : q.2 ≤ N) :
    ((clampBox M N q).1.val : ℤ) = q.1 ∧ ((clampBox M N q).2.val : ℤ) = q.2 := by
  dsimp only [clampBox]; omega

private lemma clampBox_fin_eq {M N : ℕ} (p : Fin (M + 1) × Fin (N + 1)) :
    clampBox M N ((p.1.val : ℤ), (p.2.val : ℤ)) = p := by
  have h := clampBox_val_eq (M := M) (N := N) (q := ((p.1.val : ℤ), (p.2.val : ℤ)))
    (by omega) (by have := p.1.isLt; omega) (by omega) (by have := p.2.isLt; omega)
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma reflTransGen_clamp_compl {M N : ℕ} {P : Finset (ℤ × ℤ)}
    (hInt : ∀ p ∈ P, 1 ≤ p.1 ∧ p.1 < (M : ℤ) ∧ 1 ≤ p.2 ∧ p.2 < (N : ℤ))
    {A : Finset (Fin (M + 1) × Fin (N + 1))}
    (hA : ∀ p, p ∈ A ↔ ((p.1.val : ℤ), (p.2.val : ℤ)) ∈ P)
    {u v : (Pᶜ : Set (ℤ × ℤ))}
    (w : (gridGraphZ2.induce (Pᶜ : Set (ℤ × ℤ))).Walk u v) :
    Relation.ReflTransGen (fun x y ↦ x ∉ A ∧ y ∉ A ∧ IsGridAdj4 x y)
      (clampBox M N u.val) (clampBox M N v.val) := by
  have hclamp_notA : ∀ q ∉ P, clampBox M N q ∉ A := fun q hq hm ↦ by
    have hqP := (hA (clampBox M N q)).mp hm
    obtain ⟨hx1, hx2, hy1, hy2⟩ := hInt _ hqP
    dsimp only [clampBox] at hx1 hx2 hy1 hy2 hqP
    have hqx : (Int.toNat (max 0 (min (M : ℤ) q.1)) : ℤ) = q.1 := by omega
    have hqy : (Int.toNat (max 0 (min (N : ℤ) q.2)) : ℤ) = q.2 := by omega
    rw [hqx, hqy] at hqP
    exact hq hqP
  induction w with
  | nil => exact Relation.ReflTransGen.refl
  | @cons a b _ hab _ ih =>
    have hadj : gridGraphZ2.Adj a.val b.val := SimpleGraph.comap_adj.mp hab
    rw [gridGraphZ2_adj_iff] at hadj
    by_cases heq : clampBox M N a.val = clampBox M N b.val
    · rwa [heq]
    · have h4 : IsGridAdj4 (clampBox M N a.val) (clampBox M N b.val) := by
        rw [isGridAdj4_iff]
        rcases hadj with ⟨hx, _⟩ | ⟨hy, _⟩
        · right; refine ⟨Fin.ext (by dsimp only [clampBox]; rw [hx]), ?_⟩
          have hne : (clampBox M N a.val).2.val ≠ (clampBox M N b.val).2.val := fun h ↦
            heq (Prod.ext (Fin.ext (by dsimp only [clampBox]; rw [hx])) (Fin.ext h))
          dsimp only [clampBox] at hne ⊢; omega
        · left; refine ⟨Fin.ext (by dsimp only [clampBox]; rw [hy]), ?_⟩
          have hne : (clampBox M N a.val).1.val ≠ (clampBox M N b.val).1.val := fun h ↦
            heq (Prod.ext (Fin.ext h) (Fin.ext (by dsimp only [clampBox]; rw [hy])))
          dsimp only [clampBox] at hne ⊢; omega
      exact Relation.ReflTransGen.head ⟨hclamp_notA a.val a.property, hclamp_notA b.val
          b.property, h4⟩ ih

private lemma isTree_horizRunGraph_of_interior {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    {P : Finset (ℤ × ℤ)} (hP : IsSimplyConnectedPolyomino P)
    (hInt : ∀ p ∈ P, 1 ≤ p.1 ∧ p.1 < (M : ℤ) ∧ 1 ≤ p.2 ∧ p.2 < (N : ℤ)) :
    (horizRunGraph P).IsTree := by
  classical
  let A : Finset (Fin (M + 1) × Fin (N + 1)) :=
    Finset.univ.filter fun p ↦ ((p.1.val : ℤ), (p.2.val : ℤ)) ∈ P
  have hA : ∀ p, p ∈ A ↔ ((p.1.val : ℤ), (p.2.val : ℤ)) ∈ P := fun p ↦ by simp [A]
  obtain ⟨q₀, hq₀P⟩ := hP.isPolyomino.nonempty
  have hq₀i := hInt q₀ hq₀P
  let p₀ : Fin (M + 1) × Fin (N + 1) := clampBox M N q₀
  have hq₀v := clampBox_val_eq (M := M) (N := N) (q := q₀)
    (by omega) (by omega) (by omega) (by omega)
  have hp₀ : p₀ ∈ A := (hA p₀).mpr (by
    have hq₀eq : ((p₀.1.val : ℤ), (p₀.2.val : ℤ)) = q₀ := Prod.ext hq₀v.1 hq₀v.2
    rwa [hq₀eq])
  have hBorder : ∀ p ∈ A, 0 < p.1.val ∧ p.1.val < M ∧ 0 < p.2.val ∧ p.2.val < N := fun p hp ↦ by
    have := hInt _ ((hA p).mp hp); omega
  have hConn : ∀ p ∈ A, Relation.ReflTransGen (fun u v ↦ u ∈ A ∧ v ∈ A ∧ IsGridAdj4 u v) p₀ p :=
    fun p hp ↦ by
      obtain ⟨w⟩ := hP.isPolyomino.connected
        ⟨((p₀.1.val : ℤ), (p₀.2.val : ℤ)), (hA p₀).mp hp₀⟩
        ⟨((p.1.val : ℤ), (p.2.val : ℤ)), (hA p).mp hp⟩
      have hwalk : ∀ {a b : P} (wk : (polyominoGraph P).Walk a b),
          Relation.ReflTransGen (fun u v ↦ u ∈ A ∧ v ∈ A ∧ IsGridAdj4 u v)
            (clampBox M N a.val) (clampBox M N b.val) := by
        intro a b wk
        induction wk with
        | nil => exact Relation.ReflTransGen.refl
        | @cons x y _ hxy _ ih =>
          have hax := hInt x.val x.property; have hay := hInt y.val y.property
          have hadj : gridGraphZ2.Adj x.val y.val := polyominoGraph_adj.mp hxy
          rw [gridGraphZ2_adj_iff] at hadj
          have hxv := clampBox_val_eq (M := M) (N := N) (q := x.val)
            (by omega) (by omega) (by omega) (by omega)
          have hyv := clampBox_val_eq (M := M) (N := N) (q := y.val)
            (by omega) (by omega) (by omega) (by omega)
          have hxeq : (((clampBox M N x.val).1.val : ℤ), ((clampBox M N x.val).2.val : ℤ)) =
              x.val :=
            Prod.ext hxv.1 hxv.2
          have hyeq : (((clampBox M N y.val).1.val : ℤ), ((clampBox M N y.val).2.val : ℤ)) =
              y.val :=
            Prod.ext hyv.1 hyv.2
          refine Relation.ReflTransGen.head
            ⟨(hA (clampBox M N x.val)).mpr (by rw [hxeq]; exact x.property),
             (hA (clampBox M N y.val)).mpr (by rw [hyeq]; exact y.property),
             by rw [isGridAdj4_iff]; omega⟩ ih
      have hw' := hwalk w
      simpa only [p₀, ← clampBox_val_eq (M := M) (N := N) (q := q₀)
        (by omega) (by omega) (by omega) (by omega), clampBox_fin_eq] using hw'
  have h00_notP : (0, 0) ∉ P := fun hm ↦ by have := hInt (0, 0) hm; omega
  have hConnCompl : ∀ p ∉ A,
      Relation.ReflTransGen (fun u v ↦ u ∉ A ∧ v ∉ A ∧ IsGridAdj4 u v) (0, 0) p :=
    fun p hp ↦ by
      have hp_notP : ((p.1.val : ℤ), (p.2.val : ℤ)) ∉ P := fun hm ↦ hp ((hA p).mpr hm)
      obtain ⟨w⟩ := hP.preconnected_compl ⟨(0, 0), h00_notP⟩ ⟨((p.1.val : ℤ),
          (p.2.val : ℤ)), hp_notP⟩
      have hw := reflTransGen_clamp_compl hInt hA w
      have h0 : clampBox M N (0, 0) = ((0 : Fin (M + 1)), (0 : Fin (N + 1))) := by
        simpa only [Fin.val_zero, Nat.cast_zero] using
          clampBox_fin_eq ((0 : Fin (M + 1)), (0 : Fin (N + 1)))
      rwa [h0, clampBox_fin_eq p] at hw
  have heuler := grid_euler_characteristic hM hN hp₀ hBorder hConn hConnCompl
  have hA_split : A.card =
      (A.filter fun p ↦ ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) ∈ P).card +
      (A.filter fun p ↦ ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) ∉ P).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hH_card : (A.filter fun p ↦ ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) ∈ P).card =
      (gridHorizAdj A).card := by
    refine Finset.card_bij (fun p hp ↦ (⟨p.1.val, by
        have := hInt _ ((hA p).mp (Finset.mem_filter.mp hp).1); omega⟩, p.2))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun e he ↦ ?_)
    · obtain ⟨hpA, hp1⟩ := Finset.mem_filter.mp hp
      rw [mem_gridHorizAdj]
      refine ⟨by rwa [show ((⟨p.1.val, _⟩ : Fin M).castSucc, p.2) = p from
          Prod.ext (Fin.ext rfl) rfl],
        (hA _).mpr (by simpa only [Fin.val_succ, Int.natCast_succ] using hp1)⟩
    · exact Prod.ext (Fin.ext (congrArg (fun z : Fin M × Fin (N + 1) ↦ z.1.val) h))
        (congrArg (fun z : Fin M × Fin (N + 1) ↦ z.2) h)
    · rw [mem_gridHorizAdj] at he
      refine ⟨(e.1.castSucc, e.2), Finset.mem_filter.mpr ⟨he.1, ?_⟩,
        Prod.ext (Fin.ext rfl) rfl⟩
      simpa only [Fin.val_castSucc, Fin.val_succ, Int.natCast_succ] using (hA _).mp he.2
  have hR_card : (A.filter fun p ↦ ((p.1.val : ℤ) + 1, (p.2.val : ℤ)) ∉ P).card =
      Fintype.card (HorizRun P) := by
    refine Eq.symm (Finset.card_bij (fun I _ ↦
        (⟨Int.toNat (I.val.2.2 - 1), by
          have hlr := I.property.1; have :=
              hInt _ (I.property.2.1 (I.val.2.2 - 1) ⟨by omega, by omega⟩); omega⟩,
         ⟨Int.toNat I.val.1, by
          have hlr := I.property.1; have :=
              hInt _ (I.property.2.1 (I.val.2.2 - 1) ⟨by omega, by omega⟩); omega⟩))
      (fun I _ ↦ ?_) (fun I₁ _ I₂ _ h ↦ ?_) (fun p hp ↦ ?_))
    · have hlr := I.property.1; have hmem := I.property.2.1 (I.val.2.2 - 1) ⟨by omega, by omega⟩
      have hbi := hInt _ hmem
      refine Finset.mem_filter.mpr ⟨(hA _).mpr ?_, ?_⟩
      · rwa [show (((Int.toNat (I.val.2.2 - 1) : ℕ) : ℤ), ((Int.toNat I.val.1 : ℕ) : ℤ)) =
          (I.val.2.2 - 1, I.val.1) from Prod.ext (by omega) (by omega)]
      · rw [show (((⟨Int.toNat (I.val.2.2 - 1), _⟩ : Fin (M + 1)).val : ℤ) + 1,
            ((⟨Int.toNat I.val.1, _⟩ : Fin (N + 1)).val : ℤ)) = (I.val.2.2, I.val.1) from
          Prod.ext (by dsimp only; omega) (by dsimp only; omega)]
        exact I.property.2.2.2
    · have hlr1 := I₁.property.1; have hlr2 := I₂.property.1
      have hi1 := hInt _ (I₁.property.2.1 (I₁.val.2.2 - 1) ⟨by omega, by omega⟩)
      have hi2 := hInt _ (I₂.property.2.1 (I₂.val.2.2 - 1) ⟨by omega, by omega⟩)
      have hx : I₁.val.2.2 - 1 = I₂.val.2.2 - 1 := by
        have := congrArg (fun z : Fin (M + 1) × Fin (N + 1) ↦ (z.1.val : ℤ)) h; dsimp at this; omega
      have hy : I₁.val.1 = I₂.val.1 := by
        have := congrArg (fun z : Fin (M + 1) × Fin (N + 1) ↦ (z.2.val : ℤ)) h; dsimp at this; omega
      exact horizRun_eq_of_overlap hy (by omega)
    · obtain ⟨hpA, hpnot⟩ := Finset.mem_filter.mp hp
      have hpP := (hA p).mp hpA; have hpi := hInt _ hpP
      have hs := horizRunOfCell_spec hpP
      have hr : (horizRunOfCell P ((p.1.val : ℤ), (p.2.val : ℤ)) hpP).val.2.2 =
          (p.1.val : ℤ) + 1 := by
        by_contra hne
        exact hpnot ((horizRunOfCell P ((p.1.val : ℤ), (p.2.val : ℤ)) hpP).property.2.1
            ((p.1.val : ℤ) + 1)
          ⟨by omega, by omega⟩)
      refine ⟨horizRunOfCell P ((p.1.val : ℤ), (p.2.val : ℤ)) hpP, Finset.mem_univ _,
        Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))⟩
  have hV_split : (gridVertAdj A).card =
      ((gridVertAdj A).filter fun e ↦
        ((e.1.val : ℤ) + 1, (e.2.val : ℤ)) ∈ P ∧ ((e.1.val : ℤ) + 1, (e.2.val : ℤ) + 1) ∈ P).card +
      ((gridVertAdj A).filter fun e ↦
        ¬(((e.1.val : ℤ) + 1, (e.2.val : ℤ)) ∈ P ∧
            ((e.1.val : ℤ) + 1, (e.2.val : ℤ) + 1) ∈ P)).card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hQ_card : ((gridVertAdj A).filter fun e ↦
      ((e.1.val : ℤ) + 1, (e.2.val : ℤ)) ∈ P ∧ ((e.1.val : ℤ) + 1, (e.2.val : ℤ) + 1) ∈ P).card =
      (gridSquares A).card := by
    refine Eq.symm (Finset.card_bij (fun q _ ↦ (q.1.castSucc, q.2))
      (fun q hq ↦ ?_) (fun q₁ _ q₂ _ h ↦ ?_) (fun e he ↦ ?_))
    · rw [mem_gridSquares] at hq
      exact Finset.mem_filter.mpr ⟨mem_gridVertAdj.mpr ⟨hq.1, hq.2.2.1⟩,
        ⟨(hA _).mp hq.2.1, (hA _).mp hq.2.2.2⟩⟩
    · exact Prod.ext (Fin.castSucc_injective M (Prod.mk.inj h).1) (Prod.mk.inj h).2
    · obtain ⟨heV, he1, he2⟩ := Finset.mem_filter.mp he
      rw [mem_gridVertAdj] at heV; have := hInt _ he1
      refine ⟨(⟨e.1.val, by omega⟩, e.2), mem_gridSquares.mpr ⟨heV.1, (hA _).mpr
          (by simpa using he1),
        heV.2, (hA _).mpr (by simpa using he2)⟩, Prod.ext (Fin.ext rfl) rfl⟩
  have hV0 : ∀ (e : Fin (M + 1) × Fin N), e ∈ gridVertAdj A →
      ((e.1.val : ℤ), (e.2.val : ℤ)) ∈ P := fun e he ↦ by
    simpa only [Fin.val_castSucc] using (hA (e.1, e.2.castSucc)).mp (mem_gridVertAdj.mp he).1
  have hV1 : ∀ (e : Fin (M + 1) × Fin N), e ∈ gridVertAdj A →
      ((e.1.val : ℤ), (e.2.val : ℤ) + 1) ∈ P := fun e he ↦ by
    simpa only [Fin.val_succ, Int.natCast_succ] using
      (hA (e.1, e.2.succ)).mp (mem_gridVertAdj.mp he).2
  have hE_card : ((gridVertAdj A).filter fun e ↦
      ¬(((e.1.val : ℤ) + 1, (e.2.val : ℤ)) ∈ P ∧ ((e.1.val : ℤ) + 1, (e.2.val : ℤ) + 1) ∈ P)).card =
      (horizRunGraph P).edgeFinset.card := by
    refine Finset.card_bij
      (fun e he ↦ s(horizRunOfCell P ((e.1.val : ℤ), (e.2.val : ℤ))
          (hV0 e (Finset.mem_filter.mp he).1),
        horizRunOfCell P ((e.1.val : ℤ), (e.2.val : ℤ) + 1)
          (hV1 e (Finset.mem_filter.mp he).1)))
      (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ h ↦ ?_) (fun s hs ↦ ?_)
    · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, horizRunGraph_adj]
      have h1 := horizRunOfCell_spec (hV0 e (Finset.mem_filter.mp he).1)
      have h2 := horizRunOfCell_spec (hV1 e (Finset.mem_filter.mp he).1)
      exact ⟨Or.inl (by rw [h1.1, h2.1]), by omega⟩
    · obtain ⟨heV₁, hnot₁⟩ := Finset.mem_filter.mp he₁
      obtain ⟨heV₂, hnot₂⟩ := Finset.mem_filter.mp he₂
      let I₁ := horizRunOfCell P ((e₁.1.val : ℤ), (e₁.2.val : ℤ)) (hV0 e₁ heV₁)
      let J₁ := horizRunOfCell P ((e₁.1.val : ℤ), (e₁.2.val : ℤ) + 1) (hV1 e₁ heV₁)
      let I₂ := horizRunOfCell P ((e₂.1.val : ℤ), (e₂.2.val : ℤ)) (hV0 e₂ heV₂)
      let J₂ := horizRunOfCell P ((e₂.1.val : ℤ), (e₂.2.val : ℤ) + 1) (hV1 e₂ heV₂)
      have hI₁ := horizRunOfCell_spec (hV0 e₁ heV₁)
      have hJ₁ := horizRunOfCell_spec (hV1 e₁ heV₁)
      have hI₂ := horizRunOfCell_spec (hV0 e₂ heV₂)
      have hJ₂ := horizRunOfCell_spec (hV1 e₂ heV₂)
      rw [Sym2.eq_iff] at h
      have hpair : I₁ = I₂ ∧ J₁ = J₂ := by
        rcases h with ⟨hII, hJJ⟩ | ⟨hIJ, hJI⟩
        · exact ⟨hII, hJJ⟩
        · exfalso
          have hy1 : I₁.val.1 = J₂.val.1 := congrArg (fun x : HorizRun P ↦ x.val.1) hIJ
          have hy2 : J₁.val.1 = I₂.val.1 := congrArg (fun x : HorizRun P ↦ x.val.1) hJI
          rw [hI₁.1, hJ₂.1] at hy1
          rw [hJ₁.1, hI₂.1] at hy2
          omega
      have hy : e₁.2 = e₂.2 := by
        have hy0 : I₁.val.1 = I₂.val.1 := congrArg (fun x : HorizRun P ↦ x.val.1) hpair.1
        rw [hI₁.1, hI₂.1] at hy0
        exact Fin.ext (by omega)
      have hxmax : ∀ (e : Fin (M + 1) × Fin N) (heV : e ∈ gridVertAdj A),
          ¬(((e.1.val : ℤ) + 1, (e.2.val : ℤ)) ∈ P ∧ ((e.1.val : ℤ) + 1, (e.2.val : ℤ) + 1) ∈ P) →
          (e.1.val : ℤ) + 1 =
              min (horizRunOfCell P ((e.1.val : ℤ), (e.2.val : ℤ)) (hV0 e heV)).val.2.2
            (horizRunOfCell P ((e.1.val : ℤ), (e.2.val : ℤ) + 1) (hV1 e heV)).val.2.2 := by
        intro e heV hnot
        have hs0 := horizRunOfCell_spec (hV0 e heV)
        have hs1 := horizRunOfCell_spec (hV1 e heV)
        have hle : (e.1.val : ℤ) + 1 ≤
            min (horizRunOfCell P ((e.1.val : ℤ), (e.2.val : ℤ)) (hV0 e heV)).val.2.2
              (horizRunOfCell P ((e.1.val : ℤ), (e.2.val : ℤ) + 1) (hV1 e heV)).val.2.2 := by omega
        by_contra hne
        exact hnot ⟨(horizRunOfCell P ((e.1.val : ℤ), (e.2.val : ℤ)) (hV0 e heV)).property.2.1 _
            ⟨by omega, by omega⟩,
          by convert (horizRunOfCell P ((e.1.val : ℤ), (e.2.val : ℤ) + 1) (hV1 e heV)).property.2.1
              ((e.1.val : ℤ) + 1) ⟨by omega, by omega⟩; exact hs1.1.symm⟩
      have hx₁ : (e₁.1.val : ℤ) + 1 = min I₁.val.2.2 J₁.val.2.2 := hxmax e₁ heV₁ hnot₁
      have hx₂ : (e₂.1.val : ℤ) + 1 = min I₂.val.2.2 J₂.val.2.2 := hxmax e₂ heV₂ hnot₂
      rw [hpair.1, hpair.2] at hx₁
      exact Prod.ext (Fin.ext (by omega)) hy
    · induction s using Sym2.ind with
      | _ I J =>
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, horizRunGraph_adj] at hs
        wlog hlt : I.val.1 + 1 = J.val.1 generalizing I J
        · rw [Sym2.eq_swap]
          exact this J I ⟨hs.1.symm, by simpa only [max_comm, min_comm] using hs.2⟩
            (hs.1.resolve_left hlt)
        let x : ℤ := min I.val.2.2 J.val.2.2 - 1
        have hxI : I.val.2.1 ≤ x ∧ x < I.val.2.2 := ⟨by have := hs.2; omega, by omega⟩
        have hxJ : J.val.2.1 ≤ x ∧ x < J.val.2.2 := ⟨by have := hs.2; omega, by omega⟩
        have hxpI := I.property.2.1 x hxI; have hxpJ := J.property.2.1 x hxJ
        have hiI := hInt _ hxpI; have hiJ := hInt _ hxpJ
        let e : Fin (M + 1) × Fin N := (⟨Int.toNat x, by omega⟩, ⟨Int.toNat I.val.1, by omega⟩)
        have he0 : ((e.1.val : ℤ), (e.2.val : ℤ)) = (x, I.val.1) := by dsimp [e]; ext <;> omega
        have he1 : ((e.1.val : ℤ), (e.2.val : ℤ) + 1) = (x, J.val.1) := by dsimp [e]; ext <;> omega
        have heV : e ∈ gridVertAdj A := mem_gridVertAdj.mpr
          ⟨(hA _).mpr (by simpa only [Fin.val_castSucc] using he0 ▸ hxpI),
           (hA _).mpr (by simpa only [Fin.val_succ, Int.natCast_succ] using he1 ▸ hxpJ)⟩
        have heNot : ¬(((e.1.val : ℤ) + 1, (e.2.val : ℤ)) ∈ P ∧
            ((e.1.val : ℤ) + 1, (e.2.val : ℤ) + 1) ∈ P) := by
          rintro ⟨h1, h2⟩
          have hex1 : (e.1.val : ℤ) + 1 = min I.val.2.2 J.val.2.2 := by dsimp [e, x]; omega
          have hey0 : (e.2.val : ℤ) = I.val.1 := by dsimp [e]; omega
          have hey1 : (e.2.val : ℤ) + 1 = J.val.1 := by omega
          rcases min_cases I.val.2.2 J.val.2.2 with ⟨hm, _⟩ | ⟨hm, _⟩
          · exact I.property.2.2.2 (by rwa [hex1, hm, hey0] at h1)
          · exact J.property.2.2.2 (by rwa [hex1, hm, hey1] at h2)
        refine ⟨e, Finset.mem_filter.mpr ⟨heV, heNot⟩, ?_⟩
        rw [horizRunOfCell_congr _ hxpI he0, horizRunOfCell_unique hxI,
          horizRunOfCell_congr _ hxpJ he1, horizRunOfCell_unique hxJ]
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hP.isPolyomino.connected_horizRunGraph, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, Nat.card_eq_fintype_card]
  omega

private def horizRunGraphIsoTranslate (t : ℤ × ℤ) (P : Finset (ℤ × ℤ)) :
    horizRunGraph P ≃g horizRunGraph (P.map (gridTranslateIso t).toEquiv.toEmbedding) where
  toFun I := ⟨(I.val.1 + t.2, I.val.2.1 + t.1, I.val.2.2 + t.1), by
    rcases I with ⟨⟨y, l, r⟩, hI⟩; rw [isHorizRun_iff] at hI; dsimp only at hI ⊢
    refine ⟨by omega, fun x hx ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · exact (mem_map_iso_iff (gridTranslateIso t)).mpr ((Prod.ext (by simp) (by simp) :
        (gridTranslateIso t).symm (x, y + t.2) = (x - t.1, y)) ▸
        hI.2.1 (x - t.1) ⟨by omega, by omega⟩)
    · rw [mem_map_iso_iff] at h1
      exact hI.2.2.1 ((Prod.ext (by simp; omega) (by simp) :
        (gridTranslateIso t).symm (l + t.1 - 1, y + t.2) = (l - 1, y)) ▸ h1)
    · rw [mem_map_iso_iff] at h2
      exact hI.2.2.2 ((Prod.ext (by simp) (by simp) :
        (gridTranslateIso t).symm (r + t.1, y + t.2) = (r, y)) ▸ h2)⟩
  invFun I := ⟨(I.val.1 - t.2, I.val.2.1 - t.1, I.val.2.2 - t.1), by
    rcases I with ⟨⟨y, l, r⟩, hI⟩; rw [isHorizRun_iff] at hI; dsimp only at hI ⊢
    refine ⟨by omega, fun x hx ↦ ?_, fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · have hm := (mem_map_iso_iff (gridTranslateIso t)).mp (hI.2.1 (x + t.1) ⟨by omega, by omega⟩)
      exact (Prod.ext (by simp) (by simp) :
        (gridTranslateIso t).symm (x + t.1, y) = (x, y - t.2)) ▸ hm
    · refine hI.2.2.1 ((mem_map_iso_iff (gridTranslateIso t)).mpr ?_)
      exact (Prod.ext (by simp; omega) (by simp) :
        (gridTranslateIso t).symm (l - 1, y) = (l - t.1 - 1, y - t.2)) ▸ h1
    · exact hI.2.2.2 ((mem_map_iso_iff (gridTranslateIso t)).mpr h2)⟩
  left_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ Subtype.ext (by simp)
  right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ Subtype.ext (by simp)
  map_rel_iff' := by
    rintro ⟨⟨y₁, l₁, r₁⟩, _⟩ ⟨⟨y₂, l₂, r₂⟩, _⟩
    simp only [horizRunGraph_adj]
    change ((y₁ + t.2 + 1 = y₂ + t.2 ∨ y₂ + t.2 + 1 = y₁ + t.2) ∧
        max (l₁ + t.1) (l₂ + t.1) < min (r₁ + t.1) (r₂ + t.1)) ↔
      (y₁ + 1 = y₂ ∨ y₂ + 1 = y₁) ∧ max l₁ l₂ < min r₁ r₂
    omega

/-- **Horizontal Run Tree Theorem**: for any simply connected polyomino $P$, its horizontal run
adjacency graph `Combinatorics.Grid.horizRunGraph` $P$ is a finite tree. -/
theorem IsSimplyConnectedPolyomino.isTree_horizRunGraph {P : Finset (ℤ × ℤ)}
    (hP : IsSimplyConnectedPolyomino P) : (horizRunGraph P).IsTree := by
  obtain ⟨p₀, hp₀⟩ := hP.isPolyomino.nonempty
  let X := projX P; let Y := projY P
  have hX : X.Nonempty := ⟨p₀.1, mem_projX.mpr ⟨p₀.2, hp₀⟩⟩
  have hY : Y.Nonempty := ⟨p₀.2, mem_projY.mpr ⟨p₀.1, hp₀⟩⟩
  let t : ℤ × ℤ := (1 - X.min' hX, 1 - Y.min' hY)
  let P' := P.map (gridTranslateIso t).toEquiv.toEmbedding
  have hP' : IsSimplyConnectedPolyomino P' :=
    (isSimplyConnectedPolyomino_map_iff (gridTranslateIso t) P).mpr hP
  let M : ℕ := Int.toNat (X.max' hX - X.min' hX) + 2
  let N : ℕ := Int.toNat (Y.max' hY - Y.min' hY) + 2
  have hInt : ∀ p ∈ P', 1 ≤ p.1 ∧ p.1 < (M : ℤ) ∧ 1 ≤ p.2 ∧ p.2 < (N : ℤ) := by
    intro p hp
    rcases Finset.mem_map.mp hp with ⟨⟨a, b⟩, hab, heq⟩
    simp only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, gridTranslateIso_apply] at heq
    have ha1 := Finset.min'_le X a (mem_projX.mpr ⟨b, hab⟩)
    have ha2 := Finset.le_max' X a (mem_projX.mpr ⟨b, hab⟩)
    have hb1 := Finset.min'_le Y b (mem_projY.mpr ⟨a, hab⟩)
    have hb2 := Finset.le_max' Y b (mem_projY.mpr ⟨a, hab⟩)
    rw [← heq]; simp only [t, M, N, Prod.fst_add, Prod.snd_add]; omega
  exact (horizRunGraphIsoTranslate t P).isTree_iff.mpr
    (isTree_horizRunGraph_of_interior (by dsimp [M]; omega) (by dsimp [N]; omega) hP' hInt)

end HorizontalRuns

end Combinatorics.Grid
