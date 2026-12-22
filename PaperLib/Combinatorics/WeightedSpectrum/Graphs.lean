module

public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Weighted-Spectrum Graph Families and Exact Degree Profiles

Reusable Layer 3 graph families arising in weighted spectral graph theory, built directly on
Mathlib's canonical `SimpleGraph.completeMultipartiteGraph`, `SimpleGraph.completeEquipartiteGraph`,
and `SimpleGraph.starGraph` carriers.

## Main declarations

- **Complete multipartite and equipartite degree API**:
  - `SimpleGraph.completeMultipartiteGraphFin`: complete multipartite graph on
    `Σ i : Fin t, Fin (p i)`.
  - `SimpleGraph.neighborSet_completeMultipartiteGraph`,
    `SimpleGraph.neighborFinset_completeMultipartiteGraph`,
    `SimpleGraph.degree_completeMultipartiteGraph`,
    `SimpleGraph.completeMultipartiteGraphFin_adj`,
    `SimpleGraph.neighborFinset_completeMultipartiteGraphFin`,
    `SimpleGraph.degree_completeMultipartiteGraphFin`: exact neighborhoods and degrees of complete
    multipartite graphs.
  - `SimpleGraph.isRegularOfDegree_completeEquipartiteGraph`: regularity of
    `completeEquipartiteGraph t p` of degree `(t - 1) * p`.
- **Crown multipartite graphs $C_{p,\dots,p}$ and crown graphs $C_{p,p}$**:
  - `SimpleGraph.crownMultipartiteGraph`, `SimpleGraph.crownMultipartiteGraph_adj`,
    `SimpleGraph.instDecidableRelCrownMultipartiteGraphAdj`,
    `SimpleGraph.crownMultipartiteGraph_le_completeEquipartiteGraph`,
    `SimpleGraph.neighborSet_crownMultipartiteGraph`,
    `SimpleGraph.neighborFinset_crownMultipartiteGraph`,
    `SimpleGraph.degree_crownMultipartiteGraph`,
    `SimpleGraph.isRegularOfDegree_crownMultipartiteGraph`,
    `SimpleGraph.card_edgeFinset_crownMultipartiteGraph`,
    `SimpleGraph.crownMultipartiteGraph_eq_bot_iff`.
  - `SimpleGraph.crownGraph`, `SimpleGraph.crownGraph_adj`,
    `SimpleGraph.neighborFinset_crownGraph`, `SimpleGraph.degree_crownGraph`,
    `SimpleGraph.isRegularOfDegree_crownGraph`, `SimpleGraph.crownGraph_eq_bot_iff`,
    `SimpleGraph.isRegularOfDegree_crownGraph_two`,
    `SimpleGraph.isRegularOfDegree_crownGraph_three`,
    `SimpleGraph.not_adj_crownGraph_same_index`,
    `SimpleGraph.crownGraph_two_ne_completeEquipartiteGraph`.
- **Edge-deleted complete equipartite graphs $K_{p,\dots,p} - e$**:
  - `SimpleGraph.completeEquipartiteMinusEdge`, `SimpleGraph.completeEquipartiteMinusEdge_adj`,
    `SimpleGraph.instDecidableRelCompleteEquipartiteMinusEdgeAdj`,
    `SimpleGraph.completeEquipartiteMinusEdge_le`,
    `SimpleGraph.completeEquipartiteMinusEdge_eq_deleteEdges`,
    `SimpleGraph.completeEquipartiteMinusEdge_eq_completeEquipartiteGraph_of_le_one`,
    `SimpleGraph.completeEquipartiteMinusEdge_eq_completeEquipartiteGraph_of_eq_zero`,
    `SimpleGraph.neighborFinset_completeEquipartiteMinusEdge_fst_endpoint`,
    `SimpleGraph.neighborFinset_completeEquipartiteMinusEdge_snd_endpoint`,
    `SimpleGraph.neighborFinset_completeEquipartiteMinusEdge_of_ne`,
    `SimpleGraph.degree_completeEquipartiteMinusEdge_fst_endpoint`,
    `SimpleGraph.degree_completeEquipartiteMinusEdge_snd_endpoint`,
    `SimpleGraph.degree_completeEquipartiteMinusEdge_of_ne`,
    `SimpleGraph.card_edgeFinset_completeEquipartiteMinusEdge`,
    `SimpleGraph.completeEquipartiteMinusEdge_two_two_ne_completeEquipartiteGraph`.
- **Edge-deleted complete graphs $K_n - e$**:
  - `SimpleGraph.completeGraphMinusEdge`, `SimpleGraph.completeGraphMinusEdge_adj`,
    `SimpleGraph.instDecidableRelCompleteGraphMinusEdgeAdj`,
    `SimpleGraph.completeGraphMinusEdge_eq_deleteEdges`,
    `SimpleGraph.completeGraphMinusEdgeIsoEquipartite`,
    `SimpleGraph.completeGraphMinusEdgeIsoEquipartite_apply`,
    `SimpleGraph.completeGraphMinusEdgeIsoEquipartite_symm_apply`,
    `SimpleGraph.neighborFinset_completeGraphMinusEdge_zero`,
    `SimpleGraph.neighborFinset_completeGraphMinusEdge_one`,
    `SimpleGraph.neighborFinset_completeGraphMinusEdge_of_two_le`,
    `SimpleGraph.degree_completeGraphMinusEdge_zero`,
    `SimpleGraph.degree_completeGraphMinusEdge_one`,
    `SimpleGraph.degree_completeGraphMinusEdge_of_two_le`,
    `SimpleGraph.card_edgeFinset_completeGraphMinusEdge`,
    `SimpleGraph.completeGraphMinusEdge_three_ne_top`.
- **Star-plus-an-edge graphs $S_n^+$**:
  - `SimpleGraph.starPlusEdgeGraph`, `SimpleGraph.starPlusEdgeGraph_adj`,
    `SimpleGraph.instDecidableRelStarPlusEdgeGraphAdj`,
    `SimpleGraph.starGraph_le_starPlusEdgeGraph`,
    `SimpleGraph.isUniversal_starPlusEdgeGraph_zero`,
    `SimpleGraph.connected_starPlusEdgeGraph`,
    `SimpleGraph.starPlusEdgeGraph_eq_sup_edge`,
    `SimpleGraph.starPlusEdgeGraph_deleteEdges_eq_starGraph`,
    `SimpleGraph.starPlusEdgeGraph_three_eq_top`,
    `SimpleGraph.neighborFinset_starPlusEdgeGraph_zero`,
    `SimpleGraph.neighborFinset_starPlusEdgeGraph_one`,
    `SimpleGraph.neighborFinset_starPlusEdgeGraph_two`,
    `SimpleGraph.neighborFinset_starPlusEdgeGraph_of_three_le`,
    `SimpleGraph.degree_starPlusEdgeGraph_zero`,
    `SimpleGraph.degree_starPlusEdgeGraph_one`,
    `SimpleGraph.degree_starPlusEdgeGraph_two`,
    `SimpleGraph.degree_starPlusEdgeGraph_of_three_le`,
    `SimpleGraph.card_edgeFinset_starPlusEdgeGraph`,
    `SimpleGraph.not_isAcyclic_starPlusEdgeGraph`.

## References

* Armen R. Davtyan, Gevorg M. Minasyan, Petros A. Petrosyan, *On the deficiency of complete
  multipartite graphs*, arXiv:1912.01546 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section CompleteMultipartite

/-- The complete multipartite graph with `t` parts of sizes `p 0, ..., p (t - 1)` on the dependent
sum `Σ i : Fin t, Fin (p i)`. -/
abbrev completeMultipartiteGraphFin {t : ℕ} (p : Fin t → ℕ) :
    SimpleGraph (Σ i : Fin t, Fin (p i)) :=
  completeMultipartiteGraph (fun i ↦ Fin (p i))

lemma completeMultipartiteGraphFin_adj {t : ℕ} {p : Fin t → ℕ}
    {u v : Σ i : Fin t, Fin (p i)} :
    (completeMultipartiteGraphFin p).Adj u v ↔ u.1 ≠ v.1 :=
  Iff.rfl

/-- The neighbor set of a vertex `u` in `completeMultipartiteGraph V` consists of all vertices in
parts different from `u.1`. -/
theorem neighborSet_completeMultipartiteGraph {ι : Type*} (V : ι → Type*) (u : Σ i, V i) :
    (completeMultipartiteGraph V).neighborSet u = {v | u.1 ≠ v.1} :=
  rfl

/-- The neighbor finset of a vertex `u` in `completeMultipartiteGraph V` is the disjoint union of
all parts other than `u.1`. -/
theorem neighborFinset_completeMultipartiteGraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] (u : Σ i, V i) :
    (completeMultipartiteGraph V).neighborFinset u =
      (Finset.univ.erase u.1).sigma (fun _ ↦ Finset.univ) := by
  ext v
  simp [ne_comm]

/-- The degree of a vertex `u` in `completeMultipartiteGraph V` equals the total number of vertices
minus the size of the part containing `u`. -/
theorem degree_completeMultipartiteGraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι → Type*) [∀ i, Fintype (V i)] (u : Σ i, V i) :
    (completeMultipartiteGraph V).degree u =
      (∑ i, Fintype.card (V i)) - Fintype.card (V u.1) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_completeMultipartiteGraph, Finset.card_sigma]
  simp only [Finset.card_univ]
  exact Nat.eq_sub_of_add_eq (Finset.sum_erase_add _ (fun i ↦ Fintype.card (V i))
    (Finset.mem_univ u.1))

/-- The neighbor finset of a vertex `u` in `completeMultipartiteGraphFin p` is the disjoint union
of all parts other than `u.1`. -/
theorem neighborFinset_completeMultipartiteGraphFin {t : ℕ} (p : Fin t → ℕ)
    (u : Σ i : Fin t, Fin (p i)) :
    (completeMultipartiteGraphFin p).neighborFinset u =
      (Finset.univ.erase u.1).sigma (fun _ ↦ Finset.univ) :=
  neighborFinset_completeMultipartiteGraph (fun i ↦ Fin (p i)) u

/-- The degree of a vertex `u` in `completeMultipartiteGraphFin p` equals `(∑ i, p i) - p u.1`. -/
theorem degree_completeMultipartiteGraphFin {t : ℕ} (p : Fin t → ℕ)
    (u : Σ i : Fin t, Fin (p i)) :
    (completeMultipartiteGraphFin p).degree u = (∑ i, p i) - p u.1 := by
  simpa only [Fintype.card_fin] using degree_completeMultipartiteGraph (fun i ↦ Fin (p i)) u

/-- The complete equipartite graph `completeEquipartiteGraph t p` is `(t - 1) * p`-regular. -/
theorem isRegularOfDegree_completeEquipartiteGraph (t p : ℕ) :
    (completeEquipartiteGraph t p).IsRegularOfDegree ((t - 1) * p) :=
  fun v ↦ degree_completeEquipartiteGraph v

end CompleteMultipartite

section CrownMultipartite

/-- The crown multipartite graph $C_{p,\dots,p}$ on `t` parts of size `p`: two vertices
`(i, a)` and `(j, b)` are adjacent if and only if they lie in distinct parts (`i ≠ j`) and have
distinct within-part indices (`a ≠ b`). -/
def crownMultipartiteGraph (t p : ℕ) : SimpleGraph (Fin t × Fin p) where
  Adj u v := u.1 ≠ v.1 ∧ u.2 ≠ v.2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma crownMultipartiteGraph_adj {t p : ℕ} {u v : Fin t × Fin p} :
    (crownMultipartiteGraph t p).Adj u v ↔ u.1 ≠ v.1 ∧ u.2 ≠ v.2 :=
  Iff.rfl

/-- Decidable adjacency instance for `crownMultipartiteGraph`. -/
instance instDecidableRelCrownMultipartiteGraphAdj (t p : ℕ) :
    DecidableRel (crownMultipartiteGraph t p).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.1 ≠ v.1 ∧ u.2 ≠ v.2))

/-- The crown multipartite graph is a spanning subgraph of `completeEquipartiteGraph t p`. -/
theorem crownMultipartiteGraph_le_completeEquipartiteGraph (t p : ℕ) :
    crownMultipartiteGraph t p ≤ completeEquipartiteGraph t p :=
  fun _ _ h ↦ h.1

/-- The neighbor set of `u` in `crownMultipartiteGraph t p` is `{u.1}ᶜ ×ˢ {u.2}ᶜ`. -/
theorem neighborSet_crownMultipartiteGraph (t p : ℕ) (u : Fin t × Fin p) :
    (crownMultipartiteGraph t p).neighborSet u =
      ({u.1} : Set (Fin t))ᶜ ×ˢ ({u.2} : Set (Fin p))ᶜ := by
  ext v
  simp [ne_comm]

/-- The neighbor finset of `u` in `crownMultipartiteGraph t p` is `{u.1}ᶜ ×ˢ {u.2}ᶜ`. -/
theorem neighborFinset_crownMultipartiteGraph (t p : ℕ) (u : Fin t × Fin p) :
    (crownMultipartiteGraph t p).neighborFinset u =
      ({u.1} : Finset (Fin t))ᶜ ×ˢ ({u.2} : Finset (Fin p))ᶜ := by
  ext v
  simp [ne_comm]

/-- Every vertex of `crownMultipartiteGraph t p` has degree `(t - 1) * (p - 1)`. -/
theorem degree_crownMultipartiteGraph (t p : ℕ) (u : Fin t × Fin p) :
    (crownMultipartiteGraph t p).degree u = (t - 1) * (p - 1) := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_crownMultipartiteGraph,
    Finset.card_product, Finset.card_compl, Finset.card_singleton, Finset.card_compl,
    Finset.card_singleton, Fintype.card_fin, Fintype.card_fin]

/-- The crown multipartite graph `crownMultipartiteGraph t p` is `(t - 1) * (p - 1)`-regular. -/
theorem isRegularOfDegree_crownMultipartiteGraph (t p : ℕ) :
    (crownMultipartiteGraph t p).IsRegularOfDegree ((t - 1) * (p - 1)) :=
  fun u ↦ degree_crownMultipartiteGraph t p u

/-- The number of edges of `crownMultipartiteGraph t p` is `t.choose 2 * (p * (p - 1))`. -/
theorem card_edgeFinset_crownMultipartiteGraph (t p : ℕ) :
    (crownMultipartiteGraph t p).edgeFinset.card = t.choose 2 * (p * (p - 1)) := by
  rw [← mul_right_inj' two_ne_zero, ← sum_degrees_eq_twice_card_edges]
  simp_rw [degree_crownMultipartiteGraph]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  have h2 : 2 * t.choose 2 = t * (t - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' t.even_mul_pred_self.two_dvd]
  calc
    t * p * ((t - 1) * (p - 1)) = t * (t - 1) * (p * (p - 1)) :=
      mul_mul_mul_comm t p (t - 1) (p - 1)
    _ = 2 * t.choose 2 * (p * (p - 1)) := by rw [h2]
    _ = 2 * (t.choose 2 * (p * (p - 1))) := mul_assoc 2 _ _

/-- `crownMultipartiteGraph t p` has no edges if and only if `t ≤ 1` or `p ≤ 1`. -/
theorem crownMultipartiteGraph_eq_bot_iff (t p : ℕ) :
    crownMultipartiteGraph t p = ⊥ ↔ t ≤ 1 ∨ p ≤ 1 := by
  constructor
  · intro h
    by_contra! hgt
    obtain ⟨ht, hp⟩ := hgt
    have hadj : (crownMultipartiteGraph t p).Adj
        (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨1, by omega⟩) := by
      simp [Fin.ext_iff]
    rw [h] at hadj
    exact hadj
  · intro h
    ext u v
    simp only [crownMultipartiteGraph_adj, bot_adj, iff_false, not_and, not_not]
    rcases h with ht | hp
    · intro hne
      exact absurd (Fin.ext (by omega : u.1.val = v.1.val)) hne
    · intro _
      exact Fin.ext (by omega : u.2.val = v.2.val)

/-- The bipartite crown graph $C_{p,p}$ on `Fin 2 × Fin p`, obtained from $K_{p,p}$ by removing a
perfect matching. -/
abbrev crownGraph (p : ℕ) : SimpleGraph (Fin 2 × Fin p) :=
  crownMultipartiteGraph 2 p

lemma crownGraph_adj {p : ℕ} {u v : Fin 2 × Fin p} :
    (crownGraph p).Adj u v ↔ u.1 ≠ v.1 ∧ u.2 ≠ v.2 :=
  Iff.rfl

/-- The neighbor finset of `u` in `crownGraph p` is `{u.1}ᶜ ×ˢ {u.2}ᶜ`. -/
theorem neighborFinset_crownGraph (p : ℕ) (u : Fin 2 × Fin p) :
    (crownGraph p).neighborFinset u = ({u.1} : Finset (Fin 2))ᶜ ×ˢ ({u.2} : Finset (Fin p))ᶜ :=
  neighborFinset_crownMultipartiteGraph 2 p u

/-- Every vertex of `crownGraph p` has degree `p - 1`. -/
theorem degree_crownGraph (p : ℕ) (u : Fin 2 × Fin p) :
    (crownGraph p).degree u = p - 1 := by
  simpa using degree_crownMultipartiteGraph 2 p u

/-- The bipartite crown graph `crownGraph p` is `(p - 1)`-regular. -/
theorem isRegularOfDegree_crownGraph (p : ℕ) :
    (crownGraph p).IsRegularOfDegree (p - 1) :=
  fun u ↦ degree_crownGraph p u

/-- `crownGraph p` has no edges if and only if `p ≤ 1`. -/
theorem crownGraph_eq_bot_iff (p : ℕ) : crownGraph p = ⊥ ↔ p ≤ 1 := by
  simp [crownMultipartiteGraph_eq_bot_iff]

/-- Concrete regularity witness: `crownGraph 2` is 1-regular. -/
theorem isRegularOfDegree_crownGraph_two : (crownGraph 2).IsRegularOfDegree 1 :=
  isRegularOfDegree_crownGraph 2

/-- Concrete regularity witness: `crownGraph 3` is 2-regular. -/
theorem isRegularOfDegree_crownGraph_three : (crownGraph 3).IsRegularOfDegree 2 :=
  isRegularOfDegree_crownGraph 3

/-- Vertices in opposite parts with the same index are not adjacent in `crownGraph p`. -/
theorem not_adj_crownGraph_same_index (p : ℕ) (j : Fin p) :
    ¬ (crownGraph p).Adj (0, j) (1, j) := by
  simp

/-- Non-adjacency separation witness: `(0, 0)` and `(1, 0)` are adjacent in
`completeEquipartiteGraph 2 2` but not in `crownGraph 2`, so the two graphs are distinct. -/
theorem crownGraph_two_ne_completeEquipartiteGraph :
    crownGraph 2 ≠ completeEquipartiteGraph 2 2 := by
  intro h
  have h1 : ¬ (crownGraph 2).Adj ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) :=
    not_adj_crownGraph_same_index 2 0
  have h2 : (completeEquipartiteGraph 2 2).Adj
      ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) := by
    simp
  exact h1 (h ▸ h2)

end CrownMultipartite

section CompleteEquipartiteMinusEdge

/-- The complete equipartite graph $K_{p,\dots,p} - e$ on `Fin t × Fin p` obtained by deleting the
single edge between `(0, 0)` and `(1, 0)`. Uses `.val` predicates so no `NeZero` assumption is
needed in the definition. -/
def completeEquipartiteMinusEdge (t p : ℕ) : SimpleGraph (Fin t × Fin p) where
  Adj u v :=
    u.1 ≠ v.1 ∧
      ¬ ((u.1.val = 0 ∧ u.2.val = 0 ∧ v.1.val = 1 ∧ v.2.val = 0) ∨
        (u.1.val = 1 ∧ u.2.val = 0 ∧ v.1.val = 0 ∧ v.2.val = 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 (by tauto)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma completeEquipartiteMinusEdge_adj {t p : ℕ} {u v : Fin t × Fin p} :
    (completeEquipartiteMinusEdge t p).Adj u v ↔
      u.1 ≠ v.1 ∧
        ¬ ((u.1.val = 0 ∧ u.2.val = 0 ∧ v.1.val = 1 ∧ v.2.val = 0) ∨
          (u.1.val = 1 ∧ u.2.val = 0 ∧ v.1.val = 0 ∧ v.2.val = 0)) :=
  Iff.rfl

/-- Decidable adjacency instance for `completeEquipartiteMinusEdge`. -/
instance instDecidableRelCompleteEquipartiteMinusEdgeAdj (t p : ℕ) :
    DecidableRel (completeEquipartiteMinusEdge t p).Adj :=
  fun u v ↦
    inferInstanceAs (Decidable (u.1 ≠ v.1 ∧
      ¬ ((u.1.val = 0 ∧ u.2.val = 0 ∧ v.1.val = 1 ∧ v.2.val = 0) ∨
        (u.1.val = 1 ∧ u.2.val = 0 ∧ v.1.val = 0 ∧ v.2.val = 0))))

/-- `completeEquipartiteMinusEdge t p` is a spanning subgraph of `completeEquipartiteGraph t p`. -/
theorem completeEquipartiteMinusEdge_le (t p : ℕ) :
    completeEquipartiteMinusEdge t p ≤ completeEquipartiteGraph t p :=
  fun _ _ h ↦ h.1

/-- For `2 ≤ t` and `1 ≤ p`, `completeEquipartiteMinusEdge t p` coincides with deleting the single
edge `s((0, 0), (1, 0))` from `completeEquipartiteGraph t p`. -/
theorem completeEquipartiteMinusEdge_eq_deleteEdges {t p : ℕ} (ht : 2 ≤ t) (hp : 1 ≤ p) :
    completeEquipartiteMinusEdge t p =
      (completeEquipartiteGraph t p).deleteEdges
        {s((⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩))} := by
  ext u v
  simp only [completeEquipartiteMinusEdge_adj, deleteEdges_adj, completeEquipartiteGraph_adj,
    Set.mem_singleton_iff, Sym2.eq_iff, Prod.ext_iff, Fin.ext_iff]
  tauto

/-- When `t ≤ 1`, `completeEquipartiteMinusEdge t p` coincides with `completeEquipartiteGraph t p`
(both are empty). -/
theorem completeEquipartiteMinusEdge_eq_completeEquipartiteGraph_of_le_one {t p : ℕ} (ht : t ≤ 1) :
    completeEquipartiteMinusEdge t p = completeEquipartiteGraph t p := by
  ext u v
  have huv : u.1 = v.1 := Fin.ext (by omega)
  simp [huv]

/-- When `p = 0`, `completeEquipartiteMinusEdge t 0` coincides with
`completeEquipartiteGraph t 0`. -/
theorem completeEquipartiteMinusEdge_eq_completeEquipartiteGraph_of_eq_zero (t : ℕ) :
    completeEquipartiteMinusEdge t 0 = completeEquipartiteGraph t 0 := by
  ext u
  exact Fin.elim0 u.2

/-- The neighbor finset of the first deleted-edge endpoint `(0, 0)` in
`completeEquipartiteMinusEdge t p` is obtained by erasing `(1, 0)` from its neighborhood in
`completeEquipartiteGraph t p`. -/
theorem neighborFinset_completeEquipartiteMinusEdge_fst_endpoint {t p : ℕ}
    (ht : 2 ≤ t) (hp : 1 ≤ p) :
    (completeEquipartiteMinusEdge t p).neighborFinset (⟨0, by omega⟩, ⟨0, by omega⟩) =
      ((completeEquipartiteGraph t p).neighborFinset (⟨0, by omega⟩, ⟨0, by omega⟩)).erase
        (⟨1, by omega⟩, ⟨0, by omega⟩) := by
  ext v
  simp only [mem_neighborFinset, completeEquipartiteMinusEdge_adj, Finset.mem_erase,
    completeEquipartiteGraph_adj, ne_eq, Prod.ext_iff, Fin.ext_iff]
  grind

/-- The neighbor finset of the second deleted-edge endpoint `(1, 0)` in
`completeEquipartiteMinusEdge t p` is obtained by erasing `(0, 0)` from its neighborhood in
`completeEquipartiteGraph t p`. -/
theorem neighborFinset_completeEquipartiteMinusEdge_snd_endpoint {t p : ℕ}
    (ht : 2 ≤ t) (hp : 1 ≤ p) :
    (completeEquipartiteMinusEdge t p).neighborFinset (⟨1, by omega⟩, ⟨0, by omega⟩) =
      ((completeEquipartiteGraph t p).neighborFinset (⟨1, by omega⟩, ⟨0, by omega⟩)).erase
        (⟨0, by omega⟩, ⟨0, by omega⟩) := by
  ext v
  simp only [mem_neighborFinset, completeEquipartiteMinusEdge_adj, Finset.mem_erase,
    completeEquipartiteGraph_adj, ne_eq, Prod.ext_iff, Fin.ext_iff]
  grind

/-- Any vertex `u` distinct from `(0, 0)` and `(1, 0)` has the same neighborhood in
`completeEquipartiteMinusEdge t p` as in `completeEquipartiteGraph t p`. -/
theorem neighborFinset_completeEquipartiteMinusEdge_of_ne {t p : ℕ} (ht : 2 ≤ t) (hp : 1 ≤ p)
    {u : Fin t × Fin p} (h0 : u ≠ (⟨0, by omega⟩, ⟨0, by omega⟩))
    (h1 : u ≠ (⟨1, by omega⟩, ⟨0, by omega⟩)) :
    (completeEquipartiteMinusEdge t p).neighborFinset u =
      (completeEquipartiteGraph t p).neighborFinset u := by
  ext v
  simp only [mem_neighborFinset, completeEquipartiteMinusEdge_adj, completeEquipartiteGraph_adj,
    and_iff_left_iff_imp]
  intro _
  rintro (⟨hu1, hu2, _, _⟩ | ⟨hu1, hu2, _, _⟩)
  · exact h0 (Prod.ext (Fin.ext hu1) (Fin.ext hu2))
  · exact h1 (Prod.ext (Fin.ext hu1) (Fin.ext hu2))

/-- For `2 ≤ t` and `1 ≤ p`, the endpoint `(0, 0)` of the deleted edge in
`completeEquipartiteMinusEdge t p` has degree `(t - 1) * p - 1`. -/
theorem degree_completeEquipartiteMinusEdge_fst_endpoint {t p : ℕ} (ht : 2 ≤ t) (hp : 1 ≤ p) :
    (completeEquipartiteMinusEdge t p).degree (⟨0, by omega⟩, ⟨0, by omega⟩) =
      (t - 1) * p - 1 := by
  rw [← card_neighborFinset_eq_degree,
    neighborFinset_completeEquipartiteMinusEdge_fst_endpoint ht hp, Finset.card_erase_of_mem]
  · rw [card_neighborFinset_eq_degree, degree_completeEquipartiteGraph]
  · simp [Fin.ext_iff]

/-- For `2 ≤ t` and `1 ≤ p`, the endpoint `(1, 0)` of the deleted edge in
`completeEquipartiteMinusEdge t p` has degree `(t - 1) * p - 1`. -/
theorem degree_completeEquipartiteMinusEdge_snd_endpoint {t p : ℕ} (ht : 2 ≤ t) (hp : 1 ≤ p) :
    (completeEquipartiteMinusEdge t p).degree (⟨1, by omega⟩, ⟨0, by omega⟩) =
      (t - 1) * p - 1 := by
  rw [← card_neighborFinset_eq_degree,
    neighborFinset_completeEquipartiteMinusEdge_snd_endpoint ht hp, Finset.card_erase_of_mem]
  · rw [card_neighborFinset_eq_degree, degree_completeEquipartiteGraph]
  · simp [Fin.ext_iff]

/-- For `2 ≤ t` and `1 ≤ p`, every vertex distinct from `(0, 0)` and `(1, 0)` in
`completeEquipartiteMinusEdge t p` retains degree `(t - 1) * p`. -/
theorem degree_completeEquipartiteMinusEdge_of_ne {t p : ℕ} (ht : 2 ≤ t) (hp : 1 ≤ p)
    {u : Fin t × Fin p} (h0 : u ≠ (⟨0, by omega⟩, ⟨0, by omega⟩))
    (h1 : u ≠ (⟨1, by omega⟩, ⟨0, by omega⟩)) :
    (completeEquipartiteMinusEdge t p).degree u = (t - 1) * p := by
  rw [← card_neighborFinset_eq_degree,
    neighborFinset_completeEquipartiteMinusEdge_of_ne ht hp h0 h1,
    card_neighborFinset_eq_degree, degree_completeEquipartiteGraph]

/-- For `2 ≤ t` and `1 ≤ p`, `completeEquipartiteMinusEdge t p` has `t.choose 2 * p ^ 2 - 1`
edges. -/
theorem card_edgeFinset_completeEquipartiteMinusEdge {t p : ℕ} (ht : 2 ≤ t) (hp : 1 ≤ p) :
    (completeEquipartiteMinusEdge t p).edgeFinset.card = t.choose 2 * p ^ 2 - 1 := by
  classical
  have hmem :
      s((⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩)) ∈
        (completeEquipartiteGraph t p).edgeFinset := by
    simp [Fin.ext_iff]
  have hedge :
      (completeEquipartiteMinusEdge t p).edgeFinset =
        (completeEquipartiteGraph t p).edgeFinset.erase
          s((⟨0, by omega⟩, ⟨0, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩)) := by
    ext e
    simp only [mem_edgeFinset, Finset.mem_erase]
    rw [completeEquipartiteMinusEdge_eq_deleteEdges ht hp, edgeSet_deleteEdges]
    simp [and_comm]
  rw [hedge, Finset.card_erase_of_mem hmem, card_edgeFinset_completeEquipartiteGraph]

/-- Separation witness: `(0, 0)` and `(1, 0)` are adjacent in `completeEquipartiteGraph 2 2` but
not in `completeEquipartiteMinusEdge 2 2`, so the two graphs are distinct. -/
theorem completeEquipartiteMinusEdge_two_two_ne_completeEquipartiteGraph :
    completeEquipartiteMinusEdge 2 2 ≠ completeEquipartiteGraph 2 2 := by
  intro h
  have h1 : ¬ (completeEquipartiteMinusEdge 2 2).Adj
      ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) := by
    simp
  have h2 : (completeEquipartiteGraph 2 2).Adj
      ((0 : Fin 2), (0 : Fin 2)) ((1 : Fin 2), (0 : Fin 2)) := by
    simp
  exact h1 (h ▸ h2)

end CompleteEquipartiteMinusEdge

section CompleteGraphMinusEdge

/-- The edge-deleted complete graph $K_n - e$ on `Fin n`, obtained from the complete graph on
`Fin n` by deleting the edge between `0` and `1`. -/
def completeGraphMinusEdge (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun h' ↦ h.2 (by tauto)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma completeGraphMinusEdge_adj {n : ℕ} {u v : Fin n} :
    (completeGraphMinusEdge n).Adj u v ↔
      u ≠ v ∧ ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0)) :=
  Iff.rfl

/-- Decidable adjacency instance for `completeGraphMinusEdge`. -/
instance instDecidableRelCompleteGraphMinusEdgeAdj (n : ℕ) :
    DecidableRel (completeGraphMinusEdge n).Adj :=
  fun u v ↦
    inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))))

/-- For `2 ≤ n`, `completeGraphMinusEdge n` coincides with deleting the single edge `s(0, 1)` from
the complete graph `⊤` on `Fin n`. -/
theorem completeGraphMinusEdge_eq_deleteEdges {n : ℕ} (hn : 2 ≤ n) :
    completeGraphMinusEdge n =
      (⊤ : SimpleGraph (Fin n)).deleteEdges {s(⟨0, by omega⟩, ⟨1, by omega⟩)} := by
  ext u v
  simp only [completeGraphMinusEdge_adj, deleteEdges_adj, top_adj, Set.mem_singleton_iff,
    Sym2.eq_iff, Fin.ext_iff]

/-- Canonical graph isomorphism between `completeGraphMinusEdge n` ($K_n - e$) and
`completeEquipartiteMinusEdge n 1` ($K_{1,\dots,1} - e$). -/
def completeGraphMinusEdgeIsoEquipartite (n : ℕ) :
    completeGraphMinusEdge n ≃g completeEquipartiteMinusEdge n 1 where
  toFun i := (i, 0)
  invFun v := v.1
  left_inv _ := rfl
  right_inv v := Prod.ext rfl (Subsingleton.elim _ _)
  map_rel_iff' := by
    intro u v
    simp [completeEquipartiteMinusEdge_adj, completeGraphMinusEdge_adj]

@[simp]
lemma completeGraphMinusEdgeIsoEquipartite_apply (n : ℕ) (i : Fin n) :
    completeGraphMinusEdgeIsoEquipartite n i = (i, 0) :=
  rfl

@[simp]
lemma completeGraphMinusEdgeIsoEquipartite_symm_apply (n : ℕ) (v : Fin n × Fin 1) :
    (completeGraphMinusEdgeIsoEquipartite n).symm v = v.1 :=
  rfl

/-- For `2 ≤ n`, the neighbor finset of vertex `0` in `completeGraphMinusEdge n` is
`{0, 1}ᶜ`. -/
theorem neighborFinset_completeGraphMinusEdge_zero {n : ℕ} (hn : 2 ≤ n) :
    (completeGraphMinusEdge n).neighborFinset ⟨0, by omega⟩ =
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n))ᶜ := by
  ext v
  simp only [mem_neighborFinset, completeGraphMinusEdge_adj, Finset.mem_compl, Finset.mem_insert,
    Finset.mem_singleton, ne_eq, Fin.ext_iff]
  grind

/-- For `2 ≤ n`, the neighbor finset of vertex `1` in `completeGraphMinusEdge n` is
`{0, 1}ᶜ`. -/
theorem neighborFinset_completeGraphMinusEdge_one {n : ℕ} (hn : 2 ≤ n) :
    (completeGraphMinusEdge n).neighborFinset ⟨1, by omega⟩ =
      ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n))ᶜ := by
  ext v
  simp only [mem_neighborFinset, completeGraphMinusEdge_adj, Finset.mem_compl, Finset.mem_insert,
    Finset.mem_singleton, ne_eq, Fin.ext_iff]
  grind

/-- Every vertex `v` with `2 ≤ v.val` in `completeGraphMinusEdge n` is adjacent to all other
vertices. -/
theorem neighborFinset_completeGraphMinusEdge_of_two_le {n : ℕ} {v : Fin n} (hv : 2 ≤ v.val) :
    (completeGraphMinusEdge n).neighborFinset v = ({v} : Finset (Fin n))ᶜ := by
  ext w
  simp only [mem_neighborFinset, completeGraphMinusEdge_adj, Finset.mem_compl,
    Finset.mem_singleton, ne_eq, Fin.ext_iff]
  omega

/-- For `2 ≤ n`, vertex `0` in `completeGraphMinusEdge n` has degree `n - 2`. -/
theorem degree_completeGraphMinusEdge_zero {n : ℕ} (hn : 2 ≤ n) :
    (completeGraphMinusEdge n).degree ⟨0, by omega⟩ = n - 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_completeGraphMinusEdge_zero hn,
    Finset.card_compl, Finset.card_pair (by simp [Fin.ext_iff]), Fintype.card_fin]

/-- For `2 ≤ n`, vertex `1` in `completeGraphMinusEdge n` has degree `n - 2`. -/
theorem degree_completeGraphMinusEdge_one {n : ℕ} (hn : 2 ≤ n) :
    (completeGraphMinusEdge n).degree ⟨1, by omega⟩ = n - 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_completeGraphMinusEdge_one hn,
    Finset.card_compl, Finset.card_pair (by simp [Fin.ext_iff]), Fintype.card_fin]

/-- Every vertex `v` with `2 ≤ v.val` in `completeGraphMinusEdge n` has degree `n - 1`. -/
theorem degree_completeGraphMinusEdge_of_two_le {n : ℕ} {v : Fin n} (hv : 2 ≤ v.val) :
    (completeGraphMinusEdge n).degree v = n - 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_completeGraphMinusEdge_of_two_le hv,
    Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

/-- For `2 ≤ n`, `completeGraphMinusEdge n` has `n.choose 2 - 1` edges. -/
theorem card_edgeFinset_completeGraphMinusEdge {n : ℕ} (hn : 2 ≤ n) :
    (completeGraphMinusEdge n).edgeFinset.card = n.choose 2 - 1 := by
  classical
  have hcard : (completeGraphMinusEdge n).edgeFinset.card =
      (completeEquipartiteMinusEdge n 1).edgeFinset.card := by
    simpa [SimpleGraph.edgeFinset] using
      Fintype.card_congr (completeGraphMinusEdgeIsoEquipartite n).mapEdgeSet
  rw [hcard, card_edgeFinset_completeEquipartiteMinusEdge hn le_rfl]
  simp

/-- Separation witness: vertices `0` and `1` are adjacent in `⊤` on `Fin 3` but not in
`completeGraphMinusEdge 3`, so the two graphs are distinct. -/
theorem completeGraphMinusEdge_three_ne_top :
    completeGraphMinusEdge 3 ≠ (⊤ : SimpleGraph (Fin 3)) := by
  intro h
  have h1 : ¬ (completeGraphMinusEdge 3).Adj (0 : Fin 3) (1 : Fin 3) := by simp
  have h2 : (⊤ : SimpleGraph (Fin 3)).Adj (0 : Fin 3) (1 : Fin 3) := by simp
  exact h1 (h ▸ h2)

end CompleteGraphMinusEdge

section StarPlusEdge

/-- The star-plus-an-edge graph $S_n^+$ on `Fin n`, obtained by adding the edge between vertices
`1` and `2` to the star graph centered at `0`. -/
def starPlusEdgeGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =]
lemma starPlusEdgeGraph_adj {n : ℕ} {u v : Fin n} :
    (starPlusEdgeGraph n).Adj u v ↔
      u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1)) :=
  Iff.rfl

/-- Decidable adjacency instance for `starPlusEdgeGraph`. -/
instance instDecidableRelStarPlusEdgeGraphAdj (n : ℕ) :
    DecidableRel (starPlusEdgeGraph n).Adj :=
  fun u v ↦
    inferInstanceAs
      (Decidable (u ≠ v ∧
        (u.val = 0 ∨ v.val = 0 ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1))))

/-- For `1 ≤ n`, `starGraph 0` is a spanning subgraph of `starPlusEdgeGraph n`. -/
theorem starGraph_le_starPlusEdgeGraph {n : ℕ} (hn : 1 ≤ n) :
    starGraph (⟨0, by omega⟩ : Fin n) ≤ starPlusEdgeGraph n := by
  intro u v h
  simp only [starGraph_adj, Fin.ext_iff] at h
  simp only [starPlusEdgeGraph_adj]
  exact ⟨h.1, h.2.elim Or.inl (fun hv ↦ Or.inr (Or.inl hv))⟩

/-- For `1 ≤ n`, vertex `0` is universal in `starPlusEdgeGraph n`. -/
theorem isUniversal_starPlusEdgeGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    (starPlusEdgeGraph n).IsUniversal ⟨0, by omega⟩ := by
  intro v hne
  exact starGraph_le_starPlusEdgeGraph hn (starGraph_center_adj hne)

/-- For `1 ≤ n`, `starPlusEdgeGraph n` is connected. -/
theorem connected_starPlusEdgeGraph {n : ℕ} (hn : 1 ≤ n) :
    (starPlusEdgeGraph n).Connected :=
  .of_isUniversal (isUniversal_starPlusEdgeGraph_zero hn)

/-- For `3 ≤ n`, `starPlusEdgeGraph n` is the join of `starGraph 0` with the single edge
`s(1, 2)`. -/
theorem starPlusEdgeGraph_eq_sup_edge {n : ℕ} (hn : 3 ≤ n) :
    starPlusEdgeGraph n =
      starGraph ⟨0, by omega⟩ ⊔ fromEdgeSet {s(⟨1, by omega⟩, ⟨2, by omega⟩)} := by
  ext u v
  simp only [starPlusEdgeGraph_adj, sup_adj, starGraph_adj, fromEdgeSet_adj, Set.mem_singleton_iff,
    Sym2.eq_iff, ne_eq, Fin.ext_iff]
  omega

/-- For `3 ≤ n`, deleting the single edge `s(1, 2)` from `starPlusEdgeGraph n` recovers
`starGraph 0`. -/
theorem starPlusEdgeGraph_deleteEdges_eq_starGraph {n : ℕ} (hn : 3 ≤ n) :
    (starPlusEdgeGraph n).deleteEdges {s(⟨1, by omega⟩, ⟨2, by omega⟩)} =
      starGraph ⟨0, by omega⟩ := by
  ext u v
  simp only [deleteEdges_adj, starPlusEdgeGraph_adj, Set.mem_singleton_iff, Sym2.eq_iff,
    starGraph_adj, ne_eq, Fin.ext_iff]
  omega

/-- On three vertices, `starPlusEdgeGraph 3` is the complete graph `K_3`. -/
theorem starPlusEdgeGraph_three_eq_top : starPlusEdgeGraph 3 = (⊤ : SimpleGraph (Fin 3)) := by
  ext u v
  simp only [starPlusEdgeGraph_adj, top_adj]
  omega

/-- For `1 ≤ n`, the neighbor finset of the center `0` in `starPlusEdgeGraph n` is `{0}ᶜ`. -/
theorem neighborFinset_starPlusEdgeGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    (starPlusEdgeGraph n).neighborFinset ⟨0, by omega⟩ = ({⟨0, by omega⟩} : Finset (Fin n))ᶜ := by
  ext v
  simp only [mem_neighborFinset, starPlusEdgeGraph_adj, Finset.mem_compl, Finset.mem_singleton,
    ne_eq, Fin.ext_iff]
  grind

/-- For `3 ≤ n`, the neighbor finset of vertex `1` in `starPlusEdgeGraph n` is `{0, 2}`. -/
theorem neighborFinset_starPlusEdgeGraph_one {n : ℕ} (hn : 3 ≤ n) :
    (starPlusEdgeGraph n).neighborFinset ⟨1, by omega⟩ =
      {⟨0, by omega⟩, ⟨2, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, starPlusEdgeGraph_adj, Finset.mem_insert, Finset.mem_singleton,
    ne_eq, Fin.ext_iff]
  grind

/-- For `3 ≤ n`, the neighbor finset of vertex `2` in `starPlusEdgeGraph n` is `{0, 1}`. -/
theorem neighborFinset_starPlusEdgeGraph_two {n : ℕ} (hn : 3 ≤ n) :
    (starPlusEdgeGraph n).neighborFinset ⟨2, by omega⟩ =
      {⟨0, by omega⟩, ⟨1, by omega⟩} := by
  ext v
  simp only [mem_neighborFinset, starPlusEdgeGraph_adj, Finset.mem_insert, Finset.mem_singleton,
    ne_eq, Fin.ext_iff]
  grind

/-- Every leaf vertex `v` with `3 ≤ v.val` in `starPlusEdgeGraph n` has unique neighbor `0`. -/
theorem neighborFinset_starPlusEdgeGraph_of_three_le {n : ℕ} {v : Fin n} (hv : 3 ≤ v.val) :
    (starPlusEdgeGraph n).neighborFinset v = {⟨0, by omega⟩} := by
  ext w
  simp only [mem_neighborFinset, starPlusEdgeGraph_adj, Finset.mem_singleton, ne_eq, Fin.ext_iff]
  omega

/-- For `1 ≤ n`, the center vertex `0` of `starPlusEdgeGraph n` has degree `n - 1`. -/
theorem degree_starPlusEdgeGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    (starPlusEdgeGraph n).degree ⟨0, by omega⟩ = n - 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_starPlusEdgeGraph_zero hn,
    Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

/-- For `3 ≤ n`, vertex `1` of `starPlusEdgeGraph n` has degree `2`. -/
theorem degree_starPlusEdgeGraph_one {n : ℕ} (hn : 3 ≤ n) :
    (starPlusEdgeGraph n).degree ⟨1, by omega⟩ = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_starPlusEdgeGraph_one hn,
    Finset.card_pair (by simp [Fin.ext_iff])]

/-- For `3 ≤ n`, vertex `2` of `starPlusEdgeGraph n` has degree `2`. -/
theorem degree_starPlusEdgeGraph_two {n : ℕ} (hn : 3 ≤ n) :
    (starPlusEdgeGraph n).degree ⟨2, by omega⟩ = 2 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_starPlusEdgeGraph_two hn,
    Finset.card_pair (by simp [Fin.ext_iff])]

/-- Every vertex `v` with `3 ≤ v.val` in `starPlusEdgeGraph n` has degree `1`. -/
theorem degree_starPlusEdgeGraph_of_three_le {n : ℕ} {v : Fin n} (hv : 3 ≤ v.val) :
    (starPlusEdgeGraph n).degree v = 1 := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_starPlusEdgeGraph_of_three_le hv,
    Finset.card_singleton]

/-- For `3 ≤ n`, the unicyclic graph `starPlusEdgeGraph n` has exactly `n` edges. -/
theorem card_edgeFinset_starPlusEdgeGraph {n : ℕ} (hn : 3 ≤ n) :
    (starPlusEdgeGraph n).edgeFinset.card = n := by
  rw [← mul_right_inj' two_ne_zero, ← sum_degrees_eq_twice_card_edges]
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  let s : Finset (Fin n) := {v0, v1, v2}
  have h01 : v0 ≠ v1 := by simp [v0, v1, Fin.ext_iff]
  have h02 : v0 ≠ v2 := by simp [v0, v2, Fin.ext_iff]
  have h12 : v1 ≠ v2 := by simp [v1, v2, Fin.ext_iff]
  have hs : ∑ v ∈ s, (starPlusEdgeGraph n).degree v = n + 3 := by
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton, degree_starPlusEdgeGraph_zero (by omega),
      degree_starPlusEdgeGraph_one hn, degree_starPlusEdgeGraph_two hn]
    omega
  have hsc : ∑ v ∈ sᶜ, (starPlusEdgeGraph n).degree v = n - 3 := by
    have hconst : ∀ v ∈ sᶜ, (starPlusEdgeGraph n).degree v = 1 := by
      intro v hv
      simp only [s, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
        v0, v1, v2] at hv
      exact degree_starPlusEdgeGraph_of_three_le (by omega)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_compl,
      Fintype.card_fin]
    have hcard_s : s.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
    rw [hcard_s]
  have hsplit := Finset.sum_add_sum_compl s (fun v ↦ (starPlusEdgeGraph n).degree v)
  omega

/-- Separation witness: for `3 ≤ n`, `starPlusEdgeGraph n` contains the triangle `{0, 1, 2}` and is
therefore not acyclic (in contrast to `starGraph 0`, which is a tree). -/
theorem not_isAcyclic_starPlusEdgeGraph {n : ℕ} (hn : 3 ≤ n) :
    ¬ (starPlusEdgeGraph n).IsAcyclic := by
  intro hacyc
  have hfree : (starPlusEdgeGraph n).CliqueFree 3 := hacyc.cliqueFree_three
  refine hfree {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩} ?_
  rw [is3Clique_triple_iff]
  simp [Fin.ext_iff]

end StarPlusEdge

end SimpleGraph
