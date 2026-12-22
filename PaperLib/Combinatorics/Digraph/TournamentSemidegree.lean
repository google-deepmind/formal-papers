module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.RobustExpander
public import PaperLib.Combinatorics.Digraph.TournamentInversion

/-!
# Minimum-Semidegree Thresholds, Directed Cuts, and Rotational Tournaments

This module develops finiteness-free Hamiltonicity (`Digraph.IsHamiltonian`), directed cuts
(`Digraph.IsDirectedCut`), tournament subset degree-sum identities, the sharp minimum-semidegree
threshold `⌊(|V| + 2) / 4⌋` (and linear `(3 / 10) * |V|` bound) for strong connectivity and
Hamiltonicity of finite tournaments, and regular rotational tournaments
(`Digraph.rotationalTournament`) together with their disjoint-join sharpness witnesses:

1. **Universe-polymorphic Hamiltonicity and Moon–Camion equivalence**:
   `Digraph.IsHamiltonian` defined without `[Fintype V]` or `[DecidableEq V]` via a spanning
   `Digraph.IsDirectedCycle`, bridged on `[Fintype V]` to `Digraph.HasDirectedHamiltonCycle`
   (`isHamiltonian_iff_hasDirectedHamiltonCycle`), with monotonicity, isomorphism and converse
   invariance (`Iso.isHamiltonian_iff`, `isHamiltonian_reverse_iff`), strong connectivity
   (`IsHamiltonian.isStronglyConnected`), small-order obstructions, and the Moon–Camion equivalence
   `IsTournament.isHamiltonian_iff_isStronglyConnected` for `3 ≤ Fintype.card V`.
2. **Directed cuts and tournament subset degree-sum identities**:
   `Digraph.IsDirectedCut` without `[DecidableEq V]` or `[Fintype V]`, converse symmetry, exact
   characterization `not_isStronglyConnected_iff_exists_isDirectedCut` on finite vertex types, and
   tournament arc-count and outdegree/indegree sum identities over single subsets, two-part
   partitions, three-part partitions, and directed cuts.
3. **Minimum-semidegree thresholds for tournaments**:
   strong connectivity (`IsTournament.isStronglyConnected_of_div_four_le_minSemidegree`) and
   Hamiltonicity
   (`IsTournament.isHamiltonian_of_div_four_le_minSemidegree` for `2 ≤ Fintype.card V`) under
   `(Fintype.card V + 2) / 4 ≤ D.minSemidegree`, plus the `[Nonempty V]`-guarded linear criteria
   `IsTournament.isStronglyConnected_of_three_div_ten_le_minSemidegree` and
   `IsTournament.isHamiltonian_of_three_div_ten_le_minSemidegree` under
   `(3 / 10: ℝ) * Fintype.card V ≤ D.minSemidegree`.
4. **Regular rotational tournaments and sharpness of `⌊(|V| + 2) / 4⌋`**:
   `Digraph.rotationalTournament k` on `Fin (2 * k + 1)` with uniform outdegree, indegree, and
   minimum semidegree `k`, strong connectivity for all `k`, Hamiltonicity for `1 ≤ k`, degree and
   non-strong-connectivity laws for `Digraph.dijoin`, and the extremal `4 * k + 2`-vertex
   tournaments `(rotationalTournament k).dijoin (rotationalTournament k)` with
   `minSemidegree = k = ((4 * k + 2) + 2) / 4 - 1` that are neither strongly connected nor
   Hamiltonian.

### Boundary regimes
For `Fintype.card V = 1`, `(1 + 2) / 4 = 0 ≤ D.minSemidegree` holds on the `1`-vertex tournament
even though it is loopless and non-Hamiltonian, making `2 ≤ Fintype.card V` sharp in
`IsTournament.isHamiltonian_of_div_four_le_minSemidegree`. For `Fintype.card V = 2`,
`(2 + 2) / 4 = 1 ≤ D.minSemidegree` is impossible in a tournament since
`D.outDegree v + D.inDegree v = 1`. Under `sInf ∅ = 0` in `ℕ`, `[Nonempty V]` guards `IsEmpty V` in
the `(3 / 10) * |V|` criteria and forces `1 ≤ D.minSemidegree` and `3 ≤ Fintype.card V`.

## Main declarations

- `Digraph.IsHamiltonian`, `Digraph.isHamiltonian_iff_hasDirectedHamiltonCycle`,
  `Digraph.Iso.isHamiltonian_iff`, `Digraph.isHamiltonian_reverse_iff`,
  `Digraph.IsHamiltonian.isStronglyConnected`, `Digraph.not_isHamiltonian_of_isEmpty`,
  `Digraph.IsLoopless.not_isHamiltonian_of_subsingleton`,
  `Digraph.IsOriented.not_isHamiltonian_of_card_le_two`,
  `Digraph.IsTournament.not_isHamiltonian_of_card_le_two`,
  `Digraph.IsTournament.isHamiltonian_iff_isStronglyConnected`
- `Digraph.IsDirectedCut`, `Digraph.isDirectedCut_iff`, `Digraph.isDirectedCut_reverse_iff`,
  `Digraph.not_isStronglyConnected_iff_exists_isDirectedCut`,
  `Digraph.IsTournament.arcCountBetween_self_eq_choose_two`,
  `Digraph.IsTournament.sum_outDegree_eq_choose_two_add_arcCountBetween`,
  `Digraph.IsTournament.sum_inDegree_eq_choose_two_add_arcCountBetween`,
  `Digraph.IsTournament.sum_inDegree_eq_choose_two_add_arcCountBetween_three`,
  `Digraph.IsTournament.sum_outDegree_eq_choose_two_add_arcCountBetween_three`,
  `Digraph.IsTournament.sum_outDegree_eq_choose_two_of_isDirectedCut`,
  `Digraph.IsTournament.sum_inDegree_eq_choose_two_of_isDirectedCut`
- `Digraph.IsTournament.isStronglyConnected_of_div_four_le_minSemidegree`,
  `Digraph.IsTournament.isHamiltonian_of_div_four_le_minSemidegree`,
  `Digraph.IsTournament.isStronglyConnected_of_three_div_ten_le_minSemidegree`,
  `Digraph.IsTournament.isHamiltonian_of_three_div_ten_le_minSemidegree`
- `Digraph.rotationalTournament`, `Digraph.isTournament_rotationalTournament`,
  `Digraph.outDegree_rotationalTournament`, `Digraph.inDegree_rotationalTournament`,
  `Digraph.minSemidegree_rotationalTournament`, `Digraph.isHamiltonian_rotationalTournament`,
  `Digraph.dijoin_rotationalTournament_sharpness`

## References

* Zach Hunter, Teng Liu, Aleksa Milojević, Benny Sudakov, *Cyclic subsets of tournaments*,
  arXiv:2508.03634 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Universe-Polymorphic Hamiltonicity and the Moon–Camion Equivalence -/

section Hamiltonian
variable {V : Type*}

/-- A digraph `D` on an arbitrary vertex type `V` is Hamiltonian if it contains a directed cycle
`C : List V` visiting every vertex of `V`. -/
def IsHamiltonian (D : Digraph V) : Prop :=
  ∃ C : List V, D.IsDirectedCycle C ∧ ∀ v : V, v ∈ C

/-- Definitional unfolding of `Digraph.IsHamiltonian`. -/
lemma isHamiltonian_def (D : Digraph V) :
    D.IsHamiltonian = ∃ C : List V, D.IsDirectedCycle C ∧ ∀ v : V, v ∈ C := rfl

/-- Characterization of `Digraph.IsHamiltonian` by a spanning directed cycle list. -/
@[grind =] theorem isHamiltonian_iff {D : Digraph V} :
    D.IsHamiltonian ↔ ∃ C : List V, D.IsDirectedCycle C ∧ ∀ v : V, v ∈ C := .rfl

/-- Hamiltonicity is preserved under spanning subdigraph inclusion. -/
theorem IsHamiltonian.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (h : D₁.IsHamiltonian) :
    D₂.IsHamiltonian :=
  let ⟨C, hC, hmem⟩ := h
  ⟨C, hC.mono hle, hmem⟩

/-- On a finite vertex type `V`, `D.IsHamiltonian` coincides with `D.HasDirectedHamiltonCycle`. -/
@[simp, grind =] theorem isHamiltonian_iff_hasDirectedHamiltonCycle [Fintype V] {D : Digraph V} :
    D.IsHamiltonian ↔ D.HasDirectedHamiltonCycle := by
  classical
  rw [isHamiltonian_iff, ← exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle]
  refine exists_congr fun C ↦ and_congr_right fun hC ↦ ?_
  rw [← List.toFinset_card_of_nodup hC.nodup, ← Finset.card_univ]
  exact ⟨fun h ↦ congrArg Finset.card (Finset.ext fun v ↦ by simp [h v]),
    fun h v ↦ List.mem_toFinset.mp (Finset.eq_univ_of_card C.toFinset h ▸ Finset.mem_univ v)⟩

private lemma isDirectedCycle_map_iso {W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) {C : List V} (hC : D.IsDirectedCycle C) :
    E.IsDirectedCycle (C.map φ) := by
  have hne : C.map φ ≠ [] := fun h ↦ hC.ne_nil (List.map_eq_nil_iff.mp h)
  refine isDirectedCycle_iff.mpr ⟨hne, hC.nodup.map φ.injective, ?_, ?_⟩
  · rw [List.isChain_map]
    exact hC.isChain.imp fun _ _ hadj ↦ φ.map_rel_iff.mpr hadj
  · rw [List.getLast_map, List.head_map]
    exact φ.map_rel_iff.mpr hC.adj_getLast_head

private lemma isHamiltonian_of_iso {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (h : D.IsHamiltonian) : E.IsHamiltonian := by
  obtain ⟨C, hC, hmem⟩ := h
  refine ⟨C.map φ, isDirectedCycle_map_iso φ hC, fun w ↦ ?_⟩
  obtain ⟨v, rfl⟩ := φ.surjective w
  exact List.mem_map_of_mem (hmem v)

/-- Digraph isomorphisms preserve and reflect Hamiltonicity. -/
theorem Iso.isHamiltonian_iff {W : Type*} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsHamiltonian ↔ E.IsHamiltonian :=
  ⟨isHamiltonian_of_iso φ, isHamiltonian_of_iso φ.symm⟩

private lemma isDirectedCycle_reverse {D : Digraph V} {C : List V} (hC : D.IsDirectedCycle C) :
    D.reverse.IsDirectedCycle C.reverse := by
  have hne : C.reverse ≠ [] := List.reverse_ne_nil_iff.mpr hC.ne_nil
  refine isDirectedCycle_iff.mpr ⟨hne, List.nodup_reverse.mpr hC.nodup, ?_, ?_⟩
  · rw [List.isChain_reverse]
    exact hC.isChain.imp fun _ _ hadj ↦ hadj
  · rw [reverse_adj, List.head_reverse, List.getLast_reverse]
    exact hC.adj_getLast_head

/-- Arc reversal preserves and reflects Hamiltonicity. -/
@[simp] theorem isHamiltonian_reverse_iff {D : Digraph V} :
    D.reverse.IsHamiltonian ↔ D.IsHamiltonian := by
  have fwd : ∀ {G : Digraph V}, G.IsHamiltonian → G.reverse.IsHamiltonian := by
    rintro _ ⟨C, hC, hmem⟩
    exact ⟨C.reverse, isDirectedCycle_reverse hC, fun v ↦ List.mem_reverse.mpr (hmem v)⟩
  exact ⟨fun h ↦ by simpa only [reverse_reverse] using fwd h, fwd⟩

private lemma reflTransGen_getElem_of_isChain {D : Digraph V} {L : List V}
    (hL : L.IsChain D.Adj) :
    ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j →
      ReflTransGen D.Adj (L[i]'hi) (L[j]'hj) := by
  intro i j hi hj hij
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact .refl
  | succ d ih =>
    have hmid : i + d < L.length := by omega
    exact (ih hmid (Nat.le_add_right i d)).tail
      (List.isChain_iff_getElem.mp hL (i + d) (by omega))

/-- Every Hamiltonian digraph is strongly connected. -/
theorem IsHamiltonian.isStronglyConnected {D : Digraph V} (h : D.IsHamiltonian) :
    D.IsStronglyConnected := by
  rw [isStronglyConnected_iff_forall_reflTransGen]
  obtain ⟨C, hC, hmem⟩ := h
  have hCC : (C ++ C).IsChain D.Adj := by
    refine List.isChain_append.mpr ⟨hC.isChain, hC.isChain, fun x hx y hy ↦ ?_⟩
    rw [List.getLast?_eq_some_getLast hC.ne_nil, Option.mem_def, Option.some.injEq] at hx
    rw [List.head?_eq_some_head hC.ne_nil, Option.mem_def, Option.some.injEq] at hy
    rw [← hx, ← hy]
    exact hC.adj_getLast_head
  intro u v
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hmem u)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (hmem v)
  have hi' : i < (C ++ C).length := by rw [List.length_append]; omega
  have hj' : C.length + j < (C ++ C).length := by rw [List.length_append]; omega
  have hwalk := reflTransGen_getElem_of_isChain hCC hi' hj' (by omega)
  have h1 : (C ++ C)[i]'hi' = C[i]'hi := List.getElem_append_left hi
  have h2 : (C ++ C)[C.length + j]'hj' = C[j]'hj := by
    rw [List.getElem_append_right (Nat.le_add_right C.length j)]
    simp only [Nat.add_sub_cancel_left]
  rwa [h1, h2] at hwalk

/-- No digraph on an empty vertex type is Hamiltonian. -/
theorem not_isHamiltonian_of_isEmpty [IsEmpty V] (D : Digraph V) : ¬ D.IsHamiltonian := by
  rintro ⟨C, hC, -⟩
  exact isEmptyElim (C.head hC.ne_nil)

/-- In a loopless digraph on a subsingleton vertex type, no Hamiltonian directed cycle exists. -/
theorem IsLoopless.not_isHamiltonian_of_subsingleton [Subsingleton V] {D : Digraph V}
    (hD : D.IsLoopless) : ¬ D.IsHamiltonian := by
  rintro ⟨C, hC, -⟩
  have hlen := hC.two_le_length_of_isLoopless hD
  rcases C with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact absurd rfl hC.ne_nil
  · simp at hlen
  · exact (List.nodup_cons.mp hC.nodup).1 (Subsingleton.elim a b ▸ List.mem_cons_self)

/-- No oriented (asymmetric) digraph on at most `2` vertices is Hamiltonian. -/
theorem IsOriented.not_isHamiltonian_of_card_le_two [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) (hcard : Fintype.card V ≤ 2) : ¬ D.IsHamiltonian := by
  intro hham
  obtain ⟨C, hC, hlen⟩ :=
    exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mpr
      (isHamiltonian_iff_hasDirectedHamiltonCycle.mp hham)
  have hge2 : 2 ≤ C.length := hC.two_le_length_of_isLoopless hD.isLoopless
  have heq2 : C.length = 2 := by omega
  rcases C with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · simp at heq2
  · simp at heq2
  · have hab : D.Adj a b := (List.isChain_cons_cons.mp hC.isChain).1
    have hba : D.Adj b a := hC.adj_getLast_head
    exact hD.not_adj_symm hab hba
  · simp at heq2

/-- No tournament on at most `2` vertices is Hamiltonian. -/
theorem IsTournament.not_isHamiltonian_of_card_le_two [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hcard : Fintype.card V ≤ 2) : ¬ D.IsHamiltonian :=
  hD.isOriented.not_isHamiltonian_of_card_le_two hcard

/-- **Moon–Camion theorem (`IsHamiltonian` form)**: a finite tournament `D` with
`3 ≤ Fintype.card V` is Hamiltonian if and only if it is strongly connected. -/
theorem IsTournament.isHamiltonian_iff_isStronglyConnected [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hcard : 3 ≤ Fintype.card V) :
    D.IsHamiltonian ↔ D.IsStronglyConnected := by
  refine ⟨IsHamiltonian.isStronglyConnected, fun hstrong ↦ ?_⟩
  obtain ⟨v, c, hc, hlen⟩ :=
    (hD.isStronglyConnected_iff_exists_hamiltonian_cycle hcard).mp
      (D.isStronglyConnected_iff_quiver.mp hstrong)
  have hhead : c.vertices.head? = some v := @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ v v c
  have hlast : c.vertices.getLast? = some v := c.vertices_getLast?
  have hvlen : c.vertices.length = Fintype.card V + 1 :=
    (@Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v v c).trans (congrArg (· + 1) hlen)
  have hchain : c.vertices.IsChain D.Adj := isChain_vertices c
  have hnd_tail : c.vertices.tail.Nodup := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).2
  rcases hcv : c.vertices with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · simp [hcv] at hvlen
  · simp [hcv] at hvlen; omega
  · rw [hcv] at hhead hlast hvlen hchain hnd_tail
    have hxv : x = v := Option.some.inj hhead
    subst hxv
    have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
    have hlast_eq : (y :: ys).getLast hne = x := by
      simpa [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne] using hlast
    have hxy : D.Adj x y ∧ (y :: ys).IsChain D.Adj := List.isChain_cons_cons.mp hchain
    have hC : D.IsDirectedCycle (y :: ys) :=
      isDirectedCycle_iff.mpr ⟨hne, hnd_tail, hxy.2, by rw [hlast_eq]; exact hxy.1⟩
    exact isHamiltonian_iff_hasDirectedHamiltonCycle.mpr
      (hC.hasDirectedHamiltonCycle_of_length_eq_card (by simp at hvlen; omega))

end Hamiltonian

/-! ### 2. Directed Cuts and Tournament Subset Degree-Sum Identities -/

section DirectedCutAndDegreeSums
variable {V : Type*}

/-- The number of directed arcs from `A` to `B` is zero if and only if no `u ∈ A` is adjacent to
any `v ∈ B`. -/
theorem arcCountBetween_eq_zero_iff {D : Digraph V} {A B : Finset V} :
    D.arcCountBetween A B = 0 ↔ ∀ u ∈ A, ∀ v ∈ B, ¬ D.Adj u v := by
  classical
  rw [arcCountBetween_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
  refine ⟨fun h u hu v hv ↦ @h (u, v) (mem_product.mpr ⟨hu, hv⟩), fun h p hp ↦ ?_⟩
  rcases mem_product.mp hp with ⟨hu, hv⟩
  exact h p.1 hu p.2 hv

/-- An ordered pair `(A, B)` of nonempty disjoint finite subsets partitioning `V` is a **directed
cut** of `D` if `D` has no directed arc from `B` to `A` (`D.arcCountBetween B A = 0`). -/
def IsDirectedCut (D : Digraph V) (A B : Finset V) : Prop :=
  A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ (A : Set V) ∪ (B : Set V) = Set.univ ∧
    D.arcCountBetween B A = 0

/-- Definitional unfolding of `Digraph.IsDirectedCut`. -/
lemma isDirectedCut_def (D : Digraph V) (A B : Finset V) :
    D.IsDirectedCut A B =
      (A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ (A : Set V) ∪ (B : Set V) = Set.univ ∧
        D.arcCountBetween B A = 0) := rfl

/-- Characterization of `Digraph.IsDirectedCut`. -/
@[simp, grind =] theorem isDirectedCut_iff {D : Digraph V} {A B : Finset V} :
    D.IsDirectedCut A B ↔
      A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ (A : Set V) ∪ (B : Set V) = Set.univ ∧
        D.arcCountBetween B A = 0 := .rfl

/-- `(A, B)` is a directed cut of `D.reverse` if and only if `(B, A)` is a directed cut of `D`. -/
theorem isDirectedCut_reverse_iff {D : Digraph V} {A B : Finset V} :
    D.reverse.IsDirectedCut A B ↔ D.IsDirectedCut B A := by
  rw [isDirectedCut_iff, isDirectedCut_iff, arcCountBetween_reverse, disjoint_comm,
    Set.union_comm]
  tauto

/-- A digraph admitting a directed cut `(A, B)` is not strongly connected. -/
theorem IsDirectedCut.not_isStronglyConnected {D : Digraph V} {A B : Finset V}
    (hcut : D.IsDirectedCut A B) : ¬ D.IsStronglyConnected := by
  rcases hcut with ⟨⟨a, ha⟩, hB, hdisj, huniv, hzero⟩
  intro hstrong
  have hBne : (B : Set V).Nonempty := hB
  have hBnu : (B : Set V) ≠ Set.univ := fun heq ↦
    Finset.disjoint_left.mp hdisj ha (Finset.mem_coe.mp (heq ▸ Set.mem_univ a))
  obtain ⟨u, huB, v, hvB, huv⟩ := hstrong.exists_adj_mem_notMem hBne hBnu
  have hv_mem : v ∈ (A : Set V) ∪ (B : Set V) := huniv ▸ Set.mem_univ v
  have hvA : v ∈ A := Finset.mem_coe.mp (hv_mem.resolve_right hvB)
  exact arcCountBetween_eq_zero_iff.mp hzero u (Finset.mem_coe.mp huB) v hvA huv

/-- On a finite vertex type `V`, the two parts of a directed cut satisfy
`A.card + B.card = Fintype.card V`. -/
theorem IsDirectedCut.card_add_card_eq [Fintype V] {D : Digraph V} {A B : Finset V}
    (hcut : D.IsDirectedCut A B) : A.card + B.card = Fintype.card V := by
  classical
  have hunion : A ∪ B = (univ : Finset V) :=
    Finset.coe_inj.mp (by rw [coe_union, hcut.2.2.2.1, coe_univ])
  rw [← card_union_of_disjoint hcut.2.2.1, hunion, card_univ]

/-- On a finite vertex type `V`, a digraph fails to be strongly connected if and only if it admits
a directed cut `(A, B)`. -/
theorem not_isStronglyConnected_iff_exists_isDirectedCut [Finite V] {D : Digraph V} :
    ¬ D.IsStronglyConnected ↔ ∃ A B : Finset V, D.IsDirectedCut A B := by
  cases nonempty_fintype V
  refine ⟨fun hnot ↦ ?_, fun ⟨_, _, hcut⟩ ↦ hcut.not_isStronglyConnected⟩
  classical
  rw [isStronglyConnected_iff_forall_reflTransGen] at hnot
  push Not at hnot
  obtain ⟨x, y, hxy⟩ := hnot
  let B : Finset V := univ.filter fun z ↦ ReflTransGen D.Adj x z
  let A : Finset V := univ.filter fun z ↦ ¬ ReflTransGen D.Adj x z
  refine ⟨A, B, ⟨y, mem_filter.mpr ⟨mem_univ y, hxy⟩⟩,
    ⟨x, mem_filter.mpr ⟨mem_univ x, .refl⟩⟩,
    disjoint_filter.mpr fun _ _ hnotR hR ↦ hnotR hR, ?_, ?_⟩
  · ext z
    simp only [Set.mem_union, mem_coe, A, B, mem_filter, mem_univ, true_and, Set.mem_univ,
      iff_true]
    exact (Classical.em (ReflTransGen D.Adj x z)).symm
  · refine arcCountBetween_eq_zero_iff.mpr fun u huB v hvA huv ↦ ?_
    exact (mem_filter.mp hvA).2 ((mem_filter.mp huB).2.tail huv)

/-- On a finite vertex type `V`, a digraph is strongly connected if and only if it admits no
directed cut. -/
theorem isStronglyConnected_iff_not_exists_isDirectedCut [Finite V] {D : Digraph V} :
    D.IsStronglyConnected ↔ ¬ ∃ A B : Finset V, D.IsDirectedCut A B := by
  rw [← not_iff_not, Classical.not_not]
  exact not_isStronglyConnected_iff_exists_isDirectedCut

private lemma card_filter_prod_swap_adj (D : Digraph V) [DecidableRel D.Adj] (A B : Finset V) :
    #{p ∈ B ×ˢ A | D.Adj p.1 p.2} = #{p ∈ A ×ˢ B | D.Adj p.2 p.1} :=
  Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ by
      simp only [mem_filter, mem_product] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
    (fun _ _ _ _ hEq ↦ Prod.swap_injective hEq)
    (fun p hp ↦ by
      simp only [mem_filter, mem_product] at hp
      exact ⟨p.swap, mem_filter.mpr ⟨mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2⟩, by simp⟩)

/-- In any tournament `D`, the number of directed arcs with both endpoints in `A : Finset V` equals
`A.card.choose 2`. -/
theorem IsTournament.arcCountBetween_self_eq_choose_two {D : Digraph V} (hD : D.IsTournament)
    (A : Finset V) : D.arcCountBetween A A = A.card.choose 2 := by
  classical
  have htwo : 2 * D.arcCountBetween A A = #A * (#A - 1) := by
    rw [arcCountBetween_eq_card_filter, two_mul]
    conv_lhs => rhs; rw [card_filter_prod_swap_adj D A A]
    have hdisj : Disjoint ((A ×ˢ A).filter fun p ↦ D.Adj p.1 p.2)
        ((A ×ˢ A).filter fun p ↦ D.Adj p.2 p.1) :=
      disjoint_filter.mpr fun _ _ h1 h2 ↦ hD.isOriented.not_adj_symm h1 h2
    rw [← card_union_of_disjoint hdisj]
    have heq : ((A ×ˢ A).filter fun p ↦ D.Adj p.1 p.2) ∪
        ((A ×ˢ A).filter fun p ↦ D.Adj p.2 p.1) = A.offDiag := by
      ext p
      simp only [mem_union, mem_filter, mem_product, mem_offDiag]
      refine ⟨fun hp ↦ ?_, fun ⟨h1, h2, hne⟩ ↦ ?_⟩
      · rcases hp with ⟨⟨h1, h2⟩, hadj⟩ | ⟨⟨h1, h2⟩, hadj⟩
        exacts [⟨h1, h2, hD.isLoopless.ne_of_adj hadj⟩,
          ⟨h1, h2, (hD.isLoopless.ne_of_adj hadj).symm⟩]
      · exact (hD.adj_or_adj hne).imp (fun h ↦ ⟨⟨h1, h2⟩, h⟩) (fun h ↦ ⟨⟨h1, h2⟩, h⟩)
    rw [heq, offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  have hchoose : 2 * (#A).choose 2 = #A * (#A - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self #A)
  omega

/-- Between any two disjoint finite subsets `A` and `B` of a tournament `D`, the total number of
crossing arcs in both directions equals `A.card * B.card`. -/
theorem IsTournament.arcCountBetween_add_symm_eq_mul {D : Digraph V} (hD : D.IsTournament)
    {A B : Finset V} (hdisj : Disjoint A B) :
    D.arcCountBetween A B + D.arcCountBetween B A = A.card * B.card := by
  classical
  rw [arcCountBetween_eq_card_filter, arcCountBetween_eq_card_filter,
    card_filter_prod_swap_adj D A B]
  have hdisj' : Disjoint ((A ×ˢ B).filter fun p ↦ D.Adj p.1 p.2)
      ((A ×ˢ B).filter fun p ↦ D.Adj p.2 p.1) :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ hD.isOriented.not_adj_symm h1 h2
  rw [← card_union_of_disjoint hdisj']
  have heq : ((A ×ˢ B).filter fun p ↦ D.Adj p.1 p.2) ∪
      ((A ×ˢ B).filter fun p ↦ D.Adj p.2 p.1) = A ×ˢ B := by
    ext p
    simp only [mem_union, mem_filter, mem_product]
    refine ⟨fun hp ↦ hp.elim And.left And.left, fun ⟨h1, h2⟩ ↦ ?_⟩
    have hne : p.1 ≠ p.2 := fun heq ↦ Finset.disjoint_left.mp hdisj h1 (heq ▸ h2)
    exact (hD.adj_or_adj hne).imp (fun h ↦ ⟨⟨h1, h2⟩, h⟩) (fun h ↦ ⟨⟨h1, h2⟩, h⟩)
  rw [heq, card_product]

private lemma arcCountBetween_union_left_disjoint [DecidableEq V] (D : Digraph V) {A₁ A₂ : Finset V}
    (h : Disjoint A₁ A₂) (B : Finset V) :
    D.arcCountBetween (A₁ ∪ A₂) B = D.arcCountBetween A₁ B + D.arcCountBetween A₂ B := by
  simp only [arcCountBetween_eq_sum_outNeighbor, sum_union h]

private lemma arcCountBetween_union_right_disjoint [DecidableEq V] (D : Digraph V) (A : Finset V)
    {B₁ B₂ : Finset V} (h : Disjoint B₁ B₂) :
    D.arcCountBetween A (B₁ ∪ B₂) = D.arcCountBetween A B₁ + D.arcCountBetween A B₂ := by
  simp only [arcCountBetween_eq_sum_inNeighbor, sum_union h]

/-- In a finite tournament `D` partitioned into disjoint subsets `A` and `B`, the sum of outdegrees
over `A` equals `A.card.choose 2 + D.arcCountBetween A B`. -/
theorem IsTournament.sum_outDegree_eq_choose_two_add_arcCountBetween [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {A B : Finset V} (hdisj : Disjoint A B)
    (huniv : (A : Set V) ∪ (B : Set V) = Set.univ) :
    ∑ v ∈ A, D.outDegree v = A.card.choose 2 + D.arcCountBetween A B := by
  classical
  have hunion : A ∪ B = (univ : Finset V) :=
    Finset.coe_inj.mp (by rw [coe_union, huniv, coe_univ])
  rw [← arcCountBetween_univ_right, ← hunion, arcCountBetween_union_right_disjoint D A hdisj,
    hD.arcCountBetween_self_eq_choose_two A]

/-- In a finite tournament `D` partitioned into disjoint subsets `A` and `B`, the sum of indegrees
over `A` equals `A.card.choose 2 + D.arcCountBetween B A`. -/
theorem IsTournament.sum_inDegree_eq_choose_two_add_arcCountBetween [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {A B : Finset V} (hdisj : Disjoint A B)
    (huniv : (A : Set V) ∪ (B : Set V) = Set.univ) :
    ∑ v ∈ A, D.inDegree v = A.card.choose 2 + D.arcCountBetween B A := by
  classical
  have hunion : A ∪ B = (univ : Finset V) :=
    Finset.coe_inj.mp (by rw [coe_union, huniv, coe_univ])
  rw [← arcCountBetween_univ_left, ← hunion, arcCountBetween_union_left_disjoint D hdisj A,
    hD.arcCountBetween_self_eq_choose_two A]

/-- In a finite tournament `D` partitioned into pairwise disjoint subsets `A`, `B`, and `X`, the
sum of indegrees over `A` equals
`A.card.choose 2 + D.arcCountBetween B A + D.arcCountBetween X A`. -/
theorem IsTournament.sum_inDegree_eq_choose_two_add_arcCountBetween_three [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) {A B X : Finset V} (hAB : Disjoint A B)
    (hAX : Disjoint A X) (hBX : Disjoint B X)
    (huniv : (A : Set V) ∪ (B : Set V) ∪ (X : Set V) = Set.univ) :
    ∑ v ∈ A, D.inDegree v =
      A.card.choose 2 + D.arcCountBetween B A + D.arcCountBetween X A := by
  classical
  have hunion : A ∪ B ∪ X = (univ : Finset V) :=
    Finset.coe_inj.mp (by rw [coe_union, coe_union, huniv, coe_univ])
  rw [← arcCountBetween_univ_left, ← hunion,
    arcCountBetween_union_left_disjoint D (disjoint_union_left.mpr ⟨hAX, hBX⟩) A,
    arcCountBetween_union_left_disjoint D hAB A, hD.arcCountBetween_self_eq_choose_two A]

/-- In a finite tournament `D` partitioned into pairwise disjoint subsets `A`, `B`, and `X`, the
sum of outdegrees over `B` equals
`B.card.choose 2 + D.arcCountBetween B A + D.arcCountBetween B X`. -/
theorem IsTournament.sum_outDegree_eq_choose_two_add_arcCountBetween_three [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) {A B X : Finset V} (hAB : Disjoint A B)
    (hAX : Disjoint A X) (hBX : Disjoint B X)
    (huniv : (A : Set V) ∪ (B : Set V) ∪ (X : Set V) = Set.univ) :
    ∑ v ∈ B, D.outDegree v =
      B.card.choose 2 + D.arcCountBetween B A + D.arcCountBetween B X := by
  classical
  have hunion : B ∪ A ∪ X = (univ : Finset V) :=
    Finset.coe_inj.mp (by rw [coe_union, coe_union, Set.union_comm (B : Set V), huniv, coe_univ])
  rw [← arcCountBetween_univ_right, ← hunion,
    arcCountBetween_union_right_disjoint D B (disjoint_union_left.mpr ⟨hBX, hAX⟩),
    arcCountBetween_union_right_disjoint D B hAB.symm, hD.arcCountBetween_self_eq_choose_two B]

/-- Across a directed cut `(A, B)` of a tournament `D`, all `A.card * B.card` crossing arcs point
from `A` to `B`. -/
theorem IsTournament.arcCountBetween_eq_mul_of_isDirectedCut {D : Digraph V} (hD : D.IsTournament)
    {A B : Finset V} (hcut : D.IsDirectedCut A B) :
    D.arcCountBetween A B = A.card * B.card := by
  have hsum := hD.arcCountBetween_add_symm_eq_mul hcut.2.2.1
  rw [hcut.2.2.2.2, add_zero] at hsum
  exact hsum

/-- Across a directed cut `(A, B)` of a finite tournament `D`, the sum of outdegrees over `B`
equals `B.card.choose 2`. -/
theorem IsTournament.sum_outDegree_eq_choose_two_of_isDirectedCut [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {A B : Finset V} (hcut : D.IsDirectedCut A B) :
    ∑ v ∈ B, D.outDegree v = B.card.choose 2 := by
  have hsum := hD.sum_outDegree_eq_choose_two_add_arcCountBetween hcut.2.2.1.symm
    (Set.union_comm (B : Set V) (A : Set V) ▸ hcut.2.2.2.1)
  rw [hcut.2.2.2.2, add_zero] at hsum
  exact hsum

/-- Across a directed cut `(A, B)` of a finite tournament `D`, the sum of indegrees over `A`
equals `A.card.choose 2`. -/
theorem IsTournament.sum_inDegree_eq_choose_two_of_isDirectedCut [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {A B : Finset V} (hcut : D.IsDirectedCut A B) :
    ∑ v ∈ A, D.inDegree v = A.card.choose 2 := by
  have hsum := hD.sum_inDegree_eq_choose_two_add_arcCountBetween hcut.2.2.1 hcut.2.2.2.1
  rw [hcut.2.2.2.2, add_zero] at hsum
  exact hsum

end DirectedCutAndDegreeSums

/-! ### 3. Folklore Minimum-Semidegree Thresholds for Tournaments -/

section SemidegreeThresholds
variable {V : Type*}

private lemma two_mul_add_one_le_of_mul_le_choose_two {c m : ℕ} (hc : 1 ≤ c)
    (hle : c * m ≤ c.choose 2) : 2 * m + 1 ≤ c := by
  have hchoose : 2 * c.choose 2 = c * (c - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self c)
  have hmul : c * (2 * m) ≤ c * (c - 1) := by
    calc
      c * (2 * m) = 2 * (c * m) := Nat.mul_left_comm c 2 m
      _ ≤ 2 * c.choose 2 := Nat.mul_le_mul_left 2 hle
      _ = c * (c - 1) := hchoose
  have hcancel : 2 * m ≤ c - 1 := Nat.le_of_mul_le_mul_left hmul hc
  omega

/-- Every finite tournament `D` satisfying `(Fintype.card V + 2) / 4 ≤ D.minSemidegree` is
strongly connected. -/
theorem IsTournament.isStronglyConnected_of_div_four_le_minSemidegree [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hdeg : (Fintype.card V + 2) / 4 ≤ D.minSemidegree) :
    D.IsStronglyConnected := by
  by_contra hnot
  obtain ⟨A, B, hcut⟩ := not_isStronglyConnected_iff_exists_isDirectedCut.mp hnot
  have hBsum : B.card * D.minSemidegree ≤ B.card.choose 2 := by
    calc
      B.card * D.minSemidegree = ∑ _v ∈ B, D.minSemidegree := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ B, D.outDegree v := sum_le_sum fun v _ ↦ D.minSemidegree_le_outDegree v
      _ = B.card.choose 2 := hD.sum_outDegree_eq_choose_two_of_isDirectedCut hcut
  have hAsum : A.card * D.minSemidegree ≤ A.card.choose 2 := by
    calc
      A.card * D.minSemidegree = ∑ _v ∈ A, D.minSemidegree := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ A, D.inDegree v := sum_le_sum fun v _ ↦ D.minSemidegree_le_inDegree v
      _ = A.card.choose 2 := hD.sum_inDegree_eq_choose_two_of_isDirectedCut hcut
  have hBcard : 2 * D.minSemidegree + 1 ≤ B.card :=
    two_mul_add_one_le_of_mul_le_choose_two hcut.2.1.card_pos hBsum
  have hAcard : 2 * D.minSemidegree + 1 ≤ A.card :=
    two_mul_add_one_le_of_mul_le_choose_two hcut.1.card_pos hAsum
  have hpart : A.card + B.card = Fintype.card V := hcut.card_add_card_eq
  omega

/-- Every finite tournament `D` on `2 ≤ Fintype.card V` vertices with
`(Fintype.card V + 2) / 4 ≤ D.minSemidegree` is Hamiltonian. -/
theorem IsTournament.isHamiltonian_of_div_four_le_minSemidegree [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) (hcard : 2 ≤ Fintype.card V)
    (hdeg : (Fintype.card V + 2) / 4 ≤ D.minSemidegree) :
    D.IsHamiltonian := by
  have hcard3 : 3 ≤ Fintype.card V := by
    by_contra hlt3
    have heq2 : Fintype.card V = 2 := by omega
    obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hout : D.minSemidegree ≤ D.outDegree v := D.minSemidegree_le_outDegree v
    have hin : D.minSemidegree ≤ D.inDegree v := D.minSemidegree_le_inDegree v
    have hsum : D.outDegree v + D.inDegree v = Fintype.card V - 1 := hD.outDegree_add_inDegree v
    omega
  exact (hD.isHamiltonian_iff_isStronglyConnected hcard3).mpr
    (hD.isStronglyConnected_of_div_four_le_minSemidegree hdeg)

/-- Every finite nonempty tournament `D` satisfying
`(3 / 10 : ℝ) * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ)` is Hamiltonian. -/
theorem IsTournament.isHamiltonian_of_three_div_ten_le_minSemidegree [Fintype V] [Nonempty V]
    {D : Digraph V} (hD : D.IsTournament)
    (hdeg : (3 / 10 : ℝ) * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ)) :
    D.IsHamiltonian := by
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hnat : 3 * Fintype.card V ≤ 10 * D.minSemidegree := by
    exact_mod_cast (show (3 : ℝ) * (Fintype.card V : ℝ) ≤ 10 * (D.minSemidegree : ℝ) by linarith)
  obtain ⟨v⟩ := ‹Nonempty V›
  have hout : D.minSemidegree ≤ D.outDegree v := D.minSemidegree_le_outDegree v
  have hin : D.minSemidegree ≤ D.inDegree v := D.minSemidegree_le_inDegree v
  have hsum : D.outDegree v + D.inDegree v = Fintype.card V - 1 := hD.outDegree_add_inDegree v
  exact hD.isHamiltonian_of_div_four_le_minSemidegree (by omega) (by omega)

/-- Every finite nonempty tournament `D` satisfying
`(3 / 10 : ℝ) * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ)` is strongly connected. -/
theorem IsTournament.isStronglyConnected_of_three_div_ten_le_minSemidegree [Fintype V]
    [Nonempty V] {D : Digraph V} (hD : D.IsTournament)
    (hdeg : (3 / 10 : ℝ) * (Fintype.card V : ℝ) ≤ (D.minSemidegree : ℝ)) :
    D.IsStronglyConnected :=
  (hD.isHamiltonian_of_three_div_ten_le_minSemidegree hdeg).isStronglyConnected

end SemidegreeThresholds

/-! ### 4. Regular Rotational Tournaments and Disjoint-Join Sharpness Witnesses -/

section RotationalTournamentAndSharpness

/-- The regular rotational (circulant) tournament on `Fin (2 * k + 1)`, with a directed arc
`(u, v)` whenever `u ≠ v` and `(v.val + (2 * k + 1) - u.val) % (2 * k + 1) ≤ k`. -/
def rotationalTournament (k : ℕ) : Digraph (Fin (2 * k + 1)) where
  Adj u v := u ≠ v ∧ (v.val + (2 * k + 1) - u.val) % (2 * k + 1) ≤ k

/-- Definitional unfolding of `Digraph.rotationalTournament`. -/
lemma rotationalTournament_def (k : ℕ) :
    rotationalTournament k =
      ⟨fun u v ↦ u ≠ v ∧ (v.val + (2 * k + 1) - u.val) % (2 * k + 1) ≤ k⟩ := rfl

/-- Adjacency characterization for `Digraph.rotationalTournament`. -/
@[simp, grind =] theorem rotationalTournament_adj (k : ℕ) (u v : Fin (2 * k + 1)) :
    (rotationalTournament k).Adj u v ↔
      u ≠ v ∧ (v.val + (2 * k + 1) - u.val) % (2 * k + 1) ≤ k := .rfl

/-- Decidable adjacency instance for `Digraph.rotationalTournament`. -/
instance instDecidableRelRotationalTournamentAdj (k : ℕ) :
    DecidableRel (rotationalTournament k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ (v.val + (2 * k + 1) - u.val) % (2 * k + 1) ≤ k))

private lemma mod_dist_pos_and_add_symm {k : ℕ} {u v : Fin (2 * k + 1)} (hne : u ≠ v) :
    1 ≤ (v.val + (2 * k + 1) - u.val) % (2 * k + 1) ∧
      (v.val + (2 * k + 1) - u.val) % (2 * k + 1) +
        (u.val + (2 * k + 1) - v.val) % (2 * k + 1) = 2 * k + 1 := by
  have hval_ne : u.val ≠ v.val := fun h ↦ hne (Fin.ext h)
  by_cases hlt : u.val < v.val
  · have h1 : (v.val + (2 * k + 1) - u.val) % (2 * k + 1) = v.val - u.val := by
      rw [show v.val + (2 * k + 1) - u.val = (v.val - u.val) + (2 * k + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (u.val + (2 * k + 1) - v.val) % (2 * k + 1) = u.val + (2 * k + 1) - v.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]
    omega
  · have hgt : v.val < u.val := by omega
    have h1 : (v.val + (2 * k + 1) - u.val) % (2 * k + 1) = v.val + (2 * k + 1) - u.val :=
      Nat.mod_eq_of_lt (by omega)
    have h2 : (u.val + (2 * k + 1) - v.val) % (2 * k + 1) = u.val - v.val := by
      rw [show u.val + (2 * k + 1) - v.val = (u.val - v.val) + (2 * k + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, h2]
    omega

/-- For every `k : ℕ`, `rotationalTournament k` is a tournament on `Fin (2 * k + 1)`. -/
theorem isTournament_rotationalTournament (k : ℕ) : (rotationalTournament k).IsTournament := by
  rw [isTournament_iff_isLoopless_and_forall_ne, isLoopless_iff]
  refine ⟨fun u hu ↦ hu.1 rfl, fun u v hne ↦ ?_⟩
  have hsum := (mod_dist_pos_and_add_symm hne).2
  rw [rotationalTournament_adj, rotationalTournament_adj]
  exact ⟨fun ⟨_, h1⟩ ⟨_, h2⟩ ↦ by omega, fun hnot ↦ ⟨hne, by
    by_contra hgt; exact hnot ⟨hne.symm, by omega⟩⟩⟩

private lemma mod_dist_shift (k : ℕ) (v : Fin (2 * k + 1)) (s : ℕ) (hs1 : 1 ≤ s)
    (hsk : s ≤ k) :
    (((v.val + s) % (2 * k + 1)) + (2 * k + 1) - v.val) % (2 * k + 1) = s := by
  by_cases hlt : v.val + s < 2 * k + 1
  · rw [Nat.mod_eq_of_lt hlt, show v.val + s + (2 * k + 1) - v.val = s + (2 * k + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · have hsub : (v.val + s) % (2 * k + 1) = v.val + s - (2 * k + 1) := by
      conv_lhs => rw [show v.val + s = (v.val + s - (2 * k + 1)) + (2 * k + 1) by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub, show v.val + s - (2 * k + 1) + (2 * k + 1) - v.val = s by omega,
      Nat.mod_eq_of_lt (by omega)]

/-- Every vertex of `rotationalTournament k` has outdegree `k`. -/
@[simp] theorem outDegree_rotationalTournament (k : ℕ) (v : Fin (2 * k + 1)) :
    (rotationalTournament k).outDegree v = k := by
  rw [outDegree_eq_card_filter]
  suffices hbij : #(univ : Finset (Fin k)) =
      #{w : Fin (2 * k + 1) | (rotationalTournament k).Adj v w} by
    rw [← hbij, card_univ, Fintype.card_fin]
  refine Finset.card_bij
    (fun (i : Fin k) _ ↦ ⟨(v.val + (i.val + 1)) % (2 * k + 1), Nat.mod_lt _ (by omega)⟩)
    (fun i _ ↦ ?_) (fun i₁ _ i₂ _ hEq ↦ ?_) (fun w hw ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and, rotationalTournament_adj]
    have hdist := mod_dist_shift k v (i.val + 1) (by omega) (by omega)
    refine ⟨fun hEq ↦ ?_, by omega⟩
    have h0 : (v.val + (2 * k + 1) - v.val) % (2 * k + 1) = 0 := by
      rw [Nat.add_sub_cancel_left, Nat.mod_self]
    have hEq' : v.val = (v.val + (i.val + 1)) % (2 * k + 1) := congrArg Fin.val hEq
    rw [← hEq', h0] at hdist
    omega
  · have hd₁ := mod_dist_shift k v (i₁.val + 1) (by omega) (by omega)
    have hd₂ := mod_dist_shift k v (i₂.val + 1) (by omega) (by omega)
    have hval := congrArg Fin.val hEq
    dsimp only at hval
    rw [hval] at hd₁
    exact Fin.ext (by omega)
  · simp only [mem_filter, mem_univ, true_and, rotationalTournament_adj] at hw
    have hd_pos : 1 ≤ (w.val + (2 * k + 1) - v.val) % (2 * k + 1) :=
      (mod_dist_pos_and_add_symm hw.1).1
    set d := (w.val + (2 * k + 1) - v.val) % (2 * k + 1)
    refine ⟨⟨d - 1, by omega⟩, mem_univ _, Fin.ext ?_⟩
    dsimp only
    rw [show d - 1 + 1 = d by omega]
    by_cases hlt : v.val < w.val
    · have hd_eq : d = w.val - v.val := by
        dsimp only [d]
        rw [show w.val + (2 * k + 1) - v.val = (w.val - v.val) + (2 * k + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hd_eq, show v.val + (w.val - v.val) = w.val by omega, Nat.mod_eq_of_lt w.isLt]
    · have hd_eq : d = w.val + (2 * k + 1) - v.val :=
        Nat.mod_eq_of_lt (by omega)
      rw [hd_eq, show v.val + (w.val + (2 * k + 1) - v.val) = w.val + (2 * k + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt]

/-- Every vertex of `rotationalTournament k` has indegree `k`. -/
@[simp] theorem inDegree_rotationalTournament (k : ℕ) (v : Fin (2 * k + 1)) :
    (rotationalTournament k).inDegree v = k := by
  have hsum := (isTournament_rotationalTournament k).outDegree_add_inDegree v
  rw [outDegree_rotationalTournament, Fintype.card_fin] at hsum
  omega

/-- The minimum outdegree of `rotationalTournament k` is `k`. -/
@[simp] theorem minOutDegree_rotationalTournament (k : ℕ) :
    (rotationalTournament k).minOutDegree = k := by
  refine le_antisymm ?_ (le_minOutDegree_iff.mpr fun v ↦ (outDegree_rotationalTournament k v).ge)
  simpa using (rotationalTournament k).minOutDegree_le ⟨0, by omega⟩

/-- The minimum indegree of `rotationalTournament k` is `k`. -/
@[simp] theorem minInDegree_rotationalTournament (k : ℕ) :
    (rotationalTournament k).minInDegree = k := by
  refine le_antisymm ?_ (le_minInDegree_iff.mpr fun v ↦ (inDegree_rotationalTournament k v).ge)
  simpa using (rotationalTournament k).minInDegree_le ⟨0, by omega⟩

/-- The minimum semidegree of `rotationalTournament k` is `k`. -/
@[simp] theorem minSemidegree_rotationalTournament (k : ℕ) :
    (rotationalTournament k).minSemidegree = k := by
  rw [minSemidegree_def, minOutDegree_rotationalTournament, minInDegree_rotationalTournament,
    min_self]

/-- For every `k ≥ 1`, `rotationalTournament k` is Hamiltonian. -/
theorem isHamiltonian_rotationalTournament {k : ℕ} (hk : 1 ≤ k) :
    (rotationalTournament k).IsHamiltonian := by
  refine (isTournament_rotationalTournament k).isHamiltonian_of_div_four_le_minSemidegree ?_ ?_
  · rw [Fintype.card_fin]; omega
  · rw [Fintype.card_fin, minSemidegree_rotationalTournament]; omega

/-- For every `k : ℕ`, `rotationalTournament k` is strongly connected. -/
theorem isStronglyConnected_rotationalTournament (k : ℕ) :
    (rotationalTournament k).IsStronglyConnected := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [isStronglyConnected_iff_forall_reflTransGen]
    intro u v
    obtain rfl : u = v := Fin.ext (by omega)
    exact .refl
  · exact (isHamiltonian_rotationalTournament hk).isStronglyConnected

section DijoinDegreesAndCuts
variable {V W : Type*}

/-- The disjoint join `D₁.dijoin D₂` of two digraphs on nonempty vertex types is not strongly
connected. -/
theorem not_isStronglyConnected_dijoin [Nonempty V] [Nonempty W] (D₁ : Digraph V)
    (D₂ : Digraph W) : ¬ (D₁.dijoin D₂).IsStronglyConnected := by
  obtain ⟨u⟩ := ‹Nonempty V›
  obtain ⟨w⟩ := ‹Nonempty W›
  intro hstrong
  have hclosed : ∀ {x y : V ⊕ W}, ReflTransGen (D₁.dijoin D₂).Adj x y →
      x ∈ Set.range (Sum.inr : W → V ⊕ W) → y ∈ Set.range (Sum.inr : W → V ⊕ W) := by
    intro x y hxy hx
    induction hxy with
    | refl => exact hx
    | @tail a b _ hab ih =>
      obtain ⟨w', rfl⟩ := ih
      rcases b with u' | w''
      · exact False.elim ((dijoin_adj_inr_inl D₁ D₂ w' u').mp hab)
      · exact ⟨w'', rfl⟩
  obtain ⟨w', hw'⟩ := hclosed (hstrong.reflTransGen (.inr w) (.inl u)) ⟨w, rfl⟩
  exact Sum.inr_ne_inl hw'

/-- The disjoint join `D₁.dijoin D₂` of two digraphs on nonempty vertex types is not Hamiltonian. -/
theorem not_isHamiltonian_dijoin [Nonempty V] [Nonempty W] (D₁ : Digraph V) (D₂ : Digraph W) :
    ¬ (D₁.dijoin D₂).IsHamiltonian :=
  fun h ↦ not_isStronglyConnected_dijoin D₁ D₂ h.isStronglyConnected

/-- Outdegree of a left-summand vertex `Sum.inl u` in `D₁.dijoin D₂`. -/
@[simp] theorem outDegree_dijoin_inl [Fintype V] [Fintype W] (D₁ : Digraph V) (D₂ : Digraph W)
    (u : V) : (D₁.dijoin D₂).outDegree (.inl u) = D₁.outDegree u + Fintype.card W := by
  rw [outDegree_def, outDegree_def]
  have heq : (D₁.dijoin D₂).outNeighborSet (.inl u) =
      (Sum.inl '' D₁.outNeighborSet u) ∪ Set.range (Sum.inr : W → V ⊕ W) := by
    ext x
    rcases x with u' | w <;> simp
  have hdisj : Disjoint (Sum.inl '' D₁.outNeighborSet u) (Set.range (Sum.inr : W → V ⊕ W)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, hw⟩
    exact Sum.inr_ne_inl hw
  rw [heq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card]

/-- Outdegree of a right-summand vertex `Sum.inr w` in `D₁.dijoin D₂`. -/
@[simp] theorem outDegree_dijoin_inr [Fintype V] [Fintype W] (D₁ : Digraph V) (D₂ : Digraph W)
    (w : W) : (D₁.dijoin D₂).outDegree (.inr w) = D₂.outDegree w := by
  rw [outDegree_def, outDegree_def]
  have heq : (D₁.dijoin D₂).outNeighborSet (.inr w) = Sum.inr '' D₂.outNeighborSet w := by
    ext x
    rcases x with u | w' <;> simp
  rw [heq, Set.ncard_image_of_injective _ Sum.inr_injective]

/-- Indegree of a left-summand vertex `Sum.inl u` in `D₁.dijoin D₂`. -/
@[simp] theorem inDegree_dijoin_inl [Fintype V] [Fintype W] (D₁ : Digraph V) (D₂ : Digraph W)
    (u : V) : (D₁.dijoin D₂).inDegree (.inl u) = D₁.inDegree u := by
  rw [inDegree_def, inDegree_def]
  have heq : (D₁.dijoin D₂).inNeighborSet (.inl u) = Sum.inl '' D₁.inNeighborSet u := by
    ext x
    rcases x with u' | w <;> simp
  rw [heq, Set.ncard_image_of_injective _ Sum.inl_injective]

/-- Indegree of a right-summand vertex `Sum.inr w` in `D₁.dijoin D₂`. -/
@[simp] theorem inDegree_dijoin_inr [Fintype V] [Fintype W] (D₁ : Digraph V) (D₂ : Digraph W)
    (w : W) : (D₁.dijoin D₂).inDegree (.inr w) = Fintype.card V + D₂.inDegree w := by
  rw [inDegree_def, inDegree_def]
  have heq : (D₁.dijoin D₂).inNeighborSet (.inr w) =
      Set.range (Sum.inl : V → V ⊕ W) ∪ (Sum.inr '' D₂.inNeighborSet w) := by
    ext x
    rcases x with u | w' <;> simp
  have hdisj : Disjoint (Set.range (Sum.inl : V → V ⊕ W)) (Sum.inr '' D₂.inNeighborSet w) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨_, _, hw⟩
    exact Sum.inr_ne_inl hw
  rw [heq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_range_of_injective Sum.inl_injective, Nat.card_eq_fintype_card,
    Set.ncard_image_of_injective _ Sum.inr_injective]

/-- Minimum outdegree of `D₁.dijoin D₂` on finite nonempty vertex types. -/
theorem minOutDegree_dijoin [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (D₁ : Digraph V) (D₂ : Digraph W) :
    (D₁.dijoin D₂).minOutDegree = min (D₁.minOutDegree + Fintype.card W) D₂.minOutDegree := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu⟩ := Nat.sInf_mem (Set.range_nonempty D₁.outDegree)
    obtain ⟨w, hw⟩ := Nat.sInf_mem (Set.range_nonempty D₂.outDegree)
    rw [D₁.minOutDegree_def, ← hu, D₂.minOutDegree_def, ← hw]
    exact le_min (by simpa using (D₁.dijoin D₂).minOutDegree_le (.inl u))
      (by simpa using (D₁.dijoin D₂).minOutDegree_le (.inr w))
  · refine le_minOutDegree_iff.mpr ?_
    rintro (u | w)
    · rw [outDegree_dijoin_inl]
      exact (min_le_left _ _).trans (Nat.add_le_add_right (D₁.minOutDegree_le u) _)
    · rw [outDegree_dijoin_inr]
      exact (min_le_right _ _).trans (D₂.minOutDegree_le w)

/-- Minimum indegree of `D₁.dijoin D₂` on finite nonempty vertex types. -/
theorem minInDegree_dijoin [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (D₁ : Digraph V) (D₂ : Digraph W) :
    (D₁.dijoin D₂).minInDegree = min D₁.minInDegree (Fintype.card V + D₂.minInDegree) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨u, hu⟩ := Nat.sInf_mem (Set.range_nonempty D₁.inDegree)
    obtain ⟨w, hw⟩ := Nat.sInf_mem (Set.range_nonempty D₂.inDegree)
    rw [D₁.minInDegree_def, ← hu, D₂.minInDegree_def, ← hw]
    exact le_min (by simpa using (D₁.dijoin D₂).minInDegree_le (.inl u))
      (by simpa using (D₁.dijoin D₂).minInDegree_le (.inr w))
  · refine le_minInDegree_iff.mpr ?_
    rintro (u | w)
    · rw [inDegree_dijoin_inl]
      exact (min_le_left _ _).trans (D₁.minInDegree_le u)
    · rw [inDegree_dijoin_inr]
      exact (min_le_right _ _).trans (Nat.add_le_add_left (D₂.minInDegree_le w) _)

end DijoinDegreesAndCuts

/-- The disjoint join `(rotationalTournament k).dijoin (rotationalTournament k)` is a tournament on
`Fin (2 * k + 1) ⊕ Fin (2 * k + 1)`. -/
theorem isTournament_dijoin_rotationalTournament (k : ℕ) :
    ((rotationalTournament k).dijoin (rotationalTournament k)).IsTournament :=
  (isTournament_rotationalTournament k).dijoin (isTournament_rotationalTournament k)

/-- The disjoint join `(rotationalTournament k).dijoin (rotationalTournament k)` has minimum
outdegree `k`. -/
@[simp] theorem minOutDegree_dijoin_rotationalTournament (k : ℕ) :
    ((rotationalTournament k).dijoin (rotationalTournament k)).minOutDegree = k := by
  rw [minOutDegree_dijoin, minOutDegree_rotationalTournament, Fintype.card_fin]
  omega

/-- The disjoint join `(rotationalTournament k).dijoin (rotationalTournament k)` has minimum
indegree `k`. -/
@[simp] theorem minInDegree_dijoin_rotationalTournament (k : ℕ) :
    ((rotationalTournament k).dijoin (rotationalTournament k)).minInDegree = k := by
  rw [minInDegree_dijoin, minInDegree_rotationalTournament, Fintype.card_fin]
  omega

/-- The disjoint join `(rotationalTournament k).dijoin (rotationalTournament k)` has minimum
semidegree `k`. -/
@[simp] theorem minSemidegree_dijoin_rotationalTournament (k : ℕ) :
    ((rotationalTournament k).dijoin (rotationalTournament k)).minSemidegree = k := by
  rw [minSemidegree_def, minOutDegree_dijoin_rotationalTournament,
    minInDegree_dijoin_rotationalTournament, min_self]

/-- The disjoint join `(rotationalTournament k).dijoin (rotationalTournament k)` is not strongly
connected. -/
theorem not_isStronglyConnected_dijoin_rotationalTournament (k : ℕ) :
    ¬ ((rotationalTournament k).dijoin (rotationalTournament k)).IsStronglyConnected :=
  not_isStronglyConnected_dijoin _ _

/-- The disjoint join `(rotationalTournament k).dijoin (rotationalTournament k)` is not
Hamiltonian. -/
theorem not_isHamiltonian_dijoin_rotationalTournament (k : ℕ) :
    ¬ ((rotationalTournament k).dijoin (rotationalTournament k)).IsHamiltonian :=
  not_isHamiltonian_dijoin _ _

/-- For every `k : ℕ`, the minimum semidegree of
`(rotationalTournament k).dijoin (rotationalTournament k)` equals
`(Fintype.card (Fin (2 * k + 1) ⊕ Fin (2 * k + 1)) + 2) / 4 - 1`. -/
theorem minSemidegree_dijoin_rotationalTournament_eq_div_four_sub_one (k : ℕ) :
    ((rotationalTournament k).dijoin (rotationalTournament k)).minSemidegree =
      (Fintype.card (Fin (2 * k + 1) ⊕ Fin (2 * k + 1)) + 2) / 4 - 1 := by
  rw [minSemidegree_dijoin_rotationalTournament, Fintype.card_sum, Fintype.card_fin]
  omega

/-- **Sharpness of `(Fintype.card V + 2) / 4` for tournament strong connectivity and
Hamiltonicity**: for every `k : ℕ`, `(rotationalTournament k).dijoin (rotationalTournament k)` is a
tournament on `4 * k + 2` vertices with `minSemidegree = k` (`4 * k < (4 * k + 2) + 2`) that is
neither strongly connected nor Hamiltonian. -/
theorem dijoin_rotationalTournament_sharpness (k : ℕ) :
    let D := (rotationalTournament k).dijoin (rotationalTournament k)
    D.IsTournament ∧
      Fintype.card (Fin (2 * k + 1) ⊕ Fin (2 * k + 1)) = 4 * k + 2 ∧
      D.minSemidegree = k ∧
      4 * D.minSemidegree < Fintype.card (Fin (2 * k + 1) ⊕ Fin (2 * k + 1)) + 2 ∧
      ¬ D.IsStronglyConnected ∧
      ¬ D.IsHamiltonian := by
  refine ⟨isTournament_dijoin_rotationalTournament k, ?_,
    minSemidegree_dijoin_rotationalTournament k, ?_,
    not_isStronglyConnected_dijoin_rotationalTournament k,
    not_isHamiltonian_dijoin_rotationalTournament k⟩
  · rw [Fintype.card_sum, Fintype.card_fin]; omega
  · rw [minSemidegree_dijoin_rotationalTournament, Fintype.card_sum, Fintype.card_fin]; omega

end RotationalTournamentAndSharpness

end Digraph
