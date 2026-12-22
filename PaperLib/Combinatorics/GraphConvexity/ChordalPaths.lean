module

public import PaperLib.Combinatorics.Grid.InfinitePath
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs

import PaperLib.Combinatorics.SimpleGraph.Chordal.Elimination

/-!
# Induced Paths, Chordal Path-Interval Bridges, and Simplicial Endpoint Paths

This module develops coordinate, subwalk, embedding, metric, `pathGraph`, and simpliciality APIs for
induced (chordless) paths (`SimpleGraph.Walk.IsInducedPath`) on canonical `SimpleGraph` carriers,
establishes chordal path-interval and length-three bridge theorems on arbitrary chordal graphs, and
proves the Dirac–Farber–Jamison simplicial induced-path theorem on finite chordal graphs:

1. **Induced (chordless) paths (`def:gc_induced_path`)**:
   - Equivalence with `IsPath ∧ IsChordless`, two-edge and coordinate `getVert` characterizations,
     `take` / `drop` / `tail` / `dropLast` / `takeUntil` / `dropUntil` closure, `Embedding` and
     `induce` invariance, shortest-walk chordlessness (`Walk.isInducedPath_of_length_eq_dist` and
     `Reachable.exists_isInducedPath_length_eq_dist`), collapse of induced paths between adjacent
     endpoints, canonical `pathGraph` embedding bridges (`IsInducedPath.pathGraphEmbedding` and
     `Embedding.toInducedPath`), and non-simpliciality of internal vertices
     (`IsInducedPath.not_isSimplicial_of_mem_support`).
2. **Chordal path-interval and length-three bridge lemmas (`lem:gc_chordal_path_intervals`)**:
   - Common-neighborhood clique lemma (`IsChordal.isClique_neighborSet_inter_of_not_adj`), convexity
     of off-path neighborhoods along induced paths (`IsChordal.adj_getVert_of_isInducedPath`), and
     the length-three induced-path bridge decomposition
     (`IsChordal.bridge_length_three_of_isInducedPath`) on arbitrary chordal simple graphs.
3. **Dirac–Farber–Jamison simplicial induced-path theorem
   (`thm:gc_dirac_simplicial_induced_path`)**:
   - Every non-simplicial vertex of a finite chordal graph is an internal vertex of an induced path
     between two distinct, non-adjacent simplicial vertices
     (`IsChordal.exists_isInducedPath_between_isSimplicial_of_not_isSimplicial`), and hence every
     vertex lies on an induced path between two simplicial vertices
     (`IsChordal.exists_isInducedPath_between_isSimplicial`).

## Main declarations

- `SimpleGraph.Walk.IsInducedPath.isChordless`,
  `SimpleGraph.Walk.isInducedPath_iff_isPath_and_isChordless`,
  `SimpleGraph.Walk.isInducedPath_cons_cons_nil_iff`,
  `SimpleGraph.Walk.IsInducedPath.adj_getVert_iff`, `SimpleGraph.Walk.isInducedPath_iff_getVert`
- `SimpleGraph.Walk.IsInducedPath.take`, `SimpleGraph.Walk.IsInducedPath.drop`,
  `SimpleGraph.Walk.IsInducedPath.tail`, `SimpleGraph.Walk.IsInducedPath.dropLast`,
  `SimpleGraph.Walk.IsInducedPath.takeUntil`, `SimpleGraph.Walk.IsInducedPath.dropUntil`
- `SimpleGraph.Walk.isInducedPath_map_embedding_iff`,
  `SimpleGraph.Walk.IsInducedPath.map_embedding`, `SimpleGraph.Walk.isInducedPath_induce_iff`,
  `SimpleGraph.Walk.IsInducedPath.induce`
- `SimpleGraph.Walk.isInducedPath_of_length_eq_dist`,
  `SimpleGraph.Reachable.exists_isInducedPath_length_eq_dist`,
  `SimpleGraph.Connected.exists_isInducedPath_length_eq_dist`,
  `SimpleGraph.Walk.IsInducedPath.eq_toWalk_of_adj`,
  `SimpleGraph.Walk.IsInducedPath.length_eq_one_of_adj`,
  `SimpleGraph.Walk.IsInducedPath.support_eq_of_adj`
- `SimpleGraph.Walk.IsInducedPath.pathGraphEmbedding`,
  `SimpleGraph.Walk.IsInducedPath.pathGraphEmbeddingOfLength`,
  `SimpleGraph.Embedding.toInducedPath`,
  `SimpleGraph.Walk.inducedPathEquivPathGraphEmbedding`,
  `SimpleGraph.Walk.IsInducedPath.not_isSimplicial_of_mem_support`
- `SimpleGraph.IsChordal.isClique_neighborSet_inter_of_not_adj`,
  `SimpleGraph.IsChordal.adj_getVert_of_isInducedPath`,
  `SimpleGraph.IsChordal.adj_getVert_one_of_isInducedPath_length_three`,
  `SimpleGraph.IsChordal.adj_getVert_two_of_isInducedPath_length_three`,
  `SimpleGraph.IsChordal.bridge_length_three_of_isInducedPath`
- `SimpleGraph.IsChordal.exists_isInducedPath_between_isSimplicial_of_not_isSimplicial`,
  `SimpleGraph.IsChordal.exists_isInducedPath_between_isSimplicial`

## References

* Marisa Gutierrez, Fábio Protti, Silvia B. Tondato, *Convex geometries over induced paths with
  bounded length*, arXiv:2203.05588 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Induced (Chordless) Paths -/

namespace Walk

section InducedPathAPI

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Every induced path is chordless in the sense of `SimpleGraph.Walk.IsChordless`. -/
theorem IsInducedPath.isChordless {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath) :
    p.IsChordless :=
  isChordless_iff_forall_mem_edges.mpr fun _ _ hx hy hadj ↦ hp.mem_edges_of_adj hx hy hadj

/-- A walk `p` in `G` is an induced path if and only if `p` is a simple path and `p` is
chordless. -/
@[grind =]
theorem isInducedPath_iff_isPath_and_isChordless {u v : V} {p : G.Walk u v} :
    p.IsInducedPath ↔ p.IsPath ∧ p.IsChordless := by
  rw [isInducedPath_iff, isChordless_iff_forall_mem_edges]
  exact ⟨fun ⟨hp, hcl⟩ ↦ ⟨hp, fun _ _ hx hy hadj ↦ hcl _ hx _ hy hadj⟩,
    fun ⟨hp, hcl⟩ ↦ ⟨hp, fun _ hx _ hy hadj ↦ hcl hx hy hadj⟩⟩

/-- A two-edge walk `a - b - c` is an induced path if and only if `a ≠ c` and `a` is not adjacent to
`c` in `G`. -/
@[simp, grind =]
theorem isInducedPath_cons_cons_nil_iff {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) :
    (Walk.cons hab (Walk.cons hbc .nil)).IsInducedPath ↔ a ≠ c ∧ ¬ G.Adj a c := by
  rw [isInducedPath_iff]
  refine ⟨fun ⟨hp, hcl⟩ ↦ ?_, fun ⟨hne, hnac⟩ ↦ ?_⟩
  · have hnotMem : a ∉ [b, c] := by
      simpa using ((cons_isPath_iff hab (Walk.cons hbc .nil)).mp hp).2
    have hne : a ≠ c := fun h ↦ hnotMem (by simp [h])
    refine ⟨hne, fun hac ↦ ?_⟩
    have he := hcl a (by simp) c (by simp) hac
    simp only [edges_cons, edges_nil, List.mem_cons, List.not_mem_nil, or_false, Sym2.eq_iff] at he
    rcases he with (⟨-, rfl⟩ | ⟨hab', rfl⟩) | (⟨rfl, -⟩ | ⟨-, rfl⟩)
    · exact hbc.ne rfl
    · exact hab.ne hab'
    · exact hab.ne rfl
    · exact hbc.ne rfl
  · refine ⟨(cons_isPath_iff hab _).mpr ⟨hbc.isPath_toWalk, ?_⟩, fun x hx y hy hadj ↦ ?_⟩
    · simp only [support_cons, support_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨hab.ne, hne⟩
    · simp only [support_cons, support_nil, List.mem_cons, List.not_mem_nil, or_false] at hx hy
      simp only [edges_cons, edges_nil, List.mem_cons, List.not_mem_nil, or_false]
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hadj.ne rfl).elim
      · exact .inl rfl
      · exact (hnac hadj).elim
      · exact .inl Sym2.eq_swap
      · exact (hadj.ne rfl).elim
      · exact .inr rfl
      · exact (hnac hadj.symm).elim
      · exact .inr Sym2.eq_swap
      · exact (hadj.ne rfl).elim

/-- Coordinate characterization of adjacency along an induced path: for `i, j ≤ p.length`, the
vertices `p.getVert i` and `p.getVert j` are adjacent in `G` if and only if `i` and `j` are
consecutive indices (`i + 1 = j` or `j + 1 = i`). -/
theorem IsInducedPath.adj_getVert_iff {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath) {i j : ℕ}
    (hi : i ≤ p.length) (hj : j ≤ p.length) :
    G.Adj (p.getVert i) (p.getVert j) ↔ i + 1 = j ∨ j + 1 = i := by
  have hp_inj := (IsInducedPath.isPath hp).getVert_injOn
  refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
  · have hmem := hp.mem_edges_of_adj (p.getVert_mem_support i) (p.getVert_mem_support j) hadj
    obtain ⟨k, hk, heq⟩ := p.mk_mem_edges_iff_exists.mp hmem
    rcases Sym2.eq_iff.mp heq with ⟨hki, hkj⟩ | ⟨hkj, hki⟩
    · have h1 : k = i := hp_inj (by rw [Set.mem_Iic]; omega)
        (by rw [Set.mem_Iic]; omega) hki
      have h2 : k + 1 = j := hp_inj (by rw [Set.mem_Iic]; omega)
        (by rw [Set.mem_Iic]; omega) hkj
      exact .inl (h1 ▸ h2)
    · have h1 : k = j := hp_inj (by rw [Set.mem_Iic]; omega)
        (by rw [Set.mem_Iic]; omega) hkj
      have h2 : k + 1 = i := hp_inj (by rw [Set.mem_Iic]; omega)
        (by rw [Set.mem_Iic]; omega) hki
      exact .inr (h1 ▸ h2)
  · rcases h with rfl | rfl
    · exact p.adj_getVert_succ (by omega)
    · exact (p.adj_getVert_succ (by omega)).symm

/-- A walk `p` in `G` is an induced path if and only if `i ↦ p.getVert i.val` is injective on
`Fin (p.length + 1)` and any adjacency between `p.getVert i` and `p.getVert j` (`i, j ≤ p.length`)
occurs at consecutive indices (`i + 1 = j` or `j + 1 = i`). -/
theorem isInducedPath_iff_getVert {u v : V} {p : G.Walk u v} :
    p.IsInducedPath ↔
      Function.Injective (fun i : Fin (p.length + 1) ↦ p.getVert i.val) ∧
        ∀ i j, i ≤ p.length → j ≤ p.length →
          G.Adj (p.getVert i) (p.getVert j) → i + 1 = j ∨ j + 1 = i := by
  refine ⟨fun hp ↦ ⟨fun i j hij ↦ Fin.ext <| (IsInducedPath.isPath hp).getVert_injOn
      (by rw [Set.mem_Iic]; omega) (by rw [Set.mem_Iic]; omega) hij,
    fun i j hi hj hadj ↦ (hp.adj_getVert_iff hi hj).mp hadj⟩, fun ⟨hinj, hadj_imp⟩ ↦ ?_⟩
  have hp_path : p.IsPath := (IsPath.getVert_injOn_iff p).mp fun i hi j hj hij ↦ by
    simp only [Set.mem_Iic] at hi hj
    exact congrArg Fin.val (hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) hij)
  rw [isInducedPath_iff]
  refine ⟨hp_path, fun x hx y hy hadj ↦ ?_⟩
  obtain ⟨i, rfl, hi⟩ := mem_support_iff_exists_getVert.mp hx
  obtain ⟨j, rfl, hj⟩ := mem_support_iff_exists_getVert.mp hy
  rcases hadj_imp i j hi hj hadj with rfl | rfl
  · exact p.mk_mem_edges_iff_exists.mpr ⟨i, by omega, rfl⟩
  · rw [Sym2.eq_swap]
    exact p.mk_mem_edges_iff_exists.mpr ⟨j, by omega, rfl⟩

/-- Any prefix `p.take n` of an induced path `p` is an induced path. -/
theorem IsInducedPath.take {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath) (n : ℕ) :
    (p.take n).IsInducedPath :=
  isInducedPath_of_isSubwalk (p.isSubwalk_take n) hp

/-- Any suffix `p.drop n` of an induced path `p` is an induced path. -/
theorem IsInducedPath.drop {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath) (n : ℕ) :
    (p.drop n).IsInducedPath :=
  isInducedPath_of_isSubwalk (p.isSubwalk_drop n) hp

/-- The tail `p.tail` of an induced path `p` is an induced path. -/
theorem IsInducedPath.tail {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath) :
    p.tail.IsInducedPath :=
  hp.drop 1

/-- Dropping the final edge `p.dropLast` of an induced path `p` yields an induced path. -/
theorem IsInducedPath.dropLast {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath) :
    p.dropLast.IsInducedPath :=
  hp.take (p.length - 1)

/-- Taking the prefix `p.takeUntil w hw` of an induced path `p` up to `w ∈ p.support` yields an
induced path. -/
theorem IsInducedPath.takeUntil [DecidableEq V] {u v w : V} {p : G.Walk u v}
    (hp : p.IsInducedPath) (hw : w ∈ p.support) :
    (p.takeUntil w hw).IsInducedPath :=
  isInducedPath_of_isSubwalk (p.isSubwalk_takeUntil hw) hp

/-- Dropping vertices `p.dropUntil w hw` from an induced path `p` up to `w ∈ p.support` yields an
induced path. -/
theorem IsInducedPath.dropUntil [DecidableEq V] {u v w : V} {p : G.Walk u v}
    (hp : p.IsInducedPath) (hw : w ∈ p.support) :
    (p.dropUntil w hw).IsInducedPath :=
  isInducedPath_of_isSubwalk (p.isSubwalk_dropUntil hw) hp

/-- Induced graph embeddings `f : G ↪g H` preserve and reflect `SimpleGraph.Walk.IsInducedPath`. -/
@[simp, grind =]
theorem isInducedPath_map_embedding_iff (f : G ↪g H) {u v : V} {p : G.Walk u v} :
    (p.map f.toHom).IsInducedPath ↔ p.IsInducedPath := by
  have hinj : Function.Injective f.toHom := f.injective
  rw [isInducedPath_iff, isInducedPath_iff, isPath_map_iff_of_injective hinj]
  refine ⟨fun ⟨hp, hcl⟩ ↦ ⟨hp, fun x hx y hy hadj ↦ ?_⟩,
    fun ⟨hp, hcl⟩ ↦ ⟨hp, fun x' hx' y' hy' hadj ↦ ?_⟩⟩
  · have hmem := hcl (f x) (by rw [support_map, List.mem_map]; exact ⟨x, hx, rfl⟩)
      (f y) (by rw [support_map, List.mem_map]; exact ⟨y, hy, rfl⟩) (f.map_adj_iff.mpr hadj)
    rw [edges_map, List.mem_map] at hmem
    obtain ⟨e, he, heq⟩ := hmem
    have hab : e = s(x, y) := Sym2.map.injective hinj heq
    exact hab ▸ he
  · rw [support_map, List.mem_map] at hx' hy'
    obtain ⟨x, hx, rfl⟩ := hx'
    obtain ⟨y, hy, rfl⟩ := hy'
    rw [edges_map, List.mem_map]
    exact ⟨s(x, y), hcl x hx y hy (f.map_adj_iff.mp hadj), rfl⟩

/-- Mapping an induced path along an induced graph embedding `f : G ↪g H` yields an induced path. -/
theorem IsInducedPath.map_embedding (f : G ↪g H) {u v : V} {p : G.Walk u v}
    (hp : p.IsInducedPath) : (p.map f.toHom).IsInducedPath :=
  (isInducedPath_map_embedding_iff f).mpr hp

/-- Lifting a walk `p` supported in `S` to `G.induce S` preserves and reflects
`SimpleGraph.Walk.IsInducedPath`. -/
@[simp, grind =]
theorem isInducedPath_induce_iff {S : Set V} {u v : V} {p : G.Walk u v}
    (hs : ∀ x ∈ p.support, x ∈ S) :
    (p.induce S hs).IsInducedPath ↔ p.IsInducedPath := by
  rw [← isInducedPath_map_embedding_iff (Embedding.induce S), map_induce]
  exact Iff.rfl

/-- Lifting an induced path `p` supported in `S` to `G.induce S` yields an induced path in
`G.induce S`. -/
theorem IsInducedPath.induce {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath) {S : Set V}
    (hs : ∀ x ∈ p.support, x ∈ S) : (p.induce S hs).IsInducedPath :=
  (isInducedPath_induce_iff hs).mpr hp

/-- Every shortest walk `p : G.Walk u v` (`p.length = G.dist u v`) is an induced path. -/
theorem isInducedPath_of_length_eq_dist {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) :
    p.IsInducedPath := by
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  rw [isInducedPath_iff_getVert]
  refine ⟨fun i j hij ↦ Fin.ext <| hpath.getVert_injOn
    (by rw [Set.mem_Iic]; omega) (by rw [Set.mem_Iic]; omega) hij, ?_⟩
  have step {i j : ℕ} (hij : i ≤ j) (hi : i ≤ p.length) (hj : j ≤ p.length)
      (hadj : G.Adj (p.getVert i) (p.getVert j)) : i + 1 = j := by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact (hadj.ne rfl).elim
    · by_contra hne
      let q : G.Walk u v := (p.take i).append (Walk.cons hadj (p.drop j))
      have hqlen : q.length < p.length := by
        simp only [q, length_append, length_cons, take_length, drop_length]
        omega
      have hdist : G.dist u v ≤ q.length := dist_le q
      omega
  intro i j hi hj hadj
  rcases le_total i j with hij | hji
  · exact .inl (step hij hi hj hadj)
  · exact .inr (step hji hj hi hadj.symm)

/-- An induced path `p : G.Walk u v` between adjacent vertices `G.Adj u v` equals the single-edge
walk `hadj.toWalk`. -/
theorem IsInducedPath.eq_toWalk_of_adj {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath)
    (hadj : G.Adj u v) : p = hadj.toWalk :=
  (IsInducedPath.isPath hp).eq_adj_toWalk_of_mem_edges
    (hp.mem_edges_of_adj p.start_mem_support p.end_mem_support hadj)

/-- An induced path `p : G.Walk u v` between adjacent vertices `G.Adj u v` has length `1`. -/
theorem IsInducedPath.length_eq_one_of_adj {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath)
    (hadj : G.Adj u v) : p.length = 1 := by
  rw [hp.eq_toWalk_of_adj hadj]
  rfl

/-- An induced path `p : G.Walk u v` between adjacent vertices `G.Adj u v` has support `[u, v]`. -/
theorem IsInducedPath.support_eq_of_adj {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath)
    (hadj : G.Adj u v) : p.support = [u, v] := by
  rw [hp.eq_toWalk_of_adj hadj]
  rfl

/-- Canonical induced graph embedding `pathGraph (p.length + 1) ↪g G` associated to an induced path
`p`, mapping each coordinate `i : Fin (p.length + 1)` to `p.getVert i.val`. -/
def IsInducedPath.pathGraphEmbedding {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath) :
    pathGraph (p.length + 1) ↪g G where
  toFun i := p.getVert i.val
  inj' i j hij := Fin.ext <| (IsInducedPath.isPath hp).getVert_injOn
    (by rw [Set.mem_Iic]; exact Nat.le_of_lt_succ i.isLt)
    (by rw [Set.mem_Iic]; exact Nat.le_of_lt_succ j.isLt) hij
  map_rel_iff' {i j} := by
    change G.Adj (p.getVert i.val) (p.getVert j.val) ↔ (pathGraph (p.length + 1)).Adj i j
    rw [hp.adj_getVert_iff (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt), pathGraph_adj]

/-- Definitional expansion of `SimpleGraph.Walk.IsInducedPath.pathGraphEmbedding`. -/
lemma IsInducedPath.pathGraphEmbedding_def {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath) :
    hp.pathGraphEmbedding =
      { toFun := fun i ↦ p.getVert i.val
        inj' := fun i j hij ↦ Fin.ext <| (IsInducedPath.isPath hp).getVert_injOn
          (by rw [Set.mem_Iic]; exact Nat.le_of_lt_succ i.isLt)
          (by rw [Set.mem_Iic]; exact Nat.le_of_lt_succ j.isLt) hij
        map_rel_iff' := by
          intro i j
          change G.Adj (p.getVert i.val) (p.getVert j.val) ↔ (pathGraph (p.length + 1)).Adj i j
          rw [hp.adj_getVert_iff (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt),
            pathGraph_adj] } := by rfl

@[simp, grind =]
theorem IsInducedPath.pathGraphEmbedding_apply {u v : V} {p : G.Walk u v} (hp : p.IsInducedPath)
    (i : Fin (p.length + 1)) :
    hp.pathGraphEmbedding i = p.getVert i.val := by rfl

/-- No internal vertex of an induced path `p : G.Walk u v` (`z ∈ p.support`, `z ≠ u`, `z ≠ v`) can
be simplicial in `G`. -/
theorem IsInducedPath.not_isSimplicial_of_mem_support {u v z : V} {p : G.Walk u v}
    (hp : p.IsInducedPath) (hz : z ∈ p.support) (hzu : z ≠ u) (hzv : z ≠ v) :
    ¬ G.IsSimplicial z := by
  intro hsimp
  obtain ⟨k, rfl, hk⟩ := mem_support_iff_exists_getVert.mp hz
  have hk0 : k ≠ 0 := fun h0 ↦ hzu (by simp [h0])
  have hklen : k ≠ p.length := fun hl ↦ hzv (by simp [hl])
  have hadj_prev : G.Adj (p.getVert k) (p.getVert (k - 1)) := by
    have h := (p.adj_getVert_succ (i := k - 1) (by omega)).symm
    rwa [show k - 1 + 1 = k by omega] at h
  have hadj_next : G.Adj (p.getVert k) (p.getVert (k + 1)) :=
    p.adj_getVert_succ (by omega)
  have hne : p.getVert (k - 1) ≠ p.getVert (k + 1) := fun heq ↦ by
    have := (IsInducedPath.isPath hp).getVert_injOn
      (by rw [Set.mem_Iic]; omega) (by rw [Set.mem_Iic]; omega) heq
    omega
  have hadj_chord : G.Adj (p.getVert (k - 1)) (p.getVert (k + 1)) :=
    isSimplicial_iff.mp hsimp hadj_prev hadj_next hne
  have hcons := (hp.adj_getVert_iff (by omega) (by omega)).mp hadj_chord
  omega

end InducedPathAPI

end Walk

section MetricAndPathGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Any two reachable vertices `u, v` in `G` are joined by an induced path of length
`G.dist u v`. -/
theorem Reachable.exists_isInducedPath_length_eq_dist {u v : V} (hr : G.Reachable u v) :
    ∃ p : G.Walk u v, p.IsInducedPath ∧ p.length = G.dist u v := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  exact ⟨p, p.isInducedPath_of_length_eq_dist hp, hp⟩

/-- In a connected simple graph `G`, every pair of vertices `u, v` is joined by an induced path of
length `G.dist u v`. -/
theorem Connected.exists_isInducedPath_length_eq_dist (hconn : G.Connected) (u v : V) :
    ∃ p : G.Walk u v, p.IsInducedPath ∧ p.length = G.dist u v :=
  (hconn u v).exists_isInducedPath_length_eq_dist

private def pathGraphCastSuccEmb (n : ℕ) : pathGraph (n + 1) ↪g pathGraph (n + 2) where
  toFun := Fin.castSucc
  inj' := Fin.castSucc_injective (n + 1)
  map_rel_iff' := by simp [pathGraph_adj]

private def pathGraphCanonicalWalk : (n : ℕ) → (pathGraph (n + 1)).Walk 0 (Fin.last n)
  | 0 => .nil
  | m + 1 =>
    (((pathGraphCanonicalWalk m).map (pathGraphCastSuccEmb m).toHom).concat
      (pathGraph_adj.mpr (.inl rfl) :
        (pathGraph (m + 2)).Adj ((pathGraphCastSuccEmb m) (Fin.last m)) (Fin.last (m + 1)))).copy
      (Fin.ext (by simp [pathGraphCastSuccEmb])) rfl

private lemma length_pathGraphCanonicalWalk :
    ∀ n : ℕ, (pathGraphCanonicalWalk n).length = n
  | 0 => rfl
  | m + 1 => by
    rw [pathGraphCanonicalWalk, Walk.length_copy, Walk.length_concat, Walk.length_map,
      length_pathGraphCanonicalWalk m]

private lemma getVert_pathGraphCanonicalWalk :
    ∀ {n i : ℕ} (hi : i ≤ n), (pathGraphCanonicalWalk n).getVert i = ⟨i, Nat.lt_succ_of_le hi⟩
  | 0, i, hi => by
    obtain rfl : i = 0 := by omega
    rfl
  | m + 1, i, hi => by
    rw [pathGraphCanonicalWalk, Walk.getVert_copy, Walk.concat_eq_append, Walk.getVert_append']
    have hlen : ((pathGraphCanonicalWalk m).map (pathGraphCastSuccEmb m).toHom).length = m := by
      rw [Walk.length_map, length_pathGraphCanonicalWalk m]
    split_ifs with him
    · rw [hlen] at him
      rw [Walk.getVert_map, getVert_pathGraphCanonicalWalk him]
      rfl
    · rw [hlen] at him ⊢
      obtain rfl : i = m + 1 := by omega
      rw [show m + 1 - m = 1 by omega]
      rfl

/-- Canonical induced path `G.Walk (f 0) (f (Fin.last n))` of length `n` constructed from an
induced graph embedding `f : pathGraph (n + 1) ↪g G`. -/
def Embedding.toInducedPath {n : ℕ} (f : pathGraph (n + 1) ↪g G) : G.Walk (f 0) (f (Fin.last n)) :=
  (pathGraphCanonicalWalk n).map f.toHom

/-- Definitional characterization of `SimpleGraph.Embedding.toInducedPath` via coordinate vertices
and length. -/
lemma Embedding.toInducedPath_def {n : ℕ} (f : pathGraph (n + 1) ↪g G) :
    f.toInducedPath.length = n ∧
      ∀ i (hi : i ≤ n), f.toInducedPath.getVert i = f ⟨i, Nat.lt_succ_of_le hi⟩ :=
  ⟨by rw [Embedding.toInducedPath, Walk.length_map, length_pathGraphCanonicalWalk],
    fun i hi ↦ by
      rw [Embedding.toInducedPath, Walk.getVert_map, getVert_pathGraphCanonicalWalk hi]
      rfl⟩

@[simp, grind =]
theorem Embedding.toInducedPath_zero (f : pathGraph 1 ↪g G) : f.toInducedPath = .nil := by rfl

@[simp, grind =]
theorem Embedding.length_toInducedPath {n : ℕ} (f : pathGraph (n + 1) ↪g G) :
    f.toInducedPath.length = n :=
  (f.toInducedPath_def).1

/-- Coordinate evaluation of `SimpleGraph.Embedding.toInducedPath` for `i ≤ n`. -/
theorem Embedding.getVert_toInducedPath {n : ℕ} (f : pathGraph (n + 1) ↪g G) {i : ℕ}
    (hi : i ≤ n) : f.toInducedPath.getVert i = f ⟨i, Nat.lt_succ_of_le hi⟩ :=
  (f.toInducedPath_def).2 i hi

@[simp, grind =]
theorem Embedding.getVert_toInducedPath_fin {n : ℕ} (f : pathGraph (n + 1) ↪g G)
    (i : Fin (n + 1)) : f.toInducedPath.getVert i.val = f i := by
  rw [f.getVert_toInducedPath (Nat.le_of_lt_succ i.isLt)]

@[simp, grind =]
theorem Embedding.mem_support_toInducedPath_iff {n : ℕ} (f : pathGraph (n + 1) ↪g G) {x : V} :
    x ∈ f.toInducedPath.support ↔ x ∈ Set.range f := by
  rw [Walk.mem_support_iff_exists_getVert, f.length_toInducedPath]
  refine ⟨fun ⟨i, hxi, hi⟩ ↦ ⟨⟨i, Nat.lt_succ_of_le hi⟩, by rwa [← f.getVert_toInducedPath hi]⟩,
    fun ⟨i, hi⟩ ↦ ⟨i.val, by rw [f.getVert_toInducedPath_fin, hi], Nat.le_of_lt_succ i.isLt⟩⟩

/-- For every induced embedding `f : pathGraph (n + 1) ↪g G`, the walk `f.toInducedPath` is an
induced path in `G`. -/
theorem Embedding.isInducedPath_toInducedPath {n : ℕ} (f : pathGraph (n + 1) ↪g G) :
    f.toInducedPath.IsInducedPath := by
  rw [Walk.isInducedPath_iff_getVert]
  refine ⟨fun i j hij ↦ ?_, fun i j hi hj hadj ↦ ?_⟩
  · dsimp only at hij
    have hi' : i.val ≤ n := by have := i.isLt; have := f.length_toInducedPath; omega
    have hj' : j.val ≤ n := by have := j.isLt; have := f.length_toInducedPath; omega
    rw [f.getVert_toInducedPath hi', f.getVert_toInducedPath hj'] at hij
    exact Fin.ext (congrArg (Fin.val : Fin (n + 1) → ℕ) (f.injective hij))
  · rw [f.length_toInducedPath] at hi hj
    rw [f.getVert_toInducedPath hi, f.getVert_toInducedPath hj, f.map_adj_iff] at hadj
    exact pathGraph_adj.mp hadj

/-- Canonical induced graph embedding `pathGraph (n + 1) ↪g G` associated to an induced path `p`
of prescribed length `p.length = n`. -/
def Walk.IsInducedPath.pathGraphEmbeddingOfLength {u v : V} {p : G.Walk u v} {n : ℕ}
    (hp : p.IsInducedPath) (hlen : p.length = n) :
    pathGraph (n + 1) ↪g G where
  toFun i := p.getVert i.val
  inj' i j hij := Fin.ext <| (Walk.IsInducedPath.isPath hp).getVert_injOn
    (by rw [Set.mem_Iic]; have := i.isLt; omega)
    (by rw [Set.mem_Iic]; have := j.isLt; omega) hij
  map_rel_iff' {i j} := by
    change G.Adj (p.getVert i.val) (p.getVert j.val) ↔ (pathGraph (n + 1)).Adj i j
    rw [hp.adj_getVert_iff (by have := i.isLt; omega) (by have := j.isLt; omega), pathGraph_adj]

/-- Definitional expansion of `SimpleGraph.Walk.IsInducedPath.pathGraphEmbeddingOfLength`. -/
lemma Walk.IsInducedPath.pathGraphEmbeddingOfLength_def {u v : V} {p : G.Walk u v} {n : ℕ}
    (hp : p.IsInducedPath) (hlen : p.length = n) :
    hp.pathGraphEmbeddingOfLength hlen =
      { toFun := fun i ↦ p.getVert i.val
        inj' := fun i j hij ↦ Fin.ext <| (Walk.IsInducedPath.isPath hp).getVert_injOn
          (by rw [Set.mem_Iic]; have := i.isLt; omega)
          (by rw [Set.mem_Iic]; have := j.isLt; omega) hij
        map_rel_iff' := by
          intro i j
          change G.Adj (p.getVert i.val) (p.getVert j.val) ↔ (pathGraph (n + 1)).Adj i j
          rw [hp.adj_getVert_iff (by have := i.isLt; omega) (by have := j.isLt; omega),
            pathGraph_adj] } := by rfl

@[simp, grind =]
theorem Walk.IsInducedPath.pathGraphEmbeddingOfLength_apply {u v : V} {p : G.Walk u v} {n : ℕ}
    (hp : p.IsInducedPath) (hlen : p.length = n) (i : Fin (n + 1)) :
    hp.pathGraphEmbeddingOfLength hlen i = p.getVert i.val := by rfl

private lemma sigma_inducedPath_eq_of_support {n : ℕ}
    {x y : Σ u v : V, {p : G.Walk u v // p.IsInducedPath ∧ p.length = n}}
    (hsup : x.2.2.val.support = y.2.2.val.support) : x = y := by
  rcases x with ⟨u₁, v₁, ⟨p₁, hp₁, hl₁⟩⟩
  rcases y with ⟨u₂, v₂, ⟨p₂, hp₂, hl₂⟩⟩
  dsimp only at hsup
  have hu : u₁ = u₂ := by
    rw [← p₁.getVert_zero, ← p₂.getVert_zero,
      p₁.getVert_eq_support_getElem (Nat.zero_le _),
      p₂.getVert_eq_support_getElem (Nat.zero_le _)]
    simp [hsup]
  subst hu
  have hv : v₁ = v₂ := by
    rw [← p₁.getVert_length, ← p₂.getVert_length,
      p₁.getVert_eq_support_getElem le_rfl,
      p₂.getVert_eq_support_getElem le_rfl]
    simp [hl₁, hl₂, hsup]
  subst hv
  congr 1
  congr 1
  exact Subtype.ext (Walk.ext_support hsup)

/-- Reconstructing a walk from `hp.pathGraphEmbedding` recovers the original induced path `p` up to
endpoint `Walk.copy`. -/
theorem Walk.IsInducedPath.toInducedPath_pathGraphEmbedding {u v : V} {p : G.Walk u v}
    (hp : p.IsInducedPath) :
    hp.pathGraphEmbedding.toInducedPath =
      p.copy (p.getVert_zero.symm.trans (hp.pathGraphEmbedding_apply 0).symm)
        (p.getVert_length.symm.trans (hp.pathGraphEmbedding_apply (Fin.last p.length)).symm) := by
  apply Walk.ext_support
  rw [Walk.support_copy]
  apply List.ext_getElem
  · rw [Walk.length_support, Embedding.length_toInducedPath, Walk.length_support]
  · intro i hi₁ hi₂
    have hi : i ≤ p.length := by rw [Walk.length_support] at hi₂; omega
    have hi' : i ≤ hp.pathGraphEmbedding.toInducedPath.length := by
      rwa [Embedding.length_toInducedPath]
    rw [← Walk.getVert_eq_support_getElem _ hi',
      Embedding.getVert_toInducedPath _ hi, hp.pathGraphEmbedding_apply,
      ← Walk.getVert_eq_support_getElem p hi]

/-- Canonical bijection (`Equiv`) between induced paths of length `n` in `G` and induced graph
embeddings `pathGraph (n + 1) ↪g G`. -/
def Walk.inducedPathEquivPathGraphEmbedding (G : SimpleGraph V) (n : ℕ) :
    (Σ u v : V, {p : G.Walk u v // p.IsInducedPath ∧ p.length = n}) ≃ (pathGraph (n + 1) ↪g G) where
  toFun x := x.2.2.property.1.pathGraphEmbeddingOfLength x.2.2.property.2
  invFun f := ⟨f 0, f (Fin.last n),
    ⟨f.toInducedPath, f.isInducedPath_toInducedPath, f.length_toInducedPath⟩⟩
  right_inv f := RelEmbedding.ext fun i ↦ f.getVert_toInducedPath_fin i
  left_inv := by
    rintro ⟨u, v, ⟨p, hp, rfl⟩⟩
    apply sigma_inducedPath_eq_of_support
    dsimp only
    apply List.ext_getElem
    · rw [Walk.length_support, Embedding.length_toInducedPath, Walk.length_support]
    · intro i hi₁ hi₂
      have hi : i ≤ p.length := by rw [Walk.length_support] at hi₂; omega
      have hi' : i ≤ (hp.pathGraphEmbeddingOfLength rfl).toInducedPath.length := by
        rwa [Embedding.length_toInducedPath]
      rw [← Walk.getVert_eq_support_getElem _ hi',
        Embedding.getVert_toInducedPath _ hi, hp.pathGraphEmbeddingOfLength_apply,
        ← Walk.getVert_eq_support_getElem p hi]

/-- Definitional characterization of `SimpleGraph.Walk.inducedPathEquivPathGraphEmbedding` on both
directions. -/
lemma Walk.inducedPathEquivPathGraphEmbedding_def (G : SimpleGraph V) (n : ℕ) :
    (∀ x i, Walk.inducedPathEquivPathGraphEmbedding G n x i = x.2.2.val.getVert i.val) ∧
      ∀ f, (Walk.inducedPathEquivPathGraphEmbedding G n).symm f =
        ⟨f 0, f (Fin.last n),
          ⟨f.toInducedPath, f.isInducedPath_toInducedPath, f.length_toInducedPath⟩⟩ := by
  exact ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =]
theorem Walk.inducedPathEquivPathGraphEmbedding_apply (G : SimpleGraph V) (n : ℕ)
    (x : Σ u v : V, {p : G.Walk u v // p.IsInducedPath ∧ p.length = n}) (i : Fin (n + 1)) :
    Walk.inducedPathEquivPathGraphEmbedding G n x i = x.2.2.val.getVert i.val := by rfl

@[simp, grind =]
theorem Walk.inducedPathEquivPathGraphEmbedding_symm_apply (G : SimpleGraph V) (n : ℕ)
    (f : pathGraph (n + 1) ↪g G) :
    (Walk.inducedPathEquivPathGraphEmbedding G n).symm f =
      ⟨f 0, f (Fin.last n),
        ⟨f.toInducedPath, f.isInducedPath_toInducedPath, f.length_toInducedPath⟩⟩ := by rfl

@[simp, grind =]
theorem Embedding.pathGraphEmbeddingOfLength_toInducedPath {n : ℕ}
    (f : pathGraph (n + 1) ↪g G) :
    f.isInducedPath_toInducedPath.pathGraphEmbeddingOfLength f.length_toInducedPath = f :=
  (Walk.inducedPathEquivPathGraphEmbedding G n).apply_symm_apply f

end MetricAndPathGraph

/-! ### 2. Chordal Path-Interval Lemmas -/

section ChordalIntervals

variable {V : Type*} {G : SimpleGraph V}

/-- If an induced path `q : G.Walk x y` of length at least `2` in `G` has a vertex `z ∉ q.support`
adjacent to both endpoints `x` and `y` and to no internal vertex of `q`, then `G` is not chordal. -/
private lemma not_isChordal_of_isInducedPath_fan {x y z : V} {q : G.Walk x y}
    (hG : G.IsChordal) (hq : q.IsInducedPath) (hqlen : 2 ≤ q.length) (hz : z ∉ q.support)
    (hadj_start : G.Adj z x) (hadj_end : G.Adj z y)
    (hint : ∀ t, 0 < t → t < q.length → ¬ G.Adj z (q.getVert t)) : False := by
  let c : G.Walk z z := Walk.cons hadj_start (q.concat hadj_end.symm)
  have htail : c.tail.IsPath := by
    simpa [c] using (Walk.isPath_concat hadj_end.symm).mpr ⟨hq.isPath, hz⟩
  have hclen : 4 ≤ c.length := by
    simp only [c, Walk.length_cons, Walk.length_concat]
    omega
  have hc : c.IsCycle := Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨htail, by omega⟩
  have hmem_supp {w : V} (hw : w ∈ c.support) : w = z ∨ w ∈ q.support := by
    simp only [c, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | hwq | rfl
    · exact .inl rfl
    · exact .inr hwq
    · exact .inl rfl
  have hz_edges {w : V} (hw : w ∈ q.support) (hadj : G.Adj z w) : s(z, w) ∈ c.edges := by
    obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    by_cases ht0 : t = 0
    · subst ht0
      simp [c]
    · by_cases htl : t = q.length
      · subst htl
        simp [c, Walk.edges_concat, Sym2.eq_swap]
      · exact (hint t (by omega) (by omega) hadj).elim
  have hcl : c.IsChordless := by
    rw [Walk.isChordless_iff_forall_mem_edges]
    intro a b ha hb hadj
    rcases hmem_supp ha with rfl | haq <;> rcases hmem_supp hb with rfl | hbq
    · exact (hadj.ne rfl).elim
    · exact hz_edges hbq hadj
    · rw [Sym2.eq_swap]
      exact hz_edges haq hadj.symm
    · have hqe := hq.mem_edges_of_adj haq hbq hadj
      simp [c, Walk.edges_concat, hqe]
  exact isChordal_iff.mp hG hc hclen hcl

/-- In a chordal simple graph `G`, for any distinct non-adjacent vertices `u, v : V`, their common
neighborhood `G.neighborSet u ∩ G.neighborSet v` is a clique in `G`. -/
theorem IsChordal.isClique_neighborSet_inter_of_not_adj {u v : V} (hG : G.IsChordal)
    (hne : u ≠ v) (hnadj : ¬ G.Adj u v) :
    G.IsClique (G.neighborSet u ∩ G.neighborSet v) := by
  intro x ⟨hux, hvx⟩ y ⟨huy, hvy⟩ hxy
  by_contra hnxy
  let q : G.Walk x y := Walk.cons hvx.symm (Walk.cons hvy .nil)
  have hq : q.IsInducedPath := (Walk.isInducedPath_cons_cons_nil_iff hvx.symm hvy).mpr ⟨hxy, hnxy⟩
  have hu_notMem : u ∉ q.support := by
    change u ∉ [x, v, y]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hux.ne, hne, huy.ne⟩
  have hq_eq : q.length = 2 := rfl
  exact not_isChordal_of_isInducedPath_fan hG hq (by omega) hu_notMem hux huy fun t ht0 htl ↦ by
    have ht1 : t = 1 := by omega
    subst ht1
    simpa [q] using hnadj

/-- **Chordal Path-Interval Lemma**: in a chordal simple graph `G`, if `p` is an induced path and a
vertex `z ∉ p.support` is adjacent to both `p.getVert a` and `p.getVert b` (`b ≤ p.length`), then
`z` is adjacent to `p.getVert k` for every `k` with `a ≤ k ≤ b`. -/
theorem IsChordal.adj_getVert_of_isInducedPath {u v z : V} {p : G.Walk u v} {a b k : ℕ}
    (hG : G.IsChordal) (hp : p.IsInducedPath) (hz : z ∉ p.support) (hb : b ≤ p.length)
    (hadja : G.Adj z (p.getVert a)) (hadjb : G.Adj z (p.getVert b))
    (hak : a ≤ k) (hkb : k ≤ b) :
    G.Adj z (p.getVert k) := by
  classical
  by_contra hnadjk
  let L : Finset ℕ := (Finset.Icc a k).filter (fun r ↦ G.Adj z (p.getVert r))
  have hLne : L.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hak⟩, hadja⟩⟩
  let a' : ℕ := L.max' hLne
  have ha'_mem := Finset.mem_filter.mp (L.max'_mem hLne)
  have ha'_le : a ≤ a' ∧ a' ≤ k := Finset.mem_Icc.mp ha'_mem.1
  have ha'_lt : a' < k := lt_of_le_of_ne ha'_le.2 fun h ↦ hnadjk (h ▸ ha'_mem.2)
  let R : Finset ℕ := (Finset.Icc k b).filter (fun r ↦ G.Adj z (p.getVert r))
  have hRne : R.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hkb, le_rfl⟩, hadjb⟩⟩
  let b' : ℕ := R.min' hRne
  have hb'_mem := Finset.mem_filter.mp (R.min'_mem hRne)
  have hb'_le : k ≤ b' ∧ b' ≤ b := Finset.mem_Icc.mp hb'_mem.1
  have hb'_gt : k < b' := lt_of_le_of_ne hb'_le.1 fun h ↦ hnadjk (h.symm ▸ hb'_mem.2)
  let sub := (p.take b').drop a'
  have hsub : sub.IsInducedPath := (hp.take b').drop a'
  have hsub_len : sub.length = b' - a' := by
    simp only [sub, Walk.drop_length, Walk.take_length]
    omega
  have hsub_get {t : ℕ} (ht : t ≤ b' - a') : sub.getVert t = p.getVert (a' + t) := by
    rw [Walk.drop_getVert, p.take_getVert, Nat.min_eq_right (by omega)]
  have hz_sub : z ∉ sub.support := fun hmem ↦
    hz ((p.isSubwalk_take b').support_subset (((p.take b').isSubwalk_drop a').support_subset hmem))
  have hadj_s : G.Adj z ((p.take b').getVert a') := by
    rw [p.take_getVert, Nat.min_eq_right (by omega)]
    exact ha'_mem.2
  exact not_isChordal_of_isInducedPath_fan hG hsub (by omega) hz_sub hadj_s hb'_mem.2
    fun t ht0 htl hadjt ↦ by
      rw [hsub_len] at htl
      rw [hsub_get (by omega)] at hadjt
      by_cases htk : a' + t ≤ k
      · have hle := L.le_max' (a' + t)
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, htk⟩, hadjt⟩)
        omega
      · have hge := R.min'_le (a' + t)
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hadjt⟩)
        omega

/-- In a chordal simple graph `G`, if `p : G.Walk u v` is an induced path of length `≥ 2` and
`q : G.Walk u v` is an induced path of length `3` whose internal vertices `q.getVert 1` and
`q.getVert 2` lie outside `p.support`, then `G.Adj (q.getVert 1) (p.getVert 1)`. -/
theorem IsChordal.adj_getVert_one_of_isInducedPath_length_three {u v : V} {p q : G.Walk u v}
    (hG : G.IsChordal) (hp : p.IsInducedPath) (hplen : 2 ≤ p.length)
    (hq : q.IsInducedPath) (hqlen : q.length = 3)
    (hq1 : q.getVert 1 ∉ p.support) (hq2 : q.getVert 2 ∉ p.support) :
    G.Adj (q.getVert 1) (p.getVert 1) := by
  by_contra hnadj11
  let S : Set V := {w | (w ∈ p.support ∧ w ≠ u) ∨ w = q.getVert 1 ∨ w = q.getVert 2}
  have hx1S : p.getVert 1 ∈ S := .inl ⟨p.getVert_mem_support 1, fun h ↦ by
    have := (hp.isPath.getVert_eq_start_iff (by omega)).mp h; omega⟩
  have hy1S : q.getVert 1 ∈ S := .inr (.inl rfl)
  have hy2S : q.getVert 2 ∈ S := .inr (.inr rfl)
  have hxnS : v ∈ S := .inl ⟨p.end_mem_support, fun h ↦ by
    have hpv : p.getVert p.length = u := p.getVert_length.trans h
    have := (hp.isPath.getVert_eq_start_iff le_rfl).mp hpv
    omega⟩
  have hadj_q01 : G.Adj u (q.getVert 1) := by simpa using q.adj_getVert_succ (i := 0) (by omega)
  have hadj_q12 : G.Adj (q.getVert 1) (q.getVert 2) := q.adj_getVert_succ (by omega)
  have hadj_q23 : G.Adj (q.getVert 2) v := by
    have h := q.adj_getVert_succ (i := 2) (by omega)
    rwa [show 2 + 1 = q.length by omega, q.getVert_length] at h
  have hdrop_supp : ∀ w ∈ (p.drop 1).support, w ∈ S := fun w hw ↦ by
    obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    have ht_len : (p.drop 1).length = p.length - 1 := Walk.drop_length p 1
    rw [p.drop_getVert 1 t]
    refine .inl ⟨p.getVert_mem_support _, fun hu_eq ↦ ?_⟩
    have := (hp.isPath.getVert_eq_start_iff (by omega)).mp hu_eq
    omega
  let w_escape : G.Walk (p.getVert 1) (q.getVert 1) :=
    (p.drop 1).append (Walk.cons hadj_q23.symm (Walk.cons hadj_q12.symm .nil))
  have hw_supp : ∀ w ∈ w_escape.support, w ∈ S := fun w hw ↦ by
    rw [Walk.mem_support_append_iff, Walk.support_cons, Walk.support_cons, Walk.support_nil] at hw
    rcases hw with h1 | h2
    · exact hdrop_supp w h1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl
      · exact hxnS
      · exact hy2S
      · exact hy1S
  have hreach : (G.induce S).Reachable ⟨p.getVert 1, hx1S⟩ ⟨q.getVert 1, hy1S⟩ :=
    ⟨w_escape.induce S hw_supp⟩
  obtain ⟨rS, hrS, -⟩ := hreach.exists_isInducedPath_length_eq_dist
  let r := rS.map (Embedding.induce S).toHom
  have hr : r.IsInducedPath := hrS.map_embedding (Embedding.induce S)
  have hr_supp : ∀ w ∈ r.support, w ∈ S := by
    intro w hw
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨z, -, rfl⟩ := hw
    exact z.property
  have hu_notMem : u ∉ r.support := fun hu_mem ↦ by
    rcases hr_supp u hu_mem with ⟨-, hne⟩ | hu_y1 | hu_y2
    · exact hne rfl
    · exact hq1 (hu_y1 ▸ p.start_mem_support)
    · exact hq2 (hu_y2 ▸ p.start_mem_support)
  have hr_len : 2 ≤ r.length := by
    by_contra! hlt
    have hr01 : r.length = 0 ∨ r.length = 1 := by omega
    rcases hr01 with hr0 | hr1
    · have heq : p.getVert 1 = q.getVert 1 := Walk.eq_of_length_eq_zero hr0
      exact hq1 (heq ▸ p.getVert_mem_support 1)
    · have hadj11 : G.Adj (p.getVert 1) (q.getVert 1) := r.adj_of_length_eq_one hr1
      exact hnadj11 hadj11.symm
  have hadj_u_x1 : G.Adj u (p.getVert 1) := by simpa using p.adj_getVert_succ (i := 0) (by omega)
  have hnadj_u_y2 : ¬ G.Adj u (q.getVert 2) := by
    intro hadj
    have : G.Adj (q.getVert 0) (q.getVert 2) := by simpa using hadj
    have hcons := (hq.adj_getVert_iff (by omega) (by omega)).mp this
    omega
  exact not_isChordal_of_isInducedPath_fan hG hr hr_len hu_notMem hadj_u_x1 hadj_q01
    fun t ht0 htl hadj_ut ↦ by
      rcases hr_supp (r.getVert t) (r.getVert_mem_support t) with ⟨hmem_p, hne_u⟩ | hy1 | hy2
      · obtain ⟨m, hm_eq, hm_le⟩ := Walk.mem_support_iff_exists_getVert.mp hmem_p
        have hadj_0m : G.Adj (p.getVert 0) (p.getVert m) := by simpa [hm_eq] using hadj_ut
        have hm1 : m = 1 := by
          have := (hp.adj_getVert_iff (by omega) hm_le).mp hadj_0m
          omega
        rw [hm1] at hm_eq
        have := (hr.isPath.getVert_eq_start_iff (by omega)).mp hm_eq.symm
        omega
      · have := (hr.isPath.getVert_eq_end_iff (by omega)).mp hy1
        omega
      · exact hnadj_u_y2 (hy2 ▸ hadj_ut)

/-- In a chordal simple graph `G`, if `p : G.Walk u v` is an induced path of length `≥ 2` and
`q : G.Walk u v` is an induced path of length `3` whose internal vertices `q.getVert 1` and
`q.getVert 2` lie outside `p.support`, then `G.Adj (q.getVert 2) (p.getVert (p.length - 1))`. -/
theorem IsChordal.adj_getVert_two_of_isInducedPath_length_three {u v : V} {p q : G.Walk u v}
    (hG : G.IsChordal) (hp : p.IsInducedPath) (hplen : 2 ≤ p.length)
    (hq : q.IsInducedPath) (hqlen : q.length = 3)
    (hq1 : q.getVert 1 ∉ p.support) (hq2 : q.getVert 2 ∉ p.support) :
    G.Adj (q.getVert 2) (p.getVert (p.length - 1)) := by
  have hrev := hG.adj_getVert_one_of_isInducedPath_length_three hp.reverse
    (by simpa using hplen) hq.reverse (by simpa using hqlen)
    (by simpa [Walk.getVert_reverse, hqlen] using hq2)
    (by simpa [Walk.getVert_reverse, hqlen] using hq1)
  simpa [Walk.getVert_reverse, hqlen] using hrev

/-- **Chordal Length-Three Bridge Theorem**: in a chordal simple graph `G`, suppose `p : G.Walk u v`
is an induced path with `2 ≤ p.length` and `q : G.Walk u v` is an induced path with `q.length = 3`
whose internal vertices `q.getVert 1` and `q.getVert 2` avoid `p.support`. Then:
1. `G.Adj (q.getVert 1) (p.getVert 1)`,
2. `G.Adj (q.getVert 2) (p.getVert (p.length - 1))`, and
3. there exist indices `1 ≤ i ≤ j ≤ p.length - 1` such that along `p`, `q.getVert 1` is adjacent
   precisely to `p.getVert 0, …, p.getVert j` (`r ≤ j`) and `q.getVert 2` is adjacent precisely to
   `p.getVert i, …, p.getVert p.length` (`i ≤ r`). -/
theorem IsChordal.bridge_length_three_of_isInducedPath {u v : V} {p q : G.Walk u v}
    (hG : G.IsChordal) (hp : p.IsInducedPath) (hplen : 2 ≤ p.length)
    (hq : q.IsInducedPath) (hqlen : q.length = 3)
    (hq1 : q.getVert 1 ∉ p.support) (hq2 : q.getVert 2 ∉ p.support) :
    G.Adj (q.getVert 1) (p.getVert 1) ∧
      G.Adj (q.getVert 2) (p.getVert (p.length - 1)) ∧
      ∃ i j, 1 ≤ i ∧ i ≤ j ∧ j ≤ p.length - 1 ∧
        (∀ r ≤ p.length, G.Adj (q.getVert 1) (p.getVert r) ↔ r ≤ j) ∧
        (∀ r ≤ p.length, G.Adj (q.getVert 2) (p.getVert r) ↔ i ≤ r) := by
  classical
  have hy1_x1 := hG.adj_getVert_one_of_isInducedPath_length_three hp hplen hq hqlen hq1 hq2
  have hy2_xn1 := hG.adj_getVert_two_of_isInducedPath_length_three hp hplen hq hqlen hq1 hq2
  refine ⟨hy1_x1, hy2_xn1, ?_⟩
  have hy1_x0 : G.Adj (q.getVert 1) (p.getVert 0) := by
    simpa using (q.adj_getVert_succ (i := 0) (by omega)).symm
  have hy2_xn : G.Adj (q.getVert 2) (p.getVert p.length) := by
    have h := q.adj_getVert_succ (i := 2) (by omega)
    rw [show 2 + 1 = q.length by omega, q.getVert_length] at h
    simpa using h
  have hnadj_y1_xn : ¬ G.Adj (q.getVert 1) (p.getVert p.length) := by
    intro hadj
    have hv : p.getVert p.length = q.getVert 3 :=
      (p.getVert_length).trans ((q.getVert_length).symm.trans (congrArg q.getVert hqlen))
    rw [hv] at hadj
    have hcons := (hq.adj_getVert_iff (by omega) (by omega)).mp hadj
    omega
  have hnadj_y2_x0 : ¬ G.Adj (q.getVert 2) (p.getVert 0) := by
    intro hadj
    have h : G.Adj (q.getVert 2) (q.getVert 0) := by simpa using hadj
    have hcons := (hq.adj_getVert_iff (by omega) (by omega)).mp h
    omega
  let Jset : Finset ℕ := (Finset.Iic p.length).filter (fun r ↦ G.Adj (q.getVert 1) (p.getVert r))
  have h1_mem_J : 1 ∈ Jset := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), hy1_x1⟩
  have hJne : Jset.Nonempty := ⟨1, h1_mem_J⟩
  let j : ℕ := Jset.max' hJne
  have hj_mem := Finset.mem_filter.mp (Jset.max'_mem hJne)
  have hj_ge : 1 ≤ j := Jset.le_max' 1 h1_mem_J
  have hj_le_len : j ≤ p.length := Finset.mem_Iic.mp hj_mem.1
  have hj_lt_len : j ≤ p.length - 1 := by
    have hne : j ≠ p.length := fun h ↦ hnadj_y1_xn (h ▸ hj_mem.2)
    omega
  have hy1_iff (r : ℕ) (hr : r ≤ p.length) : G.Adj (q.getVert 1) (p.getVert r) ↔ r ≤ j :=
    ⟨fun hadj ↦ Jset.le_max' r (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hr, hadj⟩),
      fun hrj ↦ hG.adj_getVert_of_isInducedPath hp hq1 hj_le_len
        hy1_x0 hj_mem.2 (Nat.zero_le r) hrj⟩
  let Iset : Finset ℕ := (Finset.Iic p.length).filter (fun r ↦ G.Adj (q.getVert 2) (p.getVert r))
  have hIne : Iset.Nonempty :=
    ⟨p.length - 1, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), hy2_xn1⟩⟩
  let i : ℕ := Iset.min' hIne
  have hi_mem := Finset.mem_filter.mp (Iset.min'_mem hIne)
  have hi_le : i ≤ p.length - 1 :=
    Iset.min'_le (p.length - 1) (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), hy2_xn1⟩)
  have hi_ge : 1 ≤ i := by
    have hne : i ≠ 0 := fun h ↦ hnadj_y2_x0 (h ▸ hi_mem.2)
    omega
  have hy2_iff (r : ℕ) (hr : r ≤ p.length) : G.Adj (q.getVert 2) (p.getVert r) ↔ i ≤ r :=
    ⟨fun hadj ↦ Iset.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hr, hadj⟩),
      fun hri ↦ hG.adj_getVert_of_isInducedPath hp hq2 le_rfl
        hi_mem.2 hy2_xn hri hr⟩
  refine ⟨i, j, hi_ge, ?_, hj_lt_len, hy1_iff, hy2_iff⟩
  by_contra hji
  have hlt : j < i := by omega
  let seg := (p.take i).drop j
  have hseg : seg.IsInducedPath := (hp.take i).drop j
  have hseg_len : seg.length = i - j := by
    simp only [seg, Walk.drop_length, Walk.take_length]; omega
  have hseg_get {t : ℕ} (ht : t ≤ i - j) : seg.getVert t = p.getVert (j + t) := by
    rw [Walk.drop_getVert, p.take_getVert, Nat.min_eq_right (by omega)]
  have hseg_supp {w : V} (hw : w ∈ seg.support) : ∃ t ≤ i - j, p.getVert (j + t) = w := by
    obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    exact ⟨t, hseg_len ▸ ht, (hseg_get (hseg_len ▸ ht)).symm⟩
  let P' : G.Walk ((p.take i).getVert j) (q.getVert 2) :=
    seg.append hi_mem.2.symm.toWalk
  have hP' : P'.IsInducedPath := by
    refine Walk.IsInducedPath.append hseg hi_mem.2.symm.isInducedPath_toWalk
      (fun a ha b hb hab ↦ ?_) (fun a ha hne_a b hb hne_b hadj_ab ↦ ?_)
    · subst hab
      simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | ha_y2
      · rfl
      · obtain ⟨t, -, hpt⟩ := hseg_supp ha
        exact (hq2 (ha_y2 ▸ hpt ▸ p.getVert_mem_support _)).elim
    · simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact (hne_b rfl).elim
      · obtain ⟨t, ht_le, rfl⟩ := hseg_supp ha
        have hge : i ≤ j + t := (hy2_iff (j + t) (by omega)).mp hadj_ab.symm
        have hti : j + t = i := by omega
        exact hne_a (hti ▸ rfl)
  have hP'_len : 2 ≤ P'.length := by
    simp only [P', Walk.length_append, hseg_len, Adj.length_toWalk]; omega
  have hy1_y2 : G.Adj (q.getVert 1) (q.getVert 2) := q.adj_getVert_succ (by omega)
  have hy1_notMem : q.getVert 1 ∉ P'.support := by
    intro hmem
    rw [Walk.mem_support_append_iff] at hmem
    rcases hmem with h1 | h2
    · obtain ⟨t, -, hpt⟩ := hseg_supp h1
      exact hq1 (hpt ▸ p.getVert_mem_support _)
    · simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h1 | h2
      · exact hq1 (h1 ▸ p.getVert_mem_support _)
      · exact hy1_y2.ne h2
  have hy1_start : G.Adj (q.getVert 1) ((p.take i).getVert j) := by
    rw [p.take_getVert, Nat.min_eq_right (by omega)]
    exact hj_mem.2
  exact not_isChordal_of_isInducedPath_fan hG hP' hP'_len hy1_notMem hy1_start hy1_y2
    fun t ht0 htl hadjt ↦ by
      simp only [P', Walk.length_append, hseg_len, Adj.length_toWalk] at htl
      have ht_le : t ≤ seg.length := by omega
      have hget : P'.getVert t = p.getVert (j + t) := by
        dsimp only [P']
        rw [Walk.getVert_append']
        split_ifs
        exact hseg_get (hseg_len ▸ ht_le)
      rw [hget] at hadjt
      have hle_j : j + t ≤ j := (hy1_iff (j + t) (by omega)).mp hadjt
      omega

end ChordalIntervals

/-! ### 3. Dirac–Farber–Jamison Simplicial Induced-Path Theorem -/

section SimplicialPaths

variable {V : Type*} {G : SimpleGraph V}

private lemma sep_component_disjoint_not_adj {u v : V} {S : Set V} (hsep : G.IsVertexSep u v S)
    {a b : V} (ha : a ∈ {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ w ∈ r.support, w ∉ S})
    (hb : b ∈ {z | z ∉ S ∧ ∃ r : G.Walk v z, ∀ w ∈ r.support, w ∉ S}) :
    a ≠ b ∧ ¬ G.Adj a b := by
  rcases ha with ⟨-, ra, hra⟩
  rcases hb with ⟨-, rb, hrb⟩
  obtain ⟨hS_u, hS_v, hS_walk⟩ := isVertexSep_iff.mp hsep
  refine ⟨fun h ↦ ?_, fun hadj ↦ ?_⟩
  · subst h
    obtain ⟨w, hw, hwS⟩ := hS_walk (ra.append rb.reverse)
    rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hw
    exact hw.elim (fun h ↦ hra w h hwS) (fun h ↦ hrb w h hwS)
  · obtain ⟨w, hw, hwS⟩ := hS_walk (ra.append (Walk.cons hadj rb.reverse))
    rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons, Walk.support_reverse,
      List.mem_reverse] at hw
    rcases hw with hw1 | rfl | hw2
    · exact hra w hw1 hwS
    · exact hra w ra.end_mem_support hwS
    · exact hrb w hw2 hwS

private lemma exists_isSimplicial_in_sep_component [Finite V] (hG : G.IsChordal) {u : V}
    {S : Set V} (huS : u ∉ S) (hScl : G.IsClique S) :
    ∃ s ∈ {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ w ∈ r.support, w ∉ S}, G.IsSimplicial s := by
  let Cu : Set V := {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ w ∈ r.support, w ∉ S}
  have huCu : u ∈ Cu := ⟨huS, .nil, by simp [huS]⟩
  have hN (z : V) (hz : z ∈ Cu) : G.neighborSet z ⊆ Cu ∪ S := fun y hzy ↦ by
    by_cases hyS : y ∈ S
    · exact .inr hyS
    · rcases hz with ⟨-, rz, hrz⟩
      have hadj : G.Adj z y := hzy
      refine .inl ⟨hyS, rz.concat hadj, fun w hw ↦ ?_⟩
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
      exact hw.elim (hrz w) (fun hwy ↦ hwy ▸ hyS)
  have hlift (z : ↥(Cu ∪ S)) (hzCu : z.val ∈ Cu) (hzs : (G.induce (Cu ∪ S)).IsSimplicial z) :
      G.IsSimplicial z.val := by
    rw [isSimplicial_iff] at hzs ⊢
    intro a ha b hb hne
    exact hzs (x := ⟨a, hN z.val hzCu ha⟩) ha (y := ⟨b, hN z.val hzCu hb⟩) hb
      (Subtype.coe_ne_coe.mp hne)
  by_cases htop : G.induce (Cu ∪ S) = ⊤
  · refine ⟨u, huCu, hlift ⟨u, .inl huCu⟩ huCu ?_⟩
    rw [htop]
    exact isSimplicial_top _
  · obtain ⟨a, b, hne, hnadj, hsa, hsb⟩ :=
      (hG.induce (Cu ∪ S)).exists_two_not_adj_isSimplicial_of_ne_top htop
    by_cases haCu : a.val ∈ Cu
    · exact ⟨a.val, haCu, hlift a haCu hsa⟩
    · by_cases hbCu : b.val ∈ Cu
      · exact ⟨b.val, hbCu, hlift b hbCu hsb⟩
      · exact (hnadj (hScl (a.property.resolve_left haCu) (b.property.resolve_left hbCu)
          (Subtype.coe_ne_coe.mpr hne))).elim

private lemma exists_isInducedPath_from_sep_component {u x s : V} {S : Set V}
    (hux : G.Adj u x)
    (hs : s ∈ {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ w ∈ r.support, w ∉ S}) :
    ∃ p : G.Walk s x, p.IsInducedPath ∧
      ∀ w ∈ p.support, w ≠ x → w ∈ {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ t ∈ r.support, t ∉ S} := by
  classical
  let Cu : Set V := {z | z ∉ S ∧ ∃ r : G.Walk u z, ∀ t ∈ r.support, t ∉ S}
  rcases hs with ⟨hsS, rs, hrs⟩
  have hrs_Cu : ∀ w ∈ rs.support, w ∈ Cu := fun w hw ↦
    ⟨hrs w hw, rs.takeUntil w hw, fun t ht ↦ hrs t (rs.support_takeUntil_subset_support hw ht)⟩
  let q : G.Walk s x := rs.reverse.concat hux
  have hq_supp : ∀ w ∈ q.support, w ∈ Cu ∪ {x} := fun w hw ↦ by
    rw [Walk.support_concat, List.mem_append, List.mem_singleton, Walk.support_reverse,
      List.mem_reverse] at hw
    exact hw.elim (fun h ↦ .inl (hrs_Cu w h)) .inr
  have hreach : (G.induce (Cu ∪ {x})).Reachable ⟨s, .inl ⟨hsS, rs, hrs⟩⟩ ⟨x, .inr rfl⟩ :=
    ⟨q.induce (Cu ∪ {x}) hq_supp⟩
  obtain ⟨p₀, hp₀, -⟩ := hreach.exists_isInducedPath_length_eq_dist
  let p := p₀.map (Embedding.induce (Cu ∪ {x})).toHom
  have hp_supp : ∀ w ∈ p.support, w ≠ x → w ∈ Cu := fun w hw hne ↦ by
    rw [Walk.support_map, List.mem_map] at hw
    obtain ⟨z, -, rfl⟩ := hw
    exact z.property.resolve_right hne
  exact ⟨p, hp₀.map_embedding (Embedding.induce (Cu ∪ {x})), hp_supp⟩

/-- **Dirac–Farber–Jamison Simplicial Induced-Path Theorem (non-simplicial case)**: in any chordal
simple graph `G` on a finite vertex type `V`, every non-simplicial vertex `x` lies strictly in the
interior of an induced path between two distinct, non-adjacent simplicial vertices `s₁` and `s₂` of
`G`. -/
theorem IsChordal.exists_isInducedPath_between_isSimplicial_of_not_isSimplicial [Finite V]
    (hG : G.IsChordal) {x : V} (hx : ¬ G.IsSimplicial x) :
    ∃ s₁ s₂ : V, s₁ ≠ s₂ ∧ ¬ G.Adj s₁ s₂ ∧ G.IsSimplicial s₁ ∧ G.IsSimplicial s₂ ∧
      ∃ p : G.Walk s₁ s₂, p.IsInducedPath ∧ x ∈ p.support ∧ x ≠ s₁ ∧ x ≠ s₂ := by
  have hnot_cl : ¬ G.IsClique (G.neighborSet x) := fun hcl ↦ hx (isSimplicial_iff.mpr hcl)
  simp only [isClique_iff, Set.Pairwise, mem_neighborSet, not_forall, exists_prop] at hnot_cl
  obtain ⟨u, hxu, v, hxv, huv_ne, huv_nadj⟩ := hnot_cl
  obtain ⟨S, hS⟩ := G.exists_isMinVertexSep_of_ne_of_not_adj huv_ne huv_nadj
  have hScl : G.IsClique S := hG.isClique_of_isMinVertexSep hS
  have hsep : G.IsVertexSep u v S := (isMinVertexSep_iff.mp hS).1
  obtain ⟨huS, hvS, -⟩ := isVertexSep_iff.mp hsep
  obtain ⟨s₁, hs₁Cu, hs₁⟩ := exists_isSimplicial_in_sep_component hG huS hScl
  obtain ⟨s₂, hs₂Cv, hs₂⟩ := exists_isSimplicial_in_sep_component hG hvS hScl
  obtain ⟨p₁, hp₁, hp₁_supp⟩ := exists_isInducedPath_from_sep_component hxu.symm hs₁Cu
  obtain ⟨p₂, hp₂, hp₂_supp⟩ := exists_isInducedPath_from_sep_component hxv.symm hs₂Cv
  have hp : (p₁.append p₂.reverse).IsInducedPath := by
    refine Walk.IsInducedPath.append hp₁ hp₂.reverse
      (fun a ha b hb hab ↦ ?_) (fun a ha hax b hb hbx hadj ↦ ?_)
    · subst hab
      by_contra hax
      rw [Walk.support_reverse, List.mem_reverse] at hb
      exact (sep_component_disjoint_not_adj hsep (hp₁_supp a ha hax) (hp₂_supp a hb hax)).1 rfl
    · rw [Walk.support_reverse, List.mem_reverse] at hb
      exact (sep_component_disjoint_not_adj hsep (hp₁_supp a ha hax) (hp₂_supp b hb hbx)).2 hadj
  have hdisj12 := sep_component_disjoint_not_adj hsep hs₁Cu hs₂Cv
  refine ⟨s₁, s₂, hdisj12.1, hdisj12.2, hs₁, hs₂,
    p₁.append p₂.reverse, hp,
    (Walk.mem_support_append_iff p₁ p₂.reverse).mpr (.inl p₁.end_mem_support),
    fun h ↦ hx (h ▸ hs₁), fun h ↦ hx (h ▸ hs₂)⟩

/-- **Dirac–Farber–Jamison Simplicial Induced-Path Theorem**: in any chordal simple graph `G` on a
finite vertex type `V`, every vertex `x : V` lies on an induced path between two simplicial
vertices `s₁` and `s₂` of `G`. -/
theorem IsChordal.exists_isInducedPath_between_isSimplicial [Finite V]
    (hG : G.IsChordal) (x : V) :
    ∃ s₁ s₂ : V, G.IsSimplicial s₁ ∧ G.IsSimplicial s₂ ∧
      ∃ p : G.Walk s₁ s₂, p.IsInducedPath ∧ x ∈ p.support := by
  by_cases hx : G.IsSimplicial x
  · exact ⟨x, x, hx, hx, .nil, Walk.isInducedPath_nil x, by simp⟩
  · obtain ⟨s₁, s₂, -, -, hs₁, hs₂, p, hp, hxmem, -, -⟩ :=
      hG.exists_isInducedPath_between_isSimplicial_of_not_isSimplicial hx
    exact ⟨s₁, s₂, hs₁, hs₂, p, hp, hxmem⟩

end SimplicialPaths

end SimpleGraph
