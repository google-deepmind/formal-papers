module

public import PaperLib.Combinatorics.Hall.MasterMap
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-!
# Bipartite Matchings and $1$-to-$1$ Master Maps with Bounded-Outlier Degrees

Specializing the uniform $1$-to-$r$ master maps of `PaperLib.Combinatorics.Hall.MasterMap` to
$r = 1$ yields injective adjacency assignments from a finite source set `U` into a finite target
set `W`. When `U` and `W` are disjoint, these $1$-to-$1$ master maps correspond precisely to
matchings `M : G.Subgraph` covering `U` whose vertices lie in `U ∪ W` and whose edges run between
`U` and `W`. When `G` is bipartite with parts `U` and `W` (`G.IsBipartiteWith (U : Set V)
(W : Set V)`), every matching has edges only between `U` and `W` and support inside `U ∪ W`,
recovering Hall's bipartite matching theorem (`|S| ≤ #(G.neighborsIn W S)` for all `S ⊆ U`)
without any `[Fintype V]` assumption.

Via Hall's criterion and double-counting on edge pairs `(u, w)` between `S` and `G.neighborsIn W S`,
we prove a degree-based matching theorem allowing a single high-degree outlier on the target side:
if every `u ∈ U` has at least `p ≥ 1` neighbors in `W`, at most one vertex `w₀ ∈ W` has more than
`p` neighbors in `U`, and every `w ∈ W` has at most `2 * p - 1` neighbors in `U`, then a
$1$-to-$1$ master map from `U` to `W` (and hence, in the bipartite case, a matching covering `U`)
exists. Concrete witnesses on `Fin 6` and `Fin 7` show both joint non-vacuity and sharpness of the
upper bound `2 * p - 1`.

## Main declarations

- `SimpleGraph.isOneToRMasterMap_one_iff`, `SimpleGraph.IsOneToRMasterMap.injOn_of_one`,
  `SimpleGraph.isOneToRMasterMap_one_of_injOn`: characterization of $1$-to-$1$ master maps via
  `Set.InjOn`.
- `SimpleGraph.exists_isOneToRMasterMap_one_iff_exists_isMatching_of_disjoint`: equivalence with
  bipartite matchings `M : G.Subgraph` covering `U` inside `U ∪ W` when `Disjoint U W`.
- `SimpleGraph.IsBipartiteWith.exists_isMatching_iff_exists_isOneToRMasterMap_one`,
  `SimpleGraph.IsBipartiteWith.exists_isMatching_iff_hall`: bipartite matching equivalences and
  Hall's marriage theorem for `IsBipartiteWith`.
- `SimpleGraph.exists_isOneToRMasterMap_one_of_subsingleton_outlier`,
  `SimpleGraph.exists_isOneToRMasterMap_one_of_one_outlier`: bounded-outlier existence theorems for
  $1$-to-$1$ master maps over an arbitrary vertex type.
- `SimpleGraph.IsBipartiteWith.exists_isMatching_of_subsingleton_outlier`,
  `SimpleGraph.IsBipartiteWith.exists_isMatching_of_one_outlier`,
  `SimpleGraph.IsBipartiteWith.exists_isMatching_of_degree_le`: bipartite matching corollaries in
  terms of `G.degree`.
- `SimpleGraph.outlierPositiveGraph`, `SimpleGraph.exists_isMatching_outlierPositiveGraph`,
  `SimpleGraph.outlierSharpnessGraph`, `SimpleGraph.not_exists_isMatching_outlierSharpnessGraph`:
  concrete `Fin 6` realization at `p = 2` (`2 * p - 1 = 3`) and `Fin 7` sharpness witness showing
  `2 * p = 4` fails.

## References

* Jiangdong Ai, Stefanie Gerke, Gregory Gutin, *Kings in Multipartite Hypertournaments*,
  arXiv:2011.05878 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

section OneToOneMasterMaps

variable {V : Type*}

/-- Characterization of $1$-to-$1$ master maps: `G.IsOneToRMasterMap U W 1 m` holds if and only
if `m` sends every `u ∈ U` to an adjacent vertex in `W` and is injective on `U`. -/
@[grind =]
theorem isOneToRMasterMap_one_iff (G : SimpleGraph V) (U W : Finset V) (m : V → V) :
    G.IsOneToRMasterMap U W 1 m ↔
      (∀ u ∈ U, m u ∈ W ∧ G.Adj u (m u)) ∧ Set.InjOn m (U : Set V) := by
  classical
  rw [isOneToRMasterMap_iff_card_filter]
  refine and_congr_right fun hmap ↦ ⟨fun hcard u₁ hu₁ u₂ hu₂ heq ↦ ?_, fun hinj w _ ↦ ?_⟩
  · have hle := hcard (m u₁) (hmap u₁ hu₁).1
    exact Finset.card_le_one.mp hle u₁ (Finset.mem_filter.mpr ⟨hu₁, rfl⟩)
      u₂ (Finset.mem_filter.mpr ⟨hu₂, heq.symm⟩)
  · exact Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ ↦ by
      obtain ⟨hu₁U, hm₁⟩ := Finset.mem_filter.mp hu₁
      obtain ⟨hu₂U, hm₂⟩ := Finset.mem_filter.mp hu₂
      exact hinj hu₁U hu₂U (hm₁.trans hm₂.symm)

/-- A $1$-to-$1$ master map from `U` to `W` is injective on `U`. -/
theorem IsOneToRMasterMap.injOn_of_one {G : SimpleGraph V} {U W : Finset V} {m : V → V}
    (hm : G.IsOneToRMasterMap U W 1 m) : Set.InjOn m (U : Set V) :=
  ((isOneToRMasterMap_one_iff G U W m).mp hm).2

/-- Constructing a $1$-to-$1$ master map from `U` to `W` from adjacency and injectivity on `U`. -/
theorem isOneToRMasterMap_one_of_injOn {G : SimpleGraph V} {U W : Finset V} {m : V → V}
    (hmap : ∀ u ∈ U, m u ∈ W ∧ G.Adj u (m u)) (hinj : Set.InjOn m (U : Set V)) :
    G.IsOneToRMasterMap U W 1 m :=
  (isOneToRMasterMap_one_iff G U W m).mpr ⟨hmap, hinj⟩

/-- Subgraph matching characterization of $1$-to-$1$ master maps for disjoint finite sets `U` and
`W`: a $1$-to-$1$ master map from `U` to `W` exists if and only if `G` has a matching subgraph `M`
covering `U` whose vertices lie in `U ∪ W` and whose edges join `U` to `W`. -/
theorem exists_isOneToRMasterMap_one_iff_exists_isMatching_of_disjoint
    {G : SimpleGraph V} {U W : Finset V} (hdisj : Disjoint U W) :
    (∃ m, G.IsOneToRMasterMap U W 1 m) ↔
      ∃ M : G.Subgraph, M.IsMatching ∧ (U : Set V) ⊆ M.verts ∧
        M.verts ⊆ (U : Set V) ∪ (W : Set V) ∧
        ∀ ⦃u v : V⦄, M.Adj u v → (u ∈ U ∧ v ∈ W) ∨ (u ∈ W ∧ v ∈ U) := by
  classical
  constructor
  · rintro ⟨m, hm⟩
    obtain ⟨hmap, hinj⟩ := (isOneToRMasterMap_one_iff G U W m).mp hm
    let M : G.Subgraph :=
      { verts := (U : Set V) ∪ m '' (U : Set V)
        Adj := fun u v ↦ (u ∈ U ∧ v = m u) ∨ (v ∈ U ∧ u = m v)
        adj_sub := by
          rintro u v (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
          · exact (hmap u hu).2
          · exact (hmap v hv).2.symm
        edge_vert := by
          rintro u v (⟨hu, _⟩ | ⟨hv, rfl⟩)
          · exact Or.inl hu
          · exact Or.inr ⟨v, hv, rfl⟩
        symm := ⟨fun _ _ h ↦ h.symm⟩ }
    refine ⟨M, ?_, fun _ hx ↦ Or.inl hx, ?_, ?_⟩
    · intro x hx
      rcases hx with hxU | ⟨u, huU, rfl⟩
      · refine ⟨m x, Or.inl ⟨hxU, rfl⟩, ?_⟩
        rintro y (⟨_, rfl⟩ | ⟨hyU, hmy⟩)
        · rfl
        · exact (Finset.disjoint_left.mp hdisj hxU (hmy ▸ (hmap y hyU).1)).elim
      · refine ⟨u, Or.inr ⟨huU, rfl⟩, ?_⟩
        rintro y (⟨hmuU, _⟩ | ⟨hyU, hmy⟩)
        · exact (Finset.disjoint_left.mp hdisj hmuU (hmap u huU).1).elim
        · exact (hinj huU hyU hmy).symm
    · rintro x (hxU | ⟨u, huU, rfl⟩)
      · exact Or.inl hxU
      · exact Or.inr (hmap u huU).1
    · rintro u v (⟨hu, rfl⟩ | ⟨hv, rfl⟩)
      · exact Or.inl ⟨hu, (hmap u hu).1⟩
      · exact Or.inr ⟨(hmap v hv).1, hv⟩
  · rintro ⟨M, hM, hUsub, _, hbip⟩
    let m : V → V := fun u ↦ if hu : u ∈ U then (hM (hUsub hu)).choose else u
    have hm_adj : ∀ u ∈ U, M.Adj u (m u) := fun u hu ↦ by
      simpa only [m, hu, ↓reduceDIte] using (hM (hUsub hu)).choose_spec.1
    refine ⟨m, isOneToRMasterMap_one_of_injOn (fun u hu ↦ ?_) (fun u₁ hu₁ u₂ hu₂ heq ↦ ?_)⟩
    · have hadj := hm_adj u hu
      have huW : u ∉ W := Finset.disjoint_left.mp hdisj hu
      rcases hbip hadj with ⟨_, hmw⟩ | ⟨hu', _⟩
      · exact ⟨hmw, M.adj_sub hadj⟩
      · exact (huW hu').elim
    · exact hM.eq_of_adj_right (hm_adj u₁ hu₁) (heq ▸ hm_adj u₂ hu₂)

/-- In a bipartite graph with finite parts `U` and `W`, a matching covering `U` exists if and
only if a $1$-to-$1$ master map from `U` to `W` exists. -/
theorem IsBipartiteWith.exists_isMatching_iff_exists_isOneToRMasterMap_one
    {G : SimpleGraph V} {U W : Finset V} (hbip : G.IsBipartiteWith (U : Set V) (W : Set V)) :
    (∃ M : G.Subgraph, M.IsMatching ∧ (U : Set V) ⊆ M.verts) ↔
      ∃ m, G.IsOneToRMasterMap U W 1 m := by
  have hdisj : Disjoint U W := Finset.disjoint_coe.mp hbip.disjoint
  rw [exists_isOneToRMasterMap_one_iff_exists_isMatching_of_disjoint hdisj]
  constructor
  · rintro ⟨M, hM, hUsub⟩
    refine ⟨M, hM, hUsub, fun v hv ↦ ?_, fun _ _ huv ↦ hbip.mem_of_adj (M.adj_sub huv)⟩
    obtain ⟨w, hvw, -⟩ := hM hv
    exact (hbip.mem_of_adj (M.adj_sub hvw)).elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  · rintro ⟨M, hM, hUsub, _⟩
    exact ⟨M, hM, hUsub⟩

/-- Hall's marriage theorem for bipartite matchings on arbitrary (possibly infinite) vertex types:
given `G.IsBipartiteWith (U : Set V) (W : Set V)` with finite `U` and `W`, `G` admits a matching
covering `U` if and only if `S.card ≤ (G.neighborsIn W S).card` for every `S ⊆ U`. -/
theorem IsBipartiteWith.exists_isMatching_iff_hall
    {G : SimpleGraph V} {U W : Finset V} (hbip : G.IsBipartiteWith (U : Set V) (W : Set V)) :
    (∃ M : G.Subgraph, M.IsMatching ∧ (U : Set V) ⊆ M.verts) ↔
      ∀ S ⊆ U, S.card ≤ (G.neighborsIn W S).card := by
  rw [hbip.exists_isMatching_iff_exists_isOneToRMasterMap_one, exists_isOneToRMasterMap_iff_hall]
  simp_rw [one_mul]

end OneToOneMasterMaps

section BoundedOutlier

private lemma card_mul_le_sum_neighborsIn {V : Type*} {G : SimpleGraph V}
    {U W S : Finset V} {p : ℕ} (hSU : S ⊆ U)
    (hU : ∀ u ∈ U, p ≤ (G.neighborsIn W {u}).card) :
    S.card * p ≤ ∑ w ∈ G.neighborsIn W S, (G.neighborsIn S {w}).card := by
  classical
  let N : Finset V := G.neighborsIn W S
  let E : Finset (V × V) := (S ×ˢ N).filter fun e ↦ G.Adj e.1 e.2
  have hNW : N ⊆ W := neighborsIn_subset G W S
  have hmaps1 : Set.MapsTo Prod.fst (E : Set (V × V)) (S : Set V) := fun e he ↦
    (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
  have hmaps2 : Set.MapsTo Prod.snd (E : Set (V × V)) (N : Set V) := fun e he ↦
    (Finset.mem_product.mp (Finset.mem_filter.mp he).1).2
  have hE_left : S.card * p ≤ E.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps1]
    have hsum : ∑ u ∈ S, p ≤ ∑ u ∈ S, (E.filter fun e ↦ e.1 = u).card := by
      refine Finset.sum_le_sum fun u huS ↦ ?_
      have hbij : (E.filter fun e ↦ e.1 = u).card = (G.neighborsIn W {u}).card := by
        rw [card_neighborsIn_singleton_eq_card_filter]
        refine Finset.card_bij (fun e _ ↦ e.2) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
          (fun w hw ↦ ?_)
        · obtain ⟨heE, he1⟩ := Finset.mem_filter.mp he
          obtain ⟨heP, hadj⟩ := Finset.mem_filter.mp heE
          exact Finset.mem_filter.mpr ⟨hNW (Finset.mem_product.mp heP).2, (he1 ▸ hadj).symm⟩
        · exact Prod.ext ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
            heq
        · obtain ⟨hwW, hwu⟩ := Finset.mem_filter.mp hw
          have hwN : w ∈ N := mem_neighborsIn.mpr ⟨hwW, u, huS, hwu.symm⟩
          exact ⟨(u, w), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huS, hwN⟩, hwu.symm⟩, rfl⟩, rfl⟩
      rw [hbij]
      exact hU u (hSU huS)
    simpa only [Finset.sum_const, smul_eq_mul] using hsum
  have hE_right : E.card = ∑ w ∈ N, (G.neighborsIn S {w}).card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps2]
    refine Finset.sum_congr rfl fun w hwN ↦ ?_
    rw [card_neighborsIn_singleton_eq_card_filter]
    refine Finset.card_bij (fun e _ ↦ e.1) (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ heq ↦ ?_)
      (fun u hu ↦ ?_)
    · obtain ⟨heE, he2⟩ := Finset.mem_filter.mp he
      obtain ⟨heP, hadj⟩ := Finset.mem_filter.mp heE
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp heP).1, he2 ▸ hadj⟩
    · exact Prod.ext heq ((Finset.mem_filter.mp he₁).2.trans (Finset.mem_filter.mp he₂).2.symm)
    · obtain ⟨huS, huw⟩ := Finset.mem_filter.mp hu
      exact ⟨(u, w), Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huS, hwN⟩, huw⟩, rfl⟩, rfl⟩
  exact hE_left.trans_eq hE_right

private lemma card_neighborsIn_singleton_eq_degree_left {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U W : Finset V}
    (hbip : G.IsBipartiteWith (U : Set V) (W : Set V)) {u : V} (hu : u ∈ U) :
    (G.neighborsIn W {u}).card = G.degree u := by
  rw [card_neighborsIn_singleton_eq_card_filter, ← card_neighborFinset_eq_degree,
    isBipartiteWith_neighborFinset hbip hu]
  exact congrArg Finset.card (Finset.filter_congr fun w _ ↦ G.adj_comm w u)

private lemma card_neighborsIn_singleton_eq_degree_right {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U W : Finset V}
    (hbip : G.IsBipartiteWith (U : Set V) (W : Set V)) {w : V} (hw : w ∈ W) :
    (G.neighborsIn U {w}).card = G.degree w := by
  rw [card_neighborsIn_singleton_eq_card_filter, ← card_neighborFinset_eq_degree,
    isBipartiteWith_neighborFinset' hbip hw]

variable {V : Type*}

/-- Bounded-outlier criterion for $1$-to-$1$ master maps on an arbitrary vertex type: if `1 ≤ p`,
every `u ∈ U` has at least `p` neighbors in `W`, at most one `w ∈ W` has more than `p` neighbors
in `U`, and every `w ∈ W` has at most `2 * p - 1` neighbors in `U`, then a $1$-to-$1$ master map
from `U` to `W` exists. -/
theorem exists_isOneToRMasterMap_one_of_subsingleton_outlier
    {G : SimpleGraph V} {U W : Finset V} {p : ℕ} (hp : 1 ≤ p)
    (hU : ∀ u ∈ U, p ≤ (G.neighborsIn W {u}).card)
    (huniq : ∀ w₁ ∈ W, ∀ w₂ ∈ W,
      p < (G.neighborsIn U {w₁}).card → p < (G.neighborsIn U {w₂}).card → w₁ = w₂)
    (hbound : ∀ w ∈ W, (G.neighborsIn U {w}).card ≤ 2 * p - 1) :
    ∃ m, G.IsOneToRMasterMap U W 1 m := by
  classical
  rw [exists_isOneToRMasterMap_iff_hall]
  intro S hSU
  simp only [one_mul]
  by_contra! hlt
  have hNW : G.neighborsIn W S ⊆ W := neighborsIn_subset G W S
  have hdc : S.card * p ≤ ∑ w ∈ G.neighborsIn W S, (G.neighborsIn S {w}).card :=
    card_mul_le_sum_neighborsIn hSU hU
  have hle_U : ∀ w : V, (G.neighborsIn S {w}).card ≤ (G.neighborsIn U {w}).card := fun w ↦
    Finset.card_le_card (neighborsIn_mono_left hSU)
  by_cases hex : ∃ w₀ ∈ G.neighborsIn W S, p < (G.neighborsIn U {w₀}).card
  · obtain ⟨w₀, hw₀N, hw₀gt⟩ := hex
    have hsum_split : (G.neighborsIn S {w₀}).card +
        ∑ w ∈ (G.neighborsIn W S).erase w₀, (G.neighborsIn S {w}).card =
        ∑ w ∈ G.neighborsIn W S, (G.neighborsIn S {w}).card :=
      Finset.add_sum_erase (G.neighborsIn W S) (fun w ↦ (G.neighborsIn S {w}).card) hw₀N
    have h_other : ∀ w ∈ (G.neighborsIn W S).erase w₀, (G.neighborsIn S {w}).card ≤ p := by
      intro w hw
      have hne : w ≠ w₀ := (Finset.mem_erase.mp hw).1
      have hwW : w ∈ W := hNW (Finset.mem_erase.mp hw).2
      have hnotgt : ¬ p < (G.neighborsIn U {w}).card := fun hgt ↦
        hne (huniq w hwW w₀ (hNW hw₀N) hgt hw₀gt)
      exact (hle_U w).trans (not_lt.mp hnotgt)
    have h_erase_sum : ∑ w ∈ (G.neighborsIn W S).erase w₀, (G.neighborsIn S {w}).card ≤
        ((G.neighborsIn W S).erase w₀).card * p := by
      simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum h_other
    have h_w₀ : (G.neighborsIn S {w₀}).card ≤ 2 * p - 1 :=
      (hle_U w₀).trans (hbound w₀ (hNW hw₀N))
    have hN_card : ((G.neighborsIn W S).erase w₀).card + 1 = (G.neighborsIn W S).card :=
      Finset.card_erase_add_one hw₀N
    have hS_ge : ((G.neighborsIn W S).erase w₀).card + 2 ≤ S.card :=
      Nat.succ_le_of_lt (hN_card ▸ hlt)
    have hmul : ((G.neighborsIn W S).erase w₀).card * p + 2 * p ≤ S.card * p := by
      rw [← add_mul]
      exact Nat.mul_le_mul_right p hS_ge
    have hupper : ∑ w ∈ G.neighborsIn W S, (G.neighborsIn S {w}).card ≤
        (2 * p - 1) + ((G.neighborsIn W S).erase w₀).card * p := by
      rw [← hsum_split]
      exact Nat.add_le_add h_w₀ h_erase_sum
    have hcontr : ((G.neighborsIn W S).erase w₀).card * p + 2 * p ≤
        (2 * p - 1) + ((G.neighborsIn W S).erase w₀).card * p :=
      hmul.trans (hdc.trans hupper)
    have hcomm : ((G.neighborsIn W S).erase w₀).card * p + 2 * p ≤
        ((G.neighborsIn W S).erase w₀).card * p + (2 * p - 1) := by
      simpa only [Nat.add_comm (2 * p - 1)] using hcontr
    have hp2 : 2 * p ≤ 2 * p - 1 := Nat.le_of_add_le_add_left hcomm
    omega
  · push Not at hex
    have hsum_le : ∑ w ∈ G.neighborsIn W S, (G.neighborsIn S {w}).card ≤
        (G.neighborsIn W S).card * p := by
      simpa only [Finset.sum_const, smul_eq_mul] using
        Finset.sum_le_sum fun w hw ↦ (hle_U w).trans (hex w hw)
    have hmul : S.card * p ≤ (G.neighborsIn W S).card * p := hdc.trans hsum_le
    exact absurd (Nat.le_of_mul_le_mul_right hmul hp) (not_le_of_gt hlt)

/-- Corollary of `SimpleGraph.exists_isOneToRMasterMap_one_of_subsingleton_outlier` with an
explicitly named outlier vertex `w₀ : V`. -/
theorem exists_isOneToRMasterMap_one_of_one_outlier
    {G : SimpleGraph V} {U W : Finset V} {p : ℕ} (w₀ : V) (hp : 1 ≤ p)
    (hU : ∀ u ∈ U, p ≤ (G.neighborsIn W {u}).card)
    (hother : ∀ w ∈ W, w ≠ w₀ → (G.neighborsIn U {w}).card ≤ p)
    (hbound : ∀ w ∈ W, (G.neighborsIn U {w}).card ≤ 2 * p - 1) :
    ∃ m, G.IsOneToRMasterMap U W 1 m := by
  refine exists_isOneToRMasterMap_one_of_subsingleton_outlier hp hU ?_ hbound
  intro w₁ hw₁ w₂ hw₂ hgt₁ hgt₂
  have h₁ : w₁ = w₀ := by
    by_contra hne
    exact absurd hgt₁ (not_lt.mpr (hother w₁ hw₁ hne))
  have h₂ : w₂ = w₀ := by
    by_contra hne
    exact absurd hgt₂ (not_lt.mpr (hother w₂ hw₂ hne))
  exact h₁.trans h₂.symm

/-- Bipartite matching theorem with at most one bounded-degree outlier: if `G` is bipartite with
finite parts `U` and `W`, `1 ≤ p`, every `u ∈ U` has degree at least `p`, at most one vertex in `W`
has degree strictly greater than `p`, and every `w ∈ W` has degree at most `2 * p - 1`, then `G`
admits a matching covering `U`. -/
theorem IsBipartiteWith.exists_isMatching_of_subsingleton_outlier
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U W : Finset V} {p : ℕ} (hbip : G.IsBipartiteWith (U : Set V) (W : Set V))
    (hp : 1 ≤ p) (hU : ∀ u ∈ U, p ≤ G.degree u)
    (huniq : ∀ w₁ ∈ W, ∀ w₂ ∈ W, p < G.degree w₁ → p < G.degree w₂ → w₁ = w₂)
    (hbound : ∀ w ∈ W, G.degree w ≤ 2 * p - 1) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (U : Set V) ⊆ M.verts := by
  rw [hbip.exists_isMatching_iff_exists_isOneToRMasterMap_one]
  refine exists_isOneToRMasterMap_one_of_subsingleton_outlier hp (fun u hu ↦ ?_)
    (fun w₁ hw₁ w₂ hw₂ hgt₁ hgt₂ ↦ ?_) (fun w hw ↦ ?_)
  · rw [card_neighborsIn_singleton_eq_degree_left hbip hu]
    exact hU u hu
  · rw [card_neighborsIn_singleton_eq_degree_right hbip hw₁] at hgt₁
    rw [card_neighborsIn_singleton_eq_degree_right hbip hw₂] at hgt₂
    exact huniq w₁ hw₁ w₂ hw₂ hgt₁ hgt₂
  · rw [card_neighborsIn_singleton_eq_degree_right hbip hw]
    exact hbound w hw

/-- Bipartite matching theorem with an explicit outlier vertex `w₀ : V`: if `G` is bipartite with
finite parts `U` and `W`, `1 ≤ p`, every `u ∈ U` has degree at least `p`, every `w ∈ W` distinct
from `w₀` has degree at most `p`, and every `w ∈ W` has degree at most `2 * p - 1`, then `G` admits
a matching covering `U`. -/
theorem IsBipartiteWith.exists_isMatching_of_one_outlier
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U W : Finset V} {p : ℕ} (hbip : G.IsBipartiteWith (U : Set V) (W : Set V))
    (w₀ : V) (hp : 1 ≤ p) (hU : ∀ u ∈ U, p ≤ G.degree u)
    (hother : ∀ w ∈ W, w ≠ w₀ → G.degree w ≤ p)
    (hbound : ∀ w ∈ W, G.degree w ≤ 2 * p - 1) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (U : Set V) ⊆ M.verts := by
  refine hbip.exists_isMatching_of_subsingleton_outlier hp hU ?_ hbound
  intro w₁ hw₁ w₂ hw₂ hgt₁ hgt₂
  have h₁ : w₁ = w₀ := by
    by_contra hne
    exact absurd hgt₁ (not_lt.mpr (hother w₁ hw₁ hne))
  have h₂ : w₂ = w₀ := by
    by_contra hne
    exact absurd hgt₂ (not_lt.mpr (hother w₂ hw₂ hne))
  exact h₁.trans h₂.symm

/-- Degree-bounded bipartite matching theorem without outliers: if `G` is bipartite with finite
parts `U` and `W`, `1 ≤ p`, every `u ∈ U` has degree at least `p`, and every `w ∈ W` has degree at
most `p`, then `G` admits a matching covering `U`. -/
theorem IsBipartiteWith.exists_isMatching_of_degree_le
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U W : Finset V} {p : ℕ} (hbip : G.IsBipartiteWith (U : Set V) (W : Set V))
    (hp : 1 ≤ p) (hU : ∀ u ∈ U, p ≤ G.degree u) (hW : ∀ w ∈ W, G.degree w ≤ p) :
    ∃ M : G.Subgraph, M.IsMatching ∧ (U : Set V) ⊆ M.verts :=
  hbip.exists_isMatching_of_subsingleton_outlier hp hU
    (fun w₁ hw₁ _ _ hgt₁ _ ↦ absurd hgt₁ (not_lt.mpr (hW w₁ hw₁)))
    (fun w hw ↦ (hW w hw).trans (by omega))

end BoundedOutlier

section Witnesses

/-- Bipartite simple graph on `Fin 6` between `{0, 1, 2}` and `{3, 4, 5}` witnessing the positive
case `p = 2` of the one-outlier matching theorem: outlier `3` has degree `3 = 2 * 2 - 1`, while
`4` and `5` have degree `2`, and `{0, 1, 2}` all have degree at least `2`. -/
def outlierPositiveGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u = 0 ∧ (v = 3 ∨ v = 4)) ∨ (u = 1 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨
      (u = 2 ∧ (v = 3 ∨ v = 5))) ∨
    ((v = 0 ∧ (u = 3 ∨ u = 4)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4 ∨ u = 5)) ∨
      (v = 2 ∧ (u = 3 ∨ u = 5)))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

/-- Definitional equality for `SimpleGraph.outlierPositiveGraph`. -/
theorem outlierPositiveGraph_def :
    outlierPositiveGraph =
      { Adj := fun u v ↦
          ((u = 0 ∧ (v = 3 ∨ v = 4)) ∨ (u = 1 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨
            (u = 2 ∧ (v = 3 ∨ v = 5))) ∨
          ((v = 0 ∧ (u = 3 ∨ u = 4)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4 ∨ u = 5)) ∨
            (v = 2 ∧ (u = 3 ∨ u = 5)))
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨by decide⟩ } :=
  rfl

/-- Adjacency characterization of `SimpleGraph.outlierPositiveGraph`. -/
@[simp, grind =]
theorem outlierPositiveGraph_adj (u v : Fin 6) :
    outlierPositiveGraph.Adj u v ↔
      ((u = 0 ∧ (v = 3 ∨ v = 4)) ∨ (u = 1 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨
        (u = 2 ∧ (v = 3 ∨ v = 5))) ∨
      ((v = 0 ∧ (u = 3 ∨ u = 4)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4 ∨ u = 5)) ∨
        (v = 2 ∧ (u = 3 ∨ u = 5))) :=
  Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.outlierPositiveGraph`. -/
instance : DecidableRel outlierPositiveGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    ((u = 0 ∧ (v = 3 ∨ v = 4)) ∨ (u = 1 ∧ (v = 3 ∨ v = 4 ∨ v = 5)) ∨
      (u = 2 ∧ (v = 3 ∨ v = 5))) ∨
    ((v = 0 ∧ (u = 3 ∨ u = 4)) ∨ (v = 1 ∧ (u = 3 ∨ u = 4 ∨ u = 5)) ∨
      (v = 2 ∧ (u = 3 ∨ u = 5)))))

/-- Joint positive non-vacuity witness on `Fin 6`: `outlierPositiveGraph` is bipartite between
`U = {0, 1, 2}` and `W = {3, 4, 5}`, satisfies all hypotheses of the one-outlier theorem for `p = 2`
with outlier `3` of exact degree `2 * 2 - 1 = 3`, and admits a matching covering `U`. -/
theorem exists_isMatching_outlierPositiveGraph :
    outlierPositiveGraph.IsBipartiteWith
      (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))
      (({3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) ∧
      (∀ u ∈ ({0, 1, 2} : Finset (Fin 6)), 2 ≤ outlierPositiveGraph.degree u) ∧
      outlierPositiveGraph.degree 3 = 2 * 2 - 1 ∧
      (∀ w ∈ ({3, 4, 5} : Finset (Fin 6)), w ≠ 3 → outlierPositiveGraph.degree w ≤ 2) ∧
      ∃ M : outlierPositiveGraph.Subgraph, M.IsMatching ∧
        (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6)) ⊆ M.verts := by
  have hbip : outlierPositiveGraph.IsBipartiteWith
      (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))
      (({3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) :=
    ⟨Finset.disjoint_coe.mpr (by decide), by simp only [Finset.mem_coe]; decide⟩
  have hU : ∀ u ∈ ({0, 1, 2} : Finset (Fin 6)), 2 ≤ outlierPositiveGraph.degree u := by
    simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    decide
  have hdeg3 : outlierPositiveGraph.degree 3 = 2 * 2 - 1 := by
    simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    decide
  have hother : ∀ w ∈ ({3, 4, 5} : Finset (Fin 6)), w ≠ 3 →
      outlierPositiveGraph.degree w ≤ 2 := by
    simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    decide
  have hbound : ∀ w ∈ ({3, 4, 5} : Finset (Fin 6)),
      outlierPositiveGraph.degree w ≤ 2 * 2 - 1 := by
    simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    decide
  exact ⟨hbip, hU, hdeg3, hother,
    hbip.exists_isMatching_of_one_outlier 3 (by decide) hU hother hbound⟩

/-- Bipartite simple graph on `Fin 7` between `{0, 1, 2, 3}` and `{4, 5, 6}` proving tightness of
the `2 * p - 1` outlier degree bound at `p = 2`: outlier `4` has degree `2 * 2 = 4`, `5` and `6`
have degree `2`, `{0, 1, 2, 3}` all have degree `2`, yet no matching covers `{0, 1, 2, 3}`. -/
def outlierSharpnessGraph : SimpleGraph (Fin 7) where
  Adj u v :=
    (((u = 0 ∨ u = 1) ∧ (v = 4 ∨ v = 5)) ∨ ((u = 2 ∨ u = 3) ∧ (v = 4 ∨ v = 6))) ∨
    (((v = 0 ∨ v = 1) ∧ (u = 4 ∨ u = 5)) ∨ ((v = 2 ∨ v = 3) ∧ (u = 4 ∨ u = 6)))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

/-- Definitional equality for `SimpleGraph.outlierSharpnessGraph`. -/
theorem outlierSharpnessGraph_def :
    outlierSharpnessGraph =
      { Adj := fun u v ↦
          (((u = 0 ∨ u = 1) ∧ (v = 4 ∨ v = 5)) ∨ ((u = 2 ∨ u = 3) ∧ (v = 4 ∨ v = 6))) ∨
          (((v = 0 ∨ v = 1) ∧ (u = 4 ∨ u = 5)) ∨ ((v = 2 ∨ v = 3) ∧ (u = 4 ∨ u = 6)))
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨by decide⟩ } :=
  rfl

/-- Adjacency characterization of `SimpleGraph.outlierSharpnessGraph`. -/
@[simp, grind =]
theorem outlierSharpnessGraph_adj (u v : Fin 7) :
    outlierSharpnessGraph.Adj u v ↔
      (((u = 0 ∨ u = 1) ∧ (v = 4 ∨ v = 5)) ∨ ((u = 2 ∨ u = 3) ∧ (v = 4 ∨ v = 6))) ∨
      (((v = 0 ∨ v = 1) ∧ (u = 4 ∨ u = 5)) ∨ ((v = 2 ∨ v = 3) ∧ (u = 4 ∨ u = 6))) :=
  Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.outlierSharpnessGraph`. -/
instance : DecidableRel outlierSharpnessGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (
    (((u = 0 ∨ u = 1) ∧ (v = 4 ∨ v = 5)) ∨ ((u = 2 ∨ u = 3) ∧ (v = 4 ∨ v = 6))) ∨
    (((v = 0 ∨ v = 1) ∧ (u = 4 ∨ u = 5)) ∨ ((v = 2 ∨ v = 3) ∧ (u = 4 ∨ u = 6)))))

/-- Negative sharpness witness on `Fin 7`: `outlierSharpnessGraph` is bipartite between
`U = {0, 1, 2, 3}` and `W = {4, 5, 6}` with minimum `U`-degree `p = 2`, non-outlier `W`-degrees
at most `2`, and unique outlier `4` of degree `2 * 2 = 4`, yet admits no matching covering `U`. -/
theorem not_exists_isMatching_outlierSharpnessGraph :
    outlierSharpnessGraph.IsBipartiteWith
      (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7))
      (({4, 5, 6} : Finset (Fin 7)) : Set (Fin 7)) ∧
      (∀ u ∈ ({0, 1, 2, 3} : Finset (Fin 7)), 2 ≤ outlierSharpnessGraph.degree u) ∧
      outlierSharpnessGraph.degree 4 = 2 * 2 ∧
      (∀ w ∈ ({4, 5, 6} : Finset (Fin 7)), w ≠ 4 → outlierSharpnessGraph.degree w ≤ 2) ∧
      ¬ ∃ M : outlierSharpnessGraph.Subgraph, M.IsMatching ∧
        (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7)) ⊆ M.verts := by
  have hbip : outlierSharpnessGraph.IsBipartiteWith
      (({0, 1, 2, 3} : Finset (Fin 7)) : Set (Fin 7))
      (({4, 5, 6} : Finset (Fin 7)) : Set (Fin 7)) :=
    ⟨Finset.disjoint_coe.mpr (by decide), by simp only [Finset.mem_coe]; decide⟩
  have hU : ∀ u ∈ ({0, 1, 2, 3} : Finset (Fin 7)), 2 ≤ outlierSharpnessGraph.degree u := by
    simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    decide
  have hdeg4 : outlierSharpnessGraph.degree 4 = 2 * 2 := by
    simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    decide
  have hother : ∀ w ∈ ({4, 5, 6} : Finset (Fin 7)), w ≠ 4 →
      outlierSharpnessGraph.degree w ≤ 2 := by
    simp only [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    decide
  refine ⟨hbip, hU, hdeg4, hother, ?_⟩
  rw [hbip.exists_isMatching_iff_hall]
  intro h
  have hS := h {0, 1, 2, 3} Finset.Subset.rfl
  have hN : (outlierSharpnessGraph.neighborsIn {4, 5, 6} {0, 1, 2, 3}).card ≤
      ({4, 5, 6} : Finset (Fin 7)).card :=
    Finset.card_le_card (neighborsIn_subset _ _ _)
  have hcardU : ({0, 1, 2, 3} : Finset (Fin 7)).card = 4 := by decide
  have hcardW : ({4, 5, 6} : Finset (Fin 7)).card = 3 := by decide
  omega

end Witnesses

end SimpleGraph
