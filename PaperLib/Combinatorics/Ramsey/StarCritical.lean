module

public import PaperLib.Combinatorics.Ramsey.StahlMatching
public import PaperLib.Combinatorics.Ramsey.StarClique

/-!
# Star-Critical Ramsey Numbers and Edge-Augmented Stars

This module formalizes the Hook–Isaak star-critical Ramsey framework and the edge-augmented star
graph $K_{1,m} + e$ on `SimpleGraph`:

- **Positive Ramsey thresholds**: `1 ≤ edgeRamseyNumber₂`, `2 ≤ edgeRamseyNumber₂` under
  `support = Set.univ`, and `edgeRamseyNumber₂_eq_sInf_pos`.
- **Star-critical host graphs**: `SimpleGraph.starCriticalHost N k` ($K_N \sqcup K_{1,k}$ on
  `Option (Fin N)`), `SimpleGraph.starCriticalHostDeleteOne N v₀` ($K_{N+1} - \{\infty, v_0\}$),
  monotonicity, exact vertex degrees, core embeddings, canonical isomorphisms, two-color
  edge-labeling constructors, core-pullback degree splitting, and zero-attachment arrowing.
- **Star-critical Ramsey numbers**: `SimpleGraph.starCriticalRamseyNumber₂`, attainment, threshold
  equivalences, symmetry, isomorphism invariance, and the Hook–Isaak bounds
  $1 \le r_*(H_0, H_1) \le r(H_0, H_1) - 1$.
- **Edge-augmented stars**: `SimpleGraph.starPlusEdge m` ($K_{1,m} + e$ on `Fin (m + 1)`),
  leaf-edge uniqueness up to isomorphism, exact vertex degrees, triangle obstruction, exact
  containment characterization, and avoidance-to-clique / star-forcing principles.
- **Concrete witnesses**: $r_*(K_{1,2}, K_3) = 3$ and $r_*(K_2 \sqcup K_1, K_2) = 0$.

## Main declarations

- `SimpleGraph.one_le_edgeRamseyNumber₂`, `SimpleGraph.edgeRamseyNumber₂_eq_sInf_pos`,
  `SimpleGraph.two_le_edgeRamseyNumber₂_of_support_eq_univ`
- `SimpleGraph.starCriticalHost`, `SimpleGraph.starCriticalHostSelfIsoTop`,
  `SimpleGraph.starCriticalHostCoreEmbedding`, `SimpleGraph.starCriticalHostDeleteOne`,
  `SimpleGraph.starCriticalHostSubOneIsoDeleteOne`, `SimpleGraph.starCriticalEdgeLabeling`,
  `SimpleGraph.starCriticalDeleteOneEdgeLabeling`,
  `SimpleGraph.degree_labelGraph_starCriticalHost_some`,
  `SimpleGraph.isEdgeRamsey₂_starCriticalHost_zero_iff`
- `SimpleGraph.starCriticalRamseyNumber₂`, `SimpleGraph.starCriticalRamseyNumber₂_le_iff`,
  `SimpleGraph.lt_starCriticalRamseyNumber₂_iff`, `SimpleGraph.starCriticalRamseyNumber₂_eq_iff`,
  `SimpleGraph.starCriticalRamseyNumber₂_comm`, `SimpleGraph.starCriticalRamseyNumber₂_eq_of_iso`,
  `SimpleGraph.hook_isaak_starCriticalRamseyNumber₂_bounds`,
  `SimpleGraph.starCriticalRamseyNumber₂_eq_sInf_pos`
- `SimpleGraph.starPlusEdge`, `SimpleGraph.starPlusEdgeIsoStarSupEdge`,
  `SimpleGraph.starPlusEdge_isContained_iff`,
  `SimpleGraph.isClique_of_subset_neighborSet_of_not_starPlusEdge`,
  `SimpleGraph.isClique_neighborSet_compl_of_not_starPlusEdge_compl`,
  `SimpleGraph.starGraph_isContained_of_not_starPlusEdge`,
  `SimpleGraph.starGraph_isContained_of_not_starPlusEdge_compl`
- `SimpleGraph.starCriticalRamseyNumber₂_starGraph_two_top_three`,
  `SimpleGraph.starCriticalRamseyNumber₂_starCriticalHost_two_zero_top_two`

## References

* C. J. Jayawardene, J. N. Senadheera, K. A. S. N. Fernando, W. C. W. Navaratna, *On
  Star-critical (K1,n,K1,m + e) Ramsey numbers*, arXiv:1905.11380 (2019) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

open Finset

/-! ### 1. Positive Ramsey Threshold Helpers -/

section PositiveThresholds

private lemma not_isEdgeRamsey₂_top_fin_zero {W₀ W₁ : Type*} [Nonempty W₀] [Nonempty W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    ¬ (⊤ : SimpleGraph (Fin 0)).IsEdgeRamsey₂ H₀ H₁ := by
  rw [isEdgeRamsey₂_iff]; intro h
  rcases h (fun _ ↦ 0) with h₀ | h₁
  · obtain ⟨f⟩ := h₀; exact Fin.elim0 (f (Classical.arbitrary W₀))
  · obtain ⟨f⟩ := h₁; exact Fin.elim0 (f (Classical.arbitrary W₁))

/-- For nonempty finite target graphs `H₀` and `H₁`, `1 ≤ edgeRamseyNumber₂ H₀ H₁`. -/
theorem one_le_edgeRamseyNumber₂ {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    [Nonempty W₀] [Nonempty W₁] (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    1 ≤ edgeRamseyNumber₂ H₀ H₁ := by
  by_contra! hlt
  have h0 : edgeRamseyNumber₂ H₀ H₁ = 0 := by omega
  have hmem := isEdgeRamsey₂_top_edgeRamseyNumber₂ H₀ H₁
  rw [h0] at hmem; exact not_isEdgeRamsey₂_top_fin_zero H₀ H₁ hmem

/-- For nonempty target graphs `H₀` and `H₁`, `edgeRamseyNumber₂ H₀ H₁` agrees with the infimum
restricted to positive host orders `1 ≤ N`. -/
theorem edgeRamseyNumber₂_eq_sInf_pos {W₀ W₁ : Type*} [Nonempty W₀] [Nonempty W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    edgeRamseyNumber₂ H₀ H₁ =
      sInf {N : ℕ | 1 ≤ N ∧ (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂ H₀ H₁} := by
  rw [edgeRamseyNumber₂_def]; congr 1; ext N
  simp only [Set.mem_ofPred_eq, iff_and_self]; intro hN
  rcases Nat.eq_zero_or_pos N with rfl | hpos
  exacts [False.elim (not_isEdgeRamsey₂_top_fin_zero H₀ H₁ hN), hpos]

/-- For nonempty finite target graphs `H₀` and `H₁` without isolated vertices
(`H₀.support = Set.univ` and `H₁.support = Set.univ`), `2 ≤ edgeRamseyNumber₂ H₀ H₁`. -/
theorem two_le_edgeRamseyNumber₂_of_support_eq_univ {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    [Nonempty W₀] [Nonempty W₁] {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (h₀ : H₀.support = Set.univ) (h₁ : H₁.support = Set.univ) :
    2 ≤ edgeRamseyNumber₂ H₀ H₁ := by
  have hpos := one_le_edgeRamseyNumber₂ H₀ H₁
  by_contra! hlt
  have h1 : edgeRamseyNumber₂ H₀ H₁ = 1 := by omega
  have hmem := isEdgeRamsey₂_top_edgeRamseyNumber₂ H₀ H₁
  rw [h1, isEdgeRamsey₂_iff] at hmem
  rcases hmem (fun _ ↦ 0) with hC₀ | hC₁
  · obtain ⟨f⟩ := hC₀
    obtain ⟨w', hadj⟩ := (mem_support H₀).mp (h₀.symm ▸ Set.mem_univ (Classical.arbitrary W₀))
    exact (f.toHom.map_adj hadj).ne (Subsingleton.elim (f _) (f w'))
  · obtain ⟨f⟩ := hC₁
    obtain ⟨w', hadj⟩ := (mem_support H₁).mp (h₁.symm ▸ Set.mem_univ (Classical.arbitrary W₁))
    exact (f.toHom.map_adj hadj).ne (Subsingleton.elim (f _) (f w'))

end PositiveThresholds

/-! ### 2. Star-Critical Host Graphs and Two-Color Labeling API -/

section StarCriticalHost

/-- The star-attached complete host graph $K_N \sqcup K_{1,k}$ on `Option (Fin N)`: `some i`
(`i : Fin N`) forms a clique $K_N$, and `none` is adjacent to `some i` iff `i.val < k`. -/
def starCriticalHost (N k : ℕ) : SimpleGraph (Option (Fin N)) where
  Adj | none, none => False | none, some j => j.val < k
      | some i, none => i.val < k | some i, some j => i ≠ j
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by cases u; exacts [h, h rfl]⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.starCriticalHost`. -/
theorem starCriticalHost_def (N k : ℕ) :
    (starCriticalHost N k).Adj = fun u v ↦ match u, v with
      | none, none => False | none, some j => j.val < k
      | some i, none => i.val < k | some i, some j => i ≠ j := rfl

/-- Decidable adjacency instance for `SimpleGraph.starCriticalHost`. -/
instance instDecidableRelStarCriticalHostAdj (N k : ℕ) :
    DecidableRel (starCriticalHost N k).Adj
  | none, none => isFalse id
  | none, some j => inferInstanceAs (Decidable (j.val < k))
  | some i, none => inferInstanceAs (Decidable (i.val < k))
  | some i, some j => inferInstanceAs (Decidable (i ≠ j))

/-- The apex `none` is not adjacent to itself in `SimpleGraph.starCriticalHost`. -/
theorem starCriticalHost_adj_none_none {N k : ℕ} :
    ¬ (starCriticalHost N k).Adj none none := id

@[simp, grind =] theorem starCriticalHost_adj_none_some {N k : ℕ} {j : Fin N} :
    (starCriticalHost N k).Adj none (some j) ↔ j.val < k := Iff.rfl

@[simp, grind =] theorem starCriticalHost_adj_some_none {N k : ℕ} {i : Fin N} :
    (starCriticalHost N k).Adj (some i) none ↔ i.val < k := Iff.rfl

@[simp, grind =] theorem starCriticalHost_adj_some_some {N k : ℕ} {i j : Fin N} :
    (starCriticalHost N k).Adj (some i) (some j) ↔ i ≠ j := Iff.rfl

/-- General adjacency characterization for `SimpleGraph.starCriticalHost`. -/
theorem starCriticalHost_adj {N k : ℕ} {u v : Option (Fin N)} :
    (starCriticalHost N k).Adj u v ↔
      (∃ j : Fin N, u = none ∧ v = some j ∧ j.val < k) ∨
        (∃ i : Fin N, u = some i ∧ v = none ∧ i.val < k) ∨
        (∃ i j : Fin N, u = some i ∧ v = some j ∧ i ≠ j) := by
  cases u <;> cases v <;> simp

/-- Spanning monotonicity of `SimpleGraph.starCriticalHost` in the attachment degree `k`. -/
theorem starCriticalHost_mono {N k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    starCriticalHost N k₁ ≤ starCriticalHost N k₂ := by
  intro u v h; cases u <;> cases v
  exacts [h, lt_of_lt_of_le h hk, lt_of_lt_of_le h hk, h]

/-- Whenever `N ≤ k`, `starCriticalHost N k` is the complete graph on `Option (Fin N)`. -/
theorem starCriticalHost_eq_top_of_le {N k : ℕ} (hk : N ≤ k) :
    starCriticalHost N k = ⊤ := by
  ext u v; cases u with
  | none => cases v with
    | none => simp
    | some j =>
      simp only [starCriticalHost_adj_none_some, top_adj, ne_eq, reduceCtorEq, not_false_eq_true,
        iff_true]; exact lt_of_lt_of_le j.isLt hk
  | some i => cases v with
    | none =>
      simp only [starCriticalHost_adj_some_none, top_adj, ne_eq, reduceCtorEq, not_false_eq_true,
        iff_true]; exact lt_of_lt_of_le i.isLt hk
    | some j => simp

/-- Canonical graph isomorphism between `starCriticalHost N N` ($K_N \sqcup K_{1,N}$) and the
complete graph $K_{N+1}$ on `Fin (N + 1)`. -/
def starCriticalHostSelfIsoTop (N : ℕ) :
    starCriticalHost N N ≃g (⊤ : SimpleGraph (Fin (N + 1))) where
  toEquiv := (finSuccEquiv N).symm
  map_rel_iff' := by
    intro u v; rw [starCriticalHost_eq_top_of_le le_rfl, top_adj, top_adj]
    exact (finSuccEquiv N).symm.injective.ne_iff

@[simp] theorem starCriticalHostSelfIsoTop_apply (N : ℕ) (u : Option (Fin N)) :
    starCriticalHostSelfIsoTop N u = (finSuccEquiv N).symm u := rfl

@[simp] theorem starCriticalHostSelfIsoTop_symm_apply (N : ℕ) (x : Fin (N + 1)) :
    (starCriticalHostSelfIsoTop N).symm x = finSuccEquiv N x := rfl

/-- Canonical induced graph embedding of `⊤ : SimpleGraph (Fin N)` into `starCriticalHost N k`. -/
def starCriticalHostCoreEmbedding (N k : ℕ) :
    (⊤ : SimpleGraph (Fin N)) ↪g starCriticalHost N k where
  toFun := Option.some
  inj' := Option.some_injective (Fin N)
  map_rel_iff' := Iff.rfl

@[simp] theorem starCriticalHostCoreEmbedding_apply (N k : ℕ) (i : Fin N) :
    starCriticalHostCoreEmbedding N k i = some i := rfl

/-- Exact degree of the apex vertex `none` in `starCriticalHost N k`. -/
theorem degree_starCriticalHost_none (N k : ℕ) :
    (starCriticalHost N k).degree none = min k N := by
  rw [← card_neighborFinset_eq_degree]
  let emb : Fin (min k N) ↪ Option (Fin N) :=
    ⟨fun m ↦ some ⟨m.val, lt_of_lt_of_le m.isLt (Nat.min_le_right k N)⟩,
      fun m₁ m₂ (h : some _ = some _) ↦
        Fin.ext (congrArg (Fin.val : Fin N → ℕ) (Option.some_injective (Fin N) h))⟩
  have hset : (starCriticalHost N k).neighborFinset none = Finset.univ.map emb := by
    ext u; cases u with
    | none => simp [emb, mem_neighborFinset]
    | some j =>
      rw [mem_neighborFinset, starCriticalHost_adj_none_some, Finset.mem_map]
      refine ⟨fun hj ↦ ⟨⟨j.val, Nat.lt_min.mpr ⟨hj, j.isLt⟩⟩, Finset.mem_univ _, rfl⟩, ?_⟩
      rintro ⟨m, -, hm⟩
      exact (congrArg Fin.val (Option.some_injective _ hm)) ▸
        lt_of_lt_of_le m.isLt (Nat.min_le_left k N)
  rw [hset, Finset.card_map, Finset.card_fin]

/-- When `k ≤ N`, the apex vertex `none` has degree `k` in `starCriticalHost N k`. -/
theorem degree_starCriticalHost_none_of_le {N k : ℕ} (hk : k ≤ N) :
    (starCriticalHost N k).degree none = k := by
  rw [degree_starCriticalHost_none, Nat.min_eq_left hk]

/-- Exact degree of a core vertex `some i` in `starCriticalHost N k`. -/
theorem degree_starCriticalHost_some (N k : ℕ) (i : Fin N) :
    (starCriticalHost N k).degree (some i) = if i.val < k then N else N - 1 := by
  rw [← card_neighborFinset_eq_degree]
  let core : Finset (Option (Fin N)) :=
    (Finset.univ.erase i).map ⟨Option.some, Option.some_injective (Fin N)⟩
  have hcore_card : #core = N - 1 := by
    rw [Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
  have hnone : none ∉ core := by simp [core]
  split_ifs with hi
  · have hset : (starCriticalHost N k).neighborFinset (some i) = insert none core := by
      ext u; cases u <;> simp [core, mem_neighborFinset, hi, eq_comm]
    have := Nat.one_le_of_lt i.isLt
    rw [hset, Finset.card_insert_of_notMem hnone, hcore_card]; omega
  · have hset : (starCriticalHost N k).neighborFinset (some i) = core := by
      ext u; cases u <;> simp [core, mem_neighborFinset, hi, eq_comm]
    rw [hset, hcore_card]

/-- The single-missing-apex-edge host graph $K_{N+1} - \{\infty, v_0\}$ on `Option (Fin N)`. -/
def starCriticalHostDeleteOne (N : ℕ) (v₀ : Fin N) : SimpleGraph (Option (Fin N)) where
  Adj | none, none => False | none, some j => j ≠ v₀
      | some i, none => i ≠ v₀ | some i, some j => i ≠ j
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun u h ↦ by cases u; exacts [h, h rfl]⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.starCriticalHostDeleteOne`. -/
theorem starCriticalHostDeleteOne_def (N : ℕ) (v₀ : Fin N) :
    (starCriticalHostDeleteOne N v₀).Adj = fun u v ↦ match u, v with
      | none, none => False | none, some j => j ≠ v₀
      | some i, none => i ≠ v₀ | some i, some j => i ≠ j := rfl

/-- Decidable adjacency instance for `SimpleGraph.starCriticalHostDeleteOne`. -/
instance instDecidableRelStarCriticalHostDeleteOneAdj (N : ℕ) (v₀ : Fin N) :
    DecidableRel (starCriticalHostDeleteOne N v₀).Adj
  | none, none => isFalse id
  | none, some j => inferInstanceAs (Decidable (j ≠ v₀))
  | some i, none => inferInstanceAs (Decidable (i ≠ v₀))
  | some i, some j => inferInstanceAs (Decidable (i ≠ j))

/-- The apex `none` is not adjacent to itself in `SimpleGraph.starCriticalHostDeleteOne`. -/
theorem starCriticalHostDeleteOne_adj_none_none {N : ℕ} {v₀ : Fin N} :
    ¬ (starCriticalHostDeleteOne N v₀).Adj none none := id

@[simp, grind =] theorem starCriticalHostDeleteOne_adj_none_some {N : ℕ} {v₀ j : Fin N} :
    (starCriticalHostDeleteOne N v₀).Adj none (some j) ↔ j ≠ v₀ := Iff.rfl

@[simp, grind =] theorem starCriticalHostDeleteOne_adj_some_none {N : ℕ} {v₀ i : Fin N} :
    (starCriticalHostDeleteOne N v₀).Adj (some i) none ↔ i ≠ v₀ := Iff.rfl

@[simp, grind =] theorem starCriticalHostDeleteOne_adj_some_some {N : ℕ} {v₀ i j : Fin N} :
    (starCriticalHostDeleteOne N v₀).Adj (some i) (some j) ↔ i ≠ j := Iff.rfl

/-- General adjacency characterization for `SimpleGraph.starCriticalHostDeleteOne`. -/
theorem starCriticalHostDeleteOne_adj {N : ℕ} {v₀ : Fin N} {u v : Option (Fin N)} :
    (starCriticalHostDeleteOne N v₀).Adj u v ↔
      (∃ j : Fin N, u = none ∧ v = some j ∧ j ≠ v₀) ∨
        (∃ i : Fin N, u = some i ∧ v = none ∧ i ≠ v₀) ∨
        (∃ i j : Fin N, u = some i ∧ v = some j ∧ i ≠ j) := by
  cases u <;> cases v <;> simp

/-- Canonical induced graph embedding of `⊤ : SimpleGraph (Fin N)` into
`starCriticalHostDeleteOne N v₀` via `Option.some`. -/
def starCriticalHostDeleteOneCoreEmbedding (N : ℕ) (v₀ : Fin N) :
    (⊤ : SimpleGraph (Fin N)) ↪g starCriticalHostDeleteOne N v₀ where
  toFun := Option.some
  inj' := Option.some_injective (Fin N)
  map_rel_iff' := Iff.rfl

@[simp] theorem starCriticalHostDeleteOneCoreEmbedding_apply (N : ℕ) (v₀ i : Fin N) :
    starCriticalHostDeleteOneCoreEmbedding N v₀ i = some i := rfl

/-- Canonical graph isomorphism between `starCriticalHost N (N - 1)` and
`starCriticalHostDeleteOne N v₀` (`1 ≤ N`), transposing `⟨N - 1, _⟩` and `v₀` on `Fin N`. -/
def starCriticalHostSubOneIsoDeleteOne {N : ℕ} (hN : 1 ≤ N) (v₀ : Fin N) :
    starCriticalHost N (N - 1) ≃g starCriticalHostDeleteOne N v₀ where
  toEquiv := (Equiv.swap (⟨N - 1, by omega⟩ : Fin N) v₀).optionCongr
  map_rel_iff' := by
    intro u v
    let last : Fin N := ⟨N - 1, by omega⟩
    have hswap : ∀ x : Fin N, Equiv.swap last v₀ x ≠ v₀ ↔ x.val < N - 1 := fun x ↦ by
      have heq : Equiv.swap last v₀ x = v₀ ↔ x = last :=
        ⟨fun h ↦ (Equiv.swap last v₀).injective (h.trans (Equiv.swap_apply_left last v₀).symm),
          fun h ↦ h ▸ Equiv.swap_apply_left last v₀⟩
      rw [ne_eq, heq, Fin.ext_iff]
      exact ⟨fun hne ↦ by have := x.isLt; dsimp [last] at hne; omega,
        fun hlt ↦ by dsimp [last]; omega⟩
    cases u <;> cases v
    exacts [by simp, by simpa using hswap _, by simpa using hswap _, by simp]

@[simp] theorem starCriticalHostSubOneIsoDeleteOne_none {N : ℕ} (hN : 1 ≤ N) (v₀ : Fin N) :
    starCriticalHostSubOneIsoDeleteOne hN v₀ none = none := rfl

@[simp] theorem starCriticalHostSubOneIsoDeleteOne_some {N : ℕ} (hN : 1 ≤ N) (v₀ i : Fin N) :
    starCriticalHostSubOneIsoDeleteOne hN v₀ (some i) =
      some (Equiv.swap (⟨N - 1, by omega⟩ : Fin N) v₀ i) := rfl

/-- Exact degree of the apex vertex `none` in `starCriticalHostDeleteOne N v₀`. -/
theorem degree_starCriticalHostDeleteOne_none (N : ℕ) (v₀ : Fin N) :
    (starCriticalHostDeleteOne N v₀).degree none = N - 1 := by
  have deg_iso := (starCriticalHostSubOneIsoDeleteOne (Nat.one_le_of_lt v₀.isLt) v₀).degree_eq none
  rwa [starCriticalHostSubOneIsoDeleteOne_none,
    degree_starCriticalHost_none_of_le (Nat.sub_le N 1)] at deg_iso

/-- Exact degree of a core vertex `some i` in `starCriticalHostDeleteOne N v₀`. -/
theorem degree_starCriticalHostDeleteOne_some (N : ℕ) (v₀ i : Fin N) :
    (starCriticalHostDeleteOne N v₀).degree (some i) = if i = v₀ then N - 1 else N := by
  have hN : 1 ≤ N := Nat.one_le_of_lt v₀.isLt
  let last : Fin N := ⟨N - 1, by omega⟩
  let e := starCriticalHostSubOneIsoDeleteOne hN v₀
  let j := Equiv.swap last v₀ i
  have hj : e (some j) = some i := by simp [e, j, last]
  have deg_iso := e.degree_eq (some j)
  rw [hj, degree_starCriticalHost_some] at deg_iso; rw [deg_iso]
  by_cases hi : i = v₀
  · subst hi; simp [j, last]
  · have hne : j ≠ last := fun h ↦ hi ((Equiv.swap_apply_self last v₀ i).symm.trans
      ((congrArg (Equiv.swap last v₀) h).trans (Equiv.swap_apply_left last v₀)))
    have hj_lt : j.val < N - 1 := by
      have h1 := j.isLt; have h2 : j.val ≠ N - 1 := Fin.val_ne_of_ne hne; omega
    simp [hi, hj_lt]

private lemma ite_adj_symm {N : ℕ} (G₀ : SimpleGraph (Fin N)) (i j : Fin N) :
    @ite _ (G₀.Adj j i) (Classical.propDecidable _) (0 : Fin 2) 1 =
      @ite _ (G₀.Adj i j) (Classical.propDecidable _) 0 1 := by
  by_cases h : G₀.Adj i j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h.symm), ite_eq_left_of_eq_true _ _ (eq_true h)]
  · have h' : ¬ G₀.Adj j i := fun hji ↦ h hji.symm
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- Two-color edge labeling of `starCriticalHost N k` extending a red (`0`) core graph `G₀` on
`Fin N` and an apex red-attachment predicate `redApex : Fin N → Prop` (with remaining edges `1`). -/
noncomputable def starCriticalEdgeLabeling (N k : ℕ) (G₀ : SimpleGraph (Fin N))
    (redApex : Fin N → Prop) : (starCriticalHost N k).EdgeLabeling (Fin 2) :=
  let c : Option (Fin N) → Option (Fin N) → Fin 2
    | none, none => 0
    | none, some j => @ite _ (redApex j) (Classical.propDecidable _) 0 1
    | some i, none => @ite _ (redApex i) (Classical.propDecidable _) 0 1
    | some i, some j => @ite _ (G₀.Adj i j) (Classical.propDecidable _) 0 1
  EdgeLabeling.mk (fun u v _ ↦ c u v) fun u v _ ↦ by
    cases u <;> cases v
    exacts [rfl, rfl, rfl, ite_adj_symm G₀ _ _]

private lemma starCriticalEdgeLabeling_apply_none_some {N k : ℕ} {G₀ : SimpleGraph (Fin N)}
    {redApex : Fin N → Prop} {j : Fin N} (h : (starCriticalHost N k).Adj none (some j)) :
    starCriticalEdgeLabeling N k G₀ redApex ⟨s(none, some j), h⟩ =
      @ite _ (redApex j) (Classical.propDecidable _) 0 1 :=
  EdgeLabeling.get_mk _ _ none (some j) h

private lemma starCriticalEdgeLabeling_apply_some_some {N k : ℕ} {G₀ : SimpleGraph (Fin N)}
    {redApex : Fin N → Prop} {i j : Fin N} (h : (starCriticalHost N k).Adj (some i) (some j)) :
    starCriticalEdgeLabeling N k G₀ redApex ⟨s(some i, some j), h⟩ =
      @ite _ (G₀.Adj i j) (Classical.propDecidable _) 0 1 :=
  EdgeLabeling.get_mk _ _ (some i) (some j) h

/-- The apex `none` is not adjacent to itself in the color-`0` subgraph of
`SimpleGraph.starCriticalEdgeLabeling`. -/
theorem starCriticalEdgeLabeling_labelGraph_zero_adj_none_none {N k : ℕ}
    {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} :
    ¬ ((starCriticalEdgeLabeling N k G₀ redApex).labelGraph 0).Adj none none :=
  fun h ↦ starCriticalHost_adj_none_none (EdgeLabeling.labelGraph_le _ h)

@[simp, grind =] theorem starCriticalEdgeLabeling_labelGraph_zero_adj_none_some {N k : ℕ}
    {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} {j : Fin N} :
    ((starCriticalEdgeLabeling N k G₀ redApex).labelGraph 0).Adj none (some j) ↔
      j.val < k ∧ redApex j := by
  rw [EdgeLabeling.labelGraph_adj]; simp [starCriticalEdgeLabeling_apply_none_some]

@[simp, grind =] theorem starCriticalEdgeLabeling_labelGraph_zero_adj_some_none {N k : ℕ}
    {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} {i : Fin N} :
    ((starCriticalEdgeLabeling N k G₀ redApex).labelGraph 0).Adj (some i) none ↔
      i.val < k ∧ redApex i := by
  rw [adj_comm, starCriticalEdgeLabeling_labelGraph_zero_adj_none_some]

@[simp, grind =] theorem starCriticalEdgeLabeling_labelGraph_zero_adj_some_some {N k : ℕ}
    {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} {i j : Fin N} :
    ((starCriticalEdgeLabeling N k G₀ redApex).labelGraph 0).Adj (some i) (some j) ↔
      G₀.Adj i j := by
  rw [EdgeLabeling.labelGraph_adj]
  simp only [starCriticalEdgeLabeling_apply_some_some, starCriticalHost_adj_some_some,
    ite_eq_left_iff, one_ne_zero, imp_false, Classical.not_not, exists_prop, and_iff_right_iff_imp]
  exact G₀.ne_of_adj

/-- The apex `none` is not adjacent to itself in the color-`1` subgraph of
`SimpleGraph.starCriticalEdgeLabeling`. -/
theorem starCriticalEdgeLabeling_labelGraph_one_adj_none_none {N k : ℕ}
    {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} :
    ¬ ((starCriticalEdgeLabeling N k G₀ redApex).labelGraph 1).Adj none none :=
  fun h ↦ starCriticalHost_adj_none_none (EdgeLabeling.labelGraph_le _ h)

@[simp, grind =] theorem starCriticalEdgeLabeling_labelGraph_one_adj_none_some {N k : ℕ}
    {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} {j : Fin N} :
    ((starCriticalEdgeLabeling N k G₀ redApex).labelGraph 1).Adj none (some j) ↔
      j.val < k ∧ ¬ redApex j := by
  rw [EdgeLabeling.labelGraph_adj]; simp [starCriticalEdgeLabeling_apply_none_some]

@[simp, grind =] theorem starCriticalEdgeLabeling_labelGraph_one_adj_some_none {N k : ℕ}
    {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} {i : Fin N} :
    ((starCriticalEdgeLabeling N k G₀ redApex).labelGraph 1).Adj (some i) none ↔
      i.val < k ∧ ¬ redApex i := by
  rw [adj_comm, starCriticalEdgeLabeling_labelGraph_one_adj_none_some]

@[simp, grind =] theorem starCriticalEdgeLabeling_labelGraph_one_adj_some_some {N k : ℕ}
    {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} {i j : Fin N} :
    ((starCriticalEdgeLabeling N k G₀ redApex).labelGraph 1).Adj (some i) (some j) ↔
      i ≠ j ∧ ¬ G₀.Adj i j := by
  rw [EdgeLabeling.labelGraph_adj]; simp [starCriticalEdgeLabeling_apply_some_some]

/-- Two-color edge labeling of `starCriticalHostDeleteOne N v₀` extending a red (`0`) core graph
`G₀` on `Fin N` and an apex red-attachment predicate `redApex : Fin N → Prop`. -/
noncomputable def starCriticalDeleteOneEdgeLabeling (N : ℕ) (v₀ : Fin N)
    (G₀ : SimpleGraph (Fin N)) (redApex : Fin N → Prop) :
    (starCriticalHostDeleteOne N v₀).EdgeLabeling (Fin 2) :=
  let c : Option (Fin N) → Option (Fin N) → Fin 2
    | none, none => 0
    | none, some j => @ite _ (redApex j) (Classical.propDecidable _) 0 1
    | some i, none => @ite _ (redApex i) (Classical.propDecidable _) 0 1
    | some i, some j => @ite _ (G₀.Adj i j) (Classical.propDecidable _) 0 1
  EdgeLabeling.mk (fun u v _ ↦ c u v) fun u v _ ↦ by
    cases u <;> cases v
    exacts [rfl, rfl, rfl, ite_adj_symm G₀ _ _]

private lemma starCriticalDeleteOneEdgeLabeling_apply_none_some {N : ℕ} {v₀ : Fin N}
    {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} {j : Fin N}
    (h : (starCriticalHostDeleteOne N v₀).Adj none (some j)) :
    starCriticalDeleteOneEdgeLabeling N v₀ G₀ redApex ⟨s(none, some j), h⟩ =
      @ite _ (redApex j) (Classical.propDecidable _) 0 1 :=
  EdgeLabeling.get_mk _ _ none (some j) h

private lemma starCriticalDeleteOneEdgeLabeling_apply_some_some {N : ℕ} {v₀ : Fin N}
    {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} {i j : Fin N}
    (h : (starCriticalHostDeleteOne N v₀).Adj (some i) (some j)) :
    starCriticalDeleteOneEdgeLabeling N v₀ G₀ redApex ⟨s(some i, some j), h⟩ =
      @ite _ (G₀.Adj i j) (Classical.propDecidable _) 0 1 :=
  EdgeLabeling.get_mk _ _ (some i) (some j) h

/-- The apex `none` is not adjacent to itself in the color-`0` subgraph of
`SimpleGraph.starCriticalDeleteOneEdgeLabeling`. -/
theorem starCriticalDeleteOneEdgeLabeling_labelGraph_zero_adj_none_none {N : ℕ} {v₀ : Fin N}
    {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} :
    ¬ ((starCriticalDeleteOneEdgeLabeling N v₀ G₀ redApex).labelGraph 0).Adj none none :=
  fun h ↦ starCriticalHostDeleteOne_adj_none_none (EdgeLabeling.labelGraph_le _ h)

@[simp, grind =] theorem starCriticalDeleteOneEdgeLabeling_labelGraph_zero_adj_none_some {N : ℕ}
    {v₀ : Fin N} {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} {j : Fin N} :
    ((starCriticalDeleteOneEdgeLabeling N v₀ G₀ redApex).labelGraph 0).Adj none (some j) ↔
      j ≠ v₀ ∧ redApex j := by
  rw [EdgeLabeling.labelGraph_adj]; simp [starCriticalDeleteOneEdgeLabeling_apply_none_some]

@[simp, grind =] theorem starCriticalDeleteOneEdgeLabeling_labelGraph_zero_adj_some_none {N : ℕ}
    {v₀ : Fin N} {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} {i : Fin N} :
    ((starCriticalDeleteOneEdgeLabeling N v₀ G₀ redApex).labelGraph 0).Adj (some i) none ↔
      i ≠ v₀ ∧ redApex i := by
  rw [adj_comm, starCriticalDeleteOneEdgeLabeling_labelGraph_zero_adj_none_some]

@[simp, grind =] theorem starCriticalDeleteOneEdgeLabeling_labelGraph_zero_adj_some_some {N : ℕ}
    {v₀ : Fin N} {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} {i j : Fin N} :
    ((starCriticalDeleteOneEdgeLabeling N v₀ G₀ redApex).labelGraph 0).Adj (some i) (some j) ↔
      G₀.Adj i j := by
  rw [EdgeLabeling.labelGraph_adj]
  simp only [starCriticalDeleteOneEdgeLabeling_apply_some_some,
    starCriticalHostDeleteOne_adj_some_some, ite_eq_left_iff, one_ne_zero, imp_false,
    Classical.not_not, exists_prop, and_iff_right_iff_imp]
  exact G₀.ne_of_adj

/-- The apex `none` is not adjacent to itself in the color-`1` subgraph of
`SimpleGraph.starCriticalDeleteOneEdgeLabeling`. -/
theorem starCriticalDeleteOneEdgeLabeling_labelGraph_one_adj_none_none {N : ℕ} {v₀ : Fin N}
    {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} :
    ¬ ((starCriticalDeleteOneEdgeLabeling N v₀ G₀ redApex).labelGraph 1).Adj none none :=
  fun h ↦ starCriticalHostDeleteOne_adj_none_none (EdgeLabeling.labelGraph_le _ h)

@[simp, grind =] theorem starCriticalDeleteOneEdgeLabeling_labelGraph_one_adj_none_some {N : ℕ}
    {v₀ : Fin N} {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} {j : Fin N} :
    ((starCriticalDeleteOneEdgeLabeling N v₀ G₀ redApex).labelGraph 1).Adj none (some j) ↔
      j ≠ v₀ ∧ ¬ redApex j := by
  rw [EdgeLabeling.labelGraph_adj]; simp [starCriticalDeleteOneEdgeLabeling_apply_none_some]

@[simp, grind =] theorem starCriticalDeleteOneEdgeLabeling_labelGraph_one_adj_some_none {N : ℕ}
    {v₀ : Fin N} {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} {i : Fin N} :
    ((starCriticalDeleteOneEdgeLabeling N v₀ G₀ redApex).labelGraph 1).Adj (some i) none ↔
      i ≠ v₀ ∧ ¬ redApex i := by
  rw [adj_comm, starCriticalDeleteOneEdgeLabeling_labelGraph_one_adj_none_some]

@[simp, grind =] theorem starCriticalDeleteOneEdgeLabeling_labelGraph_one_adj_some_some {N : ℕ}
    {v₀ : Fin N} {G₀ : SimpleGraph (Fin N)} {redApex : Fin N → Prop} {i j : Fin N} :
    ((starCriticalDeleteOneEdgeLabeling N v₀ G₀ redApex).labelGraph 1).Adj (some i) (some j) ↔
      i ≠ j ∧ ¬ G₀.Adj i j := by
  rw [EdgeLabeling.labelGraph_adj]; simp [starCriticalDeleteOneEdgeLabeling_apply_some_some]

/-- Every edge of `G` belongs to either `C.labelGraph 0` or `C.labelGraph 1` under any
`Fin 2`-edge-labeling `C`. -/
theorem EdgeLabeling.labelGraph_zero_or_one_adj_of_adj {V : Type*} {G : SimpleGraph V}
    (C : G.EdgeLabeling (Fin 2)) {u v : V} (hadj : G.Adj u v) :
    (C.labelGraph 0).Adj u v ∨ (C.labelGraph 1).Adj u v := by
  rw [EdgeLabeling.labelGraph_adj, EdgeLabeling.labelGraph_adj]
  rcases Fin.eq_zero_or_eq_succ (C ⟨s(u, v), hadj⟩) with h0 | ⟨j, hj⟩
  · exact Or.inl ⟨hadj, h0⟩
  · rw [Subsingleton.elim j 0] at hj; exact Or.inr ⟨hadj, hj⟩

/-- Adjacency in the color-`c` subgraph of the core pullback of `C` along
`SimpleGraph.starCriticalHostCoreEmbedding` coincides with color-`c` adjacency of `some i` and
`some j` in `C.labelGraph c`. -/
@[grind =]
theorem labelGraph_pullback_starCriticalHostCoreEmbedding_adj {N k : ℕ}
    (C : (starCriticalHost N k).EdgeLabeling (Fin 2)) (c : Fin 2) (i j : Fin N) :
    ((C.pullback (starCriticalHostCoreEmbedding N k).toHom).labelGraph c).Adj i j ↔
      (C.labelGraph c).Adj (some i) (some j) := by
  rw [EdgeLabeling.labelGraph_adj, EdgeLabeling.labelGraph_adj]; rfl

/-- Exact degree-splitting formula for a core vertex `some i` in `C.labelGraph c` on
`starCriticalHost N k`: its color-`c` degree equals its core pullback color-`c` degree plus `1` if
`{none, some i}` has color `c` (and `0` otherwise). -/
theorem degree_labelGraph_starCriticalHost_some {N k : ℕ}
    (C : (starCriticalHost N k).EdgeLabeling (Fin 2)) (c : Fin 2) (i : Fin N) :
    (C.labelGraph c).degree (some i) =
      ((C.pullback (starCriticalHostCoreEmbedding N k).toHom).labelGraph c).degree i +
        if (C.labelGraph c).Adj none (some i) then 1 else 0 := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  let core : Finset (Option (Fin N)) :=
    (((C.pullback (starCriticalHostCoreEmbedding N k).toHom).labelGraph c).neighborFinset i).map
      ⟨Option.some, Option.some_injective (Fin N)⟩
  have hcore : #core =
      #(((C.pullback (starCriticalHostCoreEmbedding N k).toHom).labelGraph c).neighborFinset i) :=
    Finset.card_map _
  have hnone : none ∉ core := by simp [core]
  split_ifs with hapex
  · have hset : (C.labelGraph c).neighborFinset (some i) = insert none core := by
      ext u; cases u with
      | none => simp [core, mem_neighborFinset, adj_comm, hapex]
      | some j =>
        simp only [core, mem_neighborFinset, Finset.mem_insert, reduceCtorEq, false_or,
          Finset.mem_map, Function.Embedding.coeFn_mk, Option.some.injEq, exists_eq_right,
          labelGraph_pullback_starCriticalHostCoreEmbedding_adj]
    rw [hset, Finset.card_insert_of_notMem hnone, hcore]
  · have hset : (C.labelGraph c).neighborFinset (some i) = core := by
      ext u; cases u with
      | none => simp [core, mem_neighborFinset, adj_comm, hapex]
      | some j =>
        simp only [core, mem_neighborFinset, Finset.mem_map, Function.Embedding.coeFn_mk,
          Option.some.injEq, exists_eq_right,
          labelGraph_pullback_starCriticalHostCoreEmbedding_adj]
    rw [hset, hcore, add_zero]

/-- The color-`c` degree of `i` in the core pullback on `Fin N` never exceeds the color-`c` degree
of `some i` in `starCriticalHost N k`. -/
theorem le_degree_labelGraph_starCriticalHost_some {N k : ℕ}
    (C : (starCriticalHost N k).EdgeLabeling (Fin 2)) (c : Fin 2) (i : Fin N) :
    ((C.pullback (starCriticalHostCoreEmbedding N k).toHom).labelGraph c).degree i ≤
      (C.labelGraph c).degree (some i) := by
  rw [degree_labelGraph_starCriticalHost_some]; exact Nat.le_add_right _ _

private lemma extract_copy_of_starCriticalHost_zero {W : Type*} {H : SimpleGraph W}
    (hsupp : H.support = Set.univ) {N : ℕ} (C₀ : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin 2))
    (c : Fin 2)
    (hcopy : H ⊑ (EdgeLabeling.mk (G := starCriticalHost N 0)
      (fun u v hadj ↦ match u, v, hadj with | some i, some j, hadj => C₀.get i j hadj)
      (fun u v hadj ↦ by
        cases u <;> cases v
        exacts [False.elim hadj, False.elim (Nat.not_lt_zero _ hadj),
          False.elim (Nat.not_lt_zero _ hadj), EdgeLabeling.get_comm _ _ _])).labelGraph c) :
    H ⊑ C₀.labelGraph c := by
  let C : (starCriticalHost N 0).EdgeLabeling (Fin 2) := EdgeLabeling.mk
    (fun u v hadj ↦ match u, v, hadj with | some i, some j, hadj => C₀.get i j hadj)
    (fun u v hadj ↦ by
      cases u <;> cases v
      exacts [False.elim hadj, False.elim (Nat.not_lt_zero _ hadj),
        False.elim (Nat.not_lt_zero _ hadj), EdgeLabeling.get_comm _ _ _])
  obtain ⟨f⟩ := hcopy
  have hsome : ∀ w : W, (f w).isSome := fun w ↦ by
    obtain ⟨w', hadj⟩ := (mem_support H).mp (hsupp.symm ▸ Set.mem_univ w)
    have hhost : (starCriticalHost N 0).Adj (f w) (f w') :=
      EdgeLabeling.labelGraph_le C (f.toHom.map_adj hadj)
    cases hfw : (f w : Option (Fin N)) with
    | none =>
      rw [hfw] at hhost
      cases hfw' : (f w' : Option (Fin N)) <;> rw [hfw'] at hhost
      exacts [False.elim hhost, False.elim (Nat.not_lt_zero _ hhost)]
    | some _ => rfl
  let g : W → Fin N := fun w ↦ Option.get (f w) (hsome w)
  have hfg : ∀ w : W, some (g w) = f w := fun w ↦ Option.some_get (hsome w)
  refine ⟨⟨⟨g, fun {x y} hxy ↦ ?_⟩, fun x y (hxy : g x = g y) ↦ f.injective ?_⟩⟩
  · have hCxy : (C.labelGraph c).Adj (f x) (f y) := f.toHom.map_adj hxy
    rw [← hfg x, ← hfg y, EdgeLabeling.labelGraph_adj] at hCxy
    obtain ⟨hadj, hcol⟩ := hCxy
    have hget : C ⟨s(some (g x), some (g y)), hadj⟩ = C₀ ⟨s(g x, g y), hadj⟩ :=
      EdgeLabeling.get_mk _ _ (some (g x)) (some (g y)) hadj
    exact (EdgeLabeling.labelGraph_adj (g x) (g y)).mpr ⟨hadj, hget ▸ hcol⟩
  · change f x = f y; rw [← hfg x, ← hfg y, hxy]

/-- Zero-attachment arrowing equivalence: when `H₀` and `H₁` have no isolated vertices,
`starCriticalHost N 0` ($K_N \sqcup K_{1,0}$) satisfies `IsEdgeRamsey₂ H₀ H₁` if and only if
`⊤ : SimpleGraph (Fin N)` ($K_N$) does. -/
theorem isEdgeRamsey₂_starCriticalHost_zero_iff {W₀ W₁ : Type*} {H₀ : SimpleGraph W₀}
    {H₁ : SimpleGraph W₁} (h₀ : H₀.support = Set.univ) (h₁ : H₁.support = Set.univ) (N : ℕ) :
    (starCriticalHost N 0).IsEdgeRamsey₂ H₀ H₁ ↔
      (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey₂ H₀ H₁ := by
  refine ⟨fun h ↦ ?_, IsContained.isEdgeRamsey₂
    ⟨⟨(starCriticalHostCoreEmbedding N 0).toHom, (starCriticalHostCoreEmbedding N 0).injective⟩⟩⟩
  rw [isEdgeRamsey₂_iff] at h ⊢
  intro C₀
  rcases h _ with hC₀ | hC₁
  exacts [Or.inl (extract_copy_of_starCriticalHost_zero h₀ C₀ 0 hC₀),
    Or.inr (extract_copy_of_starCriticalHost_zero h₁ C₀ 1 hC₁)]

end StarCriticalHost

/-! ### 3. Two-Color Star-Critical Ramsey Numbers -/

section StarCriticalRamseyNumber

/-- The Hook–Isaak two-color star-critical Ramsey number $r_*(H_0, H_1)$, defined as the least
attachment degree `k : ℕ` for which `starCriticalHost (edgeRamseyNumber₂ H₀ H₁ - 1) k`
($K_{r(H_0, H_1) - 1} \sqcup K_{1,k}$) satisfies `IsEdgeRamsey₂ H₀ H₁`. -/
noncomputable def starCriticalRamseyNumber₂ {W₀ W₁ : Type*} (H₀ : SimpleGraph W₀)
    (H₁ : SimpleGraph W₁) : ℕ :=
  sInf {k : ℕ | (starCriticalHost (edgeRamseyNumber₂ H₀ H₁ - 1) k).IsEdgeRamsey₂ H₀ H₁}

/-- Definitional unfolding of `SimpleGraph.starCriticalRamseyNumber₂`. -/
theorem starCriticalRamseyNumber₂_def {W₀ W₁ : Type*} (H₀ : SimpleGraph W₀)
    (H₁ : SimpleGraph W₁) :
    starCriticalRamseyNumber₂ H₀ H₁ =
      sInf {k : ℕ | (starCriticalHost (edgeRamseyNumber₂ H₀ H₁ - 1) k).IsEdgeRamsey₂ H₀ H₁} := rfl

private lemma isEdgeRamsey₂_starCriticalHost_sub_one_self {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    (starCriticalHost (edgeRamseyNumber₂ H₀ H₁ - 1) (edgeRamseyNumber₂ H₀ H₁ - 1)).IsEdgeRamsey₂
      H₀ H₁ := by
  have htop := isEdgeRamsey₂_top_edgeRamseyNumber₂ H₀ H₁
  rcases Nat.eq_zero_or_pos (edgeRamseyNumber₂ H₀ H₁) with h0 | hpos
  · rw [h0] at htop ⊢
    exact IsContained.isEdgeRamsey₂ ⟨⟨(starCriticalHostCoreEmbedding 0 0).toHom,
      (starCriticalHostCoreEmbedding 0 0).injective⟩⟩ htop
  · rw [(starCriticalHostSelfIsoTop (edgeRamseyNumber₂ H₀ H₁ - 1)).isEdgeRamsey₂_iff]
    rwa [Nat.sub_add_cancel hpos]

/-- For finite target graphs `H₀` and `H₁`, there exists `k : ℕ` for which
`starCriticalHost (edgeRamseyNumber₂ H₀ H₁ - 1) k` satisfies `IsEdgeRamsey₂ H₀ H₁`. -/
theorem exists_isEdgeRamsey₂_starCriticalHost {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    ∃ k : ℕ, (starCriticalHost (edgeRamseyNumber₂ H₀ H₁ - 1) k).IsEdgeRamsey₂ H₀ H₁ :=
  ⟨edgeRamseyNumber₂ H₀ H₁ - 1, isEdgeRamsey₂_starCriticalHost_sub_one_self H₀ H₁⟩

/-- Attainment of `SimpleGraph.starCriticalRamseyNumber₂` for finite target graphs `H₀` and `H₁`. -/
theorem isEdgeRamsey₂_starCriticalHost_starCriticalRamseyNumber₂ {W₀ W₁ : Type*}
    [Finite W₀] [Finite W₁] (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    (starCriticalHost (edgeRamseyNumber₂ H₀ H₁ - 1)
      (starCriticalRamseyNumber₂ H₀ H₁)).IsEdgeRamsey₂ H₀ H₁ := by
  rw [starCriticalRamseyNumber₂_def]
  exact Nat.sInf_mem
    (s := {k : ℕ | (starCriticalHost (edgeRamseyNumber₂ H₀ H₁ - 1) k).IsEdgeRamsey₂ H₀ H₁})
    (exists_isEdgeRamsey₂_starCriticalHost H₀ H₁)

/-- Threshold characterization of `SimpleGraph.starCriticalRamseyNumber₂`: for finite `H₀` and
`H₁`, `starCriticalRamseyNumber₂ H₀ H₁ ≤ k` if and only if
`starCriticalHost (edgeRamseyNumber₂ H₀ H₁ - 1) k` satisfies `IsEdgeRamsey₂ H₀ H₁`. -/
@[simp, grind =] theorem starCriticalRamseyNumber₂_le_iff {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {k : ℕ} :
    starCriticalRamseyNumber₂ H₀ H₁ ≤ k ↔
      (starCriticalHost (edgeRamseyNumber₂ H₀ H₁ - 1) k).IsEdgeRamsey₂ H₀ H₁ :=
  ⟨fun hle ↦ (Copy.ofLE _ _ (starCriticalHost_mono hle)).isContained.isEdgeRamsey₂
    (isEdgeRamsey₂_starCriticalHost_starCriticalRamseyNumber₂ H₀ H₁), fun hk ↦ Nat.sInf_le hk⟩

/-- Strict lower-bound characterization of `SimpleGraph.starCriticalRamseyNumber₂`. -/
theorem lt_starCriticalRamseyNumber₂_iff {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {k : ℕ} :
    k < starCriticalRamseyNumber₂ H₀ H₁ ↔
      ¬ (starCriticalHost (edgeRamseyNumber₂ H₀ H₁ - 1) k).IsEdgeRamsey₂ H₀ H₁ := by
  rw [← not_le, starCriticalRamseyNumber₂_le_iff]

/-- Exact evaluation criterion for `SimpleGraph.starCriticalRamseyNumber₂` when `1 ≤ k`. -/
theorem starCriticalRamseyNumber₂_eq_iff {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁} {k : ℕ} (hk : 1 ≤ k) :
    starCriticalRamseyNumber₂ H₀ H₁ = k ↔
      (starCriticalHost (edgeRamseyNumber₂ H₀ H₁ - 1) k).IsEdgeRamsey₂ H₀ H₁ ∧
        ¬ (starCriticalHost (edgeRamseyNumber₂ H₀ H₁ - 1) (k - 1)).IsEdgeRamsey₂ H₀ H₁ := by
  rw [le_antisymm_iff, starCriticalRamseyNumber₂_le_iff, ← lt_starCriticalRamseyNumber₂_iff]
  exact and_congr_right' ⟨fun h ↦ by omega, fun h ↦ by omega⟩

/-- Symmetry of `SimpleGraph.starCriticalRamseyNumber₂` under swapping `H₀` and `H₁`. -/
theorem starCriticalRamseyNumber₂_comm {W₀ W₁ : Type*} [Finite W₀] [Finite W₁]
    (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    starCriticalRamseyNumber₂ H₀ H₁ = starCriticalRamseyNumber₂ H₁ H₀ :=
  le_antisymm
    (by rw [starCriticalRamseyNumber₂_le_iff, edgeRamseyNumber₂_comm]
        exact (isEdgeRamsey₂_starCriticalHost_starCriticalRamseyNumber₂ H₁ H₀).symm)
    (by rw [starCriticalRamseyNumber₂_le_iff, edgeRamseyNumber₂_comm]
        exact (isEdgeRamsey₂_starCriticalHost_starCriticalRamseyNumber₂ H₀ H₁).symm)

/-- Invariance of `SimpleGraph.starCriticalRamseyNumber₂` under graph isomorphisms of both target
graphs. -/
theorem starCriticalRamseyNumber₂_eq_of_iso {W₀ W₀' W₁ W₁' : Type*}
    {H₀ : SimpleGraph W₀} {H₀' : SimpleGraph W₀'} {H₁ : SimpleGraph W₁} {H₁' : SimpleGraph W₁'}
    (e₀ : H₀ ≃g H₀') (e₁ : H₁ ≃g H₁') :
    starCriticalRamseyNumber₂ H₀ H₁ = starCriticalRamseyNumber₂ H₀' H₁' := by
  rw [starCriticalRamseyNumber₂_def, starCriticalRamseyNumber₂_def,
    edgeRamseyNumber₂_eq_of_iso e₀ e₁]
  simp_rw [isEdgeRamsey₂_iff_of_target_iso e₀ e₁]

/-- Universal upper bound `starCriticalRamseyNumber₂ H₀ H₁ ≤ edgeRamseyNumber₂ H₀ H₁ - 1`. -/
theorem starCriticalRamseyNumber₂_le_edgeRamseyNumber₂_sub_one {W₀ W₁ : Type*}
    [Finite W₀] [Finite W₁] (H₀ : SimpleGraph W₀) (H₁ : SimpleGraph W₁) :
    starCriticalRamseyNumber₂ H₀ H₁ ≤ edgeRamseyNumber₂ H₀ H₁ - 1 :=
  starCriticalRamseyNumber₂_le_iff.mpr (isEdgeRamsey₂_starCriticalHost_sub_one_self H₀ H₁)

/-- Hook–Isaak positive lower bound: for nonempty finite target graphs `H₀` and `H₁` without
isolated vertices, `1 ≤ starCriticalRamseyNumber₂ H₀ H₁`. -/
theorem one_le_starCriticalRamseyNumber₂_of_support_eq_univ {W₀ W₁ : Type*}
    [Finite W₀] [Finite W₁] [Nonempty W₀] [Nonempty W₁]
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (h₀ : H₀.support = Set.univ) (h₁ : H₁.support = Set.univ) :
    1 ≤ starCriticalRamseyNumber₂ H₀ H₁ := by
  have htwo := two_le_edgeRamseyNumber₂_of_support_eq_univ h₀ h₁
  rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, lt_starCriticalRamseyNumber₂_iff,
    isEdgeRamsey₂_starCriticalHost_zero_iff h₀ h₁, ← edgeRamseyNumber₂_le_iff]
  omega

/-- Hook–Isaak two-sided bounds: for nonempty finite target graphs `H₀` and `H₁` without isolated
vertices, `1 ≤ starCriticalRamseyNumber₂ H₀ H₁ ≤ edgeRamseyNumber₂ H₀ H₁ - 1`. -/
theorem hook_isaak_starCriticalRamseyNumber₂_bounds {W₀ W₁ : Type*}
    [Finite W₀] [Finite W₁] [Nonempty W₀] [Nonempty W₁]
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (h₀ : H₀.support = Set.univ) (h₁ : H₁.support = Set.univ) :
    1 ≤ starCriticalRamseyNumber₂ H₀ H₁ ∧
      starCriticalRamseyNumber₂ H₀ H₁ ≤ edgeRamseyNumber₂ H₀ H₁ - 1 :=
  ⟨one_le_starCriticalRamseyNumber₂_of_support_eq_univ h₀ h₁,
    starCriticalRamseyNumber₂_le_edgeRamseyNumber₂_sub_one H₀ H₁⟩

/-- For nonempty finite target graphs `H₀` and `H₁` without isolated vertices,
`starCriticalRamseyNumber₂ H₀ H₁` agrees with the infimum restricted to `1 ≤ k`. -/
theorem starCriticalRamseyNumber₂_eq_sInf_pos {W₀ W₁ : Type*}
    [Finite W₀] [Finite W₁] [Nonempty W₀] [Nonempty W₁]
    {H₀ : SimpleGraph W₀} {H₁ : SimpleGraph W₁}
    (h₀ : H₀.support = Set.univ) (h₁ : H₁.support = Set.univ) :
    starCriticalRamseyNumber₂ H₀ H₁ =
      sInf {k : ℕ | 1 ≤ k ∧
        (starCriticalHost (edgeRamseyNumber₂ H₀ H₁ - 1) k).IsEdgeRamsey₂ H₀ H₁} := by
  have hone := one_le_starCriticalRamseyNumber₂_of_support_eq_univ h₀ h₁
  rw [starCriticalRamseyNumber₂_def]; congr 1; ext k
  simp only [Set.mem_ofPred_eq, iff_and_self]
  exact fun hk ↦ hone.trans (starCriticalRamseyNumber₂_le_iff.mpr hk)

end StarCriticalRamseyNumber

/-! ### 4. The Edge-Augmented Star `starPlusEdge` ($K_{1,m} + e$) -/

section StarPlusEdge

/-- The edge-augmented star $K_{1,m} + e$ on `Fin (m + 1)`: vertex `0` is universal and, when
`2 ≤ m`, leaves `1` and `2` are joined by an additional edge. -/
def starPlusEdge (m : ℕ) : SimpleGraph (Fin (m + 1)) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of adjacency in `SimpleGraph.starPlusEdge`. -/
theorem starPlusEdge_def (m : ℕ) :
    (starPlusEdge m).Adj = fun u v ↦
      u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1)) := rfl

/-- Decidable adjacency instance for `SimpleGraph.starPlusEdge`. -/
instance instDecidableRelStarPlusEdgeAdj (m : ℕ) :
    DecidableRel (starPlusEdge m).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1))))

@[simp, grind =] theorem starPlusEdge_adj {m : ℕ} {u v : Fin (m + 1)} :
    (starPlusEdge m).Adj u v ↔
      u ≠ v ∧ (u = 0 ∨ v = 0 ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1)) := Iff.rfl

/-- The `m`-leaf star `starGraph (0 : Fin (m + 1))` is a spanning subgraph of `starPlusEdge m`. -/
theorem starGraph_le_starPlusEdge (m : ℕ) :
    starGraph (0 : Fin (m + 1)) ≤ starPlusEdge m :=
  fun _ _ h ↦ ⟨(starGraph_adj.mp h).1,
    (starGraph_adj.mp h).2.elim Or.inl (fun hv ↦ Or.inr (Or.inl hv))⟩

/-- Every vertex of `starPlusEdge m` belongs to its support whenever `1 ≤ m`. -/
theorem support_starPlusEdge_eq_univ {m : ℕ} (hm : 1 ≤ m) :
    (starPlusEdge m).support = Set.univ :=
  Set.eq_univ_of_univ_subset
    (support_starGraph_eq_univ hm ▸ support_mono (starGraph_le_starPlusEdge m))

/-- For every `m : ℕ`, `starPlusEdge m` is connected. -/
theorem connected_starPlusEdge (m : ℕ) : (starPlusEdge m).Connected :=
  .of_isUniversal (v := 0) fun _ hne ↦ ⟨hne, Or.inl rfl⟩

/-- At `m = 2`, `starPlusEdge 2` ($K_{1,2} + e$) is the complete graph $K_3$ on `Fin 3`. -/
theorem starPlusEdge_two_eq_top : starPlusEdge 2 = (⊤ : SimpleGraph (Fin 3)) := by
  ext u v; simp only [starPlusEdge_adj, top_adj, Fin.ext_iff, Fin.val_zero]; omega

private lemma map_starPlusEdge_adj_of_fixes {m : ℕ} (hm : 2 ≤ m) {u v : Fin (m + 1)}
    (π : Fin (m + 1) ≃ Fin (m + 1)) (hπ0 : π 0 = 0)
    (hπ1 : π ⟨1, by omega⟩ = u) (hπ2 : π ⟨2, by omega⟩ = v) (x y : Fin (m + 1)) :
    (starGraph (0 : Fin (m + 1)) ⊔ fromEdgeSet {s(u, v)}).Adj (π x) (π y) ↔
      (starPlusEdge m).Adj x y := by
  have hπ0_x : π x = 0 ↔ x = 0 := ⟨fun h ↦ π.injective (h.trans hπ0.symm), fun h ↦ h ▸ hπ0⟩
  have hπ0_y : π y = 0 ↔ y = 0 := ⟨fun h ↦ π.injective (h.trans hπ0.symm), fun h ↦ h ▸ hπ0⟩
  have hπa_x : π x = u ↔ x.val = 1 := by rw [← hπ1, π.injective.eq_iff, Fin.ext_iff]
  have hπb_x : π x = v ↔ x.val = 2 := by rw [← hπ2, π.injective.eq_iff, Fin.ext_iff]
  have hπa_y : π y = u ↔ y.val = 1 := by rw [← hπ1, π.injective.eq_iff, Fin.ext_iff]
  have hπb_y : π y = v ↔ y.val = 2 := by rw [← hπ2, π.injective.eq_iff, Fin.ext_iff]
  rw [sup_adj, starGraph_adj, fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff, starPlusEdge_adj,
    π.injective.ne_iff, hπ0_x, hπ0_y, hπa_x, hπb_x, hπa_y, hπb_y]
  refine ⟨?_, ?_⟩
  · rintro (⟨hne, h0 | h0⟩ | ⟨⟨hx1, hy2⟩ | ⟨hx2, hy1⟩, -⟩)
    exacts [⟨hne, Or.inl h0⟩, ⟨hne, Or.inr (Or.inl h0)⟩,
      ⟨fun hxy ↦ by rw [hxy, hy2] at hx1; omega, Or.inr (Or.inr (Or.inl ⟨hx1, hy2⟩))⟩,
      ⟨fun hxy ↦ by rw [hxy, hy1] at hx2; omega, Or.inr (Or.inr (Or.inr ⟨hx2, hy1⟩))⟩]
  · rintro ⟨hne, rfl | rfl | ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩⟩
    exacts [Or.inl ⟨hne, Or.inl rfl⟩, Or.inl ⟨hne, Or.inr rfl⟩,
      Or.inr ⟨Or.inl ⟨hx1, hy2⟩, hne⟩, Or.inr ⟨Or.inr ⟨hx2, hy1⟩, hne⟩]

/-- Uniqueness of $K_{1,m} + e$ up to isomorphism (`2 ≤ m`): adding any single edge between two
distinct nonzero leaves `u` and `v` of `starGraph (0 : Fin (m + 1))` produces a graph isomorphic
to `starPlusEdge m`. -/
def starPlusEdgeIsoStarSupEdge {m : ℕ} (hm : 2 ≤ m) {u v : Fin (m + 1)}
    (huv : u ≠ v) (hu0 : u ≠ 0) (hv0 : v ≠ 0) :
    starPlusEdge m ≃g starGraph (0 : Fin (m + 1)) ⊔ fromEdgeSet {s(u, v)} where
  toEquiv :=
    (Equiv.swap (⟨1, by omega⟩ : Fin (m + 1)) u).trans
      (Equiv.swap (Equiv.swap (⟨1, by omega⟩ : Fin (m + 1)) u ⟨2, by omega⟩) v)
  map_rel_iff' := by
    intro x y
    let a : Fin (m + 1) := ⟨1, by omega⟩
    let b : Fin (m + 1) := ⟨2, by omega⟩
    let σ₁ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap a u
    have hσ₁0 : σ₁ 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp [a, Fin.ext_iff]) hu0.symm
    have hσ₁a : σ₁ a = u := Equiv.swap_apply_left a u
    have hb'0 : σ₁ b ≠ 0 := fun h ↦
      (by simp [b, Fin.ext_iff] : b ≠ 0) (σ₁.injective (h.trans hσ₁0.symm))
    have hb'u : σ₁ b ≠ u := fun h ↦
      (by simp [a, b, Fin.ext_iff] : b ≠ a) (σ₁.injective (h.trans hσ₁a.symm))
    exact map_starPlusEdge_adj_of_fixes hm (σ₁.trans (Equiv.swap (σ₁ b) v))
      (by change Equiv.swap (σ₁ b) v (σ₁ 0) = 0
          rw [hσ₁0, Equiv.swap_apply_of_ne_of_ne hb'0.symm hv0.symm])
      (by change Equiv.swap (σ₁ b) v (σ₁ a) = u
          rw [hσ₁a, Equiv.swap_apply_of_ne_of_ne hb'u.symm huv])
      (Equiv.swap_apply_left (σ₁ b) v) x y

/-- The center vertex `0` of `starPlusEdge m` has degree `m`. -/
theorem degree_starPlusEdge_zero (m : ℕ) : (starPlusEdge m).degree 0 = m := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (starPlusEdge m).neighborFinset 0 = ({0} : Finset (Fin (m + 1)))ᶜ := by
    ext v; simp [mem_neighborFinset, eq_comm]
  rw [hset, Finset.card_compl, Finset.card_singleton, Fintype.card_fin, Nat.add_sub_cancel]

/-- For `2 ≤ m`, leaf `1` of `starPlusEdge m` has degree `2`. -/
theorem degree_starPlusEdge_one {m : ℕ} (hm : 2 ≤ m) :
    (starPlusEdge m).degree ⟨1, by omega⟩ = 2 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (starPlusEdge m).neighborFinset ⟨1, by omega⟩ = {0, ⟨2, by omega⟩} := by
    ext v; rw [mem_neighborFinset, starPlusEdge_adj, Finset.mem_insert, Finset.mem_singleton]
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
    exact ⟨fun ⟨hne, h⟩ ↦ by rcases h with h | h | ⟨-, h⟩ | ⟨h, -⟩ <;> omega,
      fun h ↦ by rcases h with h | h; exacts [⟨by omega, Or.inr (Or.inl h)⟩,
        ⟨by omega, Or.inr (Or.inr (Or.inl ⟨trivial, h⟩))⟩]⟩
  rw [hset, Finset.card_pair (by simp [Fin.ext_iff])]

/-- For `2 ≤ m`, leaf `2` of `starPlusEdge m` has degree `2`. -/
theorem degree_starPlusEdge_two {m : ℕ} (hm : 2 ≤ m) :
    (starPlusEdge m).degree ⟨2, by omega⟩ = 2 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (starPlusEdge m).neighborFinset ⟨2, by omega⟩ = {0, ⟨1, by omega⟩} := by
    ext v; rw [mem_neighborFinset, starPlusEdge_adj, Finset.mem_insert, Finset.mem_singleton]
    simp only [ne_eq, Fin.ext_iff, Fin.val_zero]
    exact ⟨fun ⟨hne, h⟩ ↦ by rcases h with h | h | ⟨h, -⟩ | ⟨-, h⟩ <;> omega,
      fun h ↦ by rcases h with h | h; exacts [⟨by omega, Or.inr (Or.inl h)⟩,
        ⟨by omega, Or.inr (Or.inr (Or.inr ⟨trivial, h⟩))⟩]⟩
  rw [hset, Finset.card_pair (by simp [Fin.ext_iff])]

/-- Every leaf `v` of `starPlusEdge m` with `3 ≤ v.val` has degree `1`. -/
theorem degree_starPlusEdge_of_three_le {m : ℕ} {v : Fin (m + 1)} (hv : 3 ≤ v.val) :
    (starPlusEdge m).degree v = 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hset : (starPlusEdge m).neighborFinset v = {0} := by
    ext w
    simp only [mem_neighborFinset, starPlusEdge_adj, Finset.mem_singleton, ne_eq, Fin.ext_iff,
      Fin.val_zero]; omega
  rw [hset, Finset.card_singleton]

/-- For `2 ≤ m`, `starPlusEdge m` contains `{0, 1, 2}` as a triangle and is not `3`-clique-free. -/
theorem not_cliqueFree_starPlusEdge_three {m : ℕ} (hm : 2 ≤ m) :
    ¬ (starPlusEdge m).CliqueFree 3 := fun hfree ↦
  hfree {0, ⟨1, by omega⟩, ⟨2, by omega⟩} (by rw [is3Clique_triple_iff]; simp [Fin.ext_iff])

/-- No triangle-free graph `G` (`G.CliqueFree 3`) contains `starPlusEdge m` when `2 ≤ m`. -/
theorem not_starPlusEdge_isContained_of_cliqueFree_three {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 2 ≤ m) (hG : G.CliqueFree 3) : ¬ (starPlusEdge m ⊑ G) := fun hsub ↦
  (not_cliqueFree_iff_top_isContained 3).mpr
    (((not_cliqueFree_iff_top_isContained 3).mp (not_cliqueFree_starPlusEdge_three hm)).trans hsub)
    hG

/-- No bipartite graph `G` (`G.IsBipartite`) contains `starPlusEdge m` when `2 ≤ m`. -/
theorem not_starPlusEdge_isContained_of_isBipartite {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 2 ≤ m) (hG : G.IsBipartite) : ¬ (starPlusEdge m ⊑ G) :=
  not_starPlusEdge_isContained_of_cliqueFree_three hm (hG.cliqueFree (by decide))

/-- Exact containment criterion for `starPlusEdge m` (`2 ≤ m`): a finite simple graph `G` contains
$K_{1,m} + e$ if and only if some vertex `v` has degree at least `m` and its neighborhood
`G.neighborSet v` contains an edge of `G`. -/
theorem starPlusEdge_isContained_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hm : 2 ≤ m) :
    starPlusEdge m ⊑ G ↔
      ∃ v : V, m ≤ G.degree v ∧
        ∃ u ∈ G.neighborSet v, ∃ w ∈ G.neighborSet v, G.Adj u w := by
  classical
  constructor
  · rintro ⟨f⟩
    refine ⟨f 0, ?_, f ⟨1, by omega⟩, f.toHom.map_adj (by simp [Fin.ext_iff]),
      f ⟨2, by omega⟩, f.toHom.map_adj (by simp [Fin.ext_iff]),
      f.toHom.map_adj (by simp [Fin.ext_iff])⟩
    rw [← card_neighborFinset_eq_degree]
    let g : Fin m → G.neighborFinset (f 0) := fun i ↦
      ⟨f i.succ, (G.mem_neighborFinset _ _).mpr
        (f.toHom.map_adj ⟨(Fin.succ_ne_zero i).symm, Or.inl rfl⟩)⟩
    have hg : Function.Injective g := fun i j hij ↦
      Fin.succ_injective m (f.injective (congrArg Subtype.val hij))
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective g hg
  · rintro ⟨v, hdeg, u, huv, w, hwv, huw⟩
    have hu_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv
    have hw_mem : w ∈ G.neighborFinset v := (G.mem_neighborFinset v w).mpr hwv
    have huw_ne : u ≠ w := G.ne_of_adj huw
    have hpair_sub : ({u, w} : Finset V) ⊆ G.neighborFinset v := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      exacts [hu_mem, Finset.mem_singleton.mp hx' ▸ hw_mem]
    have hrem : m - 2 ≤ #(G.neighborFinset v \ {u, w}) := by
      rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair huw_ne,
        card_neighborFinset_eq_degree]; omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hrem
    let S : Finset V := insert u (insert w T)
    have huT : u ∉ T := fun h ↦ (Finset.mem_sdiff.mp (hTsub h)).2 (by simp)
    have hwT : w ∉ T := fun h ↦ (Finset.mem_sdiff.mp (hTsub h)).2 (by simp)
    have hScard : #S = m := by
      rw [Finset.card_insert_of_notMem (by simp [huw_ne, huT]),
        Finset.card_insert_of_notMem hwT, hTcard]; omega
    have hSsub : S ⊆ G.neighborFinset v := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu_mem
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        exacts [hw_mem, Finset.sdiff_subset (hTsub hx'')]
    let e : Fin m ≃ S := Fintype.equivOfCardEq (by simp [hScard])
    let f : Fin (m + 1) → V := Fin.cases v (fun i ↦ (e i).val)
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_cases hx : x = 0
      · subst hx; by_cases hy : y = 0
        · exact hy.symm
        · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hy
          have hmem : (e j).val ∈ G.neighborFinset v := hSsub (e j).property
          have hve : v = (e j).val := hxy; rw [← hve] at hmem
          exact False.elim (G.notMem_neighborFinset_self v hmem)
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hx; by_cases hy : y = 0
        · subst hy
          have hmem : (e i).val ∈ G.neighborFinset v := hSsub (e i).property
          have hve : v = (e i).val := hxy.symm; rw [← hve] at hmem
          exact False.elim (G.notMem_neighborFinset_self v hmem)
        · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hy
          exact congrArg Fin.succ (e.injective (Subtype.ext hxy))
    let xu : Fin (m + 1) := (e.symm ⟨u, by simp [S]⟩).succ
    let xw : Fin (m + 1) := (e.symm ⟨w, by simp [S]⟩).succ
    have hfxu : f xu = u := by simp [f, xu]
    have hfxw : f xw = w := by simp [f, xw]
    have hxuw : xu ≠ xw := fun h ↦ huw_ne (hfxu ▸ hfxw ▸ congrArg f h)
    refine (starPlusEdgeIsoStarSupEdge hm hxuw (Fin.succ_ne_zero _)
      (Fin.succ_ne_zero _)).isContained.trans ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, hf_inj⟩⟩
    rcases hxy with hstar | hedge
    · rw [starGraph_adj] at hstar; rcases hstar.2 with rfl | rfl
      · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hstar.1.symm
        exact (G.mem_neighborFinset v _).mp (hSsub (e j).property)
      · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hstar.1
        exact ((G.mem_neighborFinset v _).mp (hSsub (e i).property)).symm
    · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hedge
      rcases hedge.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hfxu.symm ▸ hfxw.symm ▸ huw, hfxu.symm ▸ hfxw.symm ▸ huw.symm]

/-- Avoidance-to-clique lemma (`2 ≤ m`): if `H_B` avoids `starPlusEdge m`, `m ≤ H_B.degree v`, and
`H_R` and `H_B` together cover all pairs of distinct vertices in a subset `S ⊆ H_B.neighborSet v`,
then `S` is a clique in `H_R`. -/
theorem isClique_of_subset_neighborSet_of_not_starPlusEdge {V : Type*} [Fintype V]
    {H_R H_B : SimpleGraph V} [DecidableRel H_B.Adj] {m : ℕ} (hm : 2 ≤ m)
    (hno : ¬ (starPlusEdge m ⊑ H_B)) {v : V} (hdeg : m ≤ H_B.degree v)
    {S : Set V} (hS : S ⊆ H_B.neighborSet v)
    (hcov : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → H_R.Adj x y ∨ H_B.Adj x y) :
    H_R.IsClique S :=
  fun x hx y hy hxy ↦ (hcov x hx y hy hxy).elim id fun hB ↦
    False.elim (hno ((starPlusEdge_isContained_iff hm).mpr ⟨v, hdeg, x, hS hx, y, hS hy, hB⟩))

/-- Complement avoidance-to-clique lemma (`2 ≤ m`): if `Gᶜ` avoids `starPlusEdge m` and
`m ≤ Gᶜ.degree v`, then `Gᶜ.neighborSet v` is a clique in `G`. -/
theorem isClique_neighborSet_compl_of_not_starPlusEdge_compl {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel Gᶜ.Adj] {m : ℕ} (hm : 2 ≤ m)
    (hno : ¬ (starPlusEdge m ⊑ Gᶜ)) {v : V} (hdeg : m ≤ Gᶜ.degree v) :
    G.IsClique (Gᶜ.neighborSet v) := by
  refine isClique_of_subset_neighborSet_of_not_starPlusEdge hm hno hdeg Set.Subset.rfl ?_
  intro x _ y _ hxy; by_cases hG : G.Adj x y
  exacts [Or.inl hG, Or.inr ((G.compl_adj x y).mpr ⟨hxy, hG⟩)]

/-- Any graph `G` containing a clique finset `S` of cardinality at least `n + 1` contains the
`n`-leaf star `starGraph (0 : Fin (n + 1))`. -/
theorem starGraph_isContained_of_isClique_card {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {n : ℕ} (hclq : G.IsClique (S : Set V)) (hcard : n + 1 ≤ #S) :
    starGraph (0 : Fin (n + 1)) ⊑ G := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨e⟩ : Nonempty (Fin (n + 1) ↪ T) :=
    Function.Embedding.nonempty_of_card_le (by simp [hTcard])
  exact ⟨⟨⟨fun i ↦ (e i).val, fun {x y} hxy ↦ hclq (hTS (e x).property) (hTS (e y).property)
    (fun hEq ↦ hxy.ne (e.injective (Subtype.ext hEq)))⟩,
    fun x y hxy ↦ e.injective (Subtype.ext hxy)⟩⟩

/-- Star-forcing from `starPlusEdge m`-avoidance (`2 ≤ m`, `n + 1 ≤ m`): if `H_B` avoids
`starPlusEdge m`, `m ≤ H_B.degree v`, and `H_R` and `H_B` cover all pairs of distinct vertices in
`H_B.neighborSet v`, then `H_R` contains `starGraph (0 : Fin (n + 1))`. -/
theorem starGraph_isContained_of_not_starPlusEdge {V : Type*} [Fintype V]
    {H_R H_B : SimpleGraph V} [DecidableRel H_B.Adj] {n m : ℕ} (hm : 2 ≤ m) (hnm : n + 1 ≤ m)
    (hno : ¬ (starPlusEdge m ⊑ H_B)) {v : V} (hdeg : m ≤ H_B.degree v)
    (hcov : ∀ x ∈ H_B.neighborSet v, ∀ y ∈ H_B.neighborSet v, x ≠ y →
      H_R.Adj x y ∨ H_B.Adj x y) :
    starGraph (0 : Fin (n + 1)) ⊑ H_R := by
  have hclq : H_R.IsClique ((H_B.neighborFinset v : Finset V) : Set V) := by
    rw [coe_neighborFinset]
    exact isClique_of_subset_neighborSet_of_not_starPlusEdge hm hno hdeg Set.Subset.rfl hcov
  refine starGraph_isContained_of_isClique_card hclq ?_
  rw [card_neighborFinset_eq_degree]; exact hnm.trans hdeg

/-- Complement star-forcing (`2 ≤ m`, `n + 1 ≤ m`): if `Gᶜ` avoids `starPlusEdge m` and
`m ≤ Gᶜ.degree v`, then `G` contains `starGraph (0 : Fin (n + 1))`. -/
theorem starGraph_isContained_of_not_starPlusEdge_compl {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel Gᶜ.Adj] {n m : ℕ} (hm : 2 ≤ m) (hnm : n + 1 ≤ m)
    (hno : ¬ (starPlusEdge m ⊑ Gᶜ)) {v : V} (hdeg : m ≤ Gᶜ.degree v) :
    starGraph (0 : Fin (n + 1)) ⊑ G := by
  refine starGraph_isContained_of_not_starPlusEdge hm hnm hno hdeg ?_
  intro x _ y _ hxy; by_cases hG : G.Adj x y
  exacts [Or.inl hG, Or.inr ((G.compl_adj x y).mpr ⟨hxy, hG⟩)]

end StarPlusEdge

/-! ### 5. Concrete Interior and Sharpness Witnesses -/

section Witnesses

private lemma copy_fin_two_of_adj {V : Type*} {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) :
    (⊤ : SimpleGraph (Fin 2)) ⊑ G := by
  refine ⟨⟨⟨fun i ↦ if i = 0 then u else v, fun {x y} hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩⟩
  · fin_cases x <;> fin_cases y
    exacts [(hxy rfl).elim, huv, huv.symm, (hxy rfl).elim]
  · fin_cases x <;> fin_cases y
    exacts [rfl, (huv.ne hxy).elim, (huv.ne hxy.symm).elim, rfl]

private lemma not_isEdgeRamsey₂_starCriticalHost_four_two :
    ¬ (starCriticalHost 4 2).IsEdgeRamsey₂
      (starGraph (0 : Fin 3)) (⊤ : SimpleGraph (Fin 3)) := by
  rw [isEdgeRamsey₂_iff]; intro h
  let G₀ : SimpleGraph (Fin 4) :=
    { Adj := fun i j ↦ i ≠ j ∧ i.val / 2 = j.val / 2
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  let C := starCriticalEdgeLabeling 4 2 G₀ (fun _ ↦ False)
  rcases h C with hstar | htri
  · rw [starGraph_isContained_iff_exists_le_degree] at hstar
    obtain ⟨v, hv⟩ := hstar
    rw [← card_neighborFinset_eq_degree] at hv
    obtain ⟨u, hu, w, hw, huw⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hv)
    have hvu := ((C.labelGraph 0).mem_neighborFinset v u).mp hu
    have hvw := ((C.labelGraph 0).mem_neighborFinset v w).mp hw
    cases v with
    | none => cases u <;> simp [C] at hvu
    | some i =>
      cases u with
      | none => simp [C] at hvu
      | some ju =>
        cases w with
        | none => simp [C] at hvw
        | some jw =>
          have h1 : G₀.Adj i ju := by simpa [C] using hvu
          have h2 : G₀.Adj i jw := by simpa [C] using hvw
          have := i.isLt; have := ju.isLt; have := jw.isLt
          have := Fin.val_ne_of_ne (fun heq ↦ huw (congrArg Option.some heq))
          have := Fin.val_ne_of_ne h1.1; have := Fin.val_ne_of_ne h2.1
          have := h1.2; have := h2.2; omega
  · obtain ⟨f⟩ := htri
    let part : Option (Fin 4) → Fin 2 := fun | none => 1 | some i => if i.val < 2 then 0 else 1
    have hbipart : ∀ {x y : Option (Fin 4)}, (C.labelGraph 1).Adj x y → part x ≠ part y := by
      intro x y hxy
      cases x with
      | none =>
        cases y with
        | none => exact False.elim (starCriticalEdgeLabeling_labelGraph_one_adj_none_none hxy)
        | some j =>
          change 1 ≠ if j.val < 2 then (0 : Fin 2) else 1
          rw [ite_eq_left_of_eq_true _ _
            (eq_true (starCriticalEdgeLabeling_labelGraph_one_adj_none_some.mp hxy).1)]; decide
      | some i =>
        cases y with
        | none =>
          change (if i.val < 2 then (0 : Fin 2) else 1) ≠ 1
          rw [ite_eq_left_of_eq_true _ _
            (eq_true (starCriticalEdgeLabeling_labelGraph_one_adj_some_none.mp hxy).1)]; decide
        | some j =>
          obtain ⟨hij, hnotG₀⟩ := starCriticalEdgeLabeling_labelGraph_one_adj_some_some.mp hxy
          have hdiv : i.val / 2 ≠ j.val / 2 := fun hd ↦ hnotG₀ ⟨hij, hd⟩
          have := i.isLt; have := j.isLt; dsimp [part]; split_ifs <;> omega
    have := hbipart (f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1))
    have := hbipart (f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2))
    have := hbipart (f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)); omega

private lemma isEdgeRamsey₂_starCriticalHost_four_three :
    (starCriticalHost 4 3).IsEdgeRamsey₂
      (starGraph (0 : Fin 3)) (⊤ : SimpleGraph (Fin 3)) := by
  classical
  rw [isEdgeRamsey₂_iff]; intro C; by_contra h; rw [not_or] at h
  obtain ⟨hnostar, hnotri⟩ := h
  have hcf : (C.labelGraph 1).CliqueFree 3 := by
    by_contra hncf; exact hnotri ((not_cliqueFree_iff_top_isContained 3).mp hncf)
  have hno3 : ¬ (starPlusEdge 3 ⊑ C.labelGraph 1) :=
    not_starPlusEdge_isContained_of_cliqueFree_three (by decide) hcf
  let emb : Copy (⊤ : SimpleGraph (Fin 4)) (starCriticalHost 4 3) :=
    ⟨(starCriticalHostCoreEmbedding 4 3).toHom, (starCriticalHostCoreEmbedding 4 3).injective⟩
  let C₀ : TopEdgeLabeling (Fin 4) (Fin 2) := C.pullback emb.toHom
  have hcore_pos : ∀ i : Fin 4, 1 ≤ (C₀.labelGraph 0).degree i := fun i ↦ by
    by_contra! hzero
    have hdeg_compl : 3 ≤ (C₀.labelGraph 0)ᶜ.degree i := by
      rw [degree_compl, Fintype.card_fin]; omega
    have hno_compl : ¬ (starPlusEdge 3 ⊑ (C₀.labelGraph 0)ᶜ) := by
      rw [← TopEdgeLabeling.labelGraph_one_eq_compl]
      exact fun hc ↦ hno3 (hc.trans (emb.isContained_labelGraph_pullback C 1))
    exact hnostar ((starGraph_isContained_of_not_starPlusEdge_compl (n := 2) (m := 3)
      (by decide) (by decide) hno_compl hdeg_compl).trans
      (emb.isContained_labelGraph_pullback C 0))
  have hapex_blue : ∀ i : Fin 4, i.val < 3 → (C.labelGraph 1).Adj none (some i) := fun i hi ↦ by
    rcases C.labelGraph_zero_or_one_adj_of_adj (starCriticalHost_adj_none_some.mpr hi) with h0 | h1
    · exfalso
      have hdeg := degree_labelGraph_starCriticalHost_some C 0 i
      rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hdeg
      have hpos_i :
          1 ≤ ((C.pullback (starCriticalHostCoreEmbedding 4 3).toHom).labelGraph 0).degree i :=
        hcore_pos i
      exact hnostar (starGraph_isContained_iff_exists_le_degree.mpr ⟨some i, by omega⟩)
    · exact h1
  have hdeg_none : 3 ≤ (C.labelGraph 1).degree none := by
    rw [← card_neighborFinset_eq_degree]
    have hsub : ({some 0, some 1, some 2} : Finset (Option (Fin 4))) ⊆
        (C.labelGraph 1).neighborFinset none := fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      exacts [((C.labelGraph 1).mem_neighborFinset _ _).mpr (hapex_blue 0 (by decide)),
        ((C.labelGraph 1).mem_neighborFinset _ _).mpr (hapex_blue 1 (by decide)),
        ((C.labelGraph 1).mem_neighborFinset _ _).mpr (hapex_blue 2 (by decide))]
    have hcard3 : #({some 0, some 1, some 2} : Finset (Option (Fin 4))) = 3 := by decide
    have := Finset.card_le_card hsub; omega
  refine hnostar (starGraph_isContained_of_not_starPlusEdge (n := 2) (m := 3)
    (by decide) (by decide) hno3 hdeg_none fun x hx y hy hxy ↦ ?_)
  cases x with
  | none => exact False.elim (((C.labelGraph 1).loopless.irrefl none) hx)
  | some ix =>
    cases y with
    | none => exact False.elim (((C.labelGraph 1).loopless.irrefl none) hy)
    | some iy =>
      exact C.labelGraph_zero_or_one_adj_of_adj
        (starCriticalHost_adj_some_some.mpr fun hEq ↦ hxy (congrArg Option.some hEq))

/-- Strict interior witness: $r_*(K_{1,2}, K_3) = 3$, lying strictly between `1` and
$r(K_{1,2}, K_3) - 1 = 4$. -/
theorem starCriticalRamseyNumber₂_starGraph_two_top_three :
    starCriticalRamseyNumber₂ (starGraph (0 : Fin 3)) (⊤ : SimpleGraph (Fin 3)) = 3 := by
  rw [starCriticalRamseyNumber₂_eq_iff (by decide : 1 ≤ 3), edgeRamseyNumber₂_starGraph_two_three]
  exact ⟨isEdgeRamsey₂_starCriticalHost_four_three, not_isEdgeRamsey₂_starCriticalHost_four_two⟩

/-- Exact two-color Ramsey evaluation $r(K_2 \sqcup K_1, K_2) = 3$, where $K_2 \sqcup K_1$ is
represented by `starCriticalHost 2 0`. -/
theorem edgeRamseyNumber₂_starCriticalHost_two_zero_top_two :
    edgeRamseyNumber₂ (starCriticalHost 2 0) (⊤ : SimpleGraph (Fin 2)) = 3 := by
  apply le_antisymm
  · rw [edgeRamseyNumber₂_le_iff, isEdgeRamsey₂_iff]; intro C
    by_cases hblue : ∃ u v : Fin 3, (C.labelGraph 1).Adj u v
    · obtain ⟨u, v, huv⟩ := hblue; exact Or.inr (copy_fin_two_of_adj huv)
    · push Not at hblue
      have htop : C.labelGraph 0 = ⊤ := by
        ext u v; simp only [top_adj]
        exact ⟨(C.labelGraph 0).ne_of_adj, fun huv ↦
          (C.labelGraph_zero_or_one_adj_of_adj huv).elim id fun h1 ↦ False.elim (hblue u v h1)⟩
      rw [htop]
      exact Or.inl (isContained_top_iff.mpr (Function.Embedding.nonempty_of_card_le (by decide)))
  · have havoid := lt_edgeRamseyNumber₂_of_avoid (G := (⊤ : SimpleGraph (Fin 2)))
      (H₀ := starCriticalHost 2 0) (H₁ := (⊤ : SimpleGraph (Fin 2)))
      (fun ⟨f⟩ ↦ by have hle := Fintype.card_le_of_injective f f.injective; revert hle; decide)
      (by rw [compl_top]; exact free_bot fun h ↦
        (h ▸ (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1) : (⊥ : SimpleGraph (Fin 2)).Adj 0 1))
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at havoid; omega

/-- Hypothesis-sharpness witness: `starCriticalHost 2 0` ($K_2 \sqcup K_1$, which has an isolated
vertex `none`) satisfies $r_*(K_2 \sqcup K_1, K_2) = 0$, showing that `support = Set.univ` cannot
be omitted in `one_le_starCriticalRamseyNumber₂_of_support_eq_univ`. -/
theorem starCriticalRamseyNumber₂_starCriticalHost_two_zero_top_two :
    starCriticalRamseyNumber₂ (starCriticalHost 2 0) (⊤ : SimpleGraph (Fin 2)) = 0 := by
  rw [← Nat.le_zero, starCriticalRamseyNumber₂_le_iff,
    edgeRamseyNumber₂_starCriticalHost_two_zero_top_two, isEdgeRamsey₂_iff]
  intro C
  rcases C.labelGraph_zero_or_one_adj_of_adj
      (by decide : (starCriticalHost 2 0).Adj (some 0) (some 1)) with h0 | h1
  · left
    have heq : C.labelGraph 0 = starCriticalHost 2 0 := by
      ext u v; refine ⟨fun h ↦ EdgeLabeling.labelGraph_le C h, fun h ↦ ?_⟩
      cases u with
      | none => cases v <;> simp at h
      | some i =>
        cases v with
        | none => simp at h
        | some j =>
          fin_cases i <;> fin_cases j
          exacts [(h rfl).elim, h0, h0.symm, (h rfl).elim]
    rw [heq]; exact IsContained.rfl
  · exact Or.inr (copy_fin_two_of_adj h1)

end Witnesses

end SimpleGraph
