module

public import PaperLib.Combinatorics.Grid.ToroidalGrid
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Data.Finset.Prod

/-!
# Toroidal Grid Graphs: Connectivity, Cyclic Intervals, and Complement Connectivity

This module establishes global connectivity and subgraph connectivity results for finite
toroidal grid graphs `SimpleGraph.toroidalGridGraph N M`:
- global connectivity `SimpleGraph.connected_toroidalGridGraph` for all $N, M \ge 1$;
- $2$-connectivity (connectivity after deleting any single vertex)
  `SimpleGraph.connected_delete_singleton_toroidalGridGraph` for all $N, M \ge 3$;
- cyclic intervals `SimpleGraph.cyclicInterval` on `Fin N`, their membership, cardinality,
  universal equality, internal adjacency (`SimpleGraph.exists_cycleStep_mem_cyclicInterval`), and
  external neighbor bound (`SimpleGraph.card_filter_cycleStep_cyclicInterval_le_one`);
- cyclic rectangles `SimpleGraph.cyclicRect` on `Fin N × Fin M`, their membership, cardinality,
  external neighbor bound (`SimpleGraph.card_neighborFinset_inter_cyclicRect_le_one`), and internal
  degree lower bound (`SimpleGraph.two_le_card_neighborFinset_inter_cyclicRect`);
- complement connectivity `SimpleGraph.connected_induce_compl_cyclicRect` for proper cyclic
  rectangles with margin $\ge 3$ in each non-wrapping direction when $N, M \ge 5$.

## Main declarations

- `SimpleGraph.connected_toroidalGridGraph`,
  `SimpleGraph.connected_delete_singleton_toroidalGridGraph`.
- `SimpleGraph.cyclicInterval`, `SimpleGraph.cyclicInterval_def`,
  `SimpleGraph.mem_cyclicInterval`, `SimpleGraph.card_cyclicInterval`,
  `SimpleGraph.cyclicInterval_eq_univ`, `SimpleGraph.exists_cycleStep_mem_cyclicInterval`,
  `SimpleGraph.card_filter_cycleStep_cyclicInterval_le_one`.
- `SimpleGraph.cyclicRect`, `SimpleGraph.cyclicRect_def`, `SimpleGraph.mem_cyclicRect`,
  `SimpleGraph.card_cyclicRect`, `SimpleGraph.card_neighborFinset_inter_cyclicRect_le_one`,
  `SimpleGraph.two_le_card_neighborFinset_inter_cyclicRect`.
- `SimpleGraph.connected_induce_compl_cyclicRect`.

## References

* Ge Chen, Yongyuan Yu, *Convergence Analysis and Strategy Control of Evolutionary Games with
  Imitation Rule on Toroidal Grid: A Full Version*, arXiv:2306.16628 (2023) (source licensed
  under CC0 1.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Coordinate Walk Helpers and Global / Vertex-Deleted Connectivity -/

section Connectivity

private lemma fin_val_zero {n : ℕ} [NeZero n] : (0 : Fin n).val = 0 := by simp

private lemma fin_val_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt hn]

private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (hG : G.Connected) : H.Connected := by
  rw [connected_iff_exists_forall_reachable] at hG ⊢
  obtain ⟨v₀, hv₀⟩ := hG
  refine ⟨φ v₀, fun w ↦ ?_⟩
  obtain ⟨p⟩ := hv₀ (φ.symm w)
  have hwalk : H.Walk (φ v₀) (φ (φ.symm w)) := p.map φ.toHom
  rw [φ.apply_symm_apply] at hwalk
  exact ⟨hwalk⟩

private def induceIsoOfEquiv {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (S : Set V) (T : Set W) (hST : ∀ v, v ∈ S ↔ φ v ∈ T) :
    G.induce S ≃g H.induce T where
  toFun v := ⟨φ v.val, (hST v.val).mp v.property⟩
  invFun w := ⟨φ.symm w.val,
    (hST (φ.symm w.val)).mpr (by rw [φ.apply_symm_apply]; exact w.property)⟩
  left_inv v := Subtype.ext (φ.symm_apply_apply v.val)
  right_inv w := Subtype.ext (φ.apply_symm_apply w.val)
  map_rel_iff' {v₁ v₂} := by
    simp only [induce_adj, Equiv.coe_fn_mk]
    exact φ.map_rel_iff

private lemma reachable_induce_snd_const_add {N M : ℕ}
    {S : Set (Fin N × Fin M)} (y : Fin M) (k₁ d : ℕ) (hkN : k₁ + d < N)
    (hS : ∀ k, (hk1 : k₁ ≤ k) → (hk2 : k ≤ k₁ + d) → (⟨k, by omega⟩, y) ∈ S) :
    ((toroidalGridGraph N M).induce S).Reachable
      ⟨(⟨k₁, by omega⟩, y), hS k₁ le_rfl (Nat.le_add_right k₁ d)⟩
      ⟨(⟨k₁ + d, hkN⟩, y), hS (k₁ + d) (Nat.le_add_right k₁ d) le_rfl⟩ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hkN' : k₁ + d < N := Nat.lt_trans (Nat.lt_succ_self (k₁ + d)) hkN
    have hstep : ((toroidalGridGraph N M).induce S).Adj
        ⟨(⟨k₁ + d, hkN'⟩, y), hS (k₁ + d) (Nat.le_add_right k₁ d) (Nat.le_succ _)⟩
        ⟨(⟨k₁ + (d + 1), hkN⟩, y), hS (k₁ + (d + 1)) (Nat.le_add_right k₁ (d + 1)) le_rfl⟩ := by
      rw [induce_adj, toroidalGridGraph_adj]
      exact Or.inl ⟨cycleStep_mk_succ (k₁ + d) hkN, rfl⟩
    exact (ih hkN' (fun k hk1 hk2 ↦ hS k hk1 (hk2.trans (Nat.le_succ _)))).trans hstep.reachable

private lemma reachable_induce_snd_const {N M : ℕ}
    {S : Set (Fin N × Fin M)} (y : Fin M) {x₁ x₂ : Fin N}
    (hS : ∀ x : Fin N, min x₁.val x₂.val ≤ x.val → x.val ≤ max x₁.val x₂.val → (x, y) ∈ S) :
    ((toroidalGridGraph N M).induce S).Reachable
      ⟨(x₁, y), hS x₁ (min_le_left _ _) (le_max_left _ _)⟩
      ⟨(x₂, y), hS x₂ (min_le_right _ _) (le_max_right _ _)⟩ := by
  rcases le_total x₁.val x₂.val with hle | hle
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hkN : x₁.val + d < N := hd ▸ x₂.isLt
    have hS' : ∀ k, (hk1 : x₁.val ≤ k) → (hk2 : k ≤ x₁.val + d) → (⟨k, by omega⟩, y) ∈ S := by
      intro k hk1 hk2
      exact hS ⟨k, Nat.lt_of_le_of_lt hk2 hkN⟩
        (min_le_of_left_le hk1) (le_max_of_le_right (hk2.trans_eq hd.symm))
    have hreach := reachable_induce_snd_const_add y x₁.val d hkN hS'
    have hx1 : (⟨x₁.val, by omega⟩ : Fin N) = x₁ := Fin.ext rfl
    have hx2 : (⟨x₁.val + d, hkN⟩ : Fin N) = x₂ := Fin.ext hd.symm
    have hp1 : (⟨(⟨x₁.val, by omega⟩, y), hS' x₁.val le_rfl (Nat.le_add_right _ d)⟩ : S) =
        ⟨(x₁, y), hS x₁ (min_le_left _ _) (le_max_left _ _)⟩ :=
      Subtype.ext (Prod.ext hx1 rfl)
    have hp2 : (⟨(⟨x₁.val + d, hkN⟩, y), hS' (x₁.val + d) (Nat.le_add_right _ d) le_rfl⟩ : S) =
        ⟨(x₂, y), hS x₂ (min_le_right _ _) (le_max_right _ _)⟩ :=
      Subtype.ext (Prod.ext hx2 rfl)
    exact hp1 ▸ hp2 ▸ hreach
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hkN : x₂.val + d < N := hd ▸ x₁.isLt
    have hS' : ∀ k, (hk1 : x₂.val ≤ k) → (hk2 : k ≤ x₂.val + d) → (⟨k, by omega⟩, y) ∈ S := by
      intro k hk1 hk2
      exact hS ⟨k, Nat.lt_of_le_of_lt hk2 hkN⟩
        (min_le_of_right_le hk1) (le_max_of_le_left (hk2.trans_eq hd.symm))
    have hreach := (reachable_induce_snd_const_add y x₂.val d hkN hS').symm
    have hx2 : (⟨x₂.val, by omega⟩ : Fin N) = x₂ := Fin.ext rfl
    have hx1 : (⟨x₂.val + d, hkN⟩ : Fin N) = x₁ := Fin.ext hd.symm
    have hp2 : (⟨(⟨x₂.val, by omega⟩, y), hS' x₂.val le_rfl (Nat.le_add_right _ d)⟩ : S) =
        ⟨(x₂, y), hS x₂ (min_le_right _ _) (le_max_right _ _)⟩ :=
      Subtype.ext (Prod.ext hx2 rfl)
    have hp1 : (⟨(⟨x₂.val + d, hkN⟩, y), hS' (x₂.val + d) (Nat.le_add_right _ d) le_rfl⟩ : S) =
        ⟨(x₁, y), hS x₁ (min_le_left _ _) (le_max_left _ _)⟩ :=
      Subtype.ext (Prod.ext hx1 rfl)
    exact hp1 ▸ hp2 ▸ hreach

private lemma reachable_induce_fst_const_add {N M : ℕ}
    {S : Set (Fin N × Fin M)} (x : Fin N) (k₁ d : ℕ) (hkM : k₁ + d < M)
    (hS : ∀ k, (hk1 : k₁ ≤ k) → (hk2 : k ≤ k₁ + d) → (x, ⟨k, by omega⟩) ∈ S) :
    ((toroidalGridGraph N M).induce S).Reachable
      ⟨(x, ⟨k₁, by omega⟩), hS k₁ le_rfl (Nat.le_add_right k₁ d)⟩
      ⟨(x, ⟨k₁ + d, hkM⟩), hS (k₁ + d) (Nat.le_add_right k₁ d) le_rfl⟩ := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hkM' : k₁ + d < M := Nat.lt_trans (Nat.lt_succ_self (k₁ + d)) hkM
    have hstep : ((toroidalGridGraph N M).induce S).Adj
        ⟨(x, ⟨k₁ + d, hkM'⟩), hS (k₁ + d) (Nat.le_add_right k₁ d) (Nat.le_succ _)⟩
        ⟨(x, ⟨k₁ + (d + 1), hkM⟩), hS (k₁ + (d + 1)) (Nat.le_add_right k₁ (d + 1)) le_rfl⟩ := by
      rw [induce_adj, toroidalGridGraph_adj]
      exact Or.inr ⟨rfl, cycleStep_mk_succ (k₁ + d) hkM⟩
    exact (ih hkM' (fun k hk1 hk2 ↦ hS k hk1 (hk2.trans (Nat.le_succ _)))).trans hstep.reachable

private lemma reachable_induce_fst_const {N M : ℕ}
    {S : Set (Fin N × Fin M)} (x : Fin N) {y₁ y₂ : Fin M}
    (hS : ∀ y : Fin M, min y₁.val y₂.val ≤ y.val → y.val ≤ max y₁.val y₂.val → (x, y) ∈ S) :
    ((toroidalGridGraph N M).induce S).Reachable
      ⟨(x, y₁), hS y₁ (min_le_left _ _) (le_max_left _ _)⟩
      ⟨(x, y₂), hS y₂ (min_le_right _ _) (le_max_right _ _)⟩ := by
  rcases le_total y₁.val y₂.val with hle | hle
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hkM : y₁.val + d < M := hd ▸ y₂.isLt
    have hS' : ∀ k, (hk1 : y₁.val ≤ k) → (hk2 : k ≤ y₁.val + d) → (x, ⟨k, by omega⟩) ∈ S := by
      intro k hk1 hk2
      exact hS ⟨k, Nat.lt_of_le_of_lt hk2 hkM⟩
        (min_le_of_left_le hk1) (le_max_of_le_right (hk2.trans_eq hd.symm))
    have hreach := reachable_induce_fst_const_add x y₁.val d hkM hS'
    have hy1 : (⟨y₁.val, by omega⟩ : Fin M) = y₁ := Fin.ext rfl
    have hy2 : (⟨y₁.val + d, hkM⟩ : Fin M) = y₂ := Fin.ext hd.symm
    have hp1 : (⟨(x, ⟨y₁.val, by omega⟩), hS' y₁.val le_rfl (Nat.le_add_right _ d)⟩ : S) =
        ⟨(x, y₁), hS y₁ (min_le_left _ _) (le_max_left _ _)⟩ :=
      Subtype.ext (Prod.ext rfl hy1)
    have hp2 : (⟨(x, ⟨y₁.val + d, hkM⟩), hS' (y₁.val + d) (Nat.le_add_right _ d) le_rfl⟩ : S) =
        ⟨(x, y₂), hS y₂ (min_le_right _ _) (le_max_right _ _)⟩ :=
      Subtype.ext (Prod.ext rfl hy2)
    exact hp1 ▸ hp2 ▸ hreach
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have hkM : y₂.val + d < M := hd ▸ y₁.isLt
    have hS' : ∀ k, (hk1 : y₂.val ≤ k) → (hk2 : k ≤ y₂.val + d) → (x, ⟨k, by omega⟩) ∈ S := by
      intro k hk1 hk2
      exact hS ⟨k, Nat.lt_of_le_of_lt hk2 hkM⟩
        (min_le_of_right_le hk1) (le_max_of_le_left (hk2.trans_eq hd.symm))
    have hreach := (reachable_induce_fst_const_add x y₂.val d hkM hS').symm
    have hy2 : (⟨y₂.val, by omega⟩ : Fin M) = y₂ := Fin.ext rfl
    have hy1 : (⟨y₂.val + d, hkM⟩ : Fin M) = y₁ := Fin.ext hd.symm
    have hp2 : (⟨(x, ⟨y₂.val, by omega⟩), hS' y₂.val le_rfl (Nat.le_add_right _ d)⟩ : S) =
        ⟨(x, y₂), hS y₂ (min_le_right _ _) (le_max_right _ _)⟩ :=
      Subtype.ext (Prod.ext rfl hy2)
    have hp1 : (⟨(x, ⟨y₂.val + d, hkM⟩), hS' (y₂.val + d) (Nat.le_add_right _ d) le_rfl⟩ : S) =
        ⟨(x, y₁), hS y₁ (min_le_left _ _) (le_max_left _ _)⟩ :=
      Subtype.ext (Prod.ext rfl hy1)
    exact hp1 ▸ hp2 ▸ hreach

private lemma reachable_toroidal_snd_const {N M : ℕ} (y : Fin M) (x₁ x₂ : Fin N) :
    (toroidalGridGraph N M).Reachable (x₁, y) (x₂, y) := by
  obtain ⟨p⟩ := reachable_induce_snd_const (S := Set.univ) y (x₁ := x₁) (x₂ := x₂)
    (fun _ _ _ ↦ trivial)
  exact ⟨p.map ⟨Subtype.val, fun h ↦ h⟩⟩

private lemma reachable_toroidal_fst_const {N M : ℕ} (x : Fin N) (y₁ y₂ : Fin M) :
    (toroidalGridGraph N M).Reachable (x, y₁) (x, y₂) := by
  obtain ⟨p⟩ := reachable_induce_fst_const (S := Set.univ) x (y₁ := y₁) (y₂ := y₂)
    (fun _ _ _ ↦ trivial)
  exact ⟨p.map ⟨Subtype.val, fun h ↦ h⟩⟩

/-- For all $N, M \ge 1$, the toroidal grid graph `SimpleGraph.toroidalGridGraph N M` is
connected. -/
theorem connected_toroidalGridGraph {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) :
    (toroidalGridGraph N M).Connected := by
  rw [connected_iff_exists_forall_reachable]
  let u₀ : Fin N × Fin M := (⟨0, by omega⟩, ⟨0, by omega⟩)
  refine ⟨u₀, fun u ↦ ?_⟩
  exact (reachable_toroidal_snd_const u₀.2 u₀.1 u.1).trans
    (reachable_toroidal_fst_const u.1 u₀.2 u.2)

/-- For $N, M \ge 3$, deleting any single vertex `w₀` from `SimpleGraph.toroidalGridGraph N M`
leaves a connected induced subgraph. -/
theorem connected_delete_singleton_toroidalGridGraph {N M : ℕ} (hN : 3 ≤ N) (hM : 3 ≤ M)
    (w₀ : Fin N × Fin M) :
    ((toroidalGridGraph N M).induce {u | u ≠ w₀}).Connected := by
  let : NeZero N := ⟨by omega⟩
  let : NeZero M := ⟨by omega⟩
  let τ := toroidalGridTranslateIso N M (-w₀.1) (-w₀.2)
  have hτw₀ : τ w₀ = (0, 0) :=
    (toroidalGridTranslateIso_apply N M (-w₀.1) (-w₀.2) w₀).trans
      (Prod.ext (add_neg_cancel w₀.1) (add_neg_cancel w₀.2))
  have hST : ∀ u, u ∈ ({u | u ≠ w₀} : Set (Fin N × Fin M)) ↔
      τ u ∈ ({v | v ≠ (0, 0)} : Set (Fin N × Fin M)) := by
    intro u
    simp only [Set.mem_ofPred_eq, ne_eq, ← hτw₀]
    exact τ.injective.ne_iff.symm
  refine connected_of_iso (induceIsoOfEquiv τ _ _ hST).symm ?_
  rw [connected_iff_exists_forall_reachable]
  let S : Set (Fin N × Fin M) := {v | v ≠ (0, 0)}
  have h1M_ne : (1 : Fin M) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [fin_val_one (by omega), fin_val_zero] at hv
    omega
  have hb : ((0 : Fin N), (1 : Fin M)) ∈ S := fun h ↦ h1M_ne (congrArg Prod.snd h)
  refine ⟨⟨(0, 1), hb⟩, fun ⟨u, hu⟩ ↦ ?_⟩
  by_cases hu2 : u.2 = 0
  · have h11 : ((1 : Fin N), (1 : Fin M)) ∈ S := fun h ↦ h1M_ne (congrArg Prod.snd h)
    have hu1_mem : (u.1, (1 : Fin M)) ∈ S := fun h ↦ h1M_ne (congrArg Prod.snd h)
    have hadj1 : ((toroidalGridGraph N M).induce S).Adj ⟨(0, 1), hb⟩ ⟨(1, 1), h11⟩ := by
      rw [induce_adj, toroidalGridGraph_adj]
      refine Or.inl ⟨?_, rfl⟩
      have hstep := cycleStep_add_one (by omega : 2 ≤ N) (0 : Fin N)
      rwa [zero_add] at hstep
    have hwalk : ((toroidalGridGraph N M).induce S).Reachable ⟨(1, 1), h11⟩
        ⟨(u.1, 1), hu1_mem⟩ :=
      reachable_induce_snd_const (1 : Fin M) fun x _ _ h ↦ h1M_ne (congrArg Prod.snd h)
    have hadj2 : ((toroidalGridGraph N M).induce S).Adj ⟨(u.1, 1), hu1_mem⟩ ⟨u, hu⟩ := by
      rw [induce_adj, toroidalGridGraph_adj]
      refine Or.inr ⟨rfl, ?_⟩
      have h01 : (0 : Fin M) + 1 = 1 := zero_add 1
      have hstep : cycleStep' (0 : Fin M) 1 := by
        simpa [h01] using cycleStep_add_one (by omega : 2 ≤ M) (0 : Fin M)
      exact hu2 ▸ (cycleStep_comm (0 : Fin M) 1).mp hstep
    exact (hadj1.reachable.trans hwalk).trans hadj2.reachable
  · have h0u2 : ((0 : Fin N), u.2) ∈ S := fun h ↦ hu2 (congrArg Prod.snd h)
    have hwalk1 : ((toroidalGridGraph N M).induce S).Reachable ⟨(0, 1), hb⟩ ⟨(0, u.2), h0u2⟩ := by
      refine reachable_induce_fst_const (0 : Fin N) fun y hy1 _ h ↦ ?_
      have hy0 : y = 0 := congrArg Prod.snd h
      have hu2_pos : 1 ≤ u.2.val :=
        Nat.pos_of_ne_zero (fun h0 ↦ hu2 (Fin.ext (by rw [h0]; simp)))
      have h1_le : 1 ≤ y.val :=
        le_trans (le_min (@fin_val_one M _ (by omega)).symm.le hu2_pos) hy1
      rw [hy0] at h1_le
      simp at h1_le
    have hwalk2 : ((toroidalGridGraph N M).induce S).Reachable ⟨(0, u.2), h0u2⟩ ⟨u, hu⟩ := by
      have h' := reachable_induce_snd_const (S := S) u.2 (x₁ := (0 : Fin N)) (x₂ := u.1)
        (fun x _ _ h ↦ hu2 (congrArg Prod.snd h))
      simpa [Prod.eta] using h'
    exact hwalk1.trans hwalk2

end Connectivity

/-! ### 2. Cyclic Intervals on `Fin N` -/

section CyclicIntervals

/-- A cyclic interval of length `len` starting at `start` in `Fin N`, defined as the image of
`Finset.range len` under `k ↦ start + k (mod N)` when $0 < N$, and `∅` when $N = 0$. -/
@[expose]
def cyclicInterval {N : ℕ} (start : Fin N) (len : ℕ) : Finset (Fin N) :=
  if hN : 0 < N then
    (Finset.range len).image fun k ↦ start + ⟨k % N, Nat.mod_lt k hN⟩
  else ∅

/-- Definitional unfolding of `SimpleGraph.cyclicInterval`. -/
lemma cyclicInterval_def {N : ℕ} (start : Fin N) (len : ℕ) :
    cyclicInterval start len =
      if hN : 0 < N then
        (Finset.range len).image fun k ↦ start + ⟨k % N, Nat.mod_lt k hN⟩
      else ∅ :=
  rfl

private lemma cyclicInterval_eq_image {N : ℕ} (start : Fin N) (len : ℕ) :
    cyclicInterval start len =
      (Finset.range len).image fun k ↦ start + ⟨k % N, Nat.mod_lt k start.pos⟩ := by
  rw [cyclicInterval_def, dite_eq_left start.pos]

/-- Membership characterization for `SimpleGraph.cyclicInterval` when `len ≤ N`. -/
@[simp, grind =]
lemma mem_cyclicInterval {N : ℕ} {start x : Fin N} {len : ℕ} (hlen : len ≤ N) :
    x ∈ cyclicInterval start len ↔ (x - start).val < len := by
  let : NeZero N := start.neZero
  rw [cyclicInterval_eq_image, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finset.mem_range] at hk
    rw [add_sub_cancel_left]
    dsimp only
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hk
  · intro hx
    refine ⟨(x - start).val, Finset.mem_range.mpr hx, ?_⟩
    have hlt : (x - start).val < N := (x - start).isLt
    have hmk : (⟨(x - start).val % N, Nat.mod_lt _ start.pos⟩ : Fin N) = x - start := by
      ext
      exact Nat.mod_eq_of_lt hlt
    rw [hmk, add_sub_cancel]

/-- Cardinality of `SimpleGraph.cyclicInterval` when `len ≤ N`. -/
lemma card_cyclicInterval {N : ℕ} (start : Fin N) {len : ℕ} (hlen : len ≤ N) :
    (cyclicInterval start len).card = len := by
  let : NeZero N := start.neZero
  rw [cyclicInterval_eq_image, Finset.card_image_of_injOn, Finset.card_range]
  intro k₁ hk₁ k₂ hk₂ h
  rw [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
  have h' : (⟨k₁ % N, Nat.mod_lt k₁ start.pos⟩ : Fin N) = ⟨k₂ % N, Nat.mod_lt k₂ start.pos⟩ :=
    add_left_cancel h
  have hv := congrArg Fin.val h'
  dsimp only at hv
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv

/-- A cyclic interval of length `N` covers all of `Fin N`. -/
lemma cyclicInterval_eq_univ {N : ℕ} (start : Fin N) {len : ℕ} (hlen : len = N) :
    cyclicInterval start len = Finset.univ := by
  subst hlen
  exact Finset.eq_univ_iff_forall.mpr fun x ↦ (mem_cyclicInterval le_rfl).mpr (x - start).isLt

/-- Every element of a cyclic interval of length $2 \le \mathrm{len} \le N$ has a
`SimpleGraph.cycleStep`-neighbor inside the same cyclic interval. -/
lemma exists_cycleStep_mem_cyclicInterval {N : ℕ} {start x : Fin N} {len : ℕ}
    (h2 : 2 ≤ len) (hlen : len ≤ N) (hx : x ∈ cyclicInterval start len) :
    ∃ y ∈ cyclicInterval start len, cycleStep' x y := by
  let : NeZero N := start.neZero
  rw [mem_cyclicInterval hlen] at hx
  set k : ℕ := (x - start).val
  have hx_eq : x = start + ⟨k, hx.trans_le hlen⟩ := by
    have hmk : (⟨k, hx.trans_le hlen⟩ : Fin N) = x - start := by ext; rfl
    rw [hmk, add_sub_cancel]
  rcases Nat.lt_or_ge (k + 1) len with hlt | hge
  · have hltN : k + 1 < N := hlt.trans_le hlen
    refine ⟨start + ⟨k + 1, hltN⟩, (mem_cyclicInterval hlen).mpr ?_, ?_⟩
    · rw [add_sub_cancel_left]
      exact hlt
    · have hy_eq : start + ⟨k + 1, hltN⟩ = x + 1 := by
        have hstep : (⟨k, hx.trans_le hlen⟩ : Fin N) + 1 = ⟨k + 1, hltN⟩ := by
          ext
          rw [Fin.val_add, @fin_val_one N _ (by omega)]
          exact Nat.mod_eq_of_lt hltN
        calc start + ⟨k + 1, hltN⟩
            = start + (⟨k, hx.trans_le hlen⟩ + 1) := by rw [hstep]
          _ = (start + ⟨k, hx.trans_le hlen⟩) + 1 := (add_assoc _ _ _).symm
          _ = x + 1 := by rw [← hx_eq]
      rw [hy_eq]
      exact cycleStep_add_one (by omega) x
  · have hk1 : 1 ≤ k := by omega
    have hk_sub_lt : k - 1 < N := lt_of_le_of_lt (Nat.sub_le k 1) (hx.trans_le hlen)
    refine ⟨start + ⟨k - 1, hk_sub_lt⟩, (mem_cyclicInterval hlen).mpr ?_, ?_⟩
    · rw [add_sub_cancel_left]
      dsimp only
      omega
    · have hy_eq : start + ⟨k - 1, hk_sub_lt⟩ = x - 1 := by
        have hstep : (⟨k, hx.trans_le hlen⟩ : Fin N) - 1 = ⟨k - 1, hk_sub_lt⟩ := by
          apply (eq_sub_of_add_eq ?_).symm
          ext
          rw [Fin.val_add, @fin_val_one N _ (by omega)]
          dsimp only
          rw [Nat.sub_add_cancel hk1, Nat.mod_eq_of_lt (hx.trans_le hlen)]
        calc start + ⟨k - 1, hk_sub_lt⟩
            = start + (⟨k, hx.trans_le hlen⟩ - 1) := by rw [hstep]
          _ = (start + ⟨k, hx.trans_le hlen⟩) - 1 := (add_sub_assoc _ _ _).symm
          _ = x - 1 := by rw [← hx_eq]
      rw [hy_eq]
      exact cycleStep_sub_one (by omega) x

/-- An element outside a cyclic interval of length $\mathrm{len} \le N - 3$ is adjacent via
`SimpleGraph.cycleStep` to at most one element of the interval. -/
lemma card_filter_cycleStep_cyclicInterval_le_one {N : ℕ} (start x : Fin N) {len : ℕ}
    (hlen : len ≤ N - 3) (hx : x ∉ cyclicInterval start len) :
    ((cyclicInterval start len).filter (cycleStep' x)).card ≤ 1 := by
  by_cases hlen0 : len = 0
  · subst hlen0
    have hempty : cyclicInterval start 0 = ∅ := by
      rw [cyclicInterval_eq_image, Finset.range_zero, Finset.image_empty]
    simp [hempty]
  · have hN4 : 4 ≤ N := by omega
    have hlenN : len ≤ N := by omega
    let : NeZero N := start.neZero
    rw [mem_cyclicInterval hlenN, not_lt] at hx
    have hsub : (cyclicInterval start len).filter (cycleStep' x) ⊆ {x + 1, x - 1} := by
      intro y hy
      rw [Finset.mem_filter, cycleStep_iff_eq_add_or_sub] at hy
      rcases hy.2.2 with rfl | rfl <;> simp
    have hnotboth : ¬ (x + 1 ∈ cyclicInterval start len ∧ x - 1 ∈ cyclicInterval start len) := by
      rintro ⟨hplus, hminus⟩
      rw [mem_cyclicInterval hlenN] at hplus hminus
      have hplus_val : (x + 1 - start).val = ((x - start).val + 1) % N := by
        rw [add_sub_right_comm, Fin.val_add, @fin_val_one N _ (by omega)]
      have hsub_lt : (x - start).val - 1 < N :=
        lt_of_le_of_lt (Nat.sub_le _ 1) (x - start).isLt
      have hminus_eq : x - 1 - start = ⟨(x - start).val - 1, hsub_lt⟩ := by
        rw [sub_right_comm]
        apply (eq_sub_of_add_eq ?_).symm
        ext
        rw [Fin.val_add, @fin_val_one N _ (by omega)]
        dsimp only
        rw [Nat.sub_add_cancel (by omega : 1 ≤ (x - start).val),
          Nat.mod_eq_of_lt (x - start).isLt]
      have hminus_val : (x - 1 - start).val = (x - start).val - 1 := by
        rw [hminus_eq]
      rw [hminus_val] at hminus
      have hkx : (x - start).val = len := by omega
      rw [hplus_val, hkx, Nat.mod_eq_of_lt (by omega : len + 1 < N)] at hplus
      omega
    rcases em (x + 1 ∈ cyclicInterval start len) with hplus | hplus
    · have hminus : x - 1 ∉ cyclicInterval start len := fun h ↦ hnotboth ⟨hplus, h⟩
      have hsub1 : (cyclicInterval start len).filter (cycleStep' x) ⊆ {x + 1} := by
        intro y hy
        have hy' := hsub hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy' ⊢
        rcases hy' with rfl | rfl
        · rfl
        · exact absurd (Finset.mem_filter.mp hy).1 hminus
      exact (Finset.card_le_card hsub1).trans (Finset.card_singleton _).le
    · have hsub1 : (cyclicInterval start len).filter (cycleStep' x) ⊆ {x - 1} := by
        intro y hy
        have hy' := hsub hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy' ⊢
        rcases hy' with rfl | rfl
        · exact absurd (Finset.mem_filter.mp hy).1 hplus
        · rfl
      exact (Finset.card_le_card hsub1).trans (Finset.card_singleton _).le

end CyclicIntervals

/-! ### 3. Cyclic Rectangles and Complement Connectivity -/

section CyclicRectangles

/-- A cyclic rectangle of dimensions `N₁ × M₁` anchored at `(i₀, j₀)` in `Fin N × Fin M`. -/
@[expose]
def cyclicRect {N M : ℕ} (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ) :
    Finset (Fin N × Fin M) :=
  cyclicInterval i₀ N₁ ×ˢ cyclicInterval j₀ M₁

/-- Definitional unfolding of `SimpleGraph.cyclicRect`. -/
lemma cyclicRect_def {N M : ℕ} (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ) :
    cyclicRect i₀ N₁ j₀ M₁ = cyclicInterval i₀ N₁ ×ˢ cyclicInterval j₀ M₁ :=
  rfl

/-- Membership characterization for `SimpleGraph.cyclicRect` when `N₁ ≤ N` and `M₁ ≤ M`. -/
@[simp, grind =]
lemma mem_cyclicRect {N M : ℕ} {i₀ : Fin N} {N₁ : ℕ} {j₀ : Fin M} {M₁ : ℕ}
    (hN₁ : N₁ ≤ N) (hM₁ : M₁ ≤ M) {u : Fin N × Fin M} :
    u ∈ cyclicRect i₀ N₁ j₀ M₁ ↔ (u.1 - i₀).val < N₁ ∧ (u.2 - j₀).val < M₁ := by
  rw [cyclicRect_def, Finset.mem_product, mem_cyclicInterval hN₁, mem_cyclicInterval hM₁]

/-- Cardinality of `SimpleGraph.cyclicRect` when `N₁ ≤ N` and `M₁ ≤ M`. -/
lemma card_cyclicRect {N M : ℕ} (i₀ : Fin N) {N₁ : ℕ} (hN₁ : N₁ ≤ N)
    (j₀ : Fin M) {M₁ : ℕ} (hM₁ : M₁ ≤ M) :
    (cyclicRect i₀ N₁ j₀ M₁).card = N₁ * M₁ := by
  rw [cyclicRect_def, Finset.card_product, card_cyclicInterval i₀ hN₁, card_cyclicInterval j₀ hM₁]

private lemma card_filter_adj_fst_le_one {N M : ℕ} (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ)
    (hN₁ : N₁ ≤ N - 3) {u : Fin N × Fin M} (hu1 : u.1 ∉ cyclicInterval i₀ N₁) :
    ((toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁).card ≤ 1 := by
  have hinj : ∀ v₁ ∈ (toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁,
      ∀ v₂ ∈ (toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁,
      v₁.1 = v₂.1 → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ hfst
    rw [Finset.mem_inter, mem_neighborFinset, toroidalGridGraph_adj, cyclicRect_def,
      Finset.mem_product] at hv₁ hv₂
    have hv₁_ne : u.1 ≠ v₁.1 := fun h ↦ hu1 (h ▸ hv₁.2.1)
    have hv₂_ne : u.1 ≠ v₂.1 := fun h ↦ hu1 (h ▸ hv₂.2.1)
    rcases hv₁.1 with ⟨_, h12⟩ | ⟨h11, _⟩
    · rcases hv₂.1 with ⟨_, h22⟩ | ⟨h21, _⟩
      · exact Prod.ext hfst (h12.symm.trans h22)
      · exact absurd h21 hv₂_ne
    · exact absurd h11 hv₁_ne
  have hmap : ((toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁).image Prod.fst ⊆
      (cyclicInterval i₀ N₁).filter (cycleStep' u.1) := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨v, hv, rfl⟩
    rw [Finset.mem_inter, mem_neighborFinset, toroidalGridGraph_adj, cyclicRect_def,
      Finset.mem_product] at hv
    rw [Finset.mem_filter]
    refine ⟨hv.2.1, ?_⟩
    rcases hv.1 with ⟨hstep, _⟩ | ⟨heq, _⟩
    · exact hstep
    · exact absurd (heq ▸ hv.2.1) hu1
  calc ((toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁).card
      = (((toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁).image Prod.fst).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((cyclicInterval i₀ N₁).filter (cycleStep' u.1)).card := Finset.card_le_card hmap
    _ ≤ 1 := card_filter_cycleStep_cyclicInterval_le_one i₀ u.1 hN₁ hu1

private lemma card_filter_adj_snd_le_one {N M : ℕ} (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ)
    (hM₁ : M₁ ≤ M - 3) {u : Fin N × Fin M} (hu2 : u.2 ∉ cyclicInterval j₀ M₁) :
    ((toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁).card ≤ 1 := by
  have hinj : ∀ v₁ ∈ (toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁,
      ∀ v₂ ∈ (toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁,
      v₁.2 = v₂.2 → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ hsnd
    rw [Finset.mem_inter, mem_neighborFinset, toroidalGridGraph_adj, cyclicRect_def,
      Finset.mem_product] at hv₁ hv₂
    have hv₁_ne : u.2 ≠ v₁.2 := fun h ↦ hu2 (h ▸ hv₁.2.2)
    have hv₂_ne : u.2 ≠ v₂.2 := fun h ↦ hu2 (h ▸ hv₂.2.2)
    rcases hv₁.1 with ⟨_, h12⟩ | ⟨h11, _⟩
    · exact absurd h12 hv₁_ne
    · rcases hv₂.1 with ⟨_, h22⟩ | ⟨h21, _⟩
      · exact absurd h22 hv₂_ne
      · exact Prod.ext (h11.symm.trans h21) hsnd
  have hmap : ((toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁).image Prod.snd ⊆
      (cyclicInterval j₀ M₁).filter (cycleStep' u.2) := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨v, hv, rfl⟩
    rw [Finset.mem_inter, mem_neighborFinset, toroidalGridGraph_adj, cyclicRect_def,
      Finset.mem_product] at hv
    rw [Finset.mem_filter]
    refine ⟨hv.2.2, ?_⟩
    rcases hv.1 with ⟨_, heq⟩ | ⟨_, hstep⟩
    · exact absurd (heq ▸ hv.2.2) hu2
    · exact hstep
  calc ((toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁).card
      = (((toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁).image Prod.snd).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((cyclicInterval j₀ M₁).filter (cycleStep' u.2)).card := Finset.card_le_card hmap
    _ ≤ 1 := card_filter_cycleStep_cyclicInterval_le_one j₀ u.2 hM₁ hu2

/-- Any vertex outside a cyclic rectangle $R$ of dimensions $N_1 \times M_1$ (with
$N_1 \le N - 3$ or $N_1 = N$, and $M_1 \le M - 3$ or $M_1 = M$) has at most one neighbor inside
$R$. -/
theorem card_neighborFinset_inter_cyclicRect_le_one {N M : ℕ}
    (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ)
    (hN₁ : N₁ ≤ N - 3 ∨ N₁ = N) (hM₁ : M₁ ≤ M - 3 ∨ M₁ = M)
    {u : Fin N × Fin M} (hu : u ∉ cyclicRect i₀ N₁ j₀ M₁) :
    ((toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁).card ≤ 1 := by
  rw [cyclicRect_def, Finset.mem_product, not_and_or] at hu
  rcases hN₁ with hN₁ | hN₁_eq <;> rcases hM₁ with hM₁ | hM₁_eq
  · rcases hu with hu1 | hu2
    · exact card_filter_adj_fst_le_one i₀ N₁ j₀ M₁ hN₁ hu1
    · exact card_filter_adj_snd_le_one i₀ N₁ j₀ M₁ hM₁ hu2
  · have hu2 : u.2 ∈ cyclicInterval j₀ M₁ := by
      rw [cyclicInterval_eq_univ j₀ hM₁_eq]
      exact Finset.mem_univ _
    rcases hu with hu1 | hu2'
    · exact card_filter_adj_fst_le_one i₀ N₁ j₀ M₁ hN₁ hu1
    · exact absurd hu2 hu2'
  · have hu1 : u.1 ∈ cyclicInterval i₀ N₁ := by
      rw [cyclicInterval_eq_univ i₀ hN₁_eq]
      exact Finset.mem_univ _
    rcases hu with hu1' | hu2
    · exact absurd hu1 hu1'
    · exact card_filter_adj_snd_le_one i₀ N₁ j₀ M₁ hM₁ hu2
  · have hu1 : u.1 ∈ cyclicInterval i₀ N₁ := by
      rw [cyclicInterval_eq_univ i₀ hN₁_eq]
      exact Finset.mem_univ _
    have hu2 : u.2 ∈ cyclicInterval j₀ M₁ := by
      rw [cyclicInterval_eq_univ j₀ hM₁_eq]
      exact Finset.mem_univ _
    rcases hu with hu1' | hu2'
    · exact absurd hu1 hu1'
    · exact absurd hu2 hu2'

/-- Any vertex inside a cyclic rectangle $R$ of dimensions $2 \le N_1 \le N$ and
$2 \le M_1 \le M$ has at least two neighbors inside $R$. -/
theorem two_le_card_neighborFinset_inter_cyclicRect {N M : ℕ}
    (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ)
    (hN₁_low : 2 ≤ N₁) (hN₁_high : N₁ ≤ N)
    (hM₁_low : 2 ≤ M₁) (hM₁_high : M₁ ≤ M)
    {u : Fin N × Fin M} (hu : u ∈ cyclicRect i₀ N₁ j₀ M₁) :
    2 ≤ ((toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁).card := by
  rw [cyclicRect_def, Finset.mem_product] at hu
  obtain ⟨x₁, hx₁_mem, hx₁_step⟩ :=
    exists_cycleStep_mem_cyclicInterval hN₁_low hN₁_high hu.1
  obtain ⟨y₁, hy₁_mem, hy₁_step⟩ :=
    exists_cycleStep_mem_cyclicInterval hM₁_low hM₁_high hu.2
  have hv₁ : (x₁, u.2) ∈ (toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁ := by
    rw [Finset.mem_inter, mem_neighborFinset, toroidalGridGraph_adj, cyclicRect_def,
      Finset.mem_product]
    exact ⟨Or.inl ⟨hx₁_step, rfl⟩, hx₁_mem, hu.2⟩
  have hv₂ : (u.1, y₁) ∈ (toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁ := by
    rw [Finset.mem_inter, mem_neighborFinset, toroidalGridGraph_adj, cyclicRect_def,
      Finset.mem_product]
    exact ⟨Or.inr ⟨rfl, hy₁_step⟩, hu.1, hy₁_mem⟩
  have hne : (x₁, u.2) ≠ (u.1, y₁) := by
    intro h
    have hx_eq : x₁ = u.1 := congrArg Prod.fst h
    exact cycleStep_irrefl u.1 (hx_eq ▸ hx₁_step)
  have hsub : {(x₁, u.2), (u.1, y₁)} ⊆
      (toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁ := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  calc 2 = ({(x₁, u.2), (u.1, y₁)} : Finset (Fin N × Fin M)).card :=
        (Finset.card_pair hne).symm
    _ ≤ ((toroidalGridGraph N M).neighborFinset u ∩ cyclicRect i₀ N₁ j₀ M₁).card :=
        Finset.card_le_card hsub

/-- For $N, M \ge 5$, deleting a proper cyclic rectangle $R$ of dimensions $N_1 \times M_1$
(with $2 \le N_1 \le N - 3$ or $N_1 = N$, and $2 \le M_1 \le M - 3$ or $M_1 = M$, and
$(N_1, M_1) \ne (N, M)$) leaves a connected induced subgraph. -/
theorem connected_induce_compl_cyclicRect {N M : ℕ} (hN : 5 ≤ N) (hM : 5 ≤ M)
    (i₀ : Fin N) (N₁ : ℕ) (j₀ : Fin M) (M₁ : ℕ)
    (hN₁ : (2 ≤ N₁ ∧ N₁ ≤ N - 3) ∨ N₁ = N)
    (hM₁ : (2 ≤ M₁ ∧ M₁ ≤ M - 3) ∨ M₁ = M)
    (hNM : (N₁, M₁) ≠ (N, M)) :
    ((toroidalGridGraph N M).induce {u | u ∉ cyclicRect i₀ N₁ j₀ M₁}).Connected := by
  let : NeZero N := ⟨by omega⟩
  let : NeZero M := ⟨by omega⟩
  have hN₁_le : N₁ ≤ N := by omega
  have hM₁_le : M₁ ≤ M := by omega
  let τ := toroidalGridTranslateIso N M (-i₀) (-j₀)
  have hST : ∀ u, u ∈ ({u | u ∉ cyclicRect i₀ N₁ j₀ M₁} : Set (Fin N × Fin M)) ↔
      τ u ∈ ({v | v ∉ cyclicRect (0 : Fin N) N₁ (0 : Fin M) M₁} : Set (Fin N × Fin M)) := by
    intro u
    simp only [Set.mem_ofPred_eq, mem_cyclicRect hN₁_le hM₁_le, τ, toroidalGridTranslateIso_apply,
      sub_zero, ← sub_eq_add_neg]
  refine connected_of_iso (induceIsoOfEquiv τ _ _ hST).symm ?_
  rw [connected_iff_exists_forall_reachable]
  let S : ℕ → ℕ → Set (Fin N × Fin M) :=
    fun n₁ m₁ ↦ {v | v ∉ cyclicRect (0 : Fin N) n₁ (0 : Fin M) m₁}
  have hS_iff : ∀ {n₁ m₁ : ℕ} (_ : n₁ ≤ N) (_ : m₁ ≤ M) (v : Fin N × Fin M),
      v ∈ S n₁ m₁ ↔ n₁ ≤ v.1.val ∨ m₁ ≤ v.2.val := by
    intro n₁ m₁ hn₁ hm₁ v
    simp only [S, Set.mem_ofPred_eq, mem_cyclicRect hn₁ hm₁, sub_zero, not_and_or, not_lt]
  rcases hN₁ with ⟨hN₁_low, hN₁_high⟩ | hN₁_eq
  · rcases hM₁ with ⟨hM₁_low, hM₁_high⟩ | hM₁_eq
    · let b : Fin N × Fin M := (⟨N₁, by omega⟩, ⟨M₁, by omega⟩)
      have hb : b ∈ S N₁ M₁ := (hS_iff hN₁_le hM₁_le b).mpr (Or.inl le_rfl)
      refine ⟨⟨b, hb⟩, fun ⟨u, hu⟩ ↦ ?_⟩
      rcases (hS_iff hN₁_le hM₁_le u).mp hu with hu1 | hu2
      · have h_mid : (u.1, b.2) ∈ S N₁ M₁ := (hS_iff hN₁_le hM₁_le _).mpr (Or.inl hu1)
        have hw1 : ((toroidalGridGraph N M).induce (S N₁ M₁)).Reachable
            ⟨b, hb⟩ ⟨(u.1, b.2), h_mid⟩ := by
          refine reachable_induce_snd_const b.2 fun x hx1 _ ↦
            (hS_iff hN₁_le hM₁_le _).mpr (Or.inl ?_)
          exact le_trans (le_min le_rfl hu1) hx1
        have hw2 : ((toroidalGridGraph N M).induce (S N₁ M₁)).Reachable
            ⟨(u.1, b.2), h_mid⟩ ⟨u, hu⟩ := by
          have h' := reachable_induce_fst_const (S := S N₁ M₁) u.1 (y₁ := b.2) (y₂ := u.2)
            (fun y _ _ ↦ (hS_iff hN₁_le hM₁_le _).mpr (Or.inl hu1))
          simpa [Prod.eta] using h'
        exact hw1.trans hw2
      · have h_mid : (b.1, u.2) ∈ S N₁ M₁ := (hS_iff hN₁_le hM₁_le _).mpr (Or.inr hu2)
        have hw1 : ((toroidalGridGraph N M).induce (S N₁ M₁)).Reachable
            ⟨b, hb⟩ ⟨(b.1, u.2), h_mid⟩ := by
          refine reachable_induce_fst_const b.1 fun y hy1 _ ↦
            (hS_iff hN₁_le hM₁_le _).mpr (Or.inr ?_)
          exact le_trans (le_min le_rfl hu2) hy1
        have hw2 : ((toroidalGridGraph N M).induce (S N₁ M₁)).Reachable
            ⟨(b.1, u.2), h_mid⟩ ⟨u, hu⟩ := by
          have h' := reachable_induce_snd_const (S := S N₁ M₁) u.2 (x₁ := b.1) (x₂ := u.1)
            (fun x _ _ ↦ (hS_iff hN₁_le hM₁_le _).mpr (Or.inr hu2))
          simpa [Prod.eta] using h'
        exact hw1.trans hw2
    · rw [hM₁_eq]
      let b : Fin N × Fin M := (⟨N₁, by omega⟩, 0)
      have hb : b ∈ S N₁ M := (hS_iff hN₁_le le_rfl b).mpr (Or.inl le_rfl)
      refine ⟨⟨b, hb⟩, fun ⟨u, hu⟩ ↦ ?_⟩
      have hu1 : N₁ ≤ u.1.val := by
        rcases (hS_iff hN₁_le le_rfl u).mp hu with h1 | h2
        · exact h1
        · exact absurd h2 (not_le.mpr u.2.isLt)
      have h_mid : (u.1, (0 : Fin M)) ∈ S N₁ M := (hS_iff hN₁_le le_rfl _).mpr (Or.inl hu1)
      have hw1 : ((toroidalGridGraph N M).induce (S N₁ M)).Reachable
          ⟨b, hb⟩ ⟨(u.1, 0), h_mid⟩ := by
        refine reachable_induce_snd_const (0 : Fin M) fun x hx1 _ ↦
          (hS_iff hN₁_le le_rfl _).mpr (Or.inl ?_)
        exact le_trans (le_min le_rfl hu1) hx1
      have hw2 : ((toroidalGridGraph N M).induce (S N₁ M)).Reachable
          ⟨(u.1, 0), h_mid⟩ ⟨u, hu⟩ := by
        have h' := reachable_induce_fst_const (S := S N₁ M) u.1 (y₁ := (0 : Fin M)) (y₂ := u.2)
          (fun y _ _ ↦ (hS_iff hN₁_le le_rfl _).mpr (Or.inl hu1))
        simpa [Prod.eta] using h'
      exact hw1.trans hw2
  · rw [hN₁_eq]
    rcases hM₁ with ⟨hM₁_low, hM₁_high⟩ | hM₁_eq
    · let b : Fin N × Fin M := (0, ⟨M₁, by omega⟩)
      have hb : b ∈ S N M₁ := (hS_iff le_rfl hM₁_le b).mpr (Or.inr le_rfl)
      refine ⟨⟨b, hb⟩, fun ⟨u, hu⟩ ↦ ?_⟩
      have hu2 : M₁ ≤ u.2.val := by
        rcases (hS_iff le_rfl hM₁_le u).mp hu with h1 | h2
        · exact absurd h1 (not_le.mpr u.1.isLt)
        · exact h2
      have h_mid : ((0 : Fin N), u.2) ∈ S N M₁ := (hS_iff le_rfl hM₁_le _).mpr (Or.inr hu2)
      have hw1 : ((toroidalGridGraph N M).induce (S N M₁)).Reachable
          ⟨b, hb⟩ ⟨(0, u.2), h_mid⟩ := by
        refine reachable_induce_fst_const (0 : Fin N) fun y hy1 _ ↦
          (hS_iff le_rfl hM₁_le _).mpr (Or.inr ?_)
        exact le_trans (le_min le_rfl hu2) hy1
      have hw2 : ((toroidalGridGraph N M).induce (S N M₁)).Reachable
          ⟨(0, u.2), h_mid⟩ ⟨u, hu⟩ := by
        have h' := reachable_induce_snd_const (S := S N M₁) u.2 (x₁ := (0 : Fin N)) (x₂ := u.1)
          (fun x _ _ ↦ (hS_iff le_rfl hM₁_le _).mpr (Or.inr hu2))
        simpa [Prod.eta] using h'
      exact hw1.trans hw2
    · exact absurd (Prod.ext hN₁_eq hM₁_eq) hNM

end CyclicRectangles

end SimpleGraph
