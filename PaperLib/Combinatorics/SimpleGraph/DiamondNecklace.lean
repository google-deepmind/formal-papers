module

public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Diamond-Necklaces

Defines the family of diamond-necklaces `SimpleGraph.diamondNecklace k` ($N_k$) on
`Fin k × Fin 4`—obtained from `k` disjoint diamonds on `{0, 1, 2, 3}` (missing edge `(0, 1)`)
joined cyclically by matching edges between `(i, 0)` and `((i + 1) mod k, 1)`—together with the
canonical diamond subsets `SimpleGraph.diamondNecklaceUnit k i`, and proves that for every
`k ≥ 2`, `diamondNecklace k` is connected, `3`-regular, claw-free, and not isomorphic to
`completeGraph (Fin 4)` ($K_4$).

## Main declarations

- **Construction & API**: `SimpleGraph.diamondNecklace`, `SimpleGraph.diamondNecklace_def`,
  `SimpleGraph.diamondNecklace_adj`, `SimpleGraph.instDecidableRelDiamondNecklaceAdj`,
  `SimpleGraph.diamondNecklaceUnit`, `SimpleGraph.diamondNecklaceUnit_def`,
  `SimpleGraph.mem_diamondNecklaceUnit_iff`.
- **Structural properties (`k ≥ 2`)**: `SimpleGraph.connected_diamondNecklace`,
  `SimpleGraph.isRegularOfDegree_diamondNecklace`, `SimpleGraph.isClawFree_diamondNecklace`,
  `SimpleGraph.isEmpty_iso_completeGraph_fin_four_diamondNecklace`.

## References

* Boštjan Brešar, Jaka Hedžet, Michael A. Henning, *Spreading in claw-free cubic graphs*,
  arXiv:2411.14889 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

private lemma isClawFree_of_forall_ncard_neighborSet_le_three_of_triangle
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hdeg : ∀ v : V, (G.neighborSet v).ncard ≤ 3)
    (htri : ∀ v : V, ∃ a b : V, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) :
    G.IsClawFree := by
  rw [isClawFree_iff G]
  intro v t htsub htind
  obtain ⟨hind, htcard⟩ := (isNIndepSet_iff G 3 t).mp htind
  have hNeq : (t : Set V) = G.neighborSet v :=
    Set.eq_of_subset_of_ncard_le htsub
      (by rw [Set.ncard_coe_finset, htcard]; exact hdeg v) (Set.toFinite _)
  obtain ⟨a, b, hva, hvb, hab⟩ := htri v
  have ha : a ∈ t := by rw [← Finset.mem_coe, hNeq]; exact hva
  have hb : b ∈ t := by rw [← Finset.mem_coe, hNeq]; exact hvb
  exact hind ha hb hab.ne hab

/-- The diamond-necklace `N_k` on `Fin k × Fin 4`: `k` disjoint diamonds `{0, 1, 2, 3}` with
missing edge `(0, 1)` inside each copy `i : Fin k`, joined cyclically by edges between `(i, 0)`
and `((i + 1) mod k, 1)`. -/
def diamondNecklace (k : ℕ) : SimpleGraph (Fin k × Fin 4) where
  Adj u v :=
    (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬ ((u.2 = 0 ∧ v.2 = 1) ∨ (u.2 = 1 ∧ v.2 = 0))) ∨
    (u.1 ≠ v.1 ∧ ((u.2 = 0 ∧ v.2 = 1 ∧ v.1.val = (u.1.val + 1) % k) ∨
      (v.2 = 0 ∧ u.2 = 1 ∧ u.1.val = (v.1.val + 1) % k)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1.symm, h2.symm, by tauto⟩
    · exact Or.inr ⟨h1.symm, h2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, h2, _⟩ ↦ h2 rfl) (fun ⟨h1, _⟩ ↦ h1 rfl)⟩

/-- Definitional expansion of `(diamondNecklace k).Adj`. -/
theorem diamondNecklace_def (k : ℕ) :
    (diamondNecklace k).Adj = fun u v ↦
      (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬ ((u.2 = 0 ∧ v.2 = 1) ∨ (u.2 = 1 ∧ v.2 = 0))) ∨
      (u.1 ≠ v.1 ∧ ((u.2 = 0 ∧ v.2 = 1 ∧ v.1.val = (u.1.val + 1) % k) ∨
        (v.2 = 0 ∧ u.2 = 1 ∧ u.1.val = (v.1.val + 1) % k))) := by rfl

/-- Adjacency characterization in `diamondNecklace k`. -/
@[simp, grind =]
theorem diamondNecklace_adj {k : ℕ} {u v : Fin k × Fin 4} :
    (diamondNecklace k).Adj u v ↔
      (u.1 = v.1 ∧ u.2 ≠ v.2 ∧ ¬ ((u.2 = 0 ∧ v.2 = 1) ∨ (u.2 = 1 ∧ v.2 = 0))) ∨
      (u.1 ≠ v.1 ∧ ((u.2 = 0 ∧ v.2 = 1 ∧ v.1.val = (u.1.val + 1) % k) ∨
        (v.2 = 0 ∧ u.2 = 1 ∧ u.1.val = (v.1.val + 1) % k))) := by rfl

/-- Decidable adjacency instance for `diamondNecklace k`. -/
instance instDecidableRelDiamondNecklaceAdj (k : ℕ) :
    DecidableRel (diamondNecklace k).Adj := fun _ _ ↦
  decidable_of_iff' _ diamondNecklace_adj

/-- The `i`-th diamond unit inside `diamondNecklace k`, consisting of the four vertices whose
first coordinate equals `i`. -/
def diamondNecklaceUnit (k : ℕ) (i : Fin k) : Set (Fin k × Fin 4) :=
  {u | u.1 = i}

/-- Definitional expansion of `diamondNecklaceUnit`. -/
theorem diamondNecklaceUnit_def (k : ℕ) (i : Fin k) :
    diamondNecklaceUnit k i = {u | u.1 = i} := by rfl

/-- Membership characterization for `diamondNecklaceUnit`. -/
@[simp, grind =]
theorem mem_diamondNecklaceUnit_iff {k : ℕ} {i : Fin k} {u : Fin k × Fin 4} :
    u ∈ diamondNecklaceUnit k i ↔ u.1 = i := by rfl

private lemma fin_add_one_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : i + ⟨1, by omega⟩ ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [Fin.val_add] at hv
  rcases lt_or_ge (i.val + 1) k with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show i.val + 1 = k by omega, Nat.mod_self] at hv; omega

private lemma fin_add_one_val_eq_iff {k : ℕ} (_hk : 2 ≤ k) (i j : Fin k) :
    j.val = (i.val + 1) % k ↔ j = i + ⟨1, by omega⟩ := by
  rw [Fin.ext_iff, Fin.val_add]

private lemma fin_sub_one_val_eq_iff {k : ℕ} (hk : 2 ≤ k) (i j : Fin k) :
    i.val = (j.val + 1) % k ↔ j = i - ⟨1, by omega⟩ := by
  have : NeZero k := ⟨by omega⟩
  rw [fin_add_one_val_eq_iff hk j i]
  exact ⟨fun h ↦ by subst h; simp, fun h ↦ by subst h; simp⟩

private lemma fin_sub_one_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : i - ⟨1, by omega⟩ ≠ i := by
  have : NeZero k := ⟨by omega⟩
  intro h
  have h1 := sub_add_cancel i ⟨1, by omega⟩
  rw [h] at h1
  exact fin_add_one_ne hk i h1

private lemma pair_snd_ne {α : Type*} {a : α} {x y : Fin 4} (h : x ≠ y) :
    ((a, x) : α × Fin 4) ≠ (a, y) :=
  mt (congrArg Prod.snd) h

private lemma diamondNecklace_adj_same {k : ℕ} {i : Fin k} {s t : Fin 4} :
    (diamondNecklace k).Adj (i, s) (i, t) ↔
      s ≠ t ∧ ¬ ((s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0)) := by
  simp [diamondNecklace_adj]

private lemma diamondNecklace_adj_diff {k : ℕ} (hk : 2 ≤ k) {i j : Fin k} (hij : i ≠ j)
    {s t : Fin 4} :
    (diamondNecklace k).Adj (i, s) (j, t) ↔
      (s = 0 ∧ t = 1 ∧ j = i + ⟨1, by omega⟩) ∨
      (t = 0 ∧ s = 1 ∧ i = j + ⟨1, by omega⟩) := by
  simp [diamondNecklace_adj, hij, fin_add_one_val_eq_iff hk]

private lemma neighborSet_diamondNecklace {k : ℕ} (hk : 2 ≤ k) (u : Fin k × Fin 4) :
    (diamondNecklace k).neighborSet u = match u.2 with
      | 0 => {(u.1, 2), (u.1, 3), (u.1 + ⟨1, by omega⟩, 1)}
      | 1 => {(u.1, 2), (u.1, 3), (u.1 - ⟨1, by omega⟩, 0)}
      | 2 => {(u.1, 0), (u.1, 1), (u.1, 3)}
      | 3 => {(u.1, 0), (u.1, 1), (u.1, 2)} := by
  rcases u with ⟨i, t⟩
  have hne1 : i + ⟨1, by omega⟩ ≠ i := fin_add_one_ne hk i
  have hne2 : i - ⟨1, by omega⟩ ≠ i := fin_sub_one_ne hk i
  fin_cases t <;> ext ⟨j, s⟩ <;> simp only [mem_neighborSet, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  · by_cases hij : i = j
    · subst hij; rw [diamondNecklace_adj_same]; fin_cases s <;> simp [hne1.symm]
    · rw [diamondNecklace_adj_diff hk hij]; fin_cases s <;> simp [Ne.symm hij]
  · by_cases hij : i = j
    · subst hij; rw [diamondNecklace_adj_same]; fin_cases s <;> simp [hne2.symm]
    · rw [diamondNecklace_adj_diff hk hij, ← fin_add_one_val_eq_iff hk j i,
        fin_sub_one_val_eq_iff hk i j]
      fin_cases s <;> simp [Ne.symm hij]
  all_goals
    by_cases hij : i = j
    · subst hij; rw [diamondNecklace_adj_same]; fin_cases s <;> simp
    · rw [diamondNecklace_adj_diff hk hij]; fin_cases s <;> simp [Ne.symm hij]

/-- For every `k ≥ 2`, the diamond-necklace `diamondNecklace k` is connected. -/
theorem connected_diamondNecklace {k : ℕ} (hk : 2 ≤ k) : (diamondNecklace k).Connected where
  nonempty := ⟨(⟨0, by omega⟩, 0)⟩
  preconnected := by
    have hstep : ∀ i : Fin k,
        (diamondNecklace k).Reachable (i, 2) (i + ⟨1, by omega⟩, 2) := fun i ↦
      (diamondNecklace_adj_same.mpr (by decide)).reachable.trans
        (((diamondNecklace_adj_diff hk (fin_add_one_ne hk i).symm).mpr
          (Or.inl ⟨rfl, rfl, rfl⟩)).reachable.trans
          (diamondNecklace_adj_same.mpr (by decide)).reachable)
    have hfrom0 : ∀ n : ℕ, (diamondNecklace k).Reachable
        (⟨0, by omega⟩, 2) (⟨n % k, Nat.mod_lt _ (by omega)⟩, 2) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hsucc : (⟨(n + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
            ⟨n % k, Nat.mod_lt _ (by omega)⟩ + ⟨1, by omega⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (show 1 < k by omega), Nat.add_mod]
        exact hsucc ▸ ih.trans (hstep _)
    have hto2 : ∀ u : Fin k × Fin 4, (diamondNecklace k).Reachable u (u.1, 2) := by
      rintro ⟨i, t⟩
      fin_cases t <;> first
        | exact Reachable.rfl | exact (diamondNecklace_adj_same.mpr (by decide)).reachable
    have h0to : ∀ u : Fin k × Fin 4, (diamondNecklace k).Reachable (⟨0, by omega⟩, 2) u :=
      fun u ↦ ((Fin.ext (Nat.mod_eq_of_lt u.1.isLt) :
        (⟨u.1.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = u.1) ▸ hfrom0 u.1.val).trans
        (hto2 u).symm
    exact fun u v ↦ (h0to u).symm.trans (h0to v)

/-- For every `k ≥ 2`, the diamond-necklace `diamondNecklace k` is `3`-regular. -/
theorem isRegularOfDegree_diamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    (diamondNecklace k).IsRegularOfDegree 3 := fun ⟨i, t⟩ ↦ by
  rw [← (diamondNecklace k).ncard_neighborSet (i, t), neighborSet_diamondNecklace hk (i, t)]
  have hne1 : i + ⟨1, by omega⟩ ≠ i := fin_add_one_ne hk i
  have hne2 : i - ⟨1, by omega⟩ ≠ i := fin_sub_one_ne hk i
  fin_cases t
  · rw [Set.ncard_insert_of_notMem
      (by simp [pair_snd_ne (by decide : (2 : Fin 4) ≠ 3), hne1.symm]),
      Set.ncard_pair (mt (congrArg Prod.fst) hne1.symm)]
  · rw [Set.ncard_insert_of_notMem
      (by simp [pair_snd_ne (by decide : (2 : Fin 4) ≠ 3), hne2.symm]),
      Set.ncard_pair (mt (congrArg Prod.fst) hne2.symm)]
  · rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]
  · rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]

/-- For every `k ≥ 2`, the diamond-necklace `diamondNecklace k` is claw-free. -/
theorem isClawFree_diamondNecklace {k : ℕ} (hk : 2 ≤ k) : (diamondNecklace k).IsClawFree := by
  refine isClawFree_of_forall_ncard_neighborSet_le_three_of_triangle
    (fun v ↦ by
      rw [(diamondNecklace k).ncard_neighborSet v, isRegularOfDegree_diamondNecklace hk v]) ?_
  rintro ⟨i, t⟩
  fin_cases t <;> first
    | exact ⟨(i, 2), (i, 3), diamondNecklace_adj_same.mpr (by decide),
        diamondNecklace_adj_same.mpr (by decide), diamondNecklace_adj_same.mpr (by decide)⟩
    | exact ⟨(i, 0), (i, 3), diamondNecklace_adj_same.mpr (by decide),
        diamondNecklace_adj_same.mpr (by decide), diamondNecklace_adj_same.mpr (by decide)⟩
    | exact ⟨(i, 0), (i, 2), diamondNecklace_adj_same.mpr (by decide),
        diamondNecklace_adj_same.mpr (by decide), diamondNecklace_adj_same.mpr (by decide)⟩

/-- For every `k ≥ 2`, `diamondNecklace k` has `4k ≥ 8` vertices and hence is not isomorphic to
`completeGraph (Fin 4)` ($K_4$). -/
theorem isEmpty_iso_completeGraph_fin_four_diamondNecklace {k : ℕ} (hk : 2 ≤ k) :
    IsEmpty (diamondNecklace k ≃g completeGraph (Fin 4)) := ⟨fun e ↦ by
  have h := Fintype.card_congr e.toEquiv
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  omega⟩

end SimpleGraph

end
