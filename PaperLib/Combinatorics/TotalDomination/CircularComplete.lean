module

public import PaperLib.Combinatorics.TotalDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Tactic.FinCases

/-!
# Circular Complete Graphs

Reusable Layer-3 definition and structural API for circular complete graphs $K_{n, d}$
(`SimpleGraph.circularCompleteGraph n d`), whose vertex set is `Fin n` and where two distinct
vertices `u` and `v` are adjacent iff $d \le |u - v| \le n - d$.

## Main declarations

- `SimpleGraph.circularCompleteGraph`, `SimpleGraph.circularCompleteGraph_def`,
  `SimpleGraph.circularCompleteGraph_adj`, `SimpleGraph.circularCompleteGraph_adj_of_pos`,
  `SimpleGraph.circularCompleteGraph_adj_iff_mod`,
  `SimpleGraph.instDecidableRelCircularCompleteGraphAdj`: definition and adjacency API.
- `SimpleGraph.circularCompleteGraphShiftIso`, `SimpleGraph.circularCompleteGraphShiftIso_apply`,
  `SimpleGraph.circularCompleteGraphShiftIso_symm_apply`,
  `SimpleGraph.circularCompleteGraph_isVertexTransitive`: cyclic shift automorphisms and
  vertex-transitivity of $K_{n, d}$.
- `SimpleGraph.circularCompleteGraph_one_eq_top`: $K_{n, 1} = K_n$.
- `SimpleGraph.circularCompleteGraph_two_eq_compl_cycleGraph`: $K_{n, 2} = C_n^c$.
- `SimpleGraph.hasNoIsolatedVertices_circularCompleteGraph`: $K_{n, d}$ has no isolated vertices
  whenever $d \ge 1$ and $n \ge 2d$.
- `SimpleGraph.circularCompleteGraph_nine_three_adj_witness`,
  `SimpleGraph.not_circularCompleteGraph_nine_three_adj_witness`,
  `SimpleGraph.hasNoIsolatedVertices_circularCompleteGraph_six_two`: concrete positive and
  negative witnesses.

## References

* Maryam Atapour, Nasrin Soltankhah, *On total dominating sets in graphs*, arXiv:0810.4667
  (2008) (source licensed under CC-PDDC).
-/

@[expose] public section

namespace SimpleGraph

section CircularCompleteGraph

/-- The **circular complete graph** $K_{n, d}$ on vertex set `Fin n`: two distinct vertices `u` and
`v` are adjacent iff $d \le |u - v| \le n - d$. -/
def circularCompleteGraph (n d : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧ d ≤ max u.val v.val - min u.val v.val ∧ max u.val v.val - min u.val v.val ≤ n - d
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦
    ⟨hne.symm, by simpa only [max_comm, min_comm] using h1,
      by simpa only [max_comm, min_comm] using h2⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma circularCompleteGraph_def (n d : ℕ) :
    circularCompleteGraph n d =
      { Adj := fun u v ↦ u ≠ v ∧ d ≤ max u.val v.val - min u.val v.val ∧
          max u.val v.val - min u.val v.val ≤ n - d
        symm := ⟨fun _ _ ⟨hne, h1, h2⟩ ↦
          ⟨hne.symm, by simpa only [max_comm, min_comm] using h1,
            by simpa only [max_comm, min_comm] using h2⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

/-- Decidable adjacency instance for `circularCompleteGraph n d`. -/
instance instDecidableRelCircularCompleteGraphAdj (n d : ℕ) :
    DecidableRel (circularCompleteGraph n d).Adj :=
  fun u v ↦ inferInstanceAs <| Decidable
    (u ≠ v ∧ d ≤ max u.val v.val - min u.val v.val ∧ max u.val v.val - min u.val v.val ≤ n - d)

@[simp, grind =]
lemma circularCompleteGraph_adj {n d : ℕ} {u v : Fin n} :
    (circularCompleteGraph n d).Adj u v ↔
      u ≠ v ∧ d ≤ max u.val v.val - min u.val v.val ∧ max u.val v.val - min u.val v.val ≤ n - d :=
  Iff.rfl

/-- For positive $d \ge 1$, the distinctness condition `u ≠ v` is automatic from
`d ≤ max u.val v.val - min u.val v.val`. -/
lemma circularCompleteGraph_adj_of_pos {n d : ℕ} (hd : 1 ≤ d) {u v : Fin n} :
    (circularCompleteGraph n d).Adj u v ↔
      d ≤ max u.val v.val - min u.val v.val ∧ max u.val v.val - min u.val v.val ≤ n - d := by
  rw [circularCompleteGraph_adj]
  refine ⟨fun h ↦ h.2, fun ⟨h1, h2⟩ ↦ ⟨fun heq ↦ ?_, h1, h2⟩⟩
  subst heq
  simp only [max_self, min_self, Nat.sub_self] at h1
  omega

/-- Modular difference characterization of adjacency in `circularCompleteGraph n d` for `1 ≤ d`:
`u` and `v` are adjacent iff `(v.val + n - u.val) % n` lies in `[d, n - d]`. -/
theorem circularCompleteGraph_adj_iff_mod {n d : ℕ} (hd : 1 ≤ d) {u v : Fin n} :
    (circularCompleteGraph n d).Adj u v ↔
      d ≤ (v.val + n - u.val) % n ∧ (v.val + n - u.val) % n ≤ n - d := by
  have hu := u.isLt
  have hv := v.isLt
  have hmod :
      (v.val + n - u.val) % n = if u.val ≤ v.val then v.val - u.val else n - (u.val - v.val) := by
    split_ifs with h
    · have h1 : v.val + n - u.val = (v.val - u.val) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have h1 : v.val + n - u.val = n - (u.val - v.val) := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
  rw [circularCompleteGraph_adj_of_pos hd, hmod]
  split_ifs with h <;> omega

private lemma mod_add_cancel {n x y r : ℕ} (hx : x < n) (hy : y < n) (hr : r < n)
    (h : (x + r) % n = (y + r) % n) : x = y := by
  have hmod : ∀ z : ℕ, z < n → (z + r) % n = if z + r < n then z + r else z + r - n := by
    intro z hz
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have hsub : z + r = (z + r - n) + n := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hmod x hx, hmod y hy] at h
  split_ifs at h <;> omega

private lemma mod_sub_add_mod {n k a b : ℕ} (ha : a < n) :
    ((b + k) % n + n - (a + k) % n) % n = (b + n - a) % n := by
  have hn : 0 < n := Nat.zero_lt_of_lt ha
  have hr : (a + k) % n < n := Nat.mod_lt _ hn
  refine mod_add_cancel (Nat.mod_lt _ hn) (Nat.mod_lt _ hn) hr ?_
  have h1 : (((b + k) % n + n - (a + k) % n) % n + (a + k) % n) % n = (b + k) % n := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_mod]
  have h2 : ((b + n - a) % n + (a + k) % n) % n = (b + k) % n := by
    rw [Nat.mod_add_mod, Nat.add_mod_mod]
    have heq : b + n - a + (a + k) = b + k + n := by omega
    rw [heq, Nat.add_mod_right]
  rw [h1, h2]

private lemma circularCompleteGraph_adj_zero_iff {n : ℕ} {u v : Fin n} :
    (circularCompleteGraph n 0).Adj u v ↔ u ≠ v := by
  simp only [circularCompleteGraph_adj, Nat.zero_le, Nat.sub_zero, true_and, and_iff_left_iff_imp]
  intro _
  have hu := u.isLt
  have hv := v.isLt
  omega

/-- Cyclic shift by `k` as a graph automorphism of `circularCompleteGraph n d`. -/
def circularCompleteGraphShiftIso (n d k : ℕ) :
    circularCompleteGraph n d ≃g circularCompleteGraph n d where
  toFun v := ⟨(v.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)⟩
  invFun v := ⟨(v.val + (n - k % n)) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt v.isLt)⟩
  left_inv v := by
    ext
    have hv := v.isLt
    have hn : 0 < n := Nat.zero_lt_of_lt hv
    have hk : k % n < n := Nat.mod_lt k hn
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod, ← Nat.mod_add_mod k,
      Nat.add_sub_of_le hk.le, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hv]
  right_inv v := by
    ext
    have hv := v.isLt
    have hn : 0 < n := Nat.zero_lt_of_lt hv
    have hk : k % n < n := Nat.mod_lt k hn
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_assoc, ← Nat.add_mod_mod, ← Nat.add_mod_mod (_ - _),
      Nat.sub_add_cancel hk.le, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hv]
  map_rel_iff' {u v} := by
    dsimp only [Equiv.coe_fn_mk]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [circularCompleteGraph_adj_zero_iff, circularCompleteGraph_adj_zero_iff,
        ne_eq, ne_eq, Fin.ext_iff, Fin.ext_iff]
      have hn : 0 < n := Nat.zero_lt_of_lt u.isLt
      exact not_congr
        ⟨fun h ↦ mod_add_cancel u.isLt v.isLt (Nat.mod_lt k hn)
          (by simpa [Nat.add_mod_mod] using h),
         fun h ↦ by simp [h]⟩
    · simp only [circularCompleteGraph_adj_iff_mod hd]
      rw [mod_sub_add_mod u.isLt]

@[simp]
lemma circularCompleteGraphShiftIso_apply (n d k : ℕ) (v : Fin n) :
    (circularCompleteGraphShiftIso n d k v).val = (v.val + k) % n := rfl

@[simp]
lemma circularCompleteGraphShiftIso_symm_apply (n d k : ℕ) (v : Fin n) :
    ((circularCompleteGraphShiftIso n d k).symm v).val = (v.val + (n - k % n)) % n := rfl

/-- `circularCompleteGraph n d` is vertex-transitive: any vertex can be shifted to any other. -/
theorem circularCompleteGraph_isVertexTransitive (n d : ℕ) :
    ∀ u v : Fin n, ∃ e : circularCompleteGraph n d ≃g circularCompleteGraph n d, e u = v := by
  intro u v
  refine ⟨circularCompleteGraphShiftIso n d (v.val + n - u.val), Fin.ext ?_⟩
  simp only [circularCompleteGraphShiftIso_apply]
  have h1 : u.val + (v.val + n - u.val) = v.val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]

/-- $K_{n, 1}$ is the complete graph $K_n$ on `Fin n`. -/
theorem circularCompleteGraph_one_eq_top (n : ℕ) : circularCompleteGraph n 1 = ⊤ := by
  ext u v
  simp only [circularCompleteGraph_adj, top_adj, ne_eq, Fin.ext_iff]
  have hu := u.isLt
  have hv := v.isLt
  omega

/-- $K_{n, 2}$ is the complement of the cycle graph $C_n$ on `Fin n`. -/
theorem circularCompleteGraph_two_eq_compl_cycleGraph (n : ℕ) :
    circularCompleteGraph n 2 = (cycleGraph n)ᶜ := by
  ext u v
  simp only [circularCompleteGraph_adj, compl_adj, cycleGraph_adj', ne_eq, not_or]
  have hu := u.isLt
  have hv := v.isLt
  refine and_congr_right fun hne ↦ ?_
  have huv_lt : u.val < v.val ∨ v.val < u.val := lt_or_gt_of_ne (Fin.val_ne_of_ne hne)
  rcases huv_lt with huv | hvu
  · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr huv),
      Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr huv.le)]
    omega
  · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hvu),
      Fin.coe_sub_iff_le.mpr (Fin.le_def.mpr hvu.le)]
    omega

/-- For $d \ge 1$ and $n \ge 2d$, the circular complete graph $K_{n, d}$ has no isolated
vertices. -/
theorem hasNoIsolatedVertices_circularCompleteGraph {n d : ℕ} (hd : 1 ≤ d) (hn : 2 * d ≤ n) :
    (circularCompleteGraph n d).HasNoIsolatedVertices := by
  intro v
  by_cases hlt : v.val + d < n
  · refine ⟨⟨v.val + d, hlt⟩, ?_⟩
    rw [circularCompleteGraph_adj_of_pos hd]
    dsimp only
    omega
  · refine ⟨⟨v.val - d, by omega⟩, ?_⟩
    rw [circularCompleteGraph_adj_of_pos hd]
    dsimp only
    omega

/-- Positive witness: `0` and `3` are adjacent in $K_{9, 3}$. -/
theorem circularCompleteGraph_nine_three_adj_witness :
    (circularCompleteGraph 9 3).Adj 0 3 := by
  rw [circularCompleteGraph_adj]; decide

/-- Negative witness: `0` and `2` are not adjacent in $K_{9, 3}$. -/
theorem not_circularCompleteGraph_nine_three_adj_witness :
    ¬ (circularCompleteGraph 9 3).Adj 0 2 := by
  rw [circularCompleteGraph_adj]; decide

/-- Positive witness: $K_{6, 2}$ has no isolated vertices. -/
theorem hasNoIsolatedVertices_circularCompleteGraph_six_two :
    (circularCompleteGraph 6 2).HasNoIsolatedVertices :=
  hasNoIsolatedVertices_circularCompleteGraph (by decide) (by decide)

end CircularCompleteGraph

end SimpleGraph
