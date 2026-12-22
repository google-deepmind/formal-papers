module

public import PaperLib.Combinatorics.SimpleGraph.ConnectedVertexSet.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Ear.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Ear.Open
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle Graph Connected Sets and Two-Vertex-Connected Extremal Lower Bounds

Exact enumeration of unrooted and rooted connected vertex sets of cycle graphs `cycleGraph n` and
the cut-vertex-free extremal lower bound for finite `2`-vertex-connected simple graphs
(Dossou-Olory 2019): every `2`-vertex-connected finite simple graph `G` on `n` vertices satisfies
`n ^ 2 - n + 1 ≤ G.connectedSetCount`, with equality if and only if `G` is isomorphic to
`cycleGraph n`.

## Main declarations

- **Cycle graph connected sets (`cycleGraph n`)**: `PaperLib.SimpleGraph.cycleArcFinset`,
  `PaperLib.SimpleGraph.cycleArcFinset_def`, `PaperLib.SimpleGraph.mem_cycleArcFinset`,
  `PaperLib.SimpleGraph.mem_cycleArcFinset_iff_val_sub_lt`,
  `PaperLib.SimpleGraph.mem_connectedSets_cycleGraph_iff`,
  `PaperLib.SimpleGraph.mem_rootedConnectedSets_cycleGraph_iff`,
  `PaperLib.SimpleGraph.connectedSetCount_cycleGraph`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_cycleGraph`,
  `PaperLib.SimpleGraph.isVertexConnected_two_cycleGraph`,
  `PaperLib.SimpleGraph.Walk.IsCycle.cycleGraphIsoToSubgraph`.
- **Two-vertex-connected extremal lower bound and equality characterization**:
  `PaperLib.SimpleGraph.card_add_one_le_rootedConnectedSetCount_of_isVertexConnected_two`,
  `PaperLib.SimpleGraph.lt_connectedSetCount_adjoin_of_isOpen_ear`,
  `PaperLib.SimpleGraph.connectedSetCount_ge_cycleGraph_of_isVertexConnected_two`,
  `PaperLib.SimpleGraph.connectedSetCount_eq_cycleGraph_iff_of_isVertexConnected_two`.
- **Concrete witnesses**: `PaperLib.SimpleGraph.connectedSetCount_cycleGraph_four`,
  `PaperLib.SimpleGraph.rootedConnectedSetCount_cycleGraph_four`,
  `PaperLib.SimpleGraph.isVertexConnected_two_cycleGraph_fin_four`,
  `PaperLib.SimpleGraph.connectedSetCount_top_fin_four`,
  `PaperLib.SimpleGraph.isVertexConnected_two_top_fin_four`,
  `PaperLib.SimpleGraph.connectedSetCount_cycleGraph_four_lt_top_fin_four`.

## References

- R. Diestel, *Graph Theory*, GTM 173, Springer (2025), doi:10.1007/978-3-662-70107-2.
- W. T. Tutte, *Connectivity in Graphs*, Univ. Toronto Press (1966), doi:10.3138/9781487584863.
- R. E. Jamison, *J. Combin. Theory Ser. B* (1983), doi:10.1016/0095-8956(83)90049-7.
- L. A. Székely, H. Wang, *Adv. Appl. Math.* (2004), doi:10.1016/j.aam.2004.07.002.
- W. Yan, Y.-N. Yeh, *Theor. Comput. Sci.* (2006), doi:10.1016/j.tcs.2006.09.002.
* Audace A. V. Dossou-Olory, *Bicyclic graphs with the smallest and largest numbers of connected
  sets*, arXiv:2603.26812 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Connected Vertex Sets of Cycle Graphs -/

section CycleGraphConnectedSets

/-- The cyclic arc of `len` consecutive vertices `{a, a + 1, ..., a + len - 1}` in `Fin n`. -/
@[expose] def cycleArcFinset (n : ℕ) (a : Fin n) (len : ℕ) : Finset (Fin n) :=
  (Finset.range len).image fun k : ℕ ↦ a + ⟨k % n, Nat.mod_lt k a.pos⟩

/-- Definitional unfolding lemma for `PaperLib.SimpleGraph.cycleArcFinset`. -/
theorem cycleArcFinset_def (n : ℕ) (a : Fin n) (len : ℕ) :
    cycleArcFinset n a len =
      (Finset.range len).image fun k : ℕ ↦ a + ⟨k % n, Nat.mod_lt k a.pos⟩ := rfl

@[simp, grind =]
theorem mem_cycleArcFinset {n : ℕ} {a x : Fin n} {len : ℕ} :
    x ∈ cycleArcFinset n a len ↔ ∃ k < len, a + ⟨k % n, Nat.mod_lt k a.pos⟩ = x := by
  simp [cycleArcFinset_def]

/-- For `len ≤ n`, membership in `cycleArcFinset n a len` is equivalent to `(x - a).val < len`. -/
theorem mem_cycleArcFinset_iff_val_sub_lt {n : ℕ} {a x : Fin n} {len : ℕ} (hlen : len ≤ n) :
    x ∈ cycleArcFinset n a len ↔ (x - a).val < len := by
  have : NeZero n := a.neZero
  rw [mem_cycleArcFinset]
  refine ⟨fun ⟨k, hk, hkx⟩ ↦ ?_, fun hlt ↦ ⟨(x - a).val, hlt, ?_⟩⟩
  · have hk_lt : k < n := lt_of_lt_of_le hk hlen
    have hfin : (⟨k % n, Nat.mod_lt k a.pos⟩ : Fin n) = x - a := by
      rw [← hkx]
      abel
    have hval := congrArg Fin.val hfin
    change k % n = (x - a).val at hval
    rw [← hval, Nat.mod_eq_of_lt hk_lt]
    exact hk
  · have hmod : (x - a).val % n = (x - a).val := Nat.mod_eq_of_lt (x - a).isLt
    have hfin : (⟨(x - a).val % n, Nat.mod_lt (x - a).val a.pos⟩ : Fin n) = x - a :=
      Fin.ext hmod
    rw [hfin]
    abel

/-- A cyclic arc of length `0` is empty. -/
@[simp]
theorem cycleArcFinset_zero (n : ℕ) (a : Fin n) : cycleArcFinset n a 0 = ∅ := by
  ext x
  simp

/-- A cyclic arc of length `1` is the singleton `{a}`. -/
@[simp]
theorem cycleArcFinset_one (n : ℕ) (a : Fin n) : cycleArcFinset n a 1 = {a} := by
  have : NeZero n := a.neZero
  ext x
  simp only [mem_cycleArcFinset, Finset.mem_singleton]
  refine ⟨fun ⟨k, hk, hkx⟩ ↦ ?_, fun h ↦ ⟨0, Nat.zero_lt_one, ?_⟩⟩
  · have hk0 : k = 0 := by omega
    subst hk0
    have h0 : (⟨0 % n, Nat.mod_lt 0 a.pos⟩ : Fin n) = 0 := Fin.ext (by simp)
    rw [h0, add_zero] at hkx
    exact hkx.symm
  · rcases h with rfl
    have h0 : (⟨0 % n, Nat.mod_lt 0 x.pos⟩ : Fin n) = 0 := Fin.ext (by simp)
    rw [h0, add_zero]

/-- Extending a cyclic arc by one vertex inserts `a + len`. -/
theorem cycleArcFinset_succ (n : ℕ) (a : Fin n) (len : ℕ) :
    cycleArcFinset n a (len + 1) =
      insert (a + ⟨len % n, Nat.mod_lt len a.pos⟩) (cycleArcFinset n a len) := by
  ext x
  simp only [mem_cycleArcFinset, Finset.mem_insert]
  refine ⟨fun ⟨k, hk, hkx⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact Or.inr ⟨k, hlt, hkx⟩
    · exact Or.inl hkx.symm
  · rcases h with rfl | ⟨k, hk, hkx⟩
    · exact ⟨len, Nat.lt_succ_self len, rfl⟩
    · exact ⟨k, Nat.lt_succ_of_lt hk, hkx⟩

/-- A cyclic arc of length `len ≤ n` has cardinality `len`. -/
@[simp]
theorem card_cycleArcFinset {n : ℕ} (a : Fin n) {len : ℕ} (hlen : len ≤ n) :
    (cycleArcFinset n a len).card = len := by
  have : NeZero n := a.neZero
  rw [cycleArcFinset_def, Finset.card_image_of_injOn, Finset.card_range]
  intro j hj k hk hjk
  rw [Finset.coe_range, Set.mem_Iio] at hj hk
  have hcast : (⟨j % n, Nat.mod_lt j a.pos⟩ : Fin n) = ⟨k % n, Nat.mod_lt k a.pos⟩ :=
    add_left_cancel hjk
  have hj_lt : j < n := lt_of_lt_of_le hj hlen
  have hk_lt : k < n := lt_of_lt_of_le hk hlen
  simpa [Nat.mod_eq_of_lt hj_lt, Nat.mod_eq_of_lt hk_lt] using congrArg Fin.val hcast

/-- A cyclic arc of length `n` covers the entire vertex set `Fin n`. -/
@[simp]
theorem cycleArcFinset_self (n : ℕ) (a : Fin n) : cycleArcFinset n a n = Finset.univ := by
  ext x
  simp [mem_cycleArcFinset_iff_val_sub_lt le_rfl]

private lemma val_neg_one_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    have : NeZero n := ⟨by omega⟩
    (-1 : Fin n).val = n - 1 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact Fin.coe_neg_one

/-- Two proper nonempty cyclic arcs coincide if and only if they have the same start and length. -/
theorem cycleArcFinset_eq_iff {n : ℕ} {a₁ a₂ : Fin n} {len₁ len₂ : ℕ}
    (h1 : 1 ≤ len₁) (h1' : len₁ < n) (h2 : 1 ≤ len₂) (h2' : len₂ < n) :
    cycleArcFinset n a₁ len₁ = cycleArcFinset n a₂ len₂ ↔ a₁ = a₂ ∧ len₁ = len₂ := by
  have : NeZero n := a₁.neZero
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ ↦ rfl⟩
  have hlen : len₁ = len₂ := by
    have hc := congrArg Finset.card h
    simpa [card_cycleArcFinset _ h1'.le, card_cycleArcFinset _ h2'.le] using hc
  subst hlen
  have ha1_mem : a₁ ∈ cycleArcFinset n a₂ len₁ := by
    rw [← h, mem_cycleArcFinset]
    exact ⟨0, h1, by simp⟩
  have ha1_pred : a₁ - 1 ∉ cycleArcFinset n a₂ len₁ := by
    rw [← h, mem_cycleArcFinset_iff_val_sub_lt h1'.le]
    have hsub : (a₁ - 1 - a₁ : Fin n) = -1 := by abel
    rw [hsub, val_neg_one_of_two_le (by omega)]
    omega
  obtain ⟨k, hk, hka⟩ := mem_cycleArcFinset.mp ha1_mem
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have h0 : (⟨0 % n, Nat.mod_lt 0 a₂.pos⟩ : Fin n) = 0 := Fin.ext (by simp)
    rw [h0, add_zero] at hka
    exact ⟨hka.symm, rfl⟩
  · exfalso
    apply ha1_pred
    rw [mem_cycleArcFinset]
    refine ⟨k - 1, by omega, ?_⟩
    have hkm : (⟨(k - 1) % n, Nat.mod_lt (k - 1) a₂.pos⟩ : Fin n) =
        ⟨k % n, Nat.mod_lt k a₂.pos⟩ - 1 := by
      ext
      have hk_lt : k < n := lt_trans hk h1'
      have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      have hle : (1 : Fin n) ≤ ⟨k % n, Nat.mod_lt k a₂.pos⟩ := by
        rw [Fin.le_def, h1val]; dsimp; rw [Nat.mod_eq_of_lt hk_lt]; exact hkpos
      rw [Fin.sub_val_of_le hle, h1val]; dsimp
      rw [Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt (by omega)]
    rw [hkm, ← add_sub_assoc, hka]

private lemma map_cycleArcFinset_rotate (n : ℕ) [NeZero n] (a b : Fin n) (len : ℕ) :
    (cycleArcFinset n b len).map (TauCeti.cycleGraphAddRightIso a).toEquiv.toEmbedding =
      cycleArcFinset n (a + b) len := by
  ext x
  simp only [Finset.mem_map, mem_cycleArcFinset, RelIso.coe_fn_toEquiv,
    Function.Embedding.coeFn_mk, TauCeti.cycleGraphAddRightIso_apply]
  exact ⟨fun ⟨y, ⟨k, hk, hky⟩, hyx⟩ ↦ ⟨k, hk, by rw [← hyx, ← hky]; abel⟩,
    fun ⟨k, hk, hkx⟩ ↦ ⟨b + ⟨k % n, Nat.mod_lt k b.pos⟩, ⟨k, hk, rfl⟩, by rw [← hkx]; abel⟩⟩

private lemma exists_mem_sub_one_notMem {n : ℕ} [NeZero n] {U : Finset (Fin n)}
    (hne : U.Nonempty) (hnu : U ≠ Finset.univ) : ∃ a ∈ U, a - 1 ∉ U := by
  obtain ⟨x₀, hx₀⟩ := hne
  by_contra! h
  have hsub : ∀ k : ℕ, x₀ - ⟨k % n, Nat.mod_lt k x₀.pos⟩ ∈ U := by
    intro k; induction k with
    | zero => simpa [show (⟨0 % n, Nat.mod_lt 0 x₀.pos⟩ : Fin n) = 0 from Fin.ext (by simp)]
        using hx₀
    | succ k ih =>
      have heq : x₀ - ⟨(k + 1) % n, Nat.mod_lt (k + 1) x₀.pos⟩ =
          (x₀ - ⟨k % n, Nat.mod_lt k x₀.pos⟩) - 1 := by
        have hstep : (⟨(k + 1) % n, Nat.mod_lt (k + 1) x₀.pos⟩ : Fin n) =
            ⟨k % n, Nat.mod_lt k x₀.pos⟩ + 1 := by
          ext; rw [Fin.val_add]; simp [Nat.add_mod]
        rw [hstep]; abel
      exact heq ▸ h _ ih
  apply hnu; ext y
  refine ⟨fun _ ↦ Finset.mem_univ y, fun _ ↦ ?_⟩
  have hfin : (⟨(x₀ - y).val % n, Nat.mod_lt (x₀ - y).val x₀.pos⟩ : Fin n) = x₀ - y :=
    Fin.ext (Nat.mod_eq_of_lt (x₀ - y).isLt)
  rw [show y = x₀ - ⟨(x₀ - y).val % n, Nat.mod_lt (x₀ - y).val x₀.pos⟩ from by rw [hfin]; abel]
  exact hsub (x₀ - y).val

private lemma mem_connectedSets_cycleGraph_of_arc {n : ℕ} (hn : 1 ≤ n) (a : Fin n) {len : ℕ}
    (h1 : 1 ≤ len) (hlen : len ≤ n) :
    cycleArcFinset n a len ∈ connectedSets (cycleGraph n) := by
  have : NeZero n := ⟨by omega⟩
  let b : Fin n := ⟨len - 1, by omega⟩
  have hIcc : Finset.Icc 0 b = cycleArcFinset n 0 len := by
    ext x; rw [Finset.mem_Icc, mem_cycleArcFinset_iff_val_sub_lt hlen]
    simp only [sub_zero, Fin.le_def, Fin.val_zero, Nat.zero_le, true_and, b]; omega
  have hcyc0 : cycleArcFinset n 0 len ∈ connectedSets (cycleGraph n) :=
    hIcc ▸ connectedSets_mono pathGraph_le_cycleGraph
      (mem_connectedSets_pathGraph_iff.mpr ⟨0, b, Fin.zero_le b, rfl⟩)
  simpa [Iso.connectedSetsEquiv_apply, map_cycleArcFinset_rotate] using
    (Iso.connectedSetsEquiv (TauCeti.cycleGraphAddRightIso a)
      ⟨cycleArcFinset n 0 len, hcyc0⟩).property

/-- For `n ≥ 1`, the connected vertex sets of `cycleGraph n` are precisely `Finset.univ` and the
proper nonempty cyclic arcs `cycleArcFinset n a len` (`1 ≤ len < n`). -/
theorem mem_connectedSets_cycleGraph_iff {n : ℕ} (hn : 1 ≤ n) {U : Finset (Fin n)} :
    U ∈ connectedSets (cycleGraph n) ↔
      U = Finset.univ ∨
        ∃ (a : Fin n) (len : ℕ), 1 ≤ len ∧ len < n ∧ U = cycleArcFinset n a len := by
  have : NeZero n := ⟨by omega⟩
  refine ⟨fun hU ↦ ?_, fun h ↦ ?_⟩
  · by_cases huniv : U = Finset.univ
    · exact Or.inl huniv
    · obtain ⟨a, haU, hapred⟩ := exists_mem_sub_one_notMem (nonempty_of_mem_connectedSets hU) huniv
      have hn2 : 2 ≤ n := by
        by_contra hn1
        have hne1 : n = 1 := by omega
        subst hne1
        exact huniv (Finset.eq_univ_iff_forall.mpr fun x ↦ Subsingleton.elim x a ▸ haU)
      let φ := (TauCeti.cycleGraphAddRightIso a).symm
      let U' : Finset (Fin n) := (Iso.connectedSetsEquiv φ ⟨U, hU⟩).val
      have h0U' : (0 : Fin n) ∈ U' := by
        simp only [U', φ, Iso.connectedSetsEquiv_apply, Finset.mem_map, RelIso.coe_fn_toEquiv,
          Function.Embedding.coeFn_mk, TauCeti.cycleGraphAddRightIso_symm,
          TauCeti.cycleGraphAddRightIso_apply]
        exact ⟨a, haU, add_neg_cancel a⟩
      have hneg1_val : (-1 : Fin n).val = n - 1 := val_neg_one_of_two_le hn2
      have hlast_not : (-1 : Fin n) ∉ U' := by
        simp only [U', φ, Iso.connectedSetsEquiv_apply, Finset.mem_map, RelIso.coe_fn_toEquiv,
          Function.Embedding.coeFn_mk, TauCeti.cycleGraphAddRightIso_symm,
          TauCeti.cycleGraphAddRightIso_apply]
        rintro ⟨x, hxU, hx⟩
        exact hapred ((show x = a - 1 from by calc
          x = (x + -a) + a := by abel
          _ = -1 + a := by rw [hx]
          _ = a - 1 := by abel) ▸ hxU)
      have hadj_eq : ∀ {x y : Fin n}, x ∈ U' → y ∈ U' →
          ((cycleGraph n).Adj x y ↔ (pathGraph n).Adj x y) := by
        intro x y hx hy
        refine ⟨fun hxy ↦ ?_, fun hxy ↦ pathGraph_le_cycleGraph hxy⟩
        have hx_lt : x.val < n - 1 := lt_of_le_of_ne (Nat.lt_iff_le_pred (by omega) |>.mp x.isLt)
          fun h ↦ hlast_not (Fin.ext (h.trans hneg1_val.symm) ▸ hx)
        have hy_lt : y.val < n - 1 := lt_of_le_of_ne (Nat.lt_iff_le_pred (by omega) |>.mp y.isLt)
          fun h ↦ hlast_not (Fin.ext (h.trans hneg1_val.symm) ▸ hy)
        rw [cycleGraph_adj'] at hxy; rw [pathGraph_adj]
        rcases hxy with hxy | hxy
        · by_cases hyx : y ≤ x
          · rw [Fin.sub_val_of_le hyx] at hxy; exact Or.inr (by omega)
          · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hyx)] at hxy; omega
        · by_cases hxy' : x ≤ y
          · rw [Fin.sub_val_of_le hxy'] at hxy; exact Or.inl (by omega)
          · rw [Fin.coe_sub_iff_lt.mpr (lt_of_not_ge hxy')] at hxy; omega
      have hU'_path : U' ∈ connectedSets (pathGraph n) := by
        have hconn := (Iso.connectedSetsEquiv φ ⟨U, hU⟩).property
        rw [mem_connectedSets] at hconn ⊢
        let iso : (cycleGraph n).induce (U' : Set (Fin n)) ≃g
            (pathGraph n).induce (U' : Set (Fin n)) :=
          { toEquiv := Equiv.refl _, map_rel_iff' :=
              fun {x y} ↦ (hadj_eq x.property y.property).symm }
        exact iso.connected_iff.mp hconn
      obtain ⟨c, b, hcb, hIcc⟩ := mem_connectedSets_pathGraph_iff.mp hU'_path
      have hc0 : c = 0 := le_antisymm (Finset.mem_Icc.mp (hIcc ▸ h0U')).1 (Fin.zero_le c)
      subst hc0
      have hb_lt : b.val < n - 1 :=
        lt_of_le_of_ne (by omega) fun heq ↦
          hlast_not (hIcc ▸ (Fin.ext (heq.trans hneg1_val.symm) : b = -1) ▸
            Finset.right_mem_Icc.mpr hcb)
      have hU'_arc : U' = cycleArcFinset n 0 (b.val + 1) := by
        rw [hIcc]; ext x
        rw [Finset.mem_Icc, mem_cycleArcFinset_iff_val_sub_lt (by omega)]
        simp only [sub_zero, Fin.le_def, Fin.val_zero, Nat.zero_le, true_and]; omega
      refine Or.inr ⟨a, b.val + 1, by omega, by omega, ?_⟩
      have hU_eq : U = U'.map (TauCeti.cycleGraphAddRightIso a).toEquiv.toEmbedding := by
        have h := congrArg Subtype.val
          ((Iso.connectedSetsEquiv (TauCeti.cycleGraphAddRightIso a)).apply_symm_apply ⟨U, hU⟩)
        rw [Iso.connectedSetsEquiv_apply, Iso.connectedSetsEquiv_symm_apply] at h
        simpa only [U', φ, Iso.connectedSetsEquiv_apply] using h.symm
      rw [hU_eq, hU'_arc, map_cycleArcFinset_rotate, add_zero]
  · rcases h with rfl | ⟨a, len, h1, hlen, rfl⟩
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact univ_mem_connectedSets_iff.mpr connected_cycleGraph_add_one
    · exact mem_connectedSets_cycleGraph_of_arc hn a h1 hlen.le

/-- Characterization of connected vertex sets of `cycleGraph n` rooted at `v` for `n ≥ 1`. -/
theorem mem_rootedConnectedSets_cycleGraph_iff {n : ℕ} (hn : 1 ≤ n) {v : Fin n}
    {U : Finset (Fin n)} :
    U ∈ rootedConnectedSets (cycleGraph n) v ↔
      U = Finset.univ ∨
        ∃ (a : Fin n) (len : ℕ), 1 ≤ len ∧ len < n ∧ (v - a).val < len ∧
          U = cycleArcFinset n a len := by
  rw [mem_rootedConnectedSets_iff_mem_connectedSets, mem_connectedSets_cycleGraph_iff hn]
  refine ⟨fun ⟨hU, hv⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases hU with rfl | ⟨a, len, h1, hlen, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨a, len, h1, hlen, (mem_cycleArcFinset_iff_val_sub_lt hlen.le).mp hv, rfl⟩
  · rcases h with rfl | ⟨a, len, h1, hlen, hva, rfl⟩
    · exact ⟨Or.inl rfl, Finset.mem_univ v⟩
    · exact ⟨Or.inr ⟨a, len, h1, hlen, rfl⟩,
        (mem_cycleArcFinset_iff_val_sub_lt hlen.le).mpr hva⟩

/-- For `n ≥ 1`, `cycleGraph n` has `n ^ 2 - n + 1` connected vertex sets. -/
@[simp]
theorem connectedSetCount_cycleGraph (n : ℕ) (hn : 1 ≤ n) :
    connectedSetCount (cycleGraph n) = n ^ 2 - n + 1 := by
  let S : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ Finset.Ico 1 n).image
      fun p : Fin n × ℕ ↦ cycleArcFinset n p.1 p.2
  have heq : connectedSets (cycleGraph n) = insert Finset.univ S := by
    ext U
    rw [mem_connectedSets_cycleGraph_iff hn, Finset.mem_insert, Finset.mem_image]
    refine or_congr_right ⟨fun ⟨a, len, h1, hlen, hU⟩ ↦
      ⟨(a, len), Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_Ico.mpr ⟨h1, hlen⟩⟩,
        hU.symm⟩,
      fun ⟨⟨a, len⟩, hp, hU⟩ ↦ by
        obtain ⟨_, hlen⟩ := Finset.mem_product.mp hp
        obtain ⟨h1, hlt⟩ := Finset.mem_Ico.mp hlen
        exact ⟨a, len, h1, hlt, hU.symm⟩⟩
  have hnot : (Finset.univ : Finset (Fin n)) ∉ S := by
    rw [Finset.mem_image]
    rintro ⟨⟨a, len⟩, hp, heq'⟩
    obtain ⟨_, hlen⟩ := Finset.mem_product.mp hp
    obtain ⟨_, hlt⟩ := Finset.mem_Ico.mp hlen
    have hc := congrArg Finset.card heq'
    rw [card_cycleArcFinset a hlt.le, Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hinj : Set.InjOn (fun p : Fin n × ℕ ↦ cycleArcFinset n p.1 p.2)
      (((Finset.univ : Finset (Fin n)) ×ˢ Finset.Ico 1 n : Finset (Fin n × ℕ)) :
        Set (Fin n × ℕ)) := by
    rintro ⟨a₁, len₁⟩ h1 ⟨a₂, len₂⟩ h2 h12
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico] at h1 h2
    obtain ⟨rfl, rfl⟩ := (cycleArcFinset_eq_iff h1.2.1 h1.2.2 h2.2.1 h2.2.2).mp h12
    rfl
  rw [connectedSetCount_def, heq, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Nat.card_Ico]
  have hsub : n ≤ n ^ 2 := by nlinarith
  zify [hn, hsub]
  ring

/-- For `n ≥ 1` and any `v : Fin n`, `cycleGraph n` has `1 + n.choose 2` rooted connected vertex
sets containing `v`. -/
@[simp]
theorem rootedConnectedSetCount_cycleGraph (n : ℕ) (hn : 1 ≤ n) (v : Fin n) :
    rootedConnectedSetCount (cycleGraph n) v = 1 + n.choose 2 := by
  have : NeZero n := v.neZero
  let P : Finset (Fin n × ℕ) :=
    ((Finset.univ : Finset (Fin n)) ×ˢ Finset.Ico 1 n).filter
      fun p : Fin n × ℕ ↦ (v - p.1).val < p.2
  let S : Finset (Finset (Fin n)) := P.image fun p : Fin n × ℕ ↦ cycleArcFinset n p.1 p.2
  have heq : rootedConnectedSets (cycleGraph n) v = insert Finset.univ S := by
    ext U
    rw [mem_rootedConnectedSets_cycleGraph_iff hn, Finset.mem_insert, Finset.mem_image]
    refine or_congr_right ⟨fun ⟨a, len, h1, hlen, hva, hU⟩ ↦
      ⟨(a, len), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ a, Finset.mem_Ico.mpr ⟨h1, hlen⟩⟩, hva⟩,
        hU.symm⟩,
      fun ⟨⟨a, len⟩, hp, hU⟩ ↦ by
        obtain ⟨hprod, hva⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hlen⟩ := Finset.mem_product.mp hprod
        obtain ⟨h1, hlt⟩ := Finset.mem_Ico.mp hlen
        exact ⟨a, len, h1, hlt, hva, hU.symm⟩⟩
  have hnot : (Finset.univ : Finset (Fin n)) ∉ S := by
    rw [Finset.mem_image]
    rintro ⟨⟨a, len⟩, hp, heq'⟩
    obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hlen⟩ := Finset.mem_product.mp hprod
    obtain ⟨_, hlt⟩ := Finset.mem_Ico.mp hlen
    have hc := congrArg Finset.card heq'
    rw [card_cycleArcFinset a hlt.le, Finset.card_univ, Fintype.card_fin] at hc; omega
  have hinj : Set.InjOn (fun p : Fin n × ℕ ↦ cycleArcFinset n p.1 p.2) (P : Set (Fin n × ℕ)) := by
    rintro ⟨a₁, len₁⟩ h1 ⟨a₂, len₂⟩ h2 h12
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h1 h2
    obtain ⟨rfl, rfl⟩ := (cycleArcFinset_eq_iff h1.1.2.1 h1.1.2.2 h2.1.2.1 h2.1.2.2).mp h12
    rfl
  let Q : Finset ((_ : ℕ) × ℕ) := (Finset.range n).sigma fun d ↦ Finset.Ico (d + 1) n
  have hPQ : P.card = Q.card := by
    refine Finset.card_bij (fun p _ ↦ ⟨(v - p.1).val, p.2⟩) ?_ ?_ ?_
    · intro ⟨a, len⟩ hp
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_Ico,
        true_and] at hp
      exact Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (v - a).isLt, Finset.mem_Ico.mpr ⟨hp.2, hp.1.2⟩⟩
    · rintro ⟨a₁, len₁⟩ _ ⟨a₂, len₂⟩ _ heq'
      obtain ⟨hsub, hlen⟩ := Sigma.ext_iff.mp heq'
      have ha : a₁ = a₂ := calc
        a₁ = v - (v - a₁) := (sub_sub_cancel v a₁).symm
        _ = v - (v - a₂) := congrArg (v - ·) (Fin.ext hsub)
        _ = a₂ := sub_sub_cancel v a₂
      exact Prod.ext ha (eq_of_heq hlen)
    · rintro ⟨d, len⟩ hq
      simp only [Q, Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq
      refine ⟨(v - ⟨d, hq.1⟩, len), ?_, by simp⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_Ico,
        true_and, sub_sub_cancel]
      exact ⟨⟨by omega, hq.2.2⟩, hq.2.1⟩
  have hQ_card : Q.card = n.choose 2 := by
    rw [Finset.card_sigma]
    have hsum : ∑ d ∈ Finset.range n, (Finset.Ico (d + 1) n).card = ∑ k ∈ Finset.range n, k := by
      rw [Finset.sum_congr rfl (fun d _ ↦ show (Finset.Ico (d + 1) n).card = n - 1 - d from by
        rw [Nat.card_Ico]; omega), Finset.sum_range_reflect (fun k ↦ k) n]
    rw [hsum, Finset.sum_range_id, Nat.choose_two_right, mul_comm]
  rw [rootedConnectedSetCount_def, heq, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injOn hinj, hPQ, hQ_card, add_comm]

/-- For `3 ≤ n`, `cycleGraph n` is `2`-vertex-connected. -/
theorem isVertexConnected_two_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (cycleGraph n).IsVertexConnected 2 := by
  have : NeZero n := ⟨by omega⟩
  refine isVertexConnected_iff.mpr ⟨?_, fun s hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast hn
  · have hs1 : s.encard ≤ 1 := Order.le_of_lt_add_one hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · intro a b
      exact (preconnected_cycleGraph a.val b.val).elim fun p ↦
        ⟨p.induce _ fun y _ ↦ Set.mem_compl (Set.notMem_empty y)⟩
    · have hs_eq : s = {x} := (Set.encard_le_one_iff_subsingleton.mp hs1).eq_singleton_of_mem hx
      have harc : cycleArcFinset n (x + 1) (n - 1) ∈ connectedSets (cycleGraph n) :=
        mem_connectedSets_cycleGraph_of_arc (by omega) (x + 1) (by omega) (by omega)
      have hset : (sᶜ : Set (Fin n)) = (cycleArcFinset n (x + 1) (n - 1) : Set (Fin n)) := by
        ext y
        rw [hs_eq, Set.mem_compl_iff, Set.mem_singleton_iff, Finset.mem_coe,
          mem_cycleArcFinset_iff_val_sub_lt (by omega)]
        have hsub : y - (x + 1) = (y - x) - 1 := by abel
        rw [hsub]
        refine ⟨fun hyx ↦ ?_, fun hlt hyx ↦ ?_⟩
        · have hne0 : y - x ≠ 0 := sub_ne_zero.mpr hyx
          have hpos : 0 < (y - x).val := Nat.pos_of_ne_zero fun h ↦ hne0 (Fin.ext h)
          have h1val : (1 : Fin n).val = 1 := by
            rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
          have hle : (1 : Fin n) ≤ y - x := by rw [Fin.le_def, h1val]; exact hpos
          rw [Fin.sub_val_of_le hle, h1val]
          omega
        · subst hyx
          have heq0 : y - y - 1 = (-1 : Fin n) := by abel
          rw [heq0, val_neg_one_of_two_le (by omega)] at hlt
          omega
      rw [hset]
      exact (mem_connectedSets.mp harc).preconnected

/-- The subgraph traced by a cycle `c` is isomorphic to `cycleGraph c.length`. -/
noncomputable def Walk.IsCycle.cycleGraphIsoToSubgraph {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    cycleGraph c.length ≃g c.toSubgraph.coe := by
  classical
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have : NeZero c.length := ⟨by omega⟩
  let f : Fin c.length → c.toSubgraph.verts :=
    fun i ↦ ⟨c.getVert i.val, c.mem_verts_toSubgraph.mpr (c.getVert_mem_support i.val)⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hval : c.getVert i.val = c.getVert j.val := congrArg Subtype.val hij
    exact Fin.ext (hc.getVert_injOn' (Set.mem_Iio.mpr i.isLt) (Set.mem_Iio.mpr j.isLt) hval)
  have hf_surj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    rw [c.mem_verts_toSubgraph, Walk.mem_support_iff_exists_getVert] at hx
    obtain ⟨k, hkx, hklen⟩ := hx
    rcases eq_or_lt_of_le hklen with rfl | hlt
    · refine ⟨0, Subtype.ext ?_⟩
      change c.getVert 0 = x
      rw [Walk.getVert_zero, ← Walk.getVert_length c]
      exact hkx
    · exact ⟨⟨k, hlt⟩, Subtype.ext hkx⟩
  have h1val : (1 : Fin c.length).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  have hstep : ∀ i : Fin c.length,
      c.getVert (i.val + 1) = c.getVert ((i + 1 : Fin c.length).val) := by
    intro i
    by_cases hlast : i.val + 1 = c.length
    · have hzero : (i + 1 : Fin c.length) = 0 := by
        ext
        rw [Fin.val_add, h1val, hlast, Nat.mod_self, Fin.val_zero]
      rw [hzero, Fin.val_zero, Walk.getVert_zero, hlast, Walk.getVert_length]
    · have hlt : i.val + 1 < c.length := by omega
      have hsucc : (i + 1 : Fin c.length).val = i.val + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt hlt]
      rw [hsucc]
  let inv : c.toSubgraph.verts → Fin c.length := fun y ↦ Classical.choose (hf_surj y)
  refine
    { toFun := f
      invFun := inv
      left_inv := fun i ↦ hf_inj (Classical.choose_spec (hf_surj (f i)))
      right_inv := fun y ↦ Classical.choose_spec (hf_surj y)
      map_rel_iff' := fun {i j} ↦ ?_ }
  change c.toSubgraph.Adj (c.getVert i.val) (c.getVert j.val) ↔ (cycleGraph c.length).Adj i j
  rw [Walk.toSubgraph_adj_iff, cycleGraph_adj']
  refine ⟨fun ⟨m, hm_eq, hm_lt⟩ ↦ ?_, fun h ↦ ?_⟩
  · let m' : Fin c.length := ⟨m, hm_lt⟩
    have hm_eq' :
        s(c.getVert m'.val, c.getVert (m' + 1).val) = s(c.getVert i.val, c.getVert j.val) := by
      simpa [m', hstep m'] using hm_eq
    have hmap_eq : Sym2.map f s(m', m' + 1) = Sym2.map f s(i, j) := by
      change s(f m', f (m' + 1)) = s(f i, f j)
      simpa only [Sym2.eq_iff, Subtype.ext_iff, f] using hm_eq'
    rcases Sym2.eq_iff.mp (Sym2.map.injective hf_inj hmap_eq) with ⟨hm_i, hm_j⟩ | ⟨hm_j, hm_i⟩
    · exact Or.inr (by rw [show j - i = 1 from by rw [← hm_i, ← hm_j]; abel, h1val])
    · exact Or.inl (by rw [show i - j = 1 from by rw [← hm_j, ← hm_i]; abel, h1val])
  · rcases h with hij | hji
    · have hij' : i - j = 1 := Fin.ext (by rw [hij, h1val])
      refine ⟨j.val, ?_, j.isLt⟩
      rw [hstep j, show j + 1 = i from by rw [← hij']; abel]; exact Sym2.eq_swap
    · have hji' : j - i = 1 := Fin.ext (by rw [hji, h1val])
      exact ⟨i.val, by rw [hstep i, show i + 1 = j from by rw [← hji']; abel], i.isLt⟩

@[simp]
theorem Walk.IsCycle.cycleGraphIsoToSubgraph_apply {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (i : Fin c.length) :
    (Walk.IsCycle.cycleGraphIsoToSubgraph hc i).val = c.getVert i.val := by
  dsimp [Walk.IsCycle.cycleGraphIsoToSubgraph]

end CycleGraphConnectedSets

/-! ### 2. Cut-Vertex-Free Lower Bound and Equality Characterization -/

section TwoConnectedBounds

private lemma connected_induce_compl_singleton {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H.IsVertexConnected 2) (v : W) : (H.induce ({v}ᶜ : Set W)).Connected := by
  have := Fintype.ofFinite W
  have h3 : 3 ≤ Fintype.card W := by
    have hc := hH.add_one_le_natCard; rw [Nat.card_eq_fintype_card] at hc; omega
  obtain ⟨w, hwv⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card W) v
  exact (connected_iff _).mpr ⟨(isVertexConnected_iff.mp hH).2 (by simp), ⟨⟨w, hwv⟩⟩⟩

private lemma card_le_rootedConnectedSetCount_aux {W : Type*} [Fintype W] {H : SimpleGraph W}
    (hH : H.Connected) (i : W) : Fintype.card W ≤ rootedConnectedSetCount H i := by
  classical
  have hex : ∀ k, 1 ≤ k → k ≤ Fintype.card W → ∃ U ∈ rootedConnectedSets H i, U.card = k := by
    intro k; induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ hkn; rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact ⟨{i}, singleton_mem_rootedConnectedSets_self H i, Finset.card_singleton i⟩
      · obtain ⟨U, hU, hUcard⟩ := ih hkpos (Nat.le_of_succ_le hkn)
        obtain ⟨hUconn, hiU⟩ := mem_rootedConnectedSets.mp hU
        obtain ⟨w, hwU⟩ : ∃ w : W, w ∉ U := by
          by_contra! hall
          have hle := Finset.card_le_card (s := Finset.univ) (t := U) fun x _ ↦ hall x
          rw [Finset.card_univ] at hle; omega
        obtain ⟨p⟩ := hH.preconnected i w
        obtain ⟨d, -, huU, hvU⟩ := p.exists_boundary_dart (U : Set W)
          (Finset.mem_coe.mpr hiU) (Finset.mem_coe.not.mpr hwU)
        refine ⟨insert d.snd U, mem_rootedConnectedSets.mpr ⟨?_, Finset.mem_insert_of_mem hiU⟩,
          by rw [Finset.card_insert_of_notMem (Finset.mem_coe.not.mp hvU), hUcard]⟩
        rw [Finset.coe_insert, ← Set.union_singleton]
        exact connected_induce_union hUconn.preconnected
          (isConnectedSet_iff.mp (isConnectedSet_singleton H d.snd)).preconnected huU rfl d.adj
  have hsub : Finset.Icc 1 (Fintype.card W) ⊆ (rootedConnectedSets H i).image Finset.card :=
    fun k hk ↦ let ⟨U, hU, hc⟩ := hex k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2
      hc ▸ Finset.mem_image_of_mem Finset.card hU
  rw [rootedConnectedSetCount_def]
  exact (show Fintype.card W = (Finset.Icc 1 (Fintype.card W)).card by rw [Nat.card_Icc]; omega) ▸
    (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma card_sub_one_le_card_rooted_filter_notMem {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hH : H.IsVertexConnected 2) {u v : W} (huv : u ≠ v) :
    Fintype.card W - 1 ≤ ((rootedConnectedSets H u).filter (v ∉ ·)).card := by
  classical
  let V' : Set W := {v}ᶜ
  have hle : Fintype.card V' ≤ rootedConnectedSetCount (H.induce V') ⟨u, huv⟩ :=
    card_le_rootedConnectedSetCount_aux (connected_induce_compl_singleton hH v) ⟨u, huv⟩
  have hcard : Fintype.card V' = Fintype.card W - 1 := by
    rw [← Set.toFinset_card, show V'.toFinset = Finset.univ.erase v by ext x; simp [V'],
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  let e := rootedConnectedSetsInduceEquiv H V' ⟨u, huv⟩
  let f : rootedConnectedSets (H.induce V') ⟨u, huv⟩ → (rootedConnectedSets H u).filter (v ∉ ·) :=
    fun S ↦ ⟨(e S).val, Finset.mem_filter.mpr ⟨(e S).property.1, fun hv ↦ (e S).property.2 hv rfl⟩⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    e.injective (Subtype.ext (congrArg (fun x ↦ x.val) h))
  have hcard_le : rootedConnectedSetCount (H.induce V') ⟨u, huv⟩ ≤
      ((rootedConnectedSets H u).filter (v ∉ ·)).card := by
    rw [rootedConnectedSetCount_def]
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf_inj
  omega

private lemma two_le_card_rooted_filter_mem {W : Type*} [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} (hH : H.IsVertexConnected 2) {u v : W} (huv : u ≠ v) :
    2 ≤ ((rootedConnectedSets H u).filter (v ∈ ·)).card := by
  classical
  have h3 : 3 ≤ Fintype.card W := by
    have hc := hH.add_one_le_natCard; rw [Nat.card_eq_fintype_card] at hc; omega
  have huniv : Finset.univ ∈ (rootedConnectedSets H u).filter (v ∈ ·) := by
    rw [Finset.mem_filter, mem_rootedConnectedSets_iff_mem_connectedSets]
    exact ⟨⟨univ_mem_connectedSets_iff.mpr (hH.connected (by decide)), Finset.mem_univ u⟩,
      Finset.mem_univ v⟩
  by_cases hadj : H.Adj u v
  · have hpair : ({u, v} : Finset W) ∈ (rootedConnectedSets H u).filter (v ∈ ·) := by
      rw [Finset.mem_filter, mem_rootedConnectedSets_iff_mem_connectedSets, mem_connectedSets,
        Finset.coe_pair]
      exact ⟨⟨H.induce_pair_connected_of_adj hadj, Finset.mem_insert_self u {v}⟩,
        Finset.mem_insert_of_mem (Finset.mem_singleton_self v)⟩
    have hne : ({u, v} : Finset W) ≠ Finset.univ := fun h ↦ by
      have hc := congrArg Finset.card h; rw [Finset.card_pair huv, Finset.card_univ] at hc; omega
    exact Finset.one_lt_card.mpr ⟨{u, v}, hpair, Finset.univ, huniv, hne⟩
  · obtain ⟨p⟩ := (hH.connected (by decide)).preconnected u v
    cases p with
    | nil => exact (huv rfl).elim
    | @cons _ w _ hadj_uw q =>
      have huw : u ≠ w := hadj_uw.ne
      have hwv : w ≠ v := fun h ↦ hadj (h ▸ hadj_uw)
      let p₀ : H.Walk u v := Walk.cons hadj_uw q
      let S₀ : Finset W := p₀.support.toFinset
      have hS₀ : S₀ ∈ (rootedConnectedSets H u).filter (v ∈ ·) := by
        rw [Finset.mem_filter, mem_rootedConnectedSets_iff_mem_connectedSets, mem_connectedSets]
        have hcoe : (S₀ : Set W) = {z | z ∈ p₀.support} := by ext z; simp [S₀]
        exact ⟨⟨hcoe ▸ p₀.connected_induce_support, List.mem_toFinset.mpr p₀.start_mem_support⟩,
          List.mem_toFinset.mpr p₀.end_mem_support⟩
      have hwS₀ : w ∈ S₀ := List.mem_toFinset.mpr (List.mem_cons_of_mem u q.start_mem_support)
      obtain ⟨r⟩ := (connected_induce_compl_singleton hH w).preconnected
        ⟨u, Set.mem_compl_singleton_iff.mpr huw⟩ ⟨v, Set.mem_compl_singleton_iff.mpr hwv.symm⟩
      let r' := r.map (Embedding.induce ({w}ᶜ : Set W)).toHom
      let S₁ : Finset W := r'.support.toFinset
      have hS₁ : S₁ ∈ (rootedConnectedSets H u).filter (v ∈ ·) := by
        rw [Finset.mem_filter, mem_rootedConnectedSets_iff_mem_connectedSets, mem_connectedSets]
        have hcoe : (S₁ : Set W) = {z | z ∈ r'.support} := by ext z; simp [S₁]
        exact ⟨⟨hcoe ▸ r'.connected_induce_support, List.mem_toFinset.mpr r'.start_mem_support⟩,
          List.mem_toFinset.mpr r'.end_mem_support⟩
      have hwS₁ : w ∉ S₁ := fun hw_mem ↦ by
        have hw_supp := List.mem_toFinset.mp hw_mem
        change w ∈ (r.map (Embedding.induce ({w}ᶜ : Set W)).toHom).support at hw_supp
        rw [Walk.support_map, List.mem_map] at hw_supp
        obtain ⟨z, -, hzw⟩ := hw_supp
        exact z.property hzw
      exact Finset.one_lt_card.mpr ⟨S₀, hS₀, S₁, hS₁, fun h ↦ hwS₁ (h ▸ hwS₀)⟩

/-- In a finite `2`-vertex-connected simple graph `H`, every vertex `u` belongs to at least
`|W| + 1` connected vertex sets. -/
theorem card_add_one_le_rootedConnectedSetCount_of_isVertexConnected_two
    {W : Type*} [Fintype W] {H : SimpleGraph W} (hH : H.IsVertexConnected 2) (u : W) :
    Fintype.card W + 1 ≤ rootedConnectedSetCount H u := by
  classical
  have h3 : 3 ≤ Fintype.card W := by
    have hc := hH.add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at hc
    omega
  obtain ⟨v, hvu⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card W) u
  have h1 := two_le_card_rooted_filter_mem hH hvu.symm
  have h2 := card_sub_one_le_card_rooted_filter_notMem hH hvu.symm
  have hpart : ((rootedConnectedSets H u).filter (v ∈ ·)).card +
      ((rootedConnectedSets H u).filter (v ∉ ·)).card = (rootedConnectedSets H u).card :=
    Finset.card_filter_add_card_filter_not (v ∈ ·) (s := rootedConnectedSets H u)
  rw [← rootedConnectedSetCount_def] at hpart
  omega

private lemma connected_of_hom_surjective {α β : Type*} {A : SimpleGraph α} {B : SimpleGraph β}
    (f : A →g B) (hf : Function.Surjective f) (hA : A.Connected) : B.Connected := by
  refine (connected_iff B).mpr ⟨fun x y ↦ ?_, hA.nonempty.map f⟩
  obtain ⟨x', rfl⟩ := hf x
  obtain ⟨y', rfl⟩ := hf y
  exact (hA.preconnected x' y').map f

private lemma connected_induce_walk_interval {V : Type*} {G : SimpleGraph V} {K : G.Subgraph}
    {u v : V} (p : G.Walk u v) (hpK : p.toSubgraph ≤ K) {a b : ℕ} (hab : a ≤ b)
    (hbl : b ≤ p.length) :
    let S : Set K.verts := {z : K.verts | ∃ i, a ≤ i ∧ i ≤ b ∧ p.getVert i = z.val}
    (K.coe.induce S).Connected := by
  intro S
  have haS : (⟨p.getVert a, hpK.1 (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support a))⟩ :
      K.verts) ∈ S := ⟨a, le_rfl, hab, rfl⟩
  have hreach : ∀ k : ℕ, ∀ (i : ℕ) (hia : a ≤ i) (hib : i ≤ b), i - a = k →
      (K.coe.induce S).Reachable
        ⟨⟨p.getVert a, hpK.1 (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support a))⟩, haS⟩
        ⟨⟨p.getVert i, hpK.1 (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support i))⟩,
          ⟨i, hia, hib, rfl⟩⟩ := by
    intro k
    induction k with
    | zero =>
      intro i hia hib hzero
      have hia_eq : i = a := by omega
      subst hia_eq
      exact Reachable.rfl
    | succ k ih =>
      intro i hia hib hik
      have hi_eq : i = a + k + 1 := by omega
      subst hi_eq
      have hadj_K : K.coe.Adj
          ⟨p.getVert (a + k), hpK.1 (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support _))⟩
          ⟨p.getVert (a + k + 1),
            hpK.1 (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support _))⟩ :=
        hpK.2 (p.toSubgraph_adj_getVert (by omega))
      exact (ih (a + k) (by omega) (by omega) (by omega)).trans
        (Adj.reachable (show (K.coe.induce S).Adj _ _ from hadj_K))
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨_, haS⟩, fun ⟨z, i, hia, hib, hiz⟩ ↦ ?_⟩
  exact (hreach (i - a) i hia hib rfl).trans
    (by have : (⟨p.getVert i, hpK.1 (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support i))⟩ :
      K.verts) = z := Subtype.ext hiz; subst this; exact Reachable.rfl)

private lemma finset_eq_of_union_eq_of_disjoint {α : Type*} [DecidableEq α]
    {A₁ A₂ B₁ B₂ : Finset α} {X Y : Set α} (hXY : Disjoint X Y)
    (hA₁ : (A₁ : Set α) ⊆ X) (hA₂ : (A₂ : Set α) ⊆ X)
    (hB₁ : (B₁ : Set α) ⊆ Y) (hB₂ : (B₂ : Set α) ⊆ Y)
    (heq : A₁ ∪ B₁ = A₂ ∪ B₂) : A₁ = A₂ ∧ B₁ = B₂ := by
  have h1 : A₁ = A₂ := by
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hz' : z ∈ A₂ ∪ B₂ := heq ▸ Finset.mem_union_left _ hz
      exact (Finset.mem_union.mp hz').resolve_right
        fun hB ↦ Set.disjoint_left.mp hXY (hA₁ hz) (hB₂ hB)
    · have hz' : z ∈ A₁ ∪ B₁ := heq.symm ▸ Finset.mem_union_left _ hz
      exact (Finset.mem_union.mp hz').resolve_right
        fun hB ↦ Set.disjoint_left.mp hXY (hA₂ hz) (hB₁ hB)
  have h2 : B₁ = B₂ := by
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hz' : z ∈ A₂ ∪ B₂ := heq ▸ Finset.mem_union_right _ hz
      exact (Finset.mem_union.mp hz').resolve_left
        fun hA ↦ Set.disjoint_left.mp hXY (hA₂ hA) (hB₁ hz)
    · have hz' : z ∈ A₁ ∪ B₁ := heq.symm ▸ Finset.mem_union_right _ hz
      exact (Finset.mem_union.mp hz').resolve_left
        fun hA ↦ Set.disjoint_left.mp hXY (hA₁ hA) (hB₂ hz)
  exact ⟨h1, h2⟩

private lemma card_Icc_filter_le_mul_two (t : ℕ) :
    ((Finset.Icc 1 t ×ˢ Finset.Icc 1 t).filter fun q : ℕ × ℕ ↦ q.1 ≤ q.2).card * 2 =
      (t + 1) * t := by
  have hcard : ((Finset.Icc 1 t ×ˢ Finset.Icc 1 t).filter fun q : ℕ × ℕ ↦ q.1 ≤ q.2).card =
      ((Finset.range (t + 1)).sigma Finset.range).card := by
    refine Finset.card_bij (fun q _ ↦ ⟨q.2, q.1 - 1⟩) ?_ ?_ ?_
    · intro ⟨a, b⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
      obtain ⟨rfl, ha⟩ := Sigma.ext_iff.mp heq
      have ha' : a₁ - 1 = a₂ - 1 := eq_of_heq ha
      exact Prod.ext (by omega) rfl
    · rintro ⟨b, i⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨(i + 1, b), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
      · simp
  rw [hcard, Finset.card_sigma]
  simpa using Finset.sum_range_id_mul_two (t + 1)

private lemma card_Icc_filter_add_lt_mul_two (t : ℕ) :
    ((Finset.Icc 1 t ×ˢ Finset.Icc 1 t).filter fun q : ℕ × ℕ ↦ q.1 + q.2 < t).card * 2 =
      (t - 1) * (t - 2) := by
  have hcard : ((Finset.Icc 1 t ×ˢ Finset.Icc 1 t).filter fun q : ℕ × ℕ ↦ q.1 + q.2 < t).card =
      ((Finset.range (t - 1)).sigma Finset.range).card := by
    refine Finset.card_bij (fun q _ ↦ ⟨q.1 + q.2 - 1, q.1 - 1⟩) ?_ ?_ ?_
    · intro ⟨k, l⟩ hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
      simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · rintro ⟨k₁, l₁⟩ h1 ⟨k₂, l₂⟩ h2 heq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
      obtain ⟨hs, ha⟩ := Sigma.ext_iff.mp heq
      have ha' : k₁ - 1 = k₂ - 1 := eq_of_heq ha
      dsimp only at hs
      exact Prod.ext (by omega) (by omega)
    · rintro ⟨j, a⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range] at hq
      refine ⟨(a + 1, j - a), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega⟩
      · refine Sigma.ext ?_ (heq_of_eq ?_)
        · dsimp only; omega
        · dsimp only; omega
  rw [hcard, Finset.card_sigma]
  simpa [Nat.sub_sub] using Finset.sum_range_id_mul_two (t - 1)

private lemma lt_connectedSetCount_adjoin_of_length_eq_one {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} [Fintype H.verts] {u v : V} (p : G.Walk u v) (hp1 : p.length = 1)
    (hu : u ∈ H.verts) (hv : v ∈ H.verts) (huv : u ≠ v) (hedge : ∀ e ∈ p.edges, e ∉ H.edgeSet)
    {e : G.Ear H} (he_walk : e.toSubgraph = p.toSubgraph) [Fintype e.adjoin.verts]
    (hcard : (Nat.card H.verts) ^ 2 - Nat.card H.verts + 1 ≤ connectedSetCount H.coe) :
    (Nat.card e.adjoin.verts) ^ 2 - Nat.card e.adjoin.verts + 1 <
      connectedSetCount e.adjoin.coe := by
  classical
  let K := e.adjoin
  have hHK : H ≤ K := e.le_adjoin
  have hpK : p.toSubgraph ≤ K := he_walk ▸ e.toSubgraph_le_adjoin
  have hverts_eq : K.verts = H.verts := by
    rw [Ear.verts_adjoin, he_walk, Walk.verts_toSubgraph]; ext w
    simp only [Set.mem_union, Set.mem_ofPred_eq, or_iff_left_iff_imp]
    intro hw
    obtain ⟨k, hkw, hkl⟩ := Walk.mem_support_iff_exists_getVert.mp hw
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simpa [← hkw] using hu
    · simpa [← hkw, ← hp1] using hv
  have hcard_eq : Nat.card K.verts = Nat.card H.verts := by rw [hverts_eq]
  let ι : H.verts ↪ K.verts :=
    ⟨fun x ↦ ⟨x.val, hHK.1 x.property⟩, fun _ _ h ↦ Subtype.ext (congrArg
        (Subtype.val : K.verts → V) h)⟩
  let mapS : Finset H.verts → Finset K.verts := Finset.map ι
  have hmap_inj : Function.Injective mapS := Finset.map_injective ι
  have hmap_mem : ∀ S ∈ connectedSets H.coe, mapS S ∈ connectedSets K.coe := by
    intro S hS; rw [mem_connectedSets] at hS ⊢
    let f : H.coe.induce (S : Set H.verts) →g K.coe.induce (mapS S : Set K.verts) :=
      { toFun x := ⟨ι x.val, Finset.mem_coe.mpr (Finset.mem_map_of_mem ι x.property)⟩
        map_rel' h := hHK.2 h }
    exact connected_of_hom_surjective f
      (fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
        exact ⟨⟨x, hx⟩, rfl⟩)
      hS
  have hp_edge : s(u, v) ∈ p.edges := by
    have hadj_p := p.toSubgraph_adj_getVert (by omega : 0 < p.length)
    rw [p.getVert_zero, show 0 + 1 = p.length by omega, p.getVert_length] at hadj_p
    exact Walk.adj_toSubgraph_iff_mem_edges.mp hadj_p
  have huv_notH : ¬H.Adj u v := fun h ↦ hedge s(u, v) hp_edge (H.mem_edgeSet.mpr h)
  let pairK : Finset K.verts := {⟨u, hHK.1 hu⟩, ⟨v, hHK.1 hv⟩}
  have hpair_mem : pairK ∈ connectedSets K.coe := by
    rw [mem_connectedSets, Finset.coe_pair]
    exact K.coe.induce_pair_connected_of_adj (hpK.2 (Walk.adj_toSubgraph_iff_mem_edges.mpr hp_edge))
  have hpair_not : pairK ∉ (connectedSets H.coe).image mapS := by
    rw [Finset.mem_image]; rintro ⟨S, hS, hSeq⟩
    have hS_eq : S = {⟨u, hu⟩, ⟨v, hv⟩} := by
      ext x
      have hx_map : ι x ∈ mapS S ↔ ι x ∈ pairK := by rw [hSeq]
      simp only [mapS, pairK, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
        Subtype.ext_iff, ι] at hx_map ⊢
      refine ⟨fun hx ↦ hx_map.mp ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
      obtain ⟨y, hy, hyx⟩ := hx_map.mpr hx
      exact (Subtype.ext hyx : y = x) ▸ hy
    rw [hS_eq, mem_connectedSets, Finset.coe_pair] at hS
    have hne_sub : (⟨u, hu⟩ : H.verts) ≠ ⟨v, hv⟩ := fun h ↦ huv (congrArg Subtype.val h)
    obtain ⟨w⟩ := hS.preconnected ⟨⟨u, hu⟩, Set.mem_insert _ _⟩
      ⟨⟨v, hv⟩, Set.mem_insert_of_mem _ (Set.mem_singleton _)⟩
    cases w with
    | nil => exact hne_sub rfl
    | @cons _ z _ hadj _ =>
      rcases z.property with hzu | hzv
      · exact hadj.ne (Subtype.ext hzu.symm)
      · rw [Set.mem_singleton_iff] at hzv
        have hadj' : H.Adj u z.val.val := hadj; rw [hzv] at hadj'; exact huv_notH hadj'
  have hsub_le : (insert pairK ((connectedSets H.coe).image mapS)).card ≤
      connectedSetCount K.coe := by
    rw [connectedSetCount_def]
    refine Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hpair_mem, fun U hU ↦ ?_⟩)
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hU; exact hmap_mem S hS
  rw [Finset.card_insert_of_notMem hpair_not,
    Finset.card_image_of_injOn (fun a _ b _ h ↦ hmap_inj h), ← connectedSetCount_def] at hsub_le
  change connectedSetCount H.coe + 1 ≤ connectedSetCount e.adjoin.coe at hsub_le
  rw [hcard_eq]; omega

private lemma open_ear_arith_bound {n t Hc Kc : ℕ} (ht1 : 1 ≤ t)
    (hbase : n ^ 2 - n + 1 ≤ Hc)
    (hsum : 2 * Hc + (t + 1) * t + 4 * ((n + 1) * (t - 1)) + 4 * n + (t - 1) * (t - 2) ≤
      2 * Kc) :
    (n + t) ^ 2 - (n + t) + 1 < Kc := by
  have hsub_n : n ≤ n ^ 2 := by nlinarith
  have hsub_nt : n + t ≤ (n + t) ^ 2 := by nlinarith
  have hbase2 : 2 * (n ^ 2 - n + 1) ≤ 2 * Hc := by omega
  rcases Nat.eq_zero_or_pos (t - 1) with ht1_eq | ht2
  · have ht_val : t = 1 := by omega
    subst ht_val
    simp only [tsub_self, mul_zero, zero_mul, add_zero] at hsum
    zify [hsub_n, hsub_nt] at hsum hbase2 ⊢
    nlinarith
  · have ht2' : 2 ≤ t := by omega
    zify [hsub_n, hsub_nt, ht1, ht2'] at hsum hbase2 ⊢
    nlinarith

/-- Adjoining an open ear to a finite `2`-vertex-connected subgraph satisfying the cycle lower bound
strictly increases `connectedSetCount` beyond the cycle bound for the enlarged vertex set. -/
theorem lt_connectedSetCount_adjoin_of_isOpen_ear {V : Type*} {G : SimpleGraph V}
    {H : G.Subgraph} [Fintype H.verts] (hH : H.coe.IsVertexConnected 2)
    (hcard : (Nat.card H.verts) ^ 2 - Nat.card H.verts + 1 ≤ connectedSetCount H.coe)
    {e : G.Ear H} [Fintype e.adjoin.verts] (he : e.kind = .«open») :
    (Nat.card e.adjoin.verts) ^ 2 - Nat.card e.adjoin.verts + 1 <
      connectedSetCount e.adjoin.coe := by
  classical
  cases e with
  | closed c hc hu hint =>
    have hcl := Ear.kind_closed c hc hu hint
    rw [hcl] at he
    cases he
  | @«open» u v p hp hu hv huv hint hedge =>
    let e₀ : G.Ear H := Ear.«open» p hp hu hv huv hint hedge
    let K := e₀.adjoin
    have hp_pos : 1 ≤ p.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne huv)
    rcases eq_or_lt_of_le hp_pos with hp1 | hp2
    · exact lt_connectedSetCount_adjoin_of_length_eq_one p hp1.symm hu hv huv hedge
        (Ear.toSubgraph_open p hp hu hv huv hint hedge) hcard
    · set t := p.length - 1
      have ht1 : 1 ≤ t := by omega
      have hplen : p.length = t + 1 := by omega
      set n := Nat.card H.verts
      have hn_eq : Fintype.card H.verts = n := Fintype.card_eq_nat_card
      have hn3 : 3 ≤ n := hH.add_one_le_natCard
      have hHK : H ≤ K := e₀.le_adjoin
      have hpK : p.toSubgraph ≤ K :=
        (Ear.toSubgraph_open p hp hu hv huv hint hedge) ▸ e₀.toSubgraph_le_adjoin
      have hp_inj : ∀ i j, i ≤ t + 1 → j ≤ t + 1 → p.getVert i = p.getVert j → i = j :=
        fun i j hi hj ↦ hp.getVert_injOn (Set.mem_Iic.mpr (by omega))
          (Set.mem_Iic.mpr (by omega))
      let arcV (a b : ℕ) : Finset V := (Finset.Icc a b).image p.getVert
      let I : Finset V := arcV 1 t
      have harcV_sub : ∀ {a b : ℕ}, b ≤ t + 1 → (arcV a b : Set V) ⊆ K.verts := by
        intro a b _ z hz
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
        exact hpK.1 (p.mem_verts_toSubgraph.mpr (p.getVert_mem_support i))
      have harcV_sub_I : ∀ {a b : ℕ}, 1 ≤ a → b ≤ t → (arcV a b : Set V) ⊆ (I : Set V) := by
        intro a b ha hb z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
        rw [Finset.mem_Icc] at hi
        exact Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩)
      have hI_notH : ∀ z ∈ I, z ∉ H.verts := by
        intro z hz
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz; rw [Finset.mem_Icc] at hi
        exact hint (p.getVert i) (p.getVert_mem_support i)
          (fun h ↦ by have := hp_inj i 0 (by omega) (by omega) (h.trans p.getVert_zero.symm); omega)
          (fun h ↦ by
            have := hp_inj i (t + 1) (by omega) (by omega)
              (h.trans (hplen ▸ p.getVert_length.symm)); omega)
      have hdisj_HI : Disjoint H.verts (I : Set V) :=
        Set.disjoint_left.mpr fun z hzH hzI ↦ hI_notH z hzI hzH
      have hK_verts : K.verts = H.verts ∪ (I : Set V) := by
        rw [Ear.verts_adjoin, Ear.toSubgraph_open, Walk.verts_toSubgraph]; ext z
        simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_coe]
        refine ⟨?_, ?_⟩
        · rintro (hzH | hzp)
          · exact Or.inl hzH
          · obtain ⟨i, hiz, hil⟩ := Walk.mem_support_iff_exists_getVert.mp hzp
            rcases Nat.eq_zero_or_pos i with rfl | hipos
            · rw [Walk.getVert_zero] at hiz; exact Or.inl (hiz ▸ hu)
            · rcases eq_or_lt_of_le (show i ≤ t + 1 by omega) with rfl | hilt
              · rw [← hplen, Walk.getVert_length] at hiz; exact Or.inl (hiz ▸ hv)
              · exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hipos, by omega⟩, hiz⟩)
        · rintro (hzH | hzI)
          · exact Or.inl hzH
          · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hzI; exact Or.inr (p.getVert_mem_support i)
      have hI_card : I.card = t := by
        rw [Finset.card_image_of_injOn, Nat.card_Icc]
        · omega
        · intro i hi j hj hij
          rw [Finset.coe_Icc, Set.mem_Icc] at hi hj; exact hp_inj i j (by omega) (by omega) hij
      have harc_card : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ t → (arcV a b).card = b + 1 - a := by
        intro a b _ _ hb; rw [Finset.card_image_of_injOn, Nat.card_Icc]
        intro i hi j hj hij
        rw [Finset.coe_Icc, Set.mem_Icc] at hi hj; exact hp_inj i j (by omega) (by omega) hij
      have hK_card : Nat.card K.verts = n + t := by
        rw [hK_verts, Nat.card_congr (Equiv.Set.union hdisj_HI), Nat.card_sum]; simp [n, hI_card]
      let liftK (S : Finset V) : Finset K.verts := Finset.univ.filter (fun z : K.verts ↦ z.val ∈ S)
      let S_V : Finset H.verts → Finset V := Finset.map (Function.Embedding.subtype _)
      have hSV_inj : Function.Injective S_V := Finset.map_injective (Function.Embedding.subtype _)
      have hSV_sub : ∀ S : Finset H.verts, (S_V S : Set V) ⊆ H.verts := fun S z hz ↦ by
        obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hz); exact w.property
      have hmem_lift : ∀ {A : Finset V} {z : K.verts}, z ∈ liftK A ↔ z.val ∈ A := by
        intro A z; simp [liftK]
      have hlift_eq_iff : ∀ {A₁ A₂ : Finset V}, liftK A₁ = liftK A₂ →
          (A₁ : Set V) ⊆ K.verts → (A₂ : Set V) ⊆ K.verts → A₁ = A₂ := by
        intro A₁ A₂ heq h1 h2; ext z
        exact ⟨fun hz ↦ hmem_lift.mp (heq ▸ (hmem_lift.mpr hz : (⟨z, h1 hz⟩ : K.verts) ∈ liftK A₁)),
          fun hz ↦ hmem_lift.mp (heq.symm ▸ (hmem_lift.mpr hz : (⟨z, h2 hz⟩ : K.verts) ∈ liftK A₂))⟩
      have hsub_union : ∀ {A B : Finset V}, (A : Set V) ⊆ K.verts → (B : Set V) ⊆ K.verts →
          ((A ∪ B : Finset V) : Set V) ⊆ K.verts := fun hA hB ↦ by
        rw [Finset.coe_union]; exact Set.union_subset hA hB
      have hconn_lift_H : ∀ S ∈ connectedSets H.coe, liftK (S_V S) ∈ connectedSets K.coe := by
        intro S hS; rw [mem_connectedSets] at hS ⊢
        let f : H.coe.induce (S : Set H.verts) →g
            K.coe.induce (liftK (S_V S) : Set K.verts) :=
          { toFun x := ⟨⟨x.val.val, hHK.1 x.val.property⟩, by simp [liftK, S_V]⟩, map_rel' h :=
              hHK.2 h }
        refine connected_of_hom_surjective f (fun ⟨y, hy⟩ ↦ ?_) hS
        simp only [liftK, S_V, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, Function.Embedding.coe_subtype] at hy
        obtain ⟨x, hxS, hxy⟩ := hy; exact ⟨⟨x, hxS⟩, Subtype.ext (Subtype.ext hxy)⟩
      have hconn_lift_arc : ∀ {a b : ℕ}, a ≤ b → b ≤ t + 1 →
          liftK (arcV a b) ∈ connectedSets K.coe := by
        intro a b hab hb; rw [mem_connectedSets]
        have hcoe : (liftK (arcV a b) : Set K.verts) =
            {z : K.verts | ∃ i, a ≤ i ∧ i ≤ b ∧ p.getVert i = z.val} := by
          ext z; simp [liftK, arcV, and_assoc]
        exact hcoe ▸ connected_induce_walk_interval p hpK hab (hplen ▸ hb)
      have hconn_union_K : ∀ {A B : Finset V}, (A : Set V) ⊆ K.verts →
          liftK A ∈ connectedSets K.coe → liftK B ∈ connectedSets K.coe →
          (A ∩ B).Nonempty → liftK (A ∪ B) ∈ connectedSets K.coe := by
        intro A B hAK hA hB ⟨z, hz⟩
        obtain ⟨hzA, hzB⟩ := Finset.mem_inter.mp hz; rw [mem_connectedSets] at hA hB ⊢
        have hcoe : (liftK (A ∪ B) : Set K.verts) =
            (liftK A : Set K.verts) ∪ (liftK B : Set K.verts) := by ext w; simp [liftK]
        exact hcoe ▸ induce_union_connected hA.preconnected hB.preconnected
          ⟨⟨z, hAK hzA⟩, by simp [liftK, hzA], by simp [liftK, hzB]⟩
      have harc_zero : ∀ {S : Finset V}, u ∈ S → ∀ k, S ∪ arcV 1 k = S ∪ arcV 0 k := by
        intro S huS k; ext z
        simp only [Finset.mem_union, arcV, Finset.mem_image, Finset.mem_Icc]
        refine ⟨fun h ↦ h.elim Or.inl fun ⟨j, hj, hjz⟩ ↦ Or.inr ⟨j, ⟨by omega, hj.2⟩, hjz⟩,
          fun h ↦ h.elim Or.inl fun ⟨j, hj, hjz⟩ ↦ ?_⟩
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · rw [Walk.getVert_zero] at hjz; exact Or.inl (hjz ▸ huS)
        · exact Or.inr ⟨j, ⟨hjpos, hj.2⟩, hjz⟩
      have harc_end : ∀ {S : Finset V}, v ∈ S → ∀ a, S ∪ arcV a t = S ∪ arcV a (t + 1) := by
        intro S hvS a; ext z
        simp only [Finset.mem_union, arcV, Finset.mem_image, Finset.mem_Icc]
        refine ⟨fun h ↦ h.elim Or.inl fun ⟨j, hj, hjz⟩ ↦ Or.inr ⟨j, ⟨hj.1, by omega⟩, hjz⟩,
          fun h ↦ h.elim Or.inl fun ⟨j, hj, hjz⟩ ↦ ?_⟩
        rcases eq_or_lt_of_le hj.2 with rfl | hjlt
        · rw [← hplen, Walk.getVert_length] at hjz; exact Or.inl (hjz ▸ hvS)
        · exact Or.inr ⟨j, ⟨hj.1, by omega⟩, hjz⟩
      have hconn_pref : ∀ {S : Finset V}, u ∈ S → (S : Set V) ⊆ K.verts →
          liftK S ∈ connectedSets K.coe → ∀ {k : ℕ}, k ≤ t →
          liftK (S ∪ arcV 1 k) ∈ connectedSets K.coe := by
        intro S huS hSK hS k hk; rw [harc_zero huS k]
        exact hconn_union_K hSK hS (hconn_lift_arc (by omega) (by omega))
          ⟨u, Finset.mem_inter.mpr ⟨huS,
            Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, p.getVert_zero⟩⟩⟩
      have hconn_suff : ∀ {S : Finset V}, v ∈ S → (S : Set V) ⊆ K.verts →
          liftK S ∈ connectedSets K.coe → ∀ {a : ℕ}, a ≤ t + 1 →
          liftK (S ∪ arcV a t) ∈ connectedSets K.coe := by
        intro S hvS hSK hS a ha; rw [harc_end hvS a]
        exact hconn_union_K hSK hS (hconn_lift_arc ha le_rfl)
          ⟨v, Finset.mem_inter.mpr ⟨hvS, Finset.mem_image.mpr
            ⟨t + 1, Finset.mem_Icc.mpr ⟨ha, le_rfl⟩, hplen ▸ p.getVert_length⟩⟩⟩
      let uH : H.verts := ⟨u, hu⟩
      let vH : H.verts := ⟨v, hv⟩
      have huvH : uH ≠ vH := fun h ↦ huv (congrArg Subtype.val h)
      let T₂ := (Finset.Icc 1 t ×ˢ Finset.Icc 1 t).filter fun q : ℕ × ℕ ↦ q.1 ≤ q.2
      let T₆ := (Finset.Icc 1 t ×ˢ Finset.Icc 1 t).filter fun q : ℕ × ℕ ↦ q.1 + q.2 < t
      let F₀ := (connectedSets H.coe).image fun S ↦ liftK (S_V S)
      let F₁ := T₂.image fun q ↦ liftK (arcV q.1 q.2)
      let F₂ := (rootedConnectedSets H.coe uH ×ˢ Finset.Ico 1 t).image
        fun q ↦ liftK (S_V q.1 ∪ arcV 1 q.2)
      let F₃ := (rootedConnectedSets H.coe vH ×ˢ Finset.Ico 1 t).image
        fun q ↦ liftK (S_V q.1 ∪ arcV (t + 1 - q.2) t)
      let F₄ := ((connectedSets H.coe).filter fun S ↦ uH ∈ S ∨ vH ∈ S).image
        fun S ↦ liftK (S_V S ∪ I)
      let F₅ := (((connectedSets H.coe).filter fun S ↦ uH ∈ S ∧ vH ∈ S) ×ˢ T₆).image
        fun q ↦ liftK (S_V q.1 ∪ (arcV 1 q.2.1 ∪ arcV (t + 1 - q.2.2) t))
      let x₁ := p.getVert 1
      let xt := p.getVert t
      have hx₁_I : x₁ ∈ I := Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, ht1⟩, rfl⟩
      have hxt_I : xt ∈ I := Finset.mem_image.mpr ⟨t, Finset.mem_Icc.mpr ⟨ht1, le_rfl⟩, rfl⟩
      let x₁K : K.verts := ⟨x₁, harcV_sub (by omega) hx₁_I⟩
      let xtK : K.verts := ⟨xt, harcV_sub (by omega) hxt_I⟩
      let IK : Finset K.verts := liftK I
      let tag (U : Finset K.verts) : Fin 6 :=
        if ∃ z ∈ U, z.val ∈ H.verts then
          if x₁K ∉ U ∧ xtK ∉ U then 0
          else if x₁K ∈ U ∧ xtK ∉ U then 2
          else if x₁K ∉ U ∧ xtK ∈ U then 3
          else if IK ⊆ U then 4 else 5
        else 1
      let F : Fin 6 → Finset (Finset K.verts) := fun i ↦
        match i with | 0 => F₀ | 1 => F₁ | 2 => F₂ | 3 => F₃ | 4 => F₄ | 5 => F₅
      have harc_mem_iff : ∀ {a b i : ℕ}, 1 ≤ a → b ≤ t → 1 ≤ i → i ≤ t →
          (p.getVert i ∈ arcV a b ↔ a ≤ i ∧ i ≤ b) := by
        intro a b i _ hb _ hit
        simp only [arcV, Finset.mem_image, Finset.mem_Icc]
        exact ⟨fun ⟨j, hj, hj_eq⟩ ↦ (hp_inj j i (by omega) (by omega) hj_eq) ▸ hj,
          fun hi ↦ ⟨i, hi, rfl⟩⟩
      have hF_mem : ∀ i : Fin 6, ∀ U ∈ F i, U ∈ connectedSets K.coe ∧ tag U = i := by
        intro i U hU
        fin_cases i <;> dsimp only at hU
        · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hU
          obtain ⟨z, hz⟩ := nonempty_of_mem_connectedSets hS
          have hex : ∃ w ∈ liftK (S_V S), w.val ∈ H.verts :=
            ⟨⟨z.val, hHK.1 z.property⟩, hmem_lift.mpr (Finset.mem_map_of_mem _ hz), z.property⟩
          have hx₁ : x₁K ∉ liftK (S_V S) := fun hm ↦
            hI_notH x₁ hx₁_I (hSV_sub S (hmem_lift.mp hm))
          have hxt : xtK ∉ liftK (S_V S) := fun hm ↦
            hI_notH xt hxt_I (hSV_sub S (hmem_lift.mp hm))
          refine ⟨hconn_lift_H S hS, ?_⟩
          change tag (liftK (S_V S)) = 0
          dsimp only [tag]
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hex).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h ⟨hx₁, hxt⟩).elim)]
        · obtain ⟨⟨a, b⟩, hq, rfl⟩ := Finset.mem_image.mp hU
          simp only [T₂, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
          have hnoH : ¬∃ w ∈ liftK (arcV a b), w.val ∈ H.verts := fun ⟨w, hw, hwH⟩ ↦
            hI_notH w.val (harcV_sub_I hq.1.1.1 hq.1.2.2 (hmem_lift.mp hw)) hwH
          refine ⟨hconn_lift_arc hq.2 (by omega), ?_⟩
          change tag (liftK (arcV a b)) = 1
          dsimp only [tag]; rw [ite_eq_right_iff.mpr (fun h ↦ (hnoH h).elim)]
        · obtain ⟨⟨S, k⟩, hq, rfl⟩ := Finset.mem_image.mp hU
          simp only [Finset.mem_product, Finset.mem_Ico] at hq
          have huS : u ∈ S_V S := Finset.mem_map.mpr
            ⟨uH, (mem_rootedConnectedSets.mp hq.1).2, rfl⟩
          have hkt : k ≤ t := by omega
          have hconnU := hconn_pref huS ((hSV_sub S).trans hHK.1)
            (hconn_lift_H S (mem_rootedConnectedSets_iff_mem_connectedSets.mp hq.1).1) hkt
          have hex : ∃ w ∈ liftK (S_V S ∪ arcV 1 k), w.val ∈ H.verts :=
            ⟨⟨u, hHK.1 hu⟩, hmem_lift.mpr (Finset.mem_union_left _ huS), hu⟩
          have hx₁ : x₁K ∈ liftK (S_V S ∪ arcV 1 k) := by
            rw [hmem_lift, Finset.mem_union, harc_mem_iff le_rfl hkt le_rfl ht1]
            exact Or.inr ⟨le_rfl, hq.2.1⟩
          have hxt : xtK ∉ liftK (S_V S ∪ arcV 1 k) := by
            rw [hmem_lift, Finset.mem_union, harc_mem_iff le_rfl hkt ht1 le_rfl]
            rintro (hxtH | hxt_arc)
            · exact hI_notH xt hxt_I (hSV_sub S hxtH)
            · omega
          refine ⟨hconnU, ?_⟩
          change tag (liftK (S_V S ∪ arcV 1 k)) = 2
          dsimp only [tag]
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hex).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h.1 hx₁).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h ⟨hx₁, hxt⟩).elim)]
        · obtain ⟨⟨S, l⟩, hq, rfl⟩ := Finset.mem_image.mp hU
          simp only [Finset.mem_product, Finset.mem_Ico] at hq
          have hvS : v ∈ S_V S := Finset.mem_map.mpr
            ⟨vH, (mem_rootedConnectedSets.mp hq.1).2, rfl⟩
          have hlt : t + 1 - l ≤ t + 1 := by omega
          have hconnU := hconn_suff hvS ((hSV_sub S).trans hHK.1)
            (hconn_lift_H S (mem_rootedConnectedSets_iff_mem_connectedSets.mp hq.1).1) hlt
          have hex : ∃ w ∈ liftK (S_V S ∪ arcV (t + 1 - l) t), w.val ∈ H.verts :=
            ⟨⟨v, hHK.1 hv⟩, hmem_lift.mpr (Finset.mem_union_left _ hvS), hv⟩
          have hx₁ : x₁K ∉ liftK (S_V S ∪ arcV (t + 1 - l) t) := by
            rw [hmem_lift, Finset.mem_union, harc_mem_iff (by omega) le_rfl le_rfl ht1]
            rintro (hx₁H | hx₁_arc)
            · exact hI_notH x₁ hx₁_I (hSV_sub S hx₁H)
            · omega
          have hxt : xtK ∈ liftK (S_V S ∪ arcV (t + 1 - l) t) := by
            rw [hmem_lift, Finset.mem_union, harc_mem_iff (by omega) le_rfl ht1 le_rfl]
            exact Or.inr ⟨by omega, le_rfl⟩
          refine ⟨hconnU, ?_⟩
          change tag (liftK (S_V S ∪ arcV (t + 1 - l) t)) = 3
          dsimp only [tag]
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hex).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h.2 hxt).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hx₁ h.1).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h ⟨hx₁, hxt⟩).elim)]
        · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hU
          rw [Finset.mem_filter] at hS
          have hconnU : liftK (S_V S ∪ I) ∈ connectedSets K.coe := hS.2.elim
            (fun huS ↦ hconn_pref (Finset.mem_map.mpr ⟨uH, huS, rfl⟩)
              ((hSV_sub S).trans hHK.1) (hconn_lift_H S hS.1) le_rfl)
            (fun hvS ↦ hconn_suff (Finset.mem_map.mpr ⟨vH, hvS, rfl⟩)
              ((hSV_sub S).trans hHK.1) (hconn_lift_H S hS.1) (by omega))
          obtain ⟨z, hz⟩ := nonempty_of_mem_connectedSets hS.1
          have hex : ∃ w ∈ liftK (S_V S ∪ I), w.val ∈ H.verts :=
            ⟨⟨z.val, hHK.1 z.property⟩, hmem_lift.mpr
              (Finset.mem_union_left _ (Finset.mem_map_of_mem _ hz)), z.property⟩
          have hx₁ : x₁K ∈ liftK (S_V S ∪ I) := hmem_lift.mpr (Finset.mem_union_right _ hx₁_I)
          have hxt : xtK ∈ liftK (S_V S ∪ I) := hmem_lift.mpr (Finset.mem_union_right _ hxt_I)
          have hI_sub : IK ⊆ liftK (S_V S ∪ I) := fun w hw ↦
            hmem_lift.mpr (Finset.mem_union_right _ (hmem_lift.mp hw))
          refine ⟨hconnU, ?_⟩
          change tag (liftK (S_V S ∪ I)) = 4
          dsimp only [tag]
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hex).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h.1 hx₁).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h.2 hxt).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h.1 hx₁).elim),
            ite_eq_left_iff.mpr (fun h ↦ (h hI_sub).elim)]
        · obtain ⟨⟨S, ⟨k, l⟩⟩, hq, rfl⟩ := Finset.mem_image.mp hU
          simp only [Finset.mem_product, Finset.mem_filter, T₆, Finset.mem_Icc] at hq
          rcases hq with ⟨⟨hS, huS, hvS⟩, ⟨⟨⟨hk1, _⟩, ⟨hl1, _⟩⟩, hkl⟩⟩
          have huS' : u ∈ S_V S := Finset.mem_map.mpr ⟨uH, huS, rfl⟩
          have hvS' : v ∈ S_V S := Finset.mem_map.mpr ⟨vH, hvS, rfl⟩
          have hconnU : liftK (S_V S ∪ (arcV 1 k ∪ arcV (t + 1 - l) t)) ∈
              connectedSets K.coe := by
            rw [← Finset.union_assoc]
            exact hconn_suff (Finset.mem_union_left _ hvS')
              (hsub_union ((hSV_sub S).trans hHK.1) (harcV_sub (by omega)))
              (hconn_pref huS' ((hSV_sub S).trans hHK.1) (hconn_lift_H S hS) (by omega))
              (by omega)
          have hex : ∃ w ∈ liftK (S_V S ∪ (arcV 1 k ∪ arcV (t + 1 - l) t)), w.val ∈ H.verts :=
            ⟨⟨u, hHK.1 hu⟩, hmem_lift.mpr (Finset.mem_union_left _ huS'), hu⟩
          have hx₁ : x₁K ∈ liftK (S_V S ∪ (arcV 1 k ∪ arcV (t + 1 - l) t)) := by
            rw [hmem_lift, Finset.mem_union, Finset.mem_union,
              harc_mem_iff le_rfl (by omega) le_rfl ht1]
            exact Or.inr (Or.inl ⟨le_rfl, hk1⟩)
          have hxt : xtK ∈ liftK (S_V S ∪ (arcV 1 k ∪ arcV (t + 1 - l) t)) := by
            rw [hmem_lift, Finset.mem_union, Finset.mem_union,
              harc_mem_iff (by omega) le_rfl ht1 le_rfl]
            exact Or.inr (Or.inr ⟨by omega, le_rfl⟩)
          have hI_not : ¬IK ⊆ liftK (S_V S ∪ (arcV 1 k ∪ arcV (t + 1 - l) t)) := by
            intro hsubI
            have hmid_I : p.getVert (k + 1) ∈ I :=
              Finset.mem_image.mpr ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
            have hmid := hmem_lift.mp (hsubI (hmem_lift.mpr hmid_I :
              (⟨p.getVert (k + 1), harcV_sub (by omega) hmid_I⟩ : K.verts) ∈ IK))
            rw [Finset.mem_union, Finset.mem_union,
              harc_mem_iff le_rfl (by omega) (by omega) (by omega),
              harc_mem_iff (by omega) le_rfl (by omega) (by omega)] at hmid
            rcases hmid with hmH | (hm1 | hm2)
            · exact hI_notH _ hmid_I (hSV_sub S hmH)
            · omega
            · omega
          refine ⟨hconnU, ?_⟩
          change tag (liftK (S_V S ∪ (arcV 1 k ∪ arcV (t + 1 - l) t))) = 5
          dsimp only [tag]
          rw [ite_eq_left_iff.mpr (fun h ↦ (h hex).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h.1 hx₁).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h.2 hxt).elim),
            ite_eq_right_iff.mpr (fun h ↦ (h.1 hx₁).elim),
            ite_eq_right_iff.mpr (fun h ↦ (hI_not h).elim)]
      have hsum_le : ∑ i : Fin 6, (F i).card ≤ connectedSetCount K.coe := by
        rw [← Finset.card_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun U hUi hUj ↦
          hij ((hF_mem i U hUi).2.symm.trans (hF_mem j U hUj).2)), connectedSetCount_def]
        refine Finset.card_le_card fun U hU ↦ ?_
        obtain ⟨i, -, hUi⟩ := Finset.mem_biUnion.mp hU
        exact (hF_mem i U hUi).1
      have hF₀ : connectedSetCount H.coe ≤ (F 0).card := by
        dsimp [F, F₀]
        rw [Finset.card_image_of_injOn, connectedSetCount_def]
        intro S₁ _ S₂ _ heq
        exact hSV_inj (hlift_eq_iff heq ((hSV_sub S₁).trans hHK.1) ((hSV_sub S₂).trans hHK.1))
      have hF₁ : T₂.card = (F 1).card := by
        dsimp [F, F₁]; rw [Finset.card_image_of_injOn]
        rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
        simp only [Finset.mem_coe, T₂, Finset.mem_filter, Finset.mem_product,
          Finset.mem_Icc] at h1 h2
        have hproj := hlift_eq_iff heq (harcV_sub (by omega)) (harcV_sub (by omega))
        have hlen_eq : (arcV a₁ b₁).card = (arcV a₂ b₂).card := congrArg Finset.card hproj
        rw [harc_card h1.1.1.1 h1.2 h1.1.2.2, harc_card h2.1.1.1 h2.2 h2.1.2.2] at hlen_eq
        have ha₁_mem : p.getVert a₁ ∈ arcV a₂ b₂ := by
          rw [← hproj, harc_mem_iff h1.1.1.1 h1.1.2.2 h1.1.1.1 h1.1.1.2]; exact ⟨le_rfl, h1.2⟩
        have ha₂_mem : p.getVert a₂ ∈ arcV a₁ b₁ := by
          rw [hproj, harc_mem_iff h2.1.1.1 h2.1.2.2 h2.1.1.1 h2.1.1.2]; exact ⟨le_rfl, h2.2⟩
        rw [harc_mem_iff h2.1.1.1 h2.1.2.2 h1.1.1.1 h1.1.1.2] at ha₁_mem
        rw [harc_mem_iff h1.1.1.1 h1.1.2.2 h2.1.1.1 h2.1.1.2] at ha₂_mem
        exact Prod.ext (by omega) (by omega)
      have hF₂ : (n + 1) * (t - 1) ≤ (F 2).card := by
        dsimp [F, F₂]; rw [Finset.card_image_of_injOn]
        · rw [Finset.card_product, ← rootedConnectedSetCount_def, Nat.card_Ico]
          have hr := card_add_one_le_rootedConnectedSetCount_of_isVertexConnected_two hH uH
          rw [hn_eq] at hr; exact Nat.mul_le_mul_right (t - 1) hr
        · rintro ⟨S₁, k₁⟩ h1 ⟨S₂, k₂⟩ h2 heq
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico] at h1 h2
          have hproj := hlift_eq_iff heq (hsub_union ((hSV_sub S₁).trans hHK.1)
            (harcV_sub (by omega))) (hsub_union ((hSV_sub S₂).trans hHK.1) (harcV_sub (by omega)))
          obtain ⟨hS, harc_eq⟩ := finset_eq_of_union_eq_of_disjoint hdisj_HI
            (hSV_sub S₁) (hSV_sub S₂) (harcV_sub_I le_rfl (by omega))
            (harcV_sub_I le_rfl (by omega)) hproj
          have hc := congrArg Finset.card harc_eq
          rw [harc_card le_rfl h1.2.1 (by omega), harc_card le_rfl h2.2.1 (by omega)] at hc
          exact Prod.ext (hSV_inj hS) (by omega)
      have hF₃ : (n + 1) * (t - 1) ≤ (F 3).card := by
        dsimp [F, F₃]; rw [Finset.card_image_of_injOn]
        · rw [Finset.card_product, ← rootedConnectedSetCount_def, Nat.card_Ico]
          have hr := card_add_one_le_rootedConnectedSetCount_of_isVertexConnected_two hH vH
          rw [hn_eq] at hr; exact Nat.mul_le_mul_right (t - 1) hr
        · rintro ⟨S₁, l₁⟩ h1 ⟨S₂, l₂⟩ h2 heq
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico] at h1 h2
          have hproj := hlift_eq_iff heq (hsub_union ((hSV_sub S₁).trans hHK.1)
            (harcV_sub (by omega))) (hsub_union ((hSV_sub S₂).trans hHK.1) (harcV_sub (by omega)))
          obtain ⟨hS, harc_eq⟩ := finset_eq_of_union_eq_of_disjoint hdisj_HI
            (hSV_sub S₁) (hSV_sub S₂) (harcV_sub_I (by omega) le_rfl)
            (harcV_sub_I (by omega) le_rfl) hproj
          have hc := congrArg Finset.card harc_eq
          rw [harc_card (by omega) (by omega) le_rfl,
            harc_card (by omega) (by omega) le_rfl] at hc
          exact Prod.ext (hSV_inj hS) (by omega)
      have hF₄ : 2 * n ≤ (F 4).card := by
        dsimp [F, F₄]; rw [Finset.card_image_of_injOn]
        · have hu_notv := card_sub_one_le_card_rooted_filter_notMem hH huvH
          have hv_notu := card_sub_one_le_card_rooted_filter_notMem hH huvH.symm
          have huv_both := two_le_card_rooted_filter_mem hH huvH
          rw [hn_eq] at hu_notv hv_notu
          let A_u := (rootedConnectedSets H.coe uH).filter (vH ∉ ·)
          let A_v := (rootedConnectedSets H.coe vH).filter (uH ∉ ·)
          let A_uv := (rootedConnectedSets H.coe uH).filter (vH ∈ ·)
          have hdisj1 : Disjoint A_u A_v := Finset.disjoint_left.mpr fun S h1 h2 ↦
            (Finset.mem_filter.mp h2).2 (mem_rootedConnectedSets.mp (Finset.mem_filter.mp h1).1).2
          have hdisj2 : Disjoint (A_u ∪ A_v) A_uv := Finset.disjoint_left.mpr fun S h1 h2 ↦
            (Finset.mem_union.mp h1).elim
              (fun h1' ↦ (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2).2)
              (fun h1' ↦ (Finset.mem_filter.mp h1').2
                (mem_rootedConnectedSets.mp (Finset.mem_filter.mp h2).1).2)
          have hsub_tar : A_u ∪ A_v ∪ A_uv ⊆
              (connectedSets H.coe).filter (fun S ↦ uH ∈ S ∨ vH ∈ S) := by
            intro S hS; rw [Finset.mem_filter]
            rcases Finset.mem_union.mp hS with h1 | h2
            · rcases Finset.mem_union.mp h1 with hu1 | hv1
              · have hm := mem_rootedConnectedSets_iff_mem_connectedSets.mp
                  (Finset.mem_filter.mp hu1).1; exact ⟨hm.1, Or.inl hm.2⟩
              · have hm := mem_rootedConnectedSets_iff_mem_connectedSets.mp
                  (Finset.mem_filter.mp hv1).1; exact ⟨hm.1, Or.inr hm.2⟩
            · have hm := mem_rootedConnectedSets_iff_mem_connectedSets.mp
                (Finset.mem_filter.mp h2).1; exact ⟨hm.1, Or.inl hm.2⟩
          have hc_le := Finset.card_le_card hsub_tar
          rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at hc_le
          dsimp only [A_u, A_v, A_uv] at hc_le; omega
        · intro S₁ _ S₂ _ heq
          have hproj := hlift_eq_iff heq (hsub_union ((hSV_sub S₁).trans hHK.1)
            (harcV_sub (by omega))) (hsub_union ((hSV_sub S₂).trans hHK.1) (harcV_sub (by omega)))
          exact hSV_inj (finset_eq_of_union_eq_of_disjoint hdisj_HI
            (hSV_sub S₁) (hSV_sub S₂) Set.Subset.rfl Set.Subset.rfl hproj).1
      have hF₅ : 2 * T₆.card ≤ (F 5).card := by
        dsimp [F, F₅]; rw [Finset.card_image_of_injOn]
        · rw [Finset.card_product]
          have huv_both := two_le_card_rooted_filter_mem hH huvH
          have hsub_both : (rootedConnectedSets H.coe uH).filter (vH ∈ ·) ⊆
              (connectedSets H.coe).filter (fun S ↦ uH ∈ S ∧ vH ∈ S) := fun S hS ↦ by
            rw [Finset.mem_filter] at hS ⊢
            have hm := mem_rootedConnectedSets_iff_mem_connectedSets.mp hS.1
            exact ⟨hm.1, hm.2, hS.2⟩
          exact Nat.mul_le_mul_right _ (huv_both.trans (Finset.card_le_card hsub_both))
        · rintro ⟨S₁, ⟨k₁, l₁⟩⟩ h1 ⟨S₂, ⟨k₂, l₂⟩⟩ h2 heq
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, T₆,
            Finset.mem_Icc] at h1 h2
          rcases h1 with ⟨-, ⟨⟨⟨hk1, _⟩, ⟨hl1, _⟩⟩, hkl1⟩⟩
          rcases h2 with ⟨-, ⟨⟨⟨hk2, _⟩, ⟨hl2, _⟩⟩, hkl2⟩⟩
          have hB1 : ((arcV 1 k₁ ∪ arcV (t + 1 - l₁) t : Finset V) : Set V) ⊆ (I : Set V) := by
            rw [Finset.coe_union]
            exact Set.union_subset (harcV_sub_I le_rfl (by omega)) (harcV_sub_I (by omega) le_rfl)
          have hB2 : ((arcV 1 k₂ ∪ arcV (t + 1 - l₂) t : Finset V) : Set V) ⊆ (I : Set V) := by
            rw [Finset.coe_union]
            exact Set.union_subset (harcV_sub_I le_rfl (by omega)) (harcV_sub_I (by omega) le_rfl)
          have hproj := hlift_eq_iff heq (hsub_union ((hSV_sub S₁).trans hHK.1)
            (hB1.trans (harcV_sub (by omega)))) (hsub_union ((hSV_sub S₂).trans hHK.1)
            (hB2.trans (harcV_sub (by omega))))
          obtain ⟨hS, hI_eq⟩ := finset_eq_of_union_eq_of_disjoint hdisj_HI
            (hSV_sub S₁) (hSV_sub S₂) hB1 hB2 hproj
          have hk_le : ∀ {a b c d : ℕ}, 1 ≤ a → a + b < t → c + d < t →
              arcV 1 a ∪ arcV (t + 1 - b) t = arcV 1 c ∪ arcV (t + 1 - d) t → a ≤ c := by
            intro a b c d _ hab hcd hEq; by_contra hlt
            have hmem : p.getVert (c + 1) ∈ arcV 1 c ∪ arcV (t + 1 - d) t := by
              rw [← hEq, Finset.mem_union, harc_mem_iff le_rfl (by omega) (by omega) (by omega)]
              exact Or.inl ⟨by omega, by omega⟩
            rw [Finset.mem_union, harc_mem_iff le_rfl (by omega) (by omega) (by omega),
              harc_mem_iff (by omega) le_rfl (by omega) (by omega)] at hmem; omega
          have hk_eq : k₁ = k₂ := le_antisymm
            (hk_le hk1 hkl1 hkl2 hI_eq) (hk_le hk2 hkl2 hkl1 hI_eq.symm)
          have hdisj_arc : ∀ {a b : ℕ}, a + b < t → Disjoint (arcV 1 a) (arcV (t + 1 - b) t) :=
            fun hab ↦ Finset.disjoint_left.mpr fun z h1z h2z ↦ by
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h1z; rw [Finset.mem_Icc] at hj
              rw [harc_mem_iff (by omega) le_rfl (by omega) (by omega)] at h2z; omega
          have hcard_I := congrArg Finset.card hI_eq
          rw [Finset.card_union_of_disjoint (hdisj_arc hkl1),
            Finset.card_union_of_disjoint (hdisj_arc hkl2), harc_card le_rfl hk1 (by omega),
            harc_card le_rfl hk2 (by omega), harc_card (by omega) (by omega) le_rfl,
            harc_card (by omega) (by omega) le_rfl] at hcard_I
          have hl_eq : l₁ = l₂ := by omega
          exact Prod.ext (hSV_inj hS) (Prod.ext hk_eq hl_eq)
      have h2F₁ : (F 1).card * 2 = (t + 1) * t := by
        rw [← hF₁]; exact card_Icc_filter_le_mul_two t
      have h2T₆ : T₆.card * 2 = (t - 1) * (t - 2) := card_Icc_filter_add_lt_mul_two t
      rw [Fin.sum_univ_six] at hsum_le
      have hsum2 : 2 * connectedSetCount H.coe + (t + 1) * t +
          4 * ((n + 1) * (t - 1)) + 4 * n + (t - 1) * (t - 2) ≤
          2 * connectedSetCount K.coe := by
        linarith [hF₀, hF₂, hF₃, hF₄, hF₅, h2F₁, h2T₆]
      rw [hK_card]
      exact open_ear_arith_bound ht1 hcard hsum2

private lemma exists_cycle_of_earStart_isCycle {V : Type*} {G : SimpleGraph V}
    {K : G.Subgraph} (s : G.EarStart K) (hs : s.IsCycle) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ K = c.toSubgraph := by
  cases s with
  | vertex v => exact ((EarStart.isCycle_vertex v).mp hs).elim
  | cycle c hc => exact ⟨_, c, hc, rfl⟩

private noncomputable def subgraphCoeIsoOfEq {V : Type*} {G : SimpleGraph V} {H K : G.Subgraph}
    (h : H = K) : H.coe ≃g K.coe where
  toFun x := ⟨x.val, h ▸ x.property⟩
  invFun y := ⟨y.val, h.symm ▸ y.property⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := by subst h; intro _ _; rfl

private lemma open_earDecomposition_connectedSetCount_spec {V : Type*} [Fintype V]
    {G : SimpleGraph V} (d : G.EarDecomposition (⊤ : G.Subgraph)) (hd : d.IsOpen) :
    (Fintype.card V) ^ 2 - Fintype.card V + 1 ≤ connectedSetCount G ∧
      (0 < d.length → (Fintype.card V) ^ 2 - Fintype.card V + 1 < connectedSetCount G) ∧
      (d.length = 0 → Nonempty (G ≃g cycleGraph (Fintype.card V))) := by
  classical
  obtain ⟨u, c, hc, hinit_eq⟩ := exists_cycle_of_earStart_isCycle d.start hd.start_isCycle
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hbase_count : (Nat.card (d.subgraphAfter 0).verts) ^ 2 - Nat.card (d.subgraphAfter 0).verts +
      1 = connectedSetCount (d.subgraphAfter 0).coe := by
    let φ : cycleGraph c.length ≃g (d.subgraphAfter 0).coe :=
      (Walk.IsCycle.cycleGraphIsoToSubgraph hc).trans (subgraphCoeIsoOfEq hinit_eq.symm)
    rw [show Nat.card (d.subgraphAfter 0).verts = c.length from by
      rw [← Nat.card_fin c.length]; exact Nat.card_congr φ.toEquiv.symm,
      ← Iso.connectedSetCount_eq φ, connectedSetCount_cycleGraph c.length (by omega)]
  have hind : ∀ k : Fin (d.length + 1),
      (Nat.card (d.subgraphAfter k).verts) ^ 2 - Nat.card (d.subgraphAfter k).verts + 1 ≤
        connectedSetCount (d.subgraphAfter k).coe ∧
      (0 < k.val →
        (Nat.card (d.subgraphAfter k).verts) ^ 2 - Nat.card (d.subgraphAfter k).verts + 1 <
          connectedSetCount (d.subgraphAfter k).coe) := by
    intro k
    refine Fin.induction ⟨hbase_count.le, fun h ↦ (Nat.lt_irrefl 0 h).elim⟩ (fun i ih ↦ ?_) k
    have hlt := lt_connectedSetCount_adjoin_of_isOpen_ear
      (hd.isVertexConnected_two_subgraphAfter i.castSucc) ih.1 (hd.earAt_kind_eq_open i)
    let ψ : (d.earAt i).adjoin.coe ≃g (d.subgraphAfter i.succ).coe :=
      subgraphCoeIsoOfEq (d.subgraphAfter_succ i).symm
    rw [Nat.card_congr ψ.toEquiv, Iso.connectedSetCount_eq ψ] at hlt
    exact ⟨hlt.le, fun _ ↦ hlt⟩
  have hlast := hind (Fin.last d.length)
  let θ : (d.subgraphAfter (Fin.last d.length)).coe ≃g G :=
    (subgraphCoeIsoOfEq d.subgraphAfter_last).trans Subgraph.topIso
  rw [show Nat.card (d.subgraphAfter (Fin.last d.length)).verts = Fintype.card V from by
    rw [← Nat.card_eq_fintype_card]; exact Nat.card_congr θ.toEquiv,
    Iso.connectedSetCount_eq θ] at hlast
  refine ⟨hlast.1, fun hpos ↦ hlast.2 (by simpa using hpos), fun hlen0 ↦ ?_⟩
  have htop_c : (⊤ : G.Subgraph) = c.toSubgraph := by
    rw [← d.subgraphAfter_last, show Fin.last d.length = 0 from Fin.ext (by simp [hlen0]), hinit_eq]
  let iso : G ≃g cycleGraph c.length :=
    (Subgraph.topIso.symm.trans (subgraphCoeIsoOfEq htop_c)).trans
      (Walk.IsCycle.cycleGraphIsoToSubgraph hc).symm
  have hlen_V : c.length = Fintype.card V := by
    rw [← Fintype.card_fin c.length]; exact (Fintype.card_congr iso.toEquiv).symm
  exact ⟨hlen_V ▸ iso⟩

/-- Every finite `2`-vertex-connected simple graph `G` has at least `|V| ^ 2 - |V| + 1` connected
vertex sets (Dossou-Olory 2019). -/
theorem connectedSetCount_ge_cycleGraph_of_isVertexConnected_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsVertexConnected 2) :
    (Fintype.card V) ^ 2 - Fintype.card V + 1 ≤ connectedSetCount G := by
  obtain ⟨d, hd⟩ := isVertexConnected_two_iff_exists_isOpen_earDecomposition.mp hG
  exact (open_earDecomposition_connectedSetCount_spec d hd).1

/-- A finite `2`-vertex-connected simple graph `G` achieves the minimum connected vertex set count
`|V| ^ 2 - |V| + 1` if and only if `G` is isomorphic to `cycleGraph |V|` (Dossou-Olory 2019). -/
theorem connectedSetCount_eq_cycleGraph_iff_of_isVertexConnected_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsVertexConnected 2) :
    connectedSetCount G = (Fintype.card V) ^ 2 - Fintype.card V + 1 ↔
      Nonempty (G ≃g cycleGraph (Fintype.card V)) := by
  refine ⟨fun heq ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩
  · obtain ⟨d, hd⟩ := isVertexConnected_two_iff_exists_isOpen_earDecomposition.mp hG
    have hspec := open_earDecomposition_connectedSetCount_spec d hd
    by_contra hne
    have hpos : 0 < d.length := Nat.pos_of_ne_zero fun h0 ↦ hne (hspec.2.2 h0)
    have hlt := hspec.2.1 hpos
    omega
  · have hc := hG.add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at hc
    rw [Iso.connectedSetCount_eq φ, connectedSetCount_cycleGraph (Fintype.card V) (by omega)]

/-! ### 3. Concrete Witnesses -/

/-- `cycleGraph 4` has `13` connected vertex sets (`4 ^ 2 - 4 + 1 = 13`). -/
theorem connectedSetCount_cycleGraph_four : connectedSetCount (cycleGraph 4) = 13 := by
  rw [connectedSetCount_cycleGraph 4 (by omega)]; norm_num

/-- Every vertex of `cycleGraph 4` belongs to `7` connected vertex sets (`1 + 4.choose 2 = 7`). -/
theorem rootedConnectedSetCount_cycleGraph_four (v : Fin 4) :
    rootedConnectedSetCount (cycleGraph 4) v = 7 := by
  rw [rootedConnectedSetCount_cycleGraph 4 (by omega) v]; decide

/-- `cycleGraph 4` is `2`-vertex-connected. -/
theorem isVertexConnected_two_cycleGraph_fin_four : (cycleGraph 4).IsVertexConnected 2 :=
  isVertexConnected_two_cycleGraph (by omega)

/-- The complete graph `K_4` on `Fin 4` has `15` connected vertex sets. -/
theorem connectedSetCount_top_fin_four : connectedSetCount (⊤ : SimpleGraph (Fin 4)) = 15 := by
  rw [connectedSetCount_top, Fintype.card_fin]; norm_num

/-- The complete graph `K_4` on `Fin 4` is `2`-vertex-connected. -/
theorem isVertexConnected_two_top_fin_four : (⊤ : SimpleGraph (Fin 4)).IsVertexConnected 2 := by
  rw [isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_num

/-- `cycleGraph 4` strictly minimizes `connectedSetCount` relative to `K_4` among
`2`-vertex-connected `4`-vertex graphs (`13 < 15`). -/
theorem connectedSetCount_cycleGraph_four_lt_top_fin_four :
    connectedSetCount (cycleGraph 4) < connectedSetCount (⊤ : SimpleGraph (Fin 4)) := by
  rw [connectedSetCount_cycleGraph_four, connectedSetCount_top_fin_four]; omega

end TwoConnectedBounds

end PaperLib.SimpleGraph
