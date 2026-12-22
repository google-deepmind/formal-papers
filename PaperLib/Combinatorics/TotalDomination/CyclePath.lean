module

public import PaperLib.Combinatorics.TotalDomination.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Total Domination Numbers of Cycles and Paths

Exact evaluation of the total domination number $\gamma_t(C_n)$ ($n \ge 3$) and $\gamma_t(P_n)$
($n \ge 2$) on Mathlib's `SimpleGraph.cycleGraph` and `SimpleGraph.pathGraph`:
$n / 2$ when $4 \mid n$, and $\lfloor n / 2 \rfloor + 1$ otherwise.

## Main declarations

- `SimpleGraph.hasNoIsolatedVertices_cycleGraph`, `SimpleGraph.hasNoIsolatedVertices_pathGraph`:
  cycles and paths on at least two vertices have no isolated vertices.
- `SimpleGraph.totalDominationNumber_cycleGraph_le_pathGraph`: $\gamma_t(C_n) \le \gamma_t(P_n)$.
- `SimpleGraph.totalDominationNumber_pathGraph_le`: upper bound via explicit block construction.
- `SimpleGraph.le_totalDominationNumber_cycleGraph`: lower bound via double counting and a
  1-regular handshaking parity obstruction when $n \equiv 2 \pmod 4$.
- `SimpleGraph.totalDominationNumber_cycleGraph`, `SimpleGraph.totalDominationNumber_pathGraph`:
  exact closed-form formulas for $\gamma_t(C_n)$ ($n \ge 3$) and $\gamma_t(P_n)$ ($n \ge 2$).
- `SimpleGraph.totalDominationNumber_cycleGraph_le`,
  `SimpleGraph.totalDominationNumber_cycleGraph_four_mul`,
  `SimpleGraph.totalDominationNumber_pathGraph_four_mul`,
  `SimpleGraph.totalDominationNumber_cycleGraph_four`,
  `SimpleGraph.totalDominationNumber_cycleGraph_five`: upper bound, $4m$-multiples, and
  concrete witnesses.

## References

* Maryam Atapour, Nasrin Soltankhah, *On total dominating sets in graphs*, arXiv:0810.4667
  (2008) (source licensed under CC-PDDC).
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Isolate-Freeness and Spanning Comparison -/

section BasicCyclePath

/-- Every cycle graph on at least two vertices has no isolated vertices. -/
lemma hasNoIsolatedVertices_cycleGraph {n : ℕ} (hn : 2 ≤ n) :
    (cycleGraph n).HasNoIsolatedVertices := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  intro v
  refine ⟨v + 1, ?_⟩
  rw [cycleGraph_adj]
  exact Or.inr (add_sub_cancel_left v 1)

/-- Every path graph on at least two vertices has no isolated vertices. -/
lemma hasNoIsolatedVertices_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).HasNoIsolatedVertices := by
  intro v
  by_cases hlt : v.val + 1 < n
  · refine ⟨⟨v.val + 1, hlt⟩, ?_⟩
    rw [pathGraph_adj]
    exact Or.inl rfl
  · have _hv : 0 < v.val := by omega
    refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
    rw [pathGraph_adj]
    exact Or.inr (by dsimp only; omega)

/-- Because `pathGraph n ≤ cycleGraph n`, $\gamma_t(C_n) \le \gamma_t(P_n)$ for $n \ge 2$. -/
theorem totalDominationNumber_cycleGraph_le_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    totalDominationNumber (cycleGraph n) ≤ totalDominationNumber (pathGraph n) :=
  totalDominationNumber_le_of_le pathGraph_le_cycleGraph (hasNoIsolatedVertices_pathGraph hn)

end BasicCyclePath

/-! ### 2. Upper Bound on Path Graphs -/

section PathUpperBound

private def pathBaseBlock (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val < 4 * k ∧ (i.val % 4 = 1 ∨ i.val % 4 = 2)

private lemma mem_pathBaseBlock_iff {n k : ℕ} (i : Fin n) :
    i ∈ pathBaseBlock n k ↔ i.val < 4 * k ∧ (i.val % 4 = 1 ∨ i.val % 4 = 2) := by
  simp [pathBaseBlock]

private lemma card_pathBaseBlock {n k : ℕ} (hk : 4 * k ≤ n) :
    (pathBaseBlock n k).card = 2 * k := by
  have hcard : (pathBaseBlock n k).card = (Finset.univ : Finset (Fin k × Fin 2)).card := by
    refine Finset.card_bij'
      (fun i hi ↦ (⟨i.val / 4, by
          have hi' := (mem_pathBaseBlock_iff i).mp hi
          omega⟩,
        ⟨i.val % 4 - 1, by
          have hi' := (mem_pathBaseBlock_iff i).mp hi
          omega⟩))
      (fun p _ ↦ ⟨4 * p.1.val + (p.2.val + 1), by
        have h1 := p.1.isLt
        have h2 := p.2.isLt
        omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun p _ ↦ by
        have h1 := p.1.isLt
        have h2 := p.2.isLt
        rw [mem_pathBaseBlock_iff]
        dsimp only
        omega)
      (fun i hi ↦ by
        ext
        have hi' := (mem_pathBaseBlock_iff i).mp hi
        dsimp only
        omega)
      (fun p _ ↦ by
        ext <;> dsimp only
        · have h2 := p.2.isLt; omega
        · have h2 := p.2.isLt; omega)
  simpa [Fintype.card_fin, mul_comm] using hcard

private lemma adj_pathBaseBlock_of_lt {n k : ℕ} (hk : 4 * k ≤ n) {v : Fin n}
    (hv : v.val < 4 * k) : ∃ u ∈ pathBaseBlock n k, (pathGraph n).Adj v u := by
  have hmod : v.val % 4 = 0 ∨ v.val % 4 = 1 ∨ v.val % 4 = 2 ∨ v.val % 4 = 3 := by omega
  rcases hmod with h0 | h1 | h2 | h3
  · refine ⟨⟨v.val + 1, by omega⟩, ?_, ?_⟩
    · rw [mem_pathBaseBlock_iff]; dsimp only; omega
    · rw [pathGraph_adj]; exact Or.inl rfl
  · refine ⟨⟨v.val + 1, by omega⟩, ?_, ?_⟩
    · rw [mem_pathBaseBlock_iff]; dsimp only; omega
    · rw [pathGraph_adj]; exact Or.inl rfl
  · refine ⟨⟨v.val - 1, by omega⟩, ?_, ?_⟩
    · rw [mem_pathBaseBlock_iff]; dsimp only; omega
    · rw [pathGraph_adj]; exact Or.inr (by dsimp only; omega)
  · refine ⟨⟨v.val - 1, by omega⟩, ?_, ?_⟩
    · rw [mem_pathBaseBlock_iff]; dsimp only; omega
    · rw [pathGraph_adj]; exact Or.inr (by dsimp only; omega)

/-- Explicit block upper bound for the total domination number of a path graph ($n \ge 2$). -/
theorem totalDominationNumber_pathGraph_le {n : ℕ} (hn : 2 ≤ n) :
    totalDominationNumber (pathGraph n) ≤ if n % 4 = 0 then n / 2 else n / 2 + 1 := by
  let k := n / 4
  have hk : 4 * k ≤ n := by omega
  have hrem : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hrem with r0 | r1 | r2 | r3
  · simp only [r0, ↓reduceIte]
    have hS : IsTotalDominatingSet (pathGraph n)
        ((pathBaseBlock n k : Finset (Fin n)) : Set (Fin n)) :=
      fun v ↦ let ⟨u, hu, hadj⟩ := adj_pathBaseBlock_of_lt hk (by omega : v.val < 4 * k)
        ⟨u, Finset.mem_coe.mpr hu, hadj⟩
    exact (totalDominationNumber_le_of_isTotalDominatingSet hS).trans
      (by rw [card_pathBaseBlock hk]; omega)
  · simp only [show n % 4 ≠ 0 by omega, ↓reduceIte]
    have _hkpos : 1 ≤ k := by omega
    let x : Fin n := ⟨4 * k - 1, by omega⟩
    let S : Finset (Fin n) := insert x (pathBaseBlock n k)
    have hS : IsTotalDominatingSet (pathGraph n) (S : Set (Fin n)) := by
      intro v
      by_cases hv : v.val < 4 * k
      · obtain ⟨u, hu, hadj⟩ := adj_pathBaseBlock_of_lt hk hv
        exact ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hu), hadj⟩
      · refine ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_self x _), ?_⟩
        rw [pathGraph_adj]
        exact Or.inr (by dsimp only [x]; omega)
    have hcard : S.card ≤ n / 2 + 1 := by
      have hle : S.card ≤ (pathBaseBlock n k).card + 1 := Finset.card_insert_le _ _
      rw [card_pathBaseBlock hk] at hle
      omega
    exact (totalDominationNumber_le_of_isTotalDominatingSet hS).trans hcard
  · simp only [show n % 4 ≠ 0 by omega, ↓reduceIte]
    let x : Fin n := ⟨4 * k, by omega⟩
    let y : Fin n := ⟨4 * k + 1, by omega⟩
    let S : Finset (Fin n) := insert x (insert y (pathBaseBlock n k))
    have hS : IsTotalDominatingSet (pathGraph n) (S : Set (Fin n)) := by
      intro v
      by_cases hv : v.val < 4 * k
      · obtain ⟨u, hu, hadj⟩ := adj_pathBaseBlock_of_lt hk hv
        exact ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)), hadj⟩
      · by_cases hvx : v.val = 4 * k
        · refine ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self y _)), ?_⟩
          rw [pathGraph_adj]; exact Or.inl (by dsimp only [y]; omega)
        · refine ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_self x _), ?_⟩
          rw [pathGraph_adj]; exact Or.inr (by dsimp only [x]; omega)
    have hcard : S.card ≤ n / 2 + 1 := by
      have hle1 : S.card ≤ (insert y (pathBaseBlock n k)).card + 1 := Finset.card_insert_le _ _
      have hle2 : (insert y (pathBaseBlock n k)).card ≤ (pathBaseBlock n k).card + 1 :=
        Finset.card_insert_le _ _
      rw [card_pathBaseBlock hk] at hle2
      omega
    exact (totalDominationNumber_le_of_isTotalDominatingSet hS).trans hcard
  · simp only [show n % 4 ≠ 0 by omega, ↓reduceIte]
    let x : Fin n := ⟨4 * k + 1, by omega⟩
    let y : Fin n := ⟨4 * k + 2, by omega⟩
    let S : Finset (Fin n) := insert x (insert y (pathBaseBlock n k))
    have hS : IsTotalDominatingSet (pathGraph n) (S : Set (Fin n)) := by
      intro v
      by_cases hv : v.val < 4 * k
      · obtain ⟨u, hu, hadj⟩ := adj_pathBaseBlock_of_lt hk hv
        exact ⟨u, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)), hadj⟩
      · by_cases hvx : v.val = 4 * k + 1
        · refine ⟨y, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_insert_self y _)), ?_⟩
          rw [pathGraph_adj]; exact Or.inl (by dsimp only [y]; omega)
        · refine ⟨x, Finset.mem_coe.mpr (Finset.mem_insert_self x _), ?_⟩
          rw [pathGraph_adj]
          by_cases hv0 : v.val = 4 * k
          · exact Or.inl (by dsimp only [x]; omega)
          · exact Or.inr (by dsimp only [x]; omega)
    have hcard : S.card ≤ n / 2 + 1 := by
      have hle1 : S.card ≤ (insert y (pathBaseBlock n k)).card + 1 := Finset.card_insert_le _ _
      have hle2 : (insert y (pathBaseBlock n k)).card ≤ (pathBaseBlock n k).card + 1 :=
        Finset.card_insert_le _ _
      rw [card_pathBaseBlock hk] at hle2
      omega
    exact (totalDominationNumber_le_of_isTotalDominatingSet hS).trans hcard

end PathUpperBound

/-! ### 3. Lower Bound on Cycle Graphs and Exact Values -/

section CycleLowerBound

private lemma sum_filter_adj_eq_two_mul_card {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) :
    ∑ v : Fin n, (S.filter fun u ↦ (cycleGraph n).Adj v u).card = 2 * S.card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  calc
    ∑ v : Fin (m + 3), (S.filter fun u ↦ (cycleGraph (m + 3)).Adj v u).card
        = ∑ v : Fin (m + 3), ∑ u ∈ S, if (cycleGraph (m + 3)).Adj v u then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.card_filter]
    _ = ∑ u ∈ S, ∑ v : Fin (m + 3), if (cycleGraph (m + 3)).Adj v u then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ u ∈ S, (cycleGraph (m + 3)).degree u := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.card_filter]
          refine Finset.sum_congr rfl fun v _ ↦ by simp only [adj_comm]
    _ = ∑ _u ∈ S, 2 := Finset.sum_congr rfl fun u _ ↦ cycleGraph_degree_three_le
    _ = 2 * S.card := by simp [mul_comm]

/-- Lower bound for the total domination number of a cycle graph on $n \ge 3$ vertices. -/
theorem le_totalDominationNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    (if n % 4 = 0 then n / 2 else n / 2 + 1) ≤ totalDominationNumber (cycleGraph n) := by
  obtain ⟨S, hS, hcard⟩ := exists_isTotalDominatingSet_card_eq_totalDominationNumber
    (hasNoIsolatedVertices_cycleGraph (n := n) (by omega))
  rw [← hcard]
  have hge1 : ∀ v : Fin n, 1 ≤ (S.filter fun u ↦ (cycleGraph n).Adj v u).card := fun v ↦ by
    obtain ⟨u, hu, hadj⟩ := hS v
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hu, hadj⟩⟩
  have hsum : ∑ v : Fin n, (S.filter fun u ↦ (cycleGraph n).Adj v u).card = 2 * S.card :=
    sum_filter_adj_eq_two_mul_card hn S
  have hle_n : n ≤ 2 * S.card := by
    calc n = ∑ _v : Fin n, 1 := by simp
      _ ≤ ∑ v : Fin n, (S.filter fun u ↦ (cycleGraph n).Adj v u).card :=
          Finset.sum_le_sum fun v _ ↦ hge1 v
      _ = 2 * S.card := hsum
  split_ifs with h4
  · omega
  · by_cases hodd : n % 2 = 1
    · omega
    · have hmod4 : n % 4 = 2 := by omega
      by_contra hlt
      have heq : 2 * S.card = n := by omega
      have hsum_eq : ∑ v : Fin n, (S.filter fun u ↦ (cycleGraph n).Adj v u).card =
          ∑ _v : Fin n, 1 := by simp [hsum, heq]
      have hall1 : ∀ v ∈ (Finset.univ : Finset (Fin n)),
          (S.filter fun u ↦ (cycleGraph n).Adj v u).card = 1 :=
        fun v hv ↦ (Finset.sum_eq_sum_iff_of_le (fun w _ ↦ hge1 w)).mp hsum_eq.symm v hv |>.symm
      let H := (cycleGraph n).induce (S : Set (Fin n))
      have hdeg1 : ∀ x : S, H.degree x = 1 := fun x ↦ by
        have hmap : (H.neighborFinset x).map (Function.Embedding.subtype (· ∈ S)) =
            S.filter fun w ↦ (cycleGraph n).Adj x.val w := by
          ext w
          simp only [Finset.mem_map, mem_neighborFinset, Function.Embedding.coe_subtype,
            Subtype.exists, Finset.mem_filter, H, induce_adj]
          exact ⟨fun ⟨a, ha, hadj, haw⟩ ↦ haw ▸ ⟨ha, hadj⟩, fun ⟨hw, hadj⟩ ↦ ⟨w, hw, hadj, rfl⟩⟩
        rw [← card_neighborFinset_eq_degree, ← Finset.card_map (Function.Embedding.subtype (· ∈ S)),
          hmap]
        exact hall1 x.val (Finset.mem_univ _)
      have hhs := H.sum_degrees_eq_twice_card_edges
      simp_rw [hdeg1] at hhs
      simp at hhs
      omega

/-- Exact formula for the total domination number of a cycle graph $C_n$ ($n \ge 3$). -/
theorem totalDominationNumber_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    totalDominationNumber (cycleGraph n) = if n % 4 = 0 then n / 2 else n / 2 + 1 :=
  le_antisymm
    ((totalDominationNumber_cycleGraph_le_pathGraph (by omega)).trans
      (totalDominationNumber_pathGraph_le (by omega)))
    (le_totalDominationNumber_cycleGraph hn)

/-- Exact formula for the total domination number of a path graph $P_n$ ($n \ge 2$). -/
theorem totalDominationNumber_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    totalDominationNumber (pathGraph n) = if n % 4 = 0 then n / 2 else n / 2 + 1 := by
  by_cases hn2 : n = 2
  · subst hn2
    have hiso : pathGraph 2 ≃g (⊤ : SimpleGraph (Fin 2)) :=
      ⟨Equiv.refl _, fun {a b} ↦ by simp [pathGraph_two_eq_top]⟩
    rw [PaperLib.SimpleGraph.Iso.totalDominationNumber_eq hiso, totalDominationNumber_top]
    decide
  · have hn3 : 3 ≤ n := by omega
    exact le_antisymm (totalDominationNumber_pathGraph_le hn)
      ((le_totalDominationNumber_cycleGraph hn3).trans
        (totalDominationNumber_cycleGraph_le_pathGraph hn))

/-- Upper bound $\gamma_t(C_n) \le \lfloor n / 2 \rfloor + 1$ for $n \ge 3$. -/
theorem totalDominationNumber_cycleGraph_le {n : ℕ} (hn : 3 ≤ n) :
    totalDominationNumber (cycleGraph n) ≤ n / 2 + 1 := by
  rw [totalDominationNumber_cycleGraph hn]
  split_ifs <;> omega

/-- Exact total domination number of cycles on $4m$ vertices ($m \ge 1$):
$\gamma_t(C_{4m}) = 2m$. -/
theorem totalDominationNumber_cycleGraph_four_mul {m : ℕ} (hm : 1 ≤ m) :
    totalDominationNumber (cycleGraph (4 * m)) = 2 * m := by
  rw [totalDominationNumber_cycleGraph (by omega)]
  simp [show (4 * m) % 4 = 0 by omega]
  omega

/-- Exact total domination number of paths on $4m$ vertices ($m \ge 1$): $\gamma_t(P_{4m}) = 2m$. -/
theorem totalDominationNumber_pathGraph_four_mul {m : ℕ} (hm : 1 ≤ m) :
    totalDominationNumber (pathGraph (4 * m)) = 2 * m := by
  rw [totalDominationNumber_pathGraph (by omega)]
  simp [show (4 * m) % 4 = 0 by omega]
  omega

/-- Concrete witness: $\gamma_t(C_4) = 2$. -/
theorem totalDominationNumber_cycleGraph_four : totalDominationNumber (cycleGraph 4) = 2 := by
  simpa using totalDominationNumber_cycleGraph_four_mul (m := 1) le_rfl

/-- Concrete witness: $\gamma_t(C_5) = 3$. -/
theorem totalDominationNumber_cycleGraph_five : totalDominationNumber (cycleGraph 5) = 3 := by
  rw [totalDominationNumber_cycleGraph (by decide)]
  decide

end CycleLowerBound

end SimpleGraph
