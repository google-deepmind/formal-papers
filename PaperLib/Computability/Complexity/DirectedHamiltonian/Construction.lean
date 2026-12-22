module

public import PaperLib.Computability.Complexity.DirectedHamiltonian
public import PaperLib.Computability.Complexity.ThreeSAT

/-!
# Buffer-Isolated Bidirectional Ladder Gadget: 3-SAT to Directed Hamiltonian Cycle

Defines the canonical Karp reduction `Computability.threeSATToDirectedHamiltonian` from canonical
3-SAT (`Computability.ThreeSATInstance`) to finite directed graphs (`Digraph.FinDigraph`) and
proves its completeness direction
(`Computability.threeSATToDirectedHamiltonian_mem_minThree_of_mem`): every satisfiable 3-SAT
instance maps to a directed Hamiltonian graph on at least three vertices.

## Mathematical construction

Given `Φ : ThreeSATInstance` with `n = Φ.numVars` variables and `m = Φ.clauses.length` clauses:
- If `n = 0`, `threeSATToDirectedHamiltonian Φ` returns `directedTriangleFinDigraph` when
  `Φ.clauses.isEmpty` and `emptyThreeFinDigraph` otherwise.
- If `1 ≤ n`, set row width `W = 3 * m + 3` and total vertex count
  `N = (n + 1) + n * W + m ≥ 5`. The vertices partition into `n + 1` spine hubs `hub i`
  (`0 ≤ i ≤ n`), `n` doubly-linked bidirectional rows `row i k` (`i < n`, `k < W`), and `m`
  clause vertices `cl j` (`j < m`). Each clause `j` uses a literal gadget pair
  `(row i (3 * j + 2), row i (3 * j + 3))` flanked by separator buffers `row i (3 * j + 1)` and
  `row i (3 * j + 4)`. Positive occurrences of `x_i` in clause `j` add detour arcs
  `(u_{i,j}, cl_j)` and `(cl_j, v_{i,j})`, while negative occurrences add `(v_{i,j}, cl_j)` and
  `(cl_j, u_{i,j})`.

## Main declarations

- `Computability.threeSATToDirectedHamiltonian`,
  `Computability.threeSATToDirectedHamiltonian_def`,
  `Computability.threeSATToDirectedHamiltonian_numVerts`,
  `Computability.threeSATToDirectedHamiltonian_numVerts_of_pos`
- `Computability.threeSATToDirectedHamiltonian_mem_minThree_of_mem`

## References

* Mohammed Ghannam, Ambros Gleixner, Gioni Mexi, Edward Lam, *A Numerically-safe
  Branch-Price-and-Cut Algorithm for the Length-Constrained Cycle Partition Problem*,
  arXiv:2607.15837 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

/-! ### Section 1: Buffer-Isolated Bidirectional Ladder Construction -/

private def clauseHasLit (Φ : ThreeSATInstance) (j i : ℕ) (pol : Bool) : Bool :=
  (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
  (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
  (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))

private def dhcFwdStep (Φ : ThreeSATInstance) (a b : ℕ) : Bool :=
  let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
  let rowBase := n + 1; let clBase := rowBase + n * W
  decide (rowBase ≤ a) && decide (a < clBase) &&
    decide ((a - rowBase) % W + 1 < W) && decide (b = a + 1)

private def dhcEdge (Φ : ThreeSATInstance) (x y : ℕ) : Bool :=
  let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
  let rowBase := n + 1; let clBase := rowBase + n * W
  let offX := x - rowBase; let offY := y - rowBase
  let jY := y - clBase; let jX := x - clBase
  (decide (x = n) && decide (y = 0)) ||
  (decide (x < n) &&
    (decide (y = rowBase + x * W) || decide (y = rowBase + x * W + (3 * m + 2)))) ||
  (decide (1 ≤ y) && decide (y ≤ n) &&
    (decide (x = rowBase + (y - 1) * W) ||
      decide (x = rowBase + (y - 1) * W + (3 * m + 2)))) ||
  (dhcFwdStep Φ x y || dhcFwdStep Φ y x) ||
  (decide (clBase ≤ y) && decide (y < clBase + m) &&
    decide (rowBase ≤ x) && decide (x < clBase) &&
    ((decide (offX % W = 3 * jY + 2) && clauseHasLit Φ jY (offX / W) true) ||
      (decide (offX % W = 3 * jY + 3) && clauseHasLit Φ jY (offX / W) false))) ||
  (decide (clBase ≤ x) && decide (x < clBase + m) &&
    decide (rowBase ≤ y) && decide (y < clBase) &&
    ((decide (offY % W = 3 * jX + 3) && clauseHasLit Φ jX (offY / W) true) ||
      (decide (offY % W = 3 * jX + 2) && clauseHasLit Φ jX (offY / W) false)))

private def dhcN (Φ : ThreeSATInstance) : ℕ :=
  (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + Φ.clauses.length

private lemma dhcN_def (Φ : ThreeSATInstance) :
    dhcN Φ = (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + Φ.clauses.length := rfl

private def dhcDigraph (Φ : ThreeSATInstance) : Digraph (Fin (dhcN Φ)) :=
  ⟨fun x y ↦ dhcEdge Φ x.val y.val = true⟩

private def threeSATToDirectedHamiltonianCore (Φ : ThreeSATInstance) : Digraph.FinDigraph :=
  ⟨dhcN Φ, dhcDigraph Φ⟩

/-- Polynomial-time Karp reduction from canonical 3-SAT (`ThreeSATInstance`) to Directed
Hamiltonian Cycle (`Digraph.FinDigraph`), using a buffer-isolated bidirectional ladder on
`(n + 1) + n * (3 * m + 3) + m` vertices when `1 ≤ Φ.numVars` and `directedTriangleFinDigraph` /
`emptyThreeFinDigraph` when `Φ.numVars = 0`. -/
def threeSATToDirectedHamiltonian (Φ : ThreeSATInstance) : Digraph.FinDigraph :=
  if Φ.numVars = 0 then
    if Φ.clauses.isEmpty then directedTriangleFinDigraph else emptyThreeFinDigraph
  else
    let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
    let rowBase := n + 1; let clBase := rowBase + n * W
    let hasLit (j i : ℕ) (pol : Bool) : Bool :=
      (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
      (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
      (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))
    let fwdStep (a b : ℕ) : Bool :=
      decide (rowBase ≤ a) && decide (a < clBase) &&
        decide ((a - rowBase) % W + 1 < W) && decide (b = a + 1)
    let edge (x y : ℕ) : Bool :=
      let offX := x - rowBase; let offY := y - rowBase
      let jY := y - clBase; let jX := x - clBase
      (decide (x = n) && decide (y = 0)) ||
      (decide (x < n) &&
        (decide (y = rowBase + x * W) || decide (y = rowBase + x * W + (3 * m + 2)))) ||
      (decide (1 ≤ y) && decide (y ≤ n) &&
        (decide (x = rowBase + (y - 1) * W) ||
          decide (x = rowBase + (y - 1) * W + (3 * m + 2)))) ||
      (fwdStep x y || fwdStep y x) ||
      (decide (clBase ≤ y) && decide (y < clBase + m) &&
        decide (rowBase ≤ x) && decide (x < clBase) &&
        ((decide (offX % W = 3 * jY + 2) && hasLit jY (offX / W) true) ||
          (decide (offX % W = 3 * jY + 3) && hasLit jY (offX / W) false))) ||
      (decide (clBase ≤ x) && decide (x < clBase + m) &&
        decide (rowBase ≤ y) && decide (y < clBase) &&
        ((decide (offY % W = 3 * jX + 3) && hasLit jX (offY / W) true) ||
          (decide (offY % W = 3 * jX + 2) && hasLit jX (offY / W) false)))
    ⟨clBase + m, ⟨fun x y ↦ edge x.val y.val = true⟩⟩

/-- Definitional unfolding of `Computability.threeSATToDirectedHamiltonian`. -/
lemma threeSATToDirectedHamiltonian_def (Φ : ThreeSATInstance) :
    threeSATToDirectedHamiltonian Φ =
      (if Φ.numVars = 0 then
        if Φ.clauses.isEmpty then directedTriangleFinDigraph else emptyThreeFinDigraph
      else
        let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
        let rowBase := n + 1; let clBase := rowBase + n * W
        let hasLit (j i : ℕ) (pol : Bool) : Bool :=
          (decide (clauseLit1Var Φ j = i) && (clauseLit1Pol Φ j == pol)) ||
          (decide (clauseLit2Var Φ j = i) && (clauseLit2Pol Φ j == pol)) ||
          (decide (clauseLit3Var Φ j = i) && (clauseLit3Pol Φ j == pol))
        let fwdStep (a b : ℕ) : Bool :=
          decide (rowBase ≤ a) && decide (a < clBase) &&
            decide ((a - rowBase) % W + 1 < W) && decide (b = a + 1)
        let edge (x y : ℕ) : Bool :=
          let offX := x - rowBase; let offY := y - rowBase
          let jY := y - clBase; let jX := x - clBase
          (decide (x = n) && decide (y = 0)) ||
          (decide (x < n) &&
            (decide (y = rowBase + x * W) || decide (y = rowBase + x * W + (3 * m + 2)))) ||
          (decide (1 ≤ y) && decide (y ≤ n) &&
            (decide (x = rowBase + (y - 1) * W) ||
              decide (x = rowBase + (y - 1) * W + (3 * m + 2)))) ||
          (fwdStep x y || fwdStep y x) ||
          (decide (clBase ≤ y) && decide (y < clBase + m) &&
            decide (rowBase ≤ x) && decide (x < clBase) &&
            ((decide (offX % W = 3 * jY + 2) && hasLit jY (offX / W) true) ||
              (decide (offX % W = 3 * jY + 3) && hasLit jY (offX / W) false))) ||
          (decide (clBase ≤ x) && decide (x < clBase + m) &&
            decide (rowBase ≤ y) && decide (y < clBase) &&
            ((decide (offY % W = 3 * jX + 3) && hasLit jX (offY / W) true) ||
              (decide (offY % W = 3 * jX + 2) && hasLit jX (offY / W) false)))
        ⟨clBase + m, ⟨fun x y ↦ edge x.val y.val = true⟩⟩) := by rfl

/-- Vertex-count formula for `threeSATToDirectedHamiltonian Φ`. -/
lemma threeSATToDirectedHamiltonian_numVerts (Φ : ThreeSATInstance) :
    (threeSATToDirectedHamiltonian Φ).1 =
      if Φ.numVars = 0 then
        if Φ.clauses.isEmpty then directedTriangleFinDigraph.1 else emptyThreeFinDigraph.1
      else (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + Φ.clauses.length := by
  by_cases h0 : Φ.numVars = 0
  · simp only [threeSATToDirectedHamiltonian, h0, ↓reduceIte]
    cases Φ.clauses.isEmpty <;> rfl
  · simp only [threeSATToDirectedHamiltonian, h0, ↓reduceIte]

/-- Vertex-count formula for `threeSATToDirectedHamiltonian Φ` when `1 ≤ Φ.numVars`. -/
lemma threeSATToDirectedHamiltonian_numVerts_of_pos {Φ : ThreeSATInstance}
    (h : 1 ≤ Φ.numVars) :
    (threeSATToDirectedHamiltonian Φ).1 =
      (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + Φ.clauses.length := by
  have hne : Φ.numVars ≠ 0 := by omega
  simp [threeSATToDirectedHamiltonian_numVerts, hne]

private lemma threeSATToDirectedHamiltonian_eq_core {Φ : ThreeSATInstance} (h : 1 ≤ Φ.numVars) :
    threeSATToDirectedHamiltonian Φ = threeSATToDirectedHamiltonianCore Φ := by
  have hne : Φ.numVars ≠ 0 := by omega
  change (if Φ.numVars = 0 then _ else threeSATToDirectedHamiltonianCore Φ) =
    threeSATToDirectedHamiltonianCore Φ
  simp [hne]

/-! ### Section 2: Vertex Coordinates, Disjointness, and Literal Selection -/

private lemma five_le_dhcN {Φ : ThreeSATInstance} (hn : 1 ≤ Φ.numVars) : 5 ≤ dhcN Φ := by
  have hmul : 1 * 3 ≤ Φ.numVars * (3 * Φ.clauses.length + 3) :=
    Nat.mul_le_mul hn (by omega)
  rw [dhcN_def]; omega

private def hubV (Φ : ThreeSATInstance) (i : ℕ) (hi : i ≤ Φ.numVars := by omega) :
    Fin (dhcN Φ) :=
  ⟨i, by rw [dhcN_def]; omega⟩

private def rowV (Φ : ThreeSATInstance) (i k : ℕ) (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3 := by omega) : Fin (dhcN Φ) :=
  ⟨(Φ.numVars + 1) + i * (3 * Φ.clauses.length + 3) + k, by
    have h1 : (i + 1) * (3 * Φ.clauses.length + 3) ≤
        Φ.numVars * (3 * Φ.clauses.length + 3) :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.add_one_mul] at h1
    rw [dhcN_def]; omega⟩

private def clV (Φ : ThreeSATInstance) (j : ℕ) (hj : j < Φ.clauses.length) : Fin (dhcN Φ) :=
  ⟨(Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) + j, by rw [dhcN_def]; omega⟩

private lemma rowV_off_div_mod (Φ : ThreeSATInstance) {i k : ℕ} (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3) :
    let W := 3 * Φ.clauses.length + 3
    let off := (rowV Φ i k hi hk).val - (Φ.numVars + 1)
    off / W = i ∧ off % W = k ∧ Φ.numVars + 1 ≤ (rowV Φ i k hi hk).val ∧
      (rowV Φ i k hi hk).val < (Φ.numVars + 1) + Φ.numVars * W := by
  intro W off
  have hW : 0 < W := by omega
  have hoff : off = i * W + k := by dsimp [off, rowV, W]; omega
  have h1 : (i + 1) * W ≤ Φ.numVars * W := Nat.mul_le_mul_right W hi
  rw [Nat.add_one_mul] at h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hoff, Nat.mul_comm i W, Nat.mul_add_div hW, Nat.div_eq_of_lt hk, add_zero]
  · rw [hoff, Nat.mul_comm i W, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  · dsimp [rowV]; omega
  · dsimp [rowV, W] at h1 ⊢; omega

private lemma dhc_cases (Φ : ThreeSATInstance) (x : Fin (dhcN Φ)) :
    (∃ (i : ℕ) (hi : i ≤ Φ.numVars), x = hubV Φ i hi) ∨
    (∃ (i k : ℕ) (hi : i < Φ.numVars) (hk : k < 3 * Φ.clauses.length + 3),
      x = rowV Φ i k hi hk) ∨
    (∃ (j : ℕ) (hj : j < Φ.clauses.length), x = clV Φ j hj) := by
  let W := 3 * Φ.clauses.length + 3
  let rowBase := Φ.numVars + 1; let clBase := rowBase + Φ.numVars * W
  by_cases hx1 : x.val ≤ Φ.numVars
  · exact Or.inl ⟨x.val, hx1, Fin.ext rfl⟩
  · by_cases hx2 : x.val < clBase
    · right; left
      let off := x.val - rowBase
      have hi : off / W < Φ.numVars :=
        Nat.div_lt_of_lt_mul (by rw [mul_comm]; dsimp [off, clBase, rowBase] at *; omega)
      have hk : off % W < W := Nat.mod_lt _ (by omega)
      refine ⟨off / W, off % W, hi, hk, Fin.ext ?_⟩
      have hdm := Nat.div_add_mod off W
      rw [Nat.mul_comm] at hdm
      dsimp only [rowV, W, off, rowBase] at *; omega
    · right; right
      have hxlt : x.val < (Φ.numVars + 1) + Φ.numVars * W + Φ.clauses.length := by
        dsimp only [W]; rw [← dhcN_def]; exact x.isLt
      exact ⟨x.val - clBase, by dsimp [clBase, rowBase] at hxlt hx2 ⊢; omega,
        Fin.ext (by dsimp [clV, clBase, rowBase, W] at hx2 ⊢; omega)⟩

private lemma clauseHasLit_iff_of_lt (Φ : ThreeSATInstance) {j : ℕ}
    (hj : j < Φ.clauses.length) (i : Fin Φ.numVars) (pol : Bool) :
    clauseHasLit Φ j i.val pol = true ↔
      ((Φ.clauses[j]'hj).1.1 = i ∧ (Φ.clauses[j]'hj).1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.1.1 = i ∧ (Φ.clauses[j]'hj).2.1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.2.1 = i ∧ (Φ.clauses[j]'hj).2.2.2 = pol) := by
  simp only [clauseHasLit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj, clauseLit2Var_of_lt hj,
    clauseLit2Pol_of_lt hj, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj, Fin.ext_iff, or_assoc]

private def chosenVar (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) (j : ℕ) : ℕ :=
  if hj : j < Φ.clauses.length then
    let c := Φ.clauses[j]'hj
    if τ c.1.1 == c.1.2 then c.1.1.val
    else if τ c.2.1.1 == c.2.1.2 then c.2.1.1.val else c.2.2.1.val
  else 0

private lemma chosenVar_spec (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) {j : ℕ} (hj : j < Φ.clauses.length) :
    ∃ (hi : chosenVar Φ τ j < Φ.numVars),
      clauseHasLit Φ j (chosenVar Φ τ j) (τ ⟨chosenVar Φ τ j, hi⟩) = true := by
  have hsat := ThreeSATClause.satisfies_iff.mp (hτ (Φ.clauses[j]'hj) (List.getElem_mem hj))
  let c := Φ.clauses[j]'hj
  by_cases h1 : τ c.1.1 = c.1.2
  · have hc : chosenVar Φ τ j = c.1.1.val := by simp [chosenVar, hj, c, h1]
    have hi : chosenVar Φ τ j < Φ.numVars := hc ▸ c.1.1.isLt
    refine ⟨hi, ?_⟩
    have hfin : (⟨chosenVar Φ τ j, hi⟩ : Fin Φ.numVars) = c.1.1 := Fin.ext hc
    rw [hfin, hc]
    exact (clauseHasLit_iff_of_lt Φ hj c.1.1 (τ c.1.1)).mpr (Or.inl ⟨rfl, h1.symm⟩)
  · by_cases h2 : τ c.2.1.1 = c.2.1.2
    · have hc : chosenVar Φ τ j = c.2.1.1.val := by simp [chosenVar, hj, c, h1, h2]
      have hi : chosenVar Φ τ j < Φ.numVars := hc ▸ c.2.1.1.isLt
      refine ⟨hi, ?_⟩
      have hfin : (⟨chosenVar Φ τ j, hi⟩ : Fin Φ.numVars) = c.2.1.1 := Fin.ext hc
      rw [hfin, hc]
      exact (clauseHasLit_iff_of_lt Φ hj c.2.1.1 (τ c.2.1.1)).mpr (Or.inr (Or.inl ⟨rfl, h2.symm⟩))
    · have h3 : τ c.2.2.1 = c.2.2.2 := hsat.elim (fun h ↦ (h1 h).elim)
        fun h ↦ h.elim (fun h ↦ (h2 h).elim) id
      have hc : chosenVar Φ τ j = c.2.2.1.val := by simp [chosenVar, hj, c, h1, h2]
      have hi : chosenVar Φ τ j < Φ.numVars := hc ▸ c.2.2.1.isLt
      refine ⟨hi, ?_⟩
      have hfin : (⟨chosenVar Φ τ j, hi⟩ : Fin Φ.numVars) = c.2.2.1 := Fin.ext hc
      rw [hfin, hc]
      exact (clauseHasLit_iff_of_lt Φ hj c.2.2.1 (τ c.2.2.1)).mpr (Or.inr (Or.inr ⟨rfl, h3.symm⟩))

/-! ### Section 3: Positive Adjacency Helpers and Completeness -/

private lemma core_adj_iff (Φ : ThreeSATInstance) (x y : Fin (dhcN Φ)) :
    (dhcDigraph Φ).Adj x y ↔ dhcEdge Φ x.val y.val = true := Iff.rfl

private lemma dhcEdge_true_iff (Φ : ThreeSATInstance) (x y : ℕ) :
    dhcEdge Φ x y = true ↔
      let n := Φ.numVars; let m := Φ.clauses.length; let W := 3 * m + 3
      let rowBase := n + 1; let clBase := rowBase + n * W
      (x = n ∧ y = 0) ∨
      (x < n ∧ (y = rowBase + x * W ∨ y = rowBase + x * W + (3 * m + 2))) ∨
      (1 ≤ y ∧ y ≤ n ∧
        (x = rowBase + (y - 1) * W ∨ x = rowBase + (y - 1) * W + (3 * m + 2))) ∨
      (dhcFwdStep Φ x y = true ∨ dhcFwdStep Φ y x = true) ∨
      (clBase ≤ y ∧ y < clBase + m ∧ rowBase ≤ x ∧ x < clBase ∧
        (((x - rowBase) % W = 3 * (y - clBase) + 2 ∧
            clauseHasLit Φ (y - clBase) ((x - rowBase) / W) true = true) ∨
         ((x - rowBase) % W = 3 * (y - clBase) + 3 ∧
            clauseHasLit Φ (y - clBase) ((x - rowBase) / W) false = true))) ∨
      (clBase ≤ x ∧ x < clBase + m ∧ rowBase ≤ y ∧ y < clBase ∧
        (((y - rowBase) % W = 3 * (x - clBase) + 3 ∧
            clauseHasLit Φ (x - clBase) ((y - rowBase) / W) true = true) ∨
         ((y - rowBase) % W = 3 * (x - clBase) + 2 ∧
            clauseHasLit Φ (x - clBase) ((y - rowBase) / W) false = true))) := by
  simp only [dhcEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc, and_assoc]

private lemma adj_hub_close {Φ : ThreeSATInstance} :
    (dhcDigraph Φ).Adj (hubV Φ Φ.numVars) (hubV Φ 0) := by
  rw [core_adj_iff, dhcEdge_true_iff]; left; exact ⟨rfl, rfl⟩

private lemma adj_hub_rowL {Φ : ThreeSATInstance} {i : ℕ} (hi : i < Φ.numVars) :
    (dhcDigraph Φ).Adj (hubV Φ i) (rowV Φ i 0 hi) := by
  rw [core_adj_iff, dhcEdge_true_iff]; right; left
  exact ⟨hi, Or.inl (by dsimp [hubV, rowV])⟩

private lemma adj_hub_rowR {Φ : ThreeSATInstance} {i : ℕ} (hi : i < Φ.numVars) :
    (dhcDigraph Φ).Adj (hubV Φ i) (rowV Φ i (3 * Φ.clauses.length + 2) hi) := by
  rw [core_adj_iff, dhcEdge_true_iff]; right; left
  exact ⟨hi, Or.inr (by dsimp [hubV, rowV])⟩

private lemma adj_rowL_hub {Φ : ThreeSATInstance} {i : ℕ} (hi : i < Φ.numVars) :
    (dhcDigraph Φ).Adj (rowV Φ i 0 hi) (hubV Φ (i + 1)) := by
  rw [core_adj_iff, dhcEdge_true_iff]; right; right; left
  exact ⟨by dsimp [hubV]; omega, by dsimp [hubV]; omega,
    Or.inl (by dsimp [hubV, rowV])⟩

private lemma adj_rowR_hub {Φ : ThreeSATInstance} {i : ℕ} (hi : i < Φ.numVars) :
    (dhcDigraph Φ).Adj (rowV Φ i (3 * Φ.clauses.length + 2) hi) (hubV Φ (i + 1)) := by
  rw [core_adj_iff, dhcEdge_true_iff]; right; right; left
  exact ⟨by dsimp [hubV]; omega, by dsimp [hubV]; omega,
    Or.inr (by dsimp [hubV, rowV])⟩

private lemma adj_row_succ {Φ : ThreeSATInstance} {i k : ℕ} (hi : i < Φ.numVars)
    (hk : k + 1 < 3 * Φ.clauses.length + 3) :
    (dhcDigraph Φ).Adj (rowV Φ i k hi) (rowV Φ i (k + 1) hi) := by
  rcases rowV_off_div_mod Φ hi (k := k) (by omega) with ⟨_, hmod, hlo, hhi⟩
  rw [core_adj_iff, dhcEdge_true_iff]; right; right; right; left; left
  simp only [dhcFwdStep, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hlo, hhi⟩, by simpa [hmod] using hk⟩, by dsimp [rowV]; omega⟩

private lemma adj_row_pred {Φ : ThreeSATInstance} {i k : ℕ} (hi : i < Φ.numVars)
    (hk1 : 1 ≤ k) (hk : k < 3 * Φ.clauses.length + 3) :
    (dhcDigraph Φ).Adj (rowV Φ i k hi) (rowV Φ i (k - 1) hi) := by
  rcases rowV_off_div_mod Φ hi (k := k - 1) (by omega) with ⟨_, hmod, hlo, hhi⟩
  rw [core_adj_iff, dhcEdge_true_iff]; right; right; right; left; right
  simp only [dhcFwdStep, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hlo, hhi⟩, by rw [hmod]; omega⟩, by dsimp [rowV]; omega⟩

private lemma adj_row_cl {Φ : ThreeSATInstance} {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j < Φ.clauses.length) (pol : Bool) (hlit : clauseHasLit Φ j i pol = true) :
    (dhcDigraph Φ).Adj
      (rowV Φ i (3 * j + cond pol 2 3) hi (by cases pol <;> simp <;> omega)) (clV Φ j hj) := by
  have hk : 3 * j + cond pol 2 3 < 3 * Φ.clauses.length + 3 := by cases pol <;> simp <;> omega
  rcases rowV_off_div_mod Φ hi hk with ⟨hdiv, hmod, hlo, hhi⟩
  rw [core_adj_iff, dhcEdge_true_iff]; right; right; right; right; left
  have hjy :
      (clV Φ j hj).val - ((Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3)) = j := by
    dsimp [clV]; omega
  refine ⟨by dsimp [clV]; omega, by dsimp [clV]; omega, hlo, hhi, ?_⟩
  cases pol <;> simp only [Bool.cond_false, Bool.cond_true] at hmod hdiv ⊢
  · right; exact ⟨by rw [hmod, hjy], by rw [hdiv, hjy]; exact hlit⟩
  · left; exact ⟨by rw [hmod, hjy], by rw [hdiv, hjy]; exact hlit⟩

private lemma adj_cl_row {Φ : ThreeSATInstance} {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j < Φ.clauses.length) (pol : Bool) (hlit : clauseHasLit Φ j i pol = true) :
    (dhcDigraph Φ).Adj
      (clV Φ j hj) (rowV Φ i (3 * j + cond pol 3 2) hi (by cases pol <;> simp <;> omega)) := by
  have hk : 3 * j + cond pol 3 2 < 3 * Φ.clauses.length + 3 := by cases pol <;> simp <;> omega
  rcases rowV_off_div_mod Φ hi hk with ⟨hdiv, hmod, hlo, hhi⟩
  rw [core_adj_iff, dhcEdge_true_iff]; right; right; right; right; right
  have hjx :
      (clV Φ j hj).val - ((Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3)) = j := by
    dsimp [clV]; omega
  refine ⟨by dsimp [clV]; omega, by dsimp [clV]; omega, hlo, hhi, ?_⟩
  cases pol <;> simp only [Bool.cond_false, Bool.cond_true] at hmod hdiv ⊢
  · right; exact ⟨by rw [hmod, hjx], by rw [hdiv, hjx]; exact hlit⟩
  · left; exact ⟨by rw [hmod, hjx], by rw [hdiv, hjx]; exact hlit⟩

private lemma isChain_append_of_adj {α : Type*} {r : α → α → Prop} {L₁ L₂ : List α}
    {a b : α} (h₁ : L₁.IsChain r) (h₂ : L₂.IsChain r)
    (ha : L₁.getLast? = some a) (hb : L₂.head? = some b) (hab : r a b) :
    (L₁ ++ L₂).IsChain r := by
  rw [List.isChain_append]
  refine ⟨h₁, h₂, fun x hx y hy ↦ ?_⟩
  have hx' : a = x := Option.some.inj (ha.symm.trans hx)
  have hy' : b = y := Option.some.inj (hb.symm.trans hy)
  rw [← hx', ← hy']; exact hab

private def fwdSlot (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) (j : ℕ) (hj : j < Φ.clauses.length) : List (Fin (dhcN Φ)) :=
  let s := rowV Φ i.val (3 * j + 1) i.isLt; let u := rowV Φ i.val (3 * j + 2) i.isLt
  let v := rowV Φ i.val (3 * j + 3) i.isLt
  if chosenVar Φ τ j = i.val then [s, u, clV Φ j hj, v] else [s, u, v]

private def fwdRowSeg (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : (k : ℕ) → k ≤ Φ.clauses.length → List (Fin (dhcN Φ))
  | 0, _ => [rowV Φ i.val 0 i.isLt]
  | k + 1, hk => fwdRowSeg Φ τ i k (by omega) ++ fwdSlot Φ τ i k (by omega)

private def fwdRowPath (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : List (Fin (dhcN Φ)) :=
  fwdRowSeg Φ τ i Φ.clauses.length le_rfl ++
    [rowV Φ i.val (3 * Φ.clauses.length + 1) i.isLt, rowV Φ i.val (3 * Φ.clauses.length + 2) i.isLt]

private def revSlot (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) (j : ℕ) (hj : j < Φ.clauses.length) : List (Fin (dhcN Φ)) :=
  let s := rowV Φ i.val (3 * j + 1) i.isLt; let u := rowV Φ i.val (3 * j + 2) i.isLt
  let v := rowV Φ i.val (3 * j + 3) i.isLt
  if chosenVar Φ τ j = i.val then [v, clV Φ j hj, u, s] else [v, u, s]

private def revRowSeg (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : (k : ℕ) → k ≤ Φ.clauses.length → List (Fin (dhcN Φ))
  | 0, _ => [rowV Φ i.val 0 i.isLt]
  | k + 1, hk => revSlot Φ τ i k (by omega) ++ revRowSeg Φ τ i k (by omega)

private def revRowPath (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : List (Fin (dhcN Φ)) :=
  [rowV Φ i.val (3 * Φ.clauses.length + 2) i.isLt, rowV Φ i.val (3 * Φ.clauses.length +
      1) i.isLt] ++
    revRowSeg Φ τ i Φ.clauses.length le_rfl

private def rowPath (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (i : Fin Φ.numVars) : List (Fin (dhcN Φ)) :=
  if τ i then fwdRowPath Φ τ i else revRowPath Φ τ i

private def cyclePrefix (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool) :
    (r : ℕ) → r ≤ Φ.numVars → List (Fin (dhcN Φ))
  | 0, _ => []
  | r + 1, hr => cyclePrefix Φ τ r (by omega) ++
      (hubV Φ r (by omega) :: rowPath Φ τ ⟨r, by omega⟩)

private lemma fwdRowSeg_spec (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) (i : Fin Φ.numVars) (ht : τ i = true) :
    ∀ (k : ℕ) (hk : k ≤ Φ.clauses.length),
      let P := fwdRowSeg Φ τ i k hk
      P ≠ [] ∧ P.head? = some (rowV Φ i.val 0 i.isLt) ∧
      P.getLast? = some (rowV Φ i.val (3 * k) i.isLt (by omega)) ∧
      P.IsChain (dhcDigraph Φ).Adj ∧
      P.length = 1 + 3 * k +
        ((List.range k).filter (fun j ↦ decide (chosenVar Φ τ j = i.val))).length ∧
      (∀ t (ht' : t ≤ 3 * k), rowV Φ i.val t i.isLt (by omega) ∈ P) ∧
      (∀ j (hj : j < k), chosenVar Φ τ j = i.val → clV Φ j (by omega) ∈ P) := by
  intro k; induction k with
  | zero =>
    intro hk
    refine ⟨by simp [fwdRowSeg], rfl, rfl, List.isChain_singleton _, rfl,
      fun t ht0 ↦ by obtain rfl : t = 0 := by omega
                     simp [fwdRowSeg],
      fun _ hj ↦ by omega⟩
  | succ k ih =>
    intro hk; rcases ih (by omega) with ⟨hne, hhd, hlast, hch, hlen, hmemV, hmemC⟩
    have hjk : k < Φ.clauses.length := by omega
    have hsl_ne : fwdSlot Φ τ i k hjk ≠ [] := by dsimp [fwdSlot]; split_ifs <;> simp
    have hsl_hd : (fwdSlot Φ τ i k hjk).head? = some (rowV Φ i.val (3 * k + 1) i.isLt) := by
      dsimp [fwdSlot]; split_ifs <;> rfl
    have hsl_last : (fwdSlot Φ τ i k hjk).getLast? = some (rowV Φ i.val (3 * k + 3) i.isLt) := by
      dsimp [fwdSlot]; split_ifs <;> rfl
    have hsl_ch : (fwdSlot Φ τ i k hjk).IsChain (dhcDigraph Φ).Adj := by
      dsimp [fwdSlot]; split_ifs with hc
      · obtain ⟨hi', hlit⟩ := chosenVar_spec Φ τ hτ hjk
        have hfin : (⟨chosenVar Φ τ k, hi'⟩ : Fin Φ.numVars) = i := Fin.ext hc
        rw [hfin, hc, ht] at hlit
        exact List.isChain_cons_cons.mpr ⟨adj_row_succ i.isLt (by omega),
          List.isChain_cons_cons.mpr ⟨adj_row_cl i.isLt hjk true hlit,
            List.isChain_cons_cons.mpr ⟨adj_cl_row i.isLt hjk true hlit,
              List.isChain_singleton _⟩⟩⟩
      · exact List.isChain_cons_cons.mpr ⟨adj_row_succ i.isLt (by omega),
          List.isChain_cons_cons.mpr ⟨adj_row_succ i.isLt (by omega), List.isChain_singleton _⟩⟩
    have hsl_len : (fwdSlot Φ τ i k hjk).length = 3 + if chosenVar Φ τ k = i.val then 1 else 0 := by
      dsimp [fwdSlot]; split_ifs <;> simp
    refine ⟨by simp [fwdRowSeg, hne], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [fwdRowSeg, List.head?_append_of_ne_nil _ hne, hhd]
    · rw [fwdRowSeg, List.getLast?_append_of_ne_nil _ hsl_ne, hsl_last]
      exact congrArg some (Fin.ext (by dsimp [rowV]; omega))
    · exact isChain_append_of_adj hch hsl_ch hlast hsl_hd (adj_row_succ i.isLt (by omega))
    · rw [fwdRowSeg, List.length_append, hlen, hsl_len, List.range_succ, List.filter_append,
        List.length_append, List.filter_cons, List.filter_nil]
      by_cases hc : chosenVar Φ τ k = i.val <;> simp [hc] <;> omega
    · intro t ht; rw [fwdRowSeg, List.mem_append]
      by_cases ht1 : t ≤ 3 * k
      · exact Or.inl (hmemV t ht1)
      · right; have h3 : t = 3 * k + 1 ∨ t = 3 * k + 2 ∨ t = 3 * k + 3 := by omega
        dsimp [fwdSlot]; rcases h3 with rfl | rfl | rfl <;> split_ifs <;> simp
    · intro j hj hc; rw [fwdRowSeg, List.mem_append]
      by_cases hjk' : j < k
      · exact Or.inl (hmemC j hjk' hc)
      · obtain rfl : j = k := by omega
        right; dsimp [fwdSlot]; simp [hc]

private lemma revRowSeg_spec (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) (i : Fin Φ.numVars) (hf : τ i = false) :
    ∀ (k : ℕ) (hk : k ≤ Φ.clauses.length),
      let P := revRowSeg Φ τ i k hk
      P ≠ [] ∧ P.head? = some (rowV Φ i.val (3 * k) i.isLt (by omega)) ∧
      P.getLast? = some (rowV Φ i.val 0 i.isLt) ∧
      P.IsChain (dhcDigraph Φ).Adj ∧
      P.length = 1 + 3 * k +
        ((List.range k).filter (fun j ↦ decide (chosenVar Φ τ j = i.val))).length ∧
      (∀ t (ht' : t ≤ 3 * k), rowV Φ i.val t i.isLt (by omega) ∈ P) ∧
      (∀ j (hj : j < k), chosenVar Φ τ j = i.val → clV Φ j (by omega) ∈ P) := by
  intro k; induction k with
  | zero =>
    intro hk
    refine ⟨by simp [revRowSeg], rfl, rfl, List.isChain_singleton _, rfl,
      fun t ht0 ↦ by obtain rfl : t = 0 := by omega
                     simp [revRowSeg],
      fun _ hj ↦ by omega⟩
  | succ k ih =>
    intro hk; rcases ih (by omega) with ⟨hne, hhd, hlast, hch, hlen, hmemV, hmemC⟩
    have hjk : k < Φ.clauses.length := by omega
    have hsl_ne : revSlot Φ τ i k hjk ≠ [] := by dsimp [revSlot]; split_ifs <;> simp
    have hsl_hd : (revSlot Φ τ i k hjk).head? = some (rowV Φ i.val (3 * k + 3) i.isLt) := by
      dsimp [revSlot]; split_ifs <;> rfl
    have hsl_last : (revSlot Φ τ i k hjk).getLast? = some (rowV Φ i.val (3 * k + 1) i.isLt) := by
      dsimp [revSlot]; split_ifs <;> rfl
    have hsl_ch : (revSlot Φ τ i k hjk).IsChain (dhcDigraph Φ).Adj := by
      dsimp [revSlot]; split_ifs with hc
      · obtain ⟨hi', hlit⟩ := chosenVar_spec Φ τ hτ hjk
        have hfin : (⟨chosenVar Φ τ k, hi'⟩ : Fin Φ.numVars) = i := Fin.ext hc
        rw [hfin, hc, hf] at hlit
        exact List.isChain_cons_cons.mpr ⟨adj_row_cl i.isLt hjk false hlit,
          List.isChain_cons_cons.mpr ⟨adj_cl_row i.isLt hjk false hlit,
            List.isChain_cons_cons.mpr ⟨adj_row_pred i.isLt (by omega) (by omega),
              List.isChain_singleton _⟩⟩⟩
      · exact List.isChain_cons_cons.mpr ⟨adj_row_pred i.isLt (by omega) (by omega),
          List.isChain_cons_cons.mpr ⟨adj_row_pred i.isLt (by omega) (by omega),
            List.isChain_singleton _⟩⟩
    have hsl_len : (revSlot Φ τ i k hjk).length = 3 + if chosenVar Φ τ k = i.val then 1 else 0 := by
      dsimp [revSlot]; split_ifs <;> simp
    refine ⟨by simp [revRowSeg, hsl_ne], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [revRowSeg, List.head?_append_of_ne_nil _ hsl_ne, hsl_hd]
      exact congrArg some (Fin.ext (by dsimp [rowV]; omega))
    · simp [revRowSeg, List.getLast?_append_of_ne_nil _ hne, hlast]
    · exact isChain_append_of_adj hsl_ch hch hsl_last hhd (adj_row_pred i.isLt (by omega)
        (by omega))
    · rw [revRowSeg, List.length_append, hsl_len, hlen, List.range_succ, List.filter_append,
        List.length_append, List.filter_cons, List.filter_nil]
      by_cases hc : chosenVar Φ τ k = i.val <;> simp [hc] <;> omega
    · intro t ht; rw [revRowSeg, List.mem_append]
      by_cases ht1 : t ≤ 3 * k
      · exact Or.inr (hmemV t ht1)
      · left; have h3 : t = 3 * k + 1 ∨ t = 3 * k + 2 ∨ t = 3 * k + 3 := by omega
        dsimp [revSlot]; rcases h3 with rfl | rfl | rfl <;> split_ifs <;> simp
    · intro j hj hc; rw [revRowSeg, List.mem_append]
      by_cases hjk' : j < k
      · exact Or.inr (hmemC j hjk' hc)
      · obtain rfl : j = k := by omega
        left; dsimp [revSlot]; simp [hc]

private lemma rowPath_spec (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) (i : Fin Φ.numVars) :
    let P := rowPath Φ τ i
    P ≠ [] ∧
    (∃ u, P.head? = some u ∧ (dhcDigraph Φ).Adj (hubV Φ i.val) u) ∧
    (∃ v, P.getLast? = some v ∧ (dhcDigraph Φ).Adj v (hubV Φ (i.val + 1))) ∧
    P.IsChain (dhcDigraph Φ).Adj ∧
    P.length = (3 * Φ.clauses.length + 3) +
      ((List.range Φ.clauses.length).filter (fun j ↦ decide (chosenVar Φ τ j = i.val))).length ∧
    (∀ k (hk : k < 3 * Φ.clauses.length + 3), rowV Φ i.val k i.isLt hk ∈ P) ∧
    (∀ j (hj : j < Φ.clauses.length), chosenVar Φ τ j = i.val → clV Φ j hj ∈ P) := by
  cases ht : τ i
  · rcases revRowSeg_spec Φ τ hτ i ht Φ.clauses.length le_rfl with
      ⟨hne, hhd, hlast, hch, hlen, hmemV, hmemC⟩
    let pref := [rowV Φ i.val (3 * Φ.clauses.length + 2) i.isLt,
      rowV Φ i.val (3 * Φ.clauses.length + 1) i.isLt]
    have hpch : pref.IsChain (dhcDigraph Φ).Adj :=
      List.isChain_cons_cons.mpr
        ⟨adj_row_pred i.isLt (by omega) (by omega), List.isChain_singleton _⟩
    have hP : rowPath Φ τ i = pref ++ revRowSeg Φ τ i Φ.clauses.length le_rfl := by
      simp [rowPath, ht, revRowPath, pref]
    rw [hP]
    refine ⟨by simp [pref], ⟨_, rfl, adj_hub_rowR i.isLt⟩,
      ⟨_, by simp [List.getLast?_append_of_ne_nil _ hne, hlast], adj_rowL_hub i.isLt⟩,
      isChain_append_of_adj hpch hch rfl hhd (adj_row_pred i.isLt (by omega) (by omega)),
      by simp [pref, hlen]; omega, fun k hk ↦ ?_, fun j hj hc ↦ ?_⟩
    · rw [List.mem_append]
      by_cases hk1 : k ≤ 3 * Φ.clauses.length
      · exact Or.inr (hmemV k hk1)
      · left; have h2 : k = 3 * Φ.clauses.length + 1 ∨ k = 3 * Φ.clauses.length + 2 := by omega
        rcases h2 with rfl | rfl <;> simp [pref]
    · exact List.mem_append_right _ (hmemC j hj hc)
  · rcases fwdRowSeg_spec Φ τ hτ i ht Φ.clauses.length le_rfl with
      ⟨hne, hhd, hlast, hch, hlen, hmemV, hmemC⟩
    let tail := [rowV Φ i.val (3 * Φ.clauses.length + 1) i.isLt,
      rowV Φ i.val (3 * Φ.clauses.length + 2) i.isLt]
    have htch : tail.IsChain (dhcDigraph Φ).Adj :=
      List.isChain_cons_cons.mpr ⟨adj_row_succ i.isLt (by omega), List.isChain_singleton _⟩
    have hP : rowPath Φ τ i = fwdRowSeg Φ τ i Φ.clauses.length le_rfl ++ tail := by
      simp [rowPath, ht, fwdRowPath, tail]
    rw [hP]
    refine ⟨by simp [tail],
      ⟨_, by simp [List.head?_append_of_ne_nil _ hne, hhd], adj_hub_rowL i.isLt⟩,
      ⟨_, by simp [tail], adj_rowR_hub i.isLt⟩,
      isChain_append_of_adj hch htch hlast rfl (adj_row_succ i.isLt (by omega)),
      by simp [tail, hlen]; omega, fun k hk ↦ ?_, fun j hj hc ↦ ?_⟩
    · rw [List.mem_append]
      by_cases hk1 : k ≤ 3 * Φ.clauses.length
      · exact Or.inl (hmemV k hk1)
      · right; have h2 : k = 3 * Φ.clauses.length + 1 ∨ k = 3 * Φ.clauses.length + 2 := by omega
        rcases h2 with rfl | rfl <;> simp [tail]
    · exact List.mem_append_left _ (hmemC j hj hc)

private lemma filter_lt_succ_length (f : ℕ → ℕ) (L : List ℕ) (r : ℕ) :
    (L.filter (fun j ↦ decide (f j < r + 1))).length =
      (L.filter (fun j ↦ decide (f j < r))).length +
        (L.filter (fun j ↦ decide (f j = r))).length := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    split_ifs <;>
    simp_all only [decide_eq_true_eq, List.length_cons] <;>
      omega

private lemma cyclePrefix_spec (Φ : ThreeSATInstance) (τ : Fin Φ.numVars → Bool)
    (hτ : ∀ c ∈ Φ.clauses, c.Satisfies τ) :
    ∀ (r : ℕ) (hr : r ≤ Φ.numVars),
      let P := cyclePrefix Φ τ r hr
      (1 ≤ r → P ≠ [] ∧ P.head? = some (hubV Φ 0) ∧
        ∃ v, P.getLast? = some v ∧ (dhcDigraph Φ).Adj v (hubV Φ r hr)) ∧
      P.IsChain (dhcDigraph Φ).Adj ∧
      P.length = r + r * (3 * Φ.clauses.length + 3) +
        ((List.range Φ.clauses.length).filter (fun j ↦ decide (chosenVar Φ τ j < r))).length ∧
      (∀ i (hi : i < r), hubV Φ i ∈ P) ∧
      (∀ i k (hi : i < r) (hk : k < 3 * Φ.clauses.length + 3),
        rowV Φ i k (lt_of_lt_of_le hi hr) hk ∈ P) ∧
      (∀ j (hj : j < Φ.clauses.length), chosenVar Φ τ j < r → clV Φ j hj ∈ P) := by
  intro r; induction r with
  | zero =>
    intro hr
    refine ⟨fun h ↦ by omega, List.isChain_nil, by simp [cyclePrefix],
      fun _ hi ↦ by omega, fun _ _ hi ↦ by omega, fun _ _ hj ↦ by omega⟩
  | succ r ih =>
    intro hr; rcases ih (by omega) with ⟨hpos, hch, hlen, hhub, hrow, hcl⟩
    have hrn : r < Φ.numVars := by omega
    rcases rowPath_spec Φ τ hτ ⟨r, hrn⟩ with
      ⟨hr_ne, ⟨u, hu_hd, hu_adj⟩, ⟨v, hv_last, hv_adj⟩, hr_ch, hr_len, hr_memV, hr_memC⟩
    let block := hubV Φ r :: rowPath Φ τ ⟨r, hrn⟩
    have hb_ch : block.IsChain (dhcDigraph Φ).Adj :=
      List.isChain_cons.mpr ⟨fun b hb ↦ (Option.some.inj (hb.symm.trans hu_hd)) ▸ hu_adj, hr_ch⟩
    have hb_last : block.getLast? = some v := by
      dsimp [block]; rw [List.getLast?_cons_of_ne_nil hr_ne]; exact hv_last
    refine ⟨fun _ ↦ ⟨by simp [cyclePrefix], ?_, v, ?_, hv_adj⟩, ?_, ?_, ?_, ?_, ?_⟩
    · by_cases hr0 : r = 0
      · subst hr0; simp [cyclePrefix]
      · rcases hpos (by omega) with ⟨hp_ne, hp_hd, _⟩
        simp [cyclePrefix, List.head?_append_of_ne_nil _ hp_ne, hp_hd]
    · rw [cyclePrefix, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      exact hb_last
    · by_cases hr0 : r = 0
      · subst hr0; simpa [cyclePrefix] using hb_ch
      · rcases hpos (by omega) with ⟨_, _, ⟨w, hw_last, hw_adj⟩⟩
        exact isChain_append_of_adj hch hb_ch hw_last rfl hw_adj
    · dsimp only at hr_len
      have hmul : (r + 1) * (3 * Φ.clauses.length + 3) =
          r * (3 * Φ.clauses.length + 3) + (3 * Φ.clauses.length + 3) :=
        Nat.add_one_mul _ _
      rw [cyclePrefix, List.length_append, hlen, List.length_cons, hr_len,
        filter_lt_succ_length, hmul]
      omega
    · intro i hi; rw [cyclePrefix, List.mem_append]
      by_cases hir : i < r
      · exact Or.inl (hhub i hir)
      · obtain rfl : i = r := by omega
        right; simp
    · intro i k hi hk; rw [cyclePrefix, List.mem_append]
      by_cases hir : i < r
      · exact Or.inl (hrow i k hir hk)
      · obtain rfl : i = r := by omega
        right; exact List.mem_cons_of_mem _ (hr_memV k hk)
    · intro j hj hc; rw [cyclePrefix, List.mem_append]
      by_cases hcr : chosenVar Φ τ j < r
      · exact Or.inl (hcl j hj hcr)
      · have hceq : chosenVar Φ τ j = r := by omega
        right; exact List.mem_cons_of_mem _ (hr_memC j hj hceq)

/-- Completeness of the Karp reduction: every satisfiable 3-SAT instance `Φ ∈ threeSATLanguage`
maps to a directed Hamiltonian graph on at least three vertices. -/
theorem threeSATToDirectedHamiltonian_mem_minThree_of_mem (Φ : ThreeSATInstance)
    (h : Φ ∈ threeSATLanguage) :
    threeSATToDirectedHamiltonian Φ ∈ directedHamiltonianMinThreeLanguage := by
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff] at h
  obtain ⟨τ, hτ⟩ := h
  by_cases h0 : Φ.numVars = 0
  · have hnil : Φ.clauses = [] := by
      by_contra hne
      exact absurd (Φ.clauses.head hne).1.1.isLt (by omega)
    simpa [threeSATToDirectedHamiltonian, h0, hnil] using directedTriangleFinDigraph_mem_minThree
  · have hn : 1 ≤ Φ.numVars := Nat.pos_of_ne_zero h0
    rw [threeSATToDirectedHamiltonian_eq_core hn, mem_directedHamiltonianMinThreeLanguage_iff]
    refine ⟨by have := five_le_dhcN hn; change 3 ≤ dhcN Φ; omega, ?_⟩
    rcases cyclePrefix_spec Φ τ hτ Φ.numVars le_rfl with ⟨hpos, hch, hlen, hhub, hrow, hcl⟩
    rcases hpos hn with ⟨hp_ne, hp_hd, ⟨v, hv_last, hv_adj⟩⟩
    let C : List (Fin (dhcN Φ)) := cyclePrefix Φ τ Φ.numVars le_rfl ++ [hubV Φ Φ.numVars]
    have hC_ne : C ≠ [] := by simp [C]
    have hC_hd : C.head hC_ne = hubV Φ 0 := by
      have h1 : C.head? = some (hubV Φ 0) := by
        simp [C, List.head?_append_of_ne_nil _ hp_ne, hp_hd]
      rw [List.head?_eq_some_head hC_ne, Option.some.injEq] at h1; exact h1
    have hC_last : C.getLast hC_ne = hubV Φ Φ.numVars := by simp [C]
    have hflt_all : (List.range Φ.clauses.length).filter
        (fun j ↦ decide (chosenVar Φ τ j < Φ.numVars)) = List.range Φ.clauses.length :=
      List.filter_eq_self.mpr fun j hj ↦ by
        simp only [List.mem_range] at hj; simp [(chosenVar_spec Φ τ hτ hj).1]
    have hC_len : C.length = dhcN Φ := by
      dsimp only [C]; rw [List.length_append, hlen, hflt_all, List.length_range,
        List.length_singleton, dhcN_def]; omega
    have hC_mem : ∀ x : Fin (dhcN Φ), x ∈ C := fun x ↦ by
      rcases dhc_cases Φ x with ⟨i, hi, rfl⟩ | ⟨i, k, hi, hk, rfl⟩ | ⟨j, hj, rfl⟩
      · by_cases hin : i = Φ.numVars
        · subst hin; exact List.mem_append_right _ (List.mem_singleton_self _)
        · exact List.mem_append_left _ (hhub i (by omega))
      · exact List.mem_append_left _ (hrow i k hi hk)
      · exact List.mem_append_left _ (hcl j hj (chosenVar_spec Φ τ hτ hj).1)
    have hC_nd : C.Nodup := by
      let f : Fin (dhcN Φ) → Fin (dhcN Φ) := fun idx ↦ C[idx.val]'(by rw [hC_len]; exact idx.isLt)
      have hsurj : Function.Surjective f := fun x ↦ by
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (hC_mem x)
        exact ⟨⟨idx, by rwa [← hC_len]⟩, rfl⟩
      have hinj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, rfl⟩).injective
      refine List.nodup_iff_injective_getElem.mpr fun a₁ a₂ heq ↦ ?_
      have ha := hinj (a₁ := Fin.cast hC_len a₁) (a₂ := Fin.cast hC_len a₂) heq
      exact Fin.ext (by simpa using congrArg Fin.val ha)
    refine ⟨C, Digraph.isDirectedCycle_iff.mpr ⟨hC_ne, hC_nd,
      isChain_append_of_adj hch (List.isChain_singleton _) hv_last rfl hv_adj, ?_⟩, hC_mem⟩
    change (dhcDigraph Φ).Adj (C.getLast hC_ne) (C.head hC_ne)
    rw [hC_last, hC_hd]; exact adj_hub_close

end Computability
