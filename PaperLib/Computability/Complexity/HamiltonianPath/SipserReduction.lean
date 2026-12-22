module

public import PaperLib.Computability.Complexity.CookLevin.Reduction
public import PaperLib.Computability.Complexity.HamiltonianPath.Basic

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Sipser's Reduction and $\mathrm{NP}$-Completeness of Directed $(s, t)$-Hamiltonian Path

Formalizes Sipser's polynomial-time diamond-chain reduction (`Computability.threeSATToDirHamST`)
mapping each `Φ : ThreeSATInstance` ($v$ variables, $m$ clauses) to a directed graph on
$(v + 1) + v(3m + 1) + m$ vertices with separators $s_0, \dots, s_v$, bidirectional variable rows
of length $3m + 1$, and clause vertices $c_0, \dots, c_{m-1}$, establishing unconditional
$\mathrm{NP}$-completeness of `dirHamSTLanguage` under standard Lean axioms.

## Main declarations

- `Computability.sipserNumVerts`, `Computability.sipserSepIdx`, `Computability.sipserRowIdx`,
  `Computability.sipserClauseIdx`, `Computability.clauseHasLit`, `Computability.sipserAdjBool`,
  `Computability.threeSATToDirHamST`, `Computability.threeSATToDirHamST_def`,
  `Computability.threeSATToDirHamST_numVertices`, `Computability.threeSATToDirHamST_source`,
  `Computability.threeSATToDirHamST_target`, `Computability.threeSATToDirHamST_mem_iff`,
  `Computability.computableInPolyTime_threeSATToDirHamST`,
  `Computability.polyTimeManyOneReducible_threeSAT_dirHamST`,
  `Computability.dirHamSTLanguage_isNPHard`, `Computability.dirHamSTLanguage_isNPComplete`,
  `Computability.inP_dirHamSTLanguage_iff_eq`, `Computability.threeSATToDirHamST_satWitness_mem`,
  `Computability.threeSATToDirHamST_unsatWitness_not_mem`.

## References

* Peter Dankelmann, *On the Wiener Index of Orientations of Graphs*, arXiv:2209.08946 (2022)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Computability
/-! ### Section 1: Sipser's Reduction Construction and Neighbor Structure -/

/-- Total number of vertices `(nv + 1) + nv * (3 * m + 1) + m` in Sipser's construction. -/
def sipserNumVerts (nv m : ℕ) : ℕ := (nv + 1) + nv * (3 * m + 1) + m

lemma sipserNumVerts_def (nv m : ℕ) :
    sipserNumVerts nv m = (nv + 1) + nv * (3 * m + 1) + m := rfl

/-- Vertex index of separator `s_i` (`0 ≤ i ≤ nv`) in Sipser's construction. -/
def sipserSepIdx (i : ℕ) : ℕ := i

lemma sipserSepIdx_def (i : ℕ) : sipserSepIdx i = i := rfl

/-- Vertex index of position `k` (`0 ≤ k ≤ 3 * m`) in variable row `i` (`0 ≤ i < nv`). -/
def sipserRowIdx (nv m i k : ℕ) : ℕ := (nv + 1) + i * (3 * m + 1) + k

lemma sipserRowIdx_def (nv m i k : ℕ) :
    sipserRowIdx nv m i k = (nv + 1) + i * (3 * m + 1) + k := rfl

/-- Vertex index of clause gadget `c_j` (`0 ≤ j < m`) in Sipser's construction. -/
def sipserClauseIdx (nv m j : ℕ) : ℕ := (nv + 1) + nv * (3 * m + 1) + j

lemma sipserClauseIdx_def (nv m j : ℕ) :
    sipserClauseIdx nv m j = (nv + 1) + nv * (3 * m + 1) + j := rfl

private lemma sipserSepIdx_lt {nv m i : ℕ} (hi : i ≤ nv) :
    sipserSepIdx i < sipserNumVerts nv m := by dsimp only [sipserSepIdx, sipserNumVerts]; omega

private lemma sipserRowIdx_lt {nv m i k : ℕ} (hi : i < nv) (hk : k < 3 * m + 1) :
    sipserRowIdx nv m i k < sipserNumVerts nv m := by
  dsimp only [sipserRowIdx, sipserNumVerts]
  have h1 : (3 * m + 1) * i + (3 * m + 1) ≤ (3 * m + 1) * nv :=
    Nat.mul_succ (3 * m + 1) i ▸ Nat.mul_le_mul_left _ hi
  rw [Nat.mul_comm i _, Nat.mul_comm nv _]; omega

private lemma sipserClauseIdx_lt {nv m j : ℕ} (hj : j < m) :
    sipserClauseIdx nv m j < sipserNumVerts nv m := by
  dsimp only [sipserClauseIdx, sipserNumVerts]; omega

private lemma sipserRowIdx_ge {nv m i k : ℕ} : nv + 1 ≤ sipserRowIdx nv m i k := by
  dsimp only [sipserRowIdx]; omega

private lemma sipserRowIdx_lt_baseCl {nv m i k : ℕ} (hi : i < nv) (hk : k < 3 * m + 1) :
    sipserRowIdx nv m i k < (nv + 1) + nv * (3 * m + 1) := by
  dsimp only [sipserRowIdx]
  have h1 : (3 * m + 1) * i + (3 * m + 1) ≤ (3 * m + 1) * nv :=
    Nat.mul_succ (3 * m + 1) i ▸ Nat.mul_le_mul_left _ hi
  rw [Nat.mul_comm i _, Nat.mul_comm nv _]; omega

private lemma sipserRowIdx_div {nv m i k : ℕ} (hk : k < 3 * m + 1) :
    (sipserRowIdx nv m i k - (nv + 1)) / (3 * m + 1) = i := by
  have hsub : sipserRowIdx nv m i k - (nv + 1) = (3 * m + 1) * i + k := by
    dsimp only [sipserRowIdx]; rw [Nat.mul_comm i (3 * m + 1)]; omega
  rw [hsub, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]

private lemma sipserRowIdx_mod {nv m i k : ℕ} (hk : k < 3 * m + 1) :
    (sipserRowIdx nv m i k - (nv + 1)) % (3 * m + 1) = k := by
  have hsub : sipserRowIdx nv m i k - (nv + 1) = (3 * m + 1) * i + k := by
    dsimp only [sipserRowIdx]; rw [Nat.mul_comm i (3 * m + 1)]; omega
  rw [hsub, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

private lemma sipserRowIdx_inj {nv m i₁ k₁ i₂ k₂ : ℕ}
    (hk₁ : k₁ < 3 * m + 1) (hk₂ : k₂ < 3 * m + 1)
    (h : sipserRowIdx nv m i₁ k₁ = sipserRowIdx nv m i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ := by
  have hi : i₁ = i₂ := by
    have hdiv := congrArg (fun x ↦ (x - (nv + 1)) / (3 * m + 1)) h
    simpa [sipserRowIdx_div hk₁, sipserRowIdx_div hk₂] using hdiv
  subst hi; dsimp only [sipserRowIdx] at h; exact ⟨rfl, by omega⟩

private lemma eq_sipserRowIdx_of_range {nv m u : ℕ}
    (hlo : nv + 1 ≤ u) (hhi : u < (nv + 1) + nv * (3 * m + 1)) :
    ∃ i k, i < nv ∧ k < 3 * m + 1 ∧ u = sipserRowIdx nv m i k := by
  have hk : (u - (nv + 1)) % (3 * m + 1) < 3 * m + 1 := Nat.mod_lt _ (by omega)
  have hdm : (3 * m + 1) * ((u - (nv + 1)) / (3 * m + 1)) + (u - (nv + 1)) % (3 * m + 1) =
      u - (nv + 1) := Nat.div_add_mod _ _
  have hi : (u - (nv + 1)) / (3 * m + 1) < nv := by
    by_contra hge
    have hmul : (3 * m + 1) * nv ≤ (3 * m + 1) * ((u - (nv + 1)) / (3 * m + 1)) :=
      Nat.mul_le_mul_left _ (Nat.le_of_not_lt hge)
    rw [Nat.mul_comm nv _] at hhi; omega
  refine ⟨_, _, hi, hk, ?_⟩; dsimp only [sipserRowIdx]; rw [Nat.mul_comm _ (3 * m + 1)]; omega

/-- Boolean test whether literal `(i, pol)` occurs in clause `j` of `Φ`. -/
def clauseHasLit (Φ : ThreeSATInstance) (j i : ℕ) (pol : Bool) : Bool :=
  ((clauseLit1Var Φ j == i) && (clauseLit1Pol Φ j == pol)) ||
  ((clauseLit2Var Φ j == i) && (clauseLit2Pol Φ j == pol)) ||
  ((clauseLit3Var Φ j == i) && (clauseLit3Pol Φ j == pol))

lemma clauseHasLit_def (Φ : ThreeSATInstance) (j i : ℕ) (pol : Bool) :
    clauseHasLit Φ j i pol =
      (((clauseLit1Var Φ j == i) && (clauseLit1Pol Φ j == pol)) ||
       ((clauseLit2Var Φ j == i) && (clauseLit2Pol Φ j == pol)) ||
       ((clauseLit3Var Φ j == i) && (clauseLit3Pol Φ j == pol))) := rfl

private lemma clause_satisfies_iff_exists_clauseHasLit {Φ : ThreeSATInstance} {j : ℕ}
    (hj : j < Φ.clauses.length) (τ : Fin Φ.numVars → Bool) :
    (Φ.clauses[j]'hj).Satisfies τ ↔
      ∃ i : Fin Φ.numVars, ∃ pol : Bool, clauseHasLit Φ j i.val pol = true ∧ τ i = pol := by
  rw [ThreeSATClause.satisfies_iff]; constructor
  · rintro (h | h | h) <;> exact ⟨_, _, by simp [clauseHasLit, hj], h⟩
  · rintro ⟨i, pol, hlit, hτ⟩
    simp only [clauseHasLit, hj, clauseLit1Var_of_lt, clauseLit1Pol_of_lt,
      clauseLit2Var_of_lt, clauseLit2Pol_of_lt, clauseLit3Var_of_lt, clauseLit3Pol_of_lt,
      Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hlit
    rcases hlit with (⟨hv, hp⟩ | ⟨hv, hp⟩) | ⟨hv, hp⟩
    · left; rw [show (Φ.clauses[j]'hj).1.1 = i from Fin.ext hv, hp, hτ]
    · right; left; rw [show (Φ.clauses[j]'hj).2.1.1 = i from Fin.ext hv, hp, hτ]
    · right; right; rw [show (Φ.clauses[j]'hj).2.2.1 = i from Fin.ext hv, hp, hτ]

/-- Directed adjacency predicate on natural-number vertex indices in Sipser's construction. -/
def sipserAdjBool (Φ : ThreeSATInstance) (u v : ℕ) : Bool :=
  let nv := Φ.numVars; let m := Φ.clauses.length
  let bR := nv + 1; let rL := 3 * m + 1; let bC := bR + nv * rL
  let iu := (u - bR) / rL; let ku := (u - bR) % rL
  let iv := (v - bR) / rL; let kv := (v - bR) % rL
  (decide (u < nv) && (decide (v = bR + u * rL) || decide (v = bR + u * rL + 3 * m))) ||
  (decide (bR ≤ u) && decide (u < bC) && (decide (ku = 0) || decide (ku = 3 * m)) &&
    decide (v = iu + 1)) ||
  (decide (bR ≤ u) && decide (u < bC) &&
    ((decide (ku < 3 * m) && decide (v = u + 1)) || (decide (0 < ku) && decide (v = u - 1)))) ||
  (decide (bR ≤ u) && decide (u < bC) && decide (bC ≤ v) && decide (v < bC + m) &&
    ((decide (ku = 3 * (v - bC) + 1) && clauseHasLit Φ (v - bC) iu true) ||
     (decide (ku = 3 * (v - bC) + 2) && clauseHasLit Φ (v - bC) iu false))) ||
  (decide (bC ≤ u) && decide (u < bC + m) && decide (bR ≤ v) && decide (v < bC) &&
    ((decide (kv = 3 * (u - bC) + 2) && clauseHasLit Φ (u - bC) iv true) ||
     (decide (kv = 3 * (u - bC) + 1) && clauseHasLit Φ (u - bC) iv false)))

lemma sipserAdjBool_def (Φ : ThreeSATInstance) (u v : ℕ) :
    sipserAdjBool Φ u v =
      (let nv := Φ.numVars; let m := Φ.clauses.length
      let bR := nv + 1; let rL := 3 * m + 1; let bC := bR + nv * rL
      let iu := (u - bR) / rL; let ku := (u - bR) % rL
      let iv := (v - bR) / rL; let kv := (v - bR) % rL
      (decide (u < nv) && (decide (v = bR + u * rL) || decide (v = bR + u * rL + 3 * m))) ||
      (decide (bR ≤ u) && decide (u < bC) && (decide (ku = 0) || decide (ku = 3 * m)) &&
        decide (v = iu + 1)) ||
      (decide (bR ≤ u) && decide (u < bC) &&
        ((decide (ku < 3 * m) && decide (v = u + 1)) || (decide (0 < ku) && decide (v = u - 1)))) ||
      (decide (bR ≤ u) && decide (u < bC) && decide (bC ≤ v) && decide (v < bC + m) &&
        ((decide (ku = 3 * (v - bC) + 1) && clauseHasLit Φ (v - bC) iu true) ||
         (decide (ku = 3 * (v - bC) + 2) && clauseHasLit Φ (v - bC) iu false))) ||
      (decide (bC ≤ u) && decide (u < bC + m) && decide (bR ≤ v) && decide (v < bC) &&
        ((decide (kv = 3 * (u - bC) + 2) && clauseHasLit Φ (u - bC) iv true) ||
         (decide (kv = 3 * (u - bC) + 1) && clauseHasLit Φ (u - bC) iv false)))) := rfl

private lemma sipserAdjBool_eq_true_iff (Φ : ThreeSATInstance) (u v : ℕ) :
    sipserAdjBool Φ u v = true ↔
      let nv := Φ.numVars; let m := Φ.clauses.length
      let bR := nv + 1; let rL := 3 * m + 1; let bC := bR + nv * rL
      (u < nv ∧ (v = bR + u * rL ∨ v = bR + u * rL + 3 * m)) ∨
      (bR ≤ u ∧ u < bC ∧ ((u - bR) % rL = 0 ∨ (u - bR) % rL = 3 * m) ∧ v = (u - bR) / rL + 1) ∨
      (bR ≤ u ∧ u < bC ∧ (((u - bR) % rL < 3 * m ∧ v = u + 1) ∨ (0 < (u - bR) % rL ∧ v = u - 1))) ∨
      (bR ≤ u ∧ u < bC ∧ bC ≤ v ∧ v < bC + m ∧
        (((u - bR) % rL = 3 * (v - bC) + 1 ∧ clauseHasLit Φ (v - bC) ((u - bR) / rL) true = true) ∨
         ((u - bR) % rL = 3 * (v - bC) + 2 ∧
           clauseHasLit Φ (v - bC) ((u - bR) / rL) false = true))) ∨
      (bC ≤ u ∧ u < bC + m ∧ bR ≤ v ∧ v < bC ∧
        (((v - bR) % rL = 3 * (u - bC) + 2 ∧ clauseHasLit Φ (u - bC) ((v - bR) / rL) true = true) ∨
         ((v - bR) % rL = 3 * (u - bC) + 1 ∧
           clauseHasLit Φ (u - bC) ((v - bR) / rL) false = true))) := by
  simp only [sipserAdjBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc, or_assoc]

/-- Sipser's polynomial-time Karp reduction from 3-SAT (`ThreeSATInstance`) to Directed
$(s, t)$-Hamiltonian Path (`DirHamSTInstance`). -/
def threeSATToDirHamST (Φ : ThreeSATInstance) : DirHamSTInstance where
  n := sipserNumVerts Φ.numVars Φ.clauses.length
  digraph := Digraph.mk' fun u v ↦ sipserAdjBool Φ u.val v.val
  source := ⟨0, by dsimp only [sipserNumVerts]; omega⟩
  target := ⟨Φ.numVars, by dsimp only [sipserNumVerts]; omega⟩

lemma threeSATToDirHamST_def (Φ : ThreeSATInstance) :
    threeSATToDirHamST Φ =
      { n := sipserNumVerts Φ.numVars Φ.clauses.length
        digraph := Digraph.mk' fun u v ↦ sipserAdjBool Φ u.val v.val
        source := ⟨0, by dsimp only [sipserNumVerts]; omega⟩
        target := ⟨Φ.numVars, by dsimp only [sipserNumVerts]; omega⟩ } := rfl

@[simp, grind =] lemma threeSATToDirHamST_numVertices (Φ : ThreeSATInstance) :
    (threeSATToDirHamST Φ).n =
      (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 1) + Φ.clauses.length := rfl

@[simp, grind =] lemma threeSATToDirHamST_source (Φ : ThreeSATInstance) :
    (threeSATToDirHamST Φ).source.val = 0 := rfl

@[simp, grind =] lemma threeSATToDirHamST_target (Φ : ThreeSATInstance) :
    (threeSATToDirHamST Φ).target.val = Φ.numVars := rfl

private lemma sipserAdj_sep_row (Φ : ThreeSATInstance) {i : ℕ} (hi : i < Φ.numVars) :
    sipserAdjBool Φ (sipserSepIdx i) (sipserRowIdx Φ.numVars Φ.clauses.length i 0) = true ∧
    sipserAdjBool Φ (sipserSepIdx i)
      (sipserRowIdx Φ.numVars Φ.clauses.length i (3 * Φ.clauses.length)) = true := by
  simp [sipserAdjBool, sipserSepIdx, sipserRowIdx, hi]

private lemma sipserAdj_row_sep (Φ : ThreeSATInstance) {i : ℕ} (hi : i < Φ.numVars) :
    sipserAdjBool Φ (sipserRowIdx Φ.numVars Φ.clauses.length i 0) (sipserSepIdx (i + 1)) = true ∧
    sipserAdjBool Φ (sipserRowIdx Φ.numVars Φ.clauses.length i (3 * Φ.clauses.length))
      (sipserSepIdx (i + 1)) = true := by
  have hlt0 := sipserRowIdx_lt_baseCl (m := Φ.clauses.length) (k := 0) hi (by omega)
  have hltm := sipserRowIdx_lt_baseCl (m := Φ.clauses.length) (k := 3 * Φ.clauses.length) hi
    (by omega)
  have hdiv0 := sipserRowIdx_div (nv := Φ.numVars) (m := Φ.clauses.length) (i := i) (k := 0)
    (by omega)
  have hmod0 := sipserRowIdx_mod (nv := Φ.numVars) (m := Φ.clauses.length) (i := i) (k := 0)
    (by omega)
  have hdivm := sipserRowIdx_div (nv := Φ.numVars) (m := Φ.clauses.length) (i := i)
    (k := 3 * Φ.clauses.length) (by omega)
  have hmodm := sipserRowIdx_mod (nv := Φ.numVars) (m := Φ.clauses.length) (i := i)
    (k := 3 * Φ.clauses.length) (by omega)
  rw [sipserAdjBool_eq_true_iff, sipserAdjBool_eq_true_iff]
  exact ⟨.inr (.inl ⟨sipserRowIdx_ge, hlt0, .inl hmod0, by simp [sipserSepIdx, hdiv0]⟩),
    .inr (.inl ⟨sipserRowIdx_ge, hltm, .inr hmodm, by simp [sipserSepIdx, hdivm]⟩)⟩

private lemma sipserAdj_horiz_succ (Φ : ThreeSATInstance) {i k : ℕ}
    (hi : i < Φ.numVars) (hk : k < 3 * Φ.clauses.length) :
    sipserAdjBool Φ (sipserRowIdx Φ.numVars Φ.clauses.length i k)
      (sipserRowIdx Φ.numVars Φ.clauses.length i (k + 1)) = true := by
  have hlt := sipserRowIdx_lt_baseCl (nv := Φ.numVars) (m := Φ.clauses.length) (k := k) hi
    (by omega)
  have hmod := sipserRowIdx_mod (nv := Φ.numVars) (m := Φ.clauses.length) (i := i) (k := k)
    (by omega)
  rw [sipserAdjBool_eq_true_iff]
  refine Or.inr (Or.inr (Or.inl ⟨sipserRowIdx_ge, hlt, Or.inl ⟨?_, ?_⟩⟩))
  · rw [hmod]; exact hk
  · dsimp only [sipserRowIdx]; exact Nat.add_assoc _ k 1

private lemma sipserAdj_horiz_pred (Φ : ThreeSATInstance) {i k : ℕ}
    (hi : i < Φ.numVars) (hk0 : 0 < k) (hk : k < 3 * Φ.clauses.length + 1) :
    sipserAdjBool Φ (sipserRowIdx Φ.numVars Φ.clauses.length i k)
      (sipserRowIdx Φ.numVars Φ.clauses.length i (k - 1)) = true := by
  have hlt := sipserRowIdx_lt_baseCl (nv := Φ.numVars) (m := Φ.clauses.length) (k := k) hi hk
  have hmod := sipserRowIdx_mod (nv := Φ.numVars) (m := Φ.clauses.length) (i := i) (k := k) hk
  rw [sipserAdjBool_eq_true_iff]
  refine Or.inr (Or.inr (Or.inl ⟨sipserRowIdx_ge, hlt, Or.inr ⟨?_, ?_⟩⟩))
  · rw [hmod]; exact hk0
  · dsimp only [sipserRowIdx]; rw [Nat.add_sub_assoc hk0]

private lemma sipserAdj_clause_detour (Φ : ThreeSATInstance) {i j : ℕ}
    (hi : i < Φ.numVars) (hj : j < Φ.clauses.length) :
    (clauseHasLit Φ j i true = true →
      sipserAdjBool Φ (sipserRowIdx Φ.numVars Φ.clauses.length i (3 * j + 1))
        (sipserClauseIdx Φ.numVars Φ.clauses.length j) = true ∧
      sipserAdjBool Φ (sipserClauseIdx Φ.numVars Φ.clauses.length j)
        (sipserRowIdx Φ.numVars Φ.clauses.length i (3 * j + 2)) = true) ∧
    (clauseHasLit Φ j i false = true →
      sipserAdjBool Φ (sipserRowIdx Φ.numVars Φ.clauses.length i (3 * j + 2))
        (sipserClauseIdx Φ.numVars Φ.clauses.length j) = true ∧
      sipserAdjBool Φ (sipserClauseIdx Φ.numVars Φ.clauses.length j)
        (sipserRowIdx Φ.numVars Φ.clauses.length i (3 * j + 1)) = true) := by
  have hlt1 := sipserRowIdx_lt_baseCl (nv := Φ.numVars) (m := Φ.clauses.length)
    (k := 3 * j + 1) hi (by omega)
  have hlt2 := sipserRowIdx_lt_baseCl (nv := Φ.numVars) (m := Φ.clauses.length)
    (k := 3 * j + 2) hi (by omega)
  have hdiv1 := sipserRowIdx_div (nv := Φ.numVars) (m := Φ.clauses.length) (i := i)
    (k := 3 * j + 1) (by omega)
  have hmod1 := sipserRowIdx_mod (nv := Φ.numVars) (m := Φ.clauses.length) (i := i)
    (k := 3 * j + 1) (by omega)
  have hdiv2 := sipserRowIdx_div (nv := Φ.numVars) (m := Φ.clauses.length) (i := i)
    (k := 3 * j + 2) (by omega)
  have hmod2 := sipserRowIdx_mod (nv := Φ.numVars) (m := Φ.clauses.length) (i := i)
    (k := 3 * j + 2) (by omega)
  have hge_cl : (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 1) ≤
      sipserClauseIdx Φ.numVars Φ.clauses.length j := Nat.le_add_right _ _
  have hlt_cl : sipserClauseIdx Φ.numVars Φ.clauses.length j <
      (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 1) + Φ.clauses.length :=
    Nat.add_lt_add_left hj _
  have hsub : sipserClauseIdx Φ.numVars Φ.clauses.length j -
      ((Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 1)) = j := Nat.add_sub_cancel_left _ j
  refine ⟨fun hlit ↦ ⟨?_, ?_⟩, fun hlit ↦ ⟨?_, ?_⟩⟩ <;> rw [sipserAdjBool_eq_true_iff]
  · refine .inr (.inr (.inr (.inl ⟨sipserRowIdx_ge, hlt1, hge_cl, hlt_cl, .inl ⟨?_, ?_⟩⟩)))
    · rw [hmod1, hsub]
    · rw [hdiv1, hsub]; exact hlit
  · refine .inr (.inr (.inr (.inr ⟨hge_cl, hlt_cl, sipserRowIdx_ge, hlt2, .inl ⟨?_, ?_⟩⟩)))
    · rw [hmod2, hsub]
    · rw [hdiv2, hsub]; exact hlit
  · refine .inr (.inr (.inr (.inl ⟨sipserRowIdx_ge, hlt2, hge_cl, hlt_cl, .inr ⟨?_, ?_⟩⟩)))
    · rw [hmod2, hsub]
    · rw [hdiv2, hsub]; exact hlit
  · refine .inr (.inr (.inr (.inr ⟨hge_cl, hlt_cl, sipserRowIdx_ge, hlt1, .inr ⟨?_, ?_⟩⟩)))
    · rw [hmod1, hsub]
    · rw [hdiv1, hsub]; exact hlit

private lemma sipserAdj_out_sep (Φ : ThreeSATInstance) {i v : ℕ} (hi : i ≤ Φ.numVars)
    (h : sipserAdjBool Φ (sipserSepIdx i) v = true) :
    i < Φ.numVars ∧
      (v = sipserRowIdx Φ.numVars Φ.clauses.length i 0 ∨
       v = sipserRowIdx Φ.numVars Φ.clauses.length i (3 * Φ.clauses.length)) := by
  have hnonneg : 0 ≤ Φ.numVars * (3 * Φ.clauses.length + 1) := Nat.zero_le _
  rw [sipserAdjBool_eq_true_iff] at h; dsimp only [sipserSepIdx] at h
  rcases h with ⟨hu, rfl | rfl⟩ | ⟨hlo, _⟩ | ⟨hlo, _⟩ | ⟨hlo, _⟩ | ⟨hlo, _⟩
  · exact ⟨hu, Or.inl (by dsimp only [sipserRowIdx]; omega)⟩
  · exact ⟨hu, Or.inr rfl⟩
  all_goals omega

private lemma sipserAdj_out_row (Φ : ThreeSATInstance) {i k v : ℕ}
    (hi : i < Φ.numVars) (hk : k < 3 * Φ.clauses.length + 1)
    (hv : v < sipserNumVerts Φ.numVars Φ.clauses.length)
    (h : sipserAdjBool Φ (sipserRowIdx Φ.numVars Φ.clauses.length i k) v = true) :
    ((k = 0 ∨ k = 3 * Φ.clauses.length) ∧ v = sipserSepIdx (i + 1)) ∨
    (k < 3 * Φ.clauses.length ∧ v = sipserRowIdx Φ.numVars Φ.clauses.length i (k + 1)) ∨
    (0 < k ∧ v = sipserRowIdx Φ.numVars Φ.clauses.length i (k - 1)) ∨
    (∃ j < Φ.clauses.length, v = sipserClauseIdx Φ.numVars Φ.clauses.length j ∧
      ((k = 3 * j + 1 ∧ clauseHasLit Φ j i true = true) ∨
       (k = 3 * j + 2 ∧ clauseHasLit Φ j i false = true))) := by
  have hdiv := sipserRowIdx_div (nv := Φ.numVars) (m := Φ.clauses.length) (i := i) (k := k) hk
  have hmod := sipserRowIdx_mod (nv := Φ.numVars) (m := Φ.clauses.length) (i := i) (k := k) hk
  rw [sipserAdjBool_eq_true_iff] at h
  rcases h with ⟨hu, _⟩ | ⟨_, _, hkm, hvi⟩ | ⟨_, _, ⟨hkm, rfl⟩ | ⟨hk0, rfl⟩⟩ |
      ⟨_, _, hlo, _, hcl⟩ | ⟨hlo, _⟩
  · have : Φ.numVars + 1 ≤ sipserRowIdx Φ.numVars Φ.clauses.length i k := sipserRowIdx_ge; omega
  · rw [hmod] at hkm; rw [hdiv] at hvi; exact Or.inl ⟨hkm, hvi⟩
  · rw [hmod] at hkm
    exact Or.inr (Or.inl ⟨hkm, by dsimp only [sipserRowIdx]; exact (Nat.add_assoc _ k 1).symm⟩)
  · rw [hmod] at hk0
    exact Or.inr (Or.inr (Or.inl ⟨hk0, by dsimp only [sipserRowIdx]; rw [Nat.add_sub_assoc hk0]⟩))
  · let j := v - ((Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 1))
    have hj : j < Φ.clauses.length := by dsimp only [sipserNumVerts] at hv; omega
    have hv_eq : v = sipserClauseIdx Φ.numVars Φ.clauses.length j := by
      dsimp only [sipserClauseIdx]; omega
    rw [hdiv, hmod] at hcl; exact Or.inr (Or.inr (Or.inr ⟨j, hj, hv_eq, hcl⟩))
  · have hlt := sipserRowIdx_lt_baseCl (nv := Φ.numVars) (m := Φ.clauses.length) (k := k) hi hk
    omega

private lemma sipserAdj_in_row (Φ : ThreeSATInstance) {u i k : ℕ}
    (hi : i < Φ.numVars) (hk : k < 3 * Φ.clauses.length + 1)
    (h : sipserAdjBool Φ u (sipserRowIdx Φ.numVars Φ.clauses.length i k) = true) :
    ((k = 0 ∨ k = 3 * Φ.clauses.length) ∧ u = sipserSepIdx i) ∨
    (0 < k ∧ u = sipserRowIdx Φ.numVars Φ.clauses.length i (k - 1)) ∨
    (k < 3 * Φ.clauses.length ∧ u = sipserRowIdx Φ.numVars Φ.clauses.length i (k + 1)) ∨
    (∃ j < Φ.clauses.length, u = sipserClauseIdx Φ.numVars Φ.clauses.length j ∧
      ((k = 3 * j + 2 ∧ clauseHasLit Φ j i true = true) ∨
       (k = 3 * j + 1 ∧ clauseHasLit Φ j i false = true))) := by
  have hdiv := sipserRowIdx_div (nv := Φ.numVars) (m := Φ.clauses.length) (i := i) (k := k) hk
  have hmod := sipserRowIdx_mod (nv := Φ.numVars) (m := Φ.clauses.length) (i := i) (k := k) hk
  rw [sipserAdjBool_eq_true_iff] at h
  rcases h with ⟨_, hvv⟩ | ⟨hlo, hhi, _, hvi⟩ | ⟨hlo, hhi, hvv⟩ | ⟨_, _, hlo, _⟩ |
      ⟨hlo, hhi, _, _, hcl⟩
  · rcases hvv with hvv | hvv
    · obtain ⟨rfl, rfl⟩ := sipserRowIdx_inj (nv := Φ.numVars) (m := Φ.clauses.length)
        (by omega) hk ((Nat.add_zero _).trans hvv.symm)
      exact Or.inl ⟨Or.inl rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := sipserRowIdx_inj (nv := Φ.numVars) (m := Φ.clauses.length)
        (by omega) hk hvv.symm
      exact Or.inl ⟨Or.inr rfl, rfl⟩
  · obtain ⟨iu, ku, hiu, hku, hu_eq⟩ := eq_sipserRowIdx_of_range hlo hhi
    rw [hu_eq, sipserRowIdx_div hku] at hvi
    have : Φ.numVars + 1 ≤ sipserRowIdx Φ.numVars Φ.clauses.length i k := sipserRowIdx_ge; omega
  · obtain ⟨iu, ku, _, hku, hu_eq⟩ := eq_sipserRowIdx_of_range hlo hhi
    rw [hu_eq, sipserRowIdx_mod hku] at hvv
    rcases hvv with ⟨hkm, hvv⟩ | ⟨hk0, hvv⟩
    · have hsucc_eq : sipserRowIdx Φ.numVars Φ.clauses.length iu ku + 1 =
          sipserRowIdx Φ.numVars Φ.clauses.length iu (ku + 1) := by dsimp only [sipserRowIdx]; omega
      rw [hsucc_eq] at hvv
      obtain ⟨rfl, hkeq⟩ := sipserRowIdx_inj (nv := Φ.numVars) (m := Φ.clauses.length)
        hk (by omega) hvv
      have hkpos : 0 < k := by omega
      rw [show ku = k - 1 by omega] at hu_eq; exact Or.inr (Or.inl ⟨hkpos, hu_eq⟩)
    · have hpred_eq : sipserRowIdx Φ.numVars Φ.clauses.length iu ku - 1 =
          sipserRowIdx Φ.numVars Φ.clauses.length iu (ku - 1) := by dsimp only [sipserRowIdx]; omega
      rw [hpred_eq] at hvv
      obtain ⟨rfl, hkeq⟩ := sipserRowIdx_inj (nv := Φ.numVars) (m := Φ.clauses.length)
        hk (by omega) hvv
      have hklt : k < 3 * Φ.clauses.length := by omega
      rw [show ku = k + 1 by omega] at hu_eq; exact Or.inr (Or.inr (Or.inl ⟨hklt, hu_eq⟩))
  · have hlt := sipserRowIdx_lt_baseCl (nv := Φ.numVars) (m := Φ.clauses.length) (k := k) hi hk
    omega
  · let j := u - ((Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 1))
    have hj : j < Φ.clauses.length := by omega
    have hu_eq : u = sipserClauseIdx Φ.numVars Φ.clauses.length j := by
      dsimp only [sipserClauseIdx]; omega
    rw [hdiv, hmod] at hcl; exact Or.inr (Or.inr (Or.inr ⟨j, hj, hu_eq, hcl⟩))

private lemma sipserAdj_in_clause (Φ : ThreeSATInstance) {u j : ℕ}
    (h : sipserAdjBool Φ u (sipserClauseIdx Φ.numVars Φ.clauses.length j) = true) :
    ∃ i < Φ.numVars,
      (u = sipserRowIdx Φ.numVars Φ.clauses.length i (3 * j + 1) ∧ clauseHasLit Φ j i true = true) ∨
      (u = sipserRowIdx Φ.numVars Φ.clauses.length i (3 * j + 2) ∧
        clauseHasLit Φ j i false = true) := by
  have hnonneg : 0 ≤ Φ.numVars * (3 * Φ.clauses.length + 1) := Nat.zero_le _
  rw [sipserAdjBool_eq_true_iff] at h
  rcases h with ⟨hu_lt, hvv⟩ | ⟨hlo, hhi, _, hvi⟩ | ⟨hlo, hhi, hvv⟩ |
      ⟨hlo, hhi, _, _, hcl⟩ | ⟨_, _, _, hlt5, _⟩
  · have hmul : u * (3 * Φ.clauses.length + 1) + (3 * Φ.clauses.length + 1) ≤
        Φ.numVars * (3 * Φ.clauses.length + 1) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hu_lt
    have hlt1 : u * (3 * Φ.clauses.length + 1) < Φ.numVars * (3 * Φ.clauses.length + 1) :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hmul
    have hlt2 : u * (3 * Φ.clauses.length + 1) + 3 * Φ.clauses.length <
        Φ.numVars * (3 * Φ.clauses.length + 1) :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_succ_self _) _) hmul
    rcases hvv with hvv | hvv <;> dsimp only [sipserClauseIdx] at hvv <;> omega
  · have hsub : u - (Φ.numVars + 1) < (3 * Φ.clauses.length + 1) * Φ.numVars := by
      rw [Nat.mul_comm]; exact (Nat.sub_lt_iff_lt_add' hlo).mpr hhi
    have hdiv_lt : (u - (Φ.numVars + 1)) / (3 * Φ.clauses.length + 1) < Φ.numVars :=
      Nat.div_lt_of_lt_mul hsub
    have hge_nv : Φ.numVars ≤ Φ.numVars * (3 * Φ.clauses.length + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    dsimp only [sipserClauseIdx] at hvi; omega
  · obtain ⟨iu, ku, hiu, hku, hu_eq⟩ := eq_sipserRowIdx_of_range hlo hhi
    rw [hu_eq, sipserRowIdx_mod hku] at hvv
    rcases hvv with ⟨hkm, hvv⟩ | ⟨_, hvv⟩
    · have hlt_cl := sipserRowIdx_lt_baseCl (nv := Φ.numVars) (m := Φ.clauses.length)
        (k := ku + 1) hiu (by omega)
      have hu_sub : u + 1 = sipserRowIdx Φ.numVars Φ.clauses.length iu (ku + 1) := by
        rw [hu_eq]; dsimp only [sipserRowIdx]; omega
      have hge_cl : (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 1) ≤
          sipserClauseIdx Φ.numVars Φ.clauses.length j := by dsimp only [sipserClauseIdx]; omega
      omega
    · have hge_cl : (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 1) ≤
          sipserClauseIdx Φ.numVars Φ.clauses.length j := by dsimp only [sipserClauseIdx]; omega
      omega
  · obtain ⟨iu, ku, hiu, hku, hu_eq⟩ := eq_sipserRowIdx_of_range hlo hhi
    rw [hu_eq, sipserRowIdx_div hku, sipserRowIdx_mod hku] at hcl
    dsimp only [sipserClauseIdx] at hcl; rw [Nat.add_sub_cancel_left] at hcl
    rcases hcl with ⟨rfl, hlit⟩ | ⟨rfl, hlit⟩
    · exact ⟨iu, hiu, Or.inl ⟨hu_eq, hlit⟩⟩
    · exact ⟨iu, hiu, Or.inr ⟨hu_eq, hlit⟩⟩
  · dsimp only [sipserClauseIdx] at hlt5; omega

/-! ### Section 2: Completeness of Sipser's Reduction -/

private lemma isChain_append_singleton {α : Type*} (R : α → α → Prop)
    (L : List α) (hne : L ≠ []) (x : α) (hL : L.IsChain R) (hlast : R (L.getLast hne) x) :
    (L ++ [x]).IsChain R := by
  induction L with
  | nil => exact absurd rfl hne
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.getLast_singleton] at hlast ⊢
      exact List.isChain_cons_cons.mpr ⟨hlast, List.isChain_singleton x⟩
    | cons b t' =>
      simp only [List.cons_append, List.isChain_cons_cons] at hL ⊢
      exact ⟨hL.1, ih (List.cons_ne_nil b t') hL.2 hlast⟩

private lemma isChain_flatMap_range {α : Type*} (R : α → α → Prop)
    (f : ℕ → List α) (m : ℕ) (hne : ∀ j < m, f j ≠ []) (hch : ∀ j < m, (f j).IsChain R)
    (hlink : ∀ j (hj : j + 1 < m),
      R ((f j).getLast (hne j (Nat.lt_of_succ_lt hj))) ((f (j + 1)).head (hne (j + 1) hj))) :
    ((List.range m).flatMap f).IsChain R := by
  induction m with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simpa using hch 0 (by omega)
    | succ m' =>
      have ih' := ih (fun j hj ↦ hne j (by omega)) (fun j hj ↦ hch j (by omega))
        (fun j hj ↦ hlink j (by omega))
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.isChain_append]
      have hne_app : ((List.range m').flatMap f ++ f m') ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (hne m' (by omega))
      have hne2 : f (m' + 1) ≠ [] := hne (m' + 1) (by omega)
      refine ⟨ih', hch (m' + 1) (by omega), fun x hx y hy ↦ ?_⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Option.mem_def] at hx
      rw [Option.mem_def] at hy
      have h1 : ((List.range m').flatMap f ++ f m').getLast? =
          some ((f m').getLast (hne m' (by omega))) := by
        rw [List.getLast?_eq_some_getLast hne_app, List.getLast_append_right (hne m' (by omega))]
      rw [Option.some.inj (hx.symm.trans h1),
        Option.some.inj (hy.symm.trans (List.head?_eq_some_head hne2))]
      exact hlink m' (by omega)

private lemma isChain_cons_flatMap_append {α : Type*} (R : α → α → Prop)
    (s e : α) (f : ℕ → List α) (m : ℕ) (hne : ∀ j < m, f j ≠ [])
    (hflat : ((List.range m).flatMap f).IsChain R) (hzero : m = 0 → R s e)
    (hhead : ∀ h : 0 < m, R s ((f 0).head (hne 0 h)))
    (hlast : ∀ h : 0 < m, R ((f (m - 1)).getLast (hne (m - 1) (by omega))) e) :
    (s :: ((List.range m).flatMap f ++ [e])).IsChain R := by
  cases m with
  | zero => simpa using List.isChain_cons_cons.mpr ⟨hzero rfl, List.isChain_singleton e⟩
  | succ m' =>
    have hflat_ne1 : ((List.range (m' + 1)).flatMap f) ≠ [] := by
      rw [List.range_succ_eq_map, List.flatMap_cons]
      exact List.append_ne_nil_of_left_ne_nil (hne 0 (by omega)) _
    have hflat_ne2 : ((List.range (m' + 1)).flatMap f) ≠ [] := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact List.append_ne_nil_of_right_ne_nil _ (hne m' (by omega))
    have hbody_ne : ((List.range (m' + 1)).flatMap f ++ [e]) ≠ [] :=
      List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    rw [← List.cons_head_tail hbody_ne, List.isChain_cons_cons]; refine ⟨?_, ?_⟩
    · rw [List.head_append_of_ne_nil hflat_ne1]
      have hne_app : (f 0 ++ (List.range m').flatMap (fun x ↦ f (x + 1))) ≠ [] :=
        List.append_ne_nil_of_left_ne_nil (hne 0 (by omega)) _
      have hhd : ((List.range (m' + 1)).flatMap f).head? =
          some ((f 0).head (hne 0 (by omega))) := by
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map,
          List.head?_eq_some_head hne_app, List.head_append_of_ne_nil (hne 0 (by omega))]
      rw [List.head?_eq_some_head hflat_ne1] at hhd; rw [Option.some.inj hhd]
      exact hhead (by omega)
    · rw [List.cons_head_tail hbody_ne]; refine isChain_append_singleton R _ hflat_ne2 e hflat ?_
      have hne_app : ((List.range m').flatMap f ++ f m') ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (hne m' (by omega))
      have hlst : ((List.range (m' + 1)).flatMap f).getLast? =
          some ((f m').getLast (hne m' (by omega))) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          List.getLast?_eq_some_getLast hne_app, List.getLast_append_right (hne m' (by omega))]
      rw [List.getLast?_eq_some_getLast hflat_ne2] at hlst; rw [Option.some.inj hlst]
      exact hlast (by omega)

private lemma isChain_pmap_of {α β : Type*} {l : List α} {p : α → Prop}
    (f : ∀ a, p a → β) (hp : ∀ a ∈ l, p a) (R : β → β → Prop)
    (h : l.IsChain (fun a b ↦ ∀ ha hb, R (f a ha) (f b hb))) : (l.pmap f hp).IsChain R := by
  induction l with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [List.pmap_cons, List.pmap_cons, List.isChain_cons_cons]; rw [List.isChain_cons_cons] at h
      exact ⟨h.1 _ _, ih (fun x hx ↦ hp x (List.mem_cons_of_mem _ hx)) h.2⟩

private lemma head?_pmap_of_ne_nil {α β : Type*} {l : List α} (hne : l ≠ [])
    {p : α → Prop} (f : ∀ a, p a → β) (hp : ∀ a ∈ l, p a) :
    (l.pmap f hp).head? = some (f (l.head hne) (hp _ (List.head_mem hne))) := by
  cases l with | nil => exact absurd rfl hne | cons _ _ => rfl

private lemma getLast?_pmap_of_ne_nil {α β : Type*} {l : List α} (hne : l ≠ [])
    {p : α → Prop} (f : ∀ a, p a → β) (hp : ∀ a ∈ l, p a) :
    (l.pmap f hp).getLast? = some (f (l.getLast hne) (hp _ (List.getLast_mem hne))) := by
  induction l with
  | nil => exact absurd rfl hne
  | cons _ t ih =>
    cases t with | nil => rfl | cons b t' =>
      exact ih (List.cons_ne_nil b t') fun x hx ↦ hp x (List.mem_cons_of_mem _ hx)

private lemma sum_if_four_three (p : ℕ → Bool) (m : ℕ) :
    ((List.range m).map fun j ↦ if p j then 4 else 3).sum =
      3 * m + ((List.range m).filter p).length := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      List.filter_append, List.length_append, ih]
    cases hpk : p k <;> simp [hpk] <;> omega

private lemma sum_map_add (L : List ℕ) (f₁ f₂ : ℕ → ℕ) :
    (L.map fun i ↦ f₁ i + f₂ i).sum = (L.map f₁).sum + (L.map f₂).sum := by
  induction L with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private lemma sum_range_const (n c : ℕ) : ((List.range n).map fun _ ↦ c).sum = n * c := by
  induction n with | zero => simp | succ _ ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, ih, Nat.succ_mul]

private lemma sum_filter_partition (f : ℕ → ℕ) (m nv : ℕ) (hf : ∀ j < m, f j < nv) :
    ((List.range nv).map fun i ↦ ((List.range m).filter fun j ↦ f j == i).length).sum = m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have ih' := ih fun j hj ↦ hf j (by omega)
    have hcongr : (List.range nv).map (fun i ↦
        ((List.range (k + 1)).filter fun j ↦ f j == i).length) =
        (List.range nv).map (fun i ↦
          ((List.range k).filter fun j ↦ f j == i).length + (if f k = i then 1 else 0)) :=
      List.map_congr_left fun i _ ↦ by
        rw [List.range_succ, List.filter_append, List.length_append]; congr 1
        by_cases hfi : f k = i <;> simp [hfi]
    rw [hcongr, sum_map_add, ih']
    have hone : ∀ n, f k < n → ((List.range n).map fun i ↦ if f k = i then 1 else 0).sum = 1 :=
      fun n hn ↦ by
        induction n with
        | zero => omega
        | succ n' ihn =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
            List.sum_singleton]
          by_cases h : f k = n'
          · have h0 : ((List.range n').map fun i ↦ if f k = i then 1 else 0).sum = 0 :=
              List.sum_eq_zero_iff.mpr fun x hx ↦ by
                rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
                have hik : i < n' := List.mem_range.mp hi
                exact ite_eq_right_iff.mpr (fun heq ↦ absurd heq (by omega))
            rw [h0, h]; simp
          · simp [h, ihn (by omega)]
    rw [hone nv (hf k (by omega))]

private def sipserBlock (det : Bool) (a b c d : ℕ) : List ℕ :=
  if det then [a, b, c, d] else [a, b, d]

private lemma sipserBlock_ne (det : Bool) (a b c d : ℕ) : sipserBlock det a b c d ≠ [] := by
  cases det <;> simp [sipserBlock]

private lemma sipserBlock_head (det : Bool) (a b c d : ℕ) :
    (sipserBlock det a b c d).head (sipserBlock_ne det a b c d) = a := by cases det <;> rfl

private lemma sipserBlock_getLast (det : Bool) (a b c d : ℕ) :
    (sipserBlock det a b c d).getLast (sipserBlock_ne det a b c d) = d := by cases det <;> rfl

private lemma sipserBlock_length (det : Bool) (a b c d : ℕ) :
    (sipserBlock det a b c d).length = if det then 4 else 3 := by cases det <;> rfl

private lemma sipserBlock_isChain {R : ℕ → ℕ → Prop} {det : Bool} {a b c d : ℕ}
    (hab : R a b) (hdet : det = true → R b c ∧ R c d) (hskip : det = false → R b d) :
    (sipserBlock det a b c d).IsChain R := by
  cases det
  · exact List.isChain_cons_cons.mpr ⟨hab, List.isChain_cons_cons.mpr
      ⟨hskip rfl, List.isChain_singleton d⟩⟩
  · exact List.isChain_cons_cons.mpr ⟨hab, List.isChain_cons_cons.mpr
      ⟨(hdet rfl).1, List.isChain_cons_cons.mpr ⟨(hdet rfl).2, List.isChain_singleton d⟩⟩⟩

private lemma sipserBlock_mem_iff (det : Bool) (a b c d x : ℕ) :
    x ∈ sipserBlock det a b c d ↔ x = a ∨ x = b ∨ (det = true ∧ x = c) ∨ x = d := by
  cases det <;> simp [sipserBlock]

private lemma threeSATToDirHamST_mem_of_sat (Φ : ThreeSATInstance)
    (hsat : Φ ∈ threeSATLanguage) :
    threeSATToDirHamST Φ ∈ dirHamSTLanguage := by
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff] at hsat
  obtain ⟨τ, hτ⟩ := hsat
  let nv := Φ.numVars; let m := Φ.clauses.length
  let row := sipserRowIdx nv m; let cl := sipserClauseIdx nv m
  let R : ℕ → ℕ → Prop := fun u v ↦ sipserAdjBool Φ u v = true
  have hdet_ex : ∀ j < m, ∃ i : Fin nv, clauseHasLit Φ j i.val (τ i) = true := fun j hj ↦ by
    obtain ⟨i, pol, hlit, hval⟩ :=
      (clause_satisfies_iff_exists_clauseHasLit hj τ).mp (hτ _ (List.getElem_mem hj))
    exact ⟨i, hval ▸ hlit⟩
  let detVar : ℕ → ℕ := fun j ↦ if hj : j < m then (Classical.choose (hdet_ex j hj)).val else 0
  have hdet_spec : ∀ j (hj : j < m),
      ∃ hi : detVar j < nv, clauseHasLit Φ j (detVar j) (τ ⟨detVar j, hi⟩) = true := fun j hj ↦ by
      dsimp only [detVar]; split_ifs
      exact ⟨(Classical.choose (hdet_ex j hj)).isLt, Classical.choose_spec (hdet_ex j hj)⟩
  have hdet_lit : ∀ {j i} (hj : j < m) (hi : i < nv),
      (detVar j == i) = true → clauseHasLit Φ j i (τ ⟨i, hi⟩) = true := fun {j i} hj hi hdet ↦ by
      obtain ⟨hi', hlit⟩ := hdet_spec j hj
      have hdet_eq : detVar j = i := beq_iff_eq.mp hdet
      have hfin : (⟨detVar j, hi'⟩ : Fin nv) = ⟨i, hi⟩ := Fin.ext hdet_eq
      have hlit' : clauseHasLit Φ j i (τ ⟨detVar j, hi'⟩) = true := hdet_eq ▸ hlit
      rw [← hfin]; exact hlit'
  let blockLR : ℕ → ℕ → List ℕ := fun i j ↦
    sipserBlock (detVar j == i) (row i (3 * j)) (row i (3 * j + 1)) (cl j) (row i (3 * j + 2))
  let blockRL : ℕ → ℕ → List ℕ := fun i j ↦
    sipserBlock (detVar j == i) (row i (3 * j + 3)) (row i (3 * j + 2)) (cl j) (row i (3 * j + 1))
  let rowList : ℕ → List ℕ := fun i ↦
    if hi : i < nv then
      if τ ⟨i, hi⟩ then
        sipserSepIdx i :: ((List.range m).flatMap (blockLR i) ++ [row i (3 * m)])
      else
        sipserSepIdx i :: ((List.range m).reverse.flatMap (blockRL i) ++ [row i 0])
    else []
  let L : List ℕ := (List.range nv).flatMap rowList ++ [nv]
  have hrow_ne : ∀ i < nv, rowList i ≠ [] := fun i hi ↦ by
    dsimp only [rowList]; split_ifs <;> exact List.cons_ne_nil _ _
  have hrow_head : ∀ i (hi : i < nv), (rowList i).head (hrow_ne i hi) = sipserSepIdx i :=
    fun i hi ↦ by dsimp only [rowList]; split_ifs <;> rfl
  have hrow_last : ∀ i (hi : i < nv),
      (rowList i).getLast (hrow_ne i hi) = if τ ⟨i, hi⟩ then row i (3 * m) else row i 0 :=
    fun i hi ↦ by dsimp only [rowList]; split_ifs <;>
        rw [List.getLast_cons (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)),
          List.getLast_append_right (List.cons_ne_nil _ _), List.getLast_singleton]
  have hrow_chain : ∀ i < nv, (rowList i).IsChain R := fun i hi ↦ by
    dsimp only [rowList]; split_ifs with hτi
    · have hflat : ((List.range m).flatMap (blockLR i)).IsChain R :=
        isChain_flatMap_range R (blockLR i) m (fun _ _ ↦ sipserBlock_ne _ _ _ _ _)
          (fun j hj ↦ sipserBlock_isChain (sipserAdj_horiz_succ Φ hi (by omega))
            (fun hdet ↦ (sipserAdj_clause_detour Φ hi hj).1 (hτi ▸ hdet_lit hj hi hdet))
            (fun _ ↦ sipserAdj_horiz_succ Φ hi (by omega)))
          (fun j hj ↦ by
            dsimp only [blockLR]; rw [sipserBlock_getLast, sipserBlock_head]
            exact sipserAdj_horiz_succ Φ hi (by omega))
      refine isChain_cons_flatMap_append R (sipserSepIdx i) (row i (3 * m))
        (blockLR i) m (fun _ _ ↦ sipserBlock_ne _ _ _ _ _) hflat
        (fun hm0 ↦ by simpa [hm0] using (sipserAdj_sep_row Φ hi).1)
        (fun _ ↦ by dsimp only [blockLR]; rw [sipserBlock_head]; exact (sipserAdj_sep_row Φ hi).1)
        (fun _ ↦ by
          dsimp only [blockLR]; rw [sipserBlock_getLast]
          have hlast : row i (3 * m) = row i (3 * (m - 1) + 2 + 1) := by
            dsimp only [row, sipserRowIdx]; omega
          rw [hlast]; exact sipserAdj_horiz_succ Φ hi (by omega))
    · have hrev : (List.range m).reverse = (List.range m).map (fun d ↦ m - 1 - d) := by
        refine List.ext_getElem (by simp) fun d _ _ ↦ ?_; simp [List.getElem_reverse]
      rw [hrev, List.flatMap_map]
      let g : ℕ → List ℕ := fun d ↦ blockRL i (m - 1 - d)
      have hflat : ((List.range m).flatMap g).IsChain R :=
        isChain_flatMap_range R g m (fun _ _ ↦ sipserBlock_ne _ _ _ _ _)
          (fun d hd ↦ sipserBlock_isChain (sipserAdj_horiz_pred Φ hi (by omega) (by omega))
            (fun hdet ↦ (sipserAdj_clause_detour Φ hi (by omega)).2
              ((Bool.eq_false_iff.mpr hτi) ▸ hdet_lit (by omega) hi hdet))
            (fun _ ↦ sipserAdj_horiz_pred Φ hi (by omega) (by omega)))
          (fun d hd ↦ by
            dsimp only [g, blockRL]; rw [sipserBlock_getLast, sipserBlock_head]
            have hpred := sipserAdj_horiz_pred Φ hi (k := 3 * (m - 1 - d) + 1) (by omega) (by omega)
            convert hpred using 2; omega)
      refine isChain_cons_flatMap_append R (sipserSepIdx i) (row i 0)
        g m (fun _ _ ↦ sipserBlock_ne _ _ _ _ _) hflat
        (fun hm0 ↦ by
          have hsep2 := (sipserAdj_sep_row Φ hi).2
          rw [show 3 * Φ.clauses.length = 0 by dsimp only [m] at hm0; omega] at hsep2; exact hsep2)
        (fun _ ↦ by
          dsimp only [g, blockRL]; rw [sipserBlock_head, show 3 * (m - 1 - 0) + 3 = 3 * m by omega]
          exact (sipserAdj_sep_row Φ hi).2)
        (fun _ ↦ by
          dsimp only [g, blockRL]; rw [sipserBlock_getLast, show m - 1 - (m - 1) = 0 by omega]
          exact sipserAdj_horiz_pred Φ hi (by omega) (by omega))
  have hL_chain : L.IsChain R := by
    cases hnv_eq : nv with
    | zero => simp [L, hnv_eq]
    | succ nv' =>
      have hnv_lt : nv' < nv := by omega
      have hflat : ((List.range (nv' + 1)).flatMap rowList).IsChain R := by
        refine isChain_flatMap_range R rowList (nv' + 1) (fun i _ ↦ hrow_ne i (by omega))
          (fun i _ ↦ hrow_chain i (by omega)) (fun i _ ↦ ?_)
        rw [hrow_last i (by omega), hrow_head (i + 1) (by omega)]
        split_ifs <;> [exact (sipserAdj_row_sep Φ (by omega)).2;
          exact (sipserAdj_row_sep Φ (by omega)).1]
      have hflat_ne : ((List.range (nv' + 1)).flatMap rowList) ≠ [] := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        exact List.append_ne_nil_of_right_ne_nil _ (hrow_ne nv' hnv_lt)
      dsimp only [L]; rw [hnv_eq]; refine isChain_append_singleton R _ hflat_ne _ hflat ?_
      have hne_app : ((List.range nv').flatMap rowList ++ rowList nv') ≠ [] :=
        List.append_ne_nil_of_right_ne_nil _ (hrow_ne nv' hnv_lt)
      have hlast_flat : ((List.range (nv' + 1)).flatMap rowList).getLast? =
          some (if τ ⟨nv', hnv_lt⟩ then row nv' (3 * m) else row nv' 0) := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          List.getLast?_eq_some_getLast hne_app, List.getLast_append_right (hrow_ne nv' hnv_lt),
          hrow_last nv' hnv_lt]
      rw [List.getLast?_eq_some_getLast hflat_ne] at hlast_flat
      rw [Option.some.inj hlast_flat, show nv' + 1 = sipserSepIdx nv by simp [sipserSepIdx, hnv_eq]]
      split_ifs <;> [simpa [hnv_eq] using (sipserAdj_row_sep Φ hnv_lt).2;
        simpa [hnv_eq] using (sipserAdj_row_sep Φ hnv_lt).1]
  have hrow_len : ∀ i < nv,
      (rowList i).length = (3 * m + 2) + ((List.range m).filter (fun j ↦ detVar j == i)).length :=
    fun i _ ↦ by
      dsimp only [rowList]; split_ifs
      · rw [List.length_cons, List.length_append, List.length_singleton, List.length_flatMap,
          List.map_congr_left (fun j _ ↦ sipserBlock_length (detVar j == i) ..),
          sum_if_four_three]; omega
      · rw [List.length_cons, List.length_append, List.length_singleton, List.length_flatMap,
          List.map_reverse, List.sum_reverse,
          List.map_congr_left (fun j _ ↦ sipserBlock_length (detVar j == i) ..),
          sum_if_four_three]; omega
  have hL_len : L.length = sipserNumVerts nv m := by
    dsimp only [L]
    rw [List.length_append, List.length_singleton, List.length_flatMap,
      List.map_congr_left fun i hi ↦ hrow_len i (List.mem_range.mp hi),
      sum_map_add, sum_range_const,
      sum_filter_partition detVar m nv fun j hj ↦ (hdet_spec j hj).1,
      show 3 * m + 2 = (3 * m + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    dsimp only [sipserNumVerts]; omega
  have hL_cov : ∀ x < sipserNumVerts nv m, x ∈ L := fun x hx ↦ by
    dsimp only [L]; rw [List.mem_append, List.mem_singleton, List.mem_flatMap]
    by_cases hsep : x < nv
    · refine .inl ⟨x, List.mem_range.mpr hsep, ?_⟩
      dsimp only [rowList]; rw [dite_eq_left hsep]; split_ifs <;> exact List.mem_cons_self ..
    · by_cases hnv_eq : x = nv
      · exact .inr hnv_eq
      · left; by_cases hrow : x < (nv + 1) + nv * (3 * m + 1)
        · obtain ⟨i, k, hi, hk, rfl⟩ := eq_sipserRowIdx_of_range (by omega) hrow
          refine ⟨i, List.mem_range.mpr hi, ?_⟩
          dsimp only [rowList]; rw [dite_eq_left hi]; split_ifs <;>
            simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false, List.mem_flatMap]
          · by_cases hk_end : k = 3 * m
            · exact .inr (.inr (by subst hk_end; rfl))
            · refine .inr (.inl ⟨k / 3, List.mem_range.mpr (by omega), ?_⟩)
              dsimp only [blockLR]; rw [sipserBlock_mem_iff]
              rcases (by omega : k = 3 * (k / 3) ∨ k = 3 * (k / 3) + 1 ∨ k = 3 * (k / 3) + 2) with
                h | h | h
              · exact .inl (congrArg (row i) h)
              · exact .inr (.inl (congrArg (row i) h))
              · exact .inr (.inr (.inr (congrArg (row i) h)))
          · by_cases hk_zero : k = 0
            · exact .inr (.inr (by subst hk_zero; rfl))
            · let j := (k - 1) / 3; have hj : j < m := by omega
              refine .inr (.inl ⟨j, List.mem_reverse.mpr (List.mem_range.mpr hj), ?_⟩)
              dsimp only [blockRL]; rw [sipserBlock_mem_iff]
              rcases (by omega : k = 3 * j + 3 ∨ k = 3 * j + 2 ∨ k = 3 * j + 1) with h | h | h
              · exact .inl (congrArg (row i) h)
              · exact .inr (.inl (congrArg (row i) h))
              · exact .inr (.inr (.inr (congrArg (row i) h)))
        · let j := x - ((nv + 1) + nv * (3 * m + 1))
          have hj : j < m := by dsimp only [sipserNumVerts] at hx; omega
          have hx_eq : x = cl j := by dsimp only [cl, sipserClauseIdx]; omega
          obtain ⟨hi_det, _⟩ := hdet_spec j hj
          refine ⟨detVar j, List.mem_range.mpr hi_det, ?_⟩
          dsimp only [rowList]; rw [dite_eq_left hi_det]; split_ifs <;>
            simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false, List.mem_flatMap]
          · exact .inr (.inl ⟨j, List.mem_range.mpr hj,
              by simp [blockLR, sipserBlock_mem_iff, hx_eq]⟩)
          · exact .inr (.inl ⟨j, List.mem_reverse.mpr (List.mem_range.mpr hj),
              by simp [blockRL, sipserBlock_mem_iff, hx_eq]⟩)
  have hL_lt : ∀ x ∈ L, x < sipserNumVerts nv m := fun x hx ↦ by
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_flatMap.mp hx with ⟨i, hi, hxi⟩
      have hin : i < nv := List.mem_range.mp hi
      dsimp only [rowList] at hxi; rw [dite_eq_left hin] at hxi
      split_ifs at hxi <;> rcases List.mem_cons.mp hxi with rfl | hxi
      · exact sipserSepIdx_lt hin.le
      · rcases List.mem_append.mp hxi with hxi | hxi
        · rcases List.mem_flatMap.mp hxi with ⟨j, hj, hxj⟩
          have hjm : j < m := List.mem_range.mp hj; rw [sipserBlock_mem_iff] at hxj
          rcases hxj with rfl | rfl | ⟨_, rfl⟩ | rfl <;>
            first | exact sipserRowIdx_lt hin (by omega) | exact sipserClauseIdx_lt hjm
        · rw [List.mem_singleton] at hxi; subst hxi; exact sipserRowIdx_lt hin (by omega)
      · exact sipserSepIdx_lt hin.le
      · rcases List.mem_append.mp hxi with hxi | hxi
        · rcases List.mem_flatMap.mp hxi with ⟨j, hj, hxj⟩
          have hjm : j < m := List.mem_range.mp (List.mem_reverse.mp hj)
          rw [sipserBlock_mem_iff] at hxj
          rcases hxj with rfl | rfl | ⟨_, rfl⟩ | rfl <;>
            first | exact sipserRowIdx_lt hin (by omega) | exact sipserClauseIdx_lt hjm
        · rw [List.mem_singleton] at hxi; subst hxi; exact sipserRowIdx_lt hin (by omega)
    · rw [List.mem_singleton] at hx; subst hx; dsimp only [sipserNumVerts]; omega
  have hL_nodup : L.Nodup := by
    have hle1 : sipserNumVerts nv m ≤ L.toFinset.card := by
      simpa using Finset.card_le_card fun x hx ↦
        List.mem_toFinset.mpr (hL_cov x (Finset.mem_range.mp hx))
    have hle2 : L.toFinset.card ≤ L.length := List.toFinset_card_le L
    have hcard : L.toFinset.card = L.dedup.length := rfl
    exact List.dedup_eq_self.mp ((List.dedup_sublist L).eq_of_length (by omega))
  let P : List (Fin (threeSATToDirHamST Φ).n) := L.pmap (fun x hx ↦ ⟨x, hx⟩) hL_lt
  have hL_ne : L ≠ [] := by simp [L]
  refine (mem_dirHamSTLanguage_iff).mpr ⟨P, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, fun v ↦ ?_⟩
  · intro hnil; have hlen : P.length = L.length := List.length_pmap ..
    rw [hnil, List.length_nil, hL_len] at hlen; dsimp only [sipserNumVerts] at hlen; omega
  · exact List.Nodup.pmap (fun _ _ _ _ h ↦ Fin.ext_iff.mp h) hL_nodup
  · exact isChain_pmap_of _ hL_lt _ (hL_chain.imp fun _ _ h _ _ ↦ h)
  · refine (head?_pmap_of_ne_nil hL_ne (fun x hx ↦ (⟨x, hx⟩ : Fin (threeSATToDirHamST Φ).n))
      hL_lt).trans ?_
    congr 1; ext; cases hnv_eq : nv with
    | zero => simp [L, hnv_eq]
    | succ nv' =>
      have hflat_nv : ((List.range nv).flatMap rowList) ≠ [] := by
        rw [hnv_eq, List.range_succ_eq_map, List.flatMap_cons]
        exact List.append_ne_nil_of_left_ne_nil (hrow_ne 0 (by omega)) _
      dsimp only [L]; rw [List.head_append_of_ne_nil hflat_nv]
      simp only [hnv_eq, List.range_succ_eq_map, List.flatMap_cons]
      rw [List.head_append_of_ne_nil (hrow_ne 0 (by omega))]; exact hrow_head 0 (by omega)
  · refine (getLast?_pmap_of_ne_nil hL_ne
      (fun x hx ↦ (⟨x, hx⟩ : Fin (threeSATToDirHamST Φ).n)) hL_lt).trans ?_
    congr 1; ext; dsimp only [L]
    rw [List.getLast_append_right (List.cons_ne_nil _ _), List.getLast_singleton]; rfl
  · exact List.mem_pmap.mpr ⟨v.val, hL_cov v.val v.isLt, Fin.ext rfl⟩

/-! ### Section 3: Soundness of Sipser's Reduction -/

private lemma sipserBuf_out_endpt (Φ : ThreeSATInstance) {i k v : ℕ}
    (hi : i < Φ.numVars) (hm : 0 < Φ.clauses.length) (hk : k = 0 ∨ k = 3 * Φ.clauses.length)
    (hv : v < sipserNumVerts Φ.numVars Φ.clauses.length)
    (h : sipserAdjBool Φ (sipserRowIdx Φ.numVars Φ.clauses.length i k) v = true) :
    v = sipserSepIdx (i + 1) ∨
      v = sipserRowIdx Φ.numVars Φ.clauses.length i
        (if k = 0 then 1 else 3 * Φ.clauses.length - 1) := by
  rcases sipserAdj_out_row Φ hi (by omega) hv h with
    ⟨_, h⟩ | ⟨h1, h⟩ | ⟨h0, h⟩ | ⟨_, _, _, ⟨h1, _⟩ | ⟨h2, _⟩⟩
  · exact Or.inl h
  · rcases hk with rfl | rfl
    · exact Or.inr (by simpa using h)
    · omega
  · rcases hk with rfl | rfl
    · omega
    · exact Or.inr (by simp [show 3 * Φ.clauses.length ≠ 0 by omega, h])
  · rcases hk with rfl | rfl <;> omega
  · rcases hk with rfl | rfl <;> omega

private lemma sipserBuf_in_endpt (Φ : ThreeSATInstance) {u i k : ℕ}
    (hi : i < Φ.numVars) (hm : 0 < Φ.clauses.length) (hk : k = 0 ∨ k = 3 * Φ.clauses.length)
    (h : sipserAdjBool Φ u (sipserRowIdx Φ.numVars Φ.clauses.length i k) = true) :
    u = sipserSepIdx i ∨
      u = sipserRowIdx Φ.numVars Φ.clauses.length i
        (if k = 0 then 1 else 3 * Φ.clauses.length - 1) := by
  rcases sipserAdj_in_row Φ hi (by omega) h with
    ⟨_, h⟩ | ⟨h0, h⟩ | ⟨h1, h⟩ | ⟨_, _, _, ⟨h1, _⟩ | ⟨h2, _⟩⟩
  · exact Or.inl h
  · rcases hk with rfl | rfl
    · omega
    · exact Or.inr (by simp [show 3 * Φ.clauses.length ≠ 0 by omega, h])
  · rcases hk with rfl | rfl
    · exact Or.inr (by simpa using h)
    · omega
  · rcases hk with rfl | rfl <;> omega
  · rcases hk with rfl | rfl <;> omega

private lemma sipserBufMid_out (Φ : ThreeSATInstance) {i j v : ℕ}
    (hi : i < Φ.numVars) (hj0 : 0 < j) (hjm : j < Φ.clauses.length)
    (hv : v < sipserNumVerts Φ.numVars Φ.clauses.length)
    (h : sipserAdjBool Φ (sipserRowIdx Φ.numVars Φ.clauses.length i (3 * j)) v = true) :
    v = sipserRowIdx Φ.numVars Φ.clauses.length i (3 * j - 1) ∨
      v = sipserRowIdx Φ.numVars Φ.clauses.length i (3 * j + 1) := by
  rcases sipserAdj_out_row Φ hi (by omega) hv h with
    ⟨h0, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, ⟨h1, _⟩ | ⟨h2, _⟩⟩
  · omega
  · exact Or.inr h
  · exact Or.inl h
  · omega
  · omega

private lemma sipserBufMid_in (Φ : ThreeSATInstance) {u i j : ℕ}
    (hi : i < Φ.numVars) (hj0 : 0 < j) (hjm : j < Φ.clauses.length)
    (h : sipserAdjBool Φ u (sipserRowIdx Φ.numVars Φ.clauses.length i (3 * j)) = true) :
    u = sipserRowIdx Φ.numVars Φ.clauses.length i (3 * j - 1) ∨
      u = sipserRowIdx Φ.numVars Φ.clauses.length i (3 * j + 1) := by
  rcases sipserAdj_in_row Φ hi (by omega) h with
    ⟨h0, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, _, ⟨h1, _⟩ | ⟨h2, _⟩⟩
  · omega
  · exact Or.inl h
  · exact Or.inr h
  · omega
  · omega

private lemma sipserGate_out (Φ : ThreeSATInstance) {i j b v : ℕ}
    (hi : i < Φ.numVars) (hj : j < Φ.clauses.length) (hb : b = 1 ∨ b = 2)
    (hv : v < sipserNumVerts Φ.numVars Φ.clauses.length)
    (h : sipserAdjBool Φ (sipserRowIdx Φ.numVars Φ.clauses.length i (3 * j + b)) v = true) :
    v = sipserRowIdx Φ.numVars Φ.clauses.length i (3 * j + b - 1) ∨
      v = sipserRowIdx Φ.numVars Φ.clauses.length i (3 * j + b + 1) ∨
      v = sipserClauseIdx Φ.numVars Φ.clauses.length j := by
  rcases sipserAdj_out_row Φ hi (by omega) hv h with
    ⟨h0, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨j', _, rfl, ⟨h1, _⟩ | ⟨h2, _⟩⟩
  · omega
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · have : j' = j := by omega
    subst this; exact Or.inr (Or.inr rfl)
  · have : j' = j := by omega
    subst this; exact Or.inr (Or.inr rfl)

private lemma sat_of_threeSATToDirHamST_mem (Φ : ThreeSATInstance)
    (hmem : threeSATToDirHamST Φ ∈ dirHamSTLanguage) :
    Φ ∈ threeSATLanguage := by
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  let nv := Φ.numVars; let m := Φ.clauses.length
  let row := sipserRowIdx nv m; let cl := sipserClauseIdx nv m
  by_cases hm : m = 0
  · refine ⟨fun _ ↦ true, fun c hc ↦ ?_⟩
    rw [List.eq_nil_of_length_eq_zero hm] at hc; cases hc
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  have hnv_pos : 0 < nv := Nat.lt_of_le_of_lt (Nat.zero_le _) (Φ.clauses[0]'hm_pos).1.1.isLt
  rw [mem_dirHamSTLanguage_iff, Digraph.hasDirectedHamiltonPathBetween_fin_iff_exists_equiv] at hmem
  dsimp only [threeSATToDirHamST] at hmem
  obtain ⟨f, hf0, hflast, hfadj⟩ := hmem
  let N := sipserNumVerts nv m
  have hN0 : 0 < N := by dsimp only [N, sipserNumVerts]; omega
  have hNnv : nv < N := by dsimp only [N, sipserNumVerts]; omega
  let idx : ℕ → ℕ := fun u ↦ if hu : u < N then (f.symm ⟨u, hu⟩).val else 0
  have hidx_eq : ∀ {u} (hu : u < N), idx u = (f.symm ⟨u, hu⟩).val := fun hu ↦ dite_eq_left hu
  have hidx_lt : ∀ {u}, u < N → idx u < N := fun {u} hu ↦ by
    rw [hidx_eq hu]; exact (f.symm ⟨u, hu⟩).isLt
  have hidx_inj : ∀ {u v}, u < N → v < N → idx u = idx v → u = v := fun {u v} hu hv heq ↦ by
    rw [hidx_eq hu, hidx_eq hv] at heq; exact congrArg Fin.val (f.symm.injective (Fin.ext heq))
  have hidx_zero : idx 0 = 0 := by
    rw [hidx_eq hN0]; exact congrArg Fin.val (f.symm_apply_eq.mpr hf0.symm)
  have hidx_nv : idx nv = N - 1 := by
    rw [hidx_eq hNnv]; exact congrArg Fin.val (f.symm_apply_eq.mpr hflast.symm)
  have hsucc : ∀ {u}, u < N → u ≠ nv →
      ∃ v < N, idx v = idx u + 1 ∧ sipserAdjBool Φ u v = true := fun {u} hu hne ↦ by
    let k := idx u; have hk_lt : k < N := hidx_lt hu
    have hk_ne : k ≠ N - 1 := fun heq ↦ hne (hidx_inj hu hNnv (heq.trans hidx_nv.symm))
    have h1 : k < N - 1 := by omega
    have h2 : k + 1 < N := by omega
    let v := (f ⟨k + 1, h2⟩).val; have hv : v < N := (f ⟨k + 1, h2⟩).isLt
    have hiv : idx v = k + 1 := by
      rw [hidx_eq hv, Fin.eta (f ⟨k + 1, h2⟩)]
      exact congrArg Fin.val (f.symm_apply_apply ⟨k + 1, h2⟩)
    have hadj := hfadj ⟨k, h1⟩
    have hfp : f ⟨k, by omega⟩ = ⟨u, hu⟩ := by
      rw [show (⟨k, by omega⟩ : Fin N) = f.symm ⟨u, hu⟩ from Fin.ext (hidx_eq hu),
        f.apply_symm_apply]
    change sipserAdjBool Φ (f ⟨k, _⟩).val (f ⟨k + 1, _⟩).val = true at hadj
    rw [hfp] at hadj; exact ⟨v, hv, hiv, hadj⟩
  have hpred : ∀ {v}, v < N → v ≠ 0 →
      ∃ u < N, idx u + 1 = idx v ∧ sipserAdjBool Φ u v = true := fun {v} hv hne ↦ by
    let k := idx v; have hk_lt : k < N := hidx_lt hv
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun heq ↦
      hne (hidx_inj hv hN0 (heq.trans hidx_zero.symm))
    have h1 : k - 1 < N - 1 := by omega
    have h2 : k - 1 < N := by omega
    have h3 : (k - 1) + 1 < N := by dsimp only [k] at hk_pos ⊢; omega
    let u := (f ⟨k - 1, h2⟩).val; have hu : u < N := (f ⟨k - 1, h2⟩).isLt
    have hiu : idx u + 1 = k := by
      have hval : (f.symm ⟨u, hu⟩).val = k - 1 := congrArg Fin.val (f.symm_apply_apply ⟨k - 1, h2⟩)
      rw [hidx_eq hu, hval]; dsimp only [k] at hk_pos ⊢; omega
    have hadj := hfadj ⟨k - 1, h1⟩
    have hfp1 : f ⟨(k - 1) + 1, h3⟩ = ⟨v, hv⟩ := by
      have hk_eq : (k - 1) + 1 = idx v := by dsimp only [k]; omega
      rw [show (⟨(k - 1) + 1, h3⟩ : Fin N) = f.symm ⟨v, hv⟩ from Fin.ext (hk_eq.trans (hidx_eq hv)),
        f.apply_symm_apply]
    change sipserAdjBool Φ (f ⟨k - 1, _⟩).val (f ⟨(k - 1) + 1, _⟩).val = true at hadj
    rw [hfp1] at hadj; exact ⟨u, hu, hiu, hadj⟩
  have hrow_lt : ∀ i k, i < nv → k < 3 * m + 1 → row i k < N := fun _ _ ↦ sipserRowIdx_lt
  have hcl_lt : ∀ j, j < m → cl j < N := fun _ ↦ sipserClauseIdx_lt
  have hsep_lt : ∀ i, i ≤ nv → i < N := fun _ ↦ sipserSepIdx_lt
  have hrow_ne_nv : ∀ i k, row i k ≠ nv := fun _ _ ↦ by dsimp only [row, sipserRowIdx]; omega
  have hrow_ne0 : ∀ i k, row i k ≠ 0 := fun _ _ ↦ by dsimp only [row, sipserRowIdx]; omega
  have hrow_inj : ∀ {i} (k₁ k₂), i < nv → k₁ < 3 * m + 1 → k₂ < 3 * m + 1 →
      idx (row i k₁) = idx (row i k₂) → k₁ = k₂ := fun {i} k₁ k₂ hi hk₁ hk₂ heq ↦ by
    have := hidx_inj (hrow_lt i k₁ hi hk₁) (hrow_lt i k₂ hi hk₂) heq
    dsimp only [row, sipserRowIdx] at this; omega
  have hrow_ne_cl : ∀ {i} (k j), i < nv → k < 3 * m + 1 → j < m →
      idx (row i k) ≠ idx (cl j) := fun {i} k j hi hk hj heq ↦ by
    have h1 := hidx_inj (hrow_lt i k hi hk) (hcl_lt j hj) heq
    have h2 := sipserRowIdx_lt_baseCl (m := m) hi hk; dsimp only [row, cl, sipserClauseIdx] at h1
    omega
  have hother_false : ∀ i (hi : i < nv) (k₀ k₁ : ℕ),
      (k₀ = 0 ∨ k₀ = 3 * m) → (k₁ = 0 ∨ k₁ = 3 * m) → k₀ ≠ k₁ →
      idx (row i k₀) = idx i + 1 → idx (sipserSepIdx (i + 1)) = idx (row i k₀) + 1 → False := by
    intro i hi k₀ k₁ hk₀ hk₁ hne h0 hsep
    obtain ⟨u, hu, hiu, hadj_in⟩ := hpred (hrow_lt i k₁ hi (by omega)) (hrow_ne0 i k₁)
    rcases sipserBuf_in_endpt Φ hi hm_pos hk₁ hadj_in with hu_sep | rfl
    · rw [hu_sep, sipserSepIdx_def] at hiu
      exact hne (hrow_inj k₁ k₀ hi (by omega) (by omega) (hiu.symm.trans h0.symm)).symm
    · obtain ⟨w, hw, hiw, hadj_out⟩ := hsucc (hrow_lt i k₁ hi (by omega)) (hrow_ne_nv i k₁)
      rcases sipserBuf_out_endpt Φ hi hm_pos hk₁ hw hadj_out with hw_sep | rfl
      · rw [hw_sep] at hiw; exact hne (hrow_inj k₁ k₀ hi (by omega) (by omega) (by omega)).symm
      · have heq := hidx_inj hw hu (by omega); omega
  have hpropLR : ∀ i (hi : i < nv), idx (row i 0) = idx i + 1 → ∀ j ≤ m,
      idx (row i (3 * j)) = idx (if j = 0 then i else row i (3 * j - 1)) + 1 := by
    intro i hi h0 j; induction j with
    | zero => intro _; simpa using h0
    | succ j ih =>
      intro hjm; have hj : j < m := by omega
      have hprev := ih (by omega)
      have hL_idx : idx (row i (3 * j + 1)) = idx (row i (3 * j)) + 1 := by
        obtain ⟨v, hv, hiv, hadj⟩ := hsucc (hrow_lt i (3 * j) hi (by omega)) (hrow_ne_nv i _)
        rcases eq_or_ne j 0 with rfl | hj0
        · rcases sipserBuf_out_endpt Φ hi hm_pos (.inl rfl) hv hadj with hv_sep | rfl
          · exact (hother_false i hi 0 (3 * m) (.inl rfl) (.inr rfl) (by omega) h0
              (hv_sep ▸ hiv)).elim
          · simpa using hiv
        · rcases sipserBufMid_out Φ hi (Nat.pos_of_ne_zero hj0) hj hv hadj with rfl | rfl
          · rw [ite_eq_right hj0] at hprev
            exact absurd (hrow_inj (3 * j - 1) (3 * j) hi (by omega) (by omega)
              (by change idx (row i (3 * j - 1)) = idx (row i (3 * j)) + 1 at hiv; omega))
              (by omega)
          · exact hiv
      have hR_idx : idx (row i (3 * j + 2)) = idx (row i (3 * j + 1)) + 1 ∨
          idx (cl j) = idx (row i (3 * j + 1)) + 1 := by
        obtain ⟨v, hv, hiv, hadj⟩ := hsucc (hrow_lt i (3 * j + 1) hi (by omega)) (hrow_ne_nv i _)
        rcases sipserGate_out Φ hi hj (.inl rfl) hv hadj with rfl | rfl | rfl
        · rw [show sipserRowIdx nv m i (3 * j + 1 - 1) = row i (3 * j) from
            congrArg (row i) (by omega)] at hiv; omega
        · exact .inl hiv
        · exact .inr hiv
      rw [ite_eq_right (by omega), show 3 * (j + 1) - 1 = 3 * j + 2 by omega]
      obtain ⟨v, hv, hiv, hadj⟩ := hsucc (hrow_lt i (3 * j + 2) hi (by omega)) (hrow_ne_nv i _)
      rcases sipserGate_out Φ hi hj (.inr rfl) hv hadj with rfl | rfl | rfl
      · have hiv' : idx (row i (3 * j + 1)) = idx (row i (3 * j + 2)) + 1 := by
          simpa only [row, nv, m, show 3 * j + 2 - 1 = 3 * j + 1 by omega] using hiv
        exact absurd (hrow_inj (3 * j) (3 * j + 2) hi (by omega) (by omega)
          (Nat.add_right_cancel (hL_idx.symm.trans hiv'))) (by omega)
      · exact hiv
      · exfalso; change idx (cl j) = idx (row i (3 * j + 2)) + 1 at hiv
        rcases hR_idx with hR_eq | hcl_eq
        · rcases eq_or_ne (j + 1) m with hjm' | hjm'
          · obtain ⟨u, _, hiu, hadj_in⟩ :=
              hpred (hrow_lt i (3 * (j + 1)) hi (by omega)) (hrow_ne0 i _)
            have hBR : row i (3 * (j + 1)) = row i (3 * m) := congrArg (row i) (by omega)
            rw [hBR] at hadj_in
            rcases sipserBuf_in_endpt Φ hi hm_pos (.inr rfl) hadj_in with hu_sep | rfl
            · rw [hu_sep, sipserSepIdx_def] at hiu
              exact absurd (hrow_inj (3 * (j + 1)) 0 hi (by omega) (by omega) (by omega)) (by omega)
            · have hne3 : 3 * Φ.clauses.length ≠ 0 := by omega
              rw [ite_eq_right hne3, show sipserRowIdx nv m i (3 * Φ.clauses.length - 1) =
                row i (3 * j + 2) from congrArg (row i) (by omega)] at hiu
              exact hrow_ne_cl (3 * (j + 1)) j hi (by omega) hj (by omega)
          · obtain ⟨u, hu, hiu, hadj_in⟩ :=
              hpred (hrow_lt i (3 * (j + 1)) hi (by omega)) (hrow_ne0 i _)
            rcases sipserBufMid_in Φ hi (by omega) (by omega) hadj_in with rfl | rfl
            · rw [show sipserRowIdx nv m i (3 * (j + 1) - 1) = row i (3 * j + 2) from
                congrArg (row i) (by omega)] at hiu
              exact hrow_ne_cl (3 * (j + 1)) j hi (by omega) hj (by omega)
            · obtain ⟨w, hw, hiw, hadj_out⟩ :=
                hsucc (hrow_lt i (3 * (j + 1)) hi (by omega)) (hrow_ne_nv i _)
              rcases sipserBufMid_out Φ hi (by omega) (by omega) hw hadj_out with rfl | rfl
              · have hiw' : idx (row i (3 * j + 2)) = idx (row i (3 * (j + 1))) + 1 := by
                  simpa only [row, nv, m, show 3 * (j + 1) - 1 = 3 * j + 2 by omega] using hiw
                exact absurd (hrow_inj (3 * (j + 1)) (3 * j + 1) hi (by omega) (by omega)
                  (Nat.add_right_cancel (hiw'.symm.trans hR_eq))) (by omega)
              · have heq := hidx_inj hw hu (by omega); dsimp only [sipserRowIdx] at heq; omega
        · exact absurd (hrow_inj (3 * j + 2) (3 * j + 1) hi (by omega) (by omega) (by omega))
            (by omega)
  have hpropRL : ∀ i (hi : i < nv), idx (row i 0) ≠ idx i + 1 → ∀ d ≤ m,
      idx (row i (3 * (m - d))) =
        idx (if d = 0 then i else row i (3 * (m - d) + 1)) + 1 := fun i hi hne0 d ↦ by
    have hm_idx : idx (row i (3 * m)) = idx i + 1 := by
      obtain ⟨v, _, hiv, hadj⟩ := hsucc (hsep_lt i hi.le) (by omega)
      rcases sipserAdj_out_sep Φ hi.le hadj with ⟨_, rfl | rfl⟩
      · exact absurd hiv hne0
      · exact hiv
    induction d with
    | zero => intro _; simpa using hm_idx
    | succ d ih =>
      intro hdm; have hd : d < m := by omega
      have hprev := ih (by omega)
      let j := m - (d + 1); have hj : j < m := by omega
      rw [show m - d = j + 1 by omega] at hprev
      have hR_idx : idx (row i (3 * j + 2)) = idx (row i (3 * (j + 1))) + 1 := by
        rcases eq_or_ne d 0 with rfl | hd0
        · have hBR : row i (3 * (j + 1)) = row i (3 * m) := congrArg (row i) (by omega)
          obtain ⟨v, hv, hiv, hadj⟩ := hsucc (hrow_lt i (3 * m) hi (by omega)) (hrow_ne_nv i _)
          rcases sipserBuf_out_endpt Φ hi hm_pos (.inr rfl) hv hadj with hv_sep | rfl
          · exact (hother_false i hi (3 * m) 0 (.inr rfl) (.inl rfl) (by omega)
              hm_idx (hv_sep ▸ hiv)).elim
          · have hne3 : 3 * Φ.clauses.length ≠ 0 := by omega
            rw [ite_eq_right hne3, show sipserRowIdx nv m i (3 * Φ.clauses.length - 1) =
              row i (3 * j + 2) from congrArg (row i) (by omega), ← hBR] at hiv; exact hiv
        · obtain ⟨v, hv, hiv, hadj⟩ :=
            hsucc (hrow_lt i (3 * (j + 1)) hi (by omega)) (hrow_ne_nv i _)
          rcases sipserBufMid_out Φ hi (by omega) (by omega) hv hadj with rfl | rfl
          · exact hiv
          · rw [ite_eq_right hd0] at hprev
            exact absurd (hrow_inj (3 * (j + 1) + 1) (3 * (j + 1)) hi (by omega) (by omega)
              (by change idx (row i (3 * (j + 1) + 1)) = _ at hiv; omega)) (by omega)
      have hL_idx : idx (row i (3 * j + 1)) = idx (row i (3 * j + 2)) + 1 ∨
          idx (cl j) = idx (row i (3 * j + 2)) + 1 := by
        obtain ⟨v, hv, hiv, hadj⟩ := hsucc (hrow_lt i (3 * j + 2) hi (by omega)) (hrow_ne_nv i _)
        rcases sipserGate_out Φ hi hj (.inr rfl) hv hadj with rfl | rfl | rfl
        · rw [show sipserRowIdx nv m i (3 * j + 2 - 1) = row i (3 * j + 1) from
            congrArg (row i) (by omega)] at hiv; exact .inl hiv
        · rw [show sipserRowIdx nv m i (3 * j + 2 + 1) = row i (3 * (j + 1)) from
            congrArg (row i) (by omega)] at hiv
          exact absurd (hrow_inj (3 * (j + 1)) (3 * j + 2) hi (by omega) (by omega) (by omega))
            (by omega)
        · exact .inr hiv
      rw [ite_eq_right (by omega)]
      obtain ⟨v, hv, hiv, hadj⟩ := hsucc (hrow_lt i (3 * j + 1) hi (by omega)) (hrow_ne_nv i _)
      rcases sipserGate_out Φ hi hj (.inl rfl) hv hadj with rfl | rfl | rfl
      · rw [show sipserRowIdx nv m i (3 * j + 1 - 1) = row i (3 * j) from
          congrArg (row i) (by omega)] at hiv; exact hiv
      · have hiv' : idx (row i (3 * j + 2)) = idx (row i (3 * j + 1)) + 1 := hiv
        exact absurd (hrow_inj (3 * (j + 1)) (3 * j + 1) hi (by omega) (by omega)
          (Nat.add_right_cancel (hR_idx.symm.trans hiv'))) (by omega)
      · exfalso; change idx (cl j) = idx (row i (3 * j + 1)) + 1 at hiv
        rcases hL_idx with hL_eq | hcl_eq
        · rcases eq_or_ne j 0 with hj0 | hj0
          · obtain ⟨u, _, hiu, hadj_in⟩ :=
              hpred (hrow_lt i (3 * j) hi (by omega)) (hrow_ne0 i _)
            have hBL0 : row i (3 * j) = row i 0 := congrArg (row i) (by omega)
            rw [hBL0] at hadj_in
            rcases sipserBuf_in_endpt Φ hi hm_pos (.inl rfl) hadj_in with hu_sep | rfl
            · rw [hu_sep, sipserSepIdx_def, hBL0] at hiu; exact hne0 hiu.symm
            · have hif : (if (0 : ℕ) = 0 then 1 else 3 * Φ.clauses.length - 1) = 1 := rfl
              rw [hif, show sipserRowIdx nv m i 1 = row i (3 * j + 1) from
                congrArg (row i) (by omega)] at hiu
              exact hrow_ne_cl (3 * j) j hi (by omega) hj (by omega)
          · obtain ⟨u, hu, hiu, hadj_in⟩ :=
              hpred (hrow_lt i (3 * j) hi (by omega)) (hrow_ne0 i _)
            rcases sipserBufMid_in Φ hi (Nat.pos_of_ne_zero hj0) hj hadj_in with rfl | rfl
            · obtain ⟨w, hw, hiw, hadj_out⟩ :=
                hsucc (hrow_lt i (3 * j) hi (by omega)) (hrow_ne_nv i _)
              rcases sipserBufMid_out Φ hi (Nat.pos_of_ne_zero hj0) hj hw hadj_out with
                rfl | rfl
              · have heq := hidx_inj hw hu (by omega); dsimp only [sipserRowIdx] at heq; omega
              · have hiw' : idx (row i (3 * j + 1)) = idx (row i (3 * j)) + 1 := hiw
                exact absurd (hrow_inj (3 * j) (3 * j + 2) hi (by omega) (by omega)
                  (Nat.add_right_cancel (hiw'.symm.trans hL_eq))) (by omega)
            · change idx (row i (3 * j + 1)) + 1 = _ at hiu
              exact hrow_ne_cl (3 * j) j hi (by omega) hj (by omega)
        · exact absurd (hrow_inj (3 * j + 1) (3 * j + 2) hi (by omega) (by omega) (by omega))
            (by omega)
  let τ : Fin nv → Bool := fun i ↦ decide (idx (row i.val 0) = idx i.val + 1)
  refine ⟨τ, fun c hc ↦ ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
  rw [clause_satisfies_iff_exists_clauseHasLit hj τ]
  have hcl_ne0 : cl j ≠ 0 := by dsimp only [cl, sipserClauseIdx]; omega
  obtain ⟨u, _, hiu, hadj⟩ := hpred (hcl_lt j hj) hcl_ne0
  obtain ⟨i, hi, ⟨rfl, hlit⟩ | ⟨rfl, hlit⟩⟩ := sipserAdj_in_clause Φ hadj
  · refine ⟨⟨i, hi⟩, true, hlit, ?_⟩; dsimp only [τ]; rw [decide_eq_true_iff]; by_contra hne0
    have hrl := hpropRL i hi hne0 (m - j) (by omega)
    rw [ite_eq_right (by omega), show m - (m - j) = j by omega] at hrl
    change idx (row i (3 * j + 1)) + 1 = idx (cl j) at hiu
    exact hrow_ne_cl (3 * j) j hi (by omega) hj (by omega)
  · refine ⟨⟨i, hi⟩, false, hlit, ?_⟩; dsimp only [τ]; rw [decide_eq_false_iff_not]; intro h0
    have hlr := hpropLR i hi h0 (j + 1) (by omega)
    rw [ite_eq_right (by omega), show 3 * (j + 1) - 1 = 3 * j + 2 by omega] at hlr
    change idx (row i (3 * j + 2)) + 1 = idx (cl j) at hiu
    exact hrow_ne_cl (3 * (j + 1)) j hi (by omega) hj (by omega)

/-- Exact soundness and completeness of Sipser's 3-SAT-to-Directed-$(s, t)$-Hamiltonian-Path
reduction: `threeSATToDirHamST Φ ∈ dirHamSTLanguage` if and only if `Φ ∈ threeSATLanguage`. -/
theorem threeSATToDirHamST_mem_iff (Φ : ThreeSATInstance) :
    threeSATToDirHamST Φ ∈ dirHamSTLanguage ↔ Φ ∈ threeSATLanguage :=
  ⟨sat_of_threeSATToDirHamST_mem Φ, threeSATToDirHamST_mem_of_sat Φ⟩

/-! ### Section 4: Polynomial-Time Computability, $\mathrm{NP}$-Completeness, and Witnesses -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma padd {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma psub {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma pdiv {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma pmod {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma ple {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x ≤ g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_le_unary

private lemma plt [Finite αΓ] {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (ple (padd hf (pconst 1)) hg).of_eq fun _ ↦
    Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma papp {f g : α → List Bool} (hf : ComputableInPolyTime ea id f)
    (hg : ComputableInPolyTime ea id g) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append
end LocalCombinators

private lemma flatMap_finRange_eq_range_mul {N : ℕ} (R : Fin N → Fin N → Bool) :
    ((List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦ R i j) =
      (List.range (N * N)).map fun idx ↦ if h : idx < N * N then
        R ⟨idx / N, Nat.div_lt_of_lt_mul h⟩
          ⟨idx % N, Nat.mod_lt idx (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h))⟩
      else false := by
  have hlen1 : ((List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦ R i j).length =
      N * N := by simp [List.length_flatMap, List.sum_replicate]
  refine List.ext_getElem (by simp [hlen1]) fun idx h1 _ ↦ ?_
  have h1' : idx < N * N := by simpa [hlen1] using h1
  have hdiv : idx / N < N := Nat.div_lt_of_lt_mul h1'
  have hmod : idx % N < N := Nat.mod_lt idx (Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt h1'))
  simp only [List.getElem_map, List.getElem_range, dite_eq_left h1']
  have hget : ((List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦ R i j)[idx]? =
      some (R ⟨idx / N, hdiv⟩ ⟨idx % N, hmod⟩) := by
    have hflat : ∀ (L : List (Fin N)) (k j : ℕ), j < N →
        (L.flatMap fun i ↦ (List.finRange N).map fun j' ↦ R i j')[k * N + j]? =
          (L[k]?).bind fun i ↦ ((List.finRange N).map fun j' ↦ R i j')[j]? := fun L ↦ by
      induction L with
      | nil => intro _ _ _; simp
      | cons a as ih =>
        intro k j hj; cases k with
        | zero =>
          simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero,
            Option.bind_some]; exact List.getElem?_append_left (by simp [hj])
        | succ k' =>
          have hle : N ≤ (k' + 1) * N := Nat.le_mul_of_pos_left N (Nat.succ_pos k')
          rw [List.flatMap_cons, List.getElem?_append_right (by simp; omega)]
          rw [show (k' + 1) * N + j - ((List.finRange N).map fun j' ↦ R a j').length = k' * N + j
            by rw [List.length_map, List.length_finRange, Nat.succ_mul]; omega]
          exact ih k' j hj
    conv_lhs => rw [← Nat.div_add_mod idx N, Nat.mul_comm N (idx / N)]
    rw [hflat (List.finRange N) (idx / N) (idx % N) hmod]; simp [hdiv, hmod]
  rw [List.getElem?_eq_getElem (hlen1 ▸ h1'), Option.some.injEq] at hget; exact hget

private lemma computableInPolyTime_buildHamBits {α : Type} (enc : α → List Bool)
    (numV src tgt : α → ℕ) (adjFn : α × ℕ × ℕ → Bool)
    (hnum : ComputableInPolyTime enc unaryUnit numV)
    (hsrc : ComputableInPolyTime enc unaryUnit src)
    (htgt : ComputableInPolyTime enc unaryUnit tgt)
    (hadj : ComputableInPolyTime (encodeProdList enc (encodeProdList unaryUnit unaryUnit))
      encodeBool adjFn) :
    ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun x ↦ oneHotBits (numV x) (src x) ++ oneHotBits (numV x) (tgt x) ++
        ((List.range (numV x * numV x)).map fun idx ↦ adjFn (x, idx / numV x, idx % numV x))) := by
  have h1 := (hnum.build_bool_list (peq psnd (pfst.comp hsrc))).of_eq
    (g := fun x ↦ oneHotBits (numV x) (src x)) fun _ ↦ rfl
  have h2 := (hnum.build_bool_list (peq psnd (pfst.comp htgt))).of_eq
    (g := fun x ↦ oneHotBits (numV x) (tgt x)) fun _ ↦ rfl
  have hN1 : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun p : α × ℕ ↦ numV p.1) := pfst.comp hnum
  exact papp (papp h1 h2) ((pmul hnum hnum).build_bool_list
    ((pfst.prodMk ((pdiv psnd hN1).prodMk (pmod psnd hN1))).comp hadj))

private lemma poly_clauseHasLit {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ)
    {fΦ : α → ThreeSATInstance} {fj fi : α → ℕ}
    (hΦ : ComputableInPolyTime ea encodeThreeSAT fΦ)
    (hj : ComputableInPolyTime ea unaryUnit fj) (hi : ComputableInPolyTime ea unaryUnit fi)
    (pol : Bool) :
    ComputableInPolyTime ea encodeBool (fun x ↦ clauseHasLit (fΦ x) (fj x) (fi x) pol) := by
  have hv1 := peq ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Var) hi
  have hp1 := ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit1Pol).beq_bool (pconst pol)
  have hv2 := peq ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Var) hi
  have hp2 := ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit2Pol).beq_bool (pconst pol)
  have hv3 := peq ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Var) hi
  have hp3 := ((hΦ.prodMk hj).comp computableInPolyTime_clauseLit3Pol).beq_bool (pconst pol)
  exact (((hv1.and hp1).or (hv2.and hp2)).or (hv3.and hp3)).of_eq fun _ ↦ rfl

/-- `threeSATToDirHamST` is computable in polynomial time from `encodeThreeSAT` to
`encodeDirHamST`. -/
theorem computableInPolyTime_threeSATToDirHamST :
    ComputableInPolyTime encodeThreeSAT encodeDirHamST threeSATToDirHamST := by
  let encQ := encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit)
  have hΦ : ComputableInPolyTime encQ encodeThreeSAT (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.1) :=
    pfst
  have hu : ComputableInPolyTime encQ unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.1) :=
    psnd.comp pfst
  have hv : ComputableInPolyTime encQ unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.2) :=
    psnd.comp psnd
  have hnv := hΦ.comp computableInPolyTime_numVars_threeSAT
  have hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hbaseRow := padd hnv (pconst 1); have hrowLen := padd (pmul (pconst 3) hm) (pconst 1)
  have hbaseCl := padd hbaseRow (pmul hnv hrowLen)
  have hiu := pdiv (psub hu hbaseRow) hrowLen; have hku := pmod (psub hu hbaseRow) hrowLen
  have hiv := pdiv (psub hv hbaseRow) hrowLen; have hkv := pmod (psub hv hbaseRow) hrowLen
  have hc1 := (plt hu hnv).and ((peq hv (padd hbaseRow (pmul hu hrowLen))).or
    (peq hv (padd (padd hbaseRow (pmul hu hrowLen)) (pmul (pconst 3) hm))))
  have hc2 := (((ple hbaseRow hu).and (plt hu hbaseCl)).and
    ((peq hku (pconst 0)).or (peq hku (pmul (pconst 3) hm)))).and (peq hv (padd hiu (pconst 1)))
  have hc3 := ((ple hbaseRow hu).and (plt hu hbaseCl)).and
    (((plt hku (pmul (pconst 3) hm)).and (peq hv (padd hu (pconst 1)))).or
     ((plt (pconst 0) hku).and (peq hv (psub hu (pconst 1)))))
  have hjv := psub hv hbaseCl
  have hlitVT := poly_clauseHasLit encQ hΦ hjv hiu true
  have hlitVF := poly_clauseHasLit encQ hΦ hjv hiu false
  have hc4 := ((((ple hbaseRow hu).and (plt hu hbaseCl)).and (ple hbaseCl hv)).and
    (plt hv (padd hbaseCl hm))).and
    (((peq hku (padd (pmul (pconst 3) hjv) (pconst 1))).and hlitVT).or
     ((peq hku (padd (pmul (pconst 3) hjv) (pconst 2))).and hlitVF))
  have hju := psub hu hbaseCl
  have hlitUT := poly_clauseHasLit encQ hΦ hju hiv true
  have hlitUF := poly_clauseHasLit encQ hΦ hju hiv false
  have hc5 := ((((ple hbaseCl hu).and (plt hu (padd hbaseCl hm))).and (ple hbaseRow hv)).and
    (plt hv hbaseCl)).and
    (((peq hkv (padd (pmul (pconst 3) hju) (pconst 2))).and hlitUT).or
     ((peq hkv (padd (pmul (pconst 3) hju) (pconst 1))).and hlitUF))
  have hadj : ComputableInPolyTime encQ encodeBool
      (fun q : ThreeSATInstance × ℕ × ℕ ↦ sipserAdjBool q.1 q.2.1 q.2.2) :=
    ((((hc1.or hc2).or hc3).or hc4).or hc5).of_eq fun _ ↦ rfl
  have hnumV : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ : ThreeSATInstance ↦ sipserNumVerts Φ.numVars Φ.clauses.length) :=
    padd (padd (padd computableInPolyTime_numVars_threeSAT (pconst 1))
      (pmul computableInPolyTime_numVars_threeSAT
        (padd (pmul (pconst 3) computableInPolyTime_numClauses_threeSAT) (pconst 1))))
      computableInPolyTime_numClauses_threeSAT
  refine (computableInPolyTime_buildHamBits encodeThreeSAT
    (fun Φ ↦ sipserNumVerts Φ.numVars Φ.clauses.length) (fun _ ↦ 0) (fun Φ ↦ Φ.numVars)
    (fun q ↦ sipserAdjBool q.1 q.2.1 q.2.2) hnumV (pconst 0)
    computableInPolyTime_numVars_threeSAT hadj).of_encode_eq fun Φ ↦ ?_
  rw [encodeDirHamST_def]; dsimp only [threeSATToDirHamST]; congr 1
  rw [encodeFinDigraph_def]; dsimp only; rw [flatMap_finRange_eq_range_mul]
  refine List.map_congr_left fun idx hidx ↦ ?_
  rw [dite_eq_left (List.mem_range.mp hidx)]
  change @decide (sipserAdjBool Φ _ _ = true) (Classical.propDecidable _) = sipserAdjBool Φ _ _
  exact Bool.eq_iff_iff.mpr (by simp)

/-- Polynomial-time many-one reduction from `threeSATLanguage` to `dirHamSTLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_dirHamST :
    PolyTimeManyOneReducible encodeThreeSAT encodeDirHamST threeSATLanguage dirHamSTLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToDirHamST, computableInPolyTime_threeSATToDirHamST,
      fun Φ ↦ (threeSATToDirHamST_mem_iff Φ).symm⟩

/-- `dirHamSTLanguage` is unconditionally $\mathrm{NP}$-hard under `encodeDirHamST`. -/
theorem dirHamSTLanguage_isNPHard : IsNPHard encodeDirHamST dirHamSTLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_dirHamST

/-- `dirHamSTLanguage` is unconditionally $\mathrm{NP}$-complete under `encodeDirHamST`. -/
theorem dirHamSTLanguage_isNPComplete : IsNPComplete encodeDirHamST dirHamSTLanguage :=
  IsNPComplete.of_threeSAT_reducible dirHamSTLanguage_inNP
    polyTimeManyOneReducible_threeSAT_dirHamST

/-- **$\mathrm{P} = \mathrm{NP}$ Collapse Criterion for Directed $(s, t)$-Hamiltonian Path**. -/
theorem inP_dirHamSTLanguage_iff_eq :
    InP encodeDirHamST dirHamSTLanguage ↔ {S : Set DirHamSTInstance | InP encodeDirHamST S} =
        {S : Set DirHamSTInstance | InNP encodeDirHamST S} :=
  dirHamSTLanguage_isNPComplete.inP_iff_eq

/-- Concrete yes-instance witness: `threeSATToDirHamST satWitnessThreeSAT ∈ dirHamSTLanguage`. -/
theorem threeSATToDirHamST_satWitness_mem :
    threeSATToDirHamST satWitnessThreeSAT ∈ dirHamSTLanguage :=
  (threeSATToDirHamST_mem_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem

/-- Concrete no-instance witness: `threeSATToDirHamST unsatWitnessThreeSAT ∉ dirHamSTLanguage`. -/
theorem threeSATToDirHamST_unsatWitness_not_mem :
    threeSATToDirHamST unsatWitnessThreeSAT ∉ dirHamSTLanguage := fun h ↦
  unsatWitnessThreeSAT_not_mem ((threeSATToDirHamST_mem_iff unsatWitnessThreeSAT).mp h)

end Computability
