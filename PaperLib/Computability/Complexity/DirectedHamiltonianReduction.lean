module

public import PaperLib.Computability.Complexity.DirectedHamiltonian.Construction
public import PaperLib.Computability.Complexity.DirectedHamiltonian
public import PaperLib.Computability.Complexity.ThreeSAT

import PaperLib.Computability.Complexity.CookLevin.Reduction
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Karp Reduction from 3-SAT to Directed Hamiltonian Cycle and $\mathrm{NP}$-Completeness

Proves soundness, polynomial-time computability on multi-stack Turing machines (`ArrayMachine`),
and unconditional $\mathrm{NP}$-completeness for the canonical 3-SAT to Directed Hamiltonian Cycle
Karp reduction `Computability.threeSATToDirectedHamiltonian` constructed in
`PaperLib.Computability.Complexity.DirectedHamiltonian.Construction`.

## Main results

- Soundness and exact Karp equivalence:
  `Computability.threeSATToDirectedHamiltonian_mem_minThree_iff`,
  `Computability.threeSATToDirectedHamiltonian_mem_iff`
- Polynomial-time computability and reductions:
  `Computability.computableInPolyTime_threeSATToDirectedHamiltonian`,
  `Computability.polyTimeManyOneReducible_threeSAT_directedHamiltonian`,
  `Computability.polyTimeManyOneReducible_threeSAT_directedHamiltonianMinThree`
- Unconditional $\mathrm{NP}$-hardness, $\mathrm{NP}$-completeness, $\mathrm{P} = \mathrm{NP}$
  collapse criteria, and concrete non-vacuity separation witnesses:
  `Computability.directedHamiltonianLanguage_isNPHard`,
  `Computability.directedHamiltonianLanguage_isNPComplete`,
  `Computability.directedHamiltonianMinThreeLanguage_isNPHard`,
  `Computability.directedHamiltonianMinThreeLanguage_isNPComplete`,
  `Computability.inP_directedHamiltonianLanguage_iff_eq`,
  `Computability.inP_directedHamiltonianMinThreeLanguage_iff_eq`,
  `Computability.threeSATToDirectedHamiltonian_satWitness_mem`,
  `Computability.threeSATToDirectedHamiltonian_unsatWitness_not_mem`

## References

* Mohammed Ghannam, Ambros Gleixner, Gioni Mexi, Edward Lam, *A Numerically-safe
  Branch-Price-and-Cut Algorithm for the Length-Constrained Cycle Partition Problem*,
  arXiv:2607.15837 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Computability

/-! ### Section 1: Local Coordinate Helpers and Core Equivalence -/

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

private lemma threeSATToDirectedHamiltonian_eq_core {Φ : ThreeSATInstance} (h : 1 ≤ Φ.numVars) :
    threeSATToDirectedHamiltonian Φ = threeSATToDirectedHamiltonianCore Φ := by
  have hne : Φ.numVars ≠ 0 := by omega
  rw [threeSATToDirectedHamiltonian_def, ite_eq_right_iff.mpr (fun h0 ↦ (hne h0).elim)]
  rfl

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

private lemma mul_add_eq_inj {a b c d W : ℕ} (hb : b < W) (hd : d < W)
    (h : a * W + b = c * W + d) : a = c ∧ b = d := by
  have hW : 0 < W := by omega
  have h1 := congrArg (· / W) h
  have h2 := congrArg (· % W) h
  rw [Nat.mul_comm a W, Nat.mul_comm c W, Nat.mul_add_div hW, Nat.mul_add_div hW,
    Nat.div_eq_of_lt hb, Nat.div_eq_of_lt hd] at h1
  rw [Nat.mul_comm a W, Nat.mul_comm c W, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hd] at h2
  omega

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

private lemma clauseHasLit_iff_of_lt (Φ : ThreeSATInstance) {j : ℕ}
    (hj : j < Φ.clauses.length) (i : Fin Φ.numVars) (pol : Bool) :
    clauseHasLit Φ j i.val pol = true ↔
      ((Φ.clauses[j]'hj).1.1 = i ∧ (Φ.clauses[j]'hj).1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.1.1 = i ∧ (Φ.clauses[j]'hj).2.1.2 = pol) ∨
      ((Φ.clauses[j]'hj).2.2.1 = i ∧ (Φ.clauses[j]'hj).2.2.2 = pol) := by
  simp only [clauseHasLit, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    clauseLit1Var_of_lt hj, clauseLit1Pol_of_lt hj, clauseLit2Var_of_lt hj,
    clauseLit2Pol_of_lt hj, clauseLit3Var_of_lt hj, clauseLit3Pol_of_lt hj, Fin.ext_iff, or_assoc]

private lemma satisfies_of_clauseHasLit (Φ : ThreeSATInstance) {j : ℕ}
    (hj : j < Φ.clauses.length) {i : Fin Φ.numVars} {τ : Fin Φ.numVars → Bool}
    (h : clauseHasLit Φ j i.val (τ i) = true) : (Φ.clauses[j]'hj).Satisfies τ := by
  rw [ThreeSATClause.satisfies_iff]
  rcases (clauseHasLit_iff_of_lt Φ hj i (τ i)).mp h with ⟨rfl, hp⟩ | ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · exact Or.inl hp.symm
  · exact Or.inr (Or.inl hp.symm)
  · exact Or.inr (Or.inr hp.symm)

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

/-! ### Section 2: Neighbor Inversion, Sweep Forcing, and Soundness -/

private lemma fwdStep_bounds {Φ : ThreeSATInstance} {a b : ℕ}
    (h : dhcFwdStep Φ a b = true) :
    Φ.numVars + 1 ≤ a ∧ a < (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) ∧
    Φ.numVars + 1 ≤ b ∧ b < (Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3) := by
  simp only [dhcFwdStep, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨ha1, ha2⟩, hmod⟩, hb⟩
  let W := 3 * Φ.clauses.length + 3; let off := a - (Φ.numVars + 1)
  have hq : off / W < Φ.numVars :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm]; dsimp [off, W]; omega)
  have hdm := Nat.div_add_mod off W
  rw [mul_comm] at hdm
  have hmul : (off / W + 1) * W ≤ Φ.numVars * W := Nat.mul_le_mul_right W hq
  rw [Nat.add_one_mul] at hmul
  dsimp [off, W] at hdm hmul hmod
  exact ⟨ha1, ha2, by omega, by omega⟩

private lemma fwdStep_pred_of_rowV {Φ : ThreeSATInstance} {i k z : ℕ} (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3)
    (h : dhcFwdStep Φ z (rowV Φ i k hi hk).val = true) :
    1 ≤ k ∧ z = (rowV Φ i (k - 1) hi (by omega)).val := by
  simp only [dhcFwdStep, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hzlo, _⟩, hmod⟩, hz1⟩
  have h1 : 1 ≤ k := by
    by_contra hk0
    have hk' : k = 0 := by omega
    subst hk'
    have hi0 : 1 ≤ i := Nat.pos_of_ne_zero fun hiz ↦ by
      simp only [rowV, hiz, zero_mul, add_zero] at hz1; omega
    let W := 3 * Φ.clauses.length + 3
    have hmul : i * W = (i - 1) * W + W := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, Nat.add_one_mul]
    have hsub : z - (Φ.numVars + 1) = (i - 1) * W + (W - 1) := by
      dsimp [rowV, W] at hz1 hzlo hmul ⊢; omega
    have hm : (z - (Φ.numVars + 1)) % W = W - 1 := by
      rw [hsub, Nat.mul_comm (i - 1) W, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    dsimp [W] at hm hmod; omega
  exact ⟨h1, by dsimp [rowV] at hz1 ⊢; omega⟩

private lemma adj_from_hubV (Φ : ThreeSATInstance) {i : ℕ} (hi : i < Φ.numVars)
    {y : Fin (dhcN Φ)} (h : (dhcDigraph Φ).Adj (hubV Φ i) y) :
    y = rowV Φ i 0 hi ∨ y = rowV Φ i (3 * Φ.clauses.length + 2) hi := by
  rw [core_adj_iff, dhcEdge_true_iff] at h
  rcases h with ⟨hx, _⟩ | ⟨_, hy⟩ | ⟨hy1, _, hx⟩ | hfs | ⟨_, _, hxlo, _⟩ | ⟨hxlo, _⟩
  · exfalso; dsimp [hubV] at hx; omega
  · rcases hy with hy | hy
    · left; exact Fin.ext (by dsimp [hubV, rowV] at hy ⊢; omega)
    · right; exact Fin.ext (by dsimp [hubV, rowV] at hy ⊢; exact hy)
  · exfalso; dsimp [hubV] at hx; rcases hx with hx | hx <;> omega
  · exfalso; rcases hfs with hfs | hfs <;>
      obtain ⟨hlo, _, _, _⟩ := fwdStep_bounds hfs <;> dsimp [hubV] at * <;> omega
  · exfalso; dsimp [hubV] at hxlo; omega
  · exfalso; dsimp [hubV] at hxlo; omega

private lemma adj_from_rowV (Φ : ThreeSATInstance) {i k : ℕ} (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3) {y : Fin (dhcN Φ)}
    (h : (dhcDigraph Φ).Adj (rowV Φ i k hi hk) y) :
    (y.val = i + 1 ∧ (k = 0 ∨ k = 3 * Φ.clauses.length + 2)) ∨
    (k + 1 < 3 * Φ.clauses.length + 3 ∧ y.val = (rowV Φ i k hi hk).val + 1) ∨
    (1 ≤ k ∧ y.val + 1 = (rowV Φ i k hi hk).val) ∨
    (∃ (j : ℕ) (hj : j < Φ.clauses.length), y = clV Φ j hj ∧
      ((k = 3 * j + 2 ∧ clauseHasLit Φ j i true = true) ∨
       (k = 3 * j + 3 ∧ clauseHasLit Φ j i false = true))) := by
  rcases rowV_off_div_mod Φ hi hk with ⟨hdiv, hmod, hlo, hhi⟩
  rw [core_adj_iff, dhcEdge_true_iff] at h
  rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨hy1, hyn, hx⟩ | (hfs | hfs) |
      ⟨hc1, hc2, _, _, hcl⟩ | ⟨hc1, _⟩
  · exfalso; omega
  · exfalso; omega
  · left; rcases hx with hx | hx
    · rcases mul_add_eq_inj hk (by omega) (by dsimp [rowV] at hx; omega :
          i * (3 * Φ.clauses.length + 3) + k = (y.val - 1) * (3 * Φ.clauses.length + 3) + 0)
        with ⟨ha, hb⟩; exact ⟨by omega, Or.inl hb⟩
    · rcases mul_add_eq_inj hk (by omega) (by dsimp [rowV] at hx; omega :
          i * (3 * Φ.clauses.length + 3) + k =
            (y.val - 1) * (3 * Φ.clauses.length + 3) + (3 * Φ.clauses.length + 2))
        with ⟨ha, hb⟩; exact ⟨by omega, Or.inr hb⟩
  · simp only [dhcFwdStep, Bool.and_eq_true, decide_eq_true_eq] at hfs
    right; left; rw [hmod] at hfs; exact ⟨hfs.1.2, hfs.2⟩
  · have hpr := fwdStep_pred_of_rowV hi hk hfs
    right; right; left; exact ⟨hpr.1, by dsimp [rowV] at hpr ⊢; omega⟩
  · right; right; right
    let j := y.val - ((Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3))
    refine ⟨j, by dsimp [j]; omega, Fin.ext (by dsimp [clV, j]; omega), ?_⟩
    rw [hdiv, hmod] at hcl; exact hcl
  · exfalso; omega

private lemma adj_to_rowV (Φ : ThreeSATInstance) {i k : ℕ} (hi : i < Φ.numVars)
    (hk : k < 3 * Φ.clauses.length + 3) {x : Fin (dhcN Φ)}
    (h : (dhcDigraph Φ).Adj x (rowV Φ i k hi hk)) :
    (x.val = i ∧ (k = 0 ∨ k = 3 * Φ.clauses.length + 2)) ∨
    (1 ≤ k ∧ x.val + 1 = (rowV Φ i k hi hk).val) ∨
    (k + 1 < 3 * Φ.clauses.length + 3 ∧ x.val = (rowV Φ i k hi hk).val + 1) ∨
    (∃ (j : ℕ) (hj : j < Φ.clauses.length), x = clV Φ j hj ∧
      ((k = 3 * j + 3 ∧ clauseHasLit Φ j i true = true) ∨
       (k = 3 * j + 2 ∧ clauseHasLit Φ j i false = true))) := by
  rcases rowV_off_div_mod Φ hi hk with ⟨hdiv, hmod, hlo, hhi⟩
  rw [core_adj_iff, dhcEdge_true_iff] at h
  rcases h with ⟨_, hy⟩ | ⟨hxn, hy⟩ | ⟨hy1, _⟩ | (hfs | hfs) |
      ⟨hc1, _⟩ | ⟨hc1, hc2, _, _, hcl⟩
  · exfalso; omega
  · left; rcases hy with hy | hy
    · rcases mul_add_eq_inj hk (by omega) (by dsimp [rowV] at hy; omega :
          i * (3 * Φ.clauses.length + 3) + k = x.val * (3 * Φ.clauses.length + 3) + 0)
        with ⟨ha, hb⟩; exact ⟨ha.symm, Or.inl hb⟩
    · rcases mul_add_eq_inj hk (by omega) (by dsimp [rowV] at hy; omega :
          i * (3 * Φ.clauses.length + 3) + k =
            x.val * (3 * Φ.clauses.length + 3) + (3 * Φ.clauses.length + 2))
        with ⟨ha, hb⟩; exact ⟨ha.symm, Or.inr hb⟩
  · exfalso; omega
  · have hpr := fwdStep_pred_of_rowV hi hk hfs
    right; left; exact ⟨hpr.1, by dsimp [rowV] at hpr ⊢; omega⟩
  · simp only [dhcFwdStep, Bool.and_eq_true, decide_eq_true_eq] at hfs
    right; right; left; rw [hmod] at hfs; exact ⟨hfs.1.2, hfs.2⟩
  · exfalso; omega
  · right; right; right
    let j := x.val - ((Φ.numVars + 1) + Φ.numVars * (3 * Φ.clauses.length + 3))
    refine ⟨j, by dsimp [j]; omega, Fin.ext (by dsimp [clV, j]; omega), ?_⟩
    rw [hdiv, hmod] at hcl; exact hcl

private lemma adj_to_clV (Φ : ThreeSATInstance) {j : ℕ} (hj : j < Φ.clauses.length)
    {x : Fin (dhcN Φ)} (h : (dhcDigraph Φ).Adj x (clV Φ j hj)) :
    ∃ (i : Fin Φ.numVars),
      (x = rowV Φ i.val (3 * j + 2) i.isLt ∧ clauseHasLit Φ j i.val true = true) ∨
      (x = rowV Φ i.val (3 * j + 3) i.isLt ∧ clauseHasLit Φ j i.val false = true) := by
  rw [core_adj_iff, dhcEdge_true_iff] at h
  rcases h with ⟨_, hy⟩ | ⟨hxn, hy⟩ | ⟨_, hyn, _⟩ | (hfs | hfs) |
      ⟨_, _, hlo, hhi, hcl⟩ | ⟨_, _, _, hyhi, _⟩
  · exfalso; dsimp [clV] at hy; omega
  · exfalso
    have hxW : x.val * (3 * Φ.clauses.length + 3) + (3 * Φ.clauses.length + 2) <
        Φ.numVars * (3 * Φ.clauses.length + 3) := by
      have h1 := Nat.mul_le_mul_right (3 * Φ.clauses.length + 3) hxn
      rw [Nat.add_one_mul] at h1; omega
    dsimp [clV] at hy; rcases hy with hy | hy <;> omega
  · exfalso; dsimp [clV] at hyn; omega
  · exfalso; obtain ⟨_, _, _, hb⟩ := fwdStep_bounds hfs; dsimp [clV] at hb; omega
  · exfalso; obtain ⟨_, hb, _, _⟩ := fwdStep_bounds hfs; dsimp [clV] at hb; omega
  · let W := 3 * Φ.clauses.length + 3; let offX := x.val - (Φ.numVars + 1)
    have hjy : (clV Φ j hj).val - ((Φ.numVars + 1) + Φ.numVars * W) = j := by
      dsimp [clV, W]; omega
    rw [hjy] at hcl
    have hi : offX / W < Φ.numVars :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; dsimp [offX, W]; omega)
    have hdm : offX / W * W + offX % W = offX := by rw [mul_comm]; exact Nat.div_add_mod offX W
    dsimp only [offX, W] at hdm
    refine ⟨⟨offX / W, hi⟩, ?_⟩
    rcases hcl with ⟨hmod, hlit⟩ | ⟨hmod, hlit⟩
    · left; refine ⟨Fin.ext ?_, hlit⟩
      dsimp [rowV, offX, W]; rw [hmod] at hdm; omega
    · right; refine ⟨Fin.ext ?_, hlit⟩
      dsimp [rowV, offX, W]; rw [hmod] at hdm; omega
  · exfalso; dsimp [clV] at hyhi; omega

private lemma adj_sep_out (Φ : ThreeSATInstance) {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j ≤ Φ.clauses.length) {y : Fin (dhcN Φ)}
    (h : (dhcDigraph Φ).Adj (rowV Φ i (3 * j + 1) hi) y) :
    y = rowV Φ i (3 * j) hi ∨ y = rowV Φ i (3 * j + 2) hi := by
  rcases adj_from_rowV Φ hi (by omega) h with
    ⟨_, h0 | hR⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, _, _, ⟨hk, _⟩ | ⟨hk, _⟩⟩ <;> try omega
  · right; exact Fin.ext (by dsimp [rowV] at hy ⊢; omega)
  · left; exact Fin.ext (by dsimp [rowV] at hy ⊢; omega)

private lemma adj_sep_in (Φ : ThreeSATInstance) {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j ≤ Φ.clauses.length) {x : Fin (dhcN Φ)}
    (h : (dhcDigraph Φ).Adj x (rowV Φ i (3 * j + 1) hi)) :
    x = rowV Φ i (3 * j) hi ∨ x = rowV Φ i (3 * j + 2) hi := by
  rcases adj_to_rowV Φ hi (by omega) h with
    ⟨_, h0 | hR⟩ | ⟨_, hx⟩ | ⟨_, hx⟩ | ⟨_, _, _, ⟨hk, _⟩ | ⟨hk, _⟩⟩ <;> try omega
  · left; exact Fin.ext (by dsimp [rowV] at hx ⊢; omega)
  · right; exact Fin.ext (by dsimp [rowV] at hx ⊢; omega)

private lemma adj_u_out (Φ : ThreeSATInstance) {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j < Φ.clauses.length) {y : Fin (dhcN Φ)}
    (h : (dhcDigraph Φ).Adj (rowV Φ i (3 * j + 2) hi) y) :
    y = rowV Φ i (3 * j + 1) hi ∨ y = rowV Φ i (3 * j + 3) hi ∨
      (y = clV Φ j hj ∧ clauseHasLit Φ j i true = true) := by
  rcases adj_from_rowV Φ hi (by omega) h with
    ⟨_, h0 | hR⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨j', hj', rfl, ⟨hk, hl⟩ | ⟨hk, _⟩⟩ <;> try omega
  · right; left; exact Fin.ext (by dsimp [rowV] at hy ⊢; omega)
  · left; exact Fin.ext (by dsimp [rowV] at hy ⊢; omega)
  · obtain rfl : j' = j := by omega
    right; right; exact ⟨Fin.ext (by simp [clV]), hl⟩

private lemma adj_v_out (Φ : ThreeSATInstance) {i j : ℕ} (hi : i < Φ.numVars)
    (hj : j < Φ.clauses.length) {y : Fin (dhcN Φ)}
    (h : (dhcDigraph Φ).Adj (rowV Φ i (3 * j + 3) hi) y) :
    y = rowV Φ i (3 * j + 2) hi ∨ y = rowV Φ i (3 * j + 4) hi ∨
      (y = clV Φ j hj ∧ clauseHasLit Φ j i false = true) := by
  rcases adj_from_rowV Φ hi (by omega) h with
    ⟨_, h0 | hR⟩ | ⟨_, hy⟩ | ⟨_, hy⟩ | ⟨j', hj', rfl, ⟨hk, _⟩ | ⟨hk, hl⟩⟩ <;> try omega
  · right; left; exact Fin.ext (by dsimp [rowV] at hy ⊢; omega)
  · left; exact Fin.ext (by dsimp [rowV] at hy ⊢; omega)
  · obtain rfl : j' = j := by omega
    right; right; exact ⟨Fin.ext (by simp [clV]), hl⟩

private lemma sep_forced_left {Φ : ThreeSATInstance} {σ : Equiv.Perm (Fin (dhcN Φ))}
    (hadj : ∀ x, (dhcDigraph Φ).Adj x (σ x))
    (hno2 : ∀ x, σ (σ x) ≠ x) {i t : ℕ} (hi : i < Φ.numVars) (ht : t ≤ Φ.clauses.length)
    (h_in : σ.symm (rowV Φ i (3 * t + 1) hi) ≠ rowV Φ i (3 * t) hi)
    (h_out : σ (rowV Φ i (3 * t + 1) hi) ≠ rowV Φ i (3 * t) hi) : False := by
  have hs_out : σ (rowV Φ i (3 * t + 1) hi) = rowV Φ i (3 * t + 2) hi :=
    (adj_sep_out Φ hi ht (hadj _)).resolve_left h_out
  have hs_in : σ.symm (rowV Φ i (3 * t + 1) hi) = rowV Φ i (3 * t + 2) hi :=
    (adj_sep_in Φ hi ht (by simpa using hadj (σ.symm _))).resolve_left h_in
  exact hno2 _ (by rw [hs_out, ← hs_in, σ.apply_symm_apply])

private lemma sep_forced_right {Φ : ThreeSATInstance} {σ : Equiv.Perm (Fin (dhcN Φ))}
    (hadj : ∀ x, (dhcDigraph Φ).Adj x (σ x))
    (hno2 : ∀ x, σ (σ x) ≠ x) {i t : ℕ} (hi : i < Φ.numVars) (ht : t ≤ Φ.clauses.length)
    (h_in : σ.symm (rowV Φ i (3 * t + 1) hi) ≠ rowV Φ i (3 * t + 2) hi)
    (h_out : σ (rowV Φ i (3 * t + 1) hi) ≠ rowV Φ i (3 * t + 2) hi) : False := by
  have hs_out : σ (rowV Φ i (3 * t + 1) hi) = rowV Φ i (3 * t) hi :=
    (adj_sep_out Φ hi ht (hadj _)).resolve_right h_out
  have hs_in : σ.symm (rowV Φ i (3 * t + 1) hi) = rowV Φ i (3 * t) hi :=
    (adj_sep_in Φ hi ht (by simpa using hadj (σ.symm _))).resolve_right h_in
  exact hno2 _ (by rw [hs_out, ← hs_in, σ.apply_symm_apply])

private lemma fwd_sweep (Φ : ThreeSATInstance) (σ : Equiv.Perm (Fin (dhcN Φ)))
    (hadj : ∀ x, (dhcDigraph Φ).Adj x (σ x))
    (hno2 : ∀ x, σ (σ x) ≠ x) {i : ℕ} (hi : i < Φ.numVars)
    (hstart : σ (hubV Φ i) = rowV Φ i 0 hi) :
    ∀ (k : ℕ) (hk : k ≤ Φ.clauses.length),
      σ (rowV Φ i (3 * k) hi (by omega)) = rowV Φ i (3 * k + 1) hi (by omega) ∧
      ∀ j (hj : j < k),
        σ (rowV Φ i (3 * j + 3) hi (by omega)) = rowV Φ i (3 * j + 4) hi (by omega) := by
  intro k; induction k with
  | zero =>
    intro hk
    refine ⟨?_, fun j hj ↦ by omega⟩
    have h_out : σ (rowV Φ i 1 hi) ≠ rowV Φ i 0 hi := fun he ↦ by
      have := congrArg Fin.val (σ.injective (he.trans hstart.symm))
      dsimp [hubV, rowV] at this; omega
    have h0 : rowV Φ i (3 * 0) hi (by omega) = rowV Φ i 0 hi := Fin.ext (by dsimp [rowV])
    have h1 : rowV Φ i (3 * 0 + 1) hi (by omega) = rowV Φ i 1 hi := Fin.ext (by dsimp [rowV])
    rw [h0, h1]
    by_contra hne
    refine sep_forced_left hadj hno2 hi (Nat.zero_le _) (fun he ↦ hne ?_) (fun he ↦ h_out ?_)
    · rw [← he, σ.apply_symm_apply]
    · exact he
  | succ k ih =>
    intro hk
    rcases ih (by omega) with ⟨hprev, hlt⟩
    have hjk : k < Φ.clauses.length := by omega
    have hsep : σ (rowV Φ i (3 * k + 1) hi) = rowV Φ i (3 * k + 2) hi :=
      (adj_sep_out Φ hi (by omega) (hadj _)).resolve_left fun hp ↦ hno2 _ (by rw [hprev, hp])
    have h3 : rowV Φ i (3 * (k + 1)) hi (by omega) = rowV Φ i (3 * k + 3) hi :=
      Fin.ext (by dsimp [rowV]; omega)
    have h4 : rowV Φ i (3 * (k + 1) + 1) hi (by omega) = rowV Φ i (3 * k + 4) hi :=
      Fin.ext (by dsimp [rowV]; omega)
    have hv_eq : σ (rowV Φ i (3 * k + 3) hi) = rowV Φ i (3 * k + 4) hi := by
      rcases adj_u_out Φ hi hjk (hadj _) with hs | hv | ⟨hc, _⟩
      · exact (hno2 _ (by rw [hsep, hs])).elim
      · rcases adj_v_out Φ hi hjk (hadj _) with hu | hnext | ⟨hcl, _⟩
        · exact (hno2 _ (by rw [hv, hu])).elim
        · exact hnext
        · exfalso
          refine sep_forced_left hadj hno2 hi (by omega : k + 1 ≤ Φ.clauses.length)
            (fun he ↦ ?_) (fun he ↦ ?_)
          · rw [h4, h3] at he
            have h1 : clV Φ k hjk = rowV Φ i (3 * k + 4) hi := by
              rw [← hcl, ← he, σ.apply_symm_apply]
            have hlt :=
              (rowV_off_div_mod Φ hi (by omega : 3 * k + 4 < 3 * Φ.clauses.length + 3)).2.2.2
            have h2 := congrArg Fin.val h1; dsimp [clV] at h2; omega
          · rw [h4, h3] at he
            have h2 := congrArg Fin.val (σ.injective (he.trans hv.symm))
            dsimp [rowV] at h2; omega
      · rcases adj_v_out Φ hi hjk (hadj _) with hu | hnext | ⟨hcl, _⟩
        · have h2 := congrArg Fin.val (σ.injective (hu.trans hsep.symm))
          dsimp [rowV] at h2; omega
        · exact hnext
        · have h2 := congrArg Fin.val (σ.injective (hcl.trans hc.symm))
          dsimp [rowV] at h2; omega
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [h3, h4]; exact hv_eq
    · by_cases hjk' : j < k
      · exact hlt j hjk'
      · obtain rfl : j = k := by omega
        exact hv_eq

private lemma bwd_sweep (Φ : ThreeSATInstance) (σ : Equiv.Perm (Fin (dhcN Φ)))
    (hadj : ∀ x, (dhcDigraph Φ).Adj x (σ x))
    (hno2 : ∀ x, σ (σ x) ≠ x) {i : ℕ} (hi : i < Φ.numVars)
    (hstart : σ (hubV Φ i) = rowV Φ i (3 * Φ.clauses.length + 2) hi) :
    ∀ (d : ℕ) (hd : d ≤ Φ.clauses.length),
      σ (rowV Φ i (3 * (Φ.clauses.length - d) + 2) hi (by omega)) =
        rowV Φ i (3 * (Φ.clauses.length - d) + 1) hi (by omega) ∧
      ∀ j, Φ.clauses.length - d ≤ j → ∀ (hj2 : j < Φ.clauses.length),
        σ (rowV Φ i (3 * j + 2) hi (by omega)) = rowV Φ i (3 * j + 1) hi (by omega) := by
  intro d; induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero]
    refine ⟨?_, fun _ hj1 hj2 ↦ by omega⟩
    have h_out : σ (rowV Φ i (3 * Φ.clauses.length + 1) hi) ≠
        rowV Φ i (3 * Φ.clauses.length + 2) hi := fun he ↦ by
      have := congrArg Fin.val (σ.injective (he.trans hstart.symm))
      dsimp [hubV, rowV] at this; omega
    by_contra hne
    refine sep_forced_right hadj hno2 hi le_rfl (fun he ↦ hne ?_) (fun he ↦ h_out he)
    rw [← he, σ.apply_symm_apply]
  | succ d ih =>
    intro hd
    rcases ih (by omega) with ⟨hnext, hge⟩
    let k := Φ.clauses.length - (d + 1)
    have hjk : k < Φ.clauses.length := by omega
    have h5d : rowV Φ i (3 * (Φ.clauses.length - d) + 2) hi (by omega) =
        rowV Φ i (3 * k + 5) hi (by omega) := Fin.ext (by dsimp [rowV, k]; omega)
    have h4d : rowV Φ i (3 * (Φ.clauses.length - d) + 1) hi (by omega) =
        rowV Φ i (3 * k + 4) hi (by omega) := Fin.ext (by dsimp [rowV, k]; omega)
    have hnext_eq : σ (rowV Φ i (3 * k + 5) hi (by omega)) =
        rowV Φ i (3 * k + 4) hi (by omega) := by
      rw [← h5d, ← h4d]; exact hnext
    have h4k : rowV Φ i (3 * (k + 1) + 1) hi (by omega) = rowV Φ i (3 * k + 4) hi (by omega) :=
      Fin.ext (by dsimp [rowV]; omega)
    have h3k : rowV Φ i (3 * (k + 1)) hi (by omega) = rowV Φ i (3 * k + 3) hi (by omega) :=
      Fin.ext (by dsimp [rowV]; omega)
    have h5k : rowV Φ i (3 * (k + 1) + 2) hi (by omega) = rowV Φ i (3 * k + 5) hi (by omega) :=
      Fin.ext (by dsimp [rowV]; omega)
    have hsep : σ (rowV Φ i (3 * k + 4) hi (by omega)) =
        rowV Φ i (3 * k + 3) hi (by omega) := by
      have had := adj_sep_out Φ hi (by omega : k + 1 ≤ Φ.clauses.length)
        (hadj (rowV Φ i (3 * (k + 1) + 1) hi (by omega)))
      rw [h4k, h3k, h5k] at had
      exact had.resolve_right fun h5 ↦ hno2 _ (by rw [hnext_eq, h5])
    have hu_eq : σ (rowV Φ i (3 * k + 2) hi) = rowV Φ i (3 * k + 1) hi := by
      rcases adj_v_out Φ hi hjk (hadj _) with hu | hs | ⟨hc, _⟩
      · rcases adj_u_out Φ hi hjk (hadj _) with hprev | hv | ⟨hcl, _⟩
        · exact hprev
        · exact (hno2 _ (by rw [hu, hv])).elim
        · exfalso
          refine sep_forced_right hadj hno2 hi (by omega : k ≤ Φ.clauses.length)
            (fun he ↦ ?_) (fun he ↦ ?_)
          · have h1 : clV Φ k hjk = rowV Φ i (3 * k + 1) hi := by
              rw [← hcl, ← he, σ.apply_symm_apply]
            have hlt :=
              (rowV_off_div_mod Φ hi (by omega : 3 * k + 1 < 3 * Φ.clauses.length + 3)).2.2.2
            have h2 := congrArg Fin.val h1; dsimp [clV] at h2; omega
          · have h2 := congrArg Fin.val (σ.injective (he.trans hu.symm))
            dsimp [rowV] at h2; omega
      · exact (hno2 _ (by rw [hsep, hs])).elim
      · rcases adj_u_out Φ hi hjk (hadj _) with hprev | hv | ⟨hcl, _⟩
        · exact hprev
        · have h2 := congrArg Fin.val (σ.injective (hv.trans hsep.symm))
          dsimp [rowV] at h2; omega
        · have h2 := congrArg Fin.val (σ.injective (hcl.trans hc.symm))
          dsimp [rowV] at h2; omega
    refine ⟨hu_eq, fun j hj1 hj2 ↦ ?_⟩
    by_cases hjk' : k + 1 ≤ j
    · exact hge j (by omega) hj2
    · obtain rfl : j = k := by omega
      exact hu_eq

private lemma threeSATToDirectedHamiltonian_sound (Φ : ThreeSATInstance)
    (h : threeSATToDirectedHamiltonian Φ ∈ directedHamiltonianLanguage) :
    Φ ∈ threeSATLanguage := by
  rw [mem_directedHamiltonianLanguage_iff] at h
  rw [mem_threeSATLanguage_iff, ThreeSATInstance.isSatisfiable_iff]
  by_cases h0 : Φ.numVars = 0
  · by_cases hem : Φ.clauses.isEmpty
    · refine ⟨fun _ ↦ false, fun c hc ↦ ?_⟩
      have hnil : Φ.clauses = [] := List.isEmpty_iff.mp hem
      rw [hnil] at hc; cases hc
    · have hfalse : threeSATToDirectedHamiltonian Φ = emptyThreeFinDigraph := by
        simp [threeSATToDirectedHamiltonian_def, h0, hem]
      rw [hfalse] at h
      exact (emptyThreeFinDigraph_not_mem (mem_directedHamiltonianLanguage_iff.mpr h)).elim
  · have hn : 1 ≤ Φ.numVars := Nat.pos_of_ne_zero h0
    rw [threeSATToDirectedHamiltonian_eq_core hn] at h
    have hN5 : 5 ≤ dhcN Φ := five_le_dhcN hn
    have hham : (dhcDigraph Φ).IsHamiltonian := h.2
    rw [Digraph.isHamiltonian_iff_exists_equiv (by rw [Fintype.card_fin]; omega)] at hham
    rcases hham with ⟨e0, he0⟩
    let e : Fin (dhcN Φ) ≃ Fin (dhcN Φ) := (finCongr (Fintype.card_fin (dhcN Φ)).symm).trans e0
    have : NeZero (dhcN Φ) := ⟨by omega⟩
    let σ : Equiv.Perm (Fin (dhcN Φ)) :=
      (e.symm.trans (Equiv.addRight (1 : Fin (dhcN Φ)))).trans e
    have hσ_adj : ∀ x : Fin (dhcN Φ), (dhcDigraph Φ).Adj x (σ x) := by
      intro x
      have heq : x = e (e.symm x) := (e.apply_symm_apply x).symm
      have hsucc : σ x = e ⟨((e.symm x).val + 1) % dhcN Φ, Nat.mod_lt _ (by omega)⟩ := by
        dsimp only [σ, Equiv.trans_apply, Equiv.coe_addRight]; congr 1; ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < dhcN Φ)]
      rw [hsucc]; nth_rw 1 [heq]
      have hstep := he0 (finCongr (Fintype.card_fin (dhcN Φ)).symm (e.symm x))
      have hmod :
          (((finCongr (Fintype.card_fin (dhcN Φ)).symm (e.symm x)).val + 1) %
            Fintype.card (Fin (dhcN Φ))) =
          ((e.symm x).val + 1) % dhcN Φ := by
        simp [Fintype.card_fin]
      simpa [e, hmod] using hstep
    have hσ_no2 : ∀ x : Fin (dhcN Φ), σ (σ x) ≠ x := fun x h2 ↦ by
      have h1 : e (e.symm x + 1 + 1) = e (e.symm x) := by
        simpa [σ, Equiv.trans_apply, Equiv.coe_addRight, Equiv.symm_apply_apply] using h2
      have hadd := e.injective h1
      have h2z : (1 + 1 : Fin (dhcN Φ)) = 0 := by
        calc (1 + 1 : Fin (dhcN Φ)) = (e.symm x + 1 + 1) - e.symm x := by
              symm; rw [add_assoc, add_sub_cancel_left]
          _ = e.symm x - e.symm x := by rw [hadd]
          _ = 0 := sub_self _
      have h3 : (1 + 1 : Fin (dhcN Φ)).val = 0 := congrArg Fin.val h2z
      have h2m : (1 + 1 : Fin (dhcN Φ)).val = 2 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 2 < dhcN Φ)]
      omega
    let τ : Fin Φ.numVars → Bool := fun i ↦ decide (σ (hubV Φ i.val) = rowV Φ i.val 0 i.isLt)
    refine ⟨τ, fun c hc ↦ ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc
    have hcl_in := hσ_adj (σ.symm (clV Φ j hj))
    rw [σ.apply_symm_apply] at hcl_in
    rcases adj_to_clV Φ hj hcl_in with ⟨i, ⟨hx, hlit⟩ | ⟨hx, hlit⟩⟩
    · have hσx : σ (rowV Φ i.val (3 * j + 2) i.isLt) = clV Φ j hj := by
        rw [← hx, σ.apply_symm_apply]
      have hτi : τ i = true := by
        by_contra htf
        have hfalse : τ i = false := Bool.eq_false_iff.mpr htf
        have hne_L : σ (hubV Φ i.val) ≠ rowV Φ i.val 0 i.isLt := by simpa [τ] using hfalse
        have hR : σ (hubV Φ i.val) = rowV Φ i.val (3 * Φ.clauses.length + 2) i.isLt :=
          (adj_from_hubV Φ i.isLt (hσ_adj _)).resolve_left hne_L
        have hu_sep := (bwd_sweep Φ σ hσ_adj hσ_no2 i.isLt hR Φ.clauses.length le_rfl).2 j
          (by omega) hj
        have hlt :=
          (rowV_off_div_mod Φ i.isLt (by omega : 3 * j + 1 < 3 * Φ.clauses.length + 3)).2.2.2
        have hbad := congrArg Fin.val (hu_sep.symm.trans hσx)
        dsimp [clV] at hbad; omega
      have hlit' : clauseHasLit Φ j i.val (τ i) = true := by simpa [hτi] using hlit
      exact satisfies_of_clauseHasLit Φ hj hlit'
    · have hσx : σ (rowV Φ i.val (3 * j + 3) i.isLt) = clV Φ j hj := by
        rw [← hx, σ.apply_symm_apply]
      have hτi : τ i = false := by
        cases hti : τ i
        · rfl
        · exfalso
          have hL : σ (hubV Φ i.val) = rowV Φ i.val 0 i.isLt := by simpa [τ] using hti
          have hv_sep := (fwd_sweep Φ σ hσ_adj hσ_no2 i.isLt hL Φ.clauses.length le_rfl).2 j hj
          have hlt :=
            (rowV_off_div_mod Φ i.isLt (by omega : 3 * j + 4 < 3 * Φ.clauses.length + 3)).2.2.2
          have hbad := congrArg Fin.val (hv_sep.symm.trans hσx)
          dsimp [clV] at hbad; omega
      have hlit' : clauseHasLit Φ j i.val (τ i) = true := by simpa [hτi] using hlit
      exact satisfies_of_clauseHasLit Φ hj hlit'

/-- Exact Karp soundness and completeness into `directedHamiltonianMinThreeLanguage`:
`threeSATToDirectedHamiltonian Φ` is a directed Hamiltonian graph on at least three vertices if
and only if `Φ` is satisfiable. -/
theorem threeSATToDirectedHamiltonian_mem_minThree_iff (Φ : ThreeSATInstance) :
    threeSATToDirectedHamiltonian Φ ∈ directedHamiltonianMinThreeLanguage ↔
      Φ ∈ threeSATLanguage := by
  refine ⟨fun h ↦ threeSATToDirectedHamiltonian_sound Φ ?_,
    threeSATToDirectedHamiltonian_mem_minThree_of_mem Φ⟩
  rw [mem_directedHamiltonianMinThreeLanguage_iff] at h
  exact mem_directedHamiltonianLanguage_iff.mpr ⟨by omega, h.2⟩

/-- Exact Karp soundness and completeness into `directedHamiltonianLanguage`:
`threeSATToDirectedHamiltonian Φ` belongs to `directedHamiltonianLanguage` if and only if `Φ` is
satisfiable. -/
theorem threeSATToDirectedHamiltonian_mem_iff (Φ : ThreeSATInstance) :
    threeSATToDirectedHamiltonian Φ ∈ directedHamiltonianLanguage ↔ Φ ∈ threeSATLanguage :=
  ⟨threeSATToDirectedHamiltonian_sound Φ, fun h ↦ by
    have h3 := (threeSATToDirectedHamiltonian_mem_minThree_iff Φ).mpr h
    rw [mem_directedHamiltonianMinThreeLanguage_iff] at h3
    exact mem_directedHamiltonianLanguage_iff.mpr ⟨by omega, h3.2⟩⟩

/-! ### Section 3: Polynomial-Time Computability and Unconditional $\mathrm{NP}$-Completeness -/

section LocalCombinators
variable {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
private lemma pfst [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd [Finite αΓ] [Finite βΓ] :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst [Finite αΓ] (b : β) :
    ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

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

private lemma plt {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma peq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary
end LocalCombinators

private lemma encodeFinDigraph_getElem (I : Digraph.FinDigraph) (i j : Fin I.1) :
    (Digraph.encodeFinDigraph I)[i.val * I.1 + j.val]'(by
        rw [Digraph.length_encodeFinDigraph]; nlinarith [i.isLt, j.isLt]) =
      let _ := Classical.decRel I.2.Adj; decide (I.2.Adj i j) := by
  classical
  let f : Fin I.1 → List Bool := fun a ↦ (List.finRange I.1).map fun b ↦ decide (I.2.Adj a b)
  have hlen : ∀ a, (f a).length = I.1 := fun _ ↦ by simp [f]
  have haux : ∀ (L : List (Fin I.1)) (k : ℕ) (hk : k < L.length),
      (L.flatMap f)[k * I.1 + j.val]'(by
          rw [List.length_flatMap, List.map_congr_left (fun a _ ↦ hlen a), List.map_const',
            List.sum_replicate, smul_eq_mul]; nlinarith [j.isLt]) =
        (f (L[k]'hk))[j.val]'(by rw [hlen]; exact j.isLt) := by
    intro L; induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk; cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact j.isLt)]
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (k + 1) * I.1 + j.val - (f a).length = k * I.1 + j.val := by
          rw [hlen, Nat.add_one_mul]; omega
        simp only [hsub]; exact ih k (Nat.lt_of_succ_lt_succ hk)
  have hres := haux (List.finRange I.1) i.val (by simp)
  have hdef := Digraph.encodeFinDigraph_def I
  simp only [hdef]; rw [hres]; simp [f]

private lemma computableInPolyTime_clauseHasLit (pol : Bool) :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : ThreeSATInstance × ℕ × ℕ ↦ clauseHasLit q.1 q.2.1 q.2.2 pol) := by
  let enc := encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit)
  have hΦ :
      ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.1) := pfst
  have hj : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.1) :=
    psnd.comp pfst
  have hi : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.2) :=
    psnd.comp psnd
  have hΦj := hΦ.prodMk hj
  have h1 := (peq (hΦj.comp computableInPolyTime_clauseLit1Var) hi).and
    ((hΦj.comp computableInPolyTime_clauseLit1Pol).beq_bool (pconst pol))
  have h2 := (peq (hΦj.comp computableInPolyTime_clauseLit2Var) hi).and
    ((hΦj.comp computableInPolyTime_clauseLit2Pol).beq_bool (pconst pol))
  have h3 := (peq (hΦj.comp computableInPolyTime_clauseLit3Var) hi).and
    ((hΦj.comp computableInPolyTime_clauseLit3Pol).beq_bool (pconst pol))
  exact ((h1.or h2).or h3).of_eq fun ⟨_, _, _⟩ ↦ rfl

private lemma computableInPolyTime_dhcFwdStep :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : ThreeSATInstance × ℕ × ℕ ↦ dhcFwdStep q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit)
  have hΦ :
      ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.1) := pfst
  have ha : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.1) :=
    psnd.comp pfst
  have hb : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.2) :=
    psnd.comp psnd
  have hn := hΦ.comp computableInPolyTime_numVars_threeSAT
  have hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hW := padd (pmul (pconst 3) hm) (pconst 3)
  have hrowBase := padd hn (pconst 1)
  have hclBase := padd hrowBase (pmul hn hW)
  exact ((((ple hrowBase ha).and (plt ha hclBase)).and
    (plt (padd (pmod (psub ha hrowBase) hW) (pconst 1)) hW)).and
    (peq hb (padd ha (pconst 1)))).of_eq fun ⟨Φ, a, b⟩ ↦ by
      simp only [dhcFwdStep, Function.comp_apply]

private lemma computableInPolyTime_dhcEdge :
    ComputableInPolyTime (encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : ThreeSATInstance × ℕ × ℕ ↦ dhcEdge q.1 q.2.1 q.2.2) := by
  let enc := encodeProdList encodeThreeSAT (encodeProdList unaryUnit unaryUnit)
  have hΦ :
      ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.1) := pfst
  have hx : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.1) :=
    psnd.comp pfst
  have hy : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ × ℕ ↦ q.2.2) :=
    psnd.comp psnd
  have hn := hΦ.comp computableInPolyTime_numVars_threeSAT
  have hm := hΦ.comp computableInPolyTime_numClauses_threeSAT
  have hW := padd (pmul (pconst 3) hm) (pconst 3)
  have hrowBase := padd hn (pconst 1); have hclBase := padd hrowBase (pmul hn hW)
  have hoffX := psub hx hrowBase; have hoffY := psub hy hrowBase
  have hjY := psub hy hclBase; have hjX := psub hx hclBase
  have hhubClose := (peq hx hn).and (peq hy (pconst 0))
  have h3m2 := padd (pmul (pconst 3) hm) (pconst 2)
  have hhubToRow := (plt hx hn).and
    ((peq hy (padd hrowBase (pmul hx hW))).or (peq hy (padd (padd hrowBase (pmul hx hW)) h3m2)))
  have hrowToHub := ((ple (pconst 1) hy).and (ple hy hn)).and
    ((peq hx (padd hrowBase (pmul (psub hy (pconst 1)) hW))).or
      (peq hx (padd (padd hrowBase (pmul (psub hy (pconst 1)) hW)) h3m2)))
  have hrowStep := computableInPolyTime_dhcFwdStep.or
    ((hΦ.prodMk (hy.prodMk hx)).comp computableInPolyTime_dhcFwdStep)
  have hlitPosY := (hΦ.prodMk (hjY.prodMk (pdiv hoffX hW))).comp
    (computableInPolyTime_clauseHasLit true)
  have hlitNegY := (hΦ.prodMk (hjY.prodMk (pdiv hoffX hW))).comp
    (computableInPolyTime_clauseHasLit false)
  have hrowToCl := ((((ple hclBase hy).and (plt hy (padd hclBase hm))).and
      (ple hrowBase hx)).and (plt hx hclBase)).and
    (((peq (pmod hoffX hW) (padd (pmul (pconst 3) hjY) (pconst 2))).and hlitPosY).or
      ((peq (pmod hoffX hW) (padd (pmul (pconst 3) hjY) (pconst 3))).and hlitNegY))
  have hlitPosX := (hΦ.prodMk (hjX.prodMk (pdiv hoffY hW))).comp
    (computableInPolyTime_clauseHasLit true)
  have hlitNegX := (hΦ.prodMk (hjX.prodMk (pdiv hoffY hW))).comp
    (computableInPolyTime_clauseHasLit false)
  have hclToRow := ((((ple hclBase hx).and (plt hx (padd hclBase hm))).and
      (ple hrowBase hy)).and (plt hy hclBase)).and
    (((peq (pmod hoffY hW) (padd (pmul (pconst 3) hjX) (pconst 3))).and hlitPosX).or
      ((peq (pmod hoffY hW) (padd (pmul (pconst 3) hjX) (pconst 2))).and hlitNegX))
  exact (((((hhubClose.or hhubToRow).or hrowToHub).or hrowStep).or hrowToCl).or hclToRow).of_eq
    fun ⟨Φ, x, y⟩ ↦ by simp only [dhcEdge, Function.comp_apply]

private lemma computableInPolyTime_threeSATToDirectedHamiltonianCore :
    ComputableInPolyTime encodeThreeSAT Digraph.encodeFinDigraph
      threeSATToDirectedHamiltonianCore := by
  let enc := encodeProdList encodeThreeSAT unaryUnit
  have hΦ : ComputableInPolyTime enc encodeThreeSAT (fun q : ThreeSATInstance × ℕ ↦ q.1) := pfst
  have hk : ComputableInPolyTime enc unaryUnit (fun q : ThreeSATInstance × ℕ ↦ q.2) := psnd
  have hm := computableInPolyTime_numClauses_threeSAT
  have hn := computableInPolyTime_numVars_threeSAT
  have hN0 : ComputableInPolyTime encodeThreeSAT unaryUnit
      (fun Φ ↦ (threeSATToDirectedHamiltonianCore Φ).1) :=
    padd (padd (padd hn (pconst 1)) (pmul hn (padd (pmul (pconst 3) hm) (pconst 3)))) hm
  have hN := hΦ.comp hN0
  have hentry :=
    (hΦ.prodMk ((pdiv hk hN).prodMk (pmod hk hN))).comp computableInPolyTime_dhcEdge
  refine ((pmul hN0 hN0).build_bool_list hentry).of_encode_eq fun Φ ↦ ?_
  let I := threeSATToDirectedHamiltonianCore Φ
  have hI1 : I.1 = dhcN Φ := rfl
  have hpos : 0 < I.1 := by rw [hI1, dhcN_def]; omega
  refine List.ext_getElem
      (by simp only [Digraph.length_encodeFinDigraph, List.length_map, List.length_range])
      fun k hk1 _ ↦ ?_
  rw [Digraph.length_encodeFinDigraph] at hk1
  let u : Fin I.1 := ⟨k / I.1, Nat.div_lt_of_lt_mul hk1⟩
  let v : Fin I.1 := ⟨k % I.1, Nat.mod_lt k hpos⟩
  have hmul : u.val * I.1 + v.val = k := by
    dsimp [u, v]; rw [Nat.mul_comm]; exact Nat.div_add_mod k I.1
  have hget := encodeFinDigraph_getElem I u v
  simp only [hmul] at hget
  rw [hget]
  simp only [List.getElem_map, List.getElem_range]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Function.comp_apply]
  change (dhcEdge Φ (k / I.1) (k % I.1) = true) ↔ (dhcEdge Φ (k / I.1) (k % I.1) = true)
  rfl

/-- The Karp reduction `threeSATToDirectedHamiltonian` is computable in polynomial time from
`encodeThreeSAT` to `Digraph.encodeFinDigraph`. -/
theorem computableInPolyTime_threeSATToDirectedHamiltonian :
    ComputableInPolyTime encodeThreeSAT Digraph.encodeFinDigraph
      threeSATToDirectedHamiltonian := by
  have h0 := peq computableInPolyTime_numVars_threeSAT (pconst 0)
  have hm0 := peq computableInPolyTime_numClauses_threeSAT (pconst 0)
  have hbase := ComputableInPolyTime.ite hm0
    (pconst (eb := Digraph.encodeFinDigraph) directedTriangleFinDigraph)
    (pconst (eb := Digraph.encodeFinDigraph) emptyThreeFinDigraph)
  refine (ComputableInPolyTime.ite h0 hbase
    computableInPolyTime_threeSATToDirectedHamiltonianCore).of_eq fun Φ ↦ ?_
  by_cases hn0 : Φ.numVars = 0
  · by_cases hm : Φ.clauses.length = 0
    · have hem : Φ.clauses.isEmpty = true := List.isEmpty_iff_length_eq_zero.mpr hm
      simp [threeSATToDirectedHamiltonian_def, hn0, hm, hem]
    · have hem : Φ.clauses.isEmpty = false :=
        Bool.eq_false_iff.mpr (fun h ↦ hm (List.isEmpty_iff_length_eq_zero.mp h))
      simp [threeSATToDirectedHamiltonian_def, hn0, hm, hem]
  · have hn1 : 1 ≤ Φ.numVars := Nat.pos_of_ne_zero hn0
    rw [threeSATToDirectedHamiltonian_eq_core hn1]
    simp [hn0]

/-- Polynomial-time many-one reduction from canonical 3-SAT to `directedHamiltonianLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_directedHamiltonian :
    PolyTimeManyOneReducible encodeThreeSAT Digraph.encodeFinDigraph
      threeSATLanguage directedHamiltonianLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToDirectedHamiltonian, computableInPolyTime_threeSATToDirectedHamiltonian,
      fun Φ ↦ (threeSATToDirectedHamiltonian_mem_iff Φ).symm⟩

/-- Polynomial-time many-one reduction from canonical 3-SAT to
`directedHamiltonianMinThreeLanguage`. -/
theorem polyTimeManyOneReducible_threeSAT_directedHamiltonianMinThree :
    PolyTimeManyOneReducible encodeThreeSAT Digraph.encodeFinDigraph
      threeSATLanguage directedHamiltonianMinThreeLanguage :=
  polyTimeManyOneReducible_iff.mpr
    ⟨threeSATToDirectedHamiltonian, computableInPolyTime_threeSATToDirectedHamiltonian,
      fun Φ ↦ (threeSATToDirectedHamiltonian_mem_minThree_iff Φ).symm⟩

/-- Directed Hamiltonian Cycle (`directedHamiltonianLanguage`) is unconditionally
$\mathrm{NP}$-hard under `Digraph.encodeFinDigraph`. -/
theorem directedHamiltonianLanguage_isNPHard :
    IsNPHard Digraph.encodeFinDigraph directedHamiltonianLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_directedHamiltonian

/-- Directed Hamiltonian Cycle (`directedHamiltonianLanguage`) is unconditionally
$\mathrm{NP}$-complete under `Digraph.encodeFinDigraph`. -/
theorem directedHamiltonianLanguage_isNPComplete :
    IsNPComplete Digraph.encodeFinDigraph directedHamiltonianLanguage :=
  IsNPComplete.of_threeSAT_reducible directedHamiltonianLanguage_inNP
    polyTimeManyOneReducible_threeSAT_directedHamiltonian

/-- `directedHamiltonianMinThreeLanguage` is unconditionally $\mathrm{NP}$-hard under
`Digraph.encodeFinDigraph`. -/
theorem directedHamiltonianMinThreeLanguage_isNPHard :
    IsNPHard Digraph.encodeFinDigraph directedHamiltonianMinThreeLanguage :=
  IsNPHard.of_threeSAT_reducible polyTimeManyOneReducible_threeSAT_directedHamiltonianMinThree

/-- `directedHamiltonianMinThreeLanguage` is unconditionally $\mathrm{NP}$-complete under
`Digraph.encodeFinDigraph`. -/
theorem directedHamiltonianMinThreeLanguage_isNPComplete :
    IsNPComplete Digraph.encodeFinDigraph directedHamiltonianMinThreeLanguage :=
  IsNPComplete.of_threeSAT_reducible directedHamiltonianMinThreeLanguage_inNP
    polyTimeManyOneReducible_threeSAT_directedHamiltonianMinThree

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for `directedHamiltonianLanguage`:
`directedHamiltonianLanguage` belongs to `InP Digraph.encodeFinDigraph` if and only if
`InP Digraph.encodeFinDigraph` and `InNP Digraph.encodeFinDigraph` coincide. -/
theorem inP_directedHamiltonianLanguage_iff_eq :
    InP Digraph.encodeFinDigraph directedHamiltonianLanguage ↔
      {S : Set Digraph.FinDigraph | InP Digraph.encodeFinDigraph S} =
        {S : Set Digraph.FinDigraph | InNP Digraph.encodeFinDigraph S} :=
  directedHamiltonianLanguage_isNPComplete.inP_iff_eq

/-- $\mathrm{P} = \mathrm{NP}$ collapse criterion for `directedHamiltonianMinThreeLanguage`. -/
theorem inP_directedHamiltonianMinThreeLanguage_iff_eq :
    InP Digraph.encodeFinDigraph directedHamiltonianMinThreeLanguage ↔
      {S : Set Digraph.FinDigraph | InP Digraph.encodeFinDigraph S} =
        {S : Set Digraph.FinDigraph | InNP Digraph.encodeFinDigraph S} :=
  directedHamiltonianMinThreeLanguage_isNPComplete.inP_iff_eq

/-- Concrete positive reduction witness: `threeSATToDirectedHamiltonian satWitnessThreeSAT`
belongs to `directedHamiltonianMinThreeLanguage`. -/
theorem threeSATToDirectedHamiltonian_satWitness_mem :
    threeSATToDirectedHamiltonian satWitnessThreeSAT ∈ directedHamiltonianMinThreeLanguage :=
  (threeSATToDirectedHamiltonian_mem_minThree_iff satWitnessThreeSAT).mpr satWitnessThreeSAT_mem

/-- Concrete negative reduction witness: `threeSATToDirectedHamiltonian unsatWitnessThreeSAT`
does not belong to `directedHamiltonianLanguage`. -/
theorem threeSATToDirectedHamiltonian_unsatWitness_not_mem :
    threeSATToDirectedHamiltonian unsatWitnessThreeSAT ∉ directedHamiltonianLanguage :=
  fun h ↦ unsatWitnessThreeSAT_not_mem
    ((threeSATToDirectedHamiltonian_mem_iff unsatWitnessThreeSAT).mp h)

end Computability
