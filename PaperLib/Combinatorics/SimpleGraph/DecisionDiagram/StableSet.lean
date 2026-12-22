/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DecisionDiagram.ChromaticGap
public import PaperLib.Combinatorics.SimpleGraph.DecisionDiagram.Flow

/-!
# Stable Set Binary Decision Diagrams and Fractional Coloring Flows

Equivalence between constrained network flows on layered binary decision diagrams representing the
independent sets of a finite simple graph $G$ and $(VCIP)$/$(VCLP)$, canonical top-down compilation
of exact reduced diagrams, quadratic arc-support bounds, relaxed lower bounds, and the
$\mathcal{O}(\log n)$ integrality gap.

## Main definitions

- `PaperLib.SimpleGraph.bitVecToFinset`, `PaperLib.SimpleGraph.finsetToBitVec`,
  `PaperLib.SimpleGraph.bitVecEquivFinset`: bijection between bit-vectors and vertex finsets
  along a vertex ordering.
- `PaperLib.SimpleGraph.IsExactStableSetDiagram`, `PaperLib.SimpleGraph.IsRelaxedStableSetDiagram`,
  `PaperLib.SimpleGraph.IsExactStableSetDiagram.rtPathEquivIndepSet`: exact and relaxed stable set
  decision diagrams and their canonical path-to-independent-set equivalence.
- `PaperLib.SimpleGraph.stepState`, `PaperLib.SimpleGraph.ReachableState`,
  `PaperLib.SimpleGraph.reachableStateFinset`, `PaperLib.SimpleGraph.stateSeq`,
  `PaperLib.SimpleGraph.ExactNode`, `PaperLib.SimpleGraph.ExactArc`,
  `PaperLib.SimpleGraph.exactHead`, `PaperLib.SimpleGraph.exactDecisionDiagram`: canonical top-down
  compilation of the exact reduced stable set decision diagram.
- `PaperLib.SimpleGraph.IsExactStableSetDiagram.vclpToFlow`: transport of `(VCLP)` weights to
  network flows on an exact stable set decision diagram.

## Main results

- `PaperLib.SimpleGraph.isExactStableSetDiagram_exactDecisionDiagram`,
  `PaperLib.SimpleGraph.isReduced_exactDecisionDiagram`: the canonical top-down diagram is exact
  and reduced.
- `PaperLib.SimpleGraph.IsExactStableSetDiagram.exists_isIntegralColoringFlow`,
  `PaperLib.SimpleGraph.IsExactStableSetDiagram.integralFlowVal_eq_vcipOptVal`,
  `PaperLib.SimpleGraph.IsExactStableSetDiagram.integralFlowVal_eq_chromaticNumber_toNat`,
  `PaperLib.SimpleGraph.IsExactStableSetDiagram.natCast_integralFlowVal_eq_chromaticNumber`:
  equivalence of integral coloring flows with `(VCIP)` and the chromatic number.
- `PaperLib.SimpleGraph.IsExactStableSetDiagram.isFractionalColoringFlow_vclpToFlow`,
  `PaperLib.SimpleGraph.IsExactStableSetDiagram.exists_vclp_of_optimal_fractionalColoringFlow`,
  `PaperLib.SimpleGraph.IsExactStableSetDiagram.fractionalFlowVal_eq_vclpOptVal`,
  `PaperLib.SimpleGraph.IsExactStableSetDiagram.fractionalFlowVal_eq_fractionalChromaticNumber`:
  equivalence of fractional coloring flows with `(VCLP)` and the fractional chromatic number.
- Quadratic $n^2$ arc-support bound for optimal fractional coloring flows:
`PaperLib.SimpleGraph.IsExactStableSetDiagram.exists_optimal_fractionalColoringFlow_card_support_le`
- Relaxed decision diagram lower bound on the fractional chromatic number:
  `PaperLib.SimpleGraph.IsRelaxedStableSetDiagram.exists_isFractionalColoringFlow`,
  `PaperLib.SimpleGraph.IsRelaxedStableSetDiagram.fractionalFlowVal_le_fractionalChromaticNumber`.
- Logarithmic integrality gap for decision-diagram coloring flows:
`PaperLib.SimpleGraph.IsExactStableSetDiagram.integralFlowVal_le_one_add_log_mul_fractionalFlowVal`
  and
`PaperLib.SimpleGraph.IsExactStableSetDiagram.exists_integralFlowVal_le_log_mul_fractionalFlowVal`

## References

- W.-J. van Hoeve, *Graph coloring with decision diagrams*, Math. Program. **192** (2021),
  631–674, DOI: `10.1007/s10107-021-01662-x`.
- D. Bergman, A. A. Cire, W.-J. van Hoeve, and J. N. Hooker, *Discrete Optimization with Decision
  Diagrams*, INFORMS J. Comput. **28**(1) (2016), 47–66, DOI: `10.1287/ijoc.2015.0648`.
- L. Lovász, *On the ratio of optimal integral and fractional covers*, Discrete Math. **13**
  (1975), 383–390, DOI: `10.1016/0012-365x(75)90058-8`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, John Wiley & Sons,
  1988, DOI: `10.1002/9781118627372`.
* Timo Brand, Stephan Held, *Fractional Chromatic Numbers from Exact Decision Diagrams*,
  arXiv:2411.03003 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph
open PaperLib.Combinatorics PaperLib.Combinatorics.DecisionDiagram

/-! ### 1. Vertex-Ordering Bridge Between Bit-Vectors and Vertex Finsets -/

section BitVecBridge

variable {V : Type*}

/-- Converts `x : Fin n → Bool` into the corresponding vertex subset of `V` along `order`. -/
def bitVecToFinset [Fintype V] {n : ℕ} (order : Fin n ≃ V) (x : Fin n → Bool) : Finset V :=
  Finset.univ.filter fun v ↦ x (order.symm v) = true

/-- Converts `S : Finset V` into its incidence bit-vector `Fin n → Bool` along `order`. -/
noncomputable def finsetToBitVec {n : ℕ} (order : Fin n ≃ V) (S : Finset V) : Fin n → Bool :=
  fun j ↦ by classical exact decide (order j ∈ S)

/-- Membership in `bitVecToFinset order x`. -/
@[simp, grind =]
theorem mem_bitVecToFinset_iff [Fintype V] {n : ℕ} (order : Fin n ≃ V) (x : Fin n → Bool)
    (v : V) : v ∈ bitVecToFinset order x ↔ x (order.symm v) = true := by simp [bitVecToFinset]

/-- Coordinate evaluation of `finsetToBitVec order S`. -/
@[simp, grind =]
theorem finsetToBitVec_apply [DecidableEq V] {n : ℕ} (order : Fin n ≃ V) (S : Finset V)
    (j : Fin n) : finsetToBitVec order S j = decide (order j ∈ S) := by simp [finsetToBitVec]

/-- Equivalence `(Fin n → Bool) ≃ Finset V` induced by `order : Fin n ≃ V`. -/
noncomputable def bitVecEquivFinset [Fintype V] {n : ℕ} (order : Fin n ≃ V) :
    (Fin n → Bool) ≃ Finset V where
  toFun := bitVecToFinset order
  invFun := finsetToBitVec order
  left_inv x := by
    classical
    ext j; by_cases hj : x j = true
    · have hmem : order j ∈ bitVecToFinset order x := by simp [bitVecToFinset, hj]
      simp [finsetToBitVec, hmem, hj]
    · have hmem : order j ∉ bitVecToFinset order x := by simp [bitVecToFinset, hj]
      simp [finsetToBitVec, hmem, Bool.eq_false_iff.mpr hj]
  right_inv S := by
    classical
    ext v; simp [bitVecToFinset, finsetToBitVec]

/-- Forward evaluation of `bitVecEquivFinset order`. -/
@[simp, grind =]
theorem bitVecEquivFinset_apply [Fintype V] {n : ℕ} (order : Fin n ≃ V) (x : Fin n → Bool) :
    bitVecEquivFinset order x = bitVecToFinset order x := by rfl

/-- Inverse evaluation of `bitVecEquivFinset order`. -/
@[simp, grind =]
theorem bitVecEquivFinset_symm_apply [Fintype V] {n : ℕ} (order : Fin n ≃ V) (S : Finset V) :
    (bitVecEquivFinset order).symm S = finsetToBitVec order S := by rfl

private theorem card_eq_of_finEquiv [Fintype V] {n : ℕ} (order : Fin n ≃ V) :
    Fintype.card V = n := (Fintype.card_congr order.symm).trans (Fintype.card_fin n)

end BitVecBridge

/-! ### 2. Exact and Relaxed Stable Set Decision Diagrams -/

section StableSetDiagrams

variable {V : Type*} [Fintype V]

/-- Predicate asserting that `D` is an **exact stable set decision diagram** for `(G, order)`. -/
def IsExactStableSetDiagram (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V)
    (D : DecisionDiagram n) : Prop :=
  D.IsExactFor (bitVecEquivFinset order ⁻¹' {S : Finset V | G.IsIndepSet (S : Set V)})

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsExactStableSetDiagram`. -/
theorem isExactStableSetDiagram_def (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V)
    (D : DecisionDiagram n) : IsExactStableSetDiagram G order D =
      D.IsExactFor (bitVecEquivFinset order ⁻¹' {S : Finset V | G.IsIndepSet (S : Set V)}) := by
  rfl

/-- Predicate asserting that `D` is a **relaxed stable set decision diagram** for `(G, order)`. -/
def IsRelaxedStableSetDiagram (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V)
    (D : DecisionDiagram n) : Prop :=
  D.IsRelaxedFor (bitVecEquivFinset order ⁻¹' {S : Finset V | G.IsIndepSet (S : Set V)})

/-- Definitional unfolding of `PaperLib.SimpleGraph.IsRelaxedStableSetDiagram`. -/
theorem isRelaxedStableSetDiagram_def (G : SimpleGraph V) {n : ℕ} (order : Fin n ≃ V)
    (D : DecisionDiagram n) : IsRelaxedStableSetDiagram G order D =
      D.IsRelaxedFor (bitVecEquivFinset order ⁻¹' {S : Finset V | G.IsIndepSet (S : Set V)}) := by
  rfl

/-- Every exact stable set decision diagram for `(G, order)` is also relaxed. -/
theorem IsExactStableSetDiagram.isRelaxedStableSetDiagram {G : SimpleGraph V} {n : ℕ}
    {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsExactStableSetDiagram G order D) :
    IsRelaxedStableSetDiagram G order D := DecisionDiagram.IsExactFor.isRelaxedFor hD

/-- In a relaxed stable set decision diagram, the incidence vector of any independent set lies in
`D.solSet`. -/
theorem IsRelaxedStableSetDiagram.finsetToBitVec_mem_solSet {G : SimpleGraph V} {n : ℕ}
    {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsRelaxedStableSetDiagram G order D)
    {S : Finset V} (hS : S ∈ G.indepSets) : finsetToBitVec order S ∈ D.solSet := by
  rw [isRelaxedStableSetDiagram_def, D.isRelaxedFor_def] at hD; refine hD ?_
  rw [Set.mem_preimage, ← bitVecEquivFinset_symm_apply, (bitVecEquivFinset order).apply_symm_apply,
    Set.mem_ofPred_eq]; exact (G.mem_indepSets_iff).mp hS

private lemma exists_rtPath_eval_eq_of_mem_solSet {n : ℕ} {D : DecisionDiagram n}
    {x : Fin n → Bool} (hx : x ∈ D.solSet) : ∃ p : D.RTPath, p.eval = x := by
  have hx' : x ∈ D.solFinset := (D.mem_solFinset_iff x).mpr hx
  refine ⟨D.rtPathEquivSol.symm ⟨x, hx'⟩, ?_⟩
  rw [← D.rtPathEquivSol_apply]; exact congrArg Subtype.val (D.rtPathEquivSol.apply_symm_apply _)

/-- In an exact stable set decision diagram, every solution bit-vector decodes to an independent
set of `G`. -/
theorem IsExactStableSetDiagram.bitVecToFinset_mem_indepSets {G : SimpleGraph V} {n : ℕ}
    {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsExactStableSetDiagram G order D)
    {x : Fin n → Bool} (hx : x ∈ D.solSet) : bitVecToFinset order x ∈ G.indepSets := by
  rw [isExactStableSetDiagram_def, D.isExactFor_def] at hD
  rw [hD, Set.mem_preimage, bitVecEquivFinset_apply, Set.mem_ofPred_eq] at hx
  exact (G.mem_indepSets_iff).mpr hx

/-- Canonical equivalence between root-to-terminal paths `D.RTPath` and `G.indepSets`. -/
noncomputable def IsExactStableSetDiagram.rtPathEquivIndepSet {G : SimpleGraph V} {n : ℕ}
    {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsExactStableSetDiagram G order D) :
    D.RTPath ≃ G.indepSets where
  toFun p := ⟨bitVecToFinset order p.eval, hD.bitVecToFinset_mem_indepSets (by
    have hp : (D.rtPathEquivSol p : Fin n → Bool) ∈ D.solFinset := (D.rtPathEquivSol p).property
    rwa [D.rtPathEquivSol_apply p, D.mem_solFinset_iff] at hp)⟩
  invFun S := D.rtPathEquivSol.symm ⟨finsetToBitVec order S.val,
    (D.mem_solFinset_iff _).mpr (hD.isRelaxedStableSetDiagram.finsetToBitVec_mem_solSet S.property)⟩
  left_inv p := by
    classical
    apply RTPath.eval_injective D; rw [← D.rtPathEquivSol_apply]
    have hp_sol : finsetToBitVec order (bitVecToFinset order p.eval) ∈ D.solFinset := by
      rw [D.mem_solFinset_iff]; refine hD.isRelaxedStableSetDiagram.finsetToBitVec_mem_solSet
        (hD.bitVecToFinset_mem_indepSets ?_)
      have hp : (D.rtPathEquivSol p : Fin n → Bool) ∈ D.solFinset := (D.rtPathEquivSol p).property
      rwa [D.rtPathEquivSol_apply p, D.mem_solFinset_iff] at hp
    exact (congrArg Subtype.val (D.rtPathEquivSol.apply_symm_apply ⟨_, hp_sol⟩)).trans
      ((bitVecEquivFinset order).left_inv p.eval)
  right_inv S := by
    classical
    apply Subtype.ext
    have hS_sol : finsetToBitVec order S.val ∈ D.solFinset :=
      (D.mem_solFinset_iff _).mpr
        (hD.isRelaxedStableSetDiagram.finsetToBitVec_mem_solSet S.property)
    let p := D.rtPathEquivSol.symm ⟨finsetToBitVec order S.val, hS_sol⟩
    have hp : p.eval = finsetToBitVec order S.val := by
      rw [← D.rtPathEquivSol_apply]
      exact congrArg Subtype.val (D.rtPathEquivSol.apply_symm_apply _)
    change bitVecToFinset order p.eval = S.val
    rw [hp]
    exact (bitVecEquivFinset order).right_inv S.val

/-- Forward evaluation of `hD.rtPathEquivIndepSet`. -/
@[simp, grind =]
theorem IsExactStableSetDiagram.rtPathEquivIndepSet_apply {G : SimpleGraph V} {n : ℕ}
    {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsExactStableSetDiagram G order D)
    (p : D.RTPath) : (hD.rtPathEquivIndepSet p : Finset V) = bitVecToFinset order p.eval := by rfl

/-- Backward evaluation of `hD.rtPathEquivIndepSet`. -/
@[simp, grind =]
theorem IsExactStableSetDiagram.rtPathEquivIndepSet_symm_eval {G : SimpleGraph V} {n : ℕ}
    {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsExactStableSetDiagram G order D)
    (S : G.indepSets) : (hD.rtPathEquivIndepSet.symm S).eval = finsetToBitVec order S.val := by
  rw [← D.rtPathEquivSol_apply]; exact congrArg Subtype.val (D.rtPathEquivSol.apply_symm_apply _)

/-- Arc label along `hD.rtPathEquivIndepSet.symm S` at layer `j`. -/
@[simp, grind =]
theorem IsExactStableSetDiagram.label_rtPathEquivIndepSet_symm_arcs {G : SimpleGraph V} {n : ℕ}
    {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsExactStableSetDiagram G order D)
    (S : G.indepSets) (j : Fin n) :
    D.label ((hD.rtPathEquivIndepSet.symm S).arcs j) = finsetToBitVec order S.val j := by
  rw [← RTPath.eval_apply, hD.rtPathEquivIndepSet_symm_eval]

end StableSetDiagrams

/-! ### 3. Canonical Top-Down Compilation -/

section TopDownCompilation

variable {V : Type*}

/-- Single top-down transition updating eligible future vertex indices at layer `j`. -/
def stepState (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (order : Fin n ≃ V)
    (j : Fin n) (U : Finset (Fin n)) (b : Bool) : Finset (Fin n) :=
  if b = true then (U.erase j).filter fun k ↦ ¬ G.Adj (order j) (order k) else U.erase j

/-- Reachable state predicate `(i, U)` in the canonical top-down compilation for `(G, order)`. -/
inductive ReachableState (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (order : Fin n ≃ V) :
    Fin (n + 1) → Finset (Fin n) → Prop
  | root : ReachableState G order 0 Finset.univ
  | zero {j : Fin n} {U : Finset (Fin n)} :
      ReachableState G order j.castSucc U → ReachableState G order j.succ (U.erase j)
  | one {j : Fin n} {U : Finset (Fin n)} :
      ReachableState G order j.castSucc U → j ∈ U →
      ReachableState G order j.succ ((U.erase j).filter fun k ↦ ¬ G.Adj (order j) (order k))

/-- Computable finset of eligible vertex index sets reachable at layer `k`. -/
def reachableStateFinset (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (order : Fin n ≃ V) : ℕ → Finset (Finset (Fin n))
  | 0 => {Finset.univ}
  | k + 1 => if hk : k < n then (reachableStateFinset G order k).biUnion fun U ↦
      let j : Fin n := ⟨k, hk⟩
      if j ∈ U then {U.erase j, (U.erase j).filter fun r ↦ ¬ G.Adj (order j) (order r)}
      else {U.erase j} else ∅

/-- Inversion characterization of `ReachableState G order i U`. -/
theorem reachableState_inversion {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    {order : Fin n ≃ V} {i : Fin (n + 1)} {U : Finset (Fin n)} (h : ReachableState G order i U) :
    (i = 0 ∧ U = Finset.univ) ∨ ∃ (j : Fin n) (U₀ : Finset (Fin n)),
      ReachableState G order j.castSucc U₀ ∧ i = j.succ ∧
        (U = U₀.erase j ∨
          (j ∈ U₀ ∧ U = (U₀.erase j).filter fun r ↦ ¬ G.Adj (order j) (order r))) := by
  cases h with
  | root => exact Or.inl ⟨rfl, rfl⟩
  | zero h₀ => exact Or.inr ⟨_, _, h₀, rfl, Or.inl rfl⟩
  | one h₀ hj => exact Or.inr ⟨_, _, h₀, rfl, Or.inr ⟨hj, rfl⟩⟩

/-- Membership equivalence between `ReachableState G order` and `reachableStateFinset G order`. -/
theorem reachableState_iff_mem_reachableStateFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (order : Fin n ≃ V) (k : ℕ) (hk : k ≤ n) (U : Finset (Fin n)) :
    ReachableState G order ⟨k, Nat.lt_succ_of_le hk⟩ U ↔ U ∈ reachableStateFinset G order k := by
  induction k generalizing U with
  | zero =>
    rw [(Fin.ext rfl : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = 0)]
    simp only [reachableStateFinset, Finset.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ReachableState.root⟩
    rcases reachableState_inversion h with ⟨_, hU⟩ | ⟨j, _, _, hsucc, _⟩
    exacts [hU, absurd hsucc.symm (Fin.succ_ne_zero j)]
  | succ k ih =>
    have hk_lt : k < n := hk
    have hcast : (⟨k, hk_lt⟩ : Fin n).castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ :=
      Fin.ext rfl
    have hsucc : (⟨k, hk_lt⟩ : Fin n).succ = ⟨k + 1, Nat.lt_succ_of_le hk⟩ := Fin.ext rfl
    simp only [reachableStateFinset, dite_eq_left hk_lt, Finset.mem_biUnion]; constructor
    · intro h; rcases reachableState_inversion h with ⟨h0, _⟩ | ⟨j', U₀, h₀, hj', hU⟩
      · exact absurd (congrArg Fin.val h0) (by simp)
      · have hj_eq : j' = ⟨k, hk_lt⟩ := Fin.ext (by simpa using (congrArg Fin.val hj').symm)
        subst hj_eq; refine ⟨U₀, (ih (Nat.le_of_succ_le hk) U₀).mp (hcast ▸ h₀), ?_⟩
        by_cases hjU₀ : (⟨k, hk_lt⟩ : Fin n) ∈ U₀
        · rw [ite_eq_left hjU₀]; rcases hU with rfl | ⟨_, rfl⟩ <;> simp
        · rw [ite_eq_right hjU₀]; rcases hU with rfl | ⟨hmem, _⟩; exacts [by simp, absurd hmem hjU₀]
    · rintro ⟨U₀, hU₀, hmem⟩
      have hreach₀ : ReachableState G order (⟨k, hk_lt⟩ : Fin n).castSucc U₀ :=
        hcast ▸ (ih (Nat.le_of_succ_le hk) U₀).mpr hU₀
      rw [← hsucc]; by_cases hjU₀ : (⟨k, hk_lt⟩ : Fin n) ∈ U₀
      · rw [ite_eq_left hjU₀] at hmem; rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact ReachableState.zero hreach₀
        · rw [Finset.mem_singleton.mp hmem']; exact ReachableState.one hreach₀ hjU₀
      · rw [ite_eq_right hjU₀, Finset.mem_singleton] at hmem; rw [hmem]
        exact ReachableState.zero hreach₀

/-- Decidability of `ReachableState G order i U`. -/
instance instDecidableReachableState (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (order : Fin n ≃ V) (i : Fin (n + 1)) (U : Finset (Fin n)) :
    Decidable (ReachableState G order i U) :=
  decidable_of_iff (U ∈ reachableStateFinset G order i.val)
    (reachableState_iff_mem_reachableStateFinset G order i.val (Nat.lt_succ_iff.mp i.isLt) U).symm

/-- Every index `k` in a reachable state `(i, U)` satisfies `i.val ≤ k.val`. -/
theorem reachableState_subset {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    {order : Fin n ≃ V} {i : Fin (n + 1)} {U : Finset (Fin n)}
    (h : ReachableState G order i U) : ∀ k ∈ U, i.val ≤ k.val := by
  induction h with
  | root => intro k _; exact Nat.zero_le k.val
  | @zero j U _ ih =>
    intro k hk; rw [Finset.mem_erase] at hk; have hle := ih k hk.2
    have hne : k.val ≠ j.val := fun hval ↦ hk.1 (Fin.ext hval)
    rw [Fin.val_succ]; rw [Fin.val_castSucc] at hle; omega
  | @one j U _ _ ih =>
    intro k hk; rw [Finset.mem_filter, Finset.mem_erase] at hk; have hle := ih k hk.1.2
    have hne : k.val ≠ j.val := fun hval ↦ hk.1.1 (Fin.ext hval)
    rw [Fin.val_succ]; rw [Fin.val_castSucc] at hle; omega

/-- Sequence of eligible future vertex index subsets generated from `(i₀, U₀)` along `y : ℕ → Bool`.
-/
def stateSeq (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (order : Fin n ≃ V)
    (i₀ : ℕ) (U₀ : Finset (Fin n)) (y : ℕ → Bool) : ℕ → Finset (Fin n)
  | 0 => U₀
  | r + 1 => if h : i₀ + r < n then
      stepState G order ⟨i₀ + r, h⟩ (stateSeq G order i₀ U₀ y r) (y r) else ∅

/-- Membership characterization for `stateSeq G order i₀ U₀ y r`. -/
theorem mem_stateSeq_iff (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (order : Fin n ≃ V)
    (i₀ : ℕ) (U₀ : Finset (Fin n)) (hU₀ : ∀ k ∈ U₀, i₀ ≤ k.val) (y : ℕ → Bool) (r : ℕ)
    (hr : i₀ + r ≤ n) (k : Fin n) :
    k ∈ stateSeq G order i₀ U₀ y r ↔ k ∈ U₀ ∧ i₀ + r ≤ k.val ∧
      ∀ s : ℕ, s < r → y s = true → ∀ hs : i₀ + s < n, ¬ G.Adj (order ⟨i₀ + s, hs⟩) (order k) := by
  induction r with
  | zero =>
    simp only [stateSeq, add_zero, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fun hk ↦ ⟨hk, hU₀ k hk⟩, fun h ↦ h.1⟩
  | succ r ih =>
    have hr' : i₀ + r ≤ n := Nat.le_of_succ_le hr; have h_lt : i₀ + r < n := hr
    have hstep : stateSeq G order i₀ U₀ y (r + 1) =
        stepState G order ⟨i₀ + r, h_lt⟩ (stateSeq G order i₀ U₀ y r) (y r) := by
      dsimp [stateSeq]; rw [dite_eq_left h_lt]
    rw [hstep]; cases hy : y r with
    | false =>
      simp only [stepState, Bool.false_eq_true, ↓reduceIte, Finset.mem_erase, ne_eq, ih hr',
        Fin.ext_iff]
      refine ⟨fun ⟨_, hkU, _hle, hadj⟩ ↦ ⟨hkU, by omega, fun s hs hys hs_lt ↦ ?_⟩,
        fun ⟨hkU, _hle, hadj⟩ ↦
          ⟨by omega, hkU, by omega, fun s hs hys hs_lt ↦ hadj s (Nat.lt_succ_of_lt hs) hys hs_lt⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | rfl
      exacts [hadj s hs' hys hs_lt, by simp_all]
    | true =>
      simp only [stepState, ↓reduceIte, Finset.mem_filter, Finset.mem_erase, ne_eq, ih hr',
        Fin.ext_iff]
      refine ⟨fun ⟨⟨_, hkU, _hle, hadj⟩, hnot⟩ ↦ ⟨hkU, by omega, fun s hs hys hs_lt ↦ ?_⟩,
        fun ⟨hkU, _hle, hadj⟩ ↦ ⟨⟨by omega, hkU, by omega,
          fun s hs hys hs_lt ↦ hadj s (Nat.lt_succ_of_lt hs) hys hs_lt⟩,
          hadj r (Nat.lt_succ_self r) hy h_lt⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | rfl; exacts [hadj s hs' hys hs_lt, hnot]

/-- Reachability of `stateSeq G order i₀ U₀ y r` along valid decision bits. -/
theorem stateSeq_reach (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (order : Fin n ≃ V)
    (i₀ : ℕ) (hi₀ : i₀ ≤ n) (U₀ : Finset (Fin n)) (y : ℕ → Bool)
    (h0 : ReachableState G order ⟨i₀, Nat.lt_succ_of_le hi₀⟩ U₀)
    (hmem : ∀ r : ℕ, (hr : i₀ + r < n) → y r = true →
      ⟨i₀ + r, hr⟩ ∈ stateSeq G order i₀ U₀ y r) (r : ℕ) (hr : i₀ + r ≤ n) :
    ReachableState G order ⟨i₀ + r, Nat.lt_succ_of_le hr⟩ (stateSeq G order i₀ U₀ y r) := by
  induction r with
  | zero =>
    rw [(Fin.ext (add_zero i₀) :
      (⟨i₀ + 0, Nat.lt_succ_of_le hr⟩ : Fin (n + 1)) = ⟨i₀, Nat.lt_succ_of_le hi₀⟩)]; exact h0
  | succ r ih =>
    have h_lt : i₀ + r < n := hr; let j : Fin n := ⟨i₀ + r, h_lt⟩
    have hcast : j.castSucc = ⟨i₀ + r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ := Fin.ext rfl
    have hsucc : j.succ = ⟨i₀ + (r + 1), Nat.lt_succ_of_le hr⟩ := Fin.ext rfl
    have hstep : stateSeq G order i₀ U₀ y (r + 1) =
        stepState G order j (stateSeq G order i₀ U₀ y r) (y r) := by
      dsimp [stateSeq]; rw [dite_eq_left h_lt]
    rw [← hsucc, hstep]; have ihr := hcast ▸ ih (Nat.le_of_succ_le hr)
    cases hy : y r with
    | false => exact ReachableState.zero ihr
    | true => exact ReachableState.one ihr (hmem r h_lt hy)

/-- The terminal state `(Fin.last n, ∅)` is reachable in top-down compilation. -/
theorem reachableState_last_empty (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (order : Fin n ≃ V) : ReachableState G order (Fin.last n) ∅ := by
  have h := stateSeq_reach G order 0 (Nat.zero_le n) Finset.univ (fun _ ↦ false)
    ReachableState.root (fun _ _ hf ↦ absurd hf Bool.false_ne_true) n (by omega)
  have hempty : stateSeq G order 0 Finset.univ (fun _ ↦ false) n = ∅ := by
    ext k; rw [mem_stateSeq_iff G order 0 Finset.univ (fun _ _ ↦ Nat.zero_le _) _ n (by omega) k]
    simp only [Finset.mem_univ, zero_add, true_and, Finset.notMem_empty, iff_false, not_and]
    intro hle; omega
  rwa [(Fin.ext (by simp) : (⟨0 + n, Nat.lt_succ_of_le (by omega)⟩ : Fin (n + 1)) = Fin.last n),
    hempty] at h

/-- If `(Fin.last n, U)` is reachable, then `U = ∅`. -/
theorem reachableState_last_eq_empty {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    {order : Fin n ≃ V} {U : Finset (Fin n)} (h : ReachableState G order (Fin.last n) U) :
    U = ∅ := by
  ext k; simp only [Finset.notMem_empty, iff_false]; intro hk
  have hle := reachableState_subset h k hk; rw [Fin.val_last] at hle; omega

/-- Node type of `exactDecisionDiagram G order`: reachable pairs `(layer, eligible)`. -/
@[ext]
structure ExactNode (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (order : Fin n ≃ V) : Type where
  /-- Layer index of the reachable state. -/
  layer : Fin (n + 1)
  /-- Eligible future vertex-index set at `layer`. -/
  eligible : Finset (Fin n)
  /-- Reachability certificate for `(layer, eligible)`. -/
  reachable : ReachableState G order layer eligible

/-- Decidable equality on `ExactNode G order`. -/
instance instDecidableEqExactNode (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (order : Fin n ≃ V) : DecidableEq (ExactNode G order) := fun u v ↦
  decidable_of_iff (u.layer = v.layer ∧ u.eligible = v.eligible)
    ⟨fun ⟨h1, h2⟩ ↦ ExactNode.ext h1 h2, fun h ↦ by cases h; exact ⟨rfl, rfl⟩⟩

/-- Fintype instance on `ExactNode G order`. -/
instance instFintypeExactNode (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (order : Fin n ≃ V) : Fintype (ExactNode G order) :=
  Fintype.ofEquiv (Σ i : Fin (n + 1), {U : Finset (Fin n) // ReachableState G order i U})
    { toFun := fun ⟨i, U, h⟩ ↦ ⟨i, U, h⟩
      invFun := fun u ↦ ⟨u.layer, u.eligible, u.reachable⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Arc type of `exactDecisionDiagram G order`: reachable triples `(layer, eligible, bit)`. -/
@[ext]
structure ExactArc (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (order : Fin n ≃ V) : Type where
  /-- Layer index of the arc tail. -/
  layer : Fin n
  /-- Eligible future vertex-index set at the arc tail. -/
  eligible : Finset (Fin n)
  /-- Decision bit label (`false` or `true`) carried by the arc. -/
  bit : Bool
  /-- Reachability certificate for the tail state `(layer.castSucc, eligible)`. -/
  reachable : ReachableState G order layer.castSucc eligible
  /-- A `1`-arc (`bit = true`) requires `layer ∈ eligible`. -/
  mem_of_bit : bit = true → layer ∈ eligible

/-- Decidable equality on `ExactArc G order`. -/
instance instDecidableEqExactArc (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (order : Fin n ≃ V) : DecidableEq (ExactArc G order) := fun a b ↦
  decidable_of_iff (a.layer = b.layer ∧ a.eligible = b.eligible ∧ a.bit = b.bit)
    ⟨fun ⟨h1, h2, h3⟩ ↦ ExactArc.ext h1 h2 h3, fun h ↦ by cases h; exact ⟨rfl, rfl, rfl⟩⟩

/-- Fintype instance on `ExactArc G order`. -/
instance instFintypeExactArc (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (order : Fin n ≃ V) : Fintype (ExactArc G order) :=
  Fintype.ofEquiv
    (Σ (j : Fin n) (b : Bool),
      {U : Finset (Fin n) // ReachableState G order j.castSucc U ∧ (b = true → j ∈ U)})
    { toFun := fun ⟨j, b, U, h1, h2⟩ ↦ ⟨j, U, b, h1, h2⟩
      invFun := fun a ↦ ⟨a.layer, a.bit, a.eligible, a.reachable, a.mem_of_bit⟩
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _, _, _⟩ ↦ rfl }

/-- Head map on `ExactArc G order` in top-down compilation. -/
def exactHead (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (order : Fin n ≃ V)
    (a : ExactArc G order) : ExactNode G order :=
  ⟨a.layer.succ, stepState G order a.layer a.eligible a.bit, by
    rcases a with ⟨_, _, b, hr, hb⟩; cases b
    exacts [ReachableState.zero hr, ReachableState.one hr (hb rfl)]⟩

private lemma stateSeq_congr (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (order : Fin n ≃ V)
    (i₀ : ℕ) (U₀ : Finset (Fin n)) (y₁ y₂ : ℕ → Bool) (r : ℕ) (h : ∀ s < r, y₁ s = y₂ s) :
    stateSeq G order i₀ U₀ y₁ r = stateSeq G order i₀ U₀ y₂ r := by
  induction r with
  | zero => rfl
  | succ r ih => dsimp [stateSeq]; split_ifs
                 · rw [ih (fun s hs ↦ h s (Nat.lt_succ_of_lt hs)), h r (Nat.lt_succ_self r)]
                 · rfl

/-- Raw path along `stateSeq G order i₀ U₀ y` from `(i₀, U₀)` to the terminal node. -/
theorem stateSeq_rawRTPath (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (order : Fin n ≃ V)
    (i₀ : ℕ) (hi₀ : i₀ ≤ n) (U₀ : Finset (Fin n)) (y : ℕ → Bool)
    (h0 : ReachableState G order ⟨i₀, Nat.lt_succ_of_le hi₀⟩ U₀)
    (hmem : ∀ r : ℕ, (hr : i₀ + r < n) → y r = true →
      ⟨i₀ + r, hr⟩ ∈ stateSeq G order i₀ U₀ y r) :
    let m := n - i₀
    let tailF : ExactArc G order → ExactNode G order :=
      fun a ↦ ⟨a.layer.castSucc, a.eligible, a.reachable⟩
    let termN : ExactNode G order := ⟨Fin.last n, ∅, reachableState_last_empty G order⟩
    let arcs : Fin m → ExactArc G order := fun r ↦
      ⟨⟨i₀ + r.val, by omega⟩, stateSeq G order i₀ U₀ y r.val, y r.val,
        stateSeq_reach G order i₀ hi₀ U₀ y h0 hmem r.val (by omega),
        fun hy ↦ hmem r.val (by omega) hy⟩
    IsRawRTPath m ⟨⟨i₀, Nat.lt_succ_of_le hi₀⟩, U₀, h0⟩ termN tailF (exactHead G order) arcs ∧
    ∀ (k : ℕ) (hk : k ≤ m),
      let u := pathNode ⟨⟨i₀, Nat.lt_succ_of_le hi₀⟩, U₀, h0⟩ (exactHead G order) arcs
        ⟨k, Nat.lt_succ_of_le hk⟩
      u.layer = ⟨i₀ + k, Nat.lt_succ_of_le (by omega)⟩ ∧
        u.eligible = stateSeq G order i₀ U₀ y k := by
  intro m tailF termN arcs
  have hnode : ∀ (k : ℕ) (hk : k ≤ m),
      let u := pathNode ⟨⟨i₀, Nat.lt_succ_of_le hi₀⟩, U₀, h0⟩ (exactHead G order) arcs
        ⟨k, Nat.lt_succ_of_le hk⟩
      u.layer = ⟨i₀ + k, Nat.lt_succ_of_le (by omega)⟩ ∧
        u.eligible = stateSeq G order i₀ U₀ y k := by
    intro k; induction k with
    | zero =>
      intro hk; dsimp only
      rw [(Fin.ext rfl : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = 0), pathNode_zero]
      exact ⟨Fin.ext (add_zero i₀).symm, rfl⟩
    | succ k _ =>
      intro hk; dsimp only; let r : Fin m := ⟨k, by omega⟩
      rw [(Fin.ext rfl : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = r.succ), pathNode_succ]
      have hst : stateSeq G order i₀ U₀ y (k + 1) =
          stepState G order ⟨i₀ + k, by omega⟩ (stateSeq G order i₀ U₀ y k) (y k) := by
        dsimp [stateSeq]; rw [dite_eq_left (by omega)]
      rw [hst]; exact ⟨rfl, rfl⟩
  refine ⟨?_, hnode⟩; rw [isRawRTPath_def]; refine ⟨fun r ↦ ?_, ?_⟩
  · rw [(Fin.ext rfl : r.castSucc = ⟨r.val, Nat.lt_succ_of_le (Nat.le_of_lt r.isLt)⟩)]
    obtain ⟨hl, he⟩ := hnode r.val (Nat.le_of_lt r.isLt)
    exact ExactNode.ext hl.symm he.symm
  · rw [(Fin.ext rfl : Fin.last m = ⟨m, Nat.lt_succ_of_le le_rfl⟩)]
    obtain ⟨hl, he⟩ := hnode m le_rfl
    have him : i₀ + m = n := Nat.add_sub_cancel' hi₀
    have hempty : stateSeq G order i₀ U₀ y m = ∅ := by
      ext k; rw [mem_stateSeq_iff G order i₀ U₀ (reachableState_subset h0) y m (by omega) k]
      simp only [Finset.notMem_empty, iff_false, not_and]; intro _ hle; omega
    exact ExactNode.ext (hl.trans (Fin.ext (by simp [him, termN]))) (he.trans hempty)

private lemma exists_reach_seq_step {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (order : Fin n ≃ V) (j : Fin n) (U₀ : Finset (Fin n)) (b : Bool) (hb : b = true → j ∈ U₀)
    (ih : ∃ y₀ : ℕ → Bool, stateSeq G order 0 Finset.univ y₀ j.castSucc.val = U₀ ∧
      ∀ r < j.castSucc.val, (hr : r < n) → y₀ r = true →
        ⟨r, hr⟩ ∈ stateSeq G order 0 Finset.univ y₀ r) :
    ∃ y : ℕ → Bool, stateSeq G order 0 Finset.univ y j.succ.val = stepState G order j U₀ b ∧
      ∀ r < j.succ.val, (hr : r < n) → y r = true →
        ⟨r, hr⟩ ∈ stateSeq G order 0 Finset.univ y r := by
  obtain ⟨y₀, hy₀_eq, hy₀_mem⟩ := ih
  let y : ℕ → Bool := fun r ↦ if r = j.val then b else y₀ r
  have hcongr : ∀ k ≤ j.val, stateSeq G order 0 Finset.univ y k =
      stateSeq G order 0 Finset.univ y₀ k := fun k hk ↦
    stateSeq_congr G order 0 Finset.univ y y₀ k (fun s hs ↦ ite_eq_right (by omega))
  have hj_eq : stateSeq G order 0 Finset.univ y j.val = U₀ :=
    (hcongr j.val le_rfl).trans (by rw [← Fin.val_castSucc j, hy₀_eq])
  refine ⟨y, ?_, fun r hr hr_lt hyr ↦ ?_⟩
  · rw [Fin.val_succ]; dsimp [stateSeq]; rw [dite_eq_left (by simp [j.isLt]), hj_eq]; simp [y]
  · rw [Fin.val_succ] at hr; rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr' | rfl
    · rw [hcongr r (Nat.le_of_lt hr')]; exact hy₀_mem r hr' hr_lt (by simpa [y, hr'.ne] using hyr)
    · rw [hj_eq]; exact hb (by simpa [y] using hyr)

/-- Any reachable state `(i, U)` is generated by a prefix decision vector from `(0, Finset.univ)`.
-/
theorem exists_reach_seq (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (order : Fin n ≃ V)
    (i : Fin (n + 1)) (U : Finset (Fin n)) (h : ReachableState G order i U) :
    ∃ y : ℕ → Bool, stateSeq G order 0 Finset.univ y i.val = U ∧
      ∀ r : ℕ, r < i.val → (hr : r < n) → y r = true →
        ⟨r, hr⟩ ∈ stateSeq G order 0 Finset.univ y r := by
  induction h with
  | root => exact ⟨fun _ ↦ false, rfl, fun r hr _ _ ↦ absurd hr (Nat.not_lt_zero r)⟩
  | @zero j U₀ _ ih =>
    exact exists_reach_seq_step order j U₀ false (fun hf ↦ absurd hf Bool.false_ne_true) ih
  | @one j U₀ _ hj ih =>
    exact exists_reach_seq_step order j U₀ true (fun _ ↦ hj) ih

private lemma exactPath_at_layer {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}
    (order : Fin n ≃ V) (k : ℕ) (hk : k ≤ n) (U : Finset (Fin n)) (b : Bool)
    (y₀ : ℕ → Bool) (hy₀_eq : stateSeq G order 0 Finset.univ y₀ k = U)
    (hy₀_mem : ∀ r < k, (hr : r < n) → y₀ r = true →
      ⟨r, hr⟩ ∈ stateSeq G order 0 Finset.univ y₀ r)
    (hb : b = true → (hk_lt : k < n) → ⟨k, hk_lt⟩ ∈ U) :
    let tailF : ExactArc G order → ExactNode G order :=
      fun a ↦ ⟨a.layer.castSucc, a.eligible, a.reachable⟩
    let termN : ExactNode G order := ⟨Fin.last n, ∅, reachableState_last_empty G order⟩
    let rootN : ExactNode G order := ⟨0, Finset.univ, ReachableState.root⟩
    ∃ arcs : Fin n → ExactArc G order, IsRawRTPath n rootN termN tailF (exactHead G order) arcs ∧
      (let u := pathNode rootN (exactHead G order) arcs ⟨k, Nat.lt_succ_of_le hk⟩
       u.layer = ⟨k, Nat.lt_succ_of_le hk⟩ ∧ u.eligible = U) ∧
      (∀ hk_lt : k < n,
        let a := arcs ⟨k, hk_lt⟩
        a.layer = ⟨k, hk_lt⟩ ∧ a.eligible = U ∧ a.bit = b) := by
  intro tailF termN rootN
  let y : ℕ → Bool := fun r ↦ if r < k then y₀ r else if r = k then b else false
  have hcongr : ∀ s ≤ k, stateSeq G order 0 Finset.univ y s = stateSeq G order 0 Finset.univ y₀ s :=
    fun s hs ↦ stateSeq_congr G order 0 Finset.univ y y₀ s (fun t ht ↦ ite_eq_left (by omega))
  have hk_eq : stateSeq G order 0 Finset.univ y k = U := (hcongr k le_rfl).trans hy₀_eq
  have hmem : ∀ r : ℕ, (hr : 0 + r < n) → y r = true →
      ⟨0 + r, hr⟩ ∈ stateSeq G order 0 Finset.univ y r := by
    intro r hr hyr; rw [(Fin.ext (zero_add r) : (⟨0 + r, hr⟩ : Fin n) = ⟨r, by omega⟩)]
    by_cases hrk : r < k
    · rw [hcongr r (Nat.le_of_lt hrk)]; exact hy₀_mem r hrk (by omega) (by simpa [y, hrk] using hyr)
    · have hr_eq : r = k := by by_contra hne; simp [y, hrk, hne] at hyr
      subst hr_eq; rw [hk_eq]; exact hb (by simpa [y] using hyr) (by omega)
  obtain ⟨hraw, hnode⟩ := stateSeq_rawRTPath G order 0 (Nat.zero_le n) Finset.univ y
    ReachableState.root hmem
  let arcs : Fin n → ExactArc G order := fun r ↦
    ⟨⟨0 + r.val, by omega⟩, stateSeq G order 0 Finset.univ y r.val, y r.val,
      stateSeq_reach G order 0 (Nat.zero_le n) Finset.univ y ReachableState.root hmem
        r.val (by omega), fun hy ↦ hmem r.val (by omega) hy⟩
  refine ⟨arcs, by simpa [arcs, rootN, tailF, termN] using hraw, ?_, fun hk_lt ↦ ?_⟩
  · have hn0 := hnode k hk
    dsimp only at hn0 ⊢
    have hn2 : (pathNode rootN (exactHead G order) arcs ⟨k, Nat.lt_succ_of_le hk⟩).eligible =
        stateSeq G order 0 Finset.univ y k := by simpa [arcs, rootN] using hn0.2
    exact ⟨by simpa [arcs, rootN] using hn0.1, hn2.trans hk_eq⟩
  · refine ⟨Fin.ext (zero_add k), hk_eq, ?_⟩
    dsimp only [arcs, y]; rw [ite_eq_right (lt_irrefl k), ite_eq_left rfl]

/-- Canonical top-down compiled binary decision diagram `D^*(G, order)` of depth `n`. -/
abbrev exactDecisionDiagram (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ}
    (order : Fin n ≃ V) : DecisionDiagram n where
  Node := ExactNode G order
  Arc := ExactArc G order
  layer u := u.layer
  root := ⟨0, Finset.univ, ReachableState.root⟩
  terminal := ⟨Fin.last n, ∅, reachableState_last_empty G order⟩
  tail a := ⟨a.layer.castSucc, a.eligible, a.reachable⟩
  head := exactHead G order
  label a := a.bit
  layer_root := rfl
  eq_root_of_layer_zero u hu := by
    rcases u with ⟨i, U, hreach⟩; change i = 0 at hu; subst hu
    rcases reachableState_inversion hreach with ⟨_, rfl⟩ | ⟨j, _, _, hsucc, _⟩
    exacts [rfl, absurd hsucc.symm (Fin.succ_ne_zero j)]
  layer_terminal := rfl
  eq_terminal_of_layer_last u hu := by
    rcases u with ⟨i, U, hreach⟩; change i = Fin.last n at hu; subst hu
    obtain rfl := reachableState_last_eq_empty hreach; rfl
  layer_head a := by rcases a with ⟨_, _, _, _, _⟩; rfl
  existsUnique_zero_arc u hu := by
    rcases u with ⟨i, U, hreach⟩
    have hi_ne : i ≠ Fin.last n := fun hi ↦ by
      apply hu; subst hi; obtain rfl := reachableState_last_eq_empty hreach; rfl
    let j : Fin n := ⟨i.val, lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
      (fun hval ↦ hi_ne (Fin.ext hval))⟩
    have hj_cast : j.castSucc = i := Fin.ext rfl
    refine ⟨⟨j, U, false, hj_cast ▸ hreach, fun hf ↦ absurd hf Bool.false_ne_true⟩,
      ⟨ExactNode.ext hj_cast rfl, rfl⟩, ?_⟩
    rintro ⟨j', U', b', hreach', hb'⟩ ⟨htail, hlab⟩; dsimp only at htail hlab; subst hlab
    have hj_eq : j' = j := Fin.ext (by simpa [j] using congrArg (fun x ↦ x.layer.val) htail)
    subst hj_eq
    have hU_eq : U' = U := by simpa [hj_cast] using congrArg ExactNode.eligible htail
    subst hU_eq; rfl
  unique_one_arc u a₁ a₂ ht₁ hl₁ ht₂ hl₂ := by
    rcases a₁ with ⟨j₁, U₁, b₁, _, _⟩; rcases a₂ with ⟨j₂, U₂, b₂, _, _⟩
    dsimp only at ht₁ hl₁ ht₂ hl₂; subst hl₁ hl₂; have ht12 := ht₁.trans ht₂.symm
    have hj_eq : j₁ = j₂ := Fin.ext (by simpa using congrArg (fun x ↦ x.layer.val) ht12)
    subst hj_eq
    have hU_eq : U₁ = U₂ := by simpa using congrArg ExactNode.eligible ht12
    subst hU_eq; rfl
  node_on_path u := by
    rcases u with ⟨i, U, h⟩; obtain ⟨y₀, hy₀_eq, hy₀_mem⟩ := exists_reach_seq G order i U h
    obtain ⟨arcs, hraw, hnode, _⟩ := exactPath_at_layer order i.val (Nat.lt_succ_iff.mp i.isLt)
      U false y₀ hy₀_eq hy₀_mem (fun hf _ ↦ absurd hf Bool.false_ne_true)
    exact ⟨arcs, hraw, i, ExactNode.ext hnode.1 hnode.2⟩
  arc_on_path a := by
    rcases a with ⟨j, U, b, hreach, hb⟩
    obtain ⟨y₀, hy₀_eq, hy₀_mem⟩ := exists_reach_seq G order j.castSucc U hreach
    obtain ⟨arcs, hraw, _, harc⟩ := exactPath_at_layer order j.val (Nat.le_of_lt j.isLt)
      U b y₀ hy₀_eq hy₀_mem (fun hb' _ ↦ hb hb')
    obtain ⟨h1, h2, h3⟩ := harc j.isLt
    exact ⟨arcs, hraw, j, ExactArc.ext h1 h2 h3⟩

private lemma exactArcSeq_indep {G : SimpleGraph V} [DecidableRel G.Adj]
    {n m : ℕ} (order : Fin n ≃ V) (i : Fin (n + 1)) (U : Finset (Fin n))
    (hreach : ReachableState G order i U) (hm : i.val + m ≤ n)
    (arcs : Fin m → ExactArc G order)
    (hraw : ∀ r : Fin m,
      (⟨(arcs r).layer.castSucc, (arcs r).eligible, (arcs r).reachable⟩ : ExactNode G order) =
        pathNode ⟨i, U, hreach⟩ (exactHead G order) arcs r.castSucc) :
    (∀ r : Fin m, (arcs r).bit = true → ⟨i.val + r.val, by omega⟩ ∈ U) ∧
      ∀ r₁ r₂ : Fin m, r₁ < r₂ → (arcs r₁).bit = true → (arcs r₂).bit = true →
        ¬ G.Adj (order ⟨i.val + r₁.val, by omega⟩) (order ⟨i.val + r₂.val, by omega⟩) := by
  let yExt : ℕ → Bool := fun r ↦ if hr : r < m then (arcs ⟨r, hr⟩).bit else false
  have hnode : ∀ (k : ℕ) (hk : k ≤ m),
      let u := pathNode (⟨i, U, hreach⟩ : ExactNode G order) (exactHead G order) arcs
        ⟨k, Nat.lt_succ_of_le hk⟩
      u.layer = ⟨i.val + k, Nat.lt_succ_of_le (by omega)⟩ ∧
        u.eligible = stateSeq G order i.val U yExt k := by
    intro k; induction k with
    | zero =>
      intro hk; dsimp only
      rw [(Fin.ext rfl : (⟨0, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = 0), pathNode_zero]
      exact ⟨rfl, rfl⟩
    | succ k ih =>
      intro hk; dsimp only; let r : Fin m := ⟨k, by omega⟩
      rw [(Fin.ext rfl : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = r.succ), pathNode_succ]
      have hcast : r.castSucc = ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ := Fin.ext rfl
      obtain ⟨hl_ih, he_ih⟩ := ih (Nat.le_of_succ_le hk)
      have htail_l := (congrArg ExactNode.layer (hraw r)).trans (hcast ▸ hl_ih)
      have htail_e := (congrArg ExactNode.eligible (hraw r)).trans (hcast ▸ he_ih)
      have hj₁ : (arcs r).layer = ⟨i.val + k, by omega⟩ :=
        Fin.ext (by simpa using congrArg Fin.val htail_l)
      have hU₁ : (arcs r).eligible = stateSeq G order i.val U yExt k := htail_e
      have hb₁ : (arcs r).bit = yExt k := by dsimp [yExt]; rw [dite_eq_left r.isLt]
      dsimp [stateSeq]; rw [dite_eq_left (by omega)]
      exact ⟨Fin.ext (by dsimp [exactHead]; simp [hj₁]; omega),
        by dsimp [exactHead]; rw [hj₁, hU₁, hb₁]⟩
  have harc_eq : ∀ r : Fin m, (arcs r).layer = ⟨i.val + r.val, by omega⟩ ∧
      (arcs r).eligible = stateSeq G order i.val U yExt r.val := by
    intro r
    have hcast : r.castSucc = ⟨r.val, Nat.lt_succ_of_le (Nat.le_of_lt r.isLt)⟩ := Fin.ext rfl
    obtain ⟨hl_r, he_r⟩ := hnode r.val (Nat.le_of_lt r.isLt)
    have htail_l := (congrArg ExactNode.layer (hraw r)).trans (hcast ▸ hl_r)
    have htail_e := (congrArg ExactNode.eligible (hraw r)).trans (hcast ▸ he_r)
    exact ⟨Fin.ext (by simpa using congrArg Fin.val htail_l), htail_e⟩
  refine ⟨fun r hyr ↦ ?_, fun r₁ r₂ hr12 hy1 hy2 ↦ ?_⟩
  · obtain ⟨hj₁, hU₁⟩ := harc_eq r
    exact ((mem_stateSeq_iff G order i.val U (reachableState_subset hreach) yExt r.val
      (by omega) ⟨i.val + r.val, by omega⟩).mp (hj₁ ▸ hU₁ ▸ (arcs r).mem_of_bit hyr)).1
  · obtain ⟨hj₂, hU₂⟩ := harc_eq r₂
    exact ((mem_stateSeq_iff G order i.val U (reachableState_subset hreach) yExt r₂.val
      (by omega) ⟨i.val + r₂.val, by omega⟩).mp (hj₂ ▸ hU₂ ▸ (arcs r₂).mem_of_bit hy2)).2.2
      r₁.val hr12 (by simpa [yExt, r₁.isLt] using hy1) (by omega)

private lemma subpathFrom_char {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} (order : Fin n ≃ V) (i : Fin (n + 1)) (U : Finset (Fin n))
    (hreach : ReachableState G order i U) (y : Fin (n - i.val) → Bool) :
    (∃ q : (exactDecisionDiagram G order).SubpathFrom ⟨i, U, hreach⟩, q.eval = y) ↔
      (∀ r : Fin (n - i.val), y r = true → ⟨i.val + r.val, by omega⟩ ∈ U) ∧
        ∀ r₁ r₂ : Fin (n - i.val), r₁ < r₂ → y r₁ = true → y r₂ = true →
          ¬ G.Adj (order ⟨i.val + r₁.val, by omega⟩) (order ⟨i.val + r₂.val, by omega⟩) := by
  constructor
  · rintro ⟨q, rfl⟩; have hm : i.val + (n - i.val) ≤ n := by omega
    simpa [SubpathFrom.eval_apply] using
      exactArcSeq_indep order i U hreach hm q.arcs (fun r ↦ q.isRaw.1 r)
  · rintro ⟨hU, hind⟩
    let yExt : ℕ → Bool := fun r ↦ if hr : r < n - i.val then y ⟨r, hr⟩ else false
    have hmem : ∀ r : ℕ, (hr : i.val + r < n) → yExt r = true →
        ⟨i.val + r, hr⟩ ∈ stateSeq G order i.val U yExt r := by
      intro r hr hyr; have hr_lt : r < n - i.val := by omega
      have hyr' : y ⟨r, hr_lt⟩ = true := by simpa [yExt, hr_lt] using hyr
      rw [mem_stateSeq_iff G order i.val U (reachableState_subset hreach) yExt r (by omega)]
      refine ⟨hU ⟨r, hr_lt⟩ hyr', le_rfl, fun s hs hys _ ↦ hind ⟨s, by omega⟩ ⟨r, hr_lt⟩ hs
        (by simpa [yExt, show s < n - i.val by omega] using hys) hyr'⟩
    have hi_eq : (⟨i.val, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp i.isLt)⟩ : Fin (n + 1)) = i :=
      Fin.ext rfl
    obtain ⟨hraw, _⟩ := stateSeq_rawRTPath G order i.val (Nat.lt_succ_iff.mp i.isLt) U yExt
      (hi_eq ▸ hreach) hmem
    have hraw' : IsRawRTPath (n - i.val) ⟨i, U, hreach⟩
        (exactDecisionDiagram G order).terminal (exactDecisionDiagram G order).tail
        (exactDecisionDiagram G order).head
        (fun r : Fin (n - i.val) ↦
          ⟨⟨i.val + r.val, by omega⟩, stateSeq G order i.val U yExt r.val, yExt r.val,
            stateSeq_reach G order i.val (Nat.lt_succ_iff.mp i.isLt) U yExt (hi_eq ▸ hreach)
              hmem r.val (by omega),
            fun hy ↦ hmem r.val (by omega) hy⟩) := by simpa [hi_eq] using hraw
    refine ⟨⟨_, hraw'⟩, funext fun r ↦ ?_⟩
    rw [SubpathFrom.eval_apply]; dsimp only [yExt]; rw [dite_eq_left r.isLt]

/-- The canonical top-down compiled diagram `exactDecisionDiagram G order` is an exact stable
set decision diagram for `(G, order)`. -/
theorem isExactStableSetDiagram_exactDecisionDiagram [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (order : Fin n ≃ V) :
    IsExactStableSetDiagram G order (exactDecisionDiagram G order) := by
  let D := exactDecisionDiagram G order; rw [isExactStableSetDiagram_def, D.isExactFor_def]
  ext x; rw [Set.mem_preimage, bitVecEquivFinset_apply, Set.mem_ofPred_eq]; constructor
  · intro hx; obtain ⟨p, rfl⟩ := exists_rtPath_eval_eq_of_mem_solSet hx
    have hind := (exactArcSeq_indep order 0 Finset.univ ReachableState.root
      (by simp) p.arcs (fun r ↦ p.isRaw.1 r)).2
    intro v hv w hw hvw hadj; rw [Finset.mem_coe, mem_bitVecToFinset_iff,
      RTPath.eval_apply] at hv hw
    let i₁ : Fin n := order.symm v; let i₂ : Fin n := order.symm w
    have hne : i₁.val ≠ i₂.val := fun heq ↦ hvw (order.symm.injective (Fin.ext heq))
    have hfin0 : ∀ k : Fin n, (⟨(0 : Fin (n + 1)).val + k.val, by simp⟩ : Fin n) = k :=
      fun k ↦ Fin.ext (by simp)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := hind i₁ i₂ hlt hv hw; rw [hfin0 i₁, hfin0 i₂] at h1
      exact h1 (by simpa [i₁, i₂] using hadj)
    · have h1 := hind i₂ i₁ hlt hw hv; rw [hfin0 i₁, hfin0 i₂] at h1
      exact h1 (by simpa [i₁, i₂] using hadj.symm)
  · intro hind; let xExt : ℕ → Bool := fun r ↦ if hr : r < n then x ⟨r, hr⟩ else false
    have hmem : ∀ r : ℕ, (hr : 0 + r < n) → xExt r = true →
        ⟨0 + r, hr⟩ ∈ stateSeq G order 0 Finset.univ xExt r := by
      intro r hr hyr; have hr_lt : r < n := by omega
      have hyr' : x ⟨r, hr_lt⟩ = true := by simpa [xExt, hr_lt] using hyr
      rw [mem_stateSeq_iff G order 0 Finset.univ (fun _ _ ↦ Nat.zero_le _) xExt r (by omega)]
      refine ⟨Finset.mem_univ _, le_rfl, fun s hs hys hs_lt ↦ ?_⟩
      have hs_lt' : s < n := by omega
      have hys' : x ⟨s, hs_lt'⟩ = true := by simpa [xExt, hs_lt'] using hys
      have hmem₁ : order ⟨0 + s, hs_lt⟩ ∈ bitVecToFinset order x := by
        rw [mem_bitVecToFinset_iff, order.symm_apply_apply,
          (Fin.ext (zero_add s) : (⟨0 + s, hs_lt⟩ : Fin n) = ⟨s, hs_lt'⟩)]; exact hys'
      have hmem₂ : order ⟨0 + r, hr⟩ ∈ bitVecToFinset order x := by
        rw [mem_bitVecToFinset_iff, order.symm_apply_apply,
          (Fin.ext (zero_add r) : (⟨0 + r, hr⟩ : Fin n) = ⟨r, hr_lt⟩)]; exact hyr'
      have hne : order ⟨0 + s, hs_lt⟩ ≠ order ⟨0 + r, hr⟩ := fun heq ↦ hs.ne (by
        simpa using congrArg Fin.val (order.injective heq))
      exact hind hmem₁ hmem₂ hne
    obtain ⟨hraw, _⟩ := stateSeq_rawRTPath G order 0 (Nat.zero_le n) Finset.univ xExt
      ReachableState.root hmem
    let arcs : Fin n → ExactArc G order := fun r ↦
      ⟨⟨0 + r.val, by omega⟩, stateSeq G order 0 Finset.univ xExt r.val, xExt r.val,
        stateSeq_reach G order 0 (Nat.zero_le n) Finset.univ xExt ReachableState.root hmem
          r.val (by omega), fun hy ↦ hmem r.val (by omega) hy⟩
    let p : D.RTPath := ⟨arcs, by simpa [D, arcs] using hraw⟩
    have hev : p.eval = x := by
      ext j; rw [RTPath.eval_apply]; dsimp only [p, D, arcs, xExt]; rw [dite_eq_left j.isLt]
    rw [← hev]
    have hp : (D.rtPathEquivSol p : Fin n → Bool) ∈ D.solFinset := (D.rtPathEquivSol p).property
    rwa [D.rtPathEquivSol_apply p, D.mem_solFinset_iff] at hp

/-- The canonical top-down compiled diagram `exactDecisionDiagram G order` is reduced. -/
theorem isReduced_exactDecisionDiagram (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (order : Fin n ≃ V) :
    (exactDecisionDiagram G order).IsReduced := by
  rw [DecisionDiagram.isReduced_def]; intro u v huv
  rcases u with ⟨i, U, hu⟩; rcases v with ⟨i', U', hv⟩
  obtain ⟨hl, h₁, h₂⟩ := ((exactDecisionDiagram G order).areEquivalentNodes_iff
    ⟨i, U, hu⟩ ⟨i', U', hv⟩).mp huv
  have hi_eq : i = i' := hl; subst hi_eq
  have hU_eq : U = U' := by
    ext k; by_cases hik : i.val ≤ k.val
    · let y : Fin (n - i.val) → Bool := fun r ↦ decide (i.val + r.val = k.val)
      have hchar₁ := subpathFrom_char order i U hu y
      have hchar₂ := subpathFrom_char order i U' hv y
      have hsub_iff :
          (∃ q₁ : (exactDecisionDiagram G order).SubpathFrom ⟨i, U, hu⟩, q₁.eval = y) ↔
          (∃ q₂ : (exactDecisionDiagram G order).SubpathFrom ⟨i, U', hv⟩, q₂.eval = y) :=
        ⟨fun ⟨q₁, hq₁⟩ ↦ let ⟨q₂, hq⟩ := h₁ q₁
          ⟨q₂, funext fun r ↦ (hq r).symm.trans (congr_fun hq₁ r)⟩,
         fun ⟨q₂, hq₂⟩ ↦ let ⟨q₁, hq⟩ := h₂ q₂
          ⟨q₁, funext fun r ↦ (hq r).trans (congr_fun hq₂ r)⟩⟩
      have hcond : ∀ W : Finset (Fin n),
          ((∀ r : Fin (n - i.val), y r = true → ⟨i.val + r.val, by omega⟩ ∈ W) ∧
            ∀ r₁ r₂ : Fin (n - i.val), r₁ < r₂ → y r₁ = true → y r₂ = true →
              ¬ G.Adj (order ⟨i.val + r₁.val, by omega⟩) (order ⟨i.val + r₂.val, by omega⟩)) ↔
          k ∈ W := by
        intro W; constructor
        · rintro ⟨hW, _⟩
          exact (Fin.ext (Nat.add_sub_of_le hik) :
            (⟨i.val + (k.val - i.val), by omega⟩ : Fin n) = k) ▸
            hW ⟨k.val - i.val, by omega⟩ (by simp [y, Nat.add_sub_of_le hik])
        · intro hkW; refine ⟨fun r hyr ↦ ?_, fun r₁ r₂ hr12 hy1 hy2 _ ↦ ?_⟩
          · simp only [y, decide_eq_true_eq] at hyr
            exact (Fin.ext hyr : (⟨i.val + r.val, by omega⟩ : Fin n) = k) ▸ hkW
          · simp only [y, decide_eq_true_eq] at hy1 hy2; exact hr12.ne (Fin.ext (by omega))
      exact ((hcond U).symm.trans (hchar₁.symm.trans (hsub_iff.trans hchar₂))).trans (hcond U')
    · have hkU : k ∉ U := fun hk ↦ hik (reachableState_subset hu k hk)
      have hkU' : k ∉ U' := fun hk ↦ hik (reachableState_subset hv k hk)
      simp [hkU, hkU']
  subst hU_eq; rfl

end TopDownCompilation

/-! ### 4. Integral Coloring Flows on Exact Stable Set Diagrams -/

section IntegralColoringFlows

variable {V : Type*} [Fintype V]

private lemma isIntegralColoringFlow_zero (D : DecisionDiagram 0) : D.IsIntegralColoringFlow 0 := by
  rw [D.isIntegralColoringFlow_def]
  exact ⟨fun j ↦ Fin.elim0 j, fun u hr _ ↦
    absurd (D.eq_root_of_layer_zero u (Fin.ext (by omega))) hr, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩

private lemma integralFlowVal_zero (D : DecisionDiagram 0) : D.integralFlowVal = 0 := by
  rw [D.integralFlowVal_def]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨0, isIntegralColoringFlow_zero D, by
    rw [D.intFlowValue_def]; simp⟩)

private lemma pathFlow_int_props {n : ℕ} (D : DecisionDiagram n) (w : D.RTPath → ℤ)
    (hw : ∀ p : D.RTPath, 0 ≤ w p) :
    let y : D.Arc → ℤ := fun a ↦ ∑ p : D.RTPath, if a ∈ p then w p else 0
    (∀ u : D.Node, u ≠ D.root → u ≠ D.terminal →
      ∑ a ∈ D.inArcs u, y a - ∑ a ∈ D.outArcs u, y a = 0) ∧
    (∀ j : Fin n, ∑ a ∈ D.layerOneArcs j, y a =
      ∑ p : D.RTPath, if p.eval j = true then w p else 0) ∧
    (0 < n → D.intFlowValue y = ∑ p : D.RTPath, w p) := by
  intro y; let wR : D.RTPath → ℝ := fun p ↦ (w p : ℝ)
  have hwR : ∀ p : D.RTPath, 0 ≤ wR p := fun p ↦ Int.cast_nonneg (hw p)
  have hyR : (fun a ↦ (y a : ℝ)) = D.pathFlow wR := by
    ext a; rw [D.pathFlow_apply]; push_cast [y]
    exact Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp [wR]
  have hrt := D.isRTFlow_pathFlow hwR
  refine ⟨fun u hr ht ↦ ?_, fun j ↦ ?_, fun hn ↦ ?_⟩
  · have hc := hrt.conservation hr ht; rw [← hyR] at hc; dsimp only at hc
    exact sub_eq_zero.mpr (by exact_mod_cast hc)
  · have hs := D.sum_layerOneArcs_pathFlow wR j; rw [← hyR] at hs
    have hs' : ((∑ a ∈ D.layerOneArcs j, y a : ℤ) : ℝ) =
        ((∑ p : D.RTPath, if p.eval j = true then w p else 0 : ℤ) : ℝ) := by push_cast; rw [hs]
    exact_mod_cast hs'
  · have hv := D.flowValue_pathFlow hn wR; rw [D.flowValue_def, ← hyR] at hv
    dsimp only [wR] at hv; rw [D.intFlowValue_def]; exact_mod_cast hv

private lemma exists_isIntegralColoringFlow_of_vcip [DecidableEq V] {G : SimpleGraph V} {n : ℕ}
    {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsExactStableSetDiagram G order D)
    {z : Finset V → ℤ} (hz : IsVCIPFeasible G z) (htot : ∑ S ∈ G.indepSets, z S ≤ (n : ℤ)) :
    ∃ y : D.Arc → ℤ, D.IsIntegralColoringFlow y ∧ D.intFlowValue y = ∑ S ∈ G.indepSets, z S := by
  classical
  by_cases hn : n = 0
  · subst hn; have hsum0 : ∑ S ∈ G.indepSets, z S = 0 :=
      le_antisymm htot (Finset.sum_nonneg fun S hS ↦ hz.nonneg hS)
    refine ⟨0, isIntegralColoringFlow_zero D, ?_⟩; rw [D.intFlowValue_def]; simp [hsum0]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let w : D.RTPath → ℤ := fun p ↦ z (hD.rtPathEquivIndepSet p).val
    have hw_nonneg : ∀ p : D.RTPath, 0 ≤ w p :=
      fun p ↦ hz.nonneg (hD.rtPathEquivIndepSet p).property
    obtain ⟨hcons, hlay, hval⟩ := pathFlow_int_props D w hw_nonneg
    let y : D.Arc → ℤ := fun a ↦ ∑ p : D.RTPath, if a ∈ p then w p else 0
    have hsum_w : ∑ p : D.RTPath, w p = ∑ S ∈ G.indepSets, z S := by
      rw [← Finset.sum_coe_sort G.indepSets]
      exact Equiv.sum_comp hD.rtPathEquivIndepSet (fun S : G.indepSets ↦ z S.val)
    refine ⟨y, ?_, (hval hn_pos).trans hsum_w⟩; rw [D.isIntegralColoringFlow_def]
    refine ⟨fun j ↦ ?_, hcons, fun a ↦ ⟨Finset.sum_nonneg fun p _ ↦ ?_, ?_⟩⟩
    · have hsum_j : (∑ p : D.RTPath, if p.eval j = true then w p else 0) =
          ∑ S ∈ G.indepSets.filter (fun S ↦ order j ∈ S), z S := by
        rw [← Equiv.sum_comp hD.rtPathEquivIndepSet.symm
          (fun p : D.RTPath ↦ if p.eval j = true then w p else 0), Finset.sum_filter,
          ← Finset.sum_coe_sort G.indepSets (fun S ↦ if order j ∈ S then z S else 0)]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        dsimp only [w]; rw [Equiv.apply_symm_apply, hD.rtPathEquivIndepSet_symm_eval]
        by_cases _hmem : order j ∈ S.val <;> simp
      rw [hlay j, hsum_j]; exact hz.one_le_sum (order j)
    · split_ifs; exacts [hw_nonneg p, le_rfl]
    · exact (Finset.sum_le_sum fun p _ ↦ by
        split_ifs; exacts [le_rfl, hw_nonneg p]).trans (hsum_w ▸ htot)

/-- Every exact stable set decision diagram admits a feasible integral coloring flow. -/
theorem IsExactStableSetDiagram.exists_isIntegralColoringFlow {G : SimpleGraph V} {n : ℕ}
    {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsExactStableSetDiagram G order D) :
    ∃ y : D.Arc → ℤ, D.IsIntegralColoringFlow y := by
  classical
  obtain ⟨z, hz, hsum⟩ := exists_optimal_vcip G
  have hle : vcipOptVal G ≤ n := by
    rw [vcipOptVal_eq_chromaticNumber_toNat G, ← card_eq_of_finEquiv order]
    exact ENat.toNat_le_of_le_natCast G.chromaticNumber_le_card
  exact (exists_isIntegralColoringFlow_of_vcip hD hz (hsum ▸ Int.ofNat_le.mpr hle)).imp
    fun _ h ↦ h.1

/-- The optimal integral coloring flow value `D.integralFlowVal` on any exact stable set
decision diagram equals `vcipOptVal G`. -/
theorem IsExactStableSetDiagram.integralFlowVal_eq_vcipOptVal {G : SimpleGraph V} [DecidableEq V]
    {n : ℕ} {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsExactStableSetDiagram G order D) :
    D.integralFlowVal = vcipOptVal G := by
  by_cases hn : n = 0
  · subst hn; have : IsEmpty V := Function.isEmpty order.symm
    rw [integralFlowVal_zero D, vcipOptVal_of_isEmpty G]
  · obtain ⟨z_opt, hz_opt, hsum_opt⟩ := exists_optimal_vcip G
    have hle_n : vcipOptVal G ≤ n := by
      rw [vcipOptVal_eq_chromaticNumber_toNat G, ← card_eq_of_finEquiv order]
      exact ENat.toNat_le_of_le_natCast G.chromaticNumber_le_card
    obtain ⟨y₁, hy₁, hy₁_val⟩ :=
      exists_isIntegralColoringFlow_of_vcip hD hz_opt (hsum_opt ▸ Int.ofNat_le.mpr hle_n)
    have hub : D.integralFlowVal ≤ vcipOptVal G := by
      rw [D.integralFlowVal_def]; exact Nat.sInf_le ⟨y₁, hy₁, hy₁_val.trans hsum_opt⟩
    obtain ⟨y, hy, hy_val⟩ := IsIntegralColoringFlow.exists_optimal hD.exists_isIntegralColoringFlow
    obtain ⟨w, hw_eq, hw_sum⟩ := hy.isIntRTFlow.exists_path_decomposition
    have hlay := (pathFlow_int_props D (fun p ↦ (w p : ℤ)) (fun p ↦ Int.natCast_nonneg _)).2.1
    let z : Finset V → ℤ := fun S ↦ if hS : S ∈ G.indepSets then
      if 0 < w (hD.rtPathEquivIndepSet.symm ⟨S, hS⟩) then 1 else 0 else 0
    have hz_bin : ∀ S, z S = 0 ∨ z S = 1 := fun S ↦ by dsimp only [z]; split_ifs <;> simp
    have hz_nonneg : ∀ S, 0 ≤ z S := fun S ↦ by rcases hz_bin S with h | h <;> simp [h]
    have hz_feas : IsVCIPFeasible G z := by
      rw [isVCIPFeasible_def G]; refine ⟨fun v ↦ ?_, fun S _ ↦ hz_bin S⟩
      let j : Fin n := order.symm v; have hv_eq : order j = v := order.apply_symm_apply v
      have hcov := hy.layerOne_ge j
      rw [(funext hw_eq : y = fun a ↦ ∑ p : D.RTPath, if a ∈ p then (w p : ℤ) else 0),
        hlay j] at hcov
      have hex : ∃ p : D.RTPath, p.eval j = true ∧ 0 < w p := by
        by_contra hnot; push Not at hnot
        have h0 : (∑ p : D.RTPath, if p.eval j = true then (w p : ℤ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun p _ ↦ ?_
          split_ifs with hp; exacts [by simp [Nat.eq_zero_of_le_zero (hnot p hp)], rfl]
        omega
      obtain ⟨p, hp_eval, hp_pos⟩ := hex; let S₀ : G.indepSets := hD.rtPathEquivIndepSet p
      have hS₀_mem : S₀.val ∈ G.indepSets.filter (fun S ↦ v ∈ S) := by
        refine Finset.mem_filter.mpr ⟨S₀.property, ?_⟩
        rw [← hv_eq]; change order j ∈ (hD.rtPathEquivIndepSet p : Finset V)
        rw [hD.rtPathEquivIndepSet_apply, mem_bitVecToFinset_iff, order.symm_apply_apply]
        exact hp_eval
      have hzS₀ : z S₀.val = 1 := by
        dsimp only [z]
        rw [dite_eq_left S₀.property, Subtype.eta, Equiv.symm_apply_apply, ite_eq_left hp_pos]
      have hle1 := Finset.single_le_sum (fun S _ ↦ hz_nonneg S) hS₀_mem; omega
    have hz_sum_le : ∑ S ∈ G.indepSets, z S ≤ (D.integralFlowVal : ℤ) := by
      rw [← hy_val, ← hw_sum, ← Finset.sum_coe_sort G.indepSets,
        ← Equiv.sum_comp hD.rtPathEquivIndepSet.symm (fun p ↦ (w p : ℤ))]
      refine Finset.sum_le_sum fun S _ ↦ ?_; dsimp only [z]; rw [dite_eq_left S.property]
      split_ifs; exacts [Int.ofNat_le.mpr ‹_›, Int.natCast_nonneg _]
    have hz_sum_nn : 0 ≤ ∑ S ∈ G.indepSets, z S := Finset.sum_nonneg fun S _ ↦ hz_nonneg S
    let m : ℕ := (∑ S ∈ G.indepSets, z S).toNat
    have hm_eq : ∑ S ∈ G.indepSets, z S = (m : ℤ) := (Int.toNat_of_nonneg hz_sum_nn).symm
    have hlb : vcipOptVal G ≤ D.integralFlowVal := by
      have hmem : vcipOptVal G ≤ m := by
        rw [vcipOptVal_def G]; exact Nat.sInf_le ⟨z, hz_feas, hm_eq⟩
      exact hmem.trans (by exact_mod_cast (hm_eq ▸ hz_sum_le))
    exact le_antisymm hub hlb

/-- The optimal integral coloring flow value `D.integralFlowVal` equals `G.chromaticNumber.toNat`.
-/
theorem IsExactStableSetDiagram.integralFlowVal_eq_chromaticNumber_toNat {G : SimpleGraph V}
    {n : ℕ} {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsExactStableSetDiagram G order D) :
    D.integralFlowVal = G.chromaticNumber.toNat := by
  classical
  exact (hD.integralFlowVal_eq_vcipOptVal).trans (vcipOptVal_eq_chromaticNumber_toNat G)

/-- Casting `D.integralFlowVal` to `ℕ∞` recovers `G.chromaticNumber`. -/
theorem IsExactStableSetDiagram.natCast_integralFlowVal_eq_chromaticNumber {G : SimpleGraph V}
    {n : ℕ} {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsExactStableSetDiagram G order D) :
    (D.integralFlowVal : ℕ∞) = G.chromaticNumber := by
  classical
  exact (congrArg Nat.cast hD.integralFlowVal_eq_vcipOptVal).trans
    (natCast_vcipOptVal_eq_chromaticNumber G)

end IntegralColoringFlows

/-! ### 5. Fractional Coloring Flows vs `(VCLP)` -/

section FractionalColoringFlows

variable {V : Type*} [Fintype V]

/-- Maps a weight vector `z : Finset V → ℝ` to a flow on an exact stable set decision diagram. -/
noncomputable def IsExactStableSetDiagram.vclpToFlow {G : SimpleGraph V} {n : ℕ}
    {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsExactStableSetDiagram G order D)
    (z : Finset V → ℝ) : D.Arc → ℝ :=
  if n = 0 then 0 else D.pathFlow fun p ↦ z (hD.rtPathEquivIndepSet p).val

/-- For every depth `n : ℕ`, `hD.vclpToFlow z` agrees with `D.pathFlow` along
`hD.rtPathEquivIndepSet`. -/
theorem IsExactStableSetDiagram.vclpToFlow_eq_pathFlow {G : SimpleGraph V} {n : ℕ}
    {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsExactStableSetDiagram G order D)
    (z : Finset V → ℝ) :
    hD.vclpToFlow z = D.pathFlow fun p ↦ z (hD.rtPathEquivIndepSet p).val := by
  by_cases hn : n = 0
  · subst hn; ext a; exact absurd (D.layer_tail_lt a) (Nat.not_lt_zero _)
  · exact ite_eq_right hn

private lemma isFractionalColoringFlow_zero (D : DecisionDiagram 0) :
    D.IsFractionalColoringFlow 0 := by
  rw [D.isFractionalColoringFlow_def]
  exact ⟨fun j ↦ Fin.elim0 j, fun u hr _ ↦
    absurd (D.eq_root_of_layer_zero u (Fin.ext (by omega))) hr, fun _ ↦ ⟨le_rfl, by simp⟩⟩

private lemma fractionalFlowVal_zero (D : DecisionDiagram 0) : D.fractionalFlowVal = 0 := by
  rw [D.fractionalFlowVal_def]; have hval0 : D.flowValue 0 = 0 := by rw [D.flowValue_def]; simp
  refine le_antisymm (csInf_le ⟨0, fun w h ↦ ?_⟩ ?_)
    (le_csInf ⟨0, 0, isFractionalColoringFlow_zero D, hval0⟩ fun w h ↦ ?_)
  · rcases h with ⟨y, hy,
    rfl⟩; rw [D.flowValue_def]; exact Finset.sum_nonneg fun a _ ↦ (hy.bounds a).1
  · exact ⟨0, isFractionalColoringFlow_zero D, hval0⟩
  · rcases h with ⟨y, hy,
    rfl⟩; rw [D.flowValue_def]; exact Finset.sum_nonneg fun a _ ↦ (hy.bounds a).1

private lemma isFractionalColoringFlow_of_indepPaths {G : SimpleGraph V} {n : ℕ}
    (order : Fin n ≃ V) (D : DecisionDiagram n) (pathOf : G.indepSets → D.RTPath)
    (hpath : ∀ S : G.indepSets, (pathOf S).eval = finsetToBitVec order S.val)
    {z : Finset V → ℝ} (hz : IsVCLPFeasible G z) (htot : G.totalWeight z ≤ n) :
    let w : D.RTPath → ℝ := fun p ↦ ∑ S : G.indepSets, if pathOf S = p then z S.val else 0
    D.IsFractionalColoringFlow (D.pathFlow w) ∧ D.flowValue (D.pathFlow w) = G.totalWeight z := by
  classical
  intro w; by_cases hn : n = 0
  · subst hn
    have h0 : D.pathFlow w = 0 := by ext a; exact absurd (D.layer_tail_lt a) (Nat.not_lt_zero _)
    have htot0 : G.totalWeight z = 0 :=
      le_antisymm (by simpa using htot) hz.isFractionalColoring.totalWeight_nonneg
    rw [h0, htot0, D.flowValue_def]; exact ⟨isFractionalColoringFlow_zero D, by simp⟩
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hw_nonneg : ∀ p : D.RTPath, 0 ≤ w p := fun p ↦ Finset.sum_nonneg fun S _ ↦ by
      split_ifs; exacts [hz.nonneg S.property, le_rfl]
    have hsum_map : ∀ f : D.RTPath → ℝ,
        (∑ p : D.RTPath, w p * f p) = ∑ S : G.indepSets, z S.val * f (pathOf S) := by
      intro f; dsimp only [w]; simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_eq_single (pathOf S)]; exacts [by simp, fun p _ hne ↦ by simp [hne.symm],
        fun hnot ↦ absurd (Finset.mem_univ _) hnot]
    have hw_sum : ∑ p : D.RTPath, w p = G.totalWeight z := by
      have h := hsum_map (fun _ ↦ 1); simp_rw [mul_one] at h
      rwa [Finset.sum_coe_sort G.indepSets z, ← G.totalWeight_def] at h
    have hrt := D.isRTFlow_pathFlow hw_nonneg
    refine ⟨?_, (D.flowValue_pathFlow hn_pos w).trans hw_sum⟩; rw [D.isFractionalColoringFlow_def]
    refine ⟨fun j ↦ ?_, fun u hr ht ↦ sub_eq_zero.mpr (hrt.conservation hr ht), fun a ↦ ?_⟩
    · rw [D.sum_layerOneArcs_pathFlow w j]
      have hite : ∀ p : D.RTPath, (if p.eval j = true then w p else 0) =
          w p * (if p.eval j = true then 1 else 0) := fun p ↦ by split_ifs <;> simp
      simp_rw [hite, hsum_map]
      have hvw : (∑ S : G.indepSets, z S.val * if (pathOf S).eval j = true then 1 else 0) =
          G.vertexWeight z (order j) := by
        rw [vertexWeight_eq_sum_indepSets_filter G, Finset.sum_filter,
          ← Finset.sum_coe_sort G.indepSets (fun S ↦ if order j ∈ S then z S else 0)]
        refine Finset.sum_congr rfl fun S _ ↦ ?_; rw [hpath S]
        by_cases _hmem : order j ∈ S.val <;> simp
      rw [hvw]; exact hz.one_le_vertexWeight (order j)
    · refine ⟨hrt.nonneg a, ?_⟩; rw [D.pathFlow_apply]
      exact (Finset.sum_le_sum fun p _ ↦ by
        split_ifs; exacts [le_rfl, hw_nonneg p]).trans (hw_sum ▸ htot)

/-- Any `(VCLP)`-feasible vector `z` with `G.totalWeight z ≤ n` maps under `hD.vclpToFlow` to a
feasible fractional coloring flow on `D` with flow value `G.totalWeight z`. -/
theorem IsExactStableSetDiagram.isFractionalColoringFlow_vclpToFlow {G : SimpleGraph V} {n : ℕ}
    {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsExactStableSetDiagram G order D)
    {z : Finset V → ℝ} (hz : IsVCLPFeasible G z) (htot : G.totalWeight z ≤ n) :
    D.IsFractionalColoringFlow (hD.vclpToFlow z) ∧
      D.flowValue (hD.vclpToFlow z) = G.totalWeight z := by
  classical
  have hgen := isFractionalColoringFlow_of_indepPaths order D hD.rtPathEquivIndepSet.symm
    (fun S ↦ hD.rtPathEquivIndepSet_symm_eval S) hz htot
  dsimp only at hgen
  have hflow : D.pathFlow (fun p ↦ ∑ S : G.indepSets,
      if hD.rtPathEquivIndepSet.symm S = p then z S.val else 0) = hD.vclpToFlow z := by
    rw [hD.vclpToFlow_eq_pathFlow z]; congr 1; ext p
    rw [Finset.sum_eq_single (hD.rtPathEquivIndepSet p)]; exacts
      [by rw [Equiv.symm_apply_apply, ite_eq_left rfl],
       fun S _ hne ↦ by simp [hD.rtPathEquivIndepSet.symm_apply_eq.not.mpr hne],
       fun hnot ↦ absurd (Finset.mem_univ _) hnot]
  rwa [hflow] at hgen

private lemma fractionalFlowVal_le_vclpOptVal {G : SimpleGraph V} {n : ℕ}
    {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsExactStableSetDiagram G order D) :
    D.fractionalFlowVal ≤ vclpOptVal G := by
  obtain ⟨z, hz, htot⟩ := exists_optimal_vclp G
  have hle_n : G.totalWeight z ≤ n := by
    rw [htot, vclpOptVal_eq_fractionalChromaticNumber G, ← card_eq_of_finEquiv order]
    exact G.fractionalChromaticNumber_le_card
  obtain ⟨hy, hval⟩ := hD.isFractionalColoringFlow_vclpToFlow hz hle_n
  rw [D.fractionalFlowVal_def]
  refine csInf_le ⟨0, fun w h ↦ ?_⟩ ⟨hD.vclpToFlow z, hy, hval.trans htot⟩
  rcases h with ⟨y', hy', rfl⟩; rw [D.flowValue_def]
  exact Finset.sum_nonneg fun a _ ↦ (hy'.bounds a).1

private lemma le_one_of_isFractionalColoring_totalWeight_le {G : SimpleGraph V}
    {z : Finset V → ℝ} (hz : G.IsFractionalColoring z)
    (htot : G.totalWeight z ≤ G.fractionalChromaticNumber)
    {S : Finset V} (hS : S ∈ G.indepSets) : z S ≤ 1 := by
  classical
  by_contra hlt; push Not at hlt; let z' : Finset V → ℝ := fun T ↦ min (z T) 1
  have hz'_nonneg : ∀ T ∈ G.indepSets, 0 ≤ z' T := fun T hT ↦ le_min (hz.nonneg hT) zero_le_one
  have hz'_vw : ∀ v : V, 1 ≤ G.vertexWeight z' v := by
    intro v; rw [vertexWeight_eq_sum_indepSets_filter G]
    by_cases hex : ∃ T ∈ G.indepSets.filter (fun T ↦ v ∈ T), 1 ≤ z T
    · obtain ⟨T₀, hT₀, h1⟩ := hex
      have hle := Finset.single_le_sum (fun T hT ↦ hz'_nonneg T (Finset.mem_filter.mp hT).1) hT₀
      have hmin1 : z' T₀ = 1 := min_eq_right h1; linarith
    · push Not at hex
      have hsum_eq : ∑ T ∈ G.indepSets.filter (fun T ↦ v ∈ T), z' T = G.vertexWeight z v := by
        rw [vertexWeight_eq_sum_indepSets_filter G]
        exact Finset.sum_congr rfl fun T hT ↦ min_eq_left (hex T hT).le
      rw [hsum_eq]; exact hz.one_le_vertexWeight v
  have htot_lt : G.totalWeight z' < G.totalWeight z := by
    rw [G.totalWeight_def, G.totalWeight_def]
    exact Finset.sum_lt_sum (fun T _ ↦ min_le_left (z T) 1) ⟨S, hS, min_lt_iff.mpr (Or.inr hlt)⟩
  have hchi_le := fractionalChromaticNumber_le_totalWeight ⟨hz'_nonneg, hz'_vw⟩; linarith

/-- Any optimal solution `y` of `(F')` on an exact stable set decision diagram induces an
optimal solution `z` of `(VCLP)` with `G.totalWeight z = D.flowValue y` (and `hD.vclpToFlow z = y`
when `0 < n`). -/
theorem IsExactStableSetDiagram.exists_vclp_of_optimal_fractionalColoringFlow
    {G : SimpleGraph V} {n : ℕ} {order : Fin n ≃ V} {D : DecisionDiagram n}
    (hD : IsExactStableSetDiagram G order D) {y : D.Arc → ℝ}
    (hy : D.IsFractionalColoringFlow y) (hy_opt : D.flowValue y = D.fractionalFlowVal) :
    ∃ z : Finset V → ℝ,
      IsVCLPFeasible G z ∧ G.totalWeight z = vclpOptVal G ∧
        G.totalWeight z = D.flowValue y ∧ (0 < n → hD.vclpToFlow z = y) := by
  classical
  by_cases hn : n = 0
  · subst hn; have : IsEmpty V := Function.isEmpty order.symm
    have hy_val0 : D.flowValue y = 0 := hy_opt.trans (fractionalFlowVal_zero D)
    refine ⟨0, (isVCLPFeasible_def G 0).mpr
      ⟨fun v ↦ IsEmpty.elim ‹IsEmpty V› v, fun S _ ↦ ⟨le_rfl, zero_le_one⟩⟩, ?_, ?_,
      fun h0 ↦ absurd h0 (lt_irrefl 0)⟩
    · rw [vclpOptVal_of_isEmpty G, G.totalWeight_def]; simp
    · rw [hy_val0, G.totalWeight_def]; simp
  · obtain ⟨w, hw_nonneg, hw_eq, hw_sum⟩ := hy.isRTFlow.exists_path_decomposition
    let z : Finset V → ℝ := fun S ↦
      if hS : S ∈ G.indepSets then w (hD.rtPathEquivIndepSet.symm ⟨S, hS⟩) else 0
    have hz_nonneg : ∀ S ∈ G.indepSets, 0 ≤ z S := fun S hS ↦ by
      dsimp only [z]; rw [dite_eq_left hS]; exact hw_nonneg _
    have hz_tot_eq : G.totalWeight z = D.flowValue y := by
      rw [G.totalWeight_def, ← hw_sum, ← Finset.sum_coe_sort G.indepSets]
      exact (Finset.sum_congr rfl fun S _ ↦ by
        dsimp only [z]; rw [dite_eq_left S.property, Subtype.eta]).trans
        (Equiv.sum_comp hD.rtPathEquivIndepSet.symm w)
    have hz_vw : ∀ v : V, 1 ≤ G.vertexWeight z v := by
      intro v; let j : Fin n := order.symm v; have hv_eq : order j = v := order.apply_symm_apply v
      have hcov := hy.layerOne_ge j
      rw [(funext hw_eq : y = D.pathFlow w), D.sum_layerOneArcs_pathFlow w j,
        ← Equiv.sum_comp hD.rtPathEquivIndepSet.symm
          (fun p : D.RTPath ↦ if p.eval j = true then w p else 0)] at hcov
      refine hcov.trans_eq ?_
      rw [vertexWeight_eq_sum_indepSets_filter G, Finset.sum_filter,
        ← Finset.sum_coe_sort G.indepSets (fun S ↦ if v ∈ S then z S else 0)]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      dsimp only [z]; rw [dite_eq_left S.property, Subtype.eta, hD.rtPathEquivIndepSet_symm_eval,
        finsetToBitVec_apply, hv_eq]; simp
    have hz_fc : G.IsFractionalColoring z := ⟨hz_nonneg, hz_vw⟩
    have hz_tot_le_chi : G.totalWeight z ≤ G.fractionalChromaticNumber := by
      rw [hz_tot_eq, hy_opt, ← vclpOptVal_eq_fractionalChromaticNumber G]
      exact fractionalFlowVal_le_vclpOptVal hD
    have hz_feas : IsVCLPFeasible G z := (isVCLPFeasible_def G z).mpr
      ⟨hz_vw, fun S hS ↦ ⟨hz_nonneg S hS,
        le_one_of_isFractionalColoring_totalWeight_le hz_fc hz_tot_le_chi hS⟩⟩
    have hz_opt : G.totalWeight z = vclpOptVal G :=
      le_antisymm (hz_tot_le_chi.trans_eq (vclpOptVal_eq_fractionalChromaticNumber G).symm)
        (vclpOptVal_eq_fractionalChromaticNumber G ▸ fractionalChromaticNumber_le_totalWeight hz_fc)
    refine ⟨z, hz_feas, hz_opt, hz_tot_eq, fun _ ↦ ?_⟩
    rw [hD.vclpToFlow_eq_pathFlow z]; ext a; rw [hw_eq a, D.pathFlow_apply, D.pathFlow_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs
    · dsimp only [z]
      rw [dite_eq_left (hD.rtPathEquivIndepSet p).property, Subtype.eta, Equiv.symm_apply_apply]
    · rfl

/-- The optimal fractional coloring flow value `D.fractionalFlowVal` equals `vclpOptVal G`. -/
theorem IsExactStableSetDiagram.fractionalFlowVal_eq_vclpOptVal {G : SimpleGraph V} {n : ℕ}
    {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsExactStableSetDiagram G order D) :
    D.fractionalFlowVal = vclpOptVal G := by
  obtain ⟨z, hz, htot⟩ := exists_optimal_vclp G
  have hle_n : G.totalWeight z ≤ n := by
    rw [htot, vclpOptVal_eq_fractionalChromaticNumber G, ← card_eq_of_finEquiv order]
    exact G.fractionalChromaticNumber_le_card
  obtain ⟨hy₀, _⟩ := hD.isFractionalColoringFlow_vclpToFlow hz hle_n
  obtain ⟨y, hy, hy_opt⟩ := IsFractionalColoringFlow.exists_optimal ⟨hD.vclpToFlow z, hy₀⟩
  obtain ⟨_, _, htot_opt, htot_y, _⟩ := hD.exists_vclp_of_optimal_fractionalColoringFlow hy hy_opt
  exact hy_opt.symm.trans (htot_y.symm.trans htot_opt)

/-- The optimal fractional coloring flow value `D.fractionalFlowVal` equals
`G.fractionalChromaticNumber`. -/
theorem IsExactStableSetDiagram.fractionalFlowVal_eq_fractionalChromaticNumber {G : SimpleGraph V}
    {n : ℕ} {order : Fin n ≃ V} {D : DecisionDiagram n}
    (hD : IsExactStableSetDiagram G order D) :
    D.fractionalFlowVal = G.fractionalChromaticNumber :=
  hD.fractionalFlowVal_eq_vclpOptVal.trans (vclpOptVal_eq_fractionalChromaticNumber G)

end FractionalColoringFlows

/-! ### 6. Quadratic Support Bound for Optimal Fractional Flows -/

section SupportBound

variable {V : Type*} [Fintype V]

/-- Every exact stable set decision diagram of depth `n` admits an optimal fractional coloring flow
supported on at most `n ^ 2` arcs. -/
theorem IsExactStableSetDiagram.exists_optimal_fractionalColoringFlow_card_support_le
    {G : SimpleGraph V} {n : ℕ} {order : Fin n ≃ V} {D : DecisionDiagram n}
    (hD : IsExactStableSetDiagram G order D) :
    ∃ y : D.Arc → ℝ,
      D.IsFractionalColoringFlow y ∧ D.flowValue y = D.fractionalFlowVal ∧
        (Finset.univ.filter fun a : D.Arc ↦ 0 < y a).card ≤ n ^ 2 := by
  classical
  obtain ⟨z, hz_feas, hz_opt, hz_supp⟩ := exists_sparse_optimal_vclp G
  have hcard : Fintype.card V = n := card_eq_of_finEquiv order
  have hle_n : G.totalWeight z ≤ n := by
    rw [hz_opt, vclpOptVal_eq_fractionalChromaticNumber G, ← hcard]
    exact G.fractionalChromaticNumber_le_card
  obtain ⟨hy, hval⟩ := hD.isFractionalColoringFlow_vclpToFlow hz_feas hle_n
  refine ⟨hD.vclpToFlow z, hy,
    hval.trans (hz_opt.trans hD.fractionalFlowVal_eq_vclpOptVal.symm), ?_⟩
  let w : D.RTPath → ℝ := fun p ↦ z (hD.rtPathEquivIndepSet p).val
  have hw_nonneg : ∀ p : D.RTPath, 0 ≤ w p :=
    fun p ↦ hz_feas.nonneg (hD.rtPathEquivIndepSet p).property
  rw [hD.vclpToFlow_eq_pathFlow z]
  have hpath_le : (Finset.univ.filter fun p : D.RTPath ↦ 0 < w p).card ≤ n := by
    have hcard_eq :
        (Finset.univ.filter fun p : D.RTPath ↦ 0 < w p).card =
          (G.indepSets.filter fun S ↦ 0 < z S).card := by
      refine Finset.card_bij (fun p _ ↦ (hD.rtPathEquivIndepSet p).val)
        (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun S hS ↦ ?_)
      · rw [Finset.mem_filter] at hp ⊢; exact ⟨(hD.rtPathEquivIndepSet p).property, hp.2⟩
      · exact hD.rtPathEquivIndepSet.injective (Subtype.ext h)
      · rw [Finset.mem_filter] at hS
        refine ⟨hD.rtPathEquivIndepSet.symm ⟨S, hS.1⟩, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩, congrArg Subtype.val
          (Equiv.apply_symm_apply hD.rtPathEquivIndepSet ⟨S, hS.1⟩)⟩
        dsimp only [w]; rw [Equiv.apply_symm_apply]; exact hS.2
    exact hcard_eq ▸ hz_supp.trans_eq hcard
  calc
    (Finset.univ.filter fun a : D.Arc ↦ 0 < D.pathFlow w a).card
        ≤ (Finset.univ.filter fun p : D.RTPath ↦ 0 < w p).card * n :=
          D.card_support_pathFlow_le hw_nonneg
    _ ≤ n * n := Nat.mul_le_mul_right n hpath_le
    _ = n ^ 2 := (sq n).symm

end SupportBound

/-! ### 7. Relaxed Lower Bounds and Logarithmic Integrality Gap -/

section RelaxedAndLogGap

variable {V : Type*} [Fintype V]

/-- Every relaxed stable set decision diagram admits a feasible fractional coloring flow. -/
theorem IsRelaxedStableSetDiagram.exists_isFractionalColoringFlow {G : SimpleGraph V} {n : ℕ}
    {order : Fin n ≃ V} {D : DecisionDiagram n} (hD : IsRelaxedStableSetDiagram G order D) :
    ∃ y : D.Arc → ℝ, D.IsFractionalColoringFlow y := by
  classical
  have hpath : ∀ S : G.indepSets, ∃ p : D.RTPath, p.eval = finsetToBitVec order S.val :=
    fun S ↦ exists_rtPath_eval_eq_of_mem_solSet (hD.finsetToBitVec_mem_solSet S.property)
  have htot : G.totalWeight singletonWeight ≤ n := by
    rw [G.totalWeight_singletonWeight, card_eq_of_finEquiv order]
  exact ⟨_, (isFractionalColoringFlow_of_indepPaths order D
    (fun S ↦ Classical.choose (hpath S)) (fun S ↦ Classical.choose_spec (hpath S))
    (isVCLPFeasible_singletonWeight G) htot).1⟩

/-- The optimal fractional flow value on any relaxed stable set decision diagram is a lower bound
on `G.fractionalChromaticNumber`. -/
theorem IsRelaxedStableSetDiagram.fractionalFlowVal_le_fractionalChromaticNumber
    {G : SimpleGraph V} {n : ℕ} {order : Fin n ≃ V} {D : DecisionDiagram n}
    (hD : IsRelaxedStableSetDiagram G order D) :
    D.fractionalFlowVal ≤ G.fractionalChromaticNumber := by
  classical
  obtain ⟨z, hz, htot⟩ := exists_optimal_vclp G
  have hle_n : G.totalWeight z ≤ n := by
    rw [htot, vclpOptVal_eq_fractionalChromaticNumber G, ← card_eq_of_finEquiv order]
    exact G.fractionalChromaticNumber_le_card
  have hpath : ∀ S : G.indepSets, ∃ p : D.RTPath, p.eval = finsetToBitVec order S.val :=
    fun S ↦ exists_rtPath_eval_eq_of_mem_solSet (hD.finsetToBitVec_mem_solSet S.property)
  obtain ⟨hy, hval⟩ := isFractionalColoringFlow_of_indepPaths order D
    (fun S ↦ Classical.choose (hpath S)) (fun S ↦ Classical.choose_spec (hpath S)) hz hle_n
  rw [D.fractionalFlowVal_def]
  refine csInf_le ⟨0, fun w h ↦ ?_⟩
    ⟨_, hy, hval.trans (htot.trans (vclpOptVal_eq_fractionalChromaticNumber G))⟩
  rcases h with ⟨y', hy', rfl⟩; rw [D.flowValue_def]
  exact Finset.sum_nonneg fun a _ ↦ (hy'.bounds a).1

/-- Lovász's logarithmic integrality gap for decision-diagram flows:
`D.integralFlowVal ≤ (1 + log |V|) * D.fractionalFlowVal`. -/
theorem IsExactStableSetDiagram.integralFlowVal_le_one_add_log_mul_fractionalFlowVal
    {G : SimpleGraph V} [Nonempty V] {n : ℕ} {order : Fin n ≃ V} {D : DecisionDiagram n}
    (hD : IsExactStableSetDiagram G order D) :
    (D.integralFlowVal : ℝ) ≤ (1 + Real.log (Fintype.card V)) * D.fractionalFlowVal := by
  rw [hD.integralFlowVal_eq_chromaticNumber_toNat,
    hD.fractionalFlowVal_eq_fractionalChromaticNumber]
  exact chromaticNumber_toNat_le_one_add_log_mul_fractionalChromaticNumber G

/-- Asymptotic $\mathcal{O}(\log n)$ integrality gap for decision-diagram flows. -/
theorem IsExactStableSetDiagram.exists_integralFlowVal_le_log_mul_fractionalFlowVal :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type*} [Fintype V] {n : ℕ} (G : SimpleGraph V) (order : Fin n ≃ V)
        (D : DecisionDiagram n), IsExactStableSetDiagram G order D →
        2 ≤ Fintype.card V →
        (D.integralFlowVal : ℝ) ≤ C * Real.log (Fintype.card V) * D.fractionalFlowVal := by
  obtain ⟨C, hC_pos, hC⟩ := exists_chromaticNumber_le_log_mul_fractionalChromaticNumber
  refine ⟨C, hC_pos, fun G order D hD hcard ↦ ?_⟩
  rw [hD.integralFlowVal_eq_chromaticNumber_toNat,
    hD.fractionalFlowVal_eq_fractionalChromaticNumber]
  exact hC G hcard

end RelaxedAndLogGap

/-! ### 8. Nontrivial Witnesses on `cycleGraph 5` -/

section Witnesses

/-- Nontrivial witness: the canonical top-down diagram of `cycleGraph 5` is exact. -/
theorem exactDecisionDiagram_cycleGraph_five_isExact :
    IsExactStableSetDiagram (cycleGraph 5) (Equiv.refl (Fin 5))
      (exactDecisionDiagram (cycleGraph 5) (Equiv.refl (Fin 5))) :=
  isExactStableSetDiagram_exactDecisionDiagram (cycleGraph 5) (Equiv.refl (Fin 5))

/-- Nontrivial witness: the canonical top-down diagram of `cycleGraph 5` is reduced. -/
theorem exactDecisionDiagram_cycleGraph_five_isReduced :
    (exactDecisionDiagram (cycleGraph 5) (Equiv.refl (Fin 5))).IsReduced :=
  isReduced_exactDecisionDiagram (cycleGraph 5) (Equiv.refl (Fin 5))

/-- Nontrivial witness: the optimal integral coloring flow value on `cycleGraph 5` equals `3`. -/
theorem exactDecisionDiagram_cycleGraph_five_integralFlowVal :
    (exactDecisionDiagram (cycleGraph 5) (Equiv.refl (Fin 5))).integralFlowVal = 3 :=
  (exactDecisionDiagram_cycleGraph_five_isExact.integralFlowVal_eq_vcipOptVal).trans
    vcipOptVal_cycleGraph_five

/-- Nontrivial witness: the optimal fractional coloring flow value on `cycleGraph 5` equals `5 / 2`.
-/
theorem exactDecisionDiagram_cycleGraph_five_fractionalFlowVal :
    (exactDecisionDiagram (cycleGraph 5) (Equiv.refl (Fin 5))).fractionalFlowVal = 5 / 2 :=
  (exactDecisionDiagram_cycleGraph_five_isExact.fractionalFlowVal_eq_vclpOptVal).trans
    vclpOptVal_cycleGraph_five

/-- Strict integrality gap witness on `cycleGraph 5`: `5 / 2 < 3`. -/
theorem exactDecisionDiagram_cycleGraph_five_fractionalFlowVal_lt_integralFlowVal :
    (exactDecisionDiagram (cycleGraph 5) (Equiv.refl (Fin 5))).fractionalFlowVal <
      ((exactDecisionDiagram (cycleGraph 5) (Equiv.refl (Fin 5))).integralFlowVal : ℝ) := by
  rw [exactDecisionDiagram_cycleGraph_five_fractionalFlowVal,
    exactDecisionDiagram_cycleGraph_five_integralFlowVal]
  norm_num

/-- Negative witness on `cycleGraph 5`: the canonical top-down diagram is not exact for
`Set.univ`, since `{0, 1}` is an edge of `cycleGraph 5`. -/
theorem exactDecisionDiagram_cycleGraph_five_not_isExactFor_univ :
    ¬ (exactDecisionDiagram (cycleGraph 5) (Equiv.refl (Fin 5))).IsExactFor Set.univ := by
  intro huniv
  let x : Fin 5 → Bool := fun j ↦ decide (j = 0 ∨ j = 1)
  have hx_sol : x ∈ (exactDecisionDiagram (cycleGraph 5) (Equiv.refl (Fin 5))).solSet := by
    rw [(exactDecisionDiagram (cycleGraph 5) (Equiv.refl (Fin 5))).isExactFor_def] at huniv
    rw [huniv]; trivial
  have hind := exactDecisionDiagram_cycleGraph_five_isExact.bitVecToFinset_mem_indepSets hx_sol
  rw [mem_indepSets_iff] at hind
  exact hind (by simp [x] : (0 : Fin 5) ∈ bitVecToFinset (Equiv.refl (Fin 5)) x)
    (by simp [x] : (1 : Fin 5) ∈ bitVecToFinset (Equiv.refl (Fin 5)) x)
    (by decide) (by decide : (cycleGraph 5).Adj 0 1)

end Witnesses

end PaperLib.SimpleGraph
