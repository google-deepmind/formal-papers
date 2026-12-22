module

public import PaperLib.Combinatorics.ExtremalGraphTheory.FamilyExtremal
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Even-Cycle Turán Bounds for Graphs of Large Even Girth

This module develops the extremal theory of finite simple graphs forbidding all short even cycles
`C_4, C_6, ..., C_{2ℓ}` (graphs of even girth strictly greater than `2ℓ`) under standard Lean
axioms:

1. **Family and even-cycle extremal numbers (`SimpleGraph.familyExtremalNumber`,
   `SimpleGraph.evenCycleExtremalNumber`)**: universe-polymorphic Turán number `ex(n; F)` of an
   indexed family of forbidden graphs `F = (F_i)_{i ∈ ι}`, factored onto the canonical
   `SimpleGraph.exFamily` (`PaperLib.Combinatorics.ExtremalGraphTheory.FamilyExtremal`) and
   specialized to `evenCycleExtremalNumber n ℓ = ex(n; {C_4, C_6, ..., C_{2ℓ}})`, with full
   supremum characterizations, monotonicity, and reduction to
   `SimpleGraph.extremalNumber n (cycleGraph 4)` at `ℓ = 2`.
2. **Lam–Verstraëte even-cycle Turán theorem (`SimpleGraph.card_edgeFinset_le_of_free_evenCycles`,
   `SimpleGraph.extremalNumber_free_evenCycles_le`)**: for `ℓ ≥ 3` (and more generally `ℓ ≥ 2`),
   every finite `{C_4, C_6, ..., C_{2ℓ}}`-free simple graph `G` satisfies
   `|E(G)| ≤ (1 / 2) * |V(G)| ^ (1 + 1 / ℓ) + 2 ^ (ℓ ^ 2) * |V(G)|` (Lam–Verstraëte 2005). The
   proof combines strong induction on `|V(G)|` (yielding minimum degree `δ(G) > (1 / 2) n ^ (1 / ℓ)
   + 2`), unique-parent and matching-layer BFS expansion (bounding maximum degree by
   `Δ(G) ≤ 2 ^ (ℓ - 1) n ^ (1 / ℓ)`), a recurrence bounding non-geodesic `ℓ`-walks by
   `2 (ℓ - 1) n Δ(G) ^ (ℓ - 1)`, and the Blakley–Roy lower bound `n (2 |E(G)| / n) ^ ℓ ≤ W_ℓ(G)`.
3. **Intended-domain witnesses (`SimpleGraph.free_evenCycles_cycleGraph_five`,
   `SimpleGraph.free_cycleGraph_four_and_not_free_evenCycles_cycleGraph_six`)**: the non-bipartite
   pentagon `C_5` is free of all even cycles `C_{2k}` (`k ≥ 2`), whereas `C_6` is `C_4`-free yet
   not `{C_4, C_6}`-free.

## Main declarations

- `SimpleGraph.familyExtremalNumber`, `SimpleGraph.familyExtremalNumber_eq_exFamily`,
  `SimpleGraph.familyExtremalNumber_def`, `SimpleGraph.familyExtremalNumber_of_fintypeCard_eq`,
  `SimpleGraph.card_edgeFinset_le_familyExtremalNumber`,
  `SimpleGraph.familyExtremalNumber_le_iff`, `SimpleGraph.familyExtremalNumber_le_iff_of_nonneg`,
  `SimpleGraph.familyExtremalNumber_le_extremalNumber`, `SimpleGraph.familyExtremalNumber_punit`.
- `SimpleGraph.evenCycleExtremalNumber`, `SimpleGraph.evenCycleExtremalNumber_def`,
  `SimpleGraph.evenCycleExtremalNumber_eq_familyExtremalNumber`,
  `SimpleGraph.evenCycleExtremalNumber_of_fintypeCard_eq`,
  `SimpleGraph.card_edgeFinset_le_evenCycleExtremalNumber`,
  `SimpleGraph.evenCycleExtremalNumber_le_iff`,
  `SimpleGraph.evenCycleExtremalNumber_le_iff_of_nonneg`,
  `SimpleGraph.evenCycleExtremalNumber_two`, `SimpleGraph.evenCycleExtremalNumber_anti`.
- `SimpleGraph.card_edgeFinset_le_of_free_evenCycles_of_two_le`,
  `SimpleGraph.card_edgeFinset_le_of_free_evenCycles`,
  `SimpleGraph.extremalNumber_free_evenCycles_le_of_two_le`,
  `SimpleGraph.extremalNumber_free_evenCycles_le`,
  `SimpleGraph.familyExtremalNumber_free_evenCycles_le`,
  `SimpleGraph.isBigO_evenCycleExtremalNumber`.
- `SimpleGraph.free_evenCycles_cycleGraph_five`,
  `SimpleGraph.free_cycleGraph_four_and_not_free_evenCycles_cycleGraph_six`.

## References

* Jun Gao, Xizhi Liu, Jie Ma, Oleg Pikhurko, *Phase Transition of Degenerate Turán Problems in
  \({p}\)-Norms*, arXiv:2411.15579 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset Filter Asymptotics
open scoped Matrix

namespace SimpleGraph

/-! ### 1. Family and even-cycle extremal numbers -/

section ExtremalNumbers

private lemma card_edgeFinset_congr {V : Type*} {G : SimpleGraph V}
    (inst₁ inst₂ : Fintype G.edgeSet) :
    @Finset.card _ (@edgeFinset V G inst₁) = @Finset.card _ (@edgeFinset V G inst₂) := by
  rw [Subsingleton.elim inst₁ inst₂]

/-- The **family extremal number** `ex(n; F)` of a natural number `n` and an indexed family
`F : ∀ i, SimpleGraph (W i)` of forbidden simple graphs, factored onto `SimpleGraph.exFamily`
applied to the finite canonical realizations of `F`. -/
noncomputable def familyExtremalNumber (n : ℕ) {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) : ℕ :=
  exFamily n { P : Σ m : ℕ, SimpleGraph (Fin m) | ∃ i, Nonempty (P.2 ≃g F i) }

/-- `SimpleGraph.familyExtremalNumber` coincides with the canonical `SimpleGraph.exFamily` on
the finite canonical realizations of `F`. -/
theorem familyExtremalNumber_eq_exFamily (n : ℕ) {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) :
    familyExtremalNumber n F =
      exFamily n { P : Σ m : ℕ, SimpleGraph (Fin m) | ∃ i, Nonempty (P.2 ≃g F i) } := by
  rfl

theorem familyExtremalNumber_def (n : ℕ) {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) :
    familyExtremalNumber n F =
      sSup {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        (∀ i, (F i).Free G) ∧ G.edgeFinset.card = m} := by
  rw [familyExtremalNumber_eq_exFamily,
    exFamily_eq_sSup_card_of_fintypeCard_eq (Fintype.card_fin n)]
  congr 1; ext m
  simp only [Set.mem_ofPred_eq, familyFree_setOf_exists_iso_iff]

/-- Characterization of `familyExtremalNumber` on any finite vertex type `V` of cardinality `n`. -/
theorem familyExtremalNumber_of_fintypeCard_eq {V : Type*} [Fintype V] {n : ℕ}
    (hc : Fintype.card V = n) {ι : Type*} {W : ι → Type*} (F : ∀ i, SimpleGraph (W i)) :
    familyExtremalNumber n F =
      sSup {m : ℕ | ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        (∀ i, (F i).Free G) ∧ G.edgeFinset.card = m} := by
  rw [familyExtremalNumber_eq_exFamily, exFamily_eq_sSup_card_of_fintypeCard_eq hc]
  congr 1; ext m
  simp only [Set.mem_ofPred_eq, familyFree_setOf_exists_iso_iff]

/-- Every `F`-free simple graph `G` on `V` has at most `familyExtremalNumber (Fintype.card V) F`
edges. -/
theorem card_edgeFinset_le_familyExtremalNumber {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {ι : Type*} {W : ι → Type*}
    {F : ∀ i, SimpleGraph (W i)} (hG : ∀ i, (F i).Free G) :
    G.edgeFinset.card ≤ familyExtremalNumber (Fintype.card V) F := by
  classical
  rw [card_edgeFinset_congr _ G.fintypeEdgeSet, familyExtremalNumber_eq_exFamily]
  exact card_edgeFinset_le_exFamily_of_fintype ((familyFree_setOf_exists_iso_iff F G).mpr hG)

/-- `familyExtremalNumber (Fintype.card V) F ≤ m` iff every `F`-free graph on `V` has at most `m`
edges. -/
theorem familyExtremalNumber_le_iff {V : Type*} [Fintype V] {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) (m : ℕ) :
    familyExtremalNumber (Fintype.card V) F ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [DecidableRel G.Adj],
        (∀ i, (F i).Free G) → G.edgeFinset.card ≤ m := by
  rw [familyExtremalNumber_eq_exFamily, exFamily_le_iff_of_fintype]
  simp only [familyFree_setOf_exists_iso_iff]

/-- Floor-semiring bound criterion for `familyExtremalNumber`. -/
theorem familyExtremalNumber_le_iff_of_nonneg {V : Type*} [Fintype V] {R : Type*}
    [Semiring R] [LinearOrder R] [FloorSemiring R] {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) {m : R} (hm : 0 ≤ m) :
    (familyExtremalNumber (Fintype.card V) F : R) ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [DecidableRel G.Adj],
        (∀ i, (F i).Free G) → (G.edgeFinset.card : R) ≤ m := by
  simp_rw [← Nat.le_floor_iff hm]
  exact familyExtremalNumber_le_iff F ⌊m⌋₊

/-- `familyExtremalNumber n F` is bounded above by `extremalNumber n (F i)` for each member
`F i`. -/
theorem familyExtremalNumber_le_extremalNumber (n : ℕ) {ι : Type*} {W : ι → Type*}
    (F : ∀ i, SimpleGraph (W i)) (i : ι) :
    familyExtremalNumber n F ≤ extremalNumber n (F i) := by
  rw [← Fintype.card_fin n, familyExtremalNumber_le_iff]
  intro G _ hG
  exact card_edgeFinset_le_extremalNumber (hG i)

/-- A singleton family indexed by `PUnit` recovers `SimpleGraph.extremalNumber`. -/
@[simp]
theorem familyExtremalNumber_punit (n : ℕ) {W : Type*} (H : SimpleGraph W) :
    familyExtremalNumber n (fun _ : PUnit ↦ H) = extremalNumber n H := by
  apply le_antisymm
  · exact familyExtremalNumber_le_extremalNumber n _ PUnit.unit
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hG
    exact card_edgeFinset_le_familyExtremalNumber (F := fun _ : PUnit ↦ H) fun _ ↦ hG

/-- The **even-cycle extremal number** `ex(n; {C_4, C_6, ..., C_{2ℓ}})` is the maximum number of
edges in a simple graph on `Fin n` containing no even cycle of length `4, 6, ..., 2ℓ`, factored
onto `SimpleGraph.familyExtremalNumber` (and hence `SimpleGraph.exFamily`). -/
noncomputable def evenCycleExtremalNumber (n ℓ : ℕ) : ℕ :=
  familyExtremalNumber n (fun k : Set.Icc 2 ℓ ↦ cycleGraph (2 * (k : ℕ)))

/-- `evenCycleExtremalNumber n ℓ` agrees with `familyExtremalNumber` over `Set.Icc 2 ℓ`. -/
theorem evenCycleExtremalNumber_eq_familyExtremalNumber (n ℓ : ℕ) :
    evenCycleExtremalNumber n ℓ =
      familyExtremalNumber n (fun k : Set.Icc 2 ℓ ↦ cycleGraph (2 * (k : ℕ))) := by
  rfl

theorem evenCycleExtremalNumber_def (n ℓ : ℕ) :
    evenCycleExtremalNumber n ℓ =
      sSup {m : ℕ | ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        (∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G) ∧ G.edgeFinset.card = m} := by
  rw [evenCycleExtremalNumber_eq_familyExtremalNumber, familyExtremalNumber_def]
  congr 1; ext m
  simp [Subtype.forall, Set.mem_Icc, and_imp]

/-- Characterization of `evenCycleExtremalNumber` on any finite vertex type `V` of cardinality
`n`. -/
theorem evenCycleExtremalNumber_of_fintypeCard_eq {V : Type*} [Fintype V] {n : ℕ}
    (hc : Fintype.card V = n) (ℓ : ℕ) :
    evenCycleExtremalNumber n ℓ =
      sSup {m : ℕ | ∃ (G : SimpleGraph V) (_ : DecidableRel G.Adj),
        (∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G) ∧ G.edgeFinset.card = m} := by
  rw [evenCycleExtremalNumber_eq_familyExtremalNumber, familyExtremalNumber_of_fintypeCard_eq hc]
  congr 1; ext m
  simp [Subtype.forall, Set.mem_Icc, and_imp]

/-- Every `{C_4, ..., C_{2ℓ}}`-free graph `G` on `V` has at most
`evenCycleExtremalNumber (Fintype.card V) ℓ` edges. -/
theorem card_edgeFinset_le_evenCycleExtremalNumber {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {ℓ : ℕ}
    (hG : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G) :
    G.edgeFinset.card ≤ evenCycleExtremalNumber (Fintype.card V) ℓ := by
  rw [evenCycleExtremalNumber_eq_familyExtremalNumber]
  exact card_edgeFinset_le_familyExtremalNumber fun ⟨k, hk2, hkℓ⟩ ↦ hG k hk2 hkℓ

/-- `evenCycleExtremalNumber (Fintype.card V) ℓ ≤ m` iff every `{C_4, ..., C_{2ℓ}}`-free graph on
`V` has at most `m` edges. -/
theorem evenCycleExtremalNumber_le_iff {V : Type*} [Fintype V] (ℓ m : ℕ) :
    evenCycleExtremalNumber (Fintype.card V) ℓ ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [DecidableRel G.Adj],
        (∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G) → G.edgeFinset.card ≤ m := by
  rw [evenCycleExtremalNumber_eq_familyExtremalNumber, familyExtremalNumber_le_iff]
  refine ⟨fun h G _ hG ↦ h fun ⟨k, hk2, hkℓ⟩ ↦ hG k hk2 hkℓ,
    fun h G _ hG ↦ h fun k hk2 hkℓ ↦ hG ⟨k, hk2, hkℓ⟩⟩

/-- Floor-semiring bound criterion for `evenCycleExtremalNumber`. -/
theorem evenCycleExtremalNumber_le_iff_of_nonneg {V : Type*} [Fintype V] {R : Type*}
    [Semiring R] [LinearOrder R] [FloorSemiring R] (ℓ : ℕ) {m : R} (hm : 0 ≤ m) :
    (evenCycleExtremalNumber (Fintype.card V) ℓ : R) ≤ m ↔
      ∀ ⦃G : SimpleGraph V⦄ [DecidableRel G.Adj],
        (∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G) →
          (G.edgeFinset.card : R) ≤ m := by
  simp_rw [← Nat.le_floor_iff hm]
  exact evenCycleExtremalNumber_le_iff ℓ ⌊m⌋₊

/-- At `ℓ = 2`, `evenCycleExtremalNumber n 2` equals `extremalNumber n (cycleGraph 4)`. -/
@[simp]
theorem evenCycleExtremalNumber_two (n : ℕ) :
    evenCycleExtremalNumber n 2 = extremalNumber n (cycleGraph 4) := by
  apply le_antisymm
  · rw [← Fintype.card_fin n, evenCycleExtremalNumber_le_iff]
    intro G _ hG
    exact card_edgeFinset_le_extremalNumber (hG 2 le_rfl le_rfl)
  · rw [← Fintype.card_fin n, extremalNumber_le_iff]
    intro G _ hG
    refine card_edgeFinset_le_evenCycleExtremalNumber fun k hk2 hk2' ↦ ?_
    obtain rfl : k = 2 := le_antisymm hk2' hk2
    exact hG

/-- `evenCycleExtremalNumber n` is antitone in the cycle-length cutoff `ℓ`. -/
theorem evenCycleExtremalNumber_anti (n : ℕ) {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) :
    evenCycleExtremalNumber n ℓ₂ ≤ evenCycleExtremalNumber n ℓ₁ := by
  rw [← Fintype.card_fin n, evenCycleExtremalNumber_le_iff]
  intro G _ hG
  exact card_edgeFinset_le_evenCycleExtremalNumber fun k hk2 hkℓ₁ ↦ hG k hk2 (hkℓ₁.trans hℓ)

end ExtremalNumbers

/-! ### 2. Blakley–Roy lower bound on `ℓ`-walks (standard Lean axioms) -/

section WalkLowerBound

private lemma young_poly_nonneg {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) :
    ∀ k : ℕ, 1 ≤ k → (k : ℝ) * a ^ (k - 1) * u ≤ u ^ k + ((k : ℝ) - 1) * a ^ k
  | 1, _ => by simp
  | k + 1, _ => by
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · simp
    · have ih := young_poly_nonneg ha hu k hk
      have hprod : 0 ≤ (u ^ k - a ^ k) * (u - a) := by
        rcases le_total a u with hau | hua
        · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha hau k)) (sub_nonneg.mpr hau)
        · exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (pow_le_pow_left₀ hu hua k)) (sub_nonpos.mpr hua)
      have ha_ih : (k : ℝ) * a ^ k * u ≤ a * u ^ k + ((k : ℝ) - 1) * a ^ (k + 1) := by
        have hmul := mul_le_mul_of_nonneg_left ih ha
        have hk1 : a * a ^ (k - 1) = a ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
        calc (k : ℝ) * a ^ k * u = a * ((k : ℝ) * a ^ (k - 1) * u) := by rw [← hk1]; ring
          _ ≤ a * (u ^ k + ((k : ℝ) - 1) * a ^ k) := hmul
          _ = a * u ^ k + ((k : ℝ) - 1) * a ^ (k + 1) := by rw [pow_succ]; ring
      have hexp : (u ^ k - a ^ k) * (u - a) =
          u ^ (k + 1) + a ^ (k + 1) - (u ^ k * a + a ^ k * u) := by
        simp only [pow_succ]; ring
      push_cast
      linarith

private lemma adjMatrix_pow_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (u v : V) :
    0 ≤ ((G.adjMatrix ℝ) ^ k) u v := by
  induction k generalizing u v with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun w _ ↦
      mul_nonneg (ih u w) (by simp only [adjMatrix_apply]; split_ifs <;> norm_num)

private lemma induce_adjMatrix_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Set V) [DecidablePred (· ∈ U)]
    (k : ℕ) (u v : U) :
    (((G.induce U).adjMatrix ℝ) ^ k) u v ≤ ((G.adjMatrix ℝ) ^ k) u.val v.val := by
  induction k generalizing u v with
  | zero =>
    by_cases h : u = v
    · subst h; simp
    · have h1 : u.val ≠ v.val := fun heq ↦ h (Subtype.ext heq)
      simp [h, h1]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    let emb : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    calc ∑ w : U, (((G.induce U).adjMatrix ℝ) ^ k) u w * (G.induce U).adjMatrix ℝ w v
        ≤ ∑ w : U, ((G.adjMatrix ℝ) ^ k) u.val w.val * G.adjMatrix ℝ w.val v.val := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          have hadj_eq : (G.induce U).adjMatrix ℝ w v = G.adjMatrix ℝ w.val v.val := by
            simp [adjMatrix_apply]
          rw [hadj_eq]
          exact mul_le_mul_of_nonneg_right (ih u w)
            (by simp only [adjMatrix_apply]; split_ifs <;> norm_num)
      _ = ∑ w ∈ Finset.univ.map emb, ((G.adjMatrix ℝ) ^ k) u.val w * G.adjMatrix ℝ w v.val := by
          rw [Finset.sum_map]; rfl
      _ ≤ ∑ w : V, ((G.adjMatrix ℝ) ^ k) u.val w * G.adjMatrix ℝ w v.val :=
          Finset.sum_le_univ_sum_of_nonneg fun w ↦
            mul_nonneg (adjMatrix_pow_nonneg G k u.val w)
              (by simp only [adjMatrix_apply]; split_ifs <;> norm_num)

private lemma hasDerivAt_quadForm {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} (hM : M.IsSymm) (x w : V → ℝ) :
    HasDerivAt (fun t : ℝ ↦ (x + t • w) ⬝ᵥ (M *ᵥ (x + t • w)))
      (2 * ((M *ᵥ x) ⬝ᵥ w)) 0 := by
  have hexp : (fun t : ℝ ↦ (x + t • w) ⬝ᵥ (M *ᵥ (x + t • w))) =
      fun t : ℝ ↦ x ⬝ᵥ (M *ᵥ x) + t * (2 * ((M *ᵥ x) ⬝ᵥ w)) +
        t ^ 2 * (w ⬝ᵥ (M *ᵥ w)) := by
    ext t
    have hsym : x ⬝ᵥ (M *ᵥ w) = (M *ᵥ x) ⬝ᵥ w := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM.eq, dotProduct_comm]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym, dotProduct_comm w (M *ᵥ x)]
    ring
  rw [hexp]
  have h1 : HasDerivAt (fun t : ℝ ↦ x ⬝ᵥ (M *ᵥ x)) 0 0 := hasDerivAt_const 0 _
  have h2 : HasDerivAt (fun t : ℝ ↦ t * (2 * ((M *ᵥ x) ⬝ᵥ w))) (1 * (2 * ((M *ᵥ x) ⬝ᵥ w))) 0 :=
    (hasDerivAt_id 0).mul_const _
  have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (w ⬝ᵥ (M *ᵥ w)))
      ((2 * (0 : ℝ) ^ (2 - 1) * 1) * (w ⬝ᵥ (M *ᵥ w))) 0 :=
    ((hasDerivAt_id 0).pow 2).mul_const _
  convert (h1.add h2).add h3 using 1; ring

private lemma spectralProj_mulVec_adjMatrix_pow {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (θ : ℝ) (k : ℕ) (x : V → ℝ) :
    G.spectralProj θ *ᵥ ((G.adjMatrix ℝ ^ k) *ᵥ x) = θ ^ k • (G.spectralProj θ *ᵥ x) := by
  have hcomm : G.spectralProj θ * (G.adjMatrix ℝ ^ k) = θ ^ k • G.spectralProj θ := by
    have ht := congrArg Matrix.transpose (G.adjMatrix_pow_mul_spectralProj θ k)
    rw [Matrix.transpose_mul, G.spectralProj_transpose, Matrix.transpose_pow,
      (G.isSymm_adjMatrix (α := ℝ)).eq, Matrix.transpose_smul, G.spectralProj_transpose] at ht
    exact ht
  rw [Matrix.mulVec_mulVec, hcomm, Matrix.smul_mulVec]

private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma sum_compl_singleton {V : Type*} [Fintype V] [DecidableEq V] (v₀ : V)
    (f : V → ℝ) (hf₀ : f v₀ = 0) :
    (∑ u : ({v₀}ᶜ : Set V), f u.val) = ∑ v : V, f v := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v₀), hf₀, add_zero]
  exact Finset.sum_bij (fun (u : ({v₀}ᶜ : Set V)) _ ↦ u.val)
    (fun u _ ↦ Finset.mem_erase.mpr ⟨u.property, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma card_singleton_set {V : Type*} (v₀ : V) [Fintype ({v₀} : Set V)] :
    Fintype.card ({v₀} : Set V) = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨⟨v₀, rfl⟩, fun ⟨_, hx⟩ ↦ Subtype.ext hx⟩

private lemma blakley_roy_quadForm.{u} {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 1 ≤ k)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) (hnorm : x ⬝ᵥ x = 1) :
    (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x)) ^ k ≤ x ⬝ᵥ ((G.adjMatrix ℝ ^ k) *ᵥ x) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  suffices hmain : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W],
      Fintype.card W = n → ∀ (H : SimpleGraph W) [DecidableRel H.Adj]
      {y : W → ℝ}, (∀ v, 0 ≤ y v) → y ⬝ᵥ y = 1 →
      (y ⬝ᵥ (H.adjMatrix ℝ *ᵥ y)) ^ k ≤ y ⬝ᵥ ((H.adjMatrix ℝ ^ k) *ᵥ y) from
    hmain (Fintype.card V) rfl G hx hnorm
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro V _ _ hcard G _ x₀ hx₀ hnorm₀
    have hVne : Nonempty V := by
      by_contra hempty; rw [not_nonempty_iff] at hempty; simp [dotProduct] at hnorm₀
    let A : Matrix V V ℝ := G.adjMatrix ℝ
    let Spos : Set (V → ℝ) := (Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1) ∩ {y | y ⬝ᵥ y = 1}
    have hmemS : ∀ {y : V → ℝ}, (∀ v, 0 ≤ y v) → y ⬝ᵥ y = 1 → y ∈ Spos := fun {y} hy hyn ↦
      ⟨fun v _ ↦ ⟨hy v, by
        have hsq : y v * y v ≤ 1 := by
          rw [← hyn, dotProduct]
          exact Finset.single_le_sum (fun u _ ↦ mul_self_nonneg (y u)) (Finset.mem_univ v)
        nlinarith [hy v]⟩, hyn⟩
    have hScomp : IsCompact Spos :=
      (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right <|
        isClosed_eq
          (continuous_finset_sum_real _ fun v _ ↦ (continuous_apply v).mul (continuous_apply v))
          continuous_const
    let D : (V → ℝ) → ℝ := fun y ↦ (y ⬝ᵥ (A *ᵥ y)) ^ k - y ⬝ᵥ ((A ^ k) *ᵥ y)
    have hDcont : Continuous D := by
      have hquad : ∀ M : Matrix V V ℝ, Continuous (fun y : V → ℝ ↦ y ⬝ᵥ (M *ᵥ y)) := fun M ↦ by
        simp only [dotProduct, Matrix.mulVec]
        exact continuous_finset_sum_real _ fun u _ ↦
          (continuous_apply u).mul <| continuous_finset_sum_real _ fun v _ ↦
            continuous_const.mul (continuous_apply v)
      exact ((hquad A).pow k).sub (hquad (A ^ k))
    obtain ⟨xs, hxsS, hxsMax⟩ :=
      hScomp.exists_isMaxOn ⟨x₀, hmemS hx₀ hnorm₀⟩ hDcont.continuousOn
    suffices hDle : D xs ≤ 0 by
      have hx₀le : D x₀ ≤ 0 := (hxsMax (hmemS hx₀ hnorm₀)).trans hDle
      dsimp only [D, A] at hx₀le; linarith
    by_contra hDpos; push Not at hDpos
    have hxs_nonneg : ∀ v, 0 ≤ xs v := fun v ↦ (hxsS.1 v trivial).1
    have hxs_norm : xs ⬝ᵥ xs = 1 := hxsS.2
    by_cases hzero : ∃ v₀ : V, xs v₀ = 0
    · obtain ⟨v₀, hv₀⟩ := hzero
      let U : Set V := ({v₀}ᶜ : Set V)
      let y : U → ℝ := fun u ↦ xs u.val
      have hy_nonneg : ∀ u : U, 0 ≤ y u := fun u ↦ hxs_nonneg u.val
      have hy_norm : y ⬝ᵥ y = 1 := by
        simp only [dotProduct, y]
        rw [sum_compl_singleton v₀ (fun v ↦ xs v * xs v) (by simp [hv₀])]; exact hxs_norm
      have hUcard : Fintype.card U < n := by
        have : 0 < n := hcard ▸ Fintype.card_pos
        rw [Fintype.card_compl_set, card_singleton_set, hcard]; omega
      have hih := ih (Fintype.card U) hUcard rfl (G.induce U) hy_nonneg hy_norm
      have h1eq : y ⬝ᵥ ((G.induce U).adjMatrix ℝ *ᵥ y) = xs ⬝ᵥ (A *ᵥ xs) := by
        simp only [dotProduct, Matrix.mulVec, y]
        have hinner : ∀ u : U, (∑ w : U, (G.induce U).adjMatrix ℝ u w * xs w.val) =
            ∑ w : V, A u.val w * xs w := fun u ↦ by
          have heq : (fun w : U ↦ (G.induce U).adjMatrix ℝ u w * xs w.val) =
              fun w : U ↦ A u.val w.val * xs w.val := by ext w; simp [A, adjMatrix_apply]
          rw [heq, sum_compl_singleton v₀ (fun w ↦ A u.val w * xs w) (by simp [hv₀])]
        simp_rw [hinner]
        exact sum_compl_singleton v₀ (fun u ↦ xs u * ∑ w : V, A u w * xs w) (by simp [hv₀])
      have hkle : y ⬝ᵥ (((G.induce U).adjMatrix ℝ ^ k) *ᵥ y) ≤ xs ⬝ᵥ ((A ^ k) *ᵥ xs) := by
        simp only [dotProduct, Matrix.mulVec]
        let emb : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        calc ∑ u : U, y u * ∑ w : U, (((G.induce U).adjMatrix ℝ) ^ k) u w * y w
            ≤ ∑ u : U, xs u.val * ∑ w : V, ((A ^ k) u.val w) * xs w := by
              refine Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left ?_ (hy_nonneg u)
              calc ∑ w : U, (((G.induce U).adjMatrix ℝ) ^ k) u w * y w
                  ≤ ∑ w : U, ((A ^ k) u.val w.val) * xs w.val :=
                    Finset.sum_le_sum fun w _ ↦
                      mul_le_mul_of_nonneg_right (induce_adjMatrix_pow_le G U k u w) (hy_nonneg w)
                _ = ∑ w ∈ Finset.univ.map emb, ((A ^ k) u.val w) * xs w := by
                    rw [Finset.sum_map]; rfl
                _ ≤ ∑ w : V, ((A ^ k) u.val w) * xs w :=
                    Finset.sum_le_univ_sum_of_nonneg fun w ↦
                      mul_nonneg (adjMatrix_pow_nonneg G k u.val w) (hxs_nonneg w)
          _ = ∑ u ∈ Finset.univ.map emb, xs u * ∑ w : V, ((A ^ k) u w) * xs w := by
              rw [Finset.sum_map]; rfl
          _ ≤ ∑ u : V, xs u * ∑ w : V, ((A ^ k) u w) * xs w :=
              Finset.sum_le_univ_sum_of_nonneg fun u ↦
                mul_nonneg (hxs_nonneg u) <| Finset.sum_nonneg fun w _ ↦
                  mul_nonneg (adjMatrix_pow_nonneg G k u w) (hxs_nonneg w)
      rw [h1eq] at hih
      have : D xs ≤ 0 := by dsimp only [D]; linarith
      linarith
    push Not at hzero
    have hxs_pos : ∀ v : V, 0 < xs v := fun v ↦ lt_of_le_of_ne (hxs_nonneg v) (Ne.symm (hzero v))
    let a : ℝ := xs ⬝ᵥ (A *ᵥ xs)
    let b : ℝ := xs ⬝ᵥ ((A ^ k) *ᵥ xs)
    have hb_nonneg : 0 ≤ b := by
      dsimp only [b, dotProduct, Matrix.mulVec]
      exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hxs_nonneg u) <|
        Finset.sum_nonneg fun w _ ↦ mul_nonneg (adjMatrix_pow_nonneg G k u w) (hxs_nonneg w)
    have ha_nonneg : 0 ≤ a := by
      dsimp only [a, dotProduct, Matrix.mulVec]
      exact Finset.sum_nonneg fun u _ ↦ mul_nonneg (hxs_nonneg u) <|
        Finset.sum_nonneg fun w _ ↦ mul_nonneg
          (by simp [A, adjMatrix_apply]; split_ifs <;> norm_num) (hxs_nonneg w)
    have hak_gt_b : b < a ^ k := by dsimp only [D] at hDpos; linarith
    have ha_pos : 0 < a := by
      by_contra ha0; rw [le_antisymm (not_lt.mp ha0) ha_nonneg, zero_pow (by omega)] at hak_gt_b
      linarith
    have hAsym : A.IsSymm := G.isSymm_adjMatrix
    have hAksym : (A ^ k).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_pow, hAsym.eq]
    have horth : ∀ w : V → ℝ, xs ⬝ᵥ w = 0 →
        ((k : ℝ) * a ^ (k - 1)) * ((A *ᵥ xs) ⬝ᵥ w) - (((A ^ k) *ᵥ xs) ⬝ᵥ w) = 0 := by
      intro w hw
      let p : ℝ → ℝ := fun t ↦
        ((xs + t • w) ⬝ᵥ (xs + t • w)) ^ k * D xs -
          ((xs + t • w) ⬝ᵥ (A *ᵥ (xs + t • w))) ^ k +
          ((xs + t • w) ⬝ᵥ (xs + t • w)) ^ (k - 1) *
            ((xs + t • w) ⬝ᵥ ((A ^ k) *ᵥ (xs + t • w)))
      have hp0 : p 0 = 0 := by simp [p, D, hxs_norm]
      have hopen : IsOpen {t : ℝ | ∀ v : V, 0 < xs v + t * w v} := by
        rw [show {t : ℝ | ∀ v : V, 0 < xs v + t * w v} =
            ⋂ v : V, {t : ℝ | 0 < xs v + t * w v} by ext t; simp]
        exact isOpen_iInter_of_finite fun v ↦
          isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
      have hmin : IsLocalMin p 0 := by
        refine Filter.eventually_of_mem (hopen.mem_nhds (by simp [hxs_pos])) fun t ht ↦ ?_
        rw [hp0]
        let y : V → ℝ := xs + t • w
        have hy_pos : ∀ v, 0 < y v := ht
        have hyy_pos : 0 < y ⬝ᵥ y := by
          obtain ⟨v₀⟩ := hVne; rw [dotProduct]
          exact lt_of_lt_of_le (mul_pos (hy_pos v₀) (hy_pos v₀)) <|
            Finset.single_le_sum (fun u _ ↦ mul_self_nonneg (y u)) (Finset.mem_univ v₀)
        let r : ℝ := Real.sqrt (y ⬝ᵥ y)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hyy_pos
        have hr_sq : r ^ 2 = y ⬝ᵥ y := Real.sq_sqrt hyy_pos.le
        let yn : V → ℝ := r⁻¹ • y
        have hyn_mem : yn ∈ Spos := by
          refine hmemS (fun v ↦ mul_nonneg (inv_nonneg.mpr hr_pos.le) (hy_pos v).le) ?_
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← hr_sq]
          field_simp [hr_pos.ne']
        have hDyn : D yn ≤ D xs := hxsMax hyn_mem
        have hqA : yn ⬝ᵥ (A *ᵥ yn) = (r ^ 2)⁻¹ * (y ⬝ᵥ (A *ᵥ y)) := by
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
        have hqAk : yn ⬝ᵥ ((A ^ k) *ᵥ yn) = (r ^ 2)⁻¹ * (y ⬝ᵥ ((A ^ k) *ᵥ y)) := by
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
        have h1 : (y ⬝ᵥ y) ^ k * (((y ⬝ᵥ y) ^ k)⁻¹ * (y ⬝ᵥ (A *ᵥ y)) ^ k) =
            (y ⬝ᵥ (A *ᵥ y)) ^ k := by field_simp [hyy_pos.ne']
        have h2 : (y ⬝ᵥ y) ^ k * ((y ⬝ᵥ y)⁻¹ * (y ⬝ᵥ ((A ^ k) *ᵥ y))) =
            (y ⬝ᵥ y) ^ (k - 1) * (y ⬝ᵥ ((A ^ k) *ᵥ y)) := by
          have hpow : (y ⬝ᵥ y) ^ k = (y ⬝ᵥ y) ^ (k - 1) * (y ⬝ᵥ y) := by
            rw [← pow_succ, Nat.sub_add_cancel hk]
          rw [hpow]; field_simp [hyy_pos.ne']
        have hmul : (y ⬝ᵥ y) ^ k * D yn ≤ (y ⬝ᵥ y) ^ k * D xs :=
          mul_le_mul_of_nonneg_left hDyn (pow_nonneg hyy_pos.le k)
        dsimp only [D] at hmul
        rw [hqA, hqAk, hr_sq, mul_pow, inv_pow, mul_sub, h1, h2] at hmul
        dsimp only [p, y] at hmul ⊢; linarith
      have hdI : HasDerivAt (fun t : ℝ ↦ (xs + t • w) ⬝ᵥ (xs + t • w)) 0 0 := by
        simpa [Matrix.one_mulVec, hw] using
          hasDerivAt_quadForm (Matrix.isSymm_one (n := V) (α := ℝ)) xs w
      have hdA := hasDerivAt_quadForm hAsym xs w
      have hdAk := hasDerivAt_quadForm hAksym xs w
      have hdp := (((hdI.pow k).mul_const (D xs)).sub (hdA.pow k)).add ((hdI.pow (k - 1)).mul hdAk)
      have hzero_deriv := hmin.hasDerivAt_eq_zero hdp
      simp only [Pi.pow_apply, zero_smul, add_zero, hxs_norm, one_pow, one_mul, mul_zero,
        zero_mul, zero_add, zero_sub] at hzero_deriv
      dsimp only [a] at *; linarith
    have heq_vec : (A ^ k) *ᵥ xs =
        ((k : ℝ) * a ^ (k - 1)) • (A *ᵥ xs) - ((k : ℝ) * a ^ k - b) • xs := by
      let u_vec : V → ℝ :=
        ((k : ℝ) * a ^ (k - 1)) • (A *ᵥ xs) - (A ^ k) *ᵥ xs - ((k : ℝ) * a ^ k - b) • xs
      have hu_xs : xs ⬝ᵥ u_vec = 0 := by
        simp only [u_vec, dotProduct_sub, dotProduct_smul, smul_eq_mul, hxs_norm, mul_one]
        change (k : ℝ) * a ^ (k - 1) * a - b - ((k : ℝ) * a ^ k - b) = 0
        have hak : a ^ (k - 1) * a = a ^ k := by rw [← pow_succ, Nat.sub_add_cancel hk]
        rw [mul_assoc, hak]; ring
      have hu_orth : u_vec ⬝ᵥ u_vec = 0 := by
        calc u_vec ⬝ᵥ u_vec
            = (((k : ℝ) * a ^ (k - 1)) • (A *ᵥ xs) - (A ^ k) *ᵥ xs -
                ((k : ℝ) * a ^ k - b) • xs) ⬝ᵥ u_vec := rfl
          _ = ((k : ℝ) * a ^ (k - 1)) * ((A *ᵥ xs) ⬝ᵥ u_vec) - ((A ^ k) *ᵥ xs) ⬝ᵥ u_vec -
                ((k : ℝ) * a ^ k - b) * (xs ⬝ᵥ u_vec) := by
                simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]
          _ = 0 := by rw [hu_xs, mul_zero, sub_zero]; exact horth u_vec hu_xs
      have hu_zero : u_vec = 0 := by
        rw [dotProduct, Finset.sum_eq_zero_iff_of_nonneg (fun v _ ↦ mul_self_nonneg _)] at hu_orth
        ext v; exact mul_self_eq_zero.mp (hu_orth v (Finset.mem_univ v))
      ext v
      have hv := congrFun hu_zero v
      simp only [u_vec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv ⊢
      linarith
    let R : Finset ℝ := ((G.adjMatrix ℝ).charpoly).roots.toFinset
    have hneg_eig : ∀ θ ∈ R, G.spectralProj θ *ᵥ xs ≠ 0 → θ < 0 := by
      intro θ _ hne
      have hp := congrArg (G.spectralProj θ *ᵥ ·) heq_vec
      have hA1 : G.spectralProj θ *ᵥ (A *ᵥ xs) = θ • (G.spectralProj θ *ᵥ xs) := by
        simpa [A] using spectralProj_mulVec_adjMatrix_pow G θ 1 xs
      have hAk : G.spectralProj θ *ᵥ ((A ^ k) *ᵥ xs) = θ ^ k • (G.spectralProj θ *ᵥ xs) :=
        spectralProj_mulVec_adjMatrix_pow G θ k xs
      rw [hAk, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hA1, smul_smul] at hp
      by_contra hθ_nonneg; push Not at hθ_nonneg
      have hyoung := young_poly_nonneg ha_pos.le hθ_nonneg k hk
      have hdiff : (θ ^ k + ((k : ℝ) * a ^ k - b) - (k : ℝ) * a ^ (k - 1) * θ) •
          (G.spectralProj θ *ᵥ xs) = 0 := by
        ext v; have hv := congrFun hp v
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv ⊢; linarith
      rcases smul_eq_zero.mp hdiff with hsc | hvec
      · linarith
      · exact hne hvec
    have ha_le_zero : a ≤ 0 := by
      have hexp : a = ∑ θ ∈ R,
          θ * ((G.spectralProj θ *ᵥ xs) ⬝ᵥ (G.spectralProj θ *ᵥ xs)) := by
        dsimp only [a, A]
        rw [← G.sum_smul_spectralProj_eq_adjMatrix, Matrix.sum_mulVec, dotProduct_sum]
        refine Finset.sum_congr rfl fun θ _ ↦ ?_
        rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]; congr 1
        conv_lhs => rw [← G.spectralProj_mul_self θ, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, G.spectralProj_transpose]
      rw [hexp]
      refine Finset.sum_nonpos fun θ hθ ↦ ?_
      by_cases h0 : G.spectralProj θ *ᵥ xs = 0
      · simp [h0]
      · exact mul_nonpos_of_nonpos_of_nonneg (hneg_eig θ hθ h0).le
          (by rw [dotProduct]; exact Finset.sum_nonneg fun v _ ↦ mul_self_nonneg _)
    linarith

private lemma mul_pow_avgDegree_le_sum_adjMatrix_pow {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (Fintype.card V : ℝ) * ((2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ)) ^ ℓ ≤
      ((∑ u : V, ∑ v : V, ((G.adjMatrix ℕ) ^ ℓ) u v : ℕ) : ℝ) := by
  have hnR : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ := (Real.sqrt (Fintype.card V : ℝ))⁻¹
  let x : V → ℝ := fun _ ↦ c
  have hx_nonneg : ∀ v : V, 0 ≤ x v := fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hc_sq : c * c = (Fintype.card V : ℝ)⁻¹ := by
    dsimp only [c]; rw [← mul_inv, Real.mul_self_sqrt hnR.le]
  have hx_norm : x ⬝ᵥ x = 1 := by
    simp only [x, dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc_sq,
      mul_inv_cancel₀ hnR.ne']
  have hmap : ∀ m : ℕ, ((G.adjMatrix ℕ) ^ m).map (Nat.castRingHom ℝ) = (G.adjMatrix ℝ) ^ m := by
    intro m
    rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
    congr 1; ext i j; simp only [Matrix.map_apply, adjMatrix_apply]; split_ifs <;> simp
  have hquad : ∀ m : ℕ, x ⬝ᵥ ((G.adjMatrix ℝ ^ m) *ᵥ x) =
      ((∑ u : V, ∑ v : V, ((G.adjMatrix ℕ) ^ m) u v : ℕ) : ℝ) / (Fintype.card V : ℝ) := fun m ↦ by
    have hx_eq : x = c • (1 : V → ℝ) := by ext; simp [x]
    have hdot : (1 : V → ℝ) ⬝ᵥ ((G.adjMatrix ℝ ^ m) *ᵥ (1 : V → ℝ)) =
        ((∑ u : V, ∑ v : V, ((G.adjMatrix ℕ) ^ m) u v : ℕ) : ℝ) := by
      simp only [Nat.cast_sum, dotProduct, Matrix.mulVec, Pi.one_apply, one_mul, mul_one]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      simpa using congrArg (fun M : Matrix V V ℝ ↦ M u v) (hmap m).symm
    rw [hx_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      hdot, ← mul_assoc, hc_sq, inv_mul_eq_div]
  have hbr := blakley_roy_quadForm G hℓ hx_nonneg hx_norm
  have h1 := hquad 1
  have hsum1 : ∑ u : V, ∑ v : V, ((G.adjMatrix ℕ) ^ 1) u v = 2 * G.edgeFinset.card := by
    rw [pow_one, ← G.sum_degrees_eq_twice_card_edges]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [adjMatrix_apply, ← G.card_neighborFinset_eq_degree, neighborFinset]
  rw [pow_one, hsum1, Nat.cast_mul, Nat.cast_two] at h1
  rwa [h1, hquad ℓ, le_div_iff₀ hnR, mul_comm] at hbr

end WalkLowerBound

/-! ### 3. BFS layer geometry and non-geodesic walk recurrence in even-cycle-free graphs -/

section BfsAndWalkRecurrence

private lemma exists_parent_of_edist_eq {V : Type*} {G : SimpleGraph V} {v₀ v : V} {r : ℕ}
    (hr : 1 ≤ r) (hv : G.edist v₀ v = (r : ℕ∞)) :
    ∃ p : V, G.Adj v p ∧ G.edist v₀ p = ((r - 1 : ℕ) : ℕ∞) := by
  obtain ⟨w, hw⟩ := exists_walk_of_edist_eq_coe hv
  have hwnil : ¬ w.Nil := fun hnil ↦ by have := hnil.length_eq_zero; omega
  refine ⟨w.penultimate, (w.adj_penultimate hwnil).symm, le_antisymm ?_ ?_⟩
  · simpa [Walk.length_dropLast, hw] using (w.dropLast.edist_le : G.edist v₀ w.penultimate ≤ _)
  · have htri : (r : ℕ∞) ≤ G.edist v₀ w.penultimate + 1 := by
      calc (r : ℕ∞) = G.edist v₀ v := hv.symm
        _ ≤ G.edist v₀ w.penultimate + G.edist w.penultimate v := G.edist_triangle
        _ = G.edist v₀ w.penultimate + 1 := by
            rw [edist_eq_one_iff_adj.mpr (w.adj_penultimate hwnil)]
    cases h : G.edist v₀ w.penultimate with
    | top => exact le_top
    | coe s =>
      rw [h] at htri
      have : r ≤ s + 1 := by exact_mod_cast htri
      exact_mod_cast (by omega : r - 1 ≤ s)

private lemma exists_isPath_two_mul_of_edist_eq {V : Type*} {G : SimpleGraph V} {v₀ : V} :
    ∀ {t : ℕ}, 1 ≤ t → ∀ {w₁ w₂ : V},
      G.edist v₀ w₁ = (t : ℕ∞) → G.edist v₀ w₂ = (t : ℕ∞) → w₁ ≠ w₂ →
      ∃ (m : ℕ) (P : G.Walk w₁ w₂), 1 ≤ m ∧ m ≤ t ∧ P.IsPath ∧ P.length = 2 * m ∧
        ∀ z ∈ P.support, z = w₁ ∨ z = w₂ ∨ G.edist v₀ z < (t : ℕ∞)
  | 0, ht, _, _, _, _, _ => by omega
  | t + 1, _, w₁, w₂, hw₁, hw₂, hne => by
    obtain ⟨u₁, hadj₁, hu₁⟩ := exists_parent_of_edist_eq (by omega) hw₁
    obtain ⟨u₂, hadj₂, hu₂⟩ := exists_parent_of_edist_eq (by omega) hw₂
    simp only [Nat.add_sub_cancel] at hu₁ hu₂
    by_cases hu : u₁ = u₂
    · subst hu
      let P : G.Walk w₁ w₂ := .cons hadj₁ (.cons hadj₂.symm .nil)
      have hP_path : P.IsPath := by
        rw [Walk.isPath_def]
        simp [P, G.ne_of_adj hadj₁, G.ne_of_adj hadj₂.symm, hne]
      refine ⟨1, P, le_rfl, by omega, hP_path, rfl, fun z hz ↦ ?_⟩
      simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (by rw [hu₁]; exact_mod_cast Nat.lt_succ_self t))
      · exact Or.inr (Or.inl rfl)
    · have ht1 : 1 ≤ t := by
        rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | hpos
        · exfalso
          have h1 : u₁ = v₀ := (edist_eq_zero_iff.mp hu₁).symm
          have h2 : u₂ = v₀ := (edist_eq_zero_iff.mp hu₂).symm
          exact hu (h1.trans h2.symm)
        · exact hpos
      obtain ⟨m', Q, hm'1, hm't, hQ_path, hQ_len, hQ_supp⟩ :=
        exists_isPath_two_mul_of_edist_eq ht1 hu₁ hu₂ hu
      have hQ_lt : ∀ z ∈ Q.support, G.edist v₀ z < ((t + 1 : ℕ) : ℕ∞) := by
        intro z hz
        rcases hQ_supp z hz with rfl | rfl | hlt
        · rw [hu₁]; exact_mod_cast Nat.lt_succ_self t
        · rw [hu₂]; exact_mod_cast Nat.lt_succ_self t
        · exact hlt.trans (by exact_mod_cast Nat.lt_succ_self t)
      have hw₁_not : w₁ ∉ Q.support := fun hm ↦ (hQ_lt w₁ hm).ne hw₁
      have hw₂_not : w₂ ∉ Q.support := fun hm ↦ (hQ_lt w₂ hm).ne hw₂
      let P : G.Walk w₁ w₂ := .cons hadj₁ (Q.concat hadj₂.symm)
      have hQ_cat_path : (Q.concat hadj₂.symm).IsPath := hQ_path.concat hw₂_not hadj₂.symm
      have hw₁_not_cat : w₁ ∉ (Q.concat hadj₂.symm).support := by
        rw [Walk.support_concat, List.mem_append, List.mem_singleton]
        rintro (hm | rfl)
        · exact hw₁_not hm
        · exact hne rfl
      refine ⟨m' + 1, P, by omega, by omega, hQ_cat_path.cons hw₁_not_cat, ?_, fun z hz ↦ ?_⟩
      · simp [P, hQ_len]; omega
      · simp only [P, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | hzQ | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inr (hQ_lt z hzQ))
        · exact Or.inr (Or.inl rfl)

private lemma isCycle_close_path {V : Type*} {G : SimpleGraph V} {u w₁ w₂ : V}
    (hne : w₁ ≠ w₂) (hadj₁ : G.Adj u w₁) (hadj₂ : G.Adj u w₂)
    {P : G.Walk w₁ w₂} (hP : P.IsPath) (hu : u ∉ P.support) :
    (Walk.cons hadj₁ (P.concat hadj₂.symm)).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hP.concat hu hadj₂.symm, ?_⟩
  rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton, not_or]
  refine ⟨fun he ↦ hu (Walk.fst_mem_support_of_mem_edges P he), fun hsym ↦ ?_⟩
  rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact G.ne_of_adj hadj₂ h1
  · exact hne h2

private lemma card_neighbors_prev_layer_eq_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    (hfree : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G)
    (v₀ : V) {r : ℕ} (hr1 : 1 ≤ r) (hrℓ : r ≤ ℓ) {u : V} (hu : G.edist v₀ u = (r : ℕ∞)) :
    ((G.neighborFinset u).filter fun x ↦ G.edist v₀ x = ((r - 1 : ℕ) : ℕ∞)).card = 1 := by
  classical
  obtain ⟨p, hup, hp⟩ := exists_parent_of_edist_eq hr1 hu
  refine Finset.card_eq_one.mpr ⟨p, ?_⟩
  ext x
  simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
  refine ⟨fun ⟨hux, hx⟩ ↦ ?_, fun h ↦ h ▸ ⟨hup, hp⟩⟩
  by_contra hxp
  rcases eq_or_lt_of_le hr1 with rfl | hr2
  · simp only [Nat.sub_self, Nat.cast_zero, edist_eq_zero_iff] at hx hp
    exact hxp (hx.symm.trans hp)
  · obtain ⟨m, P, hm1, hmr, hP, hPlen, hPsupp⟩ :=
      exists_isPath_two_mul_of_edist_eq (by omega : 1 ≤ r - 1) hx hp hxp
    have hu_not : u ∉ P.support := by
      intro hmem
      rcases hPsupp u hmem with rfl | rfl | hlt
      · rw [hu] at hx; exact (by omega : r ≠ r - 1) (Nat.cast_injective hx)
      · rw [hu] at hp; exact (by omega : r ≠ r - 1) (Nat.cast_injective hp)
      · rw [hu] at hlt
        have : r < r - 1 := by exact_mod_cast hlt
        omega
    have hcyc := isCycle_close_path hxp hux hup hP hu_not
    have hlen : (Walk.cons hux (P.concat hup.symm)).length = 2 * (m + 1) := by
      simp [hPlen]; omega
    have hcopy : cycleGraph (2 * (m + 1)) ⊑ G :=
      (cycleGraph_isContained_iff (by omega)).mpr ⟨u, _, hcyc, hlen⟩
    exact hfree (m + 1) (by omega) (by omega) hcopy

private lemma card_neighbors_same_layer_le_one {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    (hfree : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G)
    (v₀ : V) {r : ℕ} (hr1 : 1 ≤ r) (hrℓ : r ≤ ℓ - 1) {u : V} (hu : G.edist v₀ u = (r : ℕ∞)) :
    ((G.neighborFinset u).filter fun x ↦ G.edist v₀ x = (r : ℕ∞)).card ≤ 1 := by
  rw [Finset.card_le_one_iff]
  intro w₁ w₂ hw₁ hw₂
  simp only [Finset.mem_filter, mem_neighborFinset] at hw₁ hw₂
  by_contra hne
  obtain ⟨m, P, hm1, hmr, hP, hPlen, hPsupp⟩ :=
    exists_isPath_two_mul_of_edist_eq hr1 hw₁.2 hw₂.2 hne
  have hu_not : u ∉ P.support := by
    intro hmem
    rcases hPsupp u hmem with rfl | rfl | hlt
    · exact G.ne_of_adj hw₁.1 rfl
    · exact G.ne_of_adj hw₂.1 rfl
    · exact hlt.ne hu
  have hcyc := isCycle_close_path hne hw₁.1 hw₂.1 hP hu_not
  have hlen : (Walk.cons hw₁.1 (P.concat hw₂.1.symm)).length = 2 * (m + 1) := by
    simp [hPlen]; omega
  have hcopy : cycleGraph (2 * (m + 1)) ⊑ G :=
    (cycleGraph_isContained_iff (by omega)).mpr ⟨u, _, hcyc, hlen⟩
  exact hfree (m + 1) (by omega) (by omega) hcopy

private lemma edist_adj_cases {V : Type*} {G : SimpleGraph V} {v₀ u w : V} {r : ℕ}
    (hr1 : 1 ≤ r) (hu : G.edist v₀ u = (r : ℕ∞)) (hadj : G.Adj u w) :
    G.edist v₀ w = ((r - 1 : ℕ) : ℕ∞) ∨ G.edist v₀ w = (r : ℕ∞) ∨
      G.edist v₀ w = ((r + 1 : ℕ) : ℕ∞) := by
  have hle1 : G.edist v₀ w ≤ (r : ℕ∞) + 1 := by
    calc G.edist v₀ w ≤ G.edist v₀ u + G.edist u w := G.edist_triangle
      _ = (r : ℕ∞) + 1 := by rw [hu, edist_eq_one_iff_adj.mpr hadj]
  have hne_top : G.edist v₀ w ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle1
  obtain ⟨s, hs⟩ : ∃ s : ℕ, G.edist v₀ w = (s : ℕ∞) :=
    ⟨(G.edist v₀ w).toNat, (ENat.natCast_toNat hne_top).symm⟩
  have hle2 : (r : ℕ∞) ≤ (s : ℕ∞) + 1 := by
    calc (r : ℕ∞) = G.edist v₀ u := hu.symm
      _ ≤ G.edist v₀ w + G.edist w u := G.edist_triangle
      _ = (s : ℕ∞) + 1 := by rw [hs, edist_eq_one_iff_adj.mpr hadj.symm]
  have hs1 : s ≤ r + 1 := by rw [hs] at hle1; exact_mod_cast hle1
  have hs2 : r ≤ s + 1 := by exact_mod_cast hle2
  rcases (by omega : s = r - 1 ∨ s = r ∨ s = r + 1) with rfl | rfl | rfl
  · exact Or.inl hs
  · exact Or.inr (Or.inl hs)
  · exact Or.inr (Or.inr hs)

private lemma bfs_layer_expansion {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    (hfree : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G)
    {M : ℝ} (hM_pos : 0 ≤ M) (hdeg_lb : ∀ v : V, M ≤ (G.degree v : ℝ) - 2)
    (v₀ : V) :
    ∀ r : ℕ, 1 ≤ r → r ≤ ℓ →
      (G.degree v₀ : ℝ) * M ^ (r - 1) ≤
        ((Finset.univ.filter fun u : V ↦ G.edist v₀ u = (r : ℕ∞)).card : ℝ)
  | 0, hr1, _ => by omega
  | r + 1, _, hrℓ => by
    classical
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr1
    · have hL1 : (Finset.univ.filter fun u : V ↦ G.edist v₀ u = ((0 + 1 : ℕ) : ℕ∞)) =
          G.neighborFinset v₀ := by ext u; simp [edist_eq_one_iff_adj]
      rw [hL1, G.card_neighborFinset_eq_degree]; simp
    · have ih := bfs_layer_expansion hfree hM_pos hdeg_lb v₀ r hr1 (by omega)
      let Lr : Finset V := Finset.univ.filter fun u : V ↦ G.edist v₀ u = (r : ℕ∞)
      let Lr1 : Finset V := Finset.univ.filter fun u : V ↦ G.edist v₀ u = ((r + 1 : ℕ) : ℕ∞)
      let children : V → Finset V := fun u ↦ (G.neighborFinset u).filter (· ∈ Lr1)
      have hsub : Lr.biUnion children ⊆ Lr1 := fun w hw ↦ by
        obtain ⟨u, _, hw_mem⟩ := Finset.mem_biUnion.mp hw
        exact (Finset.mem_filter.mp hw_mem).2
      have hdisj : (Lr : Set V).PairwiseDisjoint children := by
        intro u₁ hu₁ u₂ hu₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro w hw₁ hw₂
        have hw_ed : G.edist v₀ w = ((r + 1 : ℕ) : ℕ∞) :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).2).2
        have hone := card_neighbors_prev_layer_eq_one hfree v₀ (by omega) hrℓ hw_ed
        simp only [Nat.add_sub_cancel] at hone
        have hmem1 : u₁ ∈ (G.neighborFinset w).filter fun x ↦ G.edist v₀ x = (r : ℕ∞) :=
          Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
            ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hw₁).1).symm,
            (Finset.mem_filter.mp hu₁).2⟩
        have hmem2 : u₂ ∈ (G.neighborFinset w).filter fun x ↦ G.edist v₀ x = (r : ℕ∞) :=
          Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr
            ((G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hw₂).1).symm,
            (Finset.mem_filter.mp hu₂).2⟩
        exact hne (Finset.card_le_one_iff.mp hone.le hmem1 hmem2)
      have hcard_children : ∀ u ∈ Lr, M ≤ ((children u).card : ℝ) := by
        intro u hu
        have hu_ed : G.edist v₀ u = (r : ℕ∞) := (Finset.mem_filter.mp hu).2
        let Nprev := (G.neighborFinset u).filter fun w ↦ G.edist v₀ w = ((r - 1 : ℕ) : ℕ∞)
        let Nsame := (G.neighborFinset u).filter fun w ↦ G.edist v₀ w = (r : ℕ∞)
        have hcover : G.neighborFinset u ⊆ Nprev ∪ Nsame ∪ children u := by
          intro w hw
          rcases edist_adj_cases hr1 hu_ed ((G.mem_neighborFinset _ _).mp hw) with h1 | h2 | h3
          · exact Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hw, h1⟩))
          · exact Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, h2⟩))
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩⟩)
        have hc_prev : Nprev.card = 1 :=
          card_neighbors_prev_layer_eq_one hfree v₀ hr1 (by omega) hu_ed
        have hc_same : Nsame.card ≤ 1 :=
          card_neighbors_same_layer_le_one hfree v₀ hr1 (by omega) hu_ed
        have hdeg_le : G.degree u ≤ Nprev.card + Nsame.card + (children u).card := by
          rw [← G.card_neighborFinset_eq_degree]
          exact (Finset.card_le_card hcover).trans
            ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have hnat : G.degree u ≤ 1 + 1 + (children u).card := by omega
        have : (G.degree u : ℝ) ≤ 2 + ((children u).card : ℝ) := by exact_mod_cast hnat
        linarith [hdeg_lb u]
      have hsum_nat : ∑ u ∈ Lr, (children u).card ≤ Lr1.card := by
        rw [← Finset.card_biUnion hdisj]; exact Finset.card_le_card hsub
      have hsum_real : (Lr.card : ℝ) * M ≤ (Lr1.card : ℝ) := by
        calc (Lr.card : ℝ) * M = ∑ _u ∈ Lr, M := by simp
          _ ≤ ∑ u ∈ Lr, ((children u).card : ℝ) := Finset.sum_le_sum hcard_children
          _ = ((∑ u ∈ Lr, (children u).card : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
          _ ≤ (Lr1.card : ℝ) := by exact_mod_cast hsum_nat
      have hr_pow : M ^ r = M ^ (r - 1) * M := by
        conv_lhs => rw [show r = r - 1 + 1 by omega, pow_succ]
      calc (G.degree v₀ : ℝ) * M ^ (r + 1 - 1)
          = ((G.degree v₀ : ℝ) * M ^ (r - 1)) * M := by rw [Nat.add_sub_cancel, hr_pow, mul_assoc]
        _ ≤ (Lr.card : ℝ) * M := mul_le_mul_of_nonneg_right ih hM_pos
        _ ≤ (Lr1.card : ℝ) := hsum_real

private lemma edist_le_of_adjMatrix_pow_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (r : ℕ) {u v : V}, 0 < ((G.adjMatrix ℕ) ^ r) u v → G.edist u v ≤ (r : ℕ∞)
  | 0, u, v, hpos => by
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv] at hpos
  | r + 1, u, v, hpos => by
    rw [pow_succ, Matrix.mul_apply, Finset.sum_pos_iff] at hpos
    obtain ⟨w, _, hw⟩ := hpos
    have hw1 : 0 < ((G.adjMatrix ℕ) ^ r) u w := Nat.pos_of_mul_pos_right hw
    have hw2 : G.Adj w v := by by_contra hnot; simp [adjMatrix_apply, hnot] at hw
    calc G.edist u v ≤ G.edist u w + G.edist w v := G.edist_triangle
      _ ≤ (r : ℕ∞) + 1 := add_le_add (edist_le_of_adjMatrix_pow_pos G r hw1)
          (edist_eq_one_iff_adj.mpr hw2).le
      _ = ((r + 1 : ℕ) : ℕ∞) := by push_cast; rfl

private lemma adjMatrix_pow_eq_one_of_edist_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ}
    (hfree : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G)
    (v₀ : V) :
    ∀ {r : ℕ}, r ≤ ℓ → ∀ {v : V}, G.edist v₀ v = (r : ℕ∞) → ((G.adjMatrix ℕ) ^ r) v₀ v = 1
  | 0, _, v, hv => by obtain rfl : v = v₀ := (edist_eq_zero_iff.mp hv).symm; simp
  | r + 1, hrℓ, v, hv => by
    obtain ⟨p, hp⟩ :=
      Finset.card_eq_one.mp (card_neighbors_prev_layer_eq_one hfree v₀ (by omega) hrℓ hv)
    simp only [Nat.add_sub_cancel] at hp
    have hp_mem : p ∈ (G.neighborFinset v).filter fun x ↦ G.edist v₀ x = (r : ℕ∞) := by
      rw [hp]; exact Finset.mem_singleton_self p
    have hvp_adj : G.Adj v p := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hp_mem).1
    have hp_ed : G.edist v₀ p = (r : ℕ∞) := (Finset.mem_filter.mp hp_mem).2
    rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single p]
    · simp [adjMatrix_pow_eq_one_of_edist_eq hfree v₀ (by omega) hp_ed,
        adjMatrix_apply, hvp_adj.symm]
    · intro u _ hup
      by_cases hadj : G.Adj u v
      · by_cases hpos : 0 < ((G.adjMatrix ℕ) ^ r) v₀ u
        · exfalso
          have hle1 := edist_le_of_adjMatrix_pow_pos G r hpos
          have hle2 : ((r + 1 : ℕ) : ℕ∞) ≤ G.edist v₀ u + 1 := by
            calc ((r + 1 : ℕ) : ℕ∞) = G.edist v₀ v := hv.symm
              _ ≤ G.edist v₀ u + G.edist u v := G.edist_triangle
              _ = G.edist v₀ u + 1 := by rw [edist_eq_one_iff_adj.mpr hadj]
          have hu_ed : G.edist v₀ u = (r : ℕ∞) := by
            cases hed : G.edist v₀ u with
            | top => rw [hed] at hle1; exact absurd hle1 (by simp)
            | coe s =>
              rw [hed] at hle1 hle2
              have hs1 : s ≤ r := by exact_mod_cast hle1
              have hs2 : r + 1 ≤ s + 1 := by exact_mod_cast hle2
              exact congrArg Nat.cast (by omega : s = r)
          have hu_mem : u ∈ (G.neighborFinset v).filter fun x ↦ G.edist v₀ x = (r : ℕ∞) :=
            Finset.mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, hu_ed⟩
          rw [hp, Finset.mem_singleton] at hu_mem; exact hup hu_mem
        · rw [Nat.eq_zero_of_not_pos hpos, zero_mul]
      · simp [adjMatrix_apply, hadj]
    · intro habs; exact absurd (Finset.mem_univ p) habs

private lemma sum_row_adjMatrix_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ u : V, G.degree u ≤ Δ)
    (v₀ : V) :
    ∀ r : ℕ, ∑ v : V, ((G.adjMatrix ℕ) ^ r) v₀ v ≤ Δ ^ r
  | 0 => by simp [Matrix.one_apply]
  | r + 1 => by
    have hswap : ∑ v : V, ((G.adjMatrix ℕ) ^ (r + 1)) v₀ v =
        ∑ u : V, ((G.adjMatrix ℕ) ^ r) v₀ u * G.degree u := by
      simp_rw [pow_succ, Matrix.mul_apply]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.mul_sum]; congr 1
      simp [adjMatrix_apply, ← G.card_neighborFinset_eq_degree, neighborFinset]
    rw [hswap]
    calc ∑ u : V, ((G.adjMatrix ℕ) ^ r) v₀ u * G.degree u
        ≤ ∑ u : V, ((G.adjMatrix ℕ) ^ r) v₀ u * Δ :=
          Finset.sum_le_sum fun u _ ↦ Nat.mul_le_mul_left _ (hΔ u)
      _ = (∑ u : V, ((G.adjMatrix ℕ) ^ r) v₀ u) * Δ := (Finset.sum_mul _ _ _).symm
      _ ≤ Δ ^ r * Δ := Nat.mul_le_mul_right Δ (sum_row_adjMatrix_pow_le G hΔ v₀ r)
      _ = Δ ^ (r + 1) := (pow_succ Δ r).symm

private lemma sum_nongeodesic_adjMatrix_pow_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ Δ : ℕ}
    (hfree : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G)
    (hΔ : ∀ u : V, G.degree u ≤ Δ) (v₀ : V) :
    ∀ {r : ℕ}, 1 ≤ r → r ≤ ℓ →
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ G.edist v₀ v ≠ (r : ℕ∞)),
        ((G.adjMatrix ℕ) ^ r) v₀ v ≤ 2 * (r - 1) * Δ ^ (r - 1)
  | 0, hr1, _ => by omega
  | r + 1, _, hrℓ => by
    rcases eq_or_lt_of_le (Nat.zero_le r) with rfl | hr1
    · simp only [Nat.reduceAdd, Nat.sub_self, mul_zero, zero_mul, Nat.le_zero]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hnot : ¬ G.Adj v₀ v :=
        fun hadj ↦ (Finset.mem_filter.mp hv).2 (edist_eq_one_iff_adj.mpr hadj)
      simp [pow_one, adjMatrix_apply, hnot]
    · have ih := sum_nongeodesic_adjMatrix_pow_le hfree hΔ v₀ hr1 (by omega)
      let Lr : Finset V := Finset.univ.filter fun u : V ↦ G.edist v₀ u = (r : ℕ∞)
      let NGr : Finset V := Finset.univ.filter fun u : V ↦ G.edist v₀ u ≠ (r : ℕ∞)
      let NGr1 : Finset V := Finset.univ.filter fun v : V ↦ G.edist v₀ v ≠ ((r + 1 : ℕ) : ℕ∞)
      have hswap : ∑ v ∈ NGr1, ((G.adjMatrix ℕ) ^ (r + 1)) v₀ v =
          ∑ u : V, ((G.adjMatrix ℕ) ^ r) v₀ u *
            ((G.neighborFinset u).filter (· ∈ NGr1)).card := by
        simp_rw [pow_succ, Matrix.mul_apply]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [← Finset.mul_sum]; congr 1
        rw [show ∑ v ∈ NGr1, G.adjMatrix ℕ u v = (NGr1.filter (G.Adj u)).card by
          simp [adjMatrix_apply]]
        congr 1; ext v; simp [mem_neighborFinset, and_comm]
      rw [hswap, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun u : V ↦ G.edist v₀ u = (r : ℕ∞))]
      change (∑ u ∈ Lr, _) + (∑ u ∈ NGr, _) ≤ _
      have hLr_bound : ∑ u ∈ Lr, ((G.adjMatrix ℕ) ^ r) v₀ u *
          ((G.neighborFinset u).filter (· ∈ NGr1)).card ≤ 2 * Δ ^ r := by
        have hbad_le_two : ∀ u ∈ Lr, ((G.neighborFinset u).filter (· ∈ NGr1)).card ≤ 2 := by
          intro u hu
          have hu_ed : G.edist v₀ u = (r : ℕ∞) := (Finset.mem_filter.mp hu).2
          let Nprev := (G.neighborFinset u).filter fun w ↦ G.edist v₀ w = ((r - 1 : ℕ) : ℕ∞)
          let Nsame := (G.neighborFinset u).filter fun w ↦ G.edist v₀ w = (r : ℕ∞)
          have hsub : (G.neighborFinset u).filter (· ∈ NGr1) ⊆ Nprev ∪ Nsame := by
            intro w hw
            have hadj : G.Adj u w := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hw).1
            have hne1 : G.edist v₀ w ≠ ((r + 1 : ℕ) : ℕ∞) :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hw).2).2
            rcases edist_adj_cases hr1 hu_ed hadj with h1 | h2 | h3
            · exact Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, h1⟩)
            · exact Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hw).1, h2⟩)
            · exact absurd h3 hne1
          have hc1 : Nprev.card = 1 :=
            card_neighbors_prev_layer_eq_one hfree v₀ hr1 (by omega) hu_ed
          have hc2 : Nsame.card ≤ 1 :=
            card_neighbors_same_layer_le_one hfree v₀ hr1 (by omega) hu_ed
          have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          omega
        calc ∑ u ∈ Lr, ((G.adjMatrix ℕ) ^ r) v₀ u *
              ((G.neighborFinset u).filter (· ∈ NGr1)).card
            ≤ ∑ u ∈ Lr, ((G.adjMatrix ℕ) ^ r) v₀ u * 2 :=
              Finset.sum_le_sum fun u hu ↦ Nat.mul_le_mul_left _ (hbad_le_two u hu)
          _ = 2 * ∑ u ∈ Lr, ((G.adjMatrix ℕ) ^ r) v₀ u := by rw [← Finset.sum_mul, mul_comm]
          _ ≤ 2 * ∑ u : V, ((G.adjMatrix ℕ) ^ r) v₀ u :=
              Nat.mul_le_mul_left 2 (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
          _ ≤ 2 * Δ ^ r := Nat.mul_le_mul_left 2 (sum_row_adjMatrix_pow_le G hΔ v₀ r)
      have hNGr_bound : ∑ u ∈ NGr, ((G.adjMatrix ℕ) ^ r) v₀ u *
          ((G.neighborFinset u).filter (· ∈ NGr1)).card ≤ (2 * (r - 1) * Δ ^ (r - 1)) * Δ := by
        calc ∑ u ∈ NGr, ((G.adjMatrix ℕ) ^ r) v₀ u *
              ((G.neighborFinset u).filter (· ∈ NGr1)).card
            ≤ ∑ u ∈ NGr, ((G.adjMatrix ℕ) ^ r) v₀ u * Δ :=
              Finset.sum_le_sum fun u _ ↦ Nat.mul_le_mul_left _ <|
                (Finset.card_filter_le _ _).trans
                  (by rw [G.card_neighborFinset_eq_degree]; exact hΔ u)
          _ = (∑ u ∈ NGr, ((G.adjMatrix ℕ) ^ r) v₀ u) * Δ := (Finset.sum_mul _ _ _).symm
          _ ≤ (2 * (r - 1) * Δ ^ (r - 1)) * Δ := Nat.mul_le_mul_right Δ ih
      have hr_pow : Δ ^ (r - 1) * Δ = Δ ^ r := by rw [← pow_succ, Nat.sub_add_cancel hr1]
      calc (∑ u ∈ Lr, ((G.adjMatrix ℕ) ^ r) v₀ u *
              ((G.neighborFinset u).filter (· ∈ NGr1)).card) +
            ∑ u ∈ NGr, ((G.adjMatrix ℕ) ^ r) v₀ u *
              ((G.neighborFinset u).filter (· ∈ NGr1)).card
          ≤ 2 * Δ ^ r + (2 * (r - 1) * Δ ^ (r - 1)) * Δ := add_le_add hLr_bound hNGr_bound
        _ = 2 * Δ ^ r + 2 * (r - 1) * (Δ ^ (r - 1) * Δ) := by ring
        _ = 2 * (r + 1 - 1) * Δ ^ (r + 1 - 1) := by
            rw [hr_pow, Nat.add_sub_cancel]
            calc 2 * Δ ^ r + 2 * (r - 1) * Δ ^ r = 2 * (1 + (r - 1)) * Δ ^ r := by ring
              _ = 2 * r * Δ ^ r := by rw [show 1 + (r - 1) = r by omega]

private lemma sum_adjMatrix_pow_le_card_sq_add {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ Δ : ℕ} (hℓ : 1 ≤ ℓ)
    (hfree : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G)
    (hΔ : ∀ u : V, G.degree u ≤ Δ) :
    ∑ u : V, ∑ v : V, ((G.adjMatrix ℕ) ^ ℓ) u v ≤
      Fintype.card V ^ 2 + 2 * (ℓ - 1) * Fintype.card V * Δ ^ (ℓ - 1) := by
  have hrow : ∀ v₀ : V, ∑ v : V, ((G.adjMatrix ℕ) ^ ℓ) v₀ v ≤
      Fintype.card V + 2 * (ℓ - 1) * Δ ^ (ℓ - 1) := fun v₀ ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun v : V ↦ G.edist v₀ v = (ℓ : ℕ∞))]
    refine add_le_add ?_ (sum_nongeodesic_adjMatrix_pow_le hfree hΔ v₀ hℓ le_rfl)
    rw [show (∑ v ∈ Finset.univ.filter (fun v : V ↦ G.edist v₀ v = (ℓ : ℕ∞)),
        ((G.adjMatrix ℕ) ^ ℓ) v₀ v) =
        (Finset.univ.filter (fun v : V ↦ G.edist v₀ v = (ℓ : ℕ∞))).card by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_congr rfl fun v hv ↦
        adjMatrix_pow_eq_one_of_edist_eq hfree v₀ le_rfl (Finset.mem_filter.mp hv).2]
    exact Finset.card_le_univ _
  calc ∑ v₀ : V, ∑ v : V, ((G.adjMatrix ℕ) ^ ℓ) v₀ v
      ≤ ∑ _v₀ : V, (Fintype.card V + 2 * (ℓ - 1) * Δ ^ (ℓ - 1)) :=
        Finset.sum_le_sum fun v₀ _ ↦ hrow v₀
    _ = Fintype.card V * (Fintype.card V + 2 * (ℓ - 1) * Δ ^ (ℓ - 1)) := by simp
    _ = Fintype.card V ^ 2 + 2 * (ℓ - 1) * Fintype.card V * Δ ^ (ℓ - 1) := by ring

end BfsAndWalkRecurrence

/-! ### 4. Lam–Verstraëte theorem and extremal-number bounds -/

section LamVerstraete

private lemma pow_ge_pow_add_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ m : ℕ, 1 ≤ m → a ^ m + (m : ℝ) * a ^ (m - 1) * b ≤ (a + b) ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 1, _ => by
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm1
    · simp
    · have ih := pow_ge_pow_add_mul ha hb m hm1
      have hmul := mul_le_mul_of_nonneg_right ih (add_nonneg ha hb)
      have ha1 : a ^ (m - 1) * a = a ^ m := by rw [← pow_succ, Nat.sub_add_cancel hm1]
      have hnonneg : 0 ≤ (m : ℝ) * a ^ (m - 1) * b ^ 2 := by positivity
      calc a ^ (m + 1) + ((m + 1 : ℕ) : ℝ) * a ^ (m + 1 - 1) * b
          = a ^ m * a + ((m : ℝ) + 1) * a ^ m * b := by
            rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring
        _ ≤ a ^ m * a + ((m : ℝ) + 1) * a ^ m * b + (m : ℝ) * a ^ (m - 1) * b ^ 2 :=
            le_add_of_nonneg_right hnonneg
        _ = (a ^ m + (m : ℝ) * a ^ (m - 1) * b) * (a + b) := by
            calc a ^ m * a + ((m : ℝ) + 1) * a ^ m * b + (m : ℝ) * a ^ (m - 1) * b ^ 2
                = a ^ m * (a + b) + (m : ℝ) * (a ^ (m - 1) * a) * b +
                    (m : ℝ) * a ^ (m - 1) * b ^ 2 := by rw [ha1]; ring
              _ = (a ^ m + (m : ℝ) * a ^ (m - 1) * b) * (a + b) := by ring
        _ ≤ (a + b) ^ m * (a + b) := hmul
        _ = (a + b) ^ (m + 1) := (pow_succ (a + b) m).symm

private lemma rpow_inv_sub_le_one {x : ℝ} (hx : 0 ≤ x) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (x + 1) ^ (1 / (ℓ : ℝ)) - x ^ (1 / (ℓ : ℝ)) ≤ 1 := by
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  let y : ℝ := x ^ (1 / (ℓ : ℝ))
  have hy_nonneg : 0 ≤ y := by positivity
  have hy_pow : y ^ ℓ = x := by
    dsimp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hℓR.ne', Real.rpow_one]
  have hpoly : ∀ m : ℕ, 1 ≤ m → y ^ m + 1 ≤ (y + 1) ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ k _ ihk => rw [pow_succ, pow_succ]; nlinarith [pow_nonneg hy_nonneg k]
  have h1 : x + 1 ≤ (y + 1) ^ ℓ := by rw [← hy_pow]; exact hpoly ℓ hℓ
  have hr := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (ℓ : ℝ))
  rw [← Real.rpow_natCast (y + 1) ℓ, ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hℓR.ne', Real.rpow_one] at hr
  linarith

private lemma card_edgeFinset_induce_compl_singleton_add_degree {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.induce ({v}ᶜ : Set V)).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  rw [G.card_edgeFinset_induce_compl_singleton v, G.card_edgeFinset_deleteIncidenceSet v]
  have hle : G.degree v ≤ G.edgeFinset.card := by
    rw [← G.card_incidenceFinset_eq_degree]
    exact Finset.card_le_card (G.incidenceFinset_subset v)
  exact Nat.sub_add_cancel hle

/-- **Lam–Verstraëte Even-Cycle Bound** (generalized to `2 ≤ ℓ`): every finite simple graph `G`
free of all even cycles `C_4, C_6, ..., C_{2ℓ}` satisfies
`|E(G)| ≤ (1 / 2) * |V(G)| ^ (1 + 1 / ℓ) + 2 ^ (ℓ ^ 2) * |V(G)|`. -/
theorem card_edgeFinset_le_of_free_evenCycles_of_two_le.{u} {V : Type u} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hG : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G) :
    (G.edgeFinset.card : ℝ) ≤
      (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ)) +
        (2 : ℝ) ^ (ℓ ^ 2) * (Fintype.card V : ℝ) := by
  suffices hmain : ∀ n : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W],
      Fintype.card W = n → ∀ (H : SimpleGraph W) [DecidableRel H.Adj],
      (∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free H) →
      (H.edgeFinset.card : ℝ) ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) + (2 : ℝ) ^ (ℓ ^ 2) * (n : ℝ) by
    classical
    rw [card_edgeFinset_congr _ G.fintypeEdgeSet]
    exact hmain (Fintype.card V) rfl G hG
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ _ hcard H _ hH
    have hℓ1 : 1 ≤ ℓ := by omega
    have hℓR : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ1
    by_cases hsmall : n ≤ 2 * 2 ^ (ℓ ^ 2)
    · have hchoose : H.edgeFinset.card ≤ n.choose 2 := by
        rw [← hcard]; exact H.card_edgeFinset_le_card_choose_two
      have h2mul : 2 * H.edgeFinset.card ≤ n * n := by
        have h1 := Nat.mul_le_mul_left 2 hchoose
        rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd] at h1
        exact h1.trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
      have hreal : 2 * (H.edgeFinset.card : ℝ) ≤ (n : ℝ) * (2 * (2 : ℝ) ^ (ℓ ^ 2)) := by
        calc 2 * (H.edgeFinset.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h2mul
          _ ≤ (n : ℝ) * (2 * (2 : ℝ) ^ (ℓ ^ 2)) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hsmall) (Nat.cast_nonneg n)
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) by positivity]
    push Not at hsmall
    have hn_pos : 0 < n := by omega
    have hW_ne : Nonempty W := Fintype.card_pos_iff.mp (hcard ▸ hn_pos)
    have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    by_contra hgt; push Not at hgt
    -- Step 1: Minimum-degree bound from strong induction on `W \ {v}`.
    have hdeg_lb : ∀ v : W, (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (ℓ : ℝ)) ≤ (H.degree v : ℝ) - 2 := by
      intro v
      let H_v : SimpleGraph ({v}ᶜ : Set W) := H.induce ({v}ᶜ : Set W)
      have hcard_v : Fintype.card ({v}ᶜ : Set W) = n - 1 := by
        rw [Fintype.card_compl_set, card_singleton_set, hcard]
      have hfree_v : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free H_v :=
        fun k hk2 hkℓ hcopy ↦ hH k hk2 hkℓ (hcopy.trans ⟨Copy.induce H ({v}ᶜ : Set W)⟩)
      have hih_v := ih (n - 1) (by omega) hcard_v H_v hfree_v
      have hsplitR : (H_v.edgeFinset.card : ℝ) + (H.degree v : ℝ) = (H.edgeFinset.card : ℝ) := by
        exact_mod_cast card_edgeFinset_induce_compl_singleton_add_degree H v
      have hn1_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
        exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
      let x : ℝ := ((n - 1 : ℕ) : ℝ)
      have hx_nonneg : 0 ≤ x := Nat.cast_nonneg _
      have hdiff_rpow :
          x ^ (1 / (ℓ : ℝ)) ≤ (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) - x ^ (1 + 1 / (ℓ : ℝ)) := by
        have hmono : x ^ (1 / (ℓ : ℝ)) ≤ (n : ℝ) ^ (1 / (ℓ : ℝ)) :=
          Real.rpow_le_rpow hx_nonneg (by rw [← hn1_cast]; linarith) (by positivity)
        have hn_split :
            (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) = (x + 1) * (n : ℝ) ^ (1 / (ℓ : ℝ)) := by
          rw [add_comm, Real.rpow_add_one hnR_pos.ne', mul_comm, ← hn1_cast]
        have hx_split : x ^ (1 + 1 / (ℓ : ℝ)) = x * x ^ (1 / (ℓ : ℝ)) := by
          rcases eq_or_lt_of_le hx_nonneg with h0 | hpos
          · rw [← h0, Real.zero_rpow (by positivity), zero_mul]
          · rw [add_comm, Real.rpow_add_one hpos.ne', mul_comm]
        rw [hn_split, hx_split]; nlinarith
      have hsub1 : (n : ℝ) ^ (1 / (ℓ : ℝ)) - 1 ≤ x ^ (1 / (ℓ : ℝ)) := by
        have h := rpow_inv_sub_le_one hx_nonneg hℓ1; rw [hn1_cast] at h; linarith
      have hpow2_ge : (16 : ℝ) ≤ (2 : ℝ) ^ (ℓ ^ 2) := by
        calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
          _ ≤ (2 : ℝ) ^ (ℓ ^ 2) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      have hlin_pow2 :
          (2 : ℝ) ^ (ℓ ^ 2) * ((n - 1 : ℕ) : ℝ) + (2 : ℝ) ^ (ℓ ^ 2) =
            (2 : ℝ) ^ (ℓ ^ 2) * (n : ℝ) := by
        rw [← mul_add_one, hn1_cast]
      dsimp only [x] at hdiff_rpow hsub1
      linarith
    -- Step 2: Maximum-degree bound from BFS layer expansion to depth `ℓ`.
    let M : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ (1 / (ℓ : ℝ))
    have hM_pos : 0 < M := by positivity
    have hdeg_ub_real :
        ∀ v₀ : W, (H.degree v₀ : ℝ) ≤ (2 : ℝ) ^ (ℓ - 1) * (n : ℝ) ^ (1 / (ℓ : ℝ)) := by
      intro v₀
      have hexp := bfs_layer_expansion hH hM_pos.le hdeg_lb v₀ ℓ hℓ1 le_rfl
      have hcard_le :
          ((Finset.univ.filter fun u : W ↦ H.edist v₀ u = (ℓ : ℕ∞)).card : ℝ) ≤ (n : ℝ) := by
        rw [← hcard]; exact_mod_cast Finset.card_le_univ _
      have hM_pow : M ^ (ℓ - 1) = (n : ℝ) ^ (1 - 1 / (ℓ : ℝ)) / (2 : ℝ) ^ (ℓ - 1) := by
        dsimp only [M]
        rw [mul_pow, one_div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / (ℓ : ℝ))) (ℓ - 1),
          ← Real.rpow_mul hnR_pos.le]
        have hexp_eq : (1 / (ℓ : ℝ)) * ((ℓ - 1 : ℕ) : ℝ) = 1 - 1 / (ℓ : ℝ) := by
          rw [Nat.cast_sub hℓ1, Nat.cast_one]; field_simp [hℓR.ne']
        rw [hexp_eq]; ring
      have hle_n :
          (H.degree v₀ : ℝ) * ((n : ℝ) ^ (1 - 1 / (ℓ : ℝ)) / (2 : ℝ) ^ (ℓ - 1)) ≤ (n : ℝ) := by
        rw [← hM_pow]; exact hexp.trans hcard_le
      have hpow_pos : (0 : ℝ) < (n : ℝ) ^ (1 - 1 / (ℓ : ℝ)) := Real.rpow_pos_of_pos hnR_pos _
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (ℓ - 1))] at hle_n
      have hn_prod :
          (n : ℝ) = (n : ℝ) ^ (1 / (ℓ : ℝ)) * (n : ℝ) ^ (1 - 1 / (ℓ : ℝ)) := by
        rw [← Real.rpow_add hnR_pos, add_sub_cancel, Real.rpow_one]
      have hmul_le : (H.degree v₀ : ℝ) * (n : ℝ) ^ (1 - 1 / (ℓ : ℝ)) ≤
          ((2 : ℝ) ^ (ℓ - 1) * (n : ℝ) ^ (1 / (ℓ : ℝ))) * (n : ℝ) ^ (1 - 1 / (ℓ : ℝ)) := by
        calc (H.degree v₀ : ℝ) * (n : ℝ) ^ (1 - 1 / (ℓ : ℝ))
            ≤ (n : ℝ) * (2 : ℝ) ^ (ℓ - 1) := hle_n
          _ = ((2 : ℝ) ^ (ℓ - 1) * (n : ℝ) ^ (1 / (ℓ : ℝ))) *
                (n : ℝ) ^ (1 - 1 / (ℓ : ℝ)) := by (conv_lhs => rw [hn_prod]); ring
      exact le_of_mul_le_mul_right hmul_le hpow_pos
    let Δ : ℕ := H.maxDegree
    have hΔ_deg : ∀ u : W, H.degree u ≤ Δ := fun u ↦ H.degree_le_maxDegree u
    have hΔ_real : (Δ : ℝ) ≤ (2 : ℝ) ^ (ℓ - 1) * (n : ℝ) ^ (1 / (ℓ : ℝ)) := by
      obtain ⟨u₀, hu₀⟩ := H.exists_maximal_degree_vertex
      dsimp only [Δ]; rw [hu₀]; exact hdeg_ub_real u₀
    -- Step 3: Upper bound on total `ℓ`-walks.
    have hwalk_ub_nat := sum_adjMatrix_pow_le_card_sq_add hℓ1 hH hΔ_deg
    rw [hcard] at hwalk_ub_nat
    have hwalk_ub : ((∑ u : W, ∑ v : W, ((H.adjMatrix ℕ) ^ ℓ) u v : ℕ) : ℝ) ≤
        (n : ℝ) ^ 2 +
          2 * ((ℓ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((ℓ - 1) ^ 2) *
            (n : ℝ) ^ (2 - 1 / (ℓ : ℝ)) := by
      have hcast : ((∑ u : W, ∑ v : W, ((H.adjMatrix ℕ) ^ ℓ) u v : ℕ) : ℝ) ≤
          (n : ℝ) ^ 2 + 2 * ((ℓ - 1 : ℕ) : ℝ) * (n : ℝ) * (Δ : ℝ) ^ (ℓ - 1) := by
        exact_mod_cast hwalk_ub_nat
      have hΔ_pow : (Δ : ℝ) ^ (ℓ - 1) ≤
          (2 : ℝ) ^ ((ℓ - 1) ^ 2) * (n : ℝ) ^ (1 - 1 / (ℓ : ℝ)) := by
        calc (Δ : ℝ) ^ (ℓ - 1)
            ≤ ((2 : ℝ) ^ (ℓ - 1) * (n : ℝ) ^ (1 / (ℓ : ℝ))) ^ (ℓ - 1) :=
              pow_le_pow_left₀ (Nat.cast_nonneg Δ) hΔ_real (ℓ - 1)
          _ = (2 : ℝ) ^ ((ℓ - 1) ^ 2) * ((n : ℝ) ^ (1 / (ℓ : ℝ))) ^ (ℓ - 1) := by
              rw [mul_pow, ← pow_mul, sq]
          _ = (2 : ℝ) ^ ((ℓ - 1) ^ 2) * (n : ℝ) ^ (1 - 1 / (ℓ : ℝ)) := by
              rw [← Real.rpow_natCast ((n : ℝ) ^ (1 / (ℓ : ℝ))) (ℓ - 1),
                ← Real.rpow_mul hnR_pos.le]; congr 2
              rw [Nat.cast_sub hℓ1, Nat.cast_one]; field_simp [hℓR.ne']
      have hn_exp :
          (n : ℝ) * (n : ℝ) ^ (1 - 1 / (ℓ : ℝ)) = (n : ℝ) ^ (2 - 1 / (ℓ : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnR_pos]; congr 1; ring
      have hterm : 2 * ((ℓ - 1 : ℕ) : ℝ) * (n : ℝ) * (Δ : ℝ) ^ (ℓ - 1) ≤
          2 * ((ℓ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((ℓ - 1) ^ 2) * (n : ℝ) ^ (2 - 1 / (ℓ : ℝ)) := by
        calc 2 * ((ℓ - 1 : ℕ) : ℝ) * (n : ℝ) * (Δ : ℝ) ^ (ℓ - 1)
            ≤ 2 * ((ℓ - 1 : ℕ) : ℝ) * (n : ℝ) *
                ((2 : ℝ) ^ ((ℓ - 1) ^ 2) * (n : ℝ) ^ (1 - 1 / (ℓ : ℝ))) :=
              mul_le_mul_of_nonneg_left hΔ_pow (by positivity)
          _ = 2 * ((ℓ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((ℓ - 1) ^ 2) *
                (n : ℝ) ^ (2 - 1 / (ℓ : ℝ)) := by rw [← hn_exp]; ring
      linarith
    -- Step 4: Lower bound on total `ℓ`-walks via Blakley–Roy and contradiction.
    have hwalk_lb := mul_pow_avgDegree_le_sum_adjMatrix_pow H hℓ1
    rw [hcard] at hwalk_lb
    have hdbar_gt : (n : ℝ) ^ (1 / (ℓ : ℝ)) + 2 * (2 : ℝ) ^ (ℓ ^ 2) <
        (2 * (H.edgeFinset.card : ℝ)) / (n : ℝ) := by
      rw [lt_div_iff₀ hnR_pos]
      have hn_split :
          (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) = (n : ℝ) ^ (1 / (ℓ : ℝ)) * (n : ℝ) := by
        rw [add_comm, Real.rpow_add_one hnR_pos.ne']
      rw [hn_split] at hgt; linarith
    have hpow_gt :
        (n : ℝ) + 2 * (ℓ : ℝ) * (2 : ℝ) ^ (ℓ ^ 2) * (n : ℝ) ^ (1 - 1 / (ℓ : ℝ)) <
          ((2 * (H.edgeFinset.card : ℝ)) / (n : ℝ)) ^ ℓ := by
      have hbin := pow_ge_pow_add_mul (a := (n : ℝ) ^ (1 / (ℓ : ℝ)))
        (b := 2 * (2 : ℝ) ^ (ℓ ^ 2)) (by positivity) (by positivity) ℓ hℓ1
      have ha_pow : ((n : ℝ) ^ (1 / (ℓ : ℝ))) ^ ℓ = (n : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le, one_div_mul_cancel hℓR.ne',
          Real.rpow_one]
      have ha_pow1 :
          ((n : ℝ) ^ (1 / (ℓ : ℝ))) ^ (ℓ - 1) = (n : ℝ) ^ (1 - 1 / (ℓ : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le]; congr 1
        rw [Nat.cast_sub hℓ1, Nat.cast_one]; field_simp [hℓR.ne']
      rw [ha_pow, ha_pow1] at hbin
      have hstrict : ((n : ℝ) ^ (1 / (ℓ : ℝ)) + 2 * (2 : ℝ) ^ (ℓ ^ 2)) ^ ℓ <
          ((2 * (H.edgeFinset.card : ℝ)) / (n : ℝ)) ^ ℓ :=
        pow_lt_pow_left₀ hdbar_gt (by positivity) (by omega)
      linarith
    have hmul_lb : (n : ℝ) ^ 2 +
        2 * (ℓ : ℝ) * (2 : ℝ) ^ (ℓ ^ 2) * (n : ℝ) ^ (2 - 1 / (ℓ : ℝ)) <
        ((∑ u : W, ∑ v : W, ((H.adjMatrix ℕ) ^ ℓ) u v : ℕ) : ℝ) := by
      have hm := mul_lt_mul_of_pos_left hpow_gt hnR_pos
      have hn_exp :
          (n : ℝ) * (n : ℝ) ^ (1 - 1 / (ℓ : ℝ)) = (n : ℝ) ^ (2 - 1 / (ℓ : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hnR_pos]; congr 1; ring
      calc (n : ℝ) ^ 2 + 2 * (ℓ : ℝ) * (2 : ℝ) ^ (ℓ ^ 2) * (n : ℝ) ^ (2 - 1 / (ℓ : ℝ))
          = (n : ℝ) * ((n : ℝ) +
              2 * (ℓ : ℝ) * (2 : ℝ) ^ (ℓ ^ 2) * (n : ℝ) ^ (1 - 1 / (ℓ : ℝ))) := by
            rw [← hn_exp]; ring
        _ < (n : ℝ) * ((2 * (H.edgeFinset.card : ℝ)) / (n : ℝ)) ^ ℓ := hm
        _ ≤ ((∑ u : W, ∑ v : W, ((H.adjMatrix ℕ) ^ ℓ) u v : ℕ) : ℝ) := hwalk_lb
    have hcoeff_lt : 2 * ((ℓ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((ℓ - 1) ^ 2) <
        2 * (ℓ : ℝ) * (2 : ℝ) ^ (ℓ ^ 2) := by
      have hpow_le : (2 : ℝ) ^ ((ℓ - 1) ^ 2) ≤ (2 : ℝ) ^ (ℓ ^ 2) :=
        pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left (Nat.sub_le ℓ 1) 2)
      have hℓ_lt : ((ℓ - 1 : ℕ) : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : ℓ - 1 < ℓ)
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (ℓ ^ 2) := by positivity
      calc 2 * ((ℓ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((ℓ - 1) ^ 2)
          ≤ 2 * ((ℓ - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (ℓ ^ 2) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ < 2 * (ℓ : ℝ) * (2 : ℝ) ^ (ℓ ^ 2) := by nlinarith
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ (2 - 1 / (ℓ : ℝ)) := Real.rpow_pos_of_pos hnR_pos _
    linarith [mul_lt_mul_of_pos_right hcoeff_lt hn2_pos]

/-- **Lam–Verstraëte Even-Cycle Theorem** (Lam–Verstraëte 2005, *Electron. J. Combin.* 12,
Note 5, 6): for `3 ≤ ℓ`, every finite simple graph `G` containing no even cycle
`C_4, C_6, ..., C_{2ℓ}` satisfies
`|E(G)| ≤ (1 / 2) * |V(G)| ^ (1 + 1 / ℓ) + 2 ^ (ℓ ^ 2) * |V(G)|`. -/
theorem card_edgeFinset_le_of_free_evenCycles {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    (hG : ∀ k : ℕ, 2 ≤ k → k ≤ ℓ → (cycleGraph (2 * k)).Free G) :
    (G.edgeFinset.card : ℝ) ≤
      (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ (1 + 1 / (ℓ : ℝ)) +
        (2 : ℝ) ^ (ℓ ^ 2) * (Fintype.card V : ℝ) :=
  card_edgeFinset_le_of_free_evenCycles_of_two_le (by omega) hG

/-- Upper bound on `evenCycleExtremalNumber n ℓ` for all `2 ≤ ℓ` and `n : ℕ`. -/
theorem extremalNumber_free_evenCycles_le_of_two_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (n : ℕ) :
    (evenCycleExtremalNumber n ℓ : ℝ) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) + (2 : ℝ) ^ (ℓ ^ 2) * (n : ℝ) := by
  have hm : (0 : ℝ) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) + (2 : ℝ) ^ (ℓ ^ 2) * (n : ℝ) := by
    positivity
  conv_lhs => rw [← Fintype.card_fin n]
  rw [evenCycleExtremalNumber_le_iff_of_nonneg (V := Fin n) ℓ hm]
  intro G _ hG
  simpa only [Fintype.card_fin] using card_edgeFinset_le_of_free_evenCycles_of_two_le hℓ hG

/-- **Lam–Verstraëte Bound on the Even-Cycle Extremal Number** (Lam–Verstraëte 2005, *Electron. J.
Combin.* 12, Note 5, 6): for `3 ≤ ℓ` and every `n : ℕ`,
`ex(n; {C_4, ..., C_{2ℓ}}) ≤ (1 / 2) * n ^ (1 + 1 / ℓ) + 2 ^ (ℓ ^ 2) * n`. -/
theorem extremalNumber_free_evenCycles_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (n : ℕ) :
    (evenCycleExtremalNumber n ℓ : ℝ) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) + (2 : ℝ) ^ (ℓ ^ 2) * (n : ℝ) :=
  extremalNumber_free_evenCycles_le_of_two_le (by omega) n

/-- Family-extremal-number formulation of the Lam–Verstraëte bound for `3 ≤ ℓ`. -/
theorem familyExtremalNumber_free_evenCycles_le {ℓ : ℕ} (hℓ : 3 ≤ ℓ) (n : ℕ) :
    (familyExtremalNumber n (fun k : Set.Icc 2 ℓ ↦ cycleGraph (2 * (k : ℕ))) : ℝ) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) + (2 : ℝ) ^ (ℓ ^ 2) * (n : ℝ) := by
  rw [← evenCycleExtremalNumber_eq_familyExtremalNumber]
  exact extremalNumber_free_evenCycles_le hℓ n

/-- Asymptotic `IsBigO` bound `evenCycleExtremalNumber n ℓ = O(n ^ (1 + 1 / ℓ))` as `n → ∞` for
every `2 ≤ ℓ`. -/
theorem isBigO_evenCycleExtremalNumber {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (fun n : ℕ ↦ (evenCycleExtremalNumber n ℓ : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) := by
  refine IsBigO.of_bound ((1 / 2 : ℝ) + (2 : ℝ) ^ (ℓ ^ 2))
    (Filter.Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  by_cases hn0 : n = 0
  · subst hn0
    have hexp : (0 : ℝ) < 1 + 1 / (ℓ : ℝ) := by positivity
    have h0 : evenCycleExtremalNumber 0 ℓ = 0 := by
      conv_lhs => rw [← Fintype.card_fin 0]
      rw [Nat.le_zero.mp ((evenCycleExtremalNumber_le_iff (V := Fin 0) ℓ 0).mpr fun G _ _ ↦ ?_)]
      have hE : G.edgeFinset = ∅ := by ext e; rcases e with ⟨a, _⟩; exact Fin.elim0 a
      simp [hE]
    rw [h0, Nat.cast_zero, Real.zero_rpow hexp.ne', mul_zero]
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
    have hle : (n : ℝ) ≤ (n : ℝ) ^ (1 + 1 / (ℓ : ℝ)) := by
      conv_lhs => rw [← Real.rpow_one (n : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (le_add_of_nonneg_right (by positivity))
    have hmain := extremalNumber_free_evenCycles_le_of_two_le hℓ n
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (ℓ ^ 2) by positivity]

end LamVerstraete

/-! ### 5. Intended-domain positive and negative witnesses -/

section Witnesses

/-- Intended-domain positive witness: the pentagon `cycleGraph 5` is non-bipartite, nontrivial,
and free of every even cycle `cycleGraph (2 * k)` (`2 ≤ k`). -/
theorem free_evenCycles_cycleGraph_five :
    (∀ k : ℕ, 2 ≤ k → (cycleGraph (2 * k)).Free (cycleGraph 5)) ∧
      ¬ (cycleGraph 5).IsBipartite ∧ cycleGraph 5 ≠ ⊥ := by
  refine ⟨fun k hk ⟨f⟩ ↦ ?_, ?_, ?_⟩
  · by_cases hk3 : 3 ≤ k
    · have hcard := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hcard; omega
    · obtain rfl : k = 2 := by omega
      have h01 := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)
      have h12 := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2)
      have h23 := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3)
      have h30 := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 3 0)
      have hinj02 : f 0 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
      have hinj13 : f 1 ≠ f 3 := fun h ↦ absurd (f.injective h) (by decide)
      revert h01 h12 h23 h30 hinj02 hinj13
      generalize f 0 = a, f 1 = b, f 2 = c, f 3 = d; decide +revert
  · rintro ⟨col⟩
    have h01 := col.valid (by decide : (cycleGraph 5).Adj 0 1)
    have h12 := col.valid (by decide : (cycleGraph 5).Adj 1 2)
    have h23 := col.valid (by decide : (cycleGraph 5).Adj 2 3)
    have h34 := col.valid (by decide : (cycleGraph 5).Adj 3 4)
    have h40 := col.valid (by decide : (cycleGraph 5).Adj 4 0)
    simp only [ne_eq, Fin.ext_iff] at h01 h12 h23 h34 h40
    omega
  · intro hbot; have hadj : (cycleGraph 5).Adj 0 1 := by decide
    rw [hbot] at hadj; exact hadj

/-- Negative witness separating `C_4`-freeness from `{C_4, C_6}`-freeness: `cycleGraph 6` is
`C_4`-free yet violates `∀ k, 2 ≤ k → k ≤ 3 → (cycleGraph (2 * k)).Free (cycleGraph 6)`. -/
theorem free_cycleGraph_four_and_not_free_evenCycles_cycleGraph_six :
    (cycleGraph 4).Free (cycleGraph 6) ∧
      ¬ (∀ k : ℕ, 2 ≤ k → k ≤ 3 → (cycleGraph (2 * k)).Free (cycleGraph 6)) := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun h ↦ h 3 (by omega) le_rfl (IsContained.refl (cycleGraph 6))⟩
  have h01 := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1)
  have h12 := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2)
  have h23 := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3)
  have h30 := f.toHom.map_adj (by decide : (cycleGraph 4).Adj 3 0)
  have hinj02 : f 0 ≠ f 2 := fun h ↦ absurd (f.injective h) (by decide)
  have hinj13 : f 1 ≠ f 3 := fun h ↦ absurd (f.injective h) (by decide)
  revert h01 h12 h23 h30 hinj02 hinj13
  generalize f 0 = a, f 1 = b, f 2 = c, f 3 = d; decide +revert

end Witnesses

end SimpleGraph
