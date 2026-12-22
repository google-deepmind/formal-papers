module

public import PaperLib.Geometry.Convex.PolyhedralFrame.Basic

import PaperLib.Optimization.LinearProgramming.StrongDuality
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Linear Programming Separation and Hyperplane Translation for Polyhedral Frames

This module connects free-disposability hulls `PaperLib.Convex.freeDisposabilityHull` over
arbitrary linearly ordered fields `K` to linear programming strong duality
(`PaperLib.Optimization.LinearProgramming.StrongDuality`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Slack-separation LP and dual**: `PaperLib.Convex.IsSlackSepPrimalFeasible`,
   `PaperLib.Convex.IsSlackSepPrimalOptimal`, `PaperLib.Convex.IsSlackSepDualFeasible`, and
   `PaperLib.Convex.IsSlackSepDualOptimal` formalize the membership-testing LP
   $\min \{\delta \ge 0 \mid \sum_i \lambda_i a^i + e \delta \ge b,\ \sum_i \lambda_i = 1,\
   \lambda \ge 0\}$ and its dual $\max \{w \cdot b + \beta \mid w \ge 0,\ \sum_k w_k \le 1,\
   w \cdot a^i + \beta \le 0\}$.
2. **Weak and strong duality**: `PaperLib.Convex.slackSep_weak_duality`,
   `PaperLib.Convex.exists_isSlackSepPrimalFeasible`, and
   `PaperLib.Convex.exists_isSlackSepPrimalOptimal_and_isSlackSepDualOptimal` establish
   unconditional primal and dual attainment with zero duality gap over any linearly ordered field
   `K`.
3. **Membership and strict separating hyperplanes**:
   `PaperLib.Convex.IsSlackSepPrimalOptimal.eq_zero_iff_mem_freeDisposabilityHull`,
   `PaperLib.Convex.IsSlackSepPrimalOptimal.pos_iff_notMem_freeDisposabilityHull`, and
   `PaperLib.Convex.IsSlackSepDualOptimal.separates_of_notMem` prove that $\delta^* = 0$ iff
   $b \in \mathrm{vrs}(a(I))$, and when $b \notin \mathrm{vrs}(a(I))$, any dual optimal
   $(w^*, \beta^*)$ yields $w^* \ge 0$, $w^* \neq 0$, $\sum_k w^*_k = 1$, and strict separation
   $w^* \cdot z \le -\beta^* < w^* \cdot b$ for all $z \in \mathrm{vrs}(a(I))$.
4. **Hyperplane translation frame discovery**:
   `PaperLib.Convex.exists_hyperplane_translation_extremePoint` and
   `PaperLib.Convex.exists_new_frame_point_of_notMem_hull` show that translating the dual
   separating hyperplane to maximize $w^* \cdot x$ over a finite set $A$ with lexicographic
   tie-breaking uncovers a new extreme point
   $a^* \in \mathrm{ext}(\mathrm{vrs}(A)) \setminus \mathrm{vrs}(F)$.

## Main definitions

- `PaperLib.Convex.IsSlackSepPrimalFeasible`: primal feasibility predicate for the
  slack-separation linear program.
- `PaperLib.Convex.IsSlackSepPrimalOptimal`: primal optimality predicate minimizing the slack
  variable `δ`.
- `PaperLib.Convex.IsSlackSepDualFeasible`: dual feasibility predicate for the slack-separation
  linear program.
- `PaperLib.Convex.IsSlackSepDualOptimal`: dual optimality predicate maximizing `w ⬝ᵥ b + β`.

## Main results

- `PaperLib.Convex.isSlackSepPrimalFeasible_def`, `PaperLib.Convex.isSlackSepPrimalFeasible_iff`,
  `PaperLib.Convex.IsSlackSepPrimalFeasible.nonneg`,
  `PaperLib.Convex.IsSlackSepPrimalFeasible.delta_nonneg`,
  `PaperLib.Convex.IsSlackSepPrimalFeasible.sum_eq_one`,
  `PaperLib.Convex.IsSlackSepPrimalFeasible.le_add`,
  `PaperLib.Convex.isSlackSepPrimalOptimal_def`, `PaperLib.Convex.isSlackSepPrimalOptimal_iff`,
  `PaperLib.Convex.IsSlackSepPrimalOptimal.isFeasible`,
  `PaperLib.Convex.IsSlackSepPrimalOptimal.le_of_feasible`,
  `PaperLib.Convex.isSlackSepDualFeasible_def`, `PaperLib.Convex.isSlackSepDualFeasible_iff`,
  `PaperLib.Convex.IsSlackSepDualFeasible.nonneg`,
  `PaperLib.Convex.IsSlackSepDualFeasible.sum_le_one`,
  `PaperLib.Convex.IsSlackSepDualFeasible.dotProduct_add_nonpos`,
  `PaperLib.Convex.isSlackSepDualOptimal_def`, `PaperLib.Convex.isSlackSepDualOptimal_iff`,
  `PaperLib.Convex.IsSlackSepDualOptimal.isFeasible`,
  `PaperLib.Convex.IsSlackSepDualOptimal.le_of_feasible`.
- `PaperLib.Convex.slackSep_weak_duality`, `PaperLib.Convex.exists_isSlackSepPrimalFeasible`,
  `PaperLib.Convex.exists_isSlackSepPrimalOptimal_and_isSlackSepDualOptimal`.
- `PaperLib.Convex.mem_convexHull_range_iff_exists_weights`,
  `PaperLib.Convex.mem_freeDisposabilityHull_range_iff_exists_zero`,
  `PaperLib.Convex.IsSlackSepPrimalOptimal.eq_zero_iff_mem_freeDisposabilityHull`,
  `PaperLib.Convex.IsSlackSepPrimalOptimal.pos_iff_notMem_freeDisposabilityHull`,
  `PaperLib.Convex.IsSlackSepDualOptimal.separates_of_notMem`.
- `PaperLib.Convex.exists_hyperplane_translation_extremePoint`,
  `PaperLib.Convex.exists_new_frame_point_of_notMem_hull`.
- `PaperLib.Convex.exists_tieBreak_dominated_maximizer_fin2`.

## References

- J. H. Dulá and R. V. Helgason, *A new procedure for identifying the frame of the convex hull of
  a finite collection of points in multidimensional space*, European Journal of Operational Research
  (1996), `doi:10.1016/0377-2217(94)00366-1`.
- A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  `ISBN 978-0-521-83378-3`, `doi:10.1017/cbo9780511804441`.
- G. M. Ziegler, *Lectures on Polytopes*, Springer, 1995, `doi:10.1007/978-1-4613-8431-1`.
* Gregory Koronakos, José H. Dulá, Dimitris K. Despotis, *Competing DEA procedures: analysis,
  testing, and comparisons*, arXiv:2407.15585 (2024) (source licensed under CC BY 4.0).

## Tags

linear programming, strong duality, separating hyperplane, polyhedral frame,
free-disposability hull
-/

public section

open Set
open scoped Matrix

namespace PaperLib.Convex

/-! ### 1. Slack-Separation Primal and Dual Definitions -/

section Definitions

variable {K ι m : Type*}

section PrimalDefs

variable [Fintype ι] [Semiring K] [PartialOrder K]

/-- Primal feasibility for the slack-separation LP testing membership of `b` in
`freeDisposabilityHull K (Set.range a)`. -/
@[expose]
def IsSlackSepPrimalFeasible (a : ι → (m → K)) (b : m → K) (lam : ι → K) (δ : K) : Prop :=
  (∀ i, 0 ≤ lam i) ∧ 0 ≤ δ ∧ ∑ i, lam i = 1 ∧ ∀ k, b k ≤ (∑ i, lam i * a i k) + δ

lemma isSlackSepPrimalFeasible_def (a : ι → (m → K)) (b : m → K) (lam : ι → K) (δ : K) :
    IsSlackSepPrimalFeasible a b lam δ =
      ((∀ i, 0 ≤ lam i) ∧ 0 ≤ δ ∧ ∑ i, lam i = 1 ∧ ∀ k, b k ≤ (∑ i, lam i * a i k) + δ) :=
  rfl

variable {a : ι → (m → K)} {b : m → K} {lam : ι → K} {δ : K}

@[grind =]
lemma isSlackSepPrimalFeasible_iff :
    IsSlackSepPrimalFeasible a b lam δ ↔
      (∀ i, 0 ≤ lam i) ∧ 0 ≤ δ ∧ ∑ i, lam i = 1 ∧ ∀ k, b k ≤ (∑ i, lam i * a i k) + δ :=
  Iff.rfl

lemma IsSlackSepPrimalFeasible.nonneg (h : IsSlackSepPrimalFeasible a b lam δ) (i : ι) :
    0 ≤ lam i := h.1 i

lemma IsSlackSepPrimalFeasible.delta_nonneg (h : IsSlackSepPrimalFeasible a b lam δ) :
    0 ≤ δ := h.2.1

lemma IsSlackSepPrimalFeasible.sum_eq_one (h : IsSlackSepPrimalFeasible a b lam δ) :
    ∑ i, lam i = 1 := h.2.2.1

lemma IsSlackSepPrimalFeasible.le_add (h : IsSlackSepPrimalFeasible a b lam δ) (k : m) :
    b k ≤ (∑ i, lam i * a i k) + δ := h.2.2.2 k

/-- Primal optimality for the slack-separation LP: `(lam, δ)` is primal feasible and minimizes
`δ`. -/
@[expose]
def IsSlackSepPrimalOptimal (a : ι → (m → K)) (b : m → K) (lam : ι → K) (δ : K) : Prop :=
  IsSlackSepPrimalFeasible a b lam δ ∧
    ∀ lam' δ', IsSlackSepPrimalFeasible a b lam' δ' → δ ≤ δ'

lemma isSlackSepPrimalOptimal_def (a : ι → (m → K)) (b : m → K) (lam : ι → K) (δ : K) :
    IsSlackSepPrimalOptimal a b lam δ =
      (IsSlackSepPrimalFeasible a b lam δ ∧
        ∀ lam' δ', IsSlackSepPrimalFeasible a b lam' δ' → δ ≤ δ') :=
  rfl

@[grind =]
lemma isSlackSepPrimalOptimal_iff :
    IsSlackSepPrimalOptimal a b lam δ ↔
      IsSlackSepPrimalFeasible a b lam δ ∧
        ∀ lam' δ', IsSlackSepPrimalFeasible a b lam' δ' → δ ≤ δ' :=
  Iff.rfl

lemma IsSlackSepPrimalOptimal.isFeasible (h : IsSlackSepPrimalOptimal a b lam δ) :
    IsSlackSepPrimalFeasible a b lam δ := h.1

lemma IsSlackSepPrimalOptimal.le_of_feasible (h : IsSlackSepPrimalOptimal a b lam δ)
    {lam' : ι → K} {δ' : K} (h' : IsSlackSepPrimalFeasible a b lam' δ') :
    δ ≤ δ' := h.2 lam' δ' h'

end PrimalDefs

section DualDefs

variable [Fintype m] [Semiring K] [PartialOrder K]

/-- Dual feasibility for the slack-separation LP: `w ≥ 0`, `∑ k, w k ≤ 1`, and
`w ⬝ᵥ a i + β ≤ 0` for all `i`. -/
@[expose]
def IsSlackSepDualFeasible (a : ι → (m → K)) (w : m → K) (β : K) : Prop :=
  (∀ k, 0 ≤ w k) ∧ ∑ k, w k ≤ 1 ∧ ∀ i, w ⬝ᵥ a i + β ≤ 0

lemma isSlackSepDualFeasible_def (a : ι → (m → K)) (w : m → K) (β : K) :
    IsSlackSepDualFeasible a w β =
      ((∀ k, 0 ≤ w k) ∧ ∑ k, w k ≤ 1 ∧ ∀ i, w ⬝ᵥ a i + β ≤ 0) :=
  rfl

variable {a : ι → (m → K)} {b w : m → K} {β : K}

@[grind =]
lemma isSlackSepDualFeasible_iff :
    IsSlackSepDualFeasible a w β ↔
      (∀ k, 0 ≤ w k) ∧ ∑ k, w k ≤ 1 ∧ ∀ i, w ⬝ᵥ a i + β ≤ 0 :=
  Iff.rfl

lemma IsSlackSepDualFeasible.nonneg (h : IsSlackSepDualFeasible a w β) (k : m) :
    0 ≤ w k := h.1 k

lemma IsSlackSepDualFeasible.sum_le_one (h : IsSlackSepDualFeasible a w β) :
    ∑ k, w k ≤ 1 := h.2.1

lemma IsSlackSepDualFeasible.dotProduct_add_nonpos (h : IsSlackSepDualFeasible a w β) (i : ι) :
    w ⬝ᵥ a i + β ≤ 0 := h.2.2 i

/-- Dual optimality for the slack-separation LP: `(w, β)` is dual feasible and maximizes
`w ⬝ᵥ b + β`. -/
@[expose]
def IsSlackSepDualOptimal (a : ι → (m → K)) (b : m → K) (w : m → K) (β : K) : Prop :=
  IsSlackSepDualFeasible a w β ∧
    ∀ w' β', IsSlackSepDualFeasible a w' β' → w' ⬝ᵥ b + β' ≤ w ⬝ᵥ b + β

lemma isSlackSepDualOptimal_def (a : ι → (m → K)) (b : m → K) (w : m → K) (β : K) :
    IsSlackSepDualOptimal a b w β =
      (IsSlackSepDualFeasible a w β ∧
        ∀ w' β', IsSlackSepDualFeasible a w' β' → w' ⬝ᵥ b + β' ≤ w ⬝ᵥ b + β) :=
  rfl

@[grind =]
lemma isSlackSepDualOptimal_iff :
    IsSlackSepDualOptimal a b w β ↔
      IsSlackSepDualFeasible a w β ∧
        ∀ w' β', IsSlackSepDualFeasible a w' β' → w' ⬝ᵥ b + β' ≤ w ⬝ᵥ b + β :=
  Iff.rfl

lemma IsSlackSepDualOptimal.isFeasible (h : IsSlackSepDualOptimal a b w β) :
    IsSlackSepDualFeasible a w β := h.1

lemma IsSlackSepDualOptimal.le_of_feasible (h : IsSlackSepDualOptimal a b w β)
    {w' : m → K} {β' : K} (h' : IsSlackSepDualFeasible a w' β') :
    w' ⬝ᵥ b + β' ≤ w ⬝ᵥ b + β := h.2 w' β' h'

end DualDefs

end Definitions

/-! ### 2. Weak Duality, Strong Duality, and Separating Hyperplanes -/

section Duality

section WeakDuality

variable {K ι m : Type*} [Fintype ι] [Fintype m] [CommRing K] [PartialOrder K] [IsOrderedRing K]

/-- **Weak duality** for the slack-separation LP: `w ⬝ᵥ b + β ≤ δ` for any primal feasible
`(lam, δ)` and dual feasible `(w, β)`. -/
theorem slackSep_weak_duality {a : ι → (m → K)} {b : m → K} {lam : ι → K} {δ : K}
    {w : m → K} {β : K}
    (hp : IsSlackSepPrimalFeasible a b lam δ) (hd : IsSlackSepDualFeasible a w β) :
    w ⬝ᵥ b + β ≤ δ := by
  have h1 : w ⬝ᵥ b ≤ ∑ k, w k * ((∑ i, lam i * a i k) + δ) :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hp.le_add k) (hd.nonneg k)
  have hswap : ∑ k, w k * ((∑ i, lam i * a i k) + δ) =
      (∑ i, lam i * (w ⬝ᵥ a i)) + δ * ∑ k, w k := by
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, dotProduct, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have h2 : ∑ i, lam i * (w ⬝ᵥ a i + β) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦
      mul_nonpos_of_nonneg_of_nonpos (hp.nonneg i) (hd.dotProduct_add_nonpos i)
  have hsum_beta : ∑ i, lam i * (w ⬝ᵥ a i + β) = (∑ i, lam i * (w ⬝ᵥ a i)) + β := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
  have h3 : δ * ∑ k, w k ≤ δ := by
    calc
      δ * ∑ k, w k ≤ δ * 1 := mul_le_mul_of_nonneg_left hd.sum_le_one hp.delta_nonneg
      _ = δ := mul_one δ
  have h4 : (∑ i, lam i * (w ⬝ᵥ a i)) + β ≤ 0 := hsum_beta ▸ h2
  calc
    w ⬝ᵥ b + β ≤ ((∑ i, lam i * (w ⬝ᵥ a i)) + δ * ∑ k, w k) + β :=
      add_le_add (h1.trans_eq hswap) le_rfl
    _ = ((∑ i, lam i * (w ⬝ᵥ a i)) + β) + δ * ∑ k, w k := add_right_comm _ _ _
    _ ≤ 0 + δ := add_le_add h4 h3
    _ = δ := zero_add δ

end WeakDuality

section StrongDuality

private noncomputable def slackSepMat {K ι m : Type*} [Ring K] (a : ι → (m → K)) :
    Matrix (m ⊕ Unit ⊕ Unit) (ι ⊕ Unit) K :=
  Matrix.of fun r col ↦
    match r, col with
    | .inl k, .inl i => a i k
    | .inl _, .inr () => 1
    | .inr (.inl ()), .inl _ => 1
    | .inr (.inl ()), .inr () => 0
    | .inr (.inr ()), .inl _ => -1
    | .inr (.inr ()), .inr () => 0

private def slackSepRhs {K m : Type*} [Ring K] (b : m → K) : m ⊕ Unit ⊕ Unit → K
  | .inl k => b k
  | .inr (.inl ()) => 1
  | .inr (.inr ()) => -1

private def slackSepCost {K ι : Type*} [Zero K] [One K] : ι ⊕ Unit → K
  | .inl _ => 0
  | .inr () => 1

private lemma isIneqDualFeasible_slackSep_iff {K ι m : Type*} [Fintype m]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a : ι → (m → K)} {y : m ⊕ Unit ⊕ Unit → K} :
    LinearProgramming.IsIneqDualFeasible (slackSepMat a) slackSepCost y →
      IsSlackSepDualFeasible a (fun k ↦ y (.inl k)) (y (.inr (.inl ())) - y (.inr (.inr ()))) := by
  rw [LinearProgramming.isIneqDualFeasible_iff, isSlackSepDualFeasible_iff]
  rintro ⟨hy_le, hy_nn⟩
  refine ⟨fun k ↦ hy_nn (.inl k), ?_, fun i ↦ ?_⟩
  · have h := hy_le (.inr ())
    simpa [slackSepMat, slackSepCost, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using h
  · have h := hy_le (.inl i)
    simp only [slackSepMat, slackSepCost, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.of_apply, Fintype.sum_sum_type, Fintype.sum_unique, one_mul, neg_mul] at h
    have hdot : (fun k ↦ y (.inl k)) ⬝ᵥ a i = ∑ k : m, a i k * y (.inl k) := by
      simp [dotProduct, mul_comm]
    linarith

section PrimalFeasibility

variable {K ι m : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private lemma isIneqPrimalFeasible_slackSep_iff {a : ι → (m → K)} {b : m → K}
    {x : ι ⊕ Unit → K} :
    LinearProgramming.IsIneqPrimalFeasible (slackSepMat a) (slackSepRhs b) x ↔
      IsSlackSepPrimalFeasible a b (fun i ↦ x (.inl i)) (x (.inr ())) := by
  rw [LinearProgramming.isIneqPrimalFeasible_iff, isSlackSepPrimalFeasible_iff]
  have hmul_k (k : m) :
      (slackSepMat a *ᵥ x) (.inl k) = (∑ i, x (.inl i) * a i k) + x (.inr ()) := by
    simp [slackSepMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, mul_comm]
  have hmul_pos : (slackSepMat a *ᵥ x) (.inr (.inl ())) = ∑ i, x (.inl i) := by
    simp [slackSepMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hmul_neg : (slackSepMat a *ᵥ x) (.inr (.inr ())) = -∑ i, x (.inl i) := by
    simp [slackSepMat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.sum_neg_distrib]
  constructor
  · rintro ⟨hx_le, hx_nn⟩
    refine ⟨fun i ↦ hx_nn (.inl i), hx_nn (.inr ()), le_antisymm ?_ ?_, fun k ↦ ?_⟩
    · have := hx_le (.inr (.inr ()))
      rw [hmul_neg] at this
      exact neg_le_neg_iff.mp this
    · have := hx_le (.inr (.inl ()))
      rwa [hmul_pos] at this
    · have := hx_le (.inl k)
      rwa [hmul_k] at this
  · rintro ⟨hnn, hδ, hsum, hk⟩
    refine ⟨?_, ?_⟩
    · rintro (k | (u | u))
      · rw [hmul_k]; exact hk k
      · rw [show u = () from rfl, hmul_pos]; exact hsum.ge
      · rw [show u = () from rfl, hmul_neg, hsum]; rfl
    · rintro (i | u)
      · exact hnn i
      · rw [show u = () from rfl]; exact hδ

/-- Whenever `ι` is nonempty and `m` is finite, the slack-separation LP is primal feasible. -/
theorem exists_isSlackSepPrimalFeasible [Finite m] [Nonempty ι] (a : ι → (m → K)) (b : m → K) :
    ∃ lam : ι → K, ∃ δ : K, IsSlackSepPrimalFeasible a b lam δ := by
  classical
  let _ := Fintype.ofFinite m
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let lam : ι → K := Pi.single i₀ 1
  let δ : K := ∑ k : m, max (b k - a i₀ k) 0
  refine ⟨lam, δ, fun i ↦ ?_, Finset.sum_nonneg fun k _ ↦ le_max_right _ _, ?_, fun k ↦ ?_⟩
  · by_cases hi : i = i₀ <;> simp [lam, hi]
  · simp [lam]
  · have hsum : ∑ i : ι, lam i * a i k = a i₀ k := by
      simp [lam, Pi.single_apply]
    have hk_le : max (b k - a i₀ k) 0 ≤ δ :=
      Finset.single_le_sum (fun j _ ↦ le_max_right (b j - a i₀ j) 0) (Finset.mem_univ k)
    have hsub : b k - a i₀ k ≤ δ := (le_max_left _ _).trans hk_le
    linarith

variable [Fintype m]

/-- **Unconditional Strong Duality and Attainment for Slack Separation**: over any linearly ordered
field `K`, whenever `ι` is nonempty, both the slack-separation primal LP and its dual attain
optimality with equal objective value `w ⬝ᵥ b + β = δ ≥ 0`. -/
theorem exists_isSlackSepPrimalOptimal_and_isSlackSepDualOptimal [Nonempty ι]
    (a : ι → (m → K)) (b : m → K) :
    ∃ (lam : ι → K) (δ : K) (w : m → K) (β : K),
      IsSlackSepPrimalOptimal a b lam δ ∧
      IsSlackSepDualOptimal a b w β ∧
      w ⬝ᵥ b + β = δ ∧ 0 ≤ δ := by
  obtain ⟨lam₀, δ₀, hfeas₀⟩ := exists_isSlackSepPrimalFeasible a b
  have hP : ∃ x : ι ⊕ Unit → K,
      LinearProgramming.IsIneqPrimalFeasible (slackSepMat a) (slackSepRhs b) x :=
    ⟨Sum.elim lam₀ (fun _ ↦ δ₀), isIneqPrimalFeasible_slackSep_iff.mpr hfeas₀⟩
  have hbdd : BddBelow ((slackSepCost ⬝ᵥ ·) ''
      {x : ι ⊕ Unit → K |
        LinearProgramming.IsIneqPrimalFeasible (slackSepMat a) (slackSepRhs b) x}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx' := isIneqPrimalFeasible_slackSep_iff.mp hx
    have hcost : slackSepCost ⬝ᵥ x = x (.inr ()) := by
      simp [slackSepCost, dotProduct, Fintype.sum_sum_type]
    change 0 ≤ slackSepCost ⬝ᵥ x
    rw [hcost]
    exact hx'.delta_nonneg
  obtain ⟨x, y, hx_opt, hy_opt, hEq⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hP hbdd
  let lam : ι → K := fun i ↦ x (.inl i)
  let δ : K := x (.inr ())
  let w : m → K := fun k ↦ y (.inl k)
  let β : K := y (.inr (.inl ())) - y (.inr (.inr ()))
  have hp_feas : IsSlackSepPrimalFeasible a b lam δ :=
    isIneqPrimalFeasible_slackSep_iff.mp hx_opt.isIneqPrimalFeasible
  have hd_feas : IsSlackSepDualFeasible a w β :=
    isIneqDualFeasible_slackSep_iff hy_opt.isIneqDualFeasible
  have hcost_eq : slackSepCost ⬝ᵥ x = δ := by
    simp [δ, slackSepCost, dotProduct, Fintype.sum_sum_type]
  have hrhs_eq : slackSepRhs b ⬝ᵥ y = w ⬝ᵥ b + β := by
    simp only [slackSepRhs, w, β, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique, one_mul,
      neg_mul]
    have hcomm : ∑ k, b k * y (.inl k) = ∑ k, y (.inl k) * b k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  have hgap : w ⬝ᵥ b + β = δ := by rw [← hrhs_eq, ← hEq, hcost_eq]
  refine ⟨lam, δ, w, β, ⟨hp_feas, fun lam' δ' h' ↦ ?_⟩, ⟨hd_feas, fun w' β' h' ↦ ?_⟩,
    hgap, hp_feas.delta_nonneg⟩
  · exact hgap.symm.trans_le (slackSep_weak_duality h' hd_feas)
  · exact (slackSep_weak_duality hp_feas h').trans_eq hgap.symm

end PrimalFeasibility

section Membership

variable {K ι m : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Over any linearly ordered field `K`, a point lies in `convexHull K (Set.range a)` for a
finite family `a : ι → E` iff it is a nonnegative convex combination indexed by `ι`. -/
theorem mem_convexHull_range_iff_exists_weights {E : Type*} [AddCommGroup E]
    [Module K E] {a : ι → E} {y : E} :
    y ∈ convexHull K (Set.range a) ↔
      ∃ lam : ι → K, (∀ i, 0 ≤ lam i) ∧ ∑ i, lam i = 1 ∧ ∑ i, lam i • a i = y := by
  constructor
  · intro hy
    rw [convexHull_range_eq_exists_affineCombination] at hy
    obtain ⟨s, w, hw_nn, hw_sum, hy_eq⟩ := hy
    classical
    let lam : ι → K := fun i ↦ if i ∈ s then w i else 0
    refine ⟨lam, fun i ↦ ?_, ?_, ?_⟩
    · dsimp only [lam]
      split_ifs with hi
      · exact hw_nn i hi
      · exact le_rfl
    · calc
        ∑ i, lam i = ∑ i ∈ s, w i := by
          rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [lam, hi])]
          exact Finset.sum_congr rfl fun i hi ↦ by simp [lam, hi]
        _ = 1 := hw_sum
    · rw [← hy_eq, s.affineCombination_eq_linear_combination a w hw_sum]
      rw [← Finset.sum_subset (Finset.subset_univ s) (fun i _ hi ↦ by simp [lam, hi])]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [lam, hi]
  · rintro ⟨lam, hlam_nn, hlam_sum, rfl⟩
    have hcm : (Finset.univ : Finset ι).centerMass lam a = ∑ i, lam i • a i :=
      Finset.univ.centerMass_eq_of_sum_1 a hlam_sum
    rw [← hcm]
    exact Finset.centerMass_mem_convexHull _ (fun i _ ↦ hlam_nn i)
      (by rw [hlam_sum]; exact zero_lt_one) (fun i _ ↦ Set.mem_range_self i)

/-- A point `b` lies in `freeDisposabilityHull K (Set.range a)` iff `(lam, 0)` is primal feasible
in the slack-separation LP for some `lam`. -/
theorem mem_freeDisposabilityHull_range_iff_exists_zero
    {a : ι → (m → K)} {b : m → K} :
    b ∈ freeDisposabilityHull K (Set.range a) ↔
      ∃ lam : ι → K, IsSlackSepPrimalFeasible a b lam 0 := by
  simp only [mem_freeDisposabilityHull_iff, mem_convexHull_range_iff_exists_weights,
    isSlackSepPrimalFeasible_iff, le_refl, add_zero, true_and]
  constructor
  · rintro ⟨y, ⟨lam, hnn, hsum, hy_eq⟩, hby⟩
    refine ⟨lam, hnn, hsum, fun k ↦ ?_⟩
    have h := hby k
    rw [← hy_eq, Finset.sum_apply] at h
    simpa only [Pi.smul_apply, smul_eq_mul] using h
  · rintro ⟨lam, hnn, hsum, hle⟩
    refine ⟨∑ i, lam i • a i, ⟨lam, hnn, hsum, rfl⟩, fun k ↦ ?_⟩
    rw [Finset.sum_apply]
    simpa only [Pi.smul_apply, smul_eq_mul] using hle k

/-- **Zero-Separation Membership Criterion**: at any primal optimal `(lam, δ)`, `δ = 0` iff
`b ∈ freeDisposabilityHull K (Set.range a)`. -/
theorem IsSlackSepPrimalOptimal.eq_zero_iff_mem_freeDisposabilityHull
    {a : ι → (m → K)} {b : m → K} {lam : ι → K} {δ : K}
    (hopt : IsSlackSepPrimalOptimal a b lam δ) :
    δ = 0 ↔ b ∈ freeDisposabilityHull K (Set.range a) := by
  rw [mem_freeDisposabilityHull_range_iff_exists_zero]
  constructor
  · intro h0
    subst h0
    exact ⟨lam, hopt.isFeasible⟩
  · rintro ⟨lam', h0⟩
    exact le_antisymm (hopt.le_of_feasible h0) hopt.isFeasible.delta_nonneg

/-- **Positive-Separation Exterior Criterion**: at any primal optimal `(lam, δ)`, `0 < δ` iff
`b ∉ freeDisposabilityHull K (Set.range a)`. -/
theorem IsSlackSepPrimalOptimal.pos_iff_notMem_freeDisposabilityHull
    {a : ι → (m → K)} {b : m → K} {lam : ι → K} {δ : K}
    (hopt : IsSlackSepPrimalOptimal a b lam δ) :
    0 < δ ↔ b ∉ freeDisposabilityHull K (Set.range a) := by
  rw [← hopt.eq_zero_iff_mem_freeDisposabilityHull]
  exact ⟨fun h h0 ↦ h.ne' h0, fun h ↦ hopt.isFeasible.delta_nonneg.lt_of_ne' h⟩

end Membership

section StrictSeparation

variable {K ι m : Type*} [Finite ι] [Fintype m] [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Strict Separating Hyperplane from Dual Optimality**: whenever `b ∉ freeDisposabilityHull K
(Set.range a)` and `(w, β)` is dual optimal for the slack-separation LP, `0 ≤ w`, `w ≠ 0`,
`∑ k, w k = 1`, and `w ⬝ᵥ z ≤ -β < w ⬝ᵥ b` for every `z ∈ freeDisposabilityHull K (Set.range a)`.
-/
theorem IsSlackSepDualOptimal.separates_of_notMem [Nonempty ι]
    {a : ι → (m → K)} {b : m → K} {w : m → K} {β : K}
    (hb : b ∉ freeDisposabilityHull K (Set.range a))
    (hd : IsSlackSepDualOptimal a b w β) :
    (∀ k, 0 ≤ w k) ∧ w ≠ 0 ∧ ∑ k, w k = 1 ∧
      (∀ z ∈ freeDisposabilityHull K (Set.range a), w ⬝ᵥ z ≤ -β) ∧ -β < w ⬝ᵥ b := by
  let _ := Fintype.ofFinite ι
  obtain ⟨lam₀, δ₀, w₀, β₀, hp₀, hd₀, hgap, _⟩ :=
    exists_isSlackSepPrimalOptimal_and_isSlackSepDualOptimal a b
  have hδ_pos : 0 < δ₀ := hp₀.pos_iff_notMem_freeDisposabilityHull.mpr hb
  have hobj_eq : w ⬝ᵥ b + β = δ₀ :=
    le_antisymm ((slackSep_weak_duality hp₀.isFeasible hd.isFeasible).trans_eq rfl)
      ((hgap ▸ hd.le_of_feasible hd₀.isFeasible))
  have hsep_b : -β < w ⬝ᵥ b := by linarith
  have hsep_hull : ∀ z ∈ freeDisposabilityHull K (Set.range a), w ⬝ᵥ z ≤ -β := by
    intro z hz
    obtain ⟨lam, hfeas⟩ := mem_freeDisposabilityHull_range_iff_exists_zero.mp hz
    have hweak := slackSep_weak_duality hfeas hd.isFeasible
    linarith
  have hw_ne : w ≠ 0 := by
    intro hw0
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h0 := hsep_hull (a i₀) (mem_freeDisposabilityHull_of_mem (Set.mem_range_self i₀))
    simp only [hw0, zero_dotProduct] at h0 hsep_b
    linarith
  have hw_sum_pos : 0 < ∑ k, w k := by
    by_contra hle
    have hsum0 : ∑ k, w k = 0 := le_antisymm (not_lt.mp hle)
      (Finset.sum_nonneg fun k _ ↦ hd.isFeasible.nonneg k)
    have hall0 : ∀ k, w k = 0 := fun k ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hd.isFeasible.nonneg j).mp hsum0 k
        (Finset.mem_univ k)
    exact hw_ne (funext hall0)
  have hw_sum_eq : ∑ k, w k = 1 := by
    by_contra hne
    have hlt : ∑ k, w k < 1 := lt_of_le_of_ne hd.isFeasible.sum_le_one hne
    let s : K := ∑ k, w k
    have hs_pos : 0 < s := hw_sum_pos
    have hs_lt : s < 1 := hlt
    let w' : m → K := fun k ↦ w k / s
    let β' : K := β / s
    have hd' : IsSlackSepDualFeasible a w' β' := by
      refine ⟨fun k ↦ div_nonneg (hd.isFeasible.nonneg k) hs_pos.le, ?_, fun i ↦ ?_⟩
      · have : ∑ k, w k / s = (∑ k, w k) / s := (Finset.sum_div Finset.univ w s).symm
        rw [this, div_self hs_pos.ne']
      · have hdot : w' ⬝ᵥ a i = (w ⬝ᵥ a i) / s := by
          simp only [dotProduct, w', div_mul_eq_mul_div, ← Finset.sum_div]
        rw [hdot, ← add_div]
        exact div_nonpos_of_nonpos_of_nonneg (hd.isFeasible.dotProduct_add_nonpos i) hs_pos.le
    have hle_opt := hd.le_of_feasible hd'
    have hdot_b : w' ⬝ᵥ b = (w ⬝ᵥ b) / s := by
      simp only [dotProduct, w', div_mul_eq_mul_div, ← Finset.sum_div]
    rw [hdot_b, ← add_div, div_le_iff₀ hs_pos] at hle_opt
    have hstrict : (w ⬝ᵥ b + β) * s < w ⬝ᵥ b + β :=
      mul_lt_of_lt_one_right (hobj_eq ▸ hδ_pos) hs_lt
    exact absurd hle_opt hstrict.not_ge
  exact ⟨hd.isFeasible.nonneg, hw_ne, hw_sum_eq, hsep_hull, hsep_b⟩

end StrictSeparation

end StrongDuality

end Duality

/-! ### 3. Hyperplane Translation Frame Discovery -/

section HyperplaneTranslation

variable {K m κ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [LinearOrder m] [WellFoundedLT m] [Finite κ]

/-- **Hyperplane Translation Frame Discovery**: given a finite family `a : κ → (m → K)`,
a nonempty partial subset `F : Finset κ`, an exterior point `a j₀ ∉ vrs(a(F))`, and a dual
optimal pair `(w, β)` for `(F, a j₀)`, choosing `j*` to maximize `w ⬝ᵥ a j` over all `j : κ`
with lexicographic tie-breaking guarantees that `a j*` is an extreme point of the full hull
`vrs(range a)` and lies strictly outside `vrs(a(F))` (hence `j* ∉ F`). -/
theorem exists_hyperplane_translation_extremePoint [Fintype m]
    {a : κ → (m → K)} {F : Finset κ} {j₀ : κ} {w : m → K} {β : K}
    (hF : F.Nonempty)
    (hb : a j₀ ∉ freeDisposabilityHull K (a '' (F : Set κ)))
    (hd : IsSlackSepDualOptimal (fun i : F ↦ a i.val) (a j₀) w β) :
    ∃ jStar : κ,
      jStar ∉ F ∧
      a jStar ∉ freeDisposabilityHull K (a '' (F : Set κ)) ∧
      a jStar ∈ extremePoints K (freeDisposabilityHull K (Set.range a)) ∧
      (∀ j, w ⬝ᵥ a j ≤ w ⬝ᵥ a jStar) ∧
      (∀ j, w ⬝ᵥ a j = w ⬝ᵥ a jStar → toLex (a j) ≤ toLex (a jStar)) := by
  classical
  let _ := Fintype.ofFinite κ
  have : Nonempty F := hF.to_subtype
  have hrange : Set.range (fun i : F ↦ a i.val) = a '' (F : Set κ) := by
    ext x; simp
  have hb' : a j₀ ∉ freeDisposabilityHull K (Set.range fun i : F ↦ a i.val) := by
    rwa [hrange]
  obtain ⟨hw_nn, -, -, hsep_hull, hsep_b⟩ := hd.separates_of_notMem hb'
  have hS_ne : (Finset.univ.image a : Finset (m → K)).Nonempty :=
    ⟨a j₀, Finset.mem_image_of_mem a (Finset.mem_univ j₀)⟩
  let M : K := (Finset.univ.image a).sup' hS_ne (fun x ↦ w ⬝ᵥ x)
  let T : Finset (m → K) := (Finset.univ.image a).filter (fun x ↦ w ⬝ᵥ x = M)
  have hT_ne : T.Nonempty := by
    obtain ⟨x₀, hx₀, hx₀_eq⟩ := Finset.exists_mem_eq_sup' hS_ne (fun x ↦ w ⬝ᵥ x)
    exact ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hx₀_eq.symm⟩⟩
  let xStar : m → K := ofLex (T.sup' hT_ne toLex)
  have hxStar_mem : xStar ∈ T := by
    obtain ⟨y, hyT, hy_eq⟩ := Finset.exists_mem_eq_sup' hT_ne toLex
    have hy_val : ofLex (T.sup' hT_ne toLex) = y := by
      simpa only [ofLex_toLex] using congrArg ofLex hy_eq
    change ofLex (T.sup' hT_ne toLex) ∈ T
    rwa [hy_val]
  have hxStar_img : xStar ∈ Finset.univ.image a := (Finset.mem_filter.mp hxStar_mem).1
  obtain ⟨jStar, -, hjStar_eq⟩ := Finset.mem_image.mp hxStar_img
  have hmax_all : ∀ y ∈ Set.range a, w ⬝ᵥ y ≤ w ⬝ᵥ xStar := by
    rintro y ⟨j, rfl⟩
    have hy_le : w ⬝ᵥ a j ≤ M :=
      Finset.le_sup' (fun x ↦ w ⬝ᵥ x) (Finset.mem_image_of_mem a (Finset.mem_univ j))
    exact hy_le.trans_eq (Finset.mem_filter.mp hxStar_mem).2.symm
  have hlex_all : ∀ y ∈ Set.range a, w ⬝ᵥ y = w ⬝ᵥ xStar → toLex y ≤ toLex xStar := by
    rintro y ⟨j, rfl⟩ hy_eq
    have hy_T : a j ∈ T := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem a (Finset.mem_univ j), ?_⟩
      exact hy_eq.trans (Finset.mem_filter.mp hxStar_mem).2
    exact Finset.le_sup' (f := toLex) hy_T
  have hxStar_ext : xStar ∈ extremePoints K (freeDisposabilityHull K (Set.range a)) :=
    lexMax_mem_extremePoints_freeDisposabilityHull (Set.finite_range a) hw_nn
      (hjStar_eq ▸ Set.mem_range_self jStar) hmax_all hlex_all
  have hxStar_not_hull : xStar ∉ freeDisposabilityHull K (a '' (F : Set κ)) := by
    intro hmem
    have hmem' : xStar ∈ freeDisposabilityHull K (Set.range fun i : F ↦ a i.val) := by
      rwa [hrange]
    have hle1 : w ⬝ᵥ xStar ≤ -β := hsep_hull xStar hmem'
    have hle2 : w ⬝ᵥ a j₀ ≤ w ⬝ᵥ xStar := hmax_all (a j₀) (Set.mem_range_self j₀)
    linarith
  have hjStar_not_F : jStar ∉ F := fun hjF ↦
    hxStar_not_hull (hjStar_eq ▸ mem_freeDisposabilityHull_of_mem (Set.mem_image_of_mem a hjF))
  refine ⟨jStar, hjStar_not_F, hjStar_eq ▸ hxStar_not_hull, hjStar_eq ▸ hxStar_ext, ?_, ?_⟩
  · intro j; rw [hjStar_eq]; exact hmax_all (a j) (Set.mem_range_self j)
  · intro j heq; rw [hjStar_eq]; exact hlex_all (a j) (Set.mem_range_self j) (by rwa [← hjStar_eq])

/-- Existence of a new extreme-point index outside `F` directly from `a j₀ ∉ vrs(a(F))`,
discharging the separating-hyperplane construction internally via LP strong duality. -/
theorem exists_new_frame_point_of_notMem_hull [Finite m]
    {a : κ → (m → K)} {F : Finset κ} {j₀ : κ}
    (hF : F.Nonempty)
    (hb : a j₀ ∉ freeDisposabilityHull K (a '' (F : Set κ))) :
    ∃ jStar : κ,
      jStar ∉ F ∧
      a jStar ∉ freeDisposabilityHull K (a '' (F : Set κ)) ∧
      a jStar ∈ extremePoints K (freeDisposabilityHull K (Set.range a)) := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite κ
  have : Nonempty F := hF.to_subtype
  obtain ⟨_, _, w, β, _, hd, _, _⟩ :=
    exists_isSlackSepPrimalOptimal_and_isSlackSepDualOptimal (fun i : F ↦ a i.val) (a j₀)
  obtain ⟨jStar, hjStar_not_F, hjStar_not_hull, hjStar_ext, _, _⟩ :=
    exists_hyperplane_translation_extremePoint hF hb hd
  exact ⟨jStar, hjStar_not_F, hjStar_not_hull, hjStar_ext⟩

end HyperplaneTranslation

/-! ### 4. Rational Separation and Tie-Breaking Sharpness Witnesses -/

section Witnesses

/- Concrete `Fin 2 → ℚ` witness demonstrating positive separation (`δ* > 0`) and strict dual
hyperplane separation for `(2, 2)` outside `freeDisposabilityHull ℚ {![2, 1], ![1, 2]}`. -/
example :
    let a : Fin 2 → (Fin 2 → ℚ) := ![ ![2, 1], ![1, 2] ]
    let b : Fin 2 → ℚ := ![2, 2]
    ∃ w : Fin 2 → ℚ, ∃ β : ℚ,
      IsSlackSepDualOptimal a b w β ∧
      (∀ z ∈ freeDisposabilityHull ℚ (Set.range a), w ⬝ᵥ z ≤ -β) ∧
      -β < w ⬝ᵥ b := by
  intro a b
  obtain ⟨_, _, w, β, _, hd, _, _⟩ :=
    exists_isSlackSepPrimalOptimal_and_isSlackSepDualOptimal a b
  have hb : b ∉ freeDisposabilityHull ℚ (Set.range a) := by
    intro hmem
    obtain ⟨y, hy, hle⟩ := mem_freeDisposabilityHull_iff.mp hmem
    have hconv : convexHull ℚ (Set.range a) ⊆ {u : Fin 2 → ℚ | u 0 + u 1 ≤ 3} := by
      let f : (Fin 2 → ℚ) →ₗ[ℚ] ℚ :=
        LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 0 +
          LinearMap.proj (R := ℚ) (φ := fun _ : Fin 2 ↦ ℚ) 1
      refine convexHull_min ?_ ((convex_Iic (3 : ℚ)).linear_preimage f)
      rintro z ⟨i, rfl⟩
      fin_cases i <;> norm_num [a, f]
    have hy_sum := hconv hy
    have hb0 : 2 ≤ y 0 := by simpa [b] using hle 0
    have hb1 : 2 ≤ y 1 := by simpa [b] using hle 1
    simp only [Set.mem_ofPred_eq] at hy_sum
    linarith
  obtain ⟨_, _, _, hsep_hull, hsep_b⟩ := hd.separates_of_notMem hb
  exact ⟨w, β, hd, hsep_hull, hsep_b⟩

/-- Tie-breaking sharpness example in `Fin 2 → ℝ`: when the dual normal `w = ![0, 1]` vanishes on
coordinate `0`, both `![1, 2]` and the dominated point `![0.5, 2]` maximize `w ⬝ᵥ ·` over
`planarFrameExample`, yet `![0.5, 2]` is not an extreme point while the lexicographic maximizer
`![1, 2]` is extreme. -/
theorem exists_tieBreak_dominated_maximizer_fin2 :
    let w : Fin 2 → ℝ := ![0, 1]
    (∀ y ∈ planarFrameExample, w ⬝ᵥ y ≤ w ⬝ᵥ ![(0.5 : ℝ), 2]) ∧
    (![(0.5 : ℝ), 2] ∈ planarFrameExample ∧
      ![(0.5 : ℝ), 2] ∉ extremePoints ℝ (freeDisposabilityHull ℝ planarFrameExample)) ∧
    (∀ y ∈ planarFrameExample, w ⬝ᵥ y = w ⬝ᵥ ![(1 : ℝ), 2] →
      toLex y ≤ toLex ![(1 : ℝ), 2]) ∧
    ![(1 : ℝ), 2] ∈ extremePoints ℝ (freeDisposabilityHull ℝ planarFrameExample) := by
  intro w
  have hw_dot (u : Fin 2 → ℝ) : w ⬝ᵥ u = u 1 := by
    simp [w, dotProduct, Fin.sum_univ_two]
  have hmax : ∀ y ∈ planarFrameExample, w ⬝ᵥ y ≤ w ⬝ᵥ ![(0.5 : ℝ), 2] := by
    rintro y (rfl | rfl | rfl | rfl) <;> norm_num [hw_dot]
  have hlex : ∀ y ∈ planarFrameExample, w ⬝ᵥ y = w ⬝ᵥ ![(1 : ℝ), 2] →
      toLex y ≤ toLex ![(1 : ℝ), 2] := by
    rintro y (rfl | rfl | rfl | rfl) hy_eq
    · norm_num [hw_dot] at hy_eq
    · exact le_rfl
    · refine Pi.toLex_monotone ?_
      intro i; fin_cases i <;> norm_num
    · norm_num [hw_dot] at hy_eq
  refine ⟨hmax, ⟨Or.inr (Or.inr (Or.inl rfl)),
      dominated_mem_frontier_notMem_extremePoints_planarFrameExample.2⟩, hlex, ?_⟩
  exact lexMax_mem_extremePoints_freeDisposabilityHull planarFrameExample_finite
    (fun k ↦ by fin_cases k <;> norm_num [w])
    (Or.inr (Or.inl rfl))
    (fun y hy ↦ by simpa [hw_dot] using hmax y hy)
    hlex

end Witnesses

end PaperLib.Convex
