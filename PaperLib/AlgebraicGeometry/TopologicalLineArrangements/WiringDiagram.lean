module

public import PaperLib.AlgebraicGeometry.TopologicalLineArrangements.Pseudoline

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.MetricSpace.Basic

/-!
# Projective Wiring Diagrams and Piecewise-Linear Wire Functions

This module formalizes combinatorial projective wiring diagrams on `Fin n` (supporting parallel
asymptotic slope classes and arbitrary multi-wire crossings via contiguous interval reversals) and
constructs their compactly-supported piecewise-linear wire height functions
$f_i : \mathbb{R} \to \mathbb{R}$, establishing global disjointness of parallel wires and unique
midpoint intersections for crossing wires.

## Main declarations

- `LineArrangement.reverseIntervalPerm`: involutive permutation of `Fin n` reversing a contiguous
  discrete interval `[l, r]`.
- `LineArrangement.stepPermAux`, `LineArrangement.WiringDiagram`,
  `LineArrangement.WiringDiagram.permAt`, `LineArrangement.WiringDiagram.inEvent`: combinatorial
  specification of a projective wiring diagram with antitone integer slopes, contiguous
  interval-reversal events, parallel disjointness, and unique pairwise crossings for non-parallel
  wires.
- `LineArrangement.wireOffset`, `LineArrangement.WiringDiagram.wireDelta`,
  `LineArrangement.WiringDiagram.wireFun`: asymptotic separation offsets, compactly-supported
  piecewise-linear perturbations, and wire height functions.
- `LineArrangement.WiringDiagram.wireFun_lt_of_parallel`,
  `LineArrangement.WiringDiagram.wireFun_eq_iff_of_not_parallel`: global separation of parallel
  wires and exact midpoint intersection characterization for non-parallel wires.
- `LineArrangement.triangleWiringDiagram`,
  `LineArrangement.wireFun_triangleWiringDiagram_eq_iff`: concrete `2`-wire witness.

## References

* Lamar Chidiac, Winfried Hochstättler, *Independent Hyperplanes in Oriented Paving Matroids*,
  arXiv:2101.12290 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace LineArrangement

section IntervalReversal

/-- Involutive permutation of `Fin n` reversing the contiguous interval `[l, r]` (`r < n`) and
fixing all indices outside `[l, r]`. -/
def reverseIntervalPerm {n : ℕ} (l r : ℕ) (hr : r < n) : Equiv.Perm (Fin n) :=
  let f : Fin n → Fin n := fun p ↦
    if hp : l ≤ p.val ∧ p.val ≤ r then ⟨l + r - p.val, by omega⟩ else p
  have hf : ∀ p : Fin n, f (f p) = p := fun p ↦ by
    dsimp only [f]
    by_cases hp : l ≤ p.val ∧ p.val ≤ r
    · obtain ⟨hl, hpr⟩ := hp
      have hp' : l ≤ l + r - p.val ∧ l + r - p.val ≤ r := ⟨by omega, by omega⟩
      simp only [hl, hpr, hp'.1, hp'.2, and_self, ↓reduceDIte]
      exact Fin.ext (by dsimp only; omega)
    · simp only [hp, ↓reduceDIte]
  { toFun := f
    invFun := f
    left_inv := hf
    right_inv := hf }

/-- Evaluation of `LineArrangement.reverseIntervalPerm` inside `[l, r]`. -/
lemma reverseIntervalPerm_apply_of_mem {n : ℕ} {l r : ℕ} (hr : r < n) {p : Fin n}
    (hl : l ≤ p.val) (hpr : p.val ≤ r) :
    (reverseIntervalPerm l r hr p).val = l + r - p.val := by
  change (if hp : l ≤ p.val ∧ p.val ≤ r then (⟨l + r - p.val, _⟩ : Fin n) else p).val = _
  simp only [hl, hpr, and_self, ↓reduceDIte]

/-- Evaluation of `LineArrangement.reverseIntervalPerm` outside `[l, r]`. -/
lemma reverseIntervalPerm_apply_of_not_mem {n : ℕ} {l r : ℕ} (hr : r < n) {p : Fin n}
    (hp : ¬ (l ≤ p.val ∧ p.val ≤ r)) :
    reverseIntervalPerm l r hr p = p := by
  change (if h : l ≤ p.val ∧ p.val ≤ r then (⟨l + r - p.val, _⟩ : Fin n) else p) = p
  simp only [hp, ↓reduceDIte]

lemma reverseIntervalPerm_lt_iff_of_not_both {n : ℕ} {l r : ℕ} (hr : r < n)
    {p q : Fin n} (hnot : ¬ ((l ≤ p.val ∧ p.val ≤ r) ∧ (l ≤ q.val ∧ q.val ≤ r))) :
    reverseIntervalPerm l r hr p < reverseIntervalPerm l r hr q ↔ p < q := by
  simp only [Fin.lt_def]
  by_cases hp : l ≤ p.val ∧ p.val ≤ r <;> by_cases hq : l ≤ q.val ∧ q.val ≤ r
  · exact False.elim (hnot ⟨hp, hq⟩)
  · rw [reverseIntervalPerm_apply_of_mem hr hp.1 hp.2, reverseIntervalPerm_apply_of_not_mem hr hq]
    omega
  · rw [reverseIntervalPerm_apply_of_not_mem hr hp, reverseIntervalPerm_apply_of_mem hr hq.1 hq.2]
    omega
  · rw [reverseIntervalPerm_apply_of_not_mem hr hp, reverseIntervalPerm_apply_of_not_mem hr hq]

lemma reverseIntervalPerm_lt_iff_of_both {n : ℕ} {l r : ℕ} (hr : r < n)
    {p q : Fin n} (hp : l ≤ p.val ∧ p.val ≤ r) (hq : l ≤ q.val ∧ q.val ≤ r) :
    reverseIntervalPerm l r hr p < reverseIntervalPerm l r hr q ↔ q < p := by
  simp only [Fin.lt_def, reverseIntervalPerm_apply_of_mem hr hp.1 hp.2,
    reverseIntervalPerm_apply_of_mem hr hq.1 hq.2]
  omega

end IntervalReversal

section WiringDiagram

/-- Auxiliary recursion computing the cumulative wire slot permutation after `k` interval-reversal
events `[leftIdx t, rightIdx t]`. -/
@[expose] def stepPermAux {n numEvents : ℕ}
    (leftIdx rightIdx : Fin numEvents → ℕ)
    (rightIdx_lt : ∀ t : Fin numEvents, rightIdx t < n) : ℕ → Equiv.Perm (Fin n)
  | 0 => 1
  | k + 1 =>
    if hk : k < numEvents then
      (stepPermAux leftIdx rightIdx rightIdx_lt k).trans
        (reverseIntervalPerm (leftIdx ⟨k, hk⟩) (rightIdx ⟨k, hk⟩) (rightIdx_lt ⟨k, hk⟩))
    else
      stepPermAux leftIdx rightIdx rightIdx_lt k

lemma stepPermAux_succ_of_lt {n numEvents : ℕ}
    (leftIdx rightIdx : Fin numEvents → ℕ)
    (rightIdx_lt : ∀ t : Fin numEvents, rightIdx t < n)
    {k : ℕ} (hk : k < numEvents) :
    stepPermAux leftIdx rightIdx rightIdx_lt (k + 1) =
      (stepPermAux leftIdx rightIdx rightIdx_lt k).trans
        (reverseIntervalPerm (leftIdx ⟨k, hk⟩) (rightIdx ⟨k, hk⟩) (rightIdx_lt ⟨k, hk⟩)) := by
  simp [stepPermAux, hk]

/-- A *projective wiring diagram* on `Fin n` (`2 ≤ n`), representing `n` $x$-monotone wires with
antitone asymptotic integer slopes `slope : Fin n → ℤ` (plus the projective line at infinity) and a
positive sequence of `numEvents` contiguous interval-reversal crossings `[leftIdx t, rightIdx t]`
such that parallel wires never cross and every pair of wires with distinct slopes crosses in a
unique event. -/
structure WiringDiagram (n : ℕ) where
  /-- At least two affine wires (so at least three projective pseudolines including infinity). -/
  two_le : 2 ≤ n
  /-- Asymptotic integer slope assigned to each wire in initial bottom-to-top order. -/
  slope : Fin n → ℤ
  /-- Initial bottom-to-top wire order has antitone asymptotic slopes. -/
  slope_antitone : Antitone slope
  /-- Number of affine crossing events. -/
  numEvents : ℕ
  /-- Positivity of the number of affine crossing events. -/
  pos_numEvents : 0 < numEvents
  /-- Lower vertical slot index of event `t`. -/
  leftIdx : Fin numEvents → ℕ
  /-- Upper vertical slot index of event `t`. -/
  rightIdx : Fin numEvents → ℕ
  /-- Every event reverses at least two wires (`leftIdx t < rightIdx t`). -/
  lt_idx : ∀ t : Fin numEvents, leftIdx t < rightIdx t
  /-- Upper slot index lies within `Fin n`. -/
  rightIdx_lt : ∀ t : Fin numEvents, rightIdx t < n
  /-- Distinct wires of equal asymptotic slope never participate in the same event. -/
  parallel_disjoint : ∀ (t : Fin numEvents) (i j : Fin n),
    slope i = slope j →
    (leftIdx t ≤ ((stepPermAux leftIdx rightIdx rightIdx_lt t.val) i).val ∧
      ((stepPermAux leftIdx rightIdx rightIdx_lt t.val) i).val ≤ rightIdx t) →
    (leftIdx t ≤ ((stepPermAux leftIdx rightIdx rightIdx_lt t.val) j).val ∧
      ((stepPermAux leftIdx rightIdx rightIdx_lt t.val) j).val ≤ rightIdx t) →
    i = j
  /-- Every pair of wires with distinct asymptotic slopes participates together in a unique
  crossing event. -/
  existsUnique_crossing : ∀ (i j : Fin n), slope i ≠ slope j →
    ∃! t : Fin numEvents,
      (leftIdx t ≤ ((stepPermAux leftIdx rightIdx rightIdx_lt t.val) i).val ∧
        ((stepPermAux leftIdx rightIdx rightIdx_lt t.val) i).val ≤ rightIdx t) ∧
      (leftIdx t ≤ ((stepPermAux leftIdx rightIdx rightIdx_lt t.val) j).val ∧
        ((stepPermAux leftIdx rightIdx rightIdx_lt t.val) j).val ≤ rightIdx t)

/-- Strictly increasing offset in `(0, 1 / 2)` separating parallel wires asymptotically. -/
noncomputable def wireOffset (n : ℕ) (i : Fin n) : ℝ :=
  ((i.val : ℝ) + 1) / (2 * ((n : ℝ) + 1))

lemma wireOffset_pos {n : ℕ} (i : Fin n) : 0 < wireOffset n i := by
  unfold wireOffset; positivity

lemma wireOffset_lt_half {n : ℕ} (i : Fin n) : wireOffset n i < 1 / 2 := by
  unfold wireOffset
  have hden : 0 < (2 : ℝ) * ((n : ℝ) + 1) := by positivity
  rw [div_lt_div_iff₀ hden two_pos]
  have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
  linarith

lemma wireOffset_strictMono (n : ℕ) : StrictMono (wireOffset n) := by
  intro i j hij
  unfold wireOffset
  apply div_lt_div_of_pos_right _ (by positivity)
  have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  linarith

namespace WiringDiagram

variable {n : ℕ} (W : WiringDiagram n)

/-- Vertical slot permutation of the `n` wires immediately before step `k`. -/
@[expose] def permAt (k : ℕ) : Equiv.Perm (Fin n) :=
  stepPermAux W.leftIdx W.rightIdx W.rightIdx_lt k

@[simp]
lemma permAt_zero : W.permAt 0 = 1 := rfl

lemma permAt_succ_of_lt {k : ℕ} (hk : k < W.numEvents) :
    W.permAt (k + 1) =
      (W.permAt k).trans
        (reverseIntervalPerm (W.leftIdx ⟨k, hk⟩) (W.rightIdx ⟨k, hk⟩) (W.rightIdx_lt ⟨k, hk⟩)) := by
  simp [permAt, stepPermAux, hk]

/-- Predicate asserting that wire `i` participates in crossing event `t`. -/
@[expose] def inEvent (t : Fin W.numEvents) (i : Fin n) : Prop :=
  W.leftIdx t ≤ (W.permAt t.val i).val ∧ (W.permAt t.val i).val ≤ W.rightIdx t

lemma inEvent_iff (t : Fin W.numEvents) (i : Fin n) :
    W.inEvent t i ↔
      W.leftIdx t ≤ (W.permAt t.val i).val ∧ (W.permAt t.val i).val ≤ W.rightIdx t :=
  Iff.rfl

lemma permAt_succ_val_of_inEvent {t : Fin W.numEvents} {u : Fin n} (hu : W.inEvent t u) :
    (W.permAt (t.val + 1) u).val = W.leftIdx t + W.rightIdx t - (W.permAt t.val u).val := by
  rw [W.permAt_succ_of_lt t.isLt]
  exact reverseIntervalPerm_apply_of_mem (W.rightIdx_lt t) hu.1 hu.2

lemma permAt_lt_of_parallel {i j : Fin n} (hij : i < j) (hsl : W.slope i = W.slope j) :
    ∀ k ≤ W.numEvents, W.permAt k i < W.permAt k j := by
  intro k hk
  induction k with
  | zero => simpa using hij
  | succ k ih =>
    have hklt : k < W.numEvents := by omega
    rw [W.permAt_succ_of_lt hklt]
    simp only [Equiv.trans_apply]
    have hnot : ¬ (W.inEvent ⟨k, hklt⟩ i ∧ W.inEvent ⟨k, hklt⟩ j) := fun ⟨hi, hj⟩ ↦
      hij.ne (W.parallel_disjoint ⟨k, hklt⟩ i j hsl hi hj)
    exact (reverseIntervalPerm_lt_iff_of_not_both (W.rightIdx_lt ⟨k, hklt⟩) hnot).mpr
      (ih (by omega))

lemma permAt_lt_before_crossing {i j : Fin n} (hij : i < j)
    {t₀ : Fin W.numEvents}
    (huniq : ∀ t : Fin W.numEvents, W.inEvent t i ∧ W.inEvent t j ↔ t = t₀) :
    ∀ k ≤ t₀.val, W.permAt k i < W.permAt k j := by
  intro k hk
  induction k with
  | zero => simpa using hij
  | succ k ih =>
    have hklt : k < W.numEvents := lt_of_lt_of_le (by omega) t₀.isLt.le
    rw [W.permAt_succ_of_lt hklt]
    simp only [Equiv.trans_apply]
    have hnot : ¬ (W.inEvent ⟨k, hklt⟩ i ∧ W.inEvent ⟨k, hklt⟩ j) := by
      rw [huniq ⟨k, hklt⟩]
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp at hv
      omega
    exact (reverseIntervalPerm_lt_iff_of_not_both (W.rightIdx_lt ⟨k, hklt⟩) hnot).mpr
      (ih (by omega))

private lemma permAt_gt_after_crossing {i j : Fin n} (hij : i < j)
    {t₀ : Fin W.numEvents}
    (huniq : ∀ t : Fin W.numEvents, W.inEvent t i ∧ W.inEvent t j ↔ t = t₀) :
    ∀ k, t₀.val < k → k ≤ W.numEvents → W.permAt k j < W.permAt k i := by
  intro k htk hk
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, k = t₀.val + 1 + d := ⟨k - (t₀.val + 1), by omega⟩
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    rw [W.permAt_succ_of_lt t₀.isLt]
    simp only [Equiv.trans_apply]
    obtain ⟨hi, hj⟩ := (huniq t₀).mpr rfl
    exact (reverseIntervalPerm_lt_iff_of_both (W.rightIdx_lt t₀) hj hi).mpr
      (W.permAt_lt_before_crossing hij huniq t₀.val le_rfl)
  | succ d ih =>
    have hm : t₀.val + 1 + d < W.numEvents := by omega
    have hstep : t₀.val + 1 + (d + 1) = (t₀.val + 1 + d) + 1 := by omega
    rw [hstep, W.permAt_succ_of_lt hm]
    simp only [Equiv.trans_apply]
    have hnot : ¬ (W.inEvent ⟨t₀.val + 1 + d, hm⟩ j ∧ W.inEvent ⟨t₀.val + 1 + d, hm⟩ i) := by
      rw [and_comm, huniq ⟨t₀.val + 1 + d, hm⟩]
      intro hEq
      have hv := congrArg Fin.val hEq
      dsimp at hv
      omega
    exact (reverseIntervalPerm_lt_iff_of_not_both (W.rightIdx_lt ⟨t₀.val + 1 + d, hm⟩) hnot).mpr
      (ih (by omega) (by omega))

private noncomputable def asympFun (i : Fin n) (x : ℝ) : ℝ :=
  (W.slope i : ℝ) * x + wireOffset n i

lemma asympFun_lt_of_le_neg_one {i j : Fin n} (hij : i < j) {x : ℝ} (hx : x ≤ -1) :
    (W.slope i : ℝ) * x + wireOffset n i < (W.slope j : ℝ) * x + wireOffset n j := by
  rcases eq_or_lt_of_le (W.slope_antitone hij.le) with heq | hlt
  · rw [heq]; linarith [wireOffset_strictMono n hij]
  · have hdiff : (1 : ℝ) ≤ (W.slope i : ℝ) - (W.slope j : ℝ) := by
      exact_mod_cast le_sub_iff_add_le'.mpr (show W.slope j + 1 ≤ W.slope i from hlt)
    have hmul : ((W.slope i : ℝ) - (W.slope j : ℝ)) * x ≤ -1 := by nlinarith
    linarith [wireOffset_lt_half i, wireOffset_pos j]

private lemma asympFun_lt_of_ge_one {i j : Fin n} {x : ℝ} (hx : 1 ≤ x)
    (hord : W.slope i < W.slope j ∨ (W.slope i = W.slope j ∧ i < j)) :
    W.asympFun i x < W.asympFun j x := by
  unfold asympFun
  rcases hord with hlt | ⟨heq, hij⟩
  · have hdiff : (1 : ℝ) ≤ (W.slope j : ℝ) - (W.slope i : ℝ) := by
      exact_mod_cast le_sub_iff_add_le'.mpr (show W.slope i + 1 ≤ W.slope j from hlt)
    have hmul : 1 ≤ ((W.slope j : ℝ) - (W.slope i : ℝ)) * x := by nlinarith
    linarith [wireOffset_lt_half i, wireOffset_pos j]
  · rw [heq]; linarith [wireOffset_strictMono n hij]

private noncomputable def knotVal (i : Fin n) (k : ℕ) : ℝ :=
  if k = 0 then W.asympFun i (-1)
  else if k ≤ W.numEvents + 1 then ((W.permAt (k - 1) i).val : ℝ)
  else W.asympFun i ((W.numEvents : ℝ) + 1)

private noncomputable def deltaKnot (i : Fin n) (k : ℕ) : ℝ :=
  W.knotVal i k - W.asympFun i ((k : ℝ) - 1)

private lemma deltaKnot_zero (i : Fin n) : W.deltaKnot i 0 = 0 := by
  simp [deltaKnot, knotVal]

private lemma deltaKnot_end (i : Fin n) : W.deltaKnot i (W.numEvents + 2) = 0 := by
  have hne0 : W.numEvents + 2 ≠ 0 := by omega
  have hnotle : ¬ (W.numEvents + 2 ≤ W.numEvents + 1) := by omega
  simp only [deltaKnot, knotVal, hne0, hnotle, ↓reduceIte]
  have hcast : ((W.numEvents + 2 : ℕ) : ℝ) - 1 = (W.numEvents : ℝ) + 1 := by push_cast; ring
  rw [hcast, sub_self]

private def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)

private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma clamp01_of_nonpos {u : ℝ} (hu : u ≤ 0) : clamp01 u = 0 := by
  unfold clamp01; rw [min_eq_right (hu.trans zero_le_one), max_eq_left hu]

private lemma clamp01_of_one_le {u : ℝ} (hu : 1 ≤ u) : clamp01 u = 1 := by
  unfold clamp01; rw [min_eq_left hu, max_eq_right zero_le_one]

private lemma clamp01_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : clamp01 u = u := by
  unfold clamp01; rw [min_eq_right hu1, max_eq_right hu0]

private lemma abs_clamp01_le_one (u : ℝ) : |clamp01 u| ≤ 1 := by
  unfold clamp01
  exact abs_le.mpr ⟨by linarith [le_max_left (0 : ℝ) (min 1 u)],
    max_le zero_le_one (min_le_left 1 u)⟩

/-- Compactly-supported piecewise-linear perturbation $\delta_i : \mathbb{R} \to \mathbb{R}$
vanishing outside $(-1, \mathrm{numEvents} + 1)$. -/
noncomputable def wireDelta (i : Fin n) (x : ℝ) : ℝ :=
  ∑ k : Fin (W.numEvents + 2),
    (W.deltaKnot i (k.val + 1) - W.deltaKnot i k.val) * clamp01 (x - ((k.val : ℝ) - 1))

lemma continuous_wireDelta (i : Fin n) : Continuous (W.wireDelta i) := by
  classical
  have haux : ∀ s : Finset (Fin (W.numEvents + 2)),
      Continuous (fun x : ℝ ↦ ∑ k ∈ s,
        (W.deltaKnot i (k.val + 1) - W.deltaKnot i k.val) *
          clamp01 (x - ((k.val : ℝ) - 1))) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (continuous_const.mul
        (continuous_clamp01.comp (continuous_id.sub continuous_const))).add ih
  exact haux Finset.univ

lemma wireDelta_bdd (i : Fin n) : ∃ B : ℝ, ∀ x : ℝ, |W.wireDelta i x| ≤ B := by
  refine ⟨∑ k : Fin (W.numEvents + 2), |W.deltaKnot i (k.val + 1) - W.deltaKnot i k.val|,
    fun x ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)⟩
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_clamp01_le_one _)

private lemma sum_range_sub (f : ℕ → ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (f (k + 1) - f k) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

lemma wireDelta_eq_zero_of_le_neg_one (i : Fin n) {x : ℝ} (hx : x ≤ -1) :
    W.wireDelta i x = 0 := by
  unfold wireDelta
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hk0 : (0 : ℝ) ≤ (k.val : ℝ) := Nat.cast_nonneg k.val
  rw [clamp01_of_nonpos (by linarith), mul_zero]

lemma wireDelta_eq_zero_of_ge_end (i : Fin n) {x : ℝ}
    (hx : (W.numEvents : ℝ) + 1 ≤ x) :
    W.wireDelta i x = 0 := by
  unfold wireDelta
  have h1 : ∀ k : Fin (W.numEvents + 2), 1 ≤ x - ((k.val : ℝ) - 1) := fun k ↦ by
    have hk : (k.val : ℝ) ≤ (W.numEvents : ℝ) + 1 := by
      exact_mod_cast Nat.le_of_lt_succ k.isLt
    linarith
  have hsum : (∑ k : Fin (W.numEvents + 2),
      (W.deltaKnot i (k.val + 1) - W.deltaKnot i k.val) * clamp01 (x - ((k.val : ℝ) - 1))) =
      ∑ k ∈ Finset.range (W.numEvents + 2), (W.deltaKnot i (k + 1) - W.deltaKnot i k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ W.deltaKnot i (k + 1) - W.deltaKnot i k)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [clamp01_of_one_le (h1 k), mul_one]
  rw [hsum, sum_range_sub, W.deltaKnot_end, W.deltaKnot_zero, sub_self]

/-- Piecewise-linear height function $f_i : \mathbb{R} \to \mathbb{R}$ of wire `i`. -/
noncomputable def wireFun (i : Fin n) (x : ℝ) : ℝ :=
  (W.slope i : ℝ) * x + wireOffset n i + W.wireDelta i x

lemma wireFun_eq (i : Fin n) (x : ℝ) :
    W.wireFun i x = (W.slope i : ℝ) * x + wireOffset n i + W.wireDelta i x := by
  unfold wireFun; rfl

private lemma wireFun_eq_on_unit_interval (i : Fin n) (r : Fin (W.numEvents + 2)) {x : ℝ}
    (hx0 : (r.val : ℝ) - 1 ≤ x) (hx1 : x ≤ (r.val : ℝ)) :
    W.wireFun i x =
      W.knotVal i r.val +
        (W.knotVal i (r.val + 1) - W.knotVal i r.val) * (x - ((r.val : ℝ) - 1)) := by
  unfold wireFun wireDelta
  rw [Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ (W.deltaKnot i (k + 1) - W.deltaKnot i k) * clamp01 (x - ((k : ℝ) - 1)))]
  have hsplit1 : Finset.range (W.numEvents + 2) =
      Finset.range r.val ∪ Finset.Ico r.val (W.numEvents + 2) := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    have := r.isLt; omega
  rw [hsplit1, Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega)]
  have hpre : ∑ k ∈ Finset.range r.val,
      (W.deltaKnot i (k + 1) - W.deltaKnot i k) * clamp01 (x - ((k : ℝ) - 1)) =
      W.deltaKnot i r.val := by
    have hcongr : ∑ k ∈ Finset.range r.val,
        (W.deltaKnot i (k + 1) - W.deltaKnot i k) * clamp01 (x - ((k : ℝ) - 1)) =
        ∑ k ∈ Finset.range r.val, (W.deltaKnot i (k + 1) - W.deltaKnot i k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        have hk_le : (k : ℝ) + 1 ≤ (r.val : ℝ) := by exact_mod_cast Finset.mem_range.mp hk
        rw [clamp01_of_one_le (by linarith), mul_one]
    rw [hcongr, sum_range_sub, W.deltaKnot_zero, sub_zero]
  have hico : Finset.Ico r.val (W.numEvents + 2) =
      insert r.val (Finset.Ico (r.val + 1) (W.numEvents + 2)) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]
    have := r.isLt; omega
  rw [hpre, hico, Finset.sum_insert (by simp)]
  have htail : ∑ k ∈ Finset.Ico (r.val + 1) (W.numEvents + 2),
      (W.deltaKnot i (k + 1) - W.deltaKnot i k) * clamp01 (x - ((k : ℝ) - 1)) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hk_ge : (r.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      rw [clamp01_of_nonpos (by linarith), mul_zero]
  rw [htail, add_zero, clamp01_of_mem_Icc (by linarith) (by linarith)]
  unfold deltaKnot asympFun
  push_cast
  ring

lemma wireFun_eq_asymp_of_le_neg_one (i : Fin n) {x : ℝ} (hx : x ≤ -1) :
    W.wireFun i x = (W.slope i : ℝ) * x + wireOffset n i := by
  rw [wireFun, W.wireDelta_eq_zero_of_le_neg_one i hx, add_zero]

lemma wireFun_eq_asymp_of_ge_end (i : Fin n) {x : ℝ}
    (hx : (W.numEvents : ℝ) + 1 ≤ x) :
    W.wireFun i x = (W.slope i : ℝ) * x + wireOffset n i := by
  rw [wireFun, W.wireDelta_eq_zero_of_ge_end i hx, add_zero]

private lemma wireFun_on_left_bridge (i : Fin n) {x : ℝ} (hx0 : -1 ≤ x) (hx1 : x ≤ 0) :
    W.wireFun i x = W.asympFun i (-1) + ((i.val : ℝ) - W.asympFun i (-1)) * (x + 1) := by
  have h := W.wireFun_eq_on_unit_interval i ⟨0, by omega⟩ (by simpa using hx0) (by simpa using hx1)
  have hk0 : W.knotVal i 0 = W.asympFun i (-1) := rfl
  have hk1 : W.knotVal i 1 = (i.val : ℝ) := by simp [knotVal]
  simpa [hk0, hk1, sub_neg_eq_add] using h

lemma wireFun_on_event (i : Fin n) (t : Fin W.numEvents) {x : ℝ}
    (hx0 : (t.val : ℝ) ≤ x) (hx1 : x ≤ (t.val : ℝ) + 1) :
    W.wireFun i x =
      ((W.permAt t.val i).val : ℝ) +
        (((W.permAt (t.val + 1) i).val : ℝ) - ((W.permAt t.val i).val : ℝ)) *
          (x - (t.val : ℝ)) := by
  let r : Fin (W.numEvents + 2) := ⟨t.val + 1, by omega⟩
  have hr0 : (r.val : ℝ) - 1 = (t.val : ℝ) := by simp [r]
  have hr1 : (r.val : ℝ) = (t.val : ℝ) + 1 := by simp [r]
  have h := W.wireFun_eq_on_unit_interval i r (hr0 ▸ hx0) (hr1 ▸ hx1)
  have hk0 : W.knotVal i r.val = ((W.permAt t.val i).val : ℝ) := by
    simp [knotVal, r, show t.val + 1 ≤ W.numEvents + 1 by omega]
  have hk1 : W.knotVal i (r.val + 1) = ((W.permAt (t.val + 1) i).val : ℝ) := by
    simp [knotVal, r, show t.val + 2 ≤ W.numEvents + 1 by omega]
  rw [hk0, hk1, hr0] at h
  exact h

lemma wireFun_event_midpoint {t : Fin W.numEvents} {u : Fin n} (hu : W.inEvent t u) :
    W.wireFun u ((t.val : ℝ) + 1 / 2) = ((W.leftIdx t : ℝ) + (W.rightIdx t : ℝ)) / 2 := by
  rw [W.wireFun_on_event u t (by linarith) (by linarith),
    W.permAt_succ_val_of_inEvent hu, Nat.cast_sub (by have := hu.2; omega), Nat.cast_add]
  ring

private lemma wireFun_on_right_bridge (i : Fin n) {x : ℝ}
    (hx0 : (W.numEvents : ℝ) ≤ x) (hx1 : x ≤ (W.numEvents : ℝ) + 1) :
    W.wireFun i x =
      ((W.permAt W.numEvents i).val : ℝ) +
        (W.asympFun i ((W.numEvents : ℝ) + 1) - ((W.permAt W.numEvents i).val : ℝ)) *
          (x - (W.numEvents : ℝ)) := by
  let r : Fin (W.numEvents + 2) := ⟨W.numEvents + 1, by omega⟩
  have hr0 : (r.val : ℝ) - 1 = (W.numEvents : ℝ) := by simp [r]
  have hr1 : (r.val : ℝ) = (W.numEvents : ℝ) + 1 := by simp [r]
  have h := W.wireFun_eq_on_unit_interval i r (hr0 ▸ hx0) (hr1 ▸ hx1)
  have hk0 : W.knotVal i r.val = ((W.permAt W.numEvents i).val : ℝ) := by simp [knotVal, r]
  have hnot : ¬ (W.numEvents + 2 ≤ W.numEvents + 1) := by omega
  have hk1 : W.knotVal i (r.val + 1) = W.asympFun i ((W.numEvents : ℝ) + 1) := by
    change W.knotVal i (W.numEvents + 2) = _
    simp [knotVal, hnot]
  rw [hk0, hk1, hr0] at h
  exact h

private lemma linear_interp_lt {a₀ a₁ b₀ b₁ u : ℝ} (h0 : a₀ < b₀) (h1 : a₁ < b₁)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    a₀ + (a₁ - a₀) * u < b₀ + (b₁ - b₀) * u := by
  have hrew1 : a₀ + (a₁ - a₀) * u = (1 - u) * a₀ + u * a₁ := by ring
  have hrew2 : b₀ + (b₁ - b₀) * u = (1 - u) * b₀ + u * b₁ := by ring
  rw [hrew1, hrew2]
  rcases eq_or_lt_of_le hu0 with rfl | hupos
  · linarith
  · linarith [mul_lt_mul_of_pos_left h1 hupos,
      mul_le_mul_of_nonneg_left h0.le (show 0 ≤ 1 - u by linarith)]

private lemma exists_nat_step_of_mem_Icc {a b : ℕ} (hab : a < b) {x : ℝ}
    (hxa : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) :
    ∃ k : ℕ, a ≤ k ∧ k < b ∧ (k : ℝ) ≤ x ∧ x ≤ (k : ℝ) + 1 := by
  have hx0 : 0 ≤ x := le_trans (Nat.cast_nonneg a) hxa
  have hfl_ge : a ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr hxa
  let k : ℕ := min (⌊x⌋₊) (b - 1)
  refine ⟨k, le_min hfl_ge (by omega), by omega, ?_, ?_⟩
  · exact le_trans (by exact_mod_cast Nat.min_le_left _ _) (Nat.floor_le hx0)
  · by_cases hle : ⌊x⌋₊ ≤ b - 1
    · rw [show k = ⌊x⌋₊ from Nat.min_eq_left hle]
      exact (Nat.lt_floor_add_one x).le
    · have hk1 : (k : ℝ) + 1 = (b : ℝ) := by
        rw [show k = b - 1 from Nat.min_eq_right (by omega), Nat.cast_sub (by omega)]
        ring
      linarith

/-- Parallel wires (`i < j`, `W.slope i = W.slope j`) satisfy `W.wireFun i x < W.wireFun j x` for
every $x \in \mathbb{R}$. -/
theorem wireFun_lt_of_parallel {i j : Fin n} (hij : i < j) (hsl : W.slope i = W.slope j)
    (x : ℝ) : W.wireFun i x < W.wireFun j x := by
  by_cases hx1 : x ≤ -1
  · rw [W.wireFun_eq_asymp_of_le_neg_one i hx1, W.wireFun_eq_asymp_of_le_neg_one j hx1]
    exact W.asympFun_lt_of_le_neg_one hij hx1
  · push Not at hx1
    by_cases hx0 : x ≤ 0
    · rw [W.wireFun_on_left_bridge i hx1.le hx0, W.wireFun_on_left_bridge j hx1.le hx0]
      exact linear_interp_lt (W.asympFun_lt_of_le_neg_one hij le_rfl)
        (by exact_mod_cast hij) (by linarith) (by linarith)
    · push Not at hx0
      by_cases hxm : x ≤ (W.numEvents : ℝ)
      · obtain ⟨k, _, hklt, ht0, ht1⟩ :=
          exists_nat_step_of_mem_Icc W.pos_numEvents (by simpa using hx0.le) hxm
        let t : Fin W.numEvents := ⟨k, hklt⟩
        rw [W.wireFun_on_event i t ht0 ht1, W.wireFun_on_event j t ht0 ht1]
        exact linear_interp_lt
          (by exact_mod_cast W.permAt_lt_of_parallel hij hsl k hklt.le)
          (by exact_mod_cast W.permAt_lt_of_parallel hij hsl (k + 1) hklt)
          (by linarith) (by linarith)
      · push Not at hxm
        have hm1_ge : (1 : ℝ) ≤ (W.numEvents : ℝ) + 1 := by linarith
        by_cases hxend : x ≤ (W.numEvents : ℝ) + 1
        · rw [W.wireFun_on_right_bridge i hxm.le hxend, W.wireFun_on_right_bridge j hxm.le hxend]
          exact linear_interp_lt
            (by exact_mod_cast W.permAt_lt_of_parallel hij hsl W.numEvents le_rfl)
            (W.asympFun_lt_of_ge_one hm1_ge (Or.inr ⟨hsl, hij⟩))
            (by linarith) (by linarith)
        · push Not at hxend
          rw [W.wireFun_eq_asymp_of_ge_end i hxend.le, W.wireFun_eq_asymp_of_ge_end j hxend.le]
          exact W.asympFun_lt_of_ge_one (hm1_ge.trans hxend.le) (Or.inr ⟨hsl, hij⟩)

/-- Two wires `i < j` of distinct slopes (`W.slope i ≠ W.slope j`) whose unique shared crossing
event is `t₀` satisfy `W.wireFun i x = W.wireFun j x` if and only if `x = t₀ + 1 / 2` (at height
`(leftIdx t₀ + rightIdx t₀) / 2`). -/
theorem wireFun_eq_iff_of_not_parallel {i j : Fin n} (hij : i < j)
    (hne : W.slope i ≠ W.slope j) {t₀ : Fin W.numEvents}
    (huniq : ∀ t : Fin W.numEvents, W.inEvent t i ∧ W.inEvent t j ↔ t = t₀) (x : ℝ) :
    W.wireFun i x = W.wireFun j x ↔
      x = (t₀.val : ℝ) + 1 / 2 ∧
        W.wireFun i x = ((W.leftIdx t₀ : ℝ) + (W.rightIdx t₀ : ℝ)) / 2 := by
  have hsl_lt : W.slope j < W.slope i := lt_of_le_of_ne (W.slope_antitone hij.le) hne.symm
  obtain ⟨hi_ev, hj_ev⟩ := (huniq t₀).mpr rfl
  have hmid_i := W.wireFun_event_midpoint hi_ev
  have hmid_j := W.wireFun_event_midpoint hj_ev
  refine ⟨fun heq ↦ ?_, fun ⟨hx, _⟩ ↦ hx ▸ hmid_i.trans hmid_j.symm⟩
  have hnot_le : ¬ (x ≤ (t₀.val : ℝ)) := fun hxle ↦ by
    have hlt : W.wireFun i x < W.wireFun j x := by
      by_cases hx1 : x ≤ -1
      · rw [W.wireFun_eq_asymp_of_le_neg_one i hx1, W.wireFun_eq_asymp_of_le_neg_one j hx1]
        exact W.asympFun_lt_of_le_neg_one hij hx1
      · push Not at hx1
        by_cases hx0 : x ≤ 0
        · rw [W.wireFun_on_left_bridge i hx1.le hx0, W.wireFun_on_left_bridge j hx1.le hx0]
          exact linear_interp_lt (W.asympFun_lt_of_le_neg_one hij le_rfl)
            (by exact_mod_cast hij) (by linarith) (by linarith)
        · push Not at hx0
          have ht₀_pos : 0 < t₀.val := by
            exact_mod_cast (lt_of_lt_of_le hx0 hxle : (0 : ℝ) < (t₀.val : ℝ))
          obtain ⟨k, _, hk_lt, ht0, ht1⟩ :=
            exists_nat_step_of_mem_Icc ht₀_pos (by simpa using hx0.le) hxle
          let t : Fin W.numEvents := ⟨k, lt_trans hk_lt t₀.isLt⟩
          rw [W.wireFun_on_event i t ht0 ht1, W.wireFun_on_event j t ht0 ht1]
          exact linear_interp_lt
            (by exact_mod_cast W.permAt_lt_before_crossing hij huniq k hk_lt.le)
            (by exact_mod_cast W.permAt_lt_before_crossing hij huniq (k + 1) hk_lt)
            (by linarith) (by linarith)
    exact hlt.ne heq
  have hnot_ge : ¬ ((t₀.val : ℝ) + 1 ≤ x) := fun hxge ↦ by
    have hgt : W.wireFun j x < W.wireFun i x := by
      by_cases hxm : x ≤ (W.numEvents : ℝ)
      · have hle_m : t₀.val + 1 ≤ W.numEvents := t₀.isLt
        rcases eq_or_lt_of_le hle_m with hm_eq | hm_lt
        · exfalso
          have hxeq : x = (t₀.val : ℝ) + 1 := le_antisymm (by
            have : (W.numEvents : ℝ) = (t₀.val : ℝ) + 1 := by exact_mod_cast hm_eq.symm
            linarith) hxge
          rw [hxeq, W.wireFun_on_event i t₀ (by linarith) le_rfl,
            W.wireFun_on_event j t₀ (by linarith) le_rfl] at heq
          have hp_gt : ((W.permAt (t₀.val + 1) j).val : ℝ) <
              ((W.permAt (t₀.val + 1) i).val : ℝ) := by
            exact_mod_cast W.permAt_gt_after_crossing hij huniq (t₀.val + 1)
              (Nat.lt_succ_self _) hle_m
          linarith
        · obtain ⟨k, hk_ge, hk_lt, ht0, ht1⟩ :=
            exists_nat_step_of_mem_Icc hm_lt (by push_cast; exact hxge) hxm
          let t : Fin W.numEvents := ⟨k, hk_lt⟩
          rw [W.wireFun_on_event j t ht0 ht1, W.wireFun_on_event i t ht0 ht1]
          exact linear_interp_lt
            (by exact_mod_cast W.permAt_gt_after_crossing hij huniq k hk_ge hk_lt.le)
            (by exact_mod_cast W.permAt_gt_after_crossing hij huniq (k + 1) (by omega) hk_lt)
            (by linarith) (by linarith)
      · push Not at hxm
        have hm1_ge : (1 : ℝ) ≤ (W.numEvents : ℝ) + 1 := by
          linarith [show (0 : ℝ) ≤ (W.numEvents : ℝ) from Nat.cast_nonneg _]
        by_cases hxend : x ≤ (W.numEvents : ℝ) + 1
        · rw [W.wireFun_on_right_bridge j hxm.le hxend, W.wireFun_on_right_bridge i hxm.le hxend]
          exact linear_interp_lt
            (by exact_mod_cast W.permAt_gt_after_crossing hij huniq W.numEvents t₀.isLt le_rfl)
            (W.asympFun_lt_of_ge_one hm1_ge (Or.inl hsl_lt))
            (by linarith) (by linarith)
        · push Not at hxend
          rw [W.wireFun_eq_asymp_of_ge_end j hxend.le, W.wireFun_eq_asymp_of_ge_end i hxend.le]
          exact W.asympFun_lt_of_ge_one (hm1_ge.trans hxend.le) (Or.inl hsl_lt)
    exact hgt.ne heq.symm
  push Not at hnot_le hnot_ge
  have hpi : ((W.permAt t₀.val i).val : ℝ) < ((W.permAt t₀.val j).val : ℝ) := by
    exact_mod_cast W.permAt_lt_before_crossing hij huniq t₀.val le_rfl
  have heq' := heq
  rw [W.wireFun_on_event i t₀ hnot_le.le hnot_ge.le,
    W.wireFun_on_event j t₀ hnot_le.le hnot_ge.le,
    W.permAt_succ_val_of_inEvent hi_ev, W.permAt_succ_val_of_inEvent hj_ev,
    Nat.cast_sub (by have := hi_ev.2; omega),
    Nat.cast_sub (by have := hj_ev.2; omega), Nat.cast_add] at heq'
  have hx_val : x = (t₀.val : ℝ) + 1 / 2 := by nlinarith
  exact ⟨hx_val, hx_val ▸ hmid_i⟩

end WiringDiagram

section NonVacuityWitness

/-- Concrete `2`-wire (`3`-pseudoline) projective wiring diagram with slopes `(1, 0)` and a single
crossing event reversing `[0, 1]`. -/
@[expose] def triangleWiringDiagram : WiringDiagram 2 where
  two_le := le_rfl
  slope := ![1, 0]
  slope_antitone i j hij := by fin_cases i <;> fin_cases j <;> simp at hij ⊢
  numEvents := 1
  pos_numEvents := Nat.zero_lt_one
  leftIdx := fun _ ↦ 0
  rightIdx := fun _ ↦ 1
  lt_idx := fun _ ↦ Nat.zero_lt_one
  rightIdx_lt := fun _ ↦ by decide
  parallel_disjoint _ i j hsl _ _ := by
    fin_cases i <;> fin_cases j <;> simp at hsl ⊢
  existsUnique_crossing i j _ := by
    refine ⟨0, ?_, fun t _ ↦ Subsingleton.elim t 0⟩
    change (0 ≤ i.val ∧ i.val ≤ 1) ∧ (0 ≤ j.val ∧ j.val ≤ 1)
    exact ⟨⟨Nat.zero_le _, Nat.le_of_lt_succ i.isLt⟩,
      ⟨Nat.zero_le _, Nat.le_of_lt_succ j.isLt⟩⟩

/-- Non-vacuity witness: the two wires of `triangleWiringDiagram` intersect at the unique point
`x = 1 / 2`. -/
theorem wireFun_triangleWiringDiagram_eq_iff (x : ℝ) :
    triangleWiringDiagram.wireFun 0 x = triangleWiringDiagram.wireFun 1 x ↔ x = 1 / 2 := by
  have hne : triangleWiringDiagram.slope 0 ≠ triangleWiringDiagram.slope 1 := by
    simp [triangleWiringDiagram]
  obtain ⟨t₀, ht₀, huniq⟩ := triangleWiringDiagram.existsUnique_crossing 0 1 hne
  have ht0_val : t₀.val = 0 := by have := t₀.isLt; change t₀.val < 1 at this; omega
  rw [triangleWiringDiagram.wireFun_eq_iff_of_not_parallel (by decide) hne
    (fun t ↦ ⟨fun h ↦ huniq t h, fun h ↦ h ▸ ht₀⟩), ht0_val]
  simp only [CharP.cast_eq_zero, zero_add]
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
  rw [hx]
  have hmid := triangleWiringDiagram.wireFun_event_midpoint ht₀.1
  rw [ht0_val] at hmid
  simpa [triangleWiringDiagram] using hmid

end NonVacuityWitness

end WiringDiagram

end LineArrangement

end
