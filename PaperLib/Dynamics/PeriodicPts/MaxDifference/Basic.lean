module

public import PaperLib.Dynamics.PeriodicPts.RelativePeriod
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Max-Type Difference Equations: Reversibility, State Space, and Invariants

This module develops the core theory of the autonomous $k$-th order max-type difference equation
\[
  x_{n+k} = \max\{x_{n+k-1}, \dots, x_{n+1}, 0\} - x_n, \qquad n \in \mathbb{N},
\]
over $\mathbb{R}$, including sliding window maxima, uniqueness from initial $k$-tuples,
equivalence of eventual and pure periodicity, the invertible state-space evolution map
`PaperLib.Dynamics.maxDiffStepEquiv`, bilateral $\mathbb{Z}$-indexed orbits, general-order period
structure ($1$, $2$, $2k$), sign windows around cycle maxima, and the Barbeau--Tanny
piecewise-linear invariant guaranteeing global boundedness of every orbit.

## Main definitions

- `PaperLib.Dynamics.seqWindowMax`, `PaperLib.Dynamics.IsMaxDiffSol`,
  `PaperLib.Dynamics.IsEventuallyPeriodic`: sliding window maxima, solutions of the order-$k$
  max-type difference equation, and eventual periodicity.
- `PaperLib.Dynamics.stateWindowMax`, `PaperLib.Dynamics.invWindowMax`,
  `PaperLib.Dynamics.maxDiffStepEquiv`, `PaperLib.Dynamics.maxDiffSol`,
  `PaperLib.Dynamics.maxDiffBilateralSol`, `PaperLib.Dynamics.maxDiffPeriods`: invertible
  state-space evolution map on $\mathbb{R}^k$, bilateral $\mathbb{Z}$-extension, and the minimal
  period set $\mathrm{Per}(F_k)$.
- `PaperLib.Dynamics.maxDiffLyapunov`: Barbeau--Tanny piecewise-linear Lyapunov invariant.

## Main results

- `PaperLib.Dynamics.IsMaxDiffSol.eq_of_eq_on_lt`,
  `PaperLib.Dynamics.IsMaxDiffSol.periodic_of_eventually_periodic`,
  `PaperLib.Dynamics.IsMaxDiffSol.exists_periodic_of_isEventuallyPeriodic`: uniqueness from initial
  $k$-tuples and equivalence of eventual and pure periodicity.
- `PaperLib.Dynamics.unshiftedInverse_not_rightInverse`,
  `PaperLib.Dynamics.seqPeriod_maxDiffSol_eq_minimalPeriod`,
  `PaperLib.Dynamics.mem_maxDiffPeriods_iff_minimalPeriod`: sharpness of the coordinate shift,
  minimal period correspondence, and period-set characterization.
- `PaperLib.Dynamics.IsMaxDiffSol.const_eq_zero`, `PaperLib.Dynamics.two_mul_mem_maxDiffPeriods`,
  `PaperLib.Dynamics.IsMaxDiffSol.seqPeriod_eq_two_iff`,
  `PaperLib.Dynamics.two_mem_maxDiffPeriods_iff_odd`,
  `PaperLib.Dynamics.IsMaxDiffSol.sign_window_of_isMax`: equilibria, period $2k$ ($k \ge 4$),
  period-$2$ characterization ($k \ge 3$), and cycle-maximum sign windows.
- `PaperLib.Dynamics.maxDiffLyapunov_step_eq`, `PaperLib.Dynamics.IsMaxDiffSol.exists_abs_le`:
  exact invariance of the Barbeau--Tanny Lyapunov functional and global boundedness of every orbit.

## Source correspondence

- Section:
  `PaperLib.Dynamics.seqWindowMax`, `PaperLib.Dynamics.IsMaxDiffSol`,
  `PaperLib.Dynamics.IsEventuallyPeriodic`, `PaperLib.Dynamics.maxDiffStepEquiv`
- Definition: `PaperLib.Dynamics.seqWindowMax`,
  `PaperLib.Dynamics.seqWindowMax_def`, `PaperLib.Dynamics.IsMaxDiffSol`,
  `PaperLib.Dynamics.isMaxDiffSol_iff`, `PaperLib.Dynamics.IsEventuallyPeriodic`,
  `PaperLib.Dynamics.isEventuallyPeriodic_iff`
- Proposition: `PaperLib.Dynamics.seqWindowMax_nonneg`,
  `PaperLib.Dynamics.le_seqWindowMax`, `PaperLib.Dynamics.seqWindowMax_le_iff`,
  `PaperLib.Dynamics.seqWindowMax_const_mul`, `PaperLib.Dynamics.seqWindowMax_two`,
  `PaperLib.Dynamics.seqWindowMax_three`, `PaperLib.Dynamics.seqWindowMax_four`,
  `PaperLib.Dynamics.IsMaxDiffSol.shift`, `PaperLib.Dynamics.IsMaxDiffSol.const_mul`,
  `PaperLib.Dynamics.IsMaxDiffSol.eq_seqWindowMax_sub`,
  `PaperLib.Dynamics.IsMaxDiffSol.eq_of_eq_on_lt`
- Theorem:
  `PaperLib.Dynamics.IsMaxDiffSol.periodic_of_eventually_periodic`,
  `PaperLib.Dynamics.IsMaxDiffSol.exists_periodic_of_isEventuallyPeriodic`
- Definition: `PaperLib.Dynamics.stateWindowMax`,
  `PaperLib.Dynamics.stateWindowMax_def`, `PaperLib.Dynamics.stateWindowMax_nonneg`,
  `PaperLib.Dynamics.le_stateWindowMax`, `PaperLib.Dynamics.stateWindowMax_le_iff`,
  `PaperLib.Dynamics.invWindowMax`, `PaperLib.Dynamics.invWindowMax_def`,
  `PaperLib.Dynamics.invWindowMax_nonneg`, `PaperLib.Dynamics.le_invWindowMax`,
  `PaperLib.Dynamics.invWindowMax_le_iff`, `PaperLib.Dynamics.maxDiffStepEquiv`,
  `PaperLib.Dynamics.maxDiffSol`, `PaperLib.Dynamics.maxDiffSol_def`,
  `PaperLib.Dynamics.maxDiffBilateralSol`, `PaperLib.Dynamics.maxDiffBilateralSol_def`,
  `PaperLib.Dynamics.maxDiffPeriods`, `PaperLib.Dynamics.mem_maxDiffPeriods_iff`
- Theorem: `PaperLib.Dynamics.maxDiffStepEquiv_apply`,
  `PaperLib.Dynamics.maxDiffStepEquiv_symm_apply`,
  `PaperLib.Dynamics.unshiftedInverse_not_rightInverse`,
  `PaperLib.Dynamics.isMaxDiffSol_maxDiffSol`,
  `PaperLib.Dynamics.iterate_maxDiffStepEquiv_eq_maxDiffSol`,
  `PaperLib.Dynamics.maxDiffSol_coe_fin`, `PaperLib.Dynamics.maxDiffBilateralSol_natCast`,
  `PaperLib.Dynamics.maxDiffBilateralSol_step`, `PaperLib.Dynamics.IsMaxDiffSol.eq_maxDiffSol`,
  `PaperLib.Dynamics.seqPeriod_maxDiffSol_eq_minimalPeriod`,
  `PaperLib.Dynamics.mem_maxDiffPeriods_iff_minimalPeriod`
- Proposition:
  `PaperLib.Dynamics.IsMaxDiffSol.const_eq_zero`,
  `PaperLib.Dynamics.IsMaxDiffSol.seqPeriod_eq_one_iff`, `PaperLib.Dynamics.one_mem_maxDiffPeriods`,
  `PaperLib.Dynamics.seqPeriod_const_mul`, `PaperLib.Dynamics.two_mul_mem_maxDiffPeriods`
- Proposition:
  `PaperLib.Dynamics.IsMaxDiffSol.seqPeriod_eq_two_iff`,
  `PaperLib.Dynamics.two_mem_maxDiffPeriods_iff_odd`
- Lemma:
  `PaperLib.Dynamics.IsMaxDiffSol.exists_nonneg_max_of_periodic`,
  `PaperLib.Dynamics.IsMaxDiffSol.eq_zero_of_forall_nonpos_of_periodic`
- Proposition:
  `PaperLib.Dynamics.IsMaxDiffSol.sign_window_of_isMax`,
  `PaperLib.Dynamics.IsMaxDiffSol.sign_window_of_isMax_of_le`
- Definition: `PaperLib.Dynamics.maxDiffLyapunov`,
  `PaperLib.Dynamics.maxDiffLyapunov_def`
- Theorem: `PaperLib.Dynamics.maxDiffLyapunov_nonneg`,
  `PaperLib.Dynamics.abs_le_maxDiffLyapunov`, `PaperLib.Dynamics.maxDiffLyapunov_step_eq`,
  `PaperLib.Dynamics.IsMaxDiffSol.exists_abs_le`, `PaperLib.Dynamics.IsMaxDiffSol.bddAbove_range`,
  `PaperLib.Dynamics.IsMaxDiffSol.bddBelow_range`

## References

- S. Elaydi, *An Introduction to Difference Equations*, 3rd ed., Springer, 2005,
  `doi:10.1007/0-387-27602-5`.
- E. A. Grove and G. Ladas, *Periodicities in Nonlinear Difference Equations*,
  Chapman & Hall/CRC, 2005, `doi:10.1201/9781420037722`.
- K. S. Berenhaut, J. D. Foley, and S. Stević, *Boundedness character of positive solutions of a
  max difference equation*, J. Difference Equ. Appl. 12 (2006), 1193--1199,
  `doi:10.1080/10236190600949766`.
- G. Stefanidou and G. Papaschinopoulos, *The periodic nature of the positive solutions of a
  nonlinear fuzzy max-difference equation*, Inform. Sci. 176 (2006), 3694--3710,
  `doi:10.1016/j.ins.2006.02.006`.
* Antonio Linero Bas, Daniel Nieves Roldán, *Periods of a max-type equation*, arXiv:2111.01651
  (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

private lemma finset_insert_zero_max_le_iff {α : Type*} (s : Finset α) (f : α → ℝ) {c : ℝ} :
    (insert (0 : ℝ) (s.image f)).max' (Finset.insert_nonempty _ _) ≤ c ↔
      0 ≤ c ∧ ∀ a ∈ s, f a ≤ c := by
  rw [Finset.max'_le_iff]
  simp only [Finset.mem_insert, Finset.mem_image, forall_eq_or_imp, forall_exists_index,
    and_imp]
  exact ⟨fun ⟨hc, h⟩ ↦ ⟨hc, fun a ha ↦ h (f a) a ha rfl⟩,
    fun ⟨hc, h⟩ ↦ ⟨hc, fun _ a ha heq ↦ heq ▸ h a ha⟩⟩

section SlidingWindow

/-- The $k$-th order sliding interior window maximum of a real sequence `x` at index `n`,
defined as $\max(\{x(n + j) : 0 < j < k\} \cup \{0\})$. -/
noncomputable def seqWindowMax (k : ℕ) (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  (insert (0 : ℝ) ((Finset.Ioo 0 k).image (fun j ↦ x (n + j)))).max'
    (Finset.insert_nonempty _ _)

/-- Definitional unfolding of `PaperLib.Dynamics.seqWindowMax`. -/
lemma seqWindowMax_def (k : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    seqWindowMax k x n =
      (insert (0 : ℝ) ((Finset.Ioo 0 k).image (fun j ↦ x (n + j)))).max'
        (Finset.insert_nonempty _ _) := by rfl

/-- The sliding window maximum `PaperLib.Dynamics.seqWindowMax k x n` is always non-negative. -/
@[simp]
lemma seqWindowMax_nonneg (k : ℕ) (x : ℕ → ℝ) (n : ℕ) : 0 ≤ seqWindowMax k x n :=
  Finset.le_max' _ (0 : ℝ) (Finset.mem_insert_self (0 : ℝ) _)

/-- Every interior term $x(n + j)$ ($0 < j < k$) is bounded above by
`PaperLib.Dynamics.seqWindowMax k x n`. -/
lemma le_seqWindowMax {k : ℕ} {x : ℕ → ℝ} {n j : ℕ} (hj₀ : 0 < j) (hjk : j < k) :
    x (n + j) ≤ seqWindowMax k x n :=
  Finset.le_max' (insert (0 : ℝ) ((Finset.Ioo 0 k).image (fun i ↦ x (n + i)))) (x (n + j))
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_Ioo.mpr ⟨hj₀, hjk⟩)))

/-- Upper-bound characterization of `PaperLib.Dynamics.seqWindowMax`. -/
lemma seqWindowMax_le_iff {k : ℕ} {x : ℕ → ℝ} {n : ℕ} {c : ℝ} :
    seqWindowMax k x n ≤ c ↔ 0 ≤ c ∧ ∀ j : ℕ, 0 < j → j < k → x (n + j) ≤ c := by
  rw [seqWindowMax_def, finset_insert_zero_max_le_iff]
  simp only [Finset.mem_Ioo, and_imp]

/-- Positive homogeneity of `PaperLib.Dynamics.seqWindowMax` under non-negative scalar
multiplication. -/
lemma seqWindowMax_const_mul {α : ℝ} (hα : 0 ≤ α) (k : ℕ) (x : ℕ → ℝ) (n : ℕ) :
    seqWindowMax k (fun m ↦ α * x m) n = α * seqWindowMax k x n := by
  apply le_antisymm
  · rw [seqWindowMax_le_iff]
    exact ⟨mul_nonneg hα (seqWindowMax_nonneg k x n),
      fun j hj₀ hjk ↦ mul_le_mul_of_nonneg_left (le_seqWindowMax hj₀ hjk) hα⟩
  · have hmem := Finset.max'_mem _
      (Finset.insert_nonempty (0 : ℝ) ((Finset.Ioo 0 k).image (fun j ↦ x (n + j))))
    rw [Finset.mem_insert, Finset.mem_image] at hmem
    rcases hmem with h0 | ⟨j, hj, hxj⟩
    · rw [← seqWindowMax_def k x n] at h0; rw [h0, mul_zero]; exact seqWindowMax_nonneg k _ n
    · rw [Finset.mem_Ioo] at hj; rw [← seqWindowMax_def k x n] at hxj; rw [← hxj]
      exact le_seqWindowMax (x := fun m ↦ α * x m) hj.1 hj.2

/-- Specialization of `PaperLib.Dynamics.seqWindowMax` to order $k = 2$. -/
@[simp]
lemma seqWindowMax_two (x : ℕ → ℝ) (n : ℕ) : seqWindowMax 2 x n = max (x (n + 1)) 0 := by
  refine le_antisymm ?_ (max_le (le_seqWindowMax Nat.zero_lt_one (by omega))
    (seqWindowMax_nonneg 2 x n))
  rw [seqWindowMax_le_iff]
  refine ⟨le_max_right _ _, fun j hj₀ hj₂ ↦ ?_⟩
  obtain rfl : j = 1 := by omega
  exact le_max_left _ _

/-- Specialization of `PaperLib.Dynamics.seqWindowMax` to order $k = 3$. -/
@[simp]
lemma seqWindowMax_three (x : ℕ → ℝ) (n : ℕ) :
    seqWindowMax 3 x n = max (x (n + 2)) (max (x (n + 1)) 0) := by
  refine le_antisymm ?_ (max_le (le_seqWindowMax (by omega) (by omega))
    (max_le (le_seqWindowMax (by omega) (by omega)) (seqWindowMax_nonneg 3 x n)))
  rw [seqWindowMax_le_iff]
  refine ⟨le_max_of_le_right (le_max_right _ _), fun j hj₀ hj₃ ↦ ?_⟩
  have hj : j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl <;> [exact le_max_of_le_right (le_max_left _ _); exact le_max_left _ _]

/-- Specialization of `PaperLib.Dynamics.seqWindowMax` to order $k = 4$. -/
@[simp]
lemma seqWindowMax_four (x : ℕ → ℝ) (n : ℕ) :
    seqWindowMax 4 x n = max (x (n + 3)) (max (x (n + 2)) (max (x (n + 1)) 0)) := by
  refine le_antisymm ?_ (max_le (le_seqWindowMax (by omega) (by omega))
    (max_le (le_seqWindowMax (by omega) (by omega))
      (max_le (le_seqWindowMax (by omega) (by omega)) (seqWindowMax_nonneg 4 x n))))
  rw [seqWindowMax_le_iff]
  refine ⟨le_max_of_le_right (le_max_of_le_right (le_max_right _ _)), fun j hj₀ hj₄ ↦ ?_⟩
  have hj : j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hj with rfl | rfl | rfl
  · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_left _ _

end SlidingWindow

section MaxDiffSolutions

/-- Predicate asserting that `x : ℕ → ℝ` solves the autonomous $k$-th order max-type
difference equation $x(n + k) = \max(\{x(n + j) : 0 < j < k\} \cup \{0\}) - x(n)$. -/
@[expose] def IsMaxDiffSol (k : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, x (n + k) = seqWindowMax k x n - x n

/-- Characterization of `PaperLib.Dynamics.IsMaxDiffSol`. -/
@[grind =]
lemma isMaxDiffSol_iff (k : ℕ) (x : ℕ → ℝ) :
    IsMaxDiffSol k x ↔ ∀ n : ℕ, x (n + k) = seqWindowMax k x n - x n := Iff.rfl

/-- Translation invariance of `PaperLib.Dynamics.IsMaxDiffSol`. -/
lemma IsMaxDiffSol.shift {k : ℕ} {x : ℕ → ℝ} (hx : IsMaxDiffSol k x) (m : ℕ) :
    IsMaxDiffSol k (fun n ↦ x (n + m)) := by
  intro n
  have hwin : seqWindowMax k (fun r ↦ x (r + m)) n = seqWindowMax k x (n + m) := by
    refine le_antisymm ?_ ?_ <;> rw [seqWindowMax_le_iff] <;>
      refine ⟨seqWindowMax_nonneg _ _ _, fun j hj₀ hjk ↦ ?_⟩
    · simpa [Nat.add_assoc, Nat.add_comm j m] using le_seqWindowMax hj₀ hjk (x := x) (n := n + m)
    · simpa [Nat.add_assoc, Nat.add_comm m j] using
        le_seqWindowMax hj₀ hjk (x := fun r ↦ x (r + m)) (n := n)
  rw [hwin]
  have hstep := hx (n + m)
  rwa [show n + m + k = (n + k) + m by omega] at hstep

/-- Scaling invariance of `PaperLib.Dynamics.IsMaxDiffSol` under non-negative scalar
multiplication. -/
lemma IsMaxDiffSol.const_mul {k : ℕ} {x : ℕ → ℝ} (hx : IsMaxDiffSol k x) {α : ℝ} (hα : 0 ≤ α) :
    IsMaxDiffSol k (fun n ↦ α * x n) := fun n ↦ by
  dsimp only; rw [seqWindowMax_const_mul hα, hx n, mul_sub]

/-- Backward recurrence relation for any solution of the $k$-th order max-type equation. -/
lemma IsMaxDiffSol.eq_seqWindowMax_sub {k : ℕ} {x : ℕ → ℝ} (hx : IsMaxDiffSol k x) (n : ℕ) :
    x n = seqWindowMax k x n - x (n + k) := by linarith [hx n]

/-- Two solutions agreeing on `{0, ..., k - 1}` are equal everywhere. -/
theorem IsMaxDiffSol.eq_of_eq_on_lt {k : ℕ} {x y : ℕ → ℝ} (hx : IsMaxDiffSol k x)
    (hy : IsMaxDiffSol k y) (hinit : ∀ i < k, x i = y i) : x = y := by
  ext n
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hw : ∀ z : ℕ → ℝ, seqWindowMax 0 z n = 0 := fun z ↦
      le_antisymm (seqWindowMax_le_iff.mpr ⟨le_rfl, fun j hj₀ hjk ↦ by omega⟩)
        (seqWindowMax_nonneg _ _ _)
    have hx0 := hx n; have hy0 := hy n
    rw [Nat.add_zero, hw x] at hx0; rw [Nat.add_zero, hw y] at hy0
    linarith
  · induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n < k
      · exact hinit n hn
      · set m := n - k
        have hmk : m + k = n := Nat.sub_add_cancel (Nat.le_of_not_lt hn)
        have hwin : seqWindowMax k x m = seqWindowMax k y m := by
          refine le_antisymm ?_ ?_ <;> rw [seqWindowMax_le_iff] <;>
            refine ⟨seqWindowMax_nonneg _ _ _, fun j hj₀ hjk ↦ ?_⟩
          · rw [ih (m + j) (by omega)]; exact le_seqWindowMax hj₀ hjk
          · rw [← ih (m + j) (by omega)]; exact le_seqWindowMax hj₀ hjk
        rw [← hmk, hx m, hy m, hwin, ih m (by omega)]

/-- A sequence `x : ℕ → α` is eventually periodic if there exist `n₀ : ℕ` and `m > 0` such that
`x (n + m) = x n` for all `n ≥ n₀`. -/
def IsEventuallyPeriodic {α : Type*} (x : ℕ → α) : Prop :=
  ∃ n₀ m : ℕ, 0 < m ∧ ∀ n ≥ n₀, x (n + m) = x n

/-- Characterization of `PaperLib.Dynamics.IsEventuallyPeriodic`. -/
@[grind =]
lemma isEventuallyPeriodic_iff {α : Type*} (x : ℕ → α) :
    IsEventuallyPeriodic x ↔ ∃ n₀ m : ℕ, 0 < m ∧ ∀ n ≥ n₀, x (n + m) = x n := Iff.rfl

/-- Backward propagation of periodicity: for $k \ge 1$, eventual $m$-periodicity of a solution
implies pure $m$-periodicity on all of $\mathbb{N}$. -/
theorem IsMaxDiffSol.periodic_of_eventually_periodic {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℝ}
    (hx : IsMaxDiffSol k x) {n₀ m : ℕ} (hper : ∀ n ≥ n₀, x (n + m) = x n) :
    Function.Periodic x m := by
  induction n₀ with
  | zero => exact fun n ↦ hper n (Nat.zero_le n)
  | succ d ih =>
    refine ih fun n hn ↦ ?_
    rcases Nat.eq_or_lt_of_le hn with rfl | hgt
    · have hwin : seqWindowMax k x (d + m) = seqWindowMax k x d := by
        refine le_antisymm ?_ ?_ <;> rw [seqWindowMax_le_iff] <;>
          refine ⟨seqWindowMax_nonneg _ _ _, fun j hj₀ hjk ↦ ?_⟩
        · have hj := hper (d + j) (by omega); rw [show d + j + m = d + m + j by omega] at hj
          rw [hj]; exact le_seqWindowMax hj₀ hjk
        · have hj := hper (d + j) (by omega); rw [show d + j + m = d + m + j by omega] at hj
          rw [← hj]; exact le_seqWindowMax hj₀ hjk
      have htop := hper (d + k) (by omega); rw [show d + k + m = d + m + k by omega] at htop
      rw [hx.eq_seqWindowMax_sub (d + m), hx.eq_seqWindowMax_sub d, hwin, htop]
    · exact hper n hgt

/-- Every eventually periodic solution ($k \ge 1$) is purely periodic with some positive period. -/
theorem IsMaxDiffSol.exists_periodic_of_isEventuallyPeriodic {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℝ}
    (hx : IsMaxDiffSol k x) (hev : IsEventuallyPeriodic x) :
    ∃ m > 0, Function.Periodic x m := by
  obtain ⟨_, m, hm, hper⟩ := hev
  exact ⟨m, hm, hx.periodic_of_eventually_periodic hk hper⟩

end MaxDiffSolutions

section StateSpace

/-- The forward state-space window maximum $\max(\{u_i : 0 < i < k\} \cup \{0\})$. -/
noncomputable def stateWindowMax (k : ℕ) (u : Fin k → ℝ) : ℝ :=
  (insert (0 : ℝ) (((Finset.univ : Finset (Fin k)).filter
    (fun i : Fin k ↦ 0 < (i : ℕ))).image u)).max' (Finset.insert_nonempty _ _)

/-- Definitional unfolding of `PaperLib.Dynamics.stateWindowMax`. -/
lemma stateWindowMax_def (k : ℕ) (u : Fin k → ℝ) :
    stateWindowMax k u =
      (insert (0 : ℝ) (((Finset.univ : Finset (Fin k)).filter
        (fun i : Fin k ↦ 0 < (i : ℕ))).image u)).max' (Finset.insert_nonempty _ _) := by rfl

/-- The forward state window maximum is non-negative. -/
@[simp]
lemma stateWindowMax_nonneg (k : ℕ) (u : Fin k → ℝ) : 0 ≤ stateWindowMax k u :=
  Finset.le_max' _ (0 : ℝ) (Finset.mem_insert_self (0 : ℝ) _)

lemma le_stateWindowMax {k : ℕ} {u : Fin k → ℝ} {i : Fin k} (hi : 0 < (i : ℕ)) :
    u i ≤ stateWindowMax k u :=
  Finset.le_max' (insert (0 : ℝ) (((Finset.univ : Finset (Fin k)).filter
    (fun j : Fin k ↦ 0 < (j : ℕ))).image u)) (u i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, hi⟩)))

lemma stateWindowMax_le_iff {k : ℕ} {u : Fin k → ℝ} {c : ℝ} :
    stateWindowMax k u ≤ c ↔ 0 ≤ c ∧ ∀ i : Fin k, 0 < (i : ℕ) → u i ≤ c := by
  rw [stateWindowMax_def, finset_insert_zero_max_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- The inverse state-space window maximum $\max(\{y_i : i + 1 < k\} \cup \{0\})$. -/
noncomputable def invWindowMax (k : ℕ) (y : Fin k → ℝ) : ℝ :=
  (insert (0 : ℝ) (((Finset.univ : Finset (Fin k)).filter
    (fun i : Fin k ↦ (i : ℕ) + 1 < k)).image y)).max' (Finset.insert_nonempty _ _)

/-- Definitional unfolding of `PaperLib.Dynamics.invWindowMax`. -/
lemma invWindowMax_def (k : ℕ) (y : Fin k → ℝ) :
    invWindowMax k y =
      (insert (0 : ℝ) (((Finset.univ : Finset (Fin k)).filter
        (fun i : Fin k ↦ (i : ℕ) + 1 < k)).image y)).max' (Finset.insert_nonempty _ _) := by rfl

/-- The inverse state window maximum is non-negative. -/
@[simp]
lemma invWindowMax_nonneg (k : ℕ) (y : Fin k → ℝ) : 0 ≤ invWindowMax k y :=
  Finset.le_max' _ (0 : ℝ) (Finset.mem_insert_self (0 : ℝ) _)

lemma le_invWindowMax {k : ℕ} {y : Fin k → ℝ} {i : Fin k} (hi : (i : ℕ) + 1 < k) :
    y i ≤ invWindowMax k y :=
  Finset.le_max' (insert (0 : ℝ) (((Finset.univ : Finset (Fin k)).filter
    (fun j : Fin k ↦ (j : ℕ) + 1 < k)).image y)) (y i)
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, hi⟩)))

lemma invWindowMax_le_iff {k : ℕ} {y : Fin k → ℝ} {c : ℝ} :
    invWindowMax k y ≤ c ↔ 0 ≤ c ∧ ∀ i : Fin k, (i : ℕ) + 1 < k → y i ≤ c := by
  rw [invWindowMax_def, finset_insert_zero_max_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma invWindowMax_maxDiffForward (k : ℕ) [NeZero k] (u : Fin k → ℝ) :
    invWindowMax k (fun i : Fin k ↦
      if h : (i : ℕ) + 1 < k then u ⟨(i : ℕ) + 1, h⟩
      else stateWindowMax k u - u ⟨0, NeZero.pos k⟩) = stateWindowMax k u := by
  refine le_antisymm ?_ ?_
  · rw [invWindowMax_le_iff]
    exact ⟨stateWindowMax_nonneg k u, fun i hi ↦ by
      simp only [hi, ↓reduceDIte]; exact le_stateWindowMax (by simp)⟩
  · rw [stateWindowMax_le_iff]
    refine ⟨invWindowMax_nonneg k _, fun i hi ↦ ?_⟩
    have hi_sub : ((i : ℕ) - 1) + 1 < k := by omega
    simpa [hi_sub, Nat.sub_add_cancel hi] using le_invWindowMax (y := fun j : Fin k ↦
      if h : (j : ℕ) + 1 < k then u ⟨(j : ℕ) + 1, h⟩
      else stateWindowMax k u - u ⟨0, NeZero.pos k⟩) (i := ⟨(i : ℕ) - 1, by omega⟩) hi_sub

private lemma stateWindowMax_maxDiffBackward (k : ℕ) [NeZero k] (y : Fin k → ℝ) :
    stateWindowMax k (fun i : Fin k ↦
      if _h : (i : ℕ) = 0 then invWindowMax k y - y ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩
      else y ⟨(i : ℕ) - 1, by omega⟩) = invWindowMax k y := by
  refine le_antisymm ?_ ?_
  · rw [stateWindowMax_le_iff]
    refine ⟨invWindowMax_nonneg k y, fun i hi ↦ ?_⟩
    simp only [show (i : ℕ) ≠ 0 by omega, ↓reduceDIte]
    exact le_invWindowMax (by dsimp only; have := i.isLt; omega)
  · rw [invWindowMax_le_iff]
    refine ⟨stateWindowMax_nonneg k _, fun i hi ↦ ?_⟩
    have hle := le_stateWindowMax (u := fun j : Fin k ↦
      if _h : (j : ℕ) = 0 then invWindowMax k y - y ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩
      else y ⟨(j : ℕ) - 1, by omega⟩) (i := ⟨(i : ℕ) + 1, hi⟩) (by simp)
    simpa [show (i : ℕ) + 1 ≠ 0 by omega] using hle

/-- The invertible state-space evolution map $F_k : (\mathrm{Fin}\,k \to \mathbb{R}) \simeq
(\mathrm{Fin}\,k \to \mathbb{R})$ for $k \ge 1$ (`[NeZero k]`). -/
noncomputable def maxDiffStepEquiv (k : ℕ) [NeZero k] : (Fin k → ℝ) ≃ (Fin k → ℝ) where
  toFun u i := if h : (i : ℕ) + 1 < k then u ⟨(i : ℕ) + 1, h⟩
    else stateWindowMax k u - u ⟨0, NeZero.pos k⟩
  invFun y i := if _h : (i : ℕ) = 0 then
    invWindowMax k y - y ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩
    else y ⟨(i : ℕ) - 1, by omega⟩
  left_inv u := by
    ext i; dsimp only
    by_cases hi0 : (i : ℕ) = 0
    · have hk1 : ¬ ((k - 1) + 1 < k) := by omega
      simp only [hi0, ↓reduceDIte, invWindowMax_maxDiffForward, hk1]
      rw [show i = ⟨0, NeZero.pos k⟩ from Fin.ext hi0]; ring
    · simp only [hi0, ↓reduceDIte, show (i : ℕ) - 1 + 1 < k by omega]
      congr 1; ext; dsimp only; omega
  right_inv y := by
    ext i; dsimp only
    by_cases hi : (i : ℕ) + 1 < k
    · simp only [hi, ↓reduceDIte, show (i : ℕ) + 1 ≠ 0 by omega]; congr 1
    · simp only [hi, ↓reduceDIte, stateWindowMax_maxDiffBackward]
      rw [show i = ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ from
        Fin.ext (by dsimp only; omega)]
      ring

/-- Forward evaluation of `PaperLib.Dynamics.maxDiffStepEquiv`. -/
@[simp, grind =]
lemma maxDiffStepEquiv_apply (k : ℕ) [NeZero k] (u : Fin k → ℝ) (i : Fin k) :
    maxDiffStepEquiv k u i =
      if h : (i : ℕ) + 1 < k then u ⟨(i : ℕ) + 1, h⟩
      else stateWindowMax k u - u ⟨0, NeZero.pos k⟩ := by rfl

/-- Inverse evaluation of `PaperLib.Dynamics.maxDiffStepEquiv`. -/
@[simp, grind =]
lemma maxDiffStepEquiv_symm_apply (k : ℕ) [NeZero k] (y : Fin k → ℝ) (i : Fin k) :
    (maxDiffStepEquiv k).symm y i =
      if _h : (i : ℕ) = 0 then invWindowMax k y - y ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩
      else y ⟨(i : ℕ) - 1, by omega⟩ := by rfl

/-- Sharpness of the backward coordinate shift in `(maxDiffStepEquiv k).symm` for `2 ≤ k`. -/
theorem unshiftedInverse_not_rightInverse {k : ℕ} [NeZero k] (hk : 2 ≤ k) :
    let unshifted : (Fin k → ℝ) → (Fin k → ℝ) := fun y i ↦
      if (i : ℕ) = 0 then invWindowMax k y - y ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩
      else y i
    let y₀ : Fin k → ℝ := fun i ↦ if (i : ℕ) = 0 then 1 else 0
    maxDiffStepEquiv k (unshifted y₀) ≠ y₀ := by
  intro unshifted y₀ heq
  have h0 := congr_fun heq ⟨0, NeZero.pos k⟩
  rw [maxDiffStepEquiv_apply] at h0
  simp only [show (0 : ℕ) + 1 < k by omega, ↓reduceDIte, zero_add, unshifted, Nat.one_ne_zero,
    ↓reduceIte, y₀] at h0
  norm_num at h0

/-- Forward sequence orbit generated by iterating `PaperLib.Dynamics.maxDiffStepEquiv k`. -/
noncomputable def maxDiffSol {k : ℕ} [NeZero k] (u : Fin k → ℝ) : ℕ → ℝ :=
  fun n ↦ ((maxDiffStepEquiv k)^[n] u) ⟨0, NeZero.pos k⟩

/-- Definitional unfolding of `PaperLib.Dynamics.maxDiffSol`. -/
lemma maxDiffSol_def {k : ℕ} [NeZero k] (u : Fin k → ℝ) (n : ℕ) :
    maxDiffSol u n = ((maxDiffStepEquiv k)^[n] u) ⟨0, NeZero.pos k⟩ := by rfl

/-- Bilateral $\mathbb{Z}$-indexed orbit generated by iterating
`PaperLib.Dynamics.maxDiffStepEquiv k`. -/
noncomputable def maxDiffBilateralSol {k : ℕ} [NeZero k] (u : Fin k → ℝ) : ℤ → ℝ :=
  fun n ↦ (((maxDiffStepEquiv k : Equiv.Perm (Fin k → ℝ)) ^ n) u) ⟨0, NeZero.pos k⟩

/-- Definitional unfolding of `PaperLib.Dynamics.maxDiffBilateralSol`. -/
lemma maxDiffBilateralSol_def {k : ℕ} [NeZero k] (u : Fin k → ℝ) (n : ℤ) :
    maxDiffBilateralSol u n =
      (((maxDiffStepEquiv k : Equiv.Perm (Fin k → ℝ)) ^ n) u) ⟨0, NeZero.pos k⟩ := by rfl

private lemma zpow_maxDiffStepEquiv_succ_eq {k : ℕ} [NeZero k] (u : Fin k → ℝ) (n : ℤ) :
    ((maxDiffStepEquiv k : Equiv.Perm (Fin k → ℝ)) ^ (n + 1)) u =
      maxDiffStepEquiv k (((maxDiffStepEquiv k : Equiv.Perm (Fin k → ℝ)) ^ n) u) := by
  rw [add_comm n 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]

private lemma zpow_maxDiffStepEquiv_eq_maxDiffBilateralSol {k : ℕ} [NeZero k] (u : Fin k → ℝ)
    (i : Fin k) (n : ℤ) :
    (((maxDiffStepEquiv k : Equiv.Perm (Fin k → ℝ)) ^ n) u) i =
      maxDiffBilateralSol u (n + (i : ℤ)) := by
  rcases i with ⟨m, hm⟩
  induction m generalizing n with
  | zero => simp only [maxDiffBilateralSol_def, Nat.cast_zero, add_zero]
  | succ m ih =>
    have hstep := congr_fun (zpow_maxDiffStepEquiv_succ_eq u n) ⟨m, by omega⟩
    rw [maxDiffStepEquiv_apply] at hstep
    simp only [hm, ↓reduceDIte] at hstep
    rw [← hstep, ih (n + 1) (by omega)]
    congr 1; push_cast; ring

/-- The bilateral orbit extends `PaperLib.Dynamics.maxDiffSol u` from `ℕ` to `ℤ`. -/
@[simp]
lemma maxDiffBilateralSol_natCast {k : ℕ} [NeZero k] (u : Fin k → ℝ) (n : ℕ) :
    maxDiffBilateralSol u n = maxDiffSol u n := by
  rw [maxDiffBilateralSol_def, maxDiffSol_def, zpow_natCast]; rfl

lemma iterate_maxDiffStepEquiv_eq_maxDiffSol {k : ℕ} [NeZero k] (u : Fin k → ℝ)
    (i : Fin k) (n : ℕ) :
    ((maxDiffStepEquiv k)^[n] u) i = maxDiffSol u (n + (i : ℕ)) := by
  have hz := zpow_maxDiffStepEquiv_eq_maxDiffBilateralSol u i n
  rw [zpow_natCast, show (n : ℤ) + (i : ℤ) = ((n + (i : ℕ) : ℕ) : ℤ) by push_cast; ring,
    maxDiffBilateralSol_natCast] at hz
  exact hz

/-- On initial indices `i : Fin k`, `PaperLib.Dynamics.maxDiffSol u i` equals `u i`. -/
@[simp]
lemma maxDiffSol_coe_fin {k : ℕ} [NeZero k] (u : Fin k → ℝ) (i : Fin k) :
    maxDiffSol u i = u i := by
  simpa using (iterate_maxDiffStepEquiv_eq_maxDiffSol u i 0).symm

/-- Bilateral recurrence for `PaperLib.Dynamics.maxDiffBilateralSol u` on `ℤ`. -/
theorem maxDiffBilateralSol_step {k : ℕ} [NeZero k] (u : Fin k → ℝ) (n : ℤ) :
    maxDiffBilateralSol u (n + k) =
      (insert (0 : ℝ) ((Finset.Ioo 0 k).image
        (fun j : ℕ ↦ maxDiffBilateralSol u (n + (j : ℤ))))).max'
          (Finset.insert_nonempty _ _) - maxDiffBilateralSol u n := by
  let v := ((maxDiffStepEquiv k : Equiv.Perm (Fin k → ℝ)) ^ n) u
  have hv_last : ((maxDiffStepEquiv k : Equiv.Perm (Fin k → ℝ)) ^ (n + 1)) u
      ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ =
      stateWindowMax k v - v ⟨0, NeZero.pos k⟩ := by
    rw [zpow_maxDiffStepEquiv_succ_eq, maxDiffStepEquiv_apply]
    simp only [show ¬ (k - 1 + 1 < k) by omega, ↓reduceDIte]; rfl
  have hlhs : maxDiffBilateralSol u (n + k) =
      ((maxDiffStepEquiv k : Equiv.Perm (Fin k → ℝ)) ^ (n + 1)) u
        ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ := by
    rw [zpow_maxDiffStepEquiv_eq_maxDiffBilateralSol]
    congr 1; simp only [Nat.cast_sub (NeZero.pos k), Nat.cast_one]; ring
  have hv0 : v ⟨0, NeZero.pos k⟩ = maxDiffBilateralSol u n := by
    simpa [v] using zpow_maxDiffStepEquiv_eq_maxDiffBilateralSol u ⟨0, NeZero.pos k⟩ n
  have hwin : stateWindowMax k v =
      (insert (0 : ℝ) ((Finset.Ioo 0 k).image
        (fun j : ℕ ↦ maxDiffBilateralSol u (n + (j : ℤ))))).max'
          (Finset.insert_nonempty _ _) := by
    refine le_antisymm ?_ ?_
    · rw [stateWindowMax_le_iff]
      refine ⟨Finset.le_max' _ (0 : ℝ) (Finset.mem_insert_self (0 : ℝ) _), fun i hi ↦ ?_⟩
      have hv_i : v i = maxDiffBilateralSol u (n + (i : ℤ)) :=
        zpow_maxDiffStepEquiv_eq_maxDiffBilateralSol u i n
      rw [hv_i]
      exact Finset.le_max' (insert (0 : ℝ) ((Finset.Ioo 0 k).image
        (fun j : ℕ ↦ maxDiffBilateralSol u (n + (j : ℤ))))) _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_Ioo.mpr ⟨hi, i.isLt⟩)))
    · rw [finset_insert_zero_max_le_iff]
      refine ⟨stateWindowMax_nonneg k v, fun j hj ↦ ?_⟩
      rw [Finset.mem_Ioo] at hj
      simpa [← zpow_maxDiffStepEquiv_eq_maxDiffBilateralSol u ⟨j, hj.2⟩ n] using
        le_stateWindowMax (u := v) (i := ⟨j, hj.2⟩) hj.1
  rw [hlhs, hv_last, hwin, hv0]

/-- Every `PaperLib.Dynamics.maxDiffSol u` solves the $k$-th order max-type difference equation. -/
theorem isMaxDiffSol_maxDiffSol {k : ℕ} [NeZero k] (u : Fin k → ℝ) :
    IsMaxDiffSol k (maxDiffSol u) := by
  intro n
  have hnk : ((n + k : ℕ) : ℤ) = (n : ℤ) + (k : ℤ) := by push_cast; ring
  have hfun : (fun j : ℕ ↦ maxDiffBilateralSol u ((n : ℤ) + (j : ℤ))) =
      fun j : ℕ ↦ maxDiffSol u (n + j) := by
    ext j; rw [← show ((n + j : ℕ) : ℤ) = (n : ℤ) + (j : ℤ) by push_cast; ring,
      maxDiffBilateralSol_natCast]
  rw [← maxDiffBilateralSol_natCast, hnk, ← maxDiffBilateralSol_natCast u n,
    maxDiffBilateralSol_step u n, hfun, seqWindowMax_def]

/-- Any solution ($k \ge 1$) equals `PaperLib.Dynamics.maxDiffSol (fun i : Fin k ↦ x i)`. -/
theorem IsMaxDiffSol.eq_maxDiffSol {k : ℕ} [NeZero k] {x : ℕ → ℝ} (hx : IsMaxDiffSol k x) :
    x = maxDiffSol (fun i : Fin k ↦ x i) :=
  hx.eq_of_eq_on_lt (isMaxDiffSol_maxDiffSol _) fun i hi ↦ by
    simpa using (maxDiffSol_coe_fin (fun j : Fin k ↦ x j) ⟨i, hi⟩).symm

/-- Sequence minimal period equals state-space minimal period under `maxDiffStepEquiv k`. -/
theorem seqPeriod_maxDiffSol_eq_minimalPeriod {k : ℕ} [NeZero k] (u : Fin k → ℝ) :
    Dynamics.seqPeriod (maxDiffSol u) = Function.minimalPeriod (maxDiffStepEquiv k) u := by
  rw [Dynamics.seqPeriod_def, Function.minimalPeriod_eq_sInf_n_pos_IsPeriodicPt]
  congr 1; ext p; refine and_congr_right fun _ ↦ ?_
  simp only [Function.Periodic, Function.IsPeriodicPt, Function.IsFixedPt]
  constructor
  · intro hper; ext i; rw [iterate_maxDiffStepEquiv_eq_maxDiffSol, add_comm]
    simpa [maxDiffSol_coe_fin] using hper i
  · intro hfp n
    rw [maxDiffSol_def, maxDiffSol_def, add_comm n p, Function.iterate_add_apply,
      ← Function.iterate_add_apply, add_comm p n, Function.iterate_add_apply, hfp]

/-- The set of all minimal positive periods realized by solutions of order $k$. -/
def maxDiffPeriods (k : ℕ) : Set ℕ :=
  {p : ℕ | 0 < p ∧ ∃ x : ℕ → ℝ, IsMaxDiffSol k x ∧ Dynamics.seqPeriod x = p}

/-- Membership characterization for `PaperLib.Dynamics.maxDiffPeriods`. -/
@[grind =]
lemma mem_maxDiffPeriods_iff (k p : ℕ) :
    p ∈ maxDiffPeriods k ↔
      0 < p ∧ ∃ x : ℕ → ℝ, IsMaxDiffSol k x ∧ Dynamics.seqPeriod x = p := Iff.rfl

/-- Characterization of `PaperLib.Dynamics.maxDiffPeriods k` via `Function.minimalPeriod`. -/
lemma mem_maxDiffPeriods_iff_minimalPeriod {k : ℕ} [NeZero k] (p : ℕ) :
    p ∈ maxDiffPeriods k ↔
      0 < p ∧ ∃ u : Fin k → ℝ, Function.minimalPeriod (maxDiffStepEquiv k) u = p := by
  rw [mem_maxDiffPeriods_iff]; refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨x, hx, hp⟩; refine ⟨fun i ↦ x i, ?_⟩
    rw [← seqPeriod_maxDiffSol_eq_minimalPeriod, ← hx.eq_maxDiffSol, hp]
  · rintro ⟨u, hu⟩
    exact ⟨maxDiffSol u, isMaxDiffSol_maxDiffSol u,
      (seqPeriod_maxDiffSol_eq_minimalPeriod u).trans hu⟩

end StateSpace

section GeneralK

/-- For $k \ge 2$, the only constant solution is the zero sequence. -/
theorem IsMaxDiffSol.const_eq_zero {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc : IsMaxDiffSol k (fun _ ↦ c)) : c = 0 := by
  have h0 := hc 0; dsimp only at h0
  have hmax : seqWindowMax k (fun _ ↦ c) 0 = max c 0 := le_antisymm
    (seqWindowMax_le_iff.mpr ⟨le_max_right _ _, fun _ _ _ ↦ le_max_left _ _⟩)
    (max_le (le_seqWindowMax (x := fun _ ↦ c) Nat.zero_lt_one (by omega))
      (seqWindowMax_nonneg _ _ _))
  rw [hmax] at h0
  rcases le_total c 0 with hc0 | hc0
  · rw [max_eq_right hc0] at h0; linarith
  · rw [max_eq_left hc0] at h0; linarith

/-- For $k \ge 2$, a solution has minimal period $1$ iff it vanishes identically. -/
theorem IsMaxDiffSol.seqPeriod_eq_one_iff {k : ℕ} (hk : 2 ≤ k) {x : ℕ → ℝ}
    (hx : IsMaxDiffSol k x) : Dynamics.seqPeriod x = 1 ↔ x = 0 := by
  constructor
  · intro hp
    have hper : Function.Periodic x 1 := hp ▸ Dynamics.periodic_seqPeriod x
    have hconst : x = fun _ ↦ x 0 := funext fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih => rw [← ih]; simpa [Nat.add_comm] using hper n
    rw [hconst] at hx; rw [hconst, hx.const_eq_zero hk]; rfl
  · rintro rfl
    have hne : {p : ℕ | 0 < p ∧ Function.Periodic (0 : ℕ → ℝ) p}.Nonempty :=
      ⟨1, Nat.zero_lt_one, fun _ ↦ rfl⟩
    have hpos : 0 < Dynamics.seqPeriod (0 : ℕ → ℝ) := (Nat.sInf_mem hne).1
    have hle : Dynamics.seqPeriod (0 : ℕ → ℝ) ≤ 1 :=
      Nat.le_of_dvd Nat.zero_lt_one (Dynamics.seqPeriod_dvd_of_periodic (fun _ ↦ rfl))
    omega

/-- For every $k \ge 2$, $1 \in \mathrm{Per}(F_k)$. -/
theorem one_mem_maxDiffPeriods {k : ℕ} (hk : 2 ≤ k) : 1 ∈ maxDiffPeriods k := by
  have hsol : IsMaxDiffSol k (0 : ℕ → ℝ) := fun n ↦ by
    have hw : seqWindowMax k (0 : ℕ → ℝ) n = 0 := le_antisymm
      (seqWindowMax_le_iff.mpr ⟨le_rfl, fun _ _ _ ↦ le_rfl⟩) (seqWindowMax_nonneg _ _ _)
    simp [hw]
  exact ⟨Nat.zero_lt_one, 0, hsol, (hsol.seqPeriod_eq_one_iff hk).mpr rfl⟩

/-- Positive scalar multiplication preserves `Dynamics.seqPeriod`. -/
lemma seqPeriod_const_mul {α : ℝ} (hα : 0 < α) (x : ℕ → ℝ) :
    Dynamics.seqPeriod (fun n ↦ α * x n) = Dynamics.seqPeriod x :=
  Dynamics.seqPeriod_comp_injective x (mul_right_injective₀ hα.ne')

/-- For every $k \ge 4$, $2k \in \mathrm{Per}(F_k)$, realized by $(0, 1, 0, 1, \dots, 1)$. -/
theorem two_mul_mem_maxDiffPeriods {k : ℕ} (hk : 4 ≤ k) : 2 * k ∈ maxDiffPeriods k := by
  let P : ℕ → Prop := fun r ↦ r = 0 ∨ r = 2 ∨ (k ≤ r ∧ r ≠ k ∧ r ≠ k + 2)
  let y : ℕ → ℝ := fun n ↦ if P (n % (2 * k)) then 0 else 1
  have hy_per : Function.Periodic y (2 * k) := fun n ↦ by dsimp only [y]; rw [Nat.add_mod_right]
  have hy_add_k : ∀ n : ℕ, y (n + k) = 1 - y n := fun n ↦ by
    have hm : n % (2 * k) < 2 * k := Nat.mod_lt n (by omega)
    have hmod_step : (n + k) % (2 * k) =
        if n % (2 * k) < k then n % (2 * k) + k else n % (2 * k) - k := by
      rw [Nat.add_mod_eq_ite, Nat.mod_eq_of_lt (by omega : k < 2 * k)]; split_ifs <;> omega
    have hflip : ∀ r' : ℕ, r' < 2 * k →
        (P (if r' < k then r' + k else r' - k) ↔ ¬ P r') := fun r' _ ↦ by
      dsimp only [P]; split_ifs <;> omega
    dsimp only [y]; rw [hmod_step]
    by_cases hp : P (n % (2 * k))
    · have hq := fun h ↦ ((hflip _ hm).mp h) hp
      rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hp)),
        ite_eq_right_iff.mpr (fun h ↦ False.elim (hq h))]; norm_num
    · have hq := (hflip _ hm).mpr hp
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hp h)),
        ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hq))]; norm_num
  have hy_win : ∀ n : ℕ, seqWindowMax k y n = 1 := fun n ↦ by
    refine le_antisymm (seqWindowMax_le_iff.mpr ⟨by norm_num, fun j _ _ ↦ by
      dsimp only [y]; split_ifs <;> norm_num⟩) ?_
    set r := n % (2 * k); have hr : r < 2 * k := Nat.mod_lt n (by omega)
    have hmem : ∃ j : ℕ, 0 < j ∧ j < k ∧ y (n + j) = 1 := by
      by_cases h0 : r = 0
      · refine ⟨1, Nat.zero_lt_one, by omega, ?_⟩
        dsimp only [y]; rw [Nat.add_mod, show n % (2 * k) = 0 from h0, zero_add,
          Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
        exact ite_eq_right_iff.mpr (by dsimp only [P]; intro h; omega)
      · by_cases h1 : r < k
        · refine ⟨k - r, by omega, by omega, ?_⟩
          dsimp only [y]; rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : k - r < 2 * k),
            show n % (2 * k) + (k - r) = k by omega, Nat.mod_eq_of_lt (by omega)]
          exact ite_eq_right_iff.mpr (by dsimp only [P]; intro h; omega)
        · by_cases h2 : r ≤ k + 1
          · refine ⟨k + 2 - r, by omega, by omega, ?_⟩
            dsimp only [y]; rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : k + 2 - r < 2 * k),
              show n % (2 * k) + (k + 2 - r) = k + 2 by omega, Nat.mod_eq_of_lt (by omega)]
            exact ite_eq_right_iff.mpr (by dsimp only [P]; intro h; omega)
          · refine ⟨2 * k + 1 - r, by omega, by omega, ?_⟩
            dsimp only [y]; rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 * k + 1 - r < 2 * k),
              show n % (2 * k) + (2 * k + 1 - r) = 2 * k + 1 by omega, Nat.add_mod,
              Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
            exact ite_eq_right_iff.mpr (by dsimp only [P]; intro h; omega)
    obtain ⟨j, hj0, hjk, hj1⟩ := hmem
    exact hj1 ▸ le_seqWindowMax hj0 hjk
  have hy_sol : IsMaxDiffSol k y := fun n ↦ by rw [hy_win n, hy_add_k n]
  have hy_triple_two : y 2 = 0 ∧ y 3 = 1 ∧ y 4 = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only [y, P] <;>
      rw [Nat.mod_eq_of_lt (by omega)]
    · exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Or.inr (Or.inl rfl))))
    · exact ite_eq_right_iff.mpr (by intro h; omega)
    · exact ite_eq_right_iff.mpr (by intro h; omega)
  have hy_triple_unique :
      ∀ r : ℕ, r < 2 * k → y r = 0 → y (r + 1) = 1 → y (r + 2) = 1 → r = 2 := by
    intro r hr h0 h1 h2
    have hrm : r % (2 * k) = r := Nat.mod_eq_of_lt hr
    have hp0 : P r := by
      by_contra hn; dsimp only [y] at h0; rw [hrm] at h0
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hn h))] at h0; norm_num at h0
    rcases hp0 with rfl | rfl | ⟨_, _, _⟩
    · have h2m : (0 + 2) % (2 * k) = 2 := Nat.mod_eq_of_lt (by omega)
      dsimp only [y] at h2; rw [h2m, ite_eq_left_iff.mpr
        (fun h ↦ False.elim (h (Or.inr (Or.inl rfl))))] at h2
      norm_num at h2
    · rfl
    · have h1_lt : r + 1 < 2 * k := by
        by_contra hge
        dsimp only [y] at h1; rw [show r + 1 = 2 * k by omega, Nat.mod_self,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Or.inl rfl)))] at h1
        norm_num at h1
      have hnp1 : ¬ P (r + 1) := by
        intro hp; dsimp only [y] at h1; rw [Nat.mod_eq_of_lt h1_lt] at h1
        rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn hp))] at h1; norm_num at h1
      have hr_eq : r = k + 1 := by
        by_contra hne; exact hnp1 (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
      subst hr_eq
      dsimp only [y] at h2; rw [Nat.mod_eq_of_lt (by omega : k + 1 + 2 < 2 * k),
        ite_eq_left_iff.mpr (fun hn ↦ False.elim
          (hn (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))))] at h2
      norm_num at h2
  have hy_per_eq : Dynamics.seqPeriod y = 2 * k := by
    apply Nat.dvd_antisymm (Dynamics.seqPeriod_dvd_of_periodic hy_per)
    set p := Dynamics.seqPeriod y
    have hp_pos : 0 < p := by
      have hne : {q : ℕ | 0 < q ∧ Function.Periodic y q}.Nonempty := ⟨2 * k, by omega, hy_per⟩
      exact (Nat.sInf_mem hne).1
    have hp_le : p ≤ 2 * k := Nat.le_of_dvd (by omega) (Dynamics.seqPeriod_dvd_of_periodic hy_per)
    have hmod_eq : ∀ t : ℕ, y ((2 + p) % (2 * k) + t) = y (2 + t) := fun t ↦ by
      have h1 : y ((2 + p) % (2 * k) + t) = y ((2 + p) + t) := by
        dsimp only [y]; congr 1; simp only [Nat.add_mod, Nat.mod_mod]
      rw [h1, show 2 + p + t = 2 + t + p by omega, Dynamics.periodic_seqPeriod y (2 + t)]
    have hr_eq : (2 + p) % (2 * k) = 2 := hy_triple_unique _ (Nat.mod_lt _ (by omega))
      ((hmod_eq 0).trans hy_triple_two.1) ((hmod_eq 1).trans hy_triple_two.2.1)
      ((hmod_eq 2).trans hy_triple_two.2.2)
    have hdvd_p : 2 * k ∣ p := by
      have hp_eq : p = 2 * k := by
        by_cases h2p : 2 + p < 2 * k
        · rw [Nat.mod_eq_of_lt h2p] at hr_eq; omega
        · have hge : 2 * k ≤ 2 + p := by omega
          have hsub : (2 + p) % (2 * k) = 2 + p - 2 * k := by
            rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
          omega
      rw [hp_eq]
    exact hdvd_p
  exact ⟨by omega, y, hy_sol, hy_per_eq⟩

private lemma periodic_two_eval_even {α : Type*} {x : ℕ → α} (hper : Function.Periodic x 2)
    (j : ℕ) : x (2 * j) = x 0 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [show 2 * (j + 1) = 2 * j + 2 by omega, hper]; exact ih

private lemma periodic_two_eval_odd {α : Type*} {x : ℕ → α} (hper : Function.Periodic x 2)
    (j : ℕ) : x (2 * j + 1) = x 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 2 by omega, hper]; exact ih

/-- Characterization of minimal period $2$ for $k \ge 3$. -/
theorem IsMaxDiffSol.seqPeriod_eq_two_iff {k : ℕ} (hk : 3 ≤ k) {x : ℕ → ℝ}
    (hx : IsMaxDiffSol k x) :
    Dynamics.seqPeriod x = 2 ↔
      ∃ a > 0, (∀ j : ℕ, x (2 * j) = a ∧ x (2 * j + 1) = 0) ∨
        (∀ j : ℕ, x (2 * j) = 0 ∧ x (2 * j + 1) = a) := by
  constructor
  · intro hp
    have hper : Function.Periodic x 2 := hp ▸ Dynamics.periodic_seqPeriod x
    have hne : x 0 ≠ x 1 := fun heq ↦ by
      have h1 : Function.Periodic x 1 := fun n ↦ by
        rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [show j + j + 1 = 2 * j + 1 by omega, show j + j = 2 * j by omega,
            periodic_two_eval_even hper j, periodic_two_eval_odd hper j, heq]
        · rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, periodic_two_eval_even hper (j + 1),
            periodic_two_eval_odd hper j, heq]
      have hdvd := Dynamics.seqPeriod_dvd_of_periodic h1; rw [hp] at hdvd; omega
    have hwin_eq : ∀ n : ℕ, seqWindowMax k x n = max (x 0) (max (x 1) 0) := fun n ↦ by
      refine le_antisymm (seqWindowMax_le_iff.mpr ⟨le_max_of_le_right (le_max_right _ _),
        fun j _ _ ↦ by
          rcases Nat.even_or_odd (n + j) with ⟨r, hr⟩ | ⟨r, hr⟩
          · rw [hr, show r + r = 2 * r by omega, periodic_two_eval_even hper]; exact le_max_left _ _
          · rw [hr, periodic_two_eval_odd hper]; exact le_max_of_le_right (le_max_left _ _)⟩) ?_
      rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have h0' : x (j + j + 2) = x 0 := by
          rw [show j + j + 2 = 2 * (j + 1) by omega, periodic_two_eval_even hper]
        have h1' : x (j + j + 1) = x 1 := by
          rw [show j + j + 1 = 2 * j + 1 by omega, periodic_two_eval_odd hper]
        exact max_le (h0' ▸ le_seqWindowMax (by omega) (by omega))
          (max_le (h1' ▸ le_seqWindowMax (by omega) (by omega)) (seqWindowMax_nonneg _ _ _))
      · have h0' : x (2 * j + 1 + 1) = x 0 := by
          rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, periodic_two_eval_even hper]
        have h1' : x (2 * j + 1 + 2) = x 1 := by
          rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, periodic_two_eval_odd hper]
        exact max_le (h0' ▸ le_seqWindowMax (by omega) (by omega))
          (max_le (h1' ▸ le_seqWindowMax (by omega) (by omega)) (seqWindowMax_nonneg _ _ _))
    have h0 := hx 0; have h1 := hx 1; rw [hwin_eq 0] at h0; rw [hwin_eq 1] at h1
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [zero_add, show m + m = 2 * m by omega, periodic_two_eval_even hper m] at h0
      rw [show 1 + (m + m) = 2 * m + 1 by omega, periodic_two_eval_odd hper m] at h1
      exact False.elim (hne (by linarith))
    · rw [zero_add, periodic_two_eval_odd hper m] at h0
      rcases lt_trichotomy (x 0) (x 1) with hlt | heq | hgt
      · have hx1_pos : 0 < x 1 := by
          by_contra hx1_le; push Not at hx1_le
          have hm0 : max (x 0) (max (x 1) 0) = 0 := by
            rw [max_eq_right hx1_le, max_eq_right (le_trans hlt.le hx1_le)]
          linarith
        have hmax_eq : max (x 0) (max (x 1) 0) = x 1 := by
          rw [max_eq_left hx1_pos.le, max_eq_right hlt.le]
        exact ⟨x 1, hx1_pos, Or.inr fun j ↦ ⟨by rw [periodic_two_eval_even hper j]; linarith,
          periodic_two_eval_odd hper j⟩⟩
      · exact False.elim (hne heq)
      · have hx0_pos : 0 < x 0 := by
          by_contra hx0_le; push Not at hx0_le
          have hm0 : max (x 0) (max (x 1) 0) = 0 := by
            rw [max_eq_right (le_trans hgt.le hx0_le), max_eq_right hx0_le]
          linarith
        have hmax_eq : max (x 0) (max (x 1) 0) = x 0 := max_eq_left (max_le hgt.le hx0_pos.le)
        exact ⟨x 0, hx0_pos, Or.inl fun j ↦ ⟨periodic_two_eval_even hper j,
          by rw [periodic_two_eval_odd hper j]; linarith⟩⟩
  · rintro ⟨a, ha, h_alt⟩
    have hper2 : Function.Periodic x 2 := fun n ↦ by
      rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rcases h_alt with h | h <;>
          rw [show j + j + 2 = 2 * (j + 1) by omega, show j + j = 2 * j by omega, (h _).1, (h _).1]
      · rcases h_alt with h | h <;>
          rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega, (h _).2, (h _).2]
    have hne : x 0 ≠ x 1 := by
      rcases h_alt with h | h
      · rw [show (0 : ℕ) = 2 * 0 by omega, show (1 : ℕ) = 2 * 0 + 1 by omega, (h 0).1, (h 0).2]
        exact ha.ne'
      · rw [show (0 : ℕ) = 2 * 0 by omega, show (1 : ℕ) = 2 * 0 + 1 by omega, (h 0).1, (h 0).2]
        exact ha.ne
    have hpos : 0 < Dynamics.seqPeriod x := by
      have hne_set : {p : ℕ | 0 < p ∧ Function.Periodic x p}.Nonempty := ⟨2, by omega, hper2⟩
      exact (Nat.sInf_mem hne_set).1
    have hne1 : Dynamics.seqPeriod x ≠ 1 :=
      fun h1 ↦ hne ((h1 ▸ Dynamics.periodic_seqPeriod x) 0).symm
    have hle2 := Nat.le_of_dvd (by omega) (Dynamics.seqPeriod_dvd_of_periodic hper2)
    omega

/-- For $k \ge 3$, $2 \in \mathrm{Per}(F_k)$ if and only if $k$ is odd. -/
theorem two_mem_maxDiffPeriods_iff_odd {k : ℕ} (hk : 3 ≤ k) :
    2 ∈ maxDiffPeriods k ↔ Odd k := by
  constructor
  · rintro ⟨_, x, hx, hp⟩
    obtain ⟨a, ha, h_alt⟩ := (hx.seqPeriod_eq_two_iff hk).mp hp
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
    · exfalso
      rcases h_alt with h | h
      · have heq := hx 0; rw [zero_add, show m + m = 2 * m by omega, (h m).1, (h 0).1] at heq
        have hw : seqWindowMax (2 * m) x 0 = a := by
          refine le_antisymm ?_ (by rw [← (h 1).1]; exact le_seqWindowMax (by omega) (by omega))
          rw [seqWindowMax_le_iff]
          refine ⟨ha.le, fun j _ _ ↦ ?_⟩
          rcases Nat.even_or_odd j with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · rw [show 0 + (r + r) = 2 * r by omega, (h r).1]
          · rw [zero_add, (h r).2]; exact ha.le
        rw [hw] at heq; linarith
      · have heq := hx 1; rw [show 1 + (m + m) = 2 * m + 1 by omega, (h m).2, (h 0).2] at heq
        have hw : seqWindowMax (m + m) x 1 = a := by
          refine le_antisymm ?_ ?_
          · rw [seqWindowMax_le_iff]
            refine ⟨ha.le, fun j _ _ ↦ ?_⟩
            rcases Nat.even_or_odd (1 + j) with ⟨r, hr⟩ | ⟨r, hr⟩
            · rw [hr, show r + r = 2 * r by omega, (h r).1]; exact ha.le
            · rw [hr, (h r).2]
          · have h2 : x (1 + 2) = a := (h 1).2
            rw [← h2]
            exact le_seqWindowMax (by omega) (by omega)
        rw [show m + m = 2 * m by omega] at heq
        rw [show m + m = 2 * m by omega] at hw
        rw [hw] at heq; linarith
    · exact hodd
  · rintro ⟨m, rfl⟩
    let y : ℕ → ℝ := fun n ↦ if Even n then 1 else 0
    have hy_sol : IsMaxDiffSol (2 * m + 1) y := fun n ↦ by
      have hwin : seqWindowMax (2 * m + 1) y n = 1 := le_antisymm
        (seqWindowMax_le_iff.mpr ⟨zero_le_one,
          fun j _ _ ↦ by dsimp only [y]; split_ifs <;> norm_num⟩)
        (by rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
            · have h2 : y (r + r + 2) = 1 :=
                ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨r + 1, by omega⟩))
              rw [← h2]; exact le_seqWindowMax (by omega) (by omega)
            · have h1 : y (2 * r + 1 + 1) = 1 :=
                ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨r + 1, by omega⟩))
              rw [← h1]; exact le_seqWindowMax (by omega) (by omega))
      rw [hwin]; dsimp only [y]
      rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · rw [ite_eq_right_iff.mpr (by rintro ⟨q, hq⟩; omega),
          ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨r, rfl⟩))]; norm_num
      · rw [ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨r + m + 1, by omega⟩)),
          ite_eq_right_iff.mpr (by rintro ⟨q, hq⟩; omega)]; norm_num
    have hy_per : Dynamics.seqPeriod y = 2 := (hy_sol.seqPeriod_eq_two_iff hk).mpr
      ⟨1, zero_lt_one, Or.inl fun j ↦ ⟨ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn ⟨j, by omega⟩)),
        ite_eq_right_iff.mpr (by rintro ⟨q, hq⟩; omega)⟩⟩
    exact ⟨by omega, y, hy_sol, hy_per⟩

/-- Every periodic solution attains a non-negative global maximum on `{0, ..., p - 1}`. -/
theorem IsMaxDiffSol.exists_nonneg_max_of_periodic {k p : ℕ} (hp : 0 < p) {x : ℕ → ℝ}
    (hx : IsMaxDiffSol k x) (hper : Function.Periodic x p) :
    ∃ m₀ < p, 0 ≤ x m₀ ∧ ∀ n : ℕ, x n ≤ x m₀ := by
  obtain ⟨m₀, hm₀, hmax⟩ := (Finset.range p).exists_max_image x ⟨0, Finset.mem_range.mpr hp⟩
  have hbound : ∀ n : ℕ, x n ≤ x m₀ := fun n ↦ by
    have hdiv := hper.nat_mul (n / p) (n % p)
    rw [Nat.cast_id, show n % p + n / p * p = n by rw [mul_comm, Nat.mod_add_div]] at hdiv
    rw [hdiv]; exact hmax (n % p) (Finset.mem_range.mpr (Nat.mod_lt n hp))
  have hm₀_nonneg : 0 ≤ x m₀ := by
    by_contra hneg; push Not at hneg
    have hw : seqWindowMax k x 0 = 0 := le_antisymm
      (seqWindowMax_le_iff.mpr ⟨le_rfl, fun j _ _ ↦ (hbound (0 + j)).trans hneg.le⟩)
      (seqWindowMax_nonneg _ _ _)
    have hstep := hx 0; rw [zero_add, hw] at hstep; linarith [hbound 0, hbound k]
  exact ⟨m₀, Finset.mem_range.mp hm₀, hm₀_nonneg, hbound⟩

/-- Any non-positive periodic solution vanishes identically. -/
theorem IsMaxDiffSol.eq_zero_of_forall_nonpos_of_periodic {k p : ℕ} (hp : 0 < p)
    {x : ℕ → ℝ} (hx : IsMaxDiffSol k x) (hper : Function.Periodic x p)
    (hnonpos : ∀ j < p, x j ≤ 0) : x = 0 := by
  obtain ⟨m₀, hm₀_lt, hm₀_nonneg, hbound⟩ := hx.exists_nonneg_max_of_periodic hp hper
  have hx_nonpos : ∀ n : ℕ, x n ≤ 0 := fun n ↦
    (hbound n).trans_eq (le_antisymm (hnonpos m₀ hm₀_lt) hm₀_nonneg)
  have hw_zero : ∀ n : ℕ, seqWindowMax k x n = 0 := fun n ↦
    le_antisymm (seqWindowMax_le_iff.mpr ⟨le_rfl, fun _ _ _ ↦ hx_nonpos _⟩)
      (seqWindowMax_nonneg _ _ _)
  have hx_zero : x = 0 := funext fun n ↦ by
    have h1 := hx n; rw [hw_zero n] at h1
    have hle1 : x n ≤ (0 : ℝ) := hx_nonpos n
    have hle2 : x (n + k) ≤ (0 : ℝ) := hx_nonpos (n + k)
    change x n = (0 : ℝ)
    linarith [hle1, hle2, h1]
  exact hx_zero

private lemma mod_sub_periodic_eval {p : ℕ} (hp : 0 < p) {x : ℕ → ℝ} (hper : Function.Periodic x p)
    (k j : ℕ) (hjk : j ≤ k * p) :
    x (k * p - j) = x ((p - j % p) % p) := by
  have hdiv := hper.nat_mul ((k * p - j) / p) ((k * p - j) % p)
  rw [Nat.cast_id, show (k * p - j) % p + (k * p - j) / p * p = k * p - j by
    rw [mul_comm ((k * p - j) / p) p, Nat.mod_add_div]] at hdiv
  rw [hdiv]; congr 1
  have hjm : j % p < p := Nat.mod_lt j hp
  have hj_div : (j / p) * p + j % p = j := by rw [mul_comm, Nat.div_add_mod]
  by_cases hjmod0 : j % p = 0
  · have hsplit0 : k * p - j = (k - j / p) * p := by
      have hsub1 := Nat.sub_mul k (j / p) p; omega
    rw [hsplit0, Nat.mul_mod_left, hjmod0, Nat.sub_zero, Nat.mod_self]
  · have hpos_mul : 1 ≤ k - j / p := by
      have hj_mul_le : (j / p) * p ≤ k * p := by omega
      have hj_div_le : j / p ≤ k := Nat.le_of_mul_le_mul_right hj_mul_le hp
      by_contra hlt; have heq : j / p = k := by omega
      rw [heq] at hj_div; omega
    have hsplit : k * p - j = (k - j / p - 1) * p + (p - j % p) := by
      have hsub1 := Nat.sub_mul k (j / p) p
      have hsub2 : (k - j / p - 1) * p + p = (k - j / p) * p := by
        calc (k - j / p - 1) * p + p = (k - j / p - 1 + 1) * p := by rw [Nat.add_mul, Nat.one_mul]
          _ = (k - j / p) * p := by rw [Nat.sub_add_cancel hpos_mul]
      omega
    rw [hsplit, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]

/-- Sign window around a global maximum $x_0$ for $k \ge 2$, $p \ge 2$. -/
theorem IsMaxDiffSol.sign_window_of_isMax {k p : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p) {x : ℕ → ℝ}
    (hx : IsMaxDiffSol k x) (hper : Function.Periodic x p) (hmax : ∀ m : ℕ, x m ≤ x 0) :
    (∀ j < k, 0 ≤ x j) ∧ x k ≤ 0 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k - 1 → 0 ≤ x ((p - j % p) % p)) ∧
      x ((p - k % p) % p) ≤ 0 := by
  have hp_pos : 0 < p := by omega
  have hper_mul : ∀ q r : ℕ, x (r + q * p) = x r := fun q r ↦ by
    simpa [Nat.cast_id] using hper.nat_mul q r
  have h0_nonneg : 0 ≤ x 0 := by
    by_contra hneg; push Not at hneg
    have hw : seqWindowMax k x 0 = 0 := le_antisymm
      (seqWindowMax_le_iff.mpr ⟨le_rfl, fun j _ _ ↦ (hmax (0 + j)).trans hneg.le⟩)
      (seqWindowMax_nonneg _ _ _)
    have h0 := hx 0; rw [zero_add, hw] at h0; linarith [hmax k]
  have hw_le : ∀ m : ℕ, seqWindowMax k x m ≤ x 0 := fun m ↦
    seqWindowMax_le_iff.mpr ⟨h0_nonneg, fun j _ _ ↦ hmax _⟩
  have hback_eq : ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 →
      x ((p - j % p) % p) = x 0 - x (k - j) ∧ 0 ≤ x (k - j) ∧ 0 ≤ x ((p - j % p) % p) := by
    intro j hj1 hjk
    have hj_lt_kp : j ≤ k * p := le_trans (by omega) (Nat.le_mul_of_pos_right k hp_pos)
    set n := k * p - j
    have hwn : seqWindowMax k x n = x 0 := le_antisymm (hw_le n)
      (by rw [← show x (n + j) = x 0 by rw [Nat.sub_add_cancel hj_lt_kp, ← zero_add (k * p),
        hper_mul k 0]]; exact le_seqWindowMax (by omega) (by omega))
    have hn_step := hx n; rw [hwn] at hn_step
    rw [show n + k = (k - j) + k * p by omega, hper_mul,
      mod_sub_periodic_eval hp_pos hper k j hj_lt_kp] at hn_step
    exact ⟨by linarith, by linarith [hmax ((p - j % p) % p)], by linarith [hmax (k - j)]⟩
  have hxk_le : x k ≤ 0 := by have h0 := hx 0; rw [zero_add] at h0; linarith [hw_le 0]
  have hforw : ∀ j < k, 0 ≤ x j := fun j hjk ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · exact h0_nonneg
    · simpa [show k - (k - j) = j by omega] using (hback_eq (k - j) (by omega) (by omega)).2.1
  have hback_neg : x ((p - k % p) % p) ≤ 0 := by
    have hk_le_kp : k ≤ k * p := Nat.le_mul_of_pos_right k hp_pos
    have hn_step := hx (k * p - k)
    rw [show k * p - k + k = 0 + k * p by omega, hper_mul,
      mod_sub_periodic_eval hp_pos hper k k hk_le_kp] at hn_step
    linarith [hw_le (k * p - k)]
  exact ⟨hforw, hxk_le, fun j hj1 hjk ↦ (hback_eq j hj1 hjk).2.2, hback_neg⟩

/-- Simplified sign window around a global maximum $x_0$ when $k \le p$. -/
theorem IsMaxDiffSol.sign_window_of_isMax_of_le {k p : ℕ} (hk : 2 ≤ k) (hp : 2 ≤ p) (hkp : k ≤ p)
    {x : ℕ → ℝ} (hx : IsMaxDiffSol k x) (hper : Function.Periodic x p)
    (hmax : ∀ m : ℕ, x m ≤ x 0) :
    (∀ j : ℕ, 1 ≤ j → j ≤ k - 1 → x (p - j) = x 0 - x (k - j) ∧ 0 ≤ x (p - j)) ∧
      x (p - k) ≤ 0 := by
  have hwin := hx.sign_window_of_isMax hk hp hper hmax
  have hper_mul : ∀ q r : ℕ, x (r + q * p) = x r := fun q r ↦ by
    simpa [Nat.cast_id] using hper.nat_mul q r
  refine ⟨fun j hj1 hjk ↦ ?_, ?_⟩
  · have hjp : j < p := by omega
    have hj_mod : (p - j % p) % p = p - j := by
      rw [Nat.mod_eq_of_lt hjp, Nat.mod_eq_of_lt (by omega)]
    have hstep := hx (p - j)
    have hwin_eq : seqWindowMax k x (p - j) = x 0 := le_antisymm
      (seqWindowMax_le_iff.mpr ⟨hwin.1 0 (by omega), fun _ _ _ ↦ hmax _⟩)
      (by rw [← show x (p - j + j) = x 0 by rw [Nat.sub_add_cancel hjp.le, ← zero_add p, hper 0]]
          exact le_seqWindowMax (by omega) (by omega))
    rw [hwin_eq, show p - j + k = (k - j) + 1 * p by omega, hper_mul 1 (k - j)] at hstep
    exact ⟨by linarith, hj_mod ▸ hwin.2.2.1 j hj1 hjk⟩
  · by_cases hlt : k < p
    · rw [← show (p - k % p) % p = p - k by rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)]]
      exact hwin.2.2.2
    · obtain rfl : k = p := by omega
      rw [Nat.sub_self, ← show (k - k % k) % k = 0 by rw [Nat.mod_self, Nat.sub_zero, Nat.mod_self]]
      exact hwin.2.2.2

end GeneralK

section Lyapunov

/-- The Barbeau--Tanny piecewise-linear invariant on `Fin k → ℝ`. -/
noncomputable def maxDiffLyapunov (k : ℕ) (u : Fin k → ℝ) : ℝ :=
  (insert (0 : ℝ) ((Finset.univ : Finset (Fin k)).image u)).max' (Finset.insert_nonempty _ _) +
    ∑ i : Fin k, max (-u i) 0

/-- Definitional unfolding of `PaperLib.Dynamics.maxDiffLyapunov`. -/
lemma maxDiffLyapunov_def (k : ℕ) (u : Fin k → ℝ) :
    maxDiffLyapunov k u =
      (insert (0 : ℝ) ((Finset.univ : Finset (Fin k)).image u)).max'
          (Finset.insert_nonempty _ _) +
        ∑ i : Fin k, max (-u i) 0 := by rfl

/-- Non-negativity of `PaperLib.Dynamics.maxDiffLyapunov`. -/
@[simp]
lemma maxDiffLyapunov_nonneg (k : ℕ) (u : Fin k → ℝ) : 0 ≤ maxDiffLyapunov k u := by
  rw [maxDiffLyapunov_def]
  exact add_nonneg (Finset.le_max' _ (0 : ℝ) (Finset.mem_insert_self (0 : ℝ) _))
    (Finset.sum_nonneg fun _ _ ↦ le_max_right _ _)

/-- Every state coordinate $|u_i|$ is bounded above by `PaperLib.Dynamics.maxDiffLyapunov k u`. -/
lemma abs_le_maxDiffLyapunov {k : ℕ} (u : Fin k → ℝ) (i : Fin k) :
    |u i| ≤ maxDiffLyapunov k u := by
  rw [maxDiffLyapunov_def, abs_le]
  have hpos1 := Finset.le_max' _ (0 : ℝ) (Finset.mem_insert_self (0 : ℝ)
    ((Finset.univ : Finset (Fin k)).image u))
  have hpos2 : 0 ≤ ∑ j : Fin k, max (-u j) 0 := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hu_le : u i ≤ _ := Finset.le_max' (insert (0 : ℝ) ((Finset.univ : Finset (Fin k)).image u))
    (u i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem u (Finset.mem_univ i)))
  have hneg_le : -u i ≤ ∑ j : Fin k, max (-u j) 0 := le_trans (le_max_left (-u i) 0)
    (Finset.single_le_sum (fun j _ ↦ le_max_right (-u j) 0) (Finset.mem_univ i))
  exact ⟨by linarith, by linarith⟩

/-- Exact invariance of `PaperLib.Dynamics.maxDiffLyapunov` under
`PaperLib.Dynamics.maxDiffStepEquiv k`. -/
theorem maxDiffLyapunov_step_eq (k : ℕ) [NeZero k] (u : Fin k → ℝ) :
    maxDiffLyapunov k (maxDiffStepEquiv k u) = maxDiffLyapunov k u := by
  set W := stateWindowMax k u
  have hW_nonneg : 0 ≤ W := stateWindowMax_nonneg k u
  have hmax_u : (insert (0 : ℝ) ((Finset.univ : Finset (Fin k)).image u)).max'
      (Finset.insert_nonempty _ _) = max (u ⟨0, NeZero.pos k⟩) W := by
    refine le_antisymm ?_ (max_le
      (Finset.le_max' (insert (0 : ℝ) ((Finset.univ : Finset (Fin k)).image u)) _
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      (stateWindowMax_le_iff.mpr ⟨Finset.le_max' _ (0 : ℝ) (Finset.mem_insert_self (0 : ℝ) _),
        fun i _ ↦ Finset.le_max' (insert (0 : ℝ) ((Finset.univ : Finset (Fin k)).image u)) _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩))
    rw [finset_insert_zero_max_le_iff]
    refine ⟨le_max_of_le_right hW_nonneg, fun i _ ↦ ?_⟩
    by_cases hi0 : (i : ℕ) = 0
    · rw [show i = ⟨0, NeZero.pos k⟩ from Fin.ext hi0]; exact le_max_left _ _
    · exact le_max_of_le_right (le_stateWindowMax (by omega))
  have hmax_v : (insert (0 : ℝ) ((Finset.univ : Finset (Fin k)).image
      (maxDiffStepEquiv k u))).max' (Finset.insert_nonempty _ _) =
      max W (W - u ⟨0, NeZero.pos k⟩) := by
    refine le_antisymm ?_ (max_le
      (stateWindowMax_le_iff.mpr ⟨Finset.le_max' _ (0 : ℝ) (Finset.mem_insert_self (0 : ℝ) _),
        fun i hi ↦ by
          have heq : maxDiffStepEquiv k u ⟨(i : ℕ) - 1, by omega⟩ = u i := by
            rw [maxDiffStepEquiv_apply]
            simp only [show ((i : ℕ) - 1) + 1 < k by omega, ↓reduceDIte]
            congr 1; ext; dsimp only; omega
          rw [← heq]
          exact Finset.le_max' (insert (0 : ℝ) ((Finset.univ : Finset (Fin k)).image
            (maxDiffStepEquiv k u))) _
            (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))⟩)
      (by
        have heq : maxDiffStepEquiv k u ⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩ =
            W - u ⟨0, NeZero.pos k⟩ := by
          rw [maxDiffStepEquiv_apply]; simp only [show ¬ (k - 1 + 1 < k) by omega, ↓reduceDIte]; rfl
        rw [← heq]
        exact Finset.le_max' (insert (0 : ℝ) ((Finset.univ : Finset (Fin k)).image
          (maxDiffStepEquiv k u))) _
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)))))
    rw [finset_insert_zero_max_le_iff]
    refine ⟨le_max_of_le_left hW_nonneg, fun i _ ↦ ?_⟩
    rw [maxDiffStepEquiv_apply]
    by_cases hi : (i : ℕ) + 1 < k
    · simp only [hi, ↓reduceDIte]; exact le_max_of_le_left (le_stateWindowMax (by simp))
    · simp only [hi, ↓reduceDIte]; exact le_max_right _ _
  let rest := ∑ i : {i : Fin k // 0 < (i : ℕ)}, max (-u i.val) 0
  have hsum_u : ∑ i : Fin k, max (-u i) 0 = max (-u ⟨0, NeZero.pos k⟩) 0 + rest := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ (i : ℕ) = 0)]
    congr 1
    · rw [show Finset.univ.filter (fun i : Fin k ↦ (i : ℕ) = 0) = {⟨0, NeZero.pos k⟩} by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff], Finset.sum_singleton]
    · exact Finset.sum_bij (fun i hi ↦ ⟨i, Nat.pos_of_ne_zero (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ by simpa using congr_arg Subtype.val h)
        (fun b _ ↦ ⟨b.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.property.ne'⟩, rfl⟩)
        (fun _ _ ↦ rfl)
  have hsum_v : ∑ i : Fin k, max (-maxDiffStepEquiv k u i) 0 =
      rest + max (-(W - u ⟨0, NeZero.pos k⟩)) 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ (i : ℕ) + 1 < k)]
    congr 1
    · exact Finset.sum_bij
        (fun i hi ↦ (⟨⟨(i : ℕ) + 1, (Finset.mem_filter.mp hi).2⟩, by simp⟩ :
          {i : Fin k // 0 < (i : ℕ)}))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ by
          ext; have := congr_arg (fun z : {i : Fin k // 0 < (i : ℕ)} ↦ (z.val : ℕ)) h
          dsimp only at this; omega)
        (fun (b : {i : Fin k // 0 < (i : ℕ)}) _ ↦ ⟨⟨(b.val : ℕ) - 1, by
          have := b.val.isLt; omega⟩, by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := b.property; omega,
          by ext; dsimp only; have := b.property; omega⟩)
        (fun i hi ↦ by
          have hii := (Finset.mem_filter.mp hi).2
          rw [maxDiffStepEquiv_apply]; simp only [hii, ↓reduceDIte])
    · rw [show Finset.univ.filter (fun i : Fin k ↦ ¬ (i : ℕ) + 1 < k) =
        {⟨k - 1, Nat.sub_lt (NeZero.pos k) Nat.one_pos⟩} by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; have := i.isLt; omega, Finset.sum_singleton,
        maxDiffStepEquiv_apply]
      simp only [show ¬ (k - 1 + 1 < k) by omega, ↓reduceDIte]; rfl
  rw [maxDiffLyapunov_def, maxDiffLyapunov_def, hmax_u, hmax_v, hsum_u, hsum_v]
  rcases le_total (u ⟨0, NeZero.pos k⟩) 0 with h0 | h0 <;>
    rcases le_total (u ⟨0, NeZero.pos k⟩) W with hW | hW
  · rw [max_eq_right (by linarith : W ≤ W - u ⟨0, NeZero.pos k⟩),
      max_eq_right (by linarith : -(W - u ⟨0, NeZero.pos k⟩) ≤ 0),
      max_eq_right hW, max_eq_left (by linarith : 0 ≤ -u ⟨0, NeZero.pos k⟩)]; ring
  · have : u ⟨0, NeZero.pos k⟩ = 0 ∧ W = 0 := ⟨by linarith, by linarith⟩
    rw [this.1, this.2]; simp
  · rw [max_eq_left (by linarith : W - u ⟨0, NeZero.pos k⟩ ≤ W),
      max_eq_right (by linarith : -(W - u ⟨0, NeZero.pos k⟩) ≤ 0),
      max_eq_right hW, max_eq_right (by linarith : -u ⟨0, NeZero.pos k⟩ ≤ 0)]; ring
  · rw [max_eq_left (by linarith : W - u ⟨0, NeZero.pos k⟩ ≤ W),
      max_eq_left (by linarith : 0 ≤ -(W - u ⟨0, NeZero.pos k⟩)),
      max_eq_left hW, max_eq_right (by linarith : -u ⟨0, NeZero.pos k⟩ ≤ 0)]; ring

/-- Global boundedness of solutions ($k \ge 1$). -/
theorem IsMaxDiffSol.exists_abs_le {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℝ} (hx : IsMaxDiffSol k x) :
    ∃ C ≥ 0, ∀ n : ℕ, |x n| ≤ C := by
  have : NeZero k := ⟨by omega⟩
  let u₀ : Fin k → ℝ := fun i ↦ x i
  refine ⟨maxDiffLyapunov k u₀, maxDiffLyapunov_nonneg k u₀, fun n ↦ ?_⟩
  have hinv : maxDiffLyapunov k ((maxDiffStepEquiv k)^[n] u₀) = maxDiffLyapunov k u₀ := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', maxDiffLyapunov_step_eq, ih]
  rw [hx.eq_maxDiffSol, maxDiffSol_def, ← hinv]
  exact abs_le_maxDiffLyapunov _ ⟨0, NeZero.pos k⟩

/-- Every solution ($k \ge 1$) has a range bounded above in $\mathbb{R}$. -/
theorem IsMaxDiffSol.bddAbove_range {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℝ} (hx : IsMaxDiffSol k x) :
    BddAbove (Set.range x) := by
  obtain ⟨C, _, hC⟩ := hx.exists_abs_le hk
  exact ⟨C, fun y ⟨n, hn⟩ ↦ hn ▸ (abs_le.mp (hC n)).2⟩

/-- Every solution ($k \ge 1$) has a range bounded below in $\mathbb{R}$. -/
theorem IsMaxDiffSol.bddBelow_range {k : ℕ} (hk : 1 ≤ k) {x : ℕ → ℝ} (hx : IsMaxDiffSol k x) :
    BddBelow (Set.range x) := by
  obtain ⟨C, _, hC⟩ := hx.exists_abs_le hk
  exact ⟨-C, fun y ⟨n, hn⟩ ↦ hn ▸ (abs_le.mp (hC n)).1⟩

end Lyapunov

end PaperLib.Dynamics
