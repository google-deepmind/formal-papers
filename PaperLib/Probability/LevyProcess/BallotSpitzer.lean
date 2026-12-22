module

public import Mathlib.Probability.IdentDistrib

import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration

/-!
# Takács Cyclic Ballot Inequalities, Discrete Wiener–Hopf Factorization, and Spitzer's Identity

Self-contained discrete combinatorics and random-walk fluctuation theory for Lévy-process grid
approximations: Takács continuous cyclic ballot bounds and i.i.d. grid corollary, discrete
Wiener–Hopf factorization at geometric time, and Spitzer's expectation identity (finite and
geometric horizons) via an exact deterministic cyclic-shift maximum-increment identity, proved
under standard Lean axioms.

## Main declarations

- `PaperLib.Probability.cyclicPrefixSum`, `PaperLib.Probability.cyclicWalkMax`,
  `PaperLib.Probability.ballotGoodSet`, `PaperLib.Probability.ballotStrictGoodSet`,
  `PaperLib.Probability.posSupportCount`,
  `PaperLib.Probability.takacs_cyclic_ballot_strict_lower`,
  `PaperLib.Probability.takacs_cyclic_ballot_strict_lower_floor`,
  `PaperLib.Probability.takacs_cyclic_ballot_lower`,
  `PaperLib.Probability.takacs_cyclic_ballot_upper`,
  `PaperLib.Probability.takacs_iid_grid_bounds`
- `PaperLib.Probability.walkSum`, `PaperLib.Probability.walkMax`,
  `PaperLib.Probability.discrete_wienerHopf_factorization`
- `PaperLib.Probability.sum_cyclicShift_walkMax_sub_eq_posPart`,
  `PaperLib.Probability.spitzer_expectation_fin`,
  `PaperLib.Probability.spitzer_expectation_geom`

## References

- F. Spitzer, *A combinatorial lemma and its application to probability theory*, Trans. Amer. Math.
  Soc. 82 (1956), 323–339, doi:10.1090/s0002-9947-1956-0079851-x.
- L. Takács, *A generalization of the ballot problem and its application in the theory of queues*,
  J. Amer. Statist. Assoc. 57 (1962), 327–337, doi:10.1080/01621459.1962.10480662.
- N. U. Prabhu, *Stochastic Storage Processes*, Springer, 1980, doi:10.1007/978-1-4684-0113-4.
- A. E. Kyprianou, *Fluctuations of Lévy Processes with Applications*, 2nd ed., Springer, 2014,
  doi:10.1007/978-3-642-37632-0.
- S. Asmussen, *Applied Probability and Queues*, 2nd ed., Springer, 2003, doi:10.1007/b97236.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace PaperLib.Probability

/-! ### Cyclic prefix sums and Takács cyclic ballot inequalities -/

section TakacsBallot

private def cyclicShiftEquiv {n : ℕ} (j : Fin n) : Fin n ≃ Fin n where
  toFun i := ⟨(j.val + i.val) % n, Nat.mod_lt _ (Fin.pos j)⟩
  invFun i := ⟨(i.val + (n - j.val)) % n, Nat.mod_lt _ (Fin.pos j)⟩
  left_inv i := by
    ext; dsimp only; rw [Nat.mod_add_mod, show j.val + i.val + (n - j.val) = i.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    ext; dsimp only; rw [Nat.add_mod_mod, show j.val + (i.val + (n - j.val)) = i.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]

/-- Cyclic prefix sum of length `k` starting from index `j` in `a : Fin n → ℝ`. -/
@[expose] def cyclicPrefixSum {n : ℕ} (a : Fin n → ℝ) (j : Fin n) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, a ⟨(j.val + i) % n, Nat.mod_lt _ (Fin.pos j)⟩

/-- Definitional expansion of `cyclicPrefixSum`. -/
theorem cyclicPrefixSum_def {n : ℕ} (a : Fin n → ℝ) (j : Fin n) (k : ℕ) :
    cyclicPrefixSum a j k = ∑ i ∈ Finset.range k, a ⟨(j.val + i) % n, Nat.mod_lt _ (Fin.pos j)⟩ :=
  rfl

@[simp, grind =] theorem cyclicPrefixSum_zero {n : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    cyclicPrefixSum a j 0 = 0 := by simp [cyclicPrefixSum]

@[simp, grind =] theorem cyclicPrefixSum_succ {n : ℕ} (a : Fin n → ℝ) (j : Fin n) (k : ℕ) :
    cyclicPrefixSum a j (k + 1) =
      cyclicPrefixSum a j k + a ⟨(j.val + k) % n, Nat.mod_lt _ (Fin.pos j)⟩ := by
  simp [cyclicPrefixSum, Finset.sum_range_succ]

theorem cyclicPrefixSum_one {n : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    cyclicPrefixSum a j 1 = a j := by simp [cyclicPrefixSum, Nat.mod_eq_of_lt j.isLt]

/-- A full cyclic prefix sum of length `n` equals the total sum of the tuple. -/
theorem cyclicPrefixSum_self {n : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    cyclicPrefixSum a j n = ∑ i, a i := by
  unfold cyclicPrefixSum
  rw [← Fin.sum_univ_eq_sum_range (fun i ↦ a ⟨(j.val + i) % n, Nat.mod_lt _ (Fin.pos j)⟩)]
  exact Fintype.sum_equiv (cyclicShiftEquiv j) _ _ fun _ ↦ rfl

private lemma cyclicPrefixSum_shift {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (j : Fin n) (k : ℕ) :
    cyclicPrefixSum (fun i ↦ a (cyclicShiftEquiv j i)) ⟨0, hn⟩ k = cyclicPrefixSum a j k :=
  Finset.sum_congr rfl fun _ _ ↦ congrArg a (Fin.ext (by simp [cyclicShiftEquiv, Nat.add_mod]))

/-- Running maximum of the first `m` cyclic prefix sums starting at index `j`. -/
@[expose] def cyclicWalkMax {n : ℕ} (a : Fin n → ℝ) (j : Fin n) (m : ℕ) : ℝ :=
  (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
    (fun k ↦ cyclicPrefixSum a j k)

/-- Definitional expansion of `cyclicWalkMax`. -/
theorem cyclicWalkMax_def {n : ℕ} (a : Fin n → ℝ) (j : Fin n) (m : ℕ) :
    cyclicWalkMax a j m = (Finset.range (m + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ m)⟩
      (fun k ↦ cyclicPrefixSum a j k) := rfl

@[simp, grind =] theorem cyclicWalkMax_zero {n : ℕ} (a : Fin n → ℝ) (j : Fin n) :
    cyclicWalkMax a j 0 = 0 := by simp [cyclicWalkMax]

@[simp, grind =] theorem cyclicWalkMax_succ {n : ℕ} (a : Fin n → ℝ) (j : Fin n) (m : ℕ) :
    cyclicWalkMax a j (m + 1) = max (cyclicWalkMax a j m) (cyclicPrefixSum a j (m + 1)) := by
  simp only [cyclicWalkMax, Finset.range_add_one]; rw [Finset.sup'_insert, max_comm]

theorem cyclicWalkMax_nonneg {n : ℕ} (a : Fin n → ℝ) (j : Fin n) (m : ℕ) :
    0 ≤ cyclicWalkMax a j m :=
  (cyclicPrefixSum_zero a j).symm.trans_le
    (Finset.le_sup' (fun k ↦ cyclicPrefixSum a j k) (Finset.mem_range.mpr (Nat.zero_lt_succ m)))

/-- Indices `j : Fin n` with `cyclicPrefixSum a j k ≤ k * h` for all `1 ≤ k ≤ n`. -/
noncomputable def ballotGoodSet {n : ℕ} (a : Fin n → ℝ) (h : ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j ↦ ∀ k ∈ Finset.Icc 1 n, cyclicPrefixSum a j k ≤ k * h

/-- Definitional expansion of `ballotGoodSet`. -/
theorem ballotGoodSet_def {n : ℕ} (a : Fin n → ℝ) (h : ℝ) :
    ballotGoodSet a h = (by classical
      exact Finset.univ.filter fun j ↦ ∀ k ∈ Finset.Icc 1 n, cyclicPrefixSum a j k ≤ k * h) := by
  rfl

@[grind =] theorem mem_ballotGoodSet {n : ℕ} {a : Fin n → ℝ} {h : ℝ} {j : Fin n} :
    j ∈ ballotGoodSet a h ↔ ∀ k ∈ Finset.Icc 1 n, cyclicPrefixSum a j k ≤ (k : ℝ) * h := by
  classical simp [ballotGoodSet]

/-- Indices `j : Fin n` with `cyclicPrefixSum a j k < k * h` for all `1 ≤ k ≤ n`. -/
noncomputable def ballotStrictGoodSet {n : ℕ} (a : Fin n → ℝ) (h : ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j ↦ ∀ k ∈ Finset.Icc 1 n, cyclicPrefixSum a j k < k * h

/-- Definitional expansion of `ballotStrictGoodSet`. -/
theorem ballotStrictGoodSet_def {n : ℕ} (a : Fin n → ℝ) (h : ℝ) :
    ballotStrictGoodSet a h = (by classical
      exact Finset.univ.filter fun j ↦ ∀ k ∈ Finset.Icc 1 n, cyclicPrefixSum a j k < k * h) := by
  rfl

@[grind =] theorem mem_ballotStrictGoodSet {n : ℕ} {a : Fin n → ℝ} {h : ℝ} {j : Fin n} :
    j ∈ ballotStrictGoodSet a h ↔ ∀ k ∈ Finset.Icc 1 n, cyclicPrefixSum a j k < (k : ℝ) * h := by
  classical simp [ballotStrictGoodSet]

/-- Every strictly good ballot starting index is weakly good. -/
theorem ballotStrictGoodSet_subset_ballotGoodSet {n : ℕ} (a : Fin n → ℝ) (h : ℝ) :
    ballotStrictGoodSet a h ⊆ ballotGoodSet a h := fun _ hj ↦
  mem_ballotGoodSet.mpr fun k hk ↦ (mem_ballotStrictGoodSet.mp hj k hk).le

/-- Number of strictly positive coordinates of `a : Fin n → ℝ`. -/
noncomputable def posSupportCount {n : ℕ} (a : Fin n → ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun i ↦ 0 < a i).card

/-- Definitional expansion of `posSupportCount`. -/
theorem posSupportCount_def {n : ℕ} (a : Fin n → ℝ) :
    posSupportCount a = (by classical exact (Finset.univ.filter fun i ↦ 0 < a i).card) := by
  rfl

section BallotAux
variable {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (h : ℝ)

private def ballotSurplus (r : ℕ) : ℝ := ∑ i ∈ Finset.range r, (h - a ⟨i % n, Nat.mod_lt i hn⟩)

private lemma ballotSurplus_add (r k : ℕ) :
    ballotSurplus hn a h (r + k) - ballotSurplus hn a h r =
      (k : ℝ) * h - cyclicPrefixSum a ⟨r % n, Nat.mod_lt r hn⟩ k := by
  unfold ballotSurplus cyclicPrefixSum
  rw [Finset.sum_range_add, add_sub_cancel_left, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ext; simp [Nat.add_mod]

private lemma ballotSurplus_add_period (r : ℕ) :
    ballotSurplus hn a h (r + n) = ballotSurplus hn a h r + ((n : ℝ) * h - ∑ i, a i) := by
  have h1 := ballotSurplus_add hn a h r n; rw [cyclicPrefixSum_self] at h1; linarith

private def ballotWindowMin (r : ℕ) : ℝ :=
  (Finset.Ico r (r + n)).inf' ⟨r, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hn⟩⟩
    (ballotSurplus hn a h)

private lemma ballotWindowMin_le {r u : ℕ} (hu : u ∈ Finset.Ico r (r + n)) :
    ballotWindowMin hn a h r ≤ ballotSurplus hn a h u := Finset.inf'_le _ hu

private lemma ballotWindowMin_add_period (r : ℕ) :
    ballotWindowMin hn a h (r + n) = ballotWindowMin hn a h r + ((n : ℝ) * h - ∑ i, a i) := by
  refine le_antisymm ?_ (Finset.le_inf' _ _ fun u hu ↦ ?_)
  · rw [← sub_le_iff_le_add]; refine Finset.le_inf' _ _ fun u hu ↦ ?_
    simp only [Finset.mem_Ico] at hu
    linarith [ballotWindowMin_le hn a h (r := r + n) (u := u + n)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), ballotSurplus_add_period hn a h u]
  · simp only [Finset.mem_Ico] at hu; have h2 := ballotSurplus_add_period hn a h (u - n)
    rw [show u - n + n = u by omega] at h2
    linarith [ballotWindowMin_le hn a h (r := r) (u := u - n)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]

private lemma ballotWindowMin_mono_step (hpos : 0 ≤ (n : ℝ) * h - ∑ i, a i) (r : ℕ) :
    ballotWindowMin hn a h r ≤ ballotWindowMin hn a h (r + 1) := by
  refine Finset.le_inf' _ _ fun u hu ↦ ?_; simp only [Finset.mem_Ico] at hu
  by_cases hlt : u < r + n
  · exact ballotWindowMin_le hn a h (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
  · rw [show u = r + n by omega, ballotSurplus_add_period]
    linarith [ballotWindowMin_le hn a h (r := r) (u := r)
      (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hn⟩)]

private lemma ballotWindowMin_eq_self_iff (hpos : 0 ≤ (n : ℝ) * h - ∑ i, a i) (r : ℕ) :
    ballotWindowMin hn a h r = ballotSurplus hn a h r ↔
      (⟨r % n, Nat.mod_lt r hn⟩ : Fin n) ∈ ballotGoodSet a h := by
  rw [mem_ballotGoodSet]
  refine ⟨fun heq k hk ↦ ?_, fun hgood ↦ le_antisymm
    (ballotWindowMin_le hn a h (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hn⟩))
    (Finset.le_inf' _ _ fun u hu ↦ ?_)⟩
  · simp only [Finset.mem_Icc] at hk
    by_cases hkn : k = n
    · subst hkn; rw [cyclicPrefixSum_self]; linarith
    · linarith [heq ▸ ballotWindowMin_le hn a h (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (r := r) (u := r + k), ballotSurplus_add hn a h r k]
  · simp only [Finset.mem_Ico] at hu
    by_cases hur : u = r
    · rw [hur]
    · have hsub := ballotSurplus_add hn a h r (u - r); rw [show r + (u - r) = u by omega] at hsub
      linarith [hgood (u - r) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]

private lemma ballotWindowMin_succ_eq_of_notMem (hpos : 0 ≤ (n : ℝ) * h - ∑ i, a i) (r : ℕ)
    (hnot : (⟨r % n, Nat.mod_lt r hn⟩ : Fin n) ∉ ballotGoodSet a h) :
    ballotWindowMin hn a h (r + 1) = ballotWindowMin hn a h r := by
  apply le_antisymm _ (ballotWindowMin_mono_step hn a h hpos r)
  obtain ⟨u, hu, hu_eq⟩ := Finset.exists_mem_eq_inf'
    ⟨r, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hn⟩⟩ (ballotSurplus hn a h)
  have hne : u ≠ r := fun hur ↦ hnot ((ballotWindowMin_eq_self_iff hn a h hpos r).mp (hur ▸ hu_eq))
  simp only [Finset.mem_Ico] at hu
  exact (ballotWindowMin_le hn a h (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).trans_eq hu_eq.symm

private lemma ballotWindowMin_step_le (hpos : 0 ≤ (n : ℝ) * h - ∑ i, a i) (r : ℕ)
    (hmem : (⟨r % n, Nat.mod_lt r hn⟩ : Fin n) ∈ ballotGoodSet a h) :
    ballotWindowMin hn a h (r + 1) - ballotWindowMin hn a h r ≤ h - a ⟨r % n, Nat.mod_lt r hn⟩ := by
  have hstep : ballotSurplus hn a h (r + 1) - ballotSurplus hn a h r =
      h - a ⟨r % n, Nat.mod_lt r hn⟩ := by simpa using ballotSurplus_add hn a h r 1
  linarith [(ballotWindowMin_eq_self_iff hn a h hpos r).mpr hmem,
    ballotWindowMin_le hn a h (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hn⟩)
      (r := r + 1)]

private lemma sum_ballotWindowMin_steps_eq (hpos : 0 ≤ (n : ℝ) * h - ∑ i, a i) :
    ∑ j ∈ ballotGoodSet a h, (ballotWindowMin hn a h (j.val + 1) - ballotWindowMin hn a h j.val) =
      (n : ℝ) * h - ∑ i, a i := by
  have htele : ∑ r ∈ Finset.range n,
      (ballotWindowMin hn a h (r + 1) - ballotWindowMin hn a h r) = (n : ℝ) * h - ∑ i, a i := by
    rw [Finset.sum_range_sub (ballotWindowMin hn a h) n]
    have h0 := ballotWindowMin_add_period hn a h 0; rw [zero_add] at h0; linarith
  rw [← htele, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  have hjeq : (⟨j.val % n, Nat.mod_lt j.val hn⟩ : Fin n) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [ballotWindowMin_succ_eq_of_notMem hn a h hpos j.val (hjeq.symm ▸ hj), sub_self]

private lemma ballotStrictGoodSet_of_windowMin_lt (hpos : 0 < (n : ℝ) * h - ∑ i, a i) (r : ℕ)
    (hlt : ballotWindowMin hn a h r < ballotWindowMin hn a h (r + 1)) :
    (⟨r % n, Nat.mod_lt r hn⟩ : Fin n) ∈ ballotStrictGoodSet a h := by
  rw [mem_ballotStrictGoodSet]
  obtain ⟨u, hu, hu_eq⟩ := Finset.exists_mem_eq_inf'
    ⟨r, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_add_of_pos_right hn⟩⟩ (ballotSurplus hn a h)
  change ballotWindowMin hn a h r = ballotSurplus hn a h u at hu_eq
  simp only [Finset.mem_Ico] at hu
  have hur : u = r := by
    by_contra hne
    have hu_succ := ballotWindowMin_le hn a h (r := r + 1) (u := u)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    linarith
  have hmin_eq : ballotWindowMin hn a h r = ballotSurplus hn a h r := hur ▸ hu_eq
  intro k hk
  simp only [Finset.mem_Icc] at hk
  by_cases hkn : k = n
  · subst hkn
    rw [cyclicPrefixSum_self]
    linarith
  · have hsub := ballotSurplus_add hn a h r k
    have hle := ballotWindowMin_le hn a h (r := r + 1) (u := r + k)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    linarith
end BallotAux

/-- **Takács continuous cyclic ballot strict lower bound**: for any non-negative tuple
`a : Fin n → ℝ` (`n ≥ 1`) and slope `h > 0`,
`max 0 (n * h - ∑ i, a i) ≤ h * (ballotStrictGoodSet a h).card`. -/
theorem takacs_cyclic_ballot_strict_lower {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} {h : ℝ}
    (hh : 0 < h) (ha : ∀ i, 0 ≤ a i) :
    max 0 ((n : ℝ) * h - ∑ i, a i) ≤ h * ((ballotStrictGoodSet a h).card : ℝ) := by
  classical
  by_cases hpos : 0 < (n : ℝ) * h - ∑ i, a i
  · rw [max_eq_right hpos.le]
    let G' : Finset (Fin n) := Finset.univ.filter fun j ↦
      ballotWindowMin hn a h j.val < ballotWindowMin hn a h (j.val + 1)
    have hsub : G' ⊆ ballotStrictGoodSet a h := fun j hj ↦ by
      have hjeq : (⟨j.val % n, Nat.mod_lt j.val hn⟩ : Fin n) = j :=
        Fin.ext (Nat.mod_eq_of_lt j.isLt)
      exact hjeq ▸ ballotStrictGoodSet_of_windowMin_lt hn a h hpos j.val (Finset.mem_filter.mp hj).2
    have hsum : ∑ j ∈ G', (ballotWindowMin hn a h (j.val + 1) - ballotWindowMin hn a h j.val) =
        (n : ℝ) * h - ∑ i, a i := by
      have htele : ∑ r ∈ Finset.range n,
          (ballotWindowMin hn a h (r + 1) - ballotWindowMin hn a h r) = (n : ℝ) * h - ∑ i, a i := by
        rw [Finset.sum_range_sub (ballotWindowMin hn a h) n]
        have h0 := ballotWindowMin_add_period hn a h 0; rw [zero_add] at h0; linarith
      rw [← htele, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
      have hle : ballotWindowMin hn a h (j.val + 1) ≤ ballotWindowMin hn a h j.val :=
        le_of_not_gt fun hlt ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      have hge := ballotWindowMin_mono_step hn a h hpos.le j.val
      linarith
    have hbound : ∑ j ∈ G', (ballotWindowMin hn a h (j.val + 1) - ballotWindowMin hn a h j.val) ≤
        h * (G'.card : ℝ) := by
      rw [show h * (G'.card : ℝ) = ∑ _j ∈ G', h by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hmem_good : j ∈ ballotGoodSet a h :=
        ballotStrictGoodSet_subset_ballotGoodSet a h (hsub hj)
      have hjeq : (⟨j.val % n, Nat.mod_lt j.val hn⟩ : Fin n) = j :=
        Fin.ext (Nat.mod_eq_of_lt j.isLt)
      have hstep := ballotWindowMin_step_le hn a h hpos.le j.val (hjeq.symm ▸ hmem_good)
      rw [hjeq] at hstep; linarith [ha j]
    have hcard : (G'.card : ℝ) ≤ ((ballotStrictGoodSet a h).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    nlinarith
  · rw [max_eq_left (le_of_not_gt hpos)]; positivity

/-- **Takács continuous cyclic ballot strict floor lower bound**: for any non-negative tuple
`a : Fin n → ℝ` (`n ≥ 1`) and slope `h > 0`,
`max 0 ((n : ℤ) - ⌊(∑ i, a i) / h⌋) ≤ (ballotStrictGoodSet a h).card`. -/
theorem takacs_cyclic_ballot_strict_lower_floor {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} {h : ℝ}
    (hh : 0 < h) (ha : ∀ i, 0 ≤ a i) :
    max 0 ((n : ℤ) - ⌊(∑ i, a i) / h⌋) ≤ ((ballotStrictGoodSet a h).card : ℤ) := by
  refine max_le (Nat.cast_nonneg _) ?_
  have hlow := takacs_cyclic_ballot_strict_lower hn hh ha
  have h1 : (n : ℝ) * h - ∑ i, a i ≤ h * ((ballotStrictGoodSet a h).card : ℝ) :=
    (le_max_right 0 _).trans hlow
  have h2 : (((n : ℤ) - ((ballotStrictGoodSet a h).card : ℤ) : ℤ) : ℝ) ≤ (∑ i, a i) / h := by
    push_cast
    rw [le_div_iff₀ hh]
    linarith
  have h3 : (n : ℤ) - ((ballotStrictGoodSet a h).card : ℤ) ≤ ⌊(∑ i, a i) / h⌋ :=
    Int.le_floor.mpr h2
  omega

/-- **Takács continuous cyclic ballot lower bound**: for any non-negative tuple `a : Fin n → ℝ`
(`n ≥ 1`) and slope `h > 0`, `max 0 (n * h - ∑ i, a i) ≤ h * (ballotGoodSet a h).card`. -/
theorem takacs_cyclic_ballot_lower {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} {h : ℝ}
    (hh : 0 < h) (ha : ∀ i, 0 ≤ a i) :
    max 0 ((n : ℝ) * h - ∑ i, a i) ≤ h * ((ballotGoodSet a h).card : ℝ) :=
  (takacs_cyclic_ballot_strict_lower hn hh ha).trans
    (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (Finset.card_le_card (ballotStrictGoodSet_subset_ballotGoodSet a h))) hh.le)

private lemma exists_pos_in_open_arc {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} {h : ℝ}
    (hh : 0 < h) (ha : ∀ i, 0 ≤ a i) (hpos : 0 ≤ (n : ℝ) * h - ∑ i, a i)
    {j : Fin n} (hj : j ∈ ballotGoodSet a h) (haj : a j = 0)
    (hjump : ballotWindowMin hn a h (j.val + 1) - ballotWindowMin hn a h j.val < h) :
    ∃ k : ℕ, 1 ≤ k ∧ k < n ∧
      (∀ t : ℕ, 1 ≤ t → t ≤ k → (⟨(j.val + t) % n, Nat.mod_lt _ hn⟩ : Fin n) ∉ ballotGoodSet a h) ∧
      0 < a ⟨(j.val + k) % n, Nat.mod_lt _ hn⟩ := by
  classical
  have hj_mod : (⟨j.val % n, Nat.mod_lt j.val hn⟩ : Fin n) = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hmj := (ballotWindowMin_eq_self_iff hn a h hpos j.val).mpr (hj_mod.symm ▸ hj)
  have h1 := ballotSurplus_add hn a h j.val 1
  simp only [Nat.cast_one, one_mul, cyclicPrefixSum_one, hj_mod, haj, sub_zero] at h1
  let P : ℕ → Prop := fun d ↦
    1 ≤ d ∧ (⟨(j.val + d) % n, Nat.mod_lt _ hn⟩ : Fin n) ∈ ballotGoodSet a h
  have hPn : P n := ⟨hn, by convert hj using 1; ext; simp [Nat.mod_eq_of_lt j.isLt]⟩
  have hP_ex : ∃ d, P d := ⟨n, hPn⟩
  let d₀ := Nat.find hP_ex; have hd₀ : P d₀ := Nat.find_spec hP_ex
  have hd₀_le : d₀ ≤ n := Nat.find_min' hP_ex hPn
  by_contra hnone; push Not at hnone
  have hall_zero : ∀ t, 1 ≤ t → t < d₀ → a ⟨(j.val + t) % n, Nat.mod_lt _ hn⟩ = 0 :=
    fun t ht1 htd ↦ le_antisymm (hnone t ht1 (lt_of_lt_of_le htd hd₀_le)
      fun s hs1 hst hmem ↦ Nat.find_min hP_ex (lt_of_le_of_lt hst htd) ⟨hs1, hmem⟩) (ha _)
  have hS_ge : ∀ t, 1 ≤ t → t ≤ d₀ →
      ballotSurplus hn a h (j.val + 1) ≤ ballotSurplus hn a h (j.val + t) := fun t ht1 htd ↦ by
    have hadd := ballotSurplus_add hn a h (j.val + 1) (t - 1)
    have hcz : cyclicPrefixSum a ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ (t - 1) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have h1 := hall_zero (1 + i) (by omega) (by have := Finset.mem_range.mp hi; omega)
        convert h1 using 2; ext; simp [Nat.mod_add_mod, add_assoc]
    rw [show j.val + 1 + (t - 1) = j.val + t by omega, hcz, sub_zero] at hadd
    nlinarith [Nat.cast_nonneg (α := ℝ) (t - 1)]
  have hmin_ge : ballotSurplus hn a h (j.val + 1) ≤ ballotWindowMin hn a h (j.val + 1) := by
    refine Finset.le_inf' _ _ fun w hw ↦ ?_; simp only [Finset.mem_Ico] at hw
    by_cases hwd : w < j.val + d₀
    · have h2 := hS_ge (w - j.val) (by omega) (by omega)
      rwa [show j.val + (w - j.val) = w by omega] at h2
    · exact (hS_ge d₀ hd₀.1 le_rfl).trans
        (((ballotWindowMin_eq_self_iff hn a h hpos (j.val + d₀)).mpr hd₀.2) ▸
          ballotWindowMin_le hn a h (Finset.mem_Ico.mpr ⟨by omega, by omega⟩))
  linarith

/-- **Takács continuous cyclic ballot upper bound**: for any non-negative tuple `a : Fin n → ℝ`
(`n ≥ 1`) and slope `h > 0`, `h * (ballotGoodSet a h).card` is bounded above by
`max 0 (n * h - ∑ i, a i) + h * posSupportCount a`. -/
theorem takacs_cyclic_ballot_upper {n : ℕ} (hn : 0 < n) {a : Fin n → ℝ} {h : ℝ}
    (hh : 0 < h) (ha : ∀ i, 0 ≤ a i) :
    h * ((ballotGoodSet a h).card : ℝ) ≤
      max 0 ((n : ℝ) * h - ∑ i, a i) + h * (posSupportCount a : ℝ) := by
  classical
  by_cases hpos : 0 ≤ (n : ℝ) * h - ∑ i, a i
  · rw [max_eq_right hpos]
    let B := (ballotGoodSet a h).filter fun j ↦
      ballotWindowMin hn a h (j.val + 1) - ballotWindowMin hn a h j.val < h
    let B₁ := B.filter fun j ↦ 0 < a j; let B₂ := B.filter fun j ↦ ¬ (0 < a j)
    let Pset := Finset.univ.filter fun i : Fin n ↦ 0 < a i
    have hdiff : h * ((ballotGoodSet a h).card : ℝ) - ((n : ℝ) * h - ∑ i, a i) ≤
        h * (B.card : ℝ) := by
      have hBsub :
          ∑ j ∈ B, (h - (ballotWindowMin hn a h (j.val + 1) - ballotWindowMin hn a h j.val)) =
          ∑ j ∈ ballotGoodSet a h,
            (h - (ballotWindowMin hn a h (j.val + 1) - ballotWindowMin hn a h j.val)) :=
        Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjB ↦ by
          have hge := le_of_not_gt fun hlt ↦ hjB (Finset.mem_filter.mpr ⟨hj, hlt⟩)
          have hjeq : (⟨j.val % n, Nat.mod_lt j.val hn⟩ : Fin n) = j :=
            Fin.ext (Nat.mod_eq_of_lt j.isLt)
          have hstep := ballotWindowMin_step_le hn a h hpos j.val (hjeq.symm ▸ hj)
          rw [hjeq] at hstep; linarith [ha j]
      rw [← sum_ballotWindowMin_steps_eq hn a h hpos,
        show h * ((ballotGoodSet a h).card : ℝ) = ∑ _j ∈ ballotGoodSet a h, h by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm], ← Finset.sum_sub_distrib, ← hBsub,
        show h * (B.card : ℝ) = ∑ _j ∈ B, h by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]]
      exact Finset.sum_le_sum fun j _ ↦ by linarith [ballotWindowMin_mono_step hn a h hpos j.val]
    have hB1_sub : B₁ ⊆ Pset := fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2⟩
    have hB2_ex := fun j (hj : j ∈ B₂) ↦ exists_pos_in_open_arc hn hh ha hpos
      (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
      (le_antisymm (le_of_not_gt (Finset.mem_filter.mp hj).2) (ha j))
      (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
    let wit (j : Fin n) : Fin n :=
      if hj : j ∈ B₂ then ⟨(j.val + (hB2_ex j hj).choose) % n, Nat.mod_lt _ hn⟩ else j
    have hB2_sub : B₂.image wit ⊆ Pset := fun i hi ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [wit]; split_ifs
      exact (hB2_ex j hj).choose_spec.2.2.2
    have hB2_inj : Set.InjOn wit B₂ := fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have hj₁' : j₁ ∈ B₂ := hj₁; have hj₂' : j₂ ∈ B₂ := hj₂
      set k₁ := (hB2_ex j₁ hj₁').choose; set k₂ := (hB2_ex j₂ hj₂').choose
      have hmod : (j₁.val + k₁) % n = (j₂.val + k₂) % n := by
        have hv := congrArg Fin.val heq; dsimp only [wit] at hv; split_ifs at hv; exact hv
      have hnot_lt : ∀ {u v : Fin n} (hu : u ∈ B₂) (hv : v ∈ B₂),
          (hB2_ex u hu).choose < (hB2_ex v hv).choose →
          (u.val + (hB2_ex u hu).choose) % n = (v.val + (hB2_ex v hv).choose) % n → False :=
        fun {u v} hu hv hlt hmeq ↦ by
          set ku := (hB2_ex u hu).choose; set kv := (hB2_ex v hv).choose
          have hme := Nat.ModEq.add_right_cancel' ku (show v.val + (kv - ku) + ku ≡ u.val + ku
            [MOD n] by rw [show v.val + (kv - ku) + ku = v.val + kv by omega, Nat.ModEq, hmeq])
          rw [Nat.ModEq, Nat.mod_eq_of_lt u.isLt] at hme
          exact (hB2_ex v hv).choose_spec.2.2.1 (kv - ku) (by omega) (by omega)
            (by convert (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1 using 1
                ext; exact hme)
      rcases lt_trichotomy k₁ k₂ with hlt | heqk | hgt
      · exact False.elim (hnot_lt hj₁' hj₂' hlt hmod)
      · ext; have hme := Nat.ModEq.add_right_cancel' k₁ (show j₁.val + k₁ ≡ j₂.val + k₁ [MOD n] by
          rw [Nat.ModEq, heqk, ← hmod, heqk])
        rwa [Nat.ModEq, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hme
      · exact False.elim (hnot_lt hj₂' hj₁' hgt hmod.symm)
    have hdisj : Disjoint B₁ (B₂.image wit) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi2
      have hgood_i : wit j ∈ ballotGoodSet a h :=
        (Finset.mem_filter.mp (Finset.mem_filter.mp hi1).1).1
      have hj_spec := (hB2_ex j hj).choose_spec
      have hnot_good : wit j ∉ ballotGoodSet a h := by
        dsimp only [wit]; split_ifs
        exact hj_spec.2.2.1 _ hj_spec.1 le_rfl
      exact hnot_good hgood_i
    have hB_card : B.card ≤ posSupportCount a := by
      have hsplit : B₁.card + B₂.card = B.card :=
        Finset.card_filter_add_card_filter_not (s := B) (fun j ↦ 0 < a j)
      have himg_card : (B₂.image wit).card = B₂.card :=
        Finset.card_image_of_injOn hB2_inj
      have hunion_le : (B₁ ∪ B₂.image wit).card ≤ Pset.card :=
        Finset.card_le_card (Finset.union_subset hB1_sub hB2_sub)
      have hunion_eq : (B₁ ∪ B₂.image wit).card = B₁.card + (B₂.image wit).card :=
        Finset.card_union_of_disjoint hdisj
      have hP : Pset.card = posSupportCount a := by simp [Pset, posSupportCount]
      omega
    have hcast : (B.card : ℝ) ≤ (posSupportCount a : ℝ) := by exact_mod_cast hB_card
    nlinarith
  · have hempty : ballotGoodSet a h = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
      have hlt := (mem_ballotGoodSet.mp hj) n (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
      rw [cyclicPrefixSum_self] at hlt; linarith
    rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]; positivity

private lemma cyclicPrefixSum_zero_eq_filter {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) {k : ℕ}
    (hk : k ≤ n) : cyclicPrefixSum a ⟨0, hn⟩ k = ∑ i : Fin n with i.val < k, a i := by
  unfold cyclicPrefixSum; symm
  exact Finset.sum_nbij (fun i ↦ i.val)
    (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ hval ↦ Fin.ext hval)
    (fun r hr ↦ ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
    (fun i _ ↦ by congr 1; ext; simp [Nat.mod_eq_of_lt i.isLt])

private lemma integral_avg_card_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) (E : Fin n → Set Ω) (S : Ω → Finset (Fin n))
    (hS : ∀ ω j, j ∈ S ω ↔ ω ∈ E j) (hnull : ∀ j, NullMeasurableSet (E j) P)
    (hprob : ∀ j, P.real (E j) = P.real (E ⟨0, hn⟩)) :
    Integrable (fun ω ↦ ((S ω).card : ℝ) / n) P ∧
      (∫ ω, ((S ω).card : ℝ) / n ∂P) = P.real (E ⟨0, hn⟩) := by
  have hrew : (fun ω ↦ ((S ω).card : ℝ) / n) =
      fun ω ↦ (∑ j : Fin n, (E j).indicator (fun _ ↦ (1 : ℝ)) ω) / n := by
    ext ω; congr 1; rw [show ((S ω).card : ℝ) = ∑ j : Fin n, if j ∈ S ω then (1 : ℝ) else 0 by simp]
    exact Finset.sum_congr rfl fun j _ ↦ by by_cases hmem : ω ∈ E j <;> simp [hS ω j, hmem]
  have hind : ∀ j, Integrable ((E j).indicator (fun _ : Ω ↦ (1 : ℝ))) P := fun j ↦
    Integrable.of_bound (aestronglyMeasurable_const.indicator₀ (hnull j)) 1
      (Filter.Eventually.of_forall fun ω ↦ by by_cases hω : ω ∈ E j <;> simp [hω])
  rw [hrew]; refine ⟨(integrable_finsetSum _ fun j _ ↦ hind j).div_const _, ?_⟩
  rw [integral_div, integral_finsetSum _ fun j _ ↦ hind j]
  simp_rw [show ∀ j, ∫ ω, (E j).indicator (fun _ : Ω ↦ (1 : ℝ)) ω ∂P = P.real (E ⟨0, hn⟩) from
    fun j ↦ by rw [integral_indicator₀ (hnull j), setIntegral_const, smul_eq_mul, mul_one, hprob j]]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn).ne']

/-- **Probabilistic i.i.d. Takács ballot grid bounds**: for i.i.d. non-negative random variables
`ξ : Fin n → Ω → ℝ` (`n ≥ 1`) and slope `h > 0`, the probability that all partial sums stay weakly
below `k * h` lies between `𝔼[max 0 (1 - S_n / (n * h))]` and
`𝔼[max 0 (1 - S_n / (n * h))] + P(ξ 0 > 0)`. -/
theorem takacs_iid_grid_bounds {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    {ξ : Fin n → Ω → ℝ} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ i j, IdentDistrib (ξ i) (ξ j) P P) (h_nonneg : ∀ i ω, 0 ≤ ξ i ω) :
    (∫ ω, max 0 (1 - (∑ i : Fin n, ξ i ω) / ((n : ℝ) * h)) ∂P) ≤
        P.real {ω | ∀ k ∈ Finset.Icc 1 n, (∑ i : Fin n with i.val < k, ξ i ω) ≤ (k : ℝ) * h} ∧
      P.real {ω | ∀ k ∈ Finset.Icc 1 n, (∑ i : Fin n with i.val < k, ξ i ω) ≤ (k : ℝ) * h} ≤
        (∫ ω, max 0 (1 - (∑ i : Fin n, ξ i ω) / ((n : ℝ) * h)) ∂P) +
          P.real {ω | 0 < ξ ⟨0, hn⟩ ω} := by
  classical
  have hnh : 0 < (n : ℝ) * h := by positivity
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hae_ξ : ∀ i : Fin n, AEMeasurable (ξ i) P := fun i ↦ (h_ident i i).aemeasurable_fst
  let X : Ω → Fin n → ℝ := fun ω i ↦ ξ i ω
  have hshift_ident : ∀ j : Fin n, IdentDistrib (fun ω i ↦ ξ (cyclicShiftEquiv j i) ω) X P P :=
    fun j ↦ IdentDistrib.pi (fun i ↦ h_ident (cyclicShiftEquiv j i) i)
      (h_indep.precomp (cyclicShiftEquiv j).injective) h_indep
  have hmeas_cp : ∀ k : ℕ, Measurable (fun x : Fin n → ℝ ↦ cyclicPrefixSum x ⟨0, hn⟩ k) :=
    fun k ↦ Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
  have hrel_avg : ∀ (R : ℝ → ℝ → Prop)
      (_ : ∀ k, MeasurableSet {x : Fin n → ℝ | R (cyclicPrefixSum x ⟨0, hn⟩ k) ((k : ℝ) * h)})
      (S : Ω → Finset (Fin n))
      (_ : ∀ ω j, j ∈ S ω ↔ ∀ k ∈ Finset.Icc 1 n, R (cyclicPrefixSum (X ω) j k) ((k : ℝ) * h)),
      Integrable (fun ω ↦ ((S ω).card : ℝ) / n) P ∧ (∫ ω, ((S ω).card : ℝ) / n ∂P) =
        P.real {ω | ∀ k ∈ Finset.Icc 1 n, R (∑ i : Fin n with i.val < k, ξ i ω) ((k : ℝ) * h)} :=
    fun R hR S hS ↦ by
      let A := ⋂ k ∈ Finset.Icc 1 n, {x : Fin n → ℝ | R (cyclicPrefixSum x ⟨0, hn⟩ k) ((k : ℝ) * h)}
      have hA : MeasurableSet A := Finset.measurableSet_biInter _ fun k _ ↦ hR k
      have h0 : (fun ω i ↦ ξ (cyclicShiftEquiv ⟨0, hn⟩ i) ω) = X := by
        ext ω i; congr 1; ext; simp [cyclicShiftEquiv, Nat.mod_eq_of_lt i.isLt]
      have hres := integral_avg_card_eq hn (fun j ↦ (fun ω i ↦ ξ (cyclicShiftEquiv j i) ω) ⁻¹' A) S
        (fun ω j ↦ by
          rw [hS ω j]; simp only [A, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
          exact forall₂_congr fun k _ ↦ by rw [← cyclicPrefixSum_shift hn (X ω) j k])
        (fun j ↦ (hshift_ident j).aemeasurable_fst.nullMeasurableSet_preimage hA)
        (fun j ↦ by rw [h0, measureReal_def, measureReal_def, (hshift_ident j).measure_mem_eq hA])
      have hpre : X ⁻¹' A =
          {ω | ∀ k ∈ Finset.Icc 1 n, R (∑ i : Fin n with i.val < k, ξ i ω) ((k : ℝ) * h)} := by
        ext ω; simp only [A, Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq]
        exact forall₂_congr fun k hk ↦ by
          rw [cyclicPrefixSum_zero_eq_filter hn (X ω) (Finset.mem_Icc.mp hk).2]
      rwa [h0, hpre] at hres
  have hEg := hrel_avg (· ≤ ·) (fun k ↦ measurableSet_le (hmeas_cp k) measurable_const)
    (fun ω ↦ ballotGoodSet (X ω) h) (fun _ _ ↦ mem_ballotGoodSet)
  have hEp := integral_avg_card_eq hn (fun j ↦ (ξ j) ⁻¹' Set.Ioi 0)
    (fun ω ↦ Finset.univ.filter fun j ↦ 0 < X ω j) (fun _ _ ↦ by simp [X])
    (fun j ↦ (hae_ξ j).nullMeasurableSet_preimage measurableSet_Ioi)
    (fun j ↦ by rw [measureReal_def, measureReal_def,
      (h_ident j ⟨0, hn⟩).measure_mem_eq measurableSet_Ioi])
  have hF_int : Integrable (fun ω ↦ max 0 (1 - (∑ i : Fin n, ξ i ω) / ((n : ℝ) * h))) P :=
    Integrable.of_bound ((Continuous.measurable (by fun_prop : Continuous fun x : Fin n → ℝ ↦
      max 0 (1 - (∑ i : Fin n, x i) / ((n : ℝ) * h)))).comp_aemeasurable
      (AEMeasurable.of_eval hae_ξ)).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
        have hnn : 0 ≤ (∑ i : Fin n, ξ i ω) / ((n : ℝ) * h) :=
          div_nonneg (Finset.sum_nonneg fun i _ ↦ h_nonneg i ω) hnh.le
        exact max_le zero_le_one (by linarith))
  have hF_eq : ∀ ω, max 0 (1 - (∑ i : Fin n, ξ i ω) / ((n : ℝ) * h)) =
      max 0 ((n : ℝ) * h - ∑ i : Fin n, X ω i) / ((n : ℝ) * h) := fun ω ↦ by
    by_cases hle : ∑ i : Fin n, ξ i ω ≤ (n : ℝ) * h
    · rw [max_eq_right (sub_nonneg.mpr ((div_le_one hnh).mpr hle)),
        max_eq_right (sub_nonneg.mpr hle)]; field_simp [hnh.ne']
    · rw [max_eq_left (sub_nonpos.mpr ((one_le_div hnh).mpr (le_of_not_ge hle))),
        max_eq_left (by linarith), zero_div]
  constructor
  · rw [← hEg.2]; refine integral_mono hF_int hEg.1 fun ω ↦ ?_
    rw [hF_eq ω, div_le_div_iff₀ hnh hn_pos]
    nlinarith [takacs_cyclic_ballot_lower hn hh (fun i ↦ h_nonneg i ω)]
  · rw [← hEg.2, show {ω | 0 < ξ ⟨0, hn⟩ ω} = (ξ ⟨0, hn⟩) ⁻¹' Set.Ioi 0 from rfl, ← hEp.2,
      ← integral_add hF_int hEp.1]
    refine integral_mono hEg.1 (hF_int.add hEp.1) fun ω ↦ ?_
    rw [hF_eq ω, show (Finset.univ.filter fun j ↦ 0 < X ω j).card = posSupportCount (X ω) from rfl]
    refine le_of_mul_le_mul_right ?_ hnh
    have hup := takacs_cyclic_ballot_upper hn hh (fun i ↦ h_nonneg i ω)
    have hlhs : ((ballotGoodSet (X ω) h).card : ℝ) / n * ((n : ℝ) * h) =
        h * ((ballotGoodSet (X ω) h).card : ℝ) := by field_simp [hn_pos.ne']
    have hrhs : (max 0 ((n : ℝ) * h - ∑ i : Fin n, X ω i) / ((n : ℝ) * h) +
        (posSupportCount (X ω) : ℝ) / n) * ((n : ℝ) * h) =
        max 0 ((n : ℝ) * h - ∑ i : Fin n, X ω i) + h * (posSupportCount (X ω) : ℝ) := by
      field_simp [hnh.ne', hn_pos.ne']
    linarith

end TakacsBallot

/-! ### Random walk partial sums, running maxima, and discrete Wiener–Hopf factorization -/

section DiscreteWienerHopf

/-- Partial sum `∑_{i < n} ξ i ω` of a sequence of real-valued random variables. -/
@[expose] def walkSum {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range n, ξ i ω

/-- Definitional expansion of `walkSum`. -/
theorem walkSum_def {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    walkSum ξ n ω = ∑ i ∈ Finset.range n, ξ i ω := rfl

@[simp, grind =] theorem walkSum_zero {Ω : Type*} (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    walkSum ξ 0 ω = 0 := by simp [walkSum]

@[simp, grind =] theorem walkSum_succ {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    walkSum ξ (n + 1) ω = walkSum ξ n ω + ξ n ω := by simp [walkSum, Finset.sum_range_succ]

theorem walkSum_add {Ω : Type*} (ξ : ℕ → Ω → ℝ) (k m : ℕ) (ω : Ω) :
    walkSum ξ (k + m) ω = walkSum ξ k ω + walkSum (fun i ↦ ξ (k + i)) m ω := by
  simp [walkSum, Finset.sum_range_add]

/-- Running maximum `max_{0 ≤ k ≤ n} walkSum ξ k ω` of a real-valued random walk. -/
@[expose] def walkMax {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ (fun k ↦ walkSum ξ k ω)

/-- Definitional expansion of `walkMax`. -/
theorem walkMax_def {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    walkMax ξ n ω = (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩
      (fun k ↦ walkSum ξ k ω) := rfl

@[simp, grind =] theorem walkMax_zero {Ω : Type*} (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    walkMax ξ 0 ω = 0 := by simp [walkMax]

@[simp, grind =] theorem walkMax_succ {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    walkMax ξ (n + 1) ω = max (walkMax ξ n ω) (walkSum ξ (n + 1) ω) := by
  simp only [walkMax, Finset.range_add_one]; rw [Finset.sup'_insert, max_comm]

theorem walkSum_le_walkMax {Ω : Type*} (ξ : ℕ → Ω → ℝ) {k n : ℕ} (hk : k ≤ n) (ω : Ω) :
    walkSum ξ k ω ≤ walkMax ξ n ω :=
  Finset.le_sup' (fun j ↦ walkSum ξ j ω) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

theorem walkMax_nonneg {Ω : Type*} (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : 0 ≤ walkMax ξ n ω := by
  simpa using walkSum_le_walkMax ξ (Nat.zero_le n) ω

theorem walkMax_mono {Ω : Type*} (ξ : ℕ → Ω → ℝ) {m n : ℕ} (hmn : m ≤ n) (ω : Ω) :
    walkMax ξ m ω ≤ walkMax ξ n ω :=
  Finset.sup'_le _ _ fun _ hk ↦
    walkSum_le_walkMax ξ (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hmn) ω

private lemma aemeasurable_walkSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, AEMeasurable (ξ i) P) (n : ℕ) : AEMeasurable (walkSum ξ n) P :=
  Finset.aemeasurable_fun_sum _ fun i _ ↦ hξ i

private lemma aemeasurable_walkMax {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, AEMeasurable (ξ i) P) (n : ℕ) : AEMeasurable (walkMax ξ n) P := by
  induction n with
  | zero => exact (show walkMax ξ 0 = fun _ ↦ 0 by ext; simp) ▸ aemeasurable_const
  | succ m ih => exact (show walkMax ξ (m + 1) = fun ω ↦ max (walkMax ξ m ω) (walkSum ξ (m + 1) ω)
      by ext; simp) ▸ ih.sup (aemeasurable_walkSum hξ (m + 1))

private def finPref {m : ℕ} (x : Fin m → ℝ) (r : ℕ) : ℝ := ∑ i : Fin m with i.val < r, x i

private lemma measurable_finPref {m : ℕ} (r : ℕ) : Measurable (fun x : Fin m → ℝ ↦ finPref x r) :=
  Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _

private lemma finPref_eq_walkSum {Ω : Type*} (ξ : ℕ → Ω → ℝ) (s m r : ℕ) (hr : r ≤ m) (ω : Ω) :
    finPref (fun i : Fin m ↦ ξ (s + i.val) ω) r = walkSum (fun i ↦ ξ (s + i)) r ω :=
  Finset.sum_nbij (fun i ↦ i.val) (fun _ hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun _ _ _ _ h12 ↦ Fin.ext h12) (fun j hj ↦ ⟨⟨j, lt_of_lt_of_le (Finset.mem_range.mp hj) hr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩, rfl⟩) (fun _ _ ↦ rfl)

private noncomputable def preInd (f : ℝ → ℝ) (k : ℕ) (x : Fin k → ℝ) : ℝ :=
  ({y : Fin k → ℝ | ∀ j : Fin k,
    finPref y j.val < finPref y k}).indicator (fun y ↦ f (finPref y k)) x

private noncomputable def postInd (g : ℝ → ℝ) (m : ℕ) (x : Fin m → ℝ) : ℝ :=
  ({y : Fin m → ℝ | ∀ r : Fin (m + 1), finPref y r.val ≤ 0}).indicator (fun y ↦ g (finPref y m)) x

private lemma measurable_preInd {f : ℝ → ℝ} (hf : Measurable f) (k : ℕ) : Measurable (preInd f k) :=
  (hf.comp (measurable_finPref k)).indicator (by
    rw [show {y : Fin k → ℝ | ∀ j : Fin k, finPref y j.val < finPref y k} =
        ⋂ j : Fin k, {y | finPref y j.val < finPref y k} by ext; simp]
    exact MeasurableSet.iInter fun _ ↦
      measurableSet_lt (measurable_finPref _) (measurable_finPref _))

private lemma measurable_postInd {g : ℝ → ℝ} (hg : Measurable g) (m : ℕ) :
    Measurable (postInd g m) :=
  (hg.comp (measurable_finPref m)).indicator (by
    rw [show {y : Fin m → ℝ | ∀ r : Fin (m + 1), finPref y r.val ≤ 0} =
        ⋂ r : Fin (m + 1), {y | finPref y r.val ≤ 0} by ext; simp]
    exact MeasurableSet.iInter fun _ ↦ measurableSet_le (measurable_finPref _) measurable_const)

private lemma walkMax_first_decomp {Ω : Type*} (ξ : ℕ → Ω → ℝ) (f g : ℝ → ℝ) (n : ℕ) (ω : Ω) :
    f (walkMax ξ n ω) * g (walkSum ξ n ω - walkMax ξ n ω) =
      ∑ k ∈ Finset.range (n + 1), preInd f k (fun i : Fin k ↦ ξ i.val ω) *
        postInd g (n - k) (fun i : Fin (n - k) ↦ ξ (k + i.val) ω) := by
  classical
  have h0 : ∀ m r, r ≤ m → finPref (fun i : Fin m ↦ ξ i.val ω) r = walkSum ξ r ω :=
    fun m r hr ↦ by simpa using finPref_eq_walkSum ξ 0 m r hr ω
  have hex : ∃ k, k ≤ n ∧ walkSum ξ k ω = walkMax ξ n ω := by
    obtain ⟨k, hk, heq⟩ := Finset.exists_mem_eq_sup'
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n)⟩ (fun j ↦ walkSum ξ j ω)
    exact ⟨k, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk), heq.symm⟩
  let k₀ := Nat.find hex; have hk₀ := Nat.find_spec hex
  have hpre₀ : (fun i : Fin k₀ ↦ ξ i.val ω) ∈
      {y : Fin k₀ → ℝ | ∀ j : Fin k₀, finPref y j.val < finPref y k₀} := fun j ↦ by
    rw [h0 k₀ j.val j.isLt.le, h0 k₀ k₀ le_rfl, hk₀.2]
    exact lt_of_le_of_ne (walkSum_le_walkMax ξ (le_trans j.isLt.le hk₀.1) ω)
      (fun heq ↦ Nat.find_min hex j.isLt ⟨le_trans j.isLt.le hk₀.1, heq⟩)
  have hpost₀ : (fun i : Fin (n - k₀) ↦ ξ (k₀ + i.val) ω) ∈
      {y : Fin (n - k₀) → ℝ | ∀ r : Fin (n - k₀ + 1), finPref y r.val ≤ 0} := fun r ↦ by
    rw [finPref_eq_walkSum ξ k₀ (n - k₀) r.val (Nat.lt_succ_iff.mp r.isLt) ω]
    have hle := walkSum_le_walkMax ξ (show k₀ + r.val ≤ n by omega) ω
    rw [walkSum_add, ← hk₀.2] at hle; linarith
  rw [Finset.sum_eq_single k₀]
  · rw [preInd, postInd, Set.indicator_of_mem hpre₀, Set.indicator_of_mem hpost₀,
      h0 k₀ k₀ le_rfl, finPref_eq_walkSum ξ k₀ (n - k₀) (n - k₀) le_rfl ω, hk₀.2]
    have hsum := walkSum_add ξ k₀ (n - k₀) ω
    rw [show k₀ + (n - k₀) = n by omega, hk₀.2] at hsum; congr 2; linarith
  · intro k hk hne; have hkn := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hlt : k < k₀
    · have hnot : (fun i : Fin (n - k) ↦ ξ (k + i.val) ω) ∉
          {y : Fin (n - k) → ℝ | ∀ r : Fin (n - k + 1), finPref y r.val ≤ 0} := fun hpost ↦ by
        have hp := hpost ⟨k₀ - k, by omega⟩
        rw [finPref_eq_walkSum ξ k (n - k) (k₀ - k) (by omega) ω] at hp
        have hsum := walkSum_add ξ k (k₀ - k) ω; rw [show k + (k₀ - k) = k₀ by omega] at hsum
        have hlt' := hpre₀ ⟨k, hlt⟩; rw [h0 k₀ k hlt.le, h0 k₀ k₀ le_rfl] at hlt'; linarith
      rw [postInd, Set.indicator_of_notMem hnot, mul_zero]
    · have hnot : (fun i : Fin k ↦ ξ i.val ω) ∉
          {y : Fin k → ℝ | ∀ j : Fin k, finPref y j.val < finPref y k} := fun hpre ↦ by
        have hp := hpre ⟨k₀, lt_of_le_of_ne (le_of_not_gt hlt) hne.symm⟩
        rw [h0 k k₀ (by omega), h0 k k le_rfl] at hp; linarith [walkSum_le_walkMax ξ hkn ω, hk₀.2]
      rw [preInd, Set.indicator_of_notMem hnot, zero_mul]
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk₀.1)) hnot

private lemma discrete_wienerHopf_series_factor {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {ξ : ℕ → Ω → ℝ} (h_indep : iIndepFun ξ P) (h_ident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    (∑' n : ℕ, p ^ n * ∫ ω, f (walkMax ξ n ω) * g (walkSum ξ n ω - walkMax ξ n ω) ∂P) =
      (∑' k : ℕ, p ^ k * ∫ ω, preInd f k (fun i : Fin k ↦ ξ i.val ω) ∂P) *
      (∑' m : ℕ, p ^ m * ∫ ω, postInd g m (fun i : Fin m ↦ ξ i.val ω) ∂P) := by
  obtain ⟨Cf, hCf⟩ := hfb; obtain ⟨Cg, hCg⟩ := hgb
  have hCf_nn : 0 ≤ Cf := (abs_nonneg _).trans (hCf 0)
  have hCg_nn : 0 ≤ Cg := (abs_nonneg _).trans (hCg 0)
  have hae_ξ : ∀ i, AEMeasurable (ξ i) P := fun i ↦ (h_ident i).aemeasurable_fst
  let Xk (k : ℕ) (ω : Ω) : ℝ := preInd f k (fun i : Fin k ↦ ξ i.val ω)
  let Ykm (k m : ℕ) (ω : Ω) : ℝ := postInd g m (fun i : Fin m ↦ ξ (k + i.val) ω)
  have hae_Xk : ∀ k, AEStronglyMeasurable (Xk k) P := fun k ↦
    ((measurable_preInd hf k).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ hae_ξ i.val)).aestronglyMeasurable
  have hae_Ykm : ∀ k m, AEStronglyMeasurable (Ykm k m) P := fun k m ↦
    ((measurable_postInd hg m).comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦ hae_ξ (k + i.val))).aestronglyMeasurable
  have hindep_XY : ∀ k m, IndepFun (Xk k) (Ykm k m) P := fun k m ↦
    (h_indep.indepFun_finset₀ (Finset.range k) (Finset.Ico k (k + m))
      (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega) hae_ξ).comp
      ((measurable_preInd hf k).comp (Measurable.of_eval fun (i : Fin k) ↦
        measurable_pi_apply (⟨i.val, Finset.mem_range.mpr i.isLt⟩ : Finset.range k)))
      ((measurable_postInd hg m).comp (Measurable.of_eval fun (i : Fin m) ↦
        measurable_pi_apply (⟨k + i.val, Finset.mem_Ico.mpr
          ⟨Nat.le_add_right k _, Nat.add_lt_add_left i.isLt k⟩⟩ : Finset.Ico k (k + m))))
  have hY_shift : ∀ k m, ∫ ω, Ykm k m ω ∂P = ∫ ω, Ykm 0 m ω ∂P := fun k m ↦ by
    have hid : IdentDistrib (fun ω (i : Fin m) ↦ ξ (k + i.val) ω)
        (fun ω (i : Fin m) ↦ ξ (0 + i.val) ω) P P :=
      IdentDistrib.pi (fun i ↦ (h_ident (k + i.val)).trans (h_ident (0 + i.val)).symm)
        (h_indep.precomp (g :=
          fun i : Fin m ↦ k + i.val) fun _ _ h ↦ Fin.ext (by dsimp at h; omega))
        (h_indep.precomp (g :=
          fun i : Fin m ↦ 0 + i.val) fun _ _ h ↦ Fin.ext (by dsimp at h; omega))
    exact (hid.comp (measurable_postInd hg m)).integral_eq
  have habs_ind : ∀ {α : Type} {s : Set α} {u : α → ℝ} {C : ℝ} {x : α},
      0 ≤ C → |u x| ≤ C → |s.indicator u x| ≤ C := fun {α s u C x} hC hu ↦ by
    by_cases hx : x ∈ s <;> simp [hx, hC, hu]
  have hXk_bd : ∀ k ω, |Xk k ω| ≤ Cf := fun k ω ↦ habs_ind (α := Fin k → ℝ) hCf_nn (hCf _)
  have hYkm_bd : ∀ k m ω, |Ykm k m ω| ≤ Cg := fun k m ω ↦ habs_ind (α := Fin m → ℝ) hCg_nn (hCg _)
  have hterm : ∀ n : ℕ, ∫ ω, f (walkMax ξ n ω) * g (walkSum ξ n ω - walkMax ξ n ω) ∂P =
      ∑ k ∈ Finset.range (n + 1), (∫ ω, Xk k ω ∂P) * ∫ ω, Ykm 0 (n - k) ω ∂P := fun n ↦ by
    rw [show (fun ω ↦ f (walkMax ξ n ω) * g (walkSum ξ n ω - walkMax ξ n ω)) =
        fun ω ↦ ∑ k ∈ Finset.range (n + 1), Xk k ω * Ykm k (n - k) ω by
          ext ω; exact walkMax_first_decomp ξ f g n ω,
      integral_finsetSum (f := fun k ω ↦ Xk k ω * Ykm k (n - k) ω) _ fun k _ ↦
        Integrable.of_bound ((hae_Xk k).mul (hae_Ykm k (n - k))) (Cf * Cg)
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul (hXk_bd k ω) (hYkm_bd k (n - k) ω) (abs_nonneg _) hCf_nn)]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [(hindep_XY k (n - k)).integral_fun_mul_eq_mul_integral (hae_Xk k) (hae_Ykm k (n - k)),
        hY_shift k (n - k)]
  have hsum_bd : ∀ {U : ℕ → Ω → ℝ} {C : ℝ}, (∀ k, AEStronglyMeasurable (U k) P) →
      (∀ k ω, |U k ω| ≤ C) → Summable (fun k ↦ ‖p ^ k * ∫ ω, U k ω ∂P‖) := fun {U C} hU hC ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      have hi : |∫ ω, U k ω ∂P| ≤ C := abs_integral_le_integral_abs.trans
        ((integral_mono (Integrable.of_bound (hU k) C (Filter.Eventually.of_forall fun ω ↦ by
          simpa [Real.norm_eq_abs] using hC k ω)).abs (integrable_const C) (hC k)).trans (by simp))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hp.1.le k)]
      nlinarith [hi, pow_nonneg hp.1.le k]) ((summable_geometric_of_lt_one hp.1.le hp.2).mul_left C)
  simp_rw [hterm, show ∀ m, ∫ ω, postInd g m (fun i : Fin m ↦ ξ i.val ω) ∂P = ∫ ω, Ykm 0 m ω ∂P from
    fun m ↦ by simp [Ykm]]
  rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hsum_bd hae_Xk hXk_bd)
    (hsum_bd (hae_Ykm 0) (hYkm_bd 0))]
  refine tsum_congr fun n ↦ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [show p ^ n = p ^ k * p ^ (n - k) by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]]; ring

/-- **Discrete Wiener–Hopf factorization at geometric time**: for an i.i.d. real-valued random walk
with increments `ξ : ℕ → Ω → ℝ`, parameter `p ∈ (0, 1)`, and bounded measurable functions
`f, g : ℝ → ℝ`, the running maximum `M_G` and the draw-down `S_G - M_G` at an independent
`Geometric(1 - p)` horizon `G` are independent. -/
theorem discrete_wienerHopf_factorization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {ξ : ℕ → Ω → ℝ} (h_indep : iIndepFun ξ P) (h_ident : ∀ n, IdentDistrib (ξ n) (ξ 0) P P)
    {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ C, ∀ x, |f x| ≤ C) (hgb : ∃ C, ∀ x, |g x| ≤ C) :
    ((1 - p) * ∑' n : ℕ, p ^ n * ∫ ω, f (walkMax ξ n ω) * g (walkSum ξ n ω - walkMax ξ n ω) ∂P) =
      ((1 - p) * ∑' n : ℕ, p ^ n * ∫ ω, f (walkMax ξ n ω) ∂P) *
      ((1 - p) * ∑' n : ℕ, p ^ n * ∫ ω, g (walkSum ξ n ω - walkMax ξ n ω) ∂P) := by
  have h1b : ∃ C : ℝ, ∀ _x : ℝ, |(1 : ℝ)| ≤ C := ⟨1, fun _ ↦ by simp⟩
  have hfg := discrete_wienerHopf_series_factor hp h_indep h_ident hf hg hfb hgb
  have hf1 := discrete_wienerHopf_series_factor hp h_indep h_ident hf measurable_const hfb h1b
  have h1g := discrete_wienerHopf_series_factor hp h_indep h_ident measurable_const hg h1b hgb
  have h11 := discrete_wienerHopf_series_factor hp h_indep h_ident measurable_const
    measurable_const h1b h1b
  simp only [mul_one, one_mul, integral_const, probReal_univ, smul_eq_mul] at hf1 h1g h11
  rw [tsum_geometric_of_lt_one hp.1.le hp.2] at h11; rw [hfg, hf1, h1g]
  set Uf := ∑' k : ℕ, p ^ k * ∫ ω, preInd f k (fun i : Fin k ↦ ξ i.val ω) ∂P
  set Vg := ∑' m : ℕ, p ^ m * ∫ ω, postInd g m (fun i : Fin m ↦ ξ i.val ω) ∂P
  set U1 := ∑' k : ℕ, p ^ k * ∫ ω, preInd (fun _ ↦ 1) k (fun i : Fin k ↦ ξ i.val ω) ∂P
  set V1 := ∑' m : ℕ, p ^ m * ∫ ω, postInd (fun _ ↦ 1) m (fun i : Fin m ↦ ξ i.val ω) ∂P
  have hnorm : (1 - p) * (U1 * V1) = 1 := by rw [← h11, mul_inv_cancel₀ (sub_ne_zero.mpr hp.2.ne')]
  calc (1 - p) * (Uf * Vg) = ((1 - p) * (U1 * V1)) * ((1 - p) * (Uf * Vg)) := by rw [hnorm, one_mul]
    _ = ((1 - p) * (Uf * V1)) * ((1 - p) * (U1 * Vg)) := by ring
end DiscreteWienerHopf

/-! ### Spitzer's expectation identity via the deterministic cyclic-shift identity -/

section SpitzerIdentity

/-- **Deterministic cyclic-shift maximum-increment identity**: for any `n ≥ 1` and any real tuple
`a : Fin n → ℝ`, summing `cyclicWalkMax a j n - cyclicWalkMax a j (n - 1)` over all `n` cyclic
starting points `j : Fin n` equals `max 0 (∑ i, a i)`. -/
theorem sum_cyclicShift_walkMax_sub_eq_posPart {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    ∑ j : Fin n, (cyclicWalkMax a j n - cyclicWalkMax a j (n - 1)) = max 0 (∑ i, a i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.succ_sub_one]; let T : ℝ := ∑ i : Fin (m + 1), a i
  simp_rw [show ∀ j : Fin (m + 1),
      cyclicWalkMax a j (m + 1) - cyclicWalkMax a j m = max 0 (T - cyclicWalkMax a j m) from
    fun j ↦ by rw [cyclicWalkMax_succ, cyclicPrefixSum_self, ← max_sub_sub_right, sub_self]]
  by_cases hT : 0 < T
  · rw [max_eq_right hT.le]
    let S : ℕ → ℝ := fun r ↦ ∑ i ∈ Finset.range r, a ⟨i % (m + 1), Nat.mod_lt i hn⟩
    have hS_add : ∀ r k : ℕ,
        S (r + k) = S r + cyclicPrefixSum a ⟨r % (m + 1), Nat.mod_lt r hn⟩ k := fun r k ↦ by
      simp only [S, cyclicPrefixSum, Finset.sum_range_add]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by congr 1; ext; simp [Nat.add_mod]
    have hS_per : ∀ r : ℕ, S (r + (m + 1)) = S r + T := fun r ↦ by
      rw [hS_add r (m + 1), cyclicPrefixSum_self]
    let B : ℕ → ℝ := fun r ↦
      (Finset.Icc r (r + m)).sup' ⟨r, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right r m⟩⟩ S
    have hB_eq : ∀ r : ℕ, B r = S r + cyclicWalkMax a ⟨r % (m + 1), Nat.mod_lt r hn⟩ m := fun r ↦
      le_antisymm (Finset.sup'_le _ _ fun u hu ↦ by
        simp only [Finset.mem_Icc] at hu; rw [← show r + (u - r) = u by omega, hS_add r (u - r)]
        gcongr; exact Finset.le_sup' (fun k ↦ cyclicPrefixSum a ⟨r % (m + 1), Nat.mod_lt r hn⟩ k)
          (Finset.mem_range.mpr (by omega)))
      (by rw [add_comm, ← le_sub_iff_add_le]; refine Finset.sup'_le _ _ fun k hk ↦ ?_
          rw [le_sub_iff_add_le, add_comm, ← hS_add r k]
          exact Finset.le_sup' S (Finset.mem_Icc.mpr
            ⟨Nat.le_add_right r k, by have := Finset.mem_range.mp hk; omega⟩))
    have hB_succ : ∀ r : ℕ, B (r + 1) = max (B r) (S (r + (m + 1))) := fun r ↦
      le_antisymm (Finset.sup'_le _ _ fun u hu ↦ by
        simp only [Finset.mem_Icc] at hu
        by_cases hle : u ≤ r + m
        · exact (Finset.le_sup' S (Finset.mem_Icc.mpr ⟨by omega, hle⟩)).trans (le_max_left _ _)
        · exact (show u = r + (m + 1) by omega) ▸ le_max_right _ _)
      (max_le (Finset.sup'_le _ _ fun u hu ↦ by
        simp only [Finset.mem_Icc] at hu
        by_cases hgt : r + 1 ≤ u
        · exact Finset.le_sup' S (Finset.mem_Icc.mpr ⟨hgt, by omega⟩)
        · rw [show u = r by omega]
          exact (show S r ≤ S (r + (m + 1)) by linarith [hS_per r]).trans
            (Finset.le_sup' S (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
        (Finset.le_sup' S (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)))
    have hB_per : B (m + 1) = B 0 + T := by
      rw [hB_eq (m + 1), hB_eq 0, show S (m + 1) = S 0 + T by simpa using hS_per 0,
        show (⟨(m + 1) % (m + 1), Nat.mod_lt (m + 1) hn⟩ : Fin (m + 1)) =
          ⟨0 % (m + 1), Nat.mod_lt 0 hn⟩ by ext; simp]; ring
    simp_rw [show ∀ j : Fin (m + 1),
        max 0 (T - cyclicWalkMax a j m) = B (j.val + 1) - B j.val from fun j ↦ by
      rw [hB_succ j.val, ← max_sub_sub_right, sub_self, hS_per j.val, hB_eq j.val,
        show (⟨j.val % (m + 1), Nat.mod_lt j.val hn⟩ : Fin (m + 1)) = j from
          Fin.ext (Nat.mod_eq_of_lt j.isLt)]; congr 1; ring]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ B (r + 1) - B r), Finset.sum_range_sub B (m + 1),
      hB_per, add_sub_cancel_left]
  · rw [max_eq_left (le_of_not_gt hT)]
    exact Finset.sum_eq_zero fun j _ ↦ max_eq_left (by linarith [cyclicWalkMax_nonneg a j m])

private lemma walkMax_integrable_and_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (h_ident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    (h_int : Integrable (fun ω ↦ max 0 (ξ 0 ω)) P) (n : ℕ) :
    Integrable (fun ω ↦ max 0 (walkSum ξ n ω)) P ∧ Integrable (walkMax ξ n) P ∧
      (∫ ω, max 0 (walkSum ξ n ω) ∂P) ≤ (n : ℝ) * ∫ ω, max 0 (ξ 0 ω) ∂P := by
  have hae_ξ : ∀ i, AEMeasurable (ξ i) P := fun i ↦ (h_ident i).aemeasurable_fst
  have hmeas_pos : Measurable (fun x : ℝ ↦ max (0 : ℝ) x) := measurable_const.sup measurable_id
  have hint_pos : ∀ i, Integrable (fun ω ↦ max 0 (ξ i ω)) P := fun i ↦
    ((h_ident i).comp hmeas_pos).integrable_iff.mpr h_int
  have hdom := integrable_finsetSum (Finset.range n) fun i _ ↦ hint_pos i
  have hle : ∀ k ≤ n, ∀ ω, walkSum ξ k ω ≤ ∑ i ∈ Finset.range n, max 0 (ξ i ω) := fun k hk ω ↦
    (Finset.sum_le_sum fun _ _ ↦ le_max_right _ _).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun _ _ _ ↦ le_max_left _ _)
  have hS_pt : ∀ ω, max 0 (walkSum ξ n ω) ≤ ∑ i ∈ Finset.range n, max 0 (ξ i ω) := fun ω ↦
    max_le (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _) (hle n le_rfl ω)
  have hS_int := Integrable.mono' hdom
    (hmeas_pos.comp_aemeasurable (aemeasurable_walkSum hae_ξ n)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]; exact hS_pt ω)
  have hM_int := Integrable.mono' hdom (aemeasurable_walkMax hae_ξ n).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (walkMax_nonneg ξ n ω)]
      exact Finset.sup'_le _ _ fun k hk ↦ hle k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) ω)
  have hsum_dom : ∫ ω, ∑ i ∈ Finset.range n, max 0 (ξ i ω) ∂P =
      (n : ℝ) * ∫ ω, max 0 (ξ 0 ω) ∂P := by
    rw [integral_finsetSum _ fun i _ ↦ hint_pos i]
    simp_rw [show ∀ i, ∫ ω, max 0 (ξ i ω) ∂P = ∫ ω, max 0 (ξ 0 ω) ∂P from
      fun i ↦ ((h_ident i).comp hmeas_pos).integral_eq]; simp [Finset.sum_const, nsmul_eq_mul]
  exact ⟨hS_int, hM_int, hsum_dom ▸ integral_mono hS_int hdom hS_pt⟩

/-- **Spitzer's finite-horizon expectation identity**: for i.i.d. real-valued increments
`ξ : ℕ → Ω → ℝ` with `Integrable (fun ω ↦ max 0 (ξ 0 ω)) P`,
`𝔼[M_n] = ∑_{k=0}^{n-1} (1 / (k + 1)) * 𝔼[max 0 S_{k+1}]`. -/
theorem spitzer_expectation_fin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (h_indep : iIndepFun ξ P)
    (h_ident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    (h_int : Integrable (fun ω ↦ max 0 (ξ 0 ω)) P) (n : ℕ) :
    ∫ ω, walkMax ξ n ω ∂P =
      ∑ k ∈ Finset.range n, (1 / ((k + 1 : ℕ) : ℝ)) * ∫ ω, max 0 (walkSum ξ (k + 1) ω) ∂P := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]; have hm1 : 0 < m + 1 := Nat.zero_lt_succ m
    let X : Ω → Fin (m + 1) → ℝ := fun ω i ↦ ξ i.val ω
    have hshift_ident : ∀ j : Fin (m + 1),
        IdentDistrib (fun ω i ↦ ξ (cyclicShiftEquiv j i).val ω) X P P := fun j ↦
      IdentDistrib.pi (fun i ↦ (h_ident _).trans (h_ident _).symm)
        (h_indep.precomp (g := fun i : Fin (m + 1) ↦ (cyclicShiftEquiv j i).val) fun _ _ h ↦
          (cyclicShiftEquiv j).injective (Fin.ext h))
        (h_indep.precomp (g := fun i : Fin (m + 1) ↦ i.val) fun _ _ h ↦ Fin.ext h)
    have hwm_zero : ∀ (ω : Ω) (r : ℕ), r ≤ m + 1 →
        cyclicWalkMax (X ω) ⟨0, hm1⟩ r = walkMax ξ r ω := fun ω r hr ↦
      Finset.sup'_congr _ rfl fun k hk ↦ Finset.sum_congr rfl fun i hi ↦ by
        simp [X, Nat.mod_eq_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi)
          (le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hr))]
    let Δ (j : Fin (m + 1)) (ω : Ω) : ℝ :=
      cyclicWalkMax (X ω) j (m + 1) - cyclicWalkMax (X ω) j m
    let Φ (x : Fin (m + 1) → ℝ) : ℝ :=
      cyclicWalkMax x ⟨0, hm1⟩ (m + 1) - cyclicWalkMax x ⟨0, hm1⟩ m
    have hmeas_Φ : Measurable Φ := by
      have hwm : ∀ r, Measurable (fun x : Fin (m + 1) → ℝ ↦ cyclicWalkMax x ⟨0, hm1⟩ r) := by
        intro r; induction r with
        | zero => exact (show (fun x ↦ cyclicWalkMax x ⟨0, hm1⟩ 0) = fun _ ↦ 0 by
            ext; simp) ▸ measurable_const
        | succ t iht =>
          exact (show (fun x ↦ cyclicWalkMax x ⟨0, hm1⟩ (t + 1)) =
              fun x ↦ max (cyclicWalkMax x ⟨0, hm1⟩ t) (cyclicPrefixSum x ⟨0, hm1⟩ (t + 1)) by
            ext; exact cyclicWalkMax_succ _ _ _) ▸
            iht.sup (Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _)
      exact (hwm (m + 1)).sub (hwm m)
    have hΔ_comp : ∀ j : Fin (m + 1), Δ j = Φ ∘ (fun ω i ↦ ξ (cyclicShiftEquiv j i).val ω) := by
      intro j; ext ω; simp only [Function.comp_def, Φ, Δ]
      have hsw : ∀ r, cyclicWalkMax (fun i ↦ X ω (cyclicShiftEquiv j i)) ⟨0, hm1⟩ r =
          cyclicWalkMax (X ω) j r := fun r ↦
        Finset.sup'_congr _ rfl fun k _ ↦ cyclicPrefixSum_shift hm1 (X ω) j k
      exact congrArg₂ Sub.sub (hsw (m + 1)).symm (hsw m).symm
    have hM1 := (walkMax_integrable_and_bound h_ident h_int (m + 1)).2.1
    have hM0 := (walkMax_integrable_and_bound h_ident h_int m).2.1
    have hΔ0_eq : Δ ⟨0, hm1⟩ = fun ω ↦ walkMax ξ (m + 1) ω - walkMax ξ m ω := by
      ext ω; simp only [Δ, hwm_zero ω (m + 1) le_rfl, hwm_zero ω m (Nat.le_succ m)]
    have hΔ_id : ∀ j : Fin (m + 1), IdentDistrib (Δ j) (Δ ⟨0, hm1⟩) P P := fun j ↦ by
      rw [hΔ_comp j, show Δ ⟨0, hm1⟩ = Φ ∘ X from rfl]; exact (hshift_ident j).comp hmeas_Φ
    have hmul : ((m + 1 : ℕ) : ℝ) * ∫ ω, (walkMax ξ (m + 1) ω - walkMax ξ m ω) ∂P =
        ∫ ω, max 0 (walkSum ξ (m + 1) ω) ∂P := by
      rw [← hΔ0_eq]
      calc ((m + 1 : ℕ) : ℝ) * ∫ ω, Δ ⟨0, hm1⟩ ω ∂P
          = ∑ _j : Fin (m + 1), ∫ ω, Δ ⟨0, hm1⟩ ω ∂P := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ j : Fin (m + 1), ∫ ω, Δ j ω ∂P :=
            Finset.sum_congr rfl fun j _ ↦ (hΔ_id j).integral_eq.symm
        _ = ∫ ω, ∑ j : Fin (m + 1), Δ j ω ∂P := (integral_finsetSum _ fun j _ ↦
            (hΔ_id j).integrable_iff.mpr (hΔ0_eq ▸ hM1.sub hM0)).symm
        _ = ∫ ω, max 0 (walkSum ξ (m + 1) ω) ∂P := integral_congr_ae (Filter.Eventually.of_forall
            fun ω ↦ by
              dsimp only [Δ]; have hdet := sum_cyclicShift_walkMax_sub_eq_posPart hm1 (X ω)
              simp only [Nat.add_sub_cancel] at hdet
              rw [hdet, Fin.sum_univ_eq_sum_range (fun i ↦ ξ i ω) (m + 1)]; rfl)
    have hsub := integral_sub hM1 hM0
    rw [one_div, ← hmul, inv_mul_cancel_left₀ (by positivity)]; linarith

/-- **Spitzer's geometric-horizon expectation identity**: for `p ∈ (0, 1)` and i.i.d. real-valued
increments `ξ : ℕ → Ω → ℝ` with `Integrable (fun ω ↦ max 0 (ξ 0 ω)) P`,
`(1 - p) * ∑' n, p ^ n * 𝔼[M_n] = ∑' k, (p ^ (k + 1) / (k + 1)) * 𝔼[max 0 S_{k+1}]`. -/
theorem spitzer_expectation_geom {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {ξ : ℕ → Ω → ℝ} (h_indep : iIndepFun ξ P) (h_ident : ∀ k, IdentDistrib (ξ k) (ξ 0) P P)
    (h_int : Integrable (fun ω ↦ max 0 (ξ 0 ω)) P) :
    (1 - p) * ∑' n : ℕ, p ^ n * ∫ ω, walkMax ξ n ω ∂P =
      ∑' k : ℕ, (p ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) * ∫ ω, max 0 (walkSum ξ (k + 1) ω) ∂P := by
  let C : ℝ := ∫ ω, max 0 (ξ 0 ω) ∂P
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (p ^ k / (k : ℝ)) * ∫ ω, max 0 (walkSum ξ k ω) ∂P
  have hsum_a : Summable (fun k ↦ ‖a k‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ by
      rw [Real.norm_eq_abs]; dsimp only [a]; split_ifs with hk
      · rw [abs_zero]
        exact mul_nonneg (pow_nonneg hp.1.le k) (integral_nonneg fun _ ↦ le_max_left 0 _)
      · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
        rw [abs_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg hp.1.le k) hk_pos.le)
          (integral_nonneg fun _ ↦ le_max_left 0 _))]
        calc (p ^ k / (k : ℝ)) * ∫ ω, max 0 (walkSum ξ k ω) ∂P
            ≤ (p ^ k / (k : ℝ)) * ((k : ℝ) * C) := mul_le_mul_of_nonneg_left
              (walkMax_integrable_and_bound h_ident h_int k).2.2
              (div_nonneg (pow_nonneg hp.1.le k) hk_pos.le)
          _ = p ^ k * C := by field_simp [hk_pos.ne'])
      ((summable_geometric_of_lt_one hp.1.le hp.2).mul_right C)
  have hsum_p : Summable (fun m : ℕ ↦ ‖p ^ m‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hp.1.le _)] using
      summable_geometric_of_lt_one hp.1.le hp.2
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hsum_a hsum_p
  have hconv : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), a k * p ^ (n - k) =
      p ^ n * ∫ ω, walkMax ξ n ω ∂P := fun n ↦ by
    have ha0 : a 0 = 0 := by simp [a]
    rw [Finset.sum_range_succ', ha0, zero_mul, add_zero,
      spitzer_expectation_fin h_indep h_ident h_int n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpow : p ^ (k + 1) * p ^ (n - (k + 1)) = p ^ n := by
      rw [← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hk)]
    simp only [a, Nat.succ_ne_zero, ↓reduceIte]; rw [div_eq_mul_inv, one_div, ← hpow]; ring
  simp_rw [hconv] at hcauchy; rw [tsum_geometric_of_lt_one hp.1.le hp.2] at hcauchy
  rw [← hcauchy, mul_comm (∑' k, a k), ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hp.2.ne'),
    one_mul, hsum_a.of_norm.tsum_eq_zero_add]; simp [a]
end SpitzerIdentity

/-! ### Non-vacuity and sharpness examples -/
section Examples

-- Concrete non-vacuity check for `ballotGoodSet`, `ballotStrictGoodSet`, and `posSupportCount`
-- on `Fin 3` (`a = ![0, 3 / 2, 0]`, `h = 1`).
example :
    let a : Fin 3 → ℝ := ![0, (3 : ℝ) / 2, 0]
    (0 : Fin 3) ∈ ballotStrictGoodSet a 1 ∧ (1 : Fin 3) ∉ ballotGoodSet a 1 ∧
      posSupportCount a = 1 := by
  intro a; refine ⟨?_, ?_, ?_⟩
  · rw [mem_ballotStrictGoodSet]; intro k hk
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by simp only [Finset.mem_Icc] at hk; omega) with
      rfl | rfl | rfl
    · simp [cyclicPrefixSum, a]
    · simp [cyclicPrefixSum, Finset.sum_range_succ, a]; norm_num
    · simp [cyclicPrefixSum, Finset.sum_range_succ, a]
  · rw [mem_ballotGoodSet]; intro h; have h1 := h 1 (by simp); simp [cyclicPrefixSum, a] at h1
    linarith
  · classical rw [posSupportCount, show (Finset.univ.filter fun i : Fin 3 ↦ 0 < a i) = {1} by
      ext i; fin_cases i <;> simp [a]]; rfl

-- Concrete check for `sum_cyclicShift_walkMax_sub_eq_posPart` in the positive-sum regime.
example :
    ∑ j : Fin 2, (cyclicWalkMax (![(3 : ℝ), -1]) j 2 - cyclicWalkMax (![(3 : ℝ), -1]) j 1) = 2 := by
  rw [sum_cyclicShift_walkMax_sub_eq_posPart (by decide : 0 < 2), Fin.sum_univ_two]; norm_num

-- Concrete check for `sum_cyclicShift_walkMax_sub_eq_posPart` in the negative-sum regime.
example :
    ∑ j : Fin 2, (cyclicWalkMax (![(1 : ℝ), -2]) j 2 - cyclicWalkMax (![(1 : ℝ), -2]) j 1) = 0 := by
  rw [sum_cyclicShift_walkMax_sub_eq_posPart (by decide : 0 < 2), Fin.sum_univ_two]; norm_num

-- Concrete non-vacuity check for `spitzer_expectation_fin` on the nontrivial probability space
-- `(Bool, Measure.dirac true)` with constant unit increments.
example (n : ℕ) :
    ∫ ω, walkMax (fun (_ : ℕ) (_ : Bool) ↦ (1 : ℝ)) n ω ∂(Measure.dirac true) = (n : ℝ) := by
  have h_indep : iIndepFun (fun (_ : ℕ) (_ : Bool) ↦ (1 : ℝ)) (Measure.dirac true) := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets _
    by_cases hall : ∀ i ∈ S, (1 : ℝ) ∈ sets i
    · rw [show (⋂ i ∈ S, (fun _ : Bool ↦ (1 : ℝ)) ⁻¹' sets i) = Set.univ by ext; simpa using hall,
        measure_univ, Finset.prod_eq_one fun i hi ↦ by
          rw [show (fun _ : Bool ↦ (1 : ℝ)) ⁻¹' sets i = Set.univ by ext; simp [hall i hi],
            measure_univ]]
    · push Not at hall; obtain ⟨i₀, hi₀, hnot⟩ := hall
      have he : (fun _ : Bool ↦ (1 : ℝ)) ⁻¹' sets i₀ = ∅ := Set.preimage_const_of_notMem hnot
      rw [Set.eq_empty_of_subset_empty ((Set.iInter₂_subset i₀ hi₀).trans he.subset),
        measure_empty, (Finset.prod_eq_zero (f := fun i ↦ (Measure.dirac true)
          ((fun _ : Bool ↦ (1 : ℝ)) ⁻¹' sets i)) hi₀ (by rw [he, measure_empty])).symm]
  rw [spitzer_expectation_fin h_indep (fun _ ↦ IdentDistrib.refl aemeasurable_const)
    (integrable_const _) n, Finset.sum_congr rfl fun k _ ↦ by
      simp_rw [show ∀ ω : Bool, walkSum (fun (_ : ℕ) (_ : Bool) ↦ (1 : ℝ)) (k + 1) ω =
          ((k + 1 : ℕ) : ℝ) from fun _ ↦ by simp [walkSum]]
      rw [max_eq_right (by positivity), integral_const, probReal_univ, smul_eq_mul, one_mul,
        one_div, inv_mul_cancel₀ (by positivity)],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
end Examples
end PaperLib.Probability
