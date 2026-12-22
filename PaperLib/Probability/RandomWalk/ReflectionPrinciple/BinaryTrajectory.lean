module

public import Mathlib.Probability.Process.HittingTime

/-!
# Binary Nearest-Neighbor Trajectories and Post-Hitting Reflection

Finite-horizon nearest-neighbor random walks on `ℤ` are parameterized by binary step words
`ε : Fin n → Bool` with signed unit increments `binaryStep b = if b then 1 else -1` and clamped
partial-sum trajectories `binaryWalkPos x ε k = x + ∑ j : Fin n with j.1 < k, binaryStep (ε j)`.
Reflecting the suffix of `ε` at and after the first hitting time of a barrier `a : ℤ` yields an
involution `reflectBinarySteps x a` on `Fin n → Bool` that preserves the trajectory up to hitting
`a`, mirrors it to `2 * a - binaryWalkPos x ε k` thereafter, preserves the hitting time, and
restricts to an explicit bijection between words reaching `≥ a` and ending at `y ≤ a` and words
ending at `2 * a - y`.

## Main declarations

- `TauCeti.Probability.binaryStep`, `TauCeti.Probability.binaryWalkPos`: signed unit increments on
  `Bool` and clamped finite-horizon partial-sum trajectories on `Fin n → Bool`, with step,
  clamping, translation, negation, reindexing (`binaryWalkPos_congr_fin`), and endpoint upward-step
  count formulas (`binaryWalkPos_end`).
- `TauCeti.Probability.reflectBinarySteps`, `TauCeti.Probability.reflectBinaryStepsEquiv`,
  `TauCeti.Probability.reflectMaxEndpointEquiv`: post-hitting reflection on `Fin n → Bool`,
  pre-hitting invariance and post-hitting `2 * a - S_k` reflection formulas, hitting-time invariance
  and involutivity, discrete intermediate-value crossing (`exists_eq_of_unit_step`,
  `exists_le_binaryWalkPos_iff_hittingAfter_ne_top`,
  `exists_le_binaryWalkPos_iff_hittingAfter_le`), and the restricted endpoint bijection.
-/

public section

open Finset MeasureTheory

namespace TauCeti.Probability

/-! ### Signed unit increments and clamped binary step trajectories -/

section BinaryTrajectory

/-- The signed unit nearest-neighbor increment on `ℤ` sending `true` to `1` and `false` to `-1`. -/
def binaryStep (b : Bool) : ℤ :=
  if b then 1 else -1

/-- Definitional expansion of `binaryStep`. -/
theorem binaryStep_def (b : Bool) : binaryStep b = if b then 1 else -1 := by rfl

/-- Evaluation of `binaryStep` at `true` (`= 1`). -/
@[simp, grind =]
theorem binaryStep_true : binaryStep true = 1 := by rfl

/-- Evaluation of `binaryStep` at `false` (`= -1`). -/
@[simp, grind =]
theorem binaryStep_false : binaryStep false = -1 := by rfl

/-- Negating a boolean flips the sign of `binaryStep`. -/
@[simp, grind =]
theorem binaryStep_not (b : Bool) : binaryStep (!b) = -binaryStep b := by
  cases b <;> rfl

/-- Every `binaryStep` has unit absolute value `1`. -/
@[simp, grind =]
theorem abs_binaryStep (b : Bool) : |binaryStep b| = 1 := by
  cases b <;> rfl

/-- The clamped partial-sum trajectory of a finite binary step word `ε : Fin n → Bool` started at
`x : ℤ`, summing `binaryStep (ε j)` over indices `j < min(n, k)`. -/
def binaryWalkPos {n : ℕ} (x : ℤ) (ε : Fin n → Bool) (k : ℕ) : ℤ :=
  x + ∑ j : Fin n with j.val < k, binaryStep (ε j)

/-- Definitional expansion of `binaryWalkPos`. -/
theorem binaryWalkPos_def {n : ℕ} (x : ℤ) (ε : Fin n → Bool) (k : ℕ) :
    binaryWalkPos x ε k = x + ∑ j : Fin n with j.val < k, binaryStep (ε j) := by rfl

/-- At time `0`, `binaryWalkPos x ε 0` equals the initial position `x`. -/
@[simp, grind =]
theorem binaryWalkPos_zero {n : ℕ} (x : ℤ) (ε : Fin n → Bool) :
    binaryWalkPos x ε 0 = x := by
  simp [binaryWalkPos]

/-- Translation covariance of `binaryWalkPos` in the starting position. -/
theorem binaryWalkPos_add {n : ℕ} (x y : ℤ) (ε : Fin n → Bool) (k : ℕ) :
    binaryWalkPos (x + y) ε k = x + binaryWalkPos y ε k := by
  simp [binaryWalkPos, add_assoc]

/-- Decomposition of `binaryWalkPos x ε k` into `x + binaryWalkPos 0 ε k`. -/
theorem binaryWalkPos_eq_add_zero {n : ℕ} (x : ℤ) (ε : Fin n → Bool) (k : ℕ) :
    binaryWalkPos x ε k = x + binaryWalkPos 0 ε k := by
  simpa using binaryWalkPos_add x 0 ε k

/-- Negating all bits of `ε` and negating the initial state negates `binaryWalkPos`. -/
theorem binaryWalkPos_neg {n : ℕ} (x : ℤ) (ε : Fin n → Bool) (k : ℕ) :
    binaryWalkPos (-x) (fun j ↦ !ε j) k = -binaryWalkPos x ε k := by
  simp [binaryWalkPos, sum_neg_distrib, neg_add_rev, add_comm]

/-- Reindexing `Fin m ≃ Fin m'` via `finCongr` preserves `binaryWalkPos`. -/
theorem binaryWalkPos_congr_fin {m m' : ℕ} (h : m = m') (x : ℤ) (ε : Fin m → Bool) (k : ℕ) :
    binaryWalkPos x (Equiv.arrowCongr (finCongr h) (Equiv.refl Bool) ε) k =
      binaryWalkPos x ε k := by
  subst h
  rfl

/-- One-step forward recursion of `binaryWalkPos` strictly before horizon `n`. -/
theorem binaryWalkPos_succ_of_lt {n : ℕ} (x : ℤ) (ε : Fin n → Bool) {k : ℕ} (hk : k < n) :
    binaryWalkPos x ε (k + 1) = binaryWalkPos x ε k + binaryStep (ε ⟨k, hk⟩) := by
  have hfilt : ({j : Fin n | j.val < k + 1} : Finset (Fin n)) =
      insert ⟨k, hk⟩ ({j : Fin n | j.val < k} : Finset (Fin n)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [binaryWalkPos, hfilt, sum_insert (by simp), binaryWalkPos]
  ring

/-- Beyond the word length `n`, `binaryWalkPos x ε k` clamps at `binaryWalkPos x ε n`. -/
theorem binaryWalkPos_of_ge {n : ℕ} (x : ℤ) (ε : Fin n → Bool) {k : ℕ} (hk : n ≤ k) :
    binaryWalkPos x ε k = binaryWalkPos x ε n := by
  simp only [binaryWalkPos]
  congr 2
  ext j
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun _ ↦ j.isLt, fun hj ↦ lt_of_lt_of_le hj hk⟩

/-- Consecutive positions of `binaryWalkPos` differ by at most `1`. -/
theorem abs_binaryWalkPos_succ_sub_le_one {n : ℕ} (x : ℤ) (ε : Fin n → Bool) (k : ℕ) :
    |binaryWalkPos x ε (k + 1) - binaryWalkPos x ε k| ≤ 1 := by
  by_cases hk : k < n
  · rw [binaryWalkPos_succ_of_lt x ε hk, add_sub_cancel_left, abs_binaryStep]
  · have hge : n ≤ k := Nat.le_of_not_lt hk
    rw [binaryWalkPos_of_ge x ε (Nat.le_succ_of_le hge), binaryWalkPos_of_ge x ε hge, sub_self,
      abs_zero]
    exact zero_le_one

/-- Terminal position formula in terms of the number of `true` upward steps in `ε`. -/
theorem binaryWalkPos_end {n : ℕ} (x : ℤ) (ε : Fin n → Bool) :
    binaryWalkPos x ε n = x + 2 * (#{j : Fin n | ε j = true} : ℤ) - n := by
  have huniv : ({j : Fin n | j.val < n} : Finset (Fin n)) = univ := by ext j; simp
  rw [binaryWalkPos, huniv, ← sum_filter_add_sum_filter_not univ (fun j : Fin n ↦ ε j = true)]
  have ht : ∑ j : Fin n with ε j = true, binaryStep (ε j) = #{j : Fin n | ε j = true} := by
    rw [sum_congr rfl fun j hj ↦ by rw [(mem_filter.mp hj).2, binaryStep_true], sum_const]
    simp
  have hf : ∑ j : Fin n with ε j ≠ true, binaryStep (ε j) = -(#{j : Fin n | ε j ≠ true} : ℤ) := by
    rw [sum_congr rfl fun j hj ↦ by
      rw [Bool.eq_false_iff.mpr (mem_filter.mp hj).2, binaryStep_false], sum_const]
    simp
  have hc : #{j : Fin n | ε j = true} + #{j : Fin n | ε j ≠ true} = n := by
    simpa using card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (p := fun j : Fin n ↦ ε j = true)
  rw [ht, hf]
  omega

/-- Hitting `{a}` at or before `m` is equivalent to the existence of `k ≤ m` with
`binaryWalkPos x ε k = a`. -/
theorem hittingAfter_binaryWalkPos_le_nat_iff {n : ℕ} {x a : ℤ} {ε : Fin n → Bool} {m : ℕ} :
    Function.hittingAfter (binaryWalkPos x ε) {a} 0 ≤ (m : WithTop ℕ) ↔
      ∃ k ≤ m, binaryWalkPos x ε k = a := by
  convert Function.hittingAfter_le_iff (f := binaryWalkPos x ε) (A := {a}) (t₀ := 0) (t := m)
    using 1
  simp [Set.mem_Icc]

/-- Finite-horizon hitting-time equivalence: since `binaryWalkPos x ε` clamps at time `n`, hitting
`{a}` in `ℕ` from time `0` is finite iff it is at most `n`. -/
theorem hittingAfter_binaryWalkPos_ne_top_iff {n : ℕ} {x a : ℤ} {ε : Fin n → Bool} :
    Function.hittingAfter (binaryWalkPos x ε) {a} 0 ≠ ⊤ ↔
      Function.hittingAfter (binaryWalkPos x ε) {a} 0 ≤ (n : WithTop ℕ) := by
  rw [ne_eq, Function.hittingAfter_eq_top_iff, not_forall, hittingAfter_binaryWalkPos_le_nat_iff]
  constructor
  · rintro ⟨j, hj⟩
    simp only [Nat.zero_le, Set.mem_singleton_iff, not_imp, not_not] at hj
    by_cases hjn : j ≤ n
    · exact ⟨j, hjn, hj.2⟩
    · exact ⟨n, le_rfl, (binaryWalkPos_of_ge x ε (Nat.le_of_not_ge hjn)).symm.trans hj.2⟩
  · rintro ⟨j, _, hja⟩
    exact ⟨j, fun hnot ↦ hnot (Nat.zero_le j) hja⟩

/-- Post-hitting reflection map on finite binary step words: flips `ε j` to `!ε j` at indices `j`
at or after the hitting time of `{a}` by `binaryWalkPos x ε`. -/
noncomputable def reflectBinarySteps {n : ℕ} (x a : ℤ) (ε : Fin n → Bool) : Fin n → Bool :=
  fun j ↦
    if Function.hittingAfter (binaryWalkPos x ε) {a} 0 ≤ (j.val : WithTop ℕ)
      then !ε j else ε j

/-- Definitional expansion of `reflectBinarySteps`. -/
theorem reflectBinarySteps_def {n : ℕ} (x a : ℤ) (ε : Fin n → Bool) :
    reflectBinarySteps x a ε = fun j ↦
      if Function.hittingAfter (binaryWalkPos x ε) {a} 0 ≤ (j.val : WithTop ℕ)
        then !ε j else ε j := by rfl

/-- Coordinate evaluation of `reflectBinarySteps`. -/
@[simp, grind =]
theorem reflectBinarySteps_apply {n : ℕ} (x a : ℤ) (ε : Fin n → Bool) (j : Fin n) :
    reflectBinarySteps x a ε j =
      if Function.hittingAfter (binaryWalkPos x ε) {a} 0 ≤ (j.val : WithTop ℕ)
        then !ε j else ε j := by rfl

/-- Coordinate evaluation of `reflectBinarySteps` strictly before the hitting time. -/
theorem reflectBinarySteps_apply_of_lt {n : ℕ} {x a : ℤ} {ε : Fin n → Bool} {j : Fin n}
    (hj : (j.val : WithTop ℕ) < Function.hittingAfter (binaryWalkPos x ε) {a} 0) :
    reflectBinarySteps x a ε j = ε j := by
  rw [reflectBinarySteps_apply, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hj)]

/-- Coordinate evaluation of `reflectBinarySteps` at or after the hitting time. -/
theorem reflectBinarySteps_apply_of_ge {n : ℕ} {x a : ℤ} {ε : Fin n → Bool} {j : Fin n}
    (hj : Function.hittingAfter (binaryWalkPos x ε) {a} 0 ≤ (j.val : WithTop ℕ)) :
    reflectBinarySteps x a ε j = !ε j := by
  rw [reflectBinarySteps_apply, ite_eq_left_iff.mpr fun hnot ↦ absurd hj hnot]

/-- Before or at the hitting time of `{a}`, post-hitting reflection preserves the trajectory. -/
theorem binaryWalkPos_reflectBinarySteps_of_le {n : ℕ} {x a : ℤ} {ε : Fin n → Bool} {k : ℕ}
    (hk : (k : WithTop ℕ) ≤ Function.hittingAfter (binaryWalkPos x ε) {a} 0) :
    binaryWalkPos x (reflectBinarySteps x a ε) k = binaryWalkPos x ε k := by
  simp only [binaryWalkPos]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hjlt : (j.val : WithTop ℕ) < (k : WithTop ℕ) := WithTop.coe_lt_coe.mpr (mem_filter.mp hj).2
  rw [reflectBinarySteps_apply_of_lt (lt_of_lt_of_le hjlt hk)]

/-- At or after a finite hitting time of `{a}`, post-hitting reflection mirrors the trajectory
across `a` via `2 * a - binaryWalkPos x ε k`. -/
theorem binaryWalkPos_reflectBinarySteps_of_ge {n : ℕ} {x a : ℤ} {ε : Fin n → Bool} {k : ℕ}
    (hk : Function.hittingAfter (binaryWalkPos x ε) {a} 0 ≤ (k : WithTop ℕ)) :
    binaryWalkPos x (reflectBinarySteps x a ε) k = 2 * a - binaryWalkPos x ε k := by
  cases hτ : Function.hittingAfter (binaryWalkPos x ε) {a} 0 with
  | top =>
    rw [hτ] at hk
    exact absurd hk (WithTop.top_le_iff.not.mpr (WithTop.coe_ne_top (a := k)))
  | coe m =>
    have hmem : binaryWalkPos x ε m = a := by
      have hm := Function.hittingAfter_mem_of_ne_top
        (f := binaryWalkPos x ε) (A := {a}) (t₀ := 0) (by simp [hτ])
      rw [hτ] at hm
      exact hm
    have hmk : m ≤ k := WithTop.coe_le_coe.mp (hτ ▸ hk)
    have hsplit : ({j : Fin n | j.val < k} : Finset (Fin n)) =
        ({j : Fin n | j.val < m} : Finset (Fin n)) ∪
          ({j : Fin n | m ≤ j.val ∧ j.val < k} : Finset (Fin n)) := by
      ext j; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
    have hdisj : Disjoint ({j : Fin n | j.val < m} : Finset (Fin n))
        ({j : Fin n | m ≤ j.val ∧ j.val < k} : Finset (Fin n)) := by
      rw [disjoint_filter]; intro j _ hjm ⟨hmj, _⟩; omega
    have hpre : ∑ j : Fin n with j.val < m, binaryStep (reflectBinarySteps x a ε j) =
        ∑ j : Fin n with j.val < m, binaryStep (ε j) :=
      sum_congr rfl fun j hj ↦ congrArg binaryStep <| reflectBinarySteps_apply_of_lt <| by
        rw [hτ]; exact WithTop.coe_lt_coe.mpr (mem_filter.mp hj).2
    have hpost : ∑ j : Fin n with m ≤ j.val ∧ j.val < k, binaryStep (reflectBinarySteps x a ε j) =
        -∑ j : Fin n with m ≤ j.val ∧ j.val < k, binaryStep (ε j) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [reflectBinarySteps_apply_of_ge (by
        rw [hτ]; exact WithTop.coe_le_coe.mpr (mem_filter.mp hj).2.1), binaryStep_not]
    have hpos_m : x + ∑ j : Fin n with j.val < m, binaryStep (ε j) = a := hmem
    have hpos_k : binaryWalkPos x ε k = x + (∑ j : Fin n with j.val < m, binaryStep (ε j) +
        ∑ j : Fin n with m ≤ j.val ∧ j.val < k, binaryStep (ε j)) := by
      rw [binaryWalkPos, hsplit, sum_union hdisj]
    rw [binaryWalkPos, hsplit, sum_union hdisj, hpre, hpost, hpos_k]
    linarith

/-- Post-hitting reflection preserves the hitting time of `{a}`. -/
@[simp, grind =]
theorem hittingAfter_reflectBinarySteps {n : ℕ} (x a : ℤ) (ε : Fin n → Bool) :
    Function.hittingAfter (binaryWalkPos x (reflectBinarySteps x a ε)) {a} 0 =
      Function.hittingAfter (binaryWalkPos x ε) {a} 0 := by
  cases hτ : Function.hittingAfter (binaryWalkPos x ε) {a} 0 with
  | top =>
    have heq : reflectBinarySteps x a ε = ε := by
      ext j; apply reflectBinarySteps_apply_of_lt; rw [hτ]; exact WithTop.coe_lt_top j.val
    rw [heq, hτ]
  | coe m =>
    have hmem : binaryWalkPos x ε m = a := by
      have hm := Function.hittingAfter_mem_of_ne_top
        (f := binaryWalkPos x ε) (A := {a}) (t₀ := 0) (by simp [hτ])
      rw [hτ] at hm; exact hm
    have hm_refl : binaryWalkPos x (reflectBinarySteps x a ε) m = a := by
      rw [binaryWalkPos_reflectBinarySteps_of_le (le_of_eq hτ.symm), hmem]
    have hle : Function.hittingAfter (binaryWalkPos x (reflectBinarySteps x a ε)) {a} 0 ≤
        (m : WithTop ℕ) :=
      Function.hittingAfter_le_of_mem (Nat.zero_le m) hm_refl
    refine le_antisymm hle ?_
    cases hτ' : Function.hittingAfter (binaryWalkPos x (reflectBinarySteps x a ε)) {a} 0 with
    | top => simp
    | coe m' =>
      have hmem' : binaryWalkPos x (reflectBinarySteps x a ε) m' = a := by
        have hm' := Function.hittingAfter_mem_of_ne_top
          (f := binaryWalkPos x (reflectBinarySteps x a ε)) (A := {a}) (t₀ := 0) (by simp [hτ'])
        rw [hτ'] at hm'; exact hm'
      have hle_orig : (m' : WithTop ℕ) ≤ Function.hittingAfter (binaryWalkPos x ε) {a} 0 := by
        rw [hτ]; rwa [hτ'] at hle
      rw [binaryWalkPos_reflectBinarySteps_of_le hle_orig] at hmem'
      rw [← hτ]
      exact Function.hittingAfter_le_of_mem (Nat.zero_le m') hmem'

/-- Post-hitting reflection is an involution on `Fin n → Bool`. -/
@[simp, grind =]
theorem reflectBinarySteps_involutive {n : ℕ} (x a : ℤ) (ε : Fin n → Bool) :
    reflectBinarySteps x a (reflectBinarySteps x a ε) = ε := by
  ext j
  simp only [reflectBinarySteps_apply, hittingAfter_reflectBinarySteps]
  split_ifs <;> simp

/-- Post-hitting reflection packaged as a permutation `Equiv.Perm (Fin n → Bool)`. -/
noncomputable def reflectBinaryStepsEquiv {n : ℕ} (x a : ℤ) : Equiv.Perm (Fin n → Bool) where
  toFun := reflectBinarySteps x a
  invFun := reflectBinarySteps x a
  left_inv := reflectBinarySteps_involutive x a
  right_inv := reflectBinarySteps_involutive x a

/-- Forward evaluation of `reflectBinaryStepsEquiv x a` on a binary step word `ε`. -/
@[simp]
theorem reflectBinaryStepsEquiv_apply {n : ℕ} (x a : ℤ) (ε : Fin n → Bool) :
    reflectBinaryStepsEquiv x a ε = reflectBinarySteps x a ε := by rfl

/-- Inverse evaluation of `reflectBinaryStepsEquiv x a` on a binary step word `ε`. -/
@[simp]
theorem reflectBinaryStepsEquiv_symm_apply {n : ℕ} (x a : ℤ) (ε : Fin n → Bool) :
    (reflectBinaryStepsEquiv x a).symm ε = reflectBinarySteps x a ε := by rfl

/-- Discrete intermediate-value crossing for unit-step integer sequences: if `f 0 ≤ a ≤ f r` and
consecutive values differ by at most `1`, then `f` attains `a` at some time `m ≤ r`. -/
theorem exists_eq_of_unit_step {f : ℕ → ℤ} {a : ℤ} {r : ℕ}
    (h0 : f 0 ≤ a) (hr : a ≤ f r) (hstep : ∀ k < r, |f (k + 1) - f k| ≤ 1) :
    ∃ m ≤ r, f m = a := by
  induction r with
  | zero => exact ⟨0, le_rfl, le_antisymm h0 hr⟩
  | succ r ih =>
    by_cases hfr : a ≤ f r
    · obtain ⟨m, hm, hfm⟩ := ih hfr fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)
      exact ⟨m, Nat.le_succ_of_le hm, hfm⟩
    · have hstep_r : f (r + 1) - f r ≤ 1 := (le_abs_self _).trans (hstep r (Nat.lt_succ_self r))
      exact ⟨r + 1, le_rfl, by omega⟩

/-- Discrete intermediate-value crossing for `binaryWalkPos`: when `x ≤ a`, reaching `≥ a` at some
time `≤ n` is equivalent to hitting `a` at a finite time (`≠ ⊤`). -/
theorem exists_le_binaryWalkPos_iff_hittingAfter_ne_top {n : ℕ} {x a : ℤ} (hxa : x ≤ a)
    (ε : Fin n → Bool) :
    (∃ k ≤ n, a ≤ binaryWalkPos x ε k) ↔
      Function.hittingAfter (binaryWalkPos x ε) {a} 0 ≠ ⊤ := by
  rw [hittingAfter_binaryWalkPos_ne_top_iff, hittingAfter_binaryWalkPos_le_nat_iff]
  refine ⟨fun ⟨r, hrn, har⟩ ↦ ?_, fun ⟨m, hmn, hma⟩ ↦ ⟨m, hmn, hma.symm.le⟩⟩
  obtain ⟨m, hmr, hma⟩ := exists_eq_of_unit_step (f := binaryWalkPos x ε)
    (by simpa using hxa) har (fun k _ ↦ abs_binaryWalkPos_succ_sub_le_one x ε k)
  exact ⟨m, hmr.trans hrn, hma⟩

/-- Discrete intermediate-value crossing in finite-horizon inequality form (`≤ n`). -/
theorem exists_le_binaryWalkPos_iff_hittingAfter_le {n : ℕ} {x a : ℤ} (hxa : x ≤ a)
    (ε : Fin n → Bool) :
    (∃ k ≤ n, a ≤ binaryWalkPos x ε k) ↔
      Function.hittingAfter (binaryWalkPos x ε) {a} 0 ≤ (n : WithTop ℕ) := by
  rw [exists_le_binaryWalkPos_iff_hittingAfter_ne_top hxa, hittingAfter_binaryWalkPos_ne_top_iff]

/-- If `x ≤ a ≤ binaryWalkPos x ε n`, then `binaryWalkPos x ε` hits `a` by time `n`. -/
theorem hittingAfter_binaryWalkPos_le_of_le_end {n : ℕ} {x a : ℤ} {ε : Fin n → Bool}
    (hxa : x ≤ a) (han : a ≤ binaryWalkPos x ε n) :
    Function.hittingAfter (binaryWalkPos x ε) {a} 0 ≤ (n : WithTop ℕ) :=
  (exists_le_binaryWalkPos_iff_hittingAfter_le hxa ε).mp ⟨n, le_rfl, han⟩

/-- Explicit reflection equivalence between binary words reaching `≥ a` on `{0, …, n}` with
terminal position `y` and binary words with terminal position `2 * a - y`, for `x ≤ a` and
`y ≤ a`. -/
noncomputable def reflectMaxEndpointEquiv {n : ℕ} {x a y : ℤ} (hxa : x ≤ a) (hya : y ≤ a) :
    {ε : Fin n → Bool // (∃ k ≤ n, a ≤ binaryWalkPos x ε k) ∧ binaryWalkPos x ε n = y} ≃
      {ε : Fin n → Bool // binaryWalkPos x ε n = 2 * a - y} where
  toFun ε := ⟨reflectBinarySteps x a ε.val, by
    rw [binaryWalkPos_reflectBinarySteps_of_ge
      ((exists_le_binaryWalkPos_iff_hittingAfter_le hxa ε.val).mp ε.property.1), ε.property.2]⟩
  invFun η := ⟨reflectBinarySteps x a η.val, by
    have hhit := hittingAfter_binaryWalkPos_le_of_le_end hxa (by rw [η.property]; omega)
    refine ⟨(exists_le_binaryWalkPos_iff_hittingAfter_le hxa _).mpr
      (by rwa [hittingAfter_reflectBinarySteps]), ?_⟩
    rw [binaryWalkPos_reflectBinarySteps_of_ge hhit, η.property]
    ring⟩
  left_inv ε := Subtype.ext (reflectBinarySteps_involutive x a ε.val)
  right_inv η := Subtype.ext (reflectBinarySteps_involutive x a η.val)

/-- Forward evaluation of `reflectMaxEndpointEquiv` on the underlying binary step word. -/
@[simp]
theorem reflectMaxEndpointEquiv_apply_coe {n : ℕ} {x a y : ℤ} (hxa : x ≤ a) (hya : y ≤ a)
    (ε : {ε : Fin n → Bool // (∃ k ≤ n, a ≤ binaryWalkPos x ε k) ∧ binaryWalkPos x ε n = y}) :
    (reflectMaxEndpointEquiv hxa hya ε : Fin n → Bool) = reflectBinarySteps x a ε.val := by rfl

/-- Inverse evaluation of `reflectMaxEndpointEquiv` on the underlying binary step word. -/
@[simp]
theorem reflectMaxEndpointEquiv_symm_apply_coe {n : ℕ} {x a y : ℤ} (hxa : x ≤ a) (hya : y ≤ a)
    (η : {ε : Fin n → Bool // binaryWalkPos x ε n = 2 * a - y}) :
    ((reflectMaxEndpointEquiv hxa hya).symm η : Fin n → Bool) = reflectBinarySteps x a η.val := by
      rfl

end BinaryTrajectory

end TauCeti.Probability
