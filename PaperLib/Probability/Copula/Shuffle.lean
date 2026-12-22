module

public import PaperLib.Statistics.Dependence.Copula.Basic

import Mathlib.Algebra.BigOperators.Fin

/-!
# Unit-Interval Partitions and Shuffles of the Comonotonicity Copula

This module develops finite partitions of `unitInterval` (`[0, 1]`) and Nelsen's **shuffles of
`M`** (Nelsen 2006, §3.2.3), the class of bivariate copulas obtained by slicing `[0, 1]²` along a
finite horizontal partition `P : UnitPartition n`, permuting the `n` vertical strips according to a
permutation `π : Equiv.Perm (Fin n)` to form the induced vertical partition `P.reindex π`, and
placing probability mass `P.pieceLen i` uniformly along either the main diagonal (`ω i = 1`) or the
opposite diagonal (`ω i = -1`, with orientation signs `ω : Fin n → ℤˣ`) of each active square
`[P.pts i.castSucc, P.pts i.succ] × [(P.reindex π).pts (π i).castSucc,
(P.reindex π).pts (π i).succ]`.

## Main declarations

* `ProbabilityTheory.UnitPartition`: finite nondecreasing partitions `0 = u₀ ≤ u₁ ≤ ⋯ ≤ uₙ = 1` of
  `unitInterval`, equipped with piece lengths `UnitPartition.pieceLen`, permuted vertical partitions
  `UnitPartition.reindex`, reversed partitions `UnitPartition.rev`, the canonical 1-piece partition
  `UnitPartition.unit`, uniform partitions `UnitPartition.uniform`, and interior-splitting-point
  constructors `UnitPartition.ofSplits`, `UnitPartition.two`, and `UnitPartition.three`.
* `ProbabilityTheory.shuffleBlock`, `ProbabilityTheory.Copula.shuffleM`: individual
  diagonal/opposite-diagonal block contributions and the bundled shuffle-of-`M` copula
  `M(n, P, π, ω)`.
* `ProbabilityTheory.Copula.shuffleM_pts_reindex_pts`,
  `ProbabilityTheory.Copula.shuffleM_of_mem_cell`,
  `ProbabilityTheory.Copula.rectVol_shuffleM_cell`: exact grid-vertex, cellwise, and elementary
  grid-rectangle formulas for `Copula.shuffleM`.
* `ProbabilityTheory.Copula.swap_shuffleM`, `ProbabilityTheory.Copula.survival_shuffleM`: exact
  transpose and survival equivariance formulas for shuffles of `M`.
* `ProbabilityTheory.Copula.shuffleM_one_one`,
  `ProbabilityTheory.Copula.shuffleM_revPerm_neg_one`,
  `ProbabilityTheory.Copula.shuffleM_unit_one`,
  `ProbabilityTheory.Copula.shuffleM_unit_neg_one`: recovery of `Copula.frechetUpper` and
  `Copula.frechetLower` as shuffles of `M`.

## References

* Damjana Kokol Bukovšek, Tomaž Košir, Blaž Mojškerc, Matjaž Omladič, *The relation between
  non-exchangeability and radial asymmetry of copulas*, arXiv:2610.16631 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Function Set

namespace ProbabilityTheory

/-! ### 1. Finite Partitions of `unitInterval` -/

/-- A finite partition `0 = u₀ ≤ u₁ ≤ ⋯ ≤ uₙ = 1` of `unitInterval` into `n` subintervals
`[uᵢ, uᵢ₊₁]`. -/
@[ext] structure UnitPartition (n : ℕ) where
  /-- The `n + 1` nondecreasing grid points in `unitInterval`. -/
  pts : Fin (n + 1) → unitInterval
  /-- The initial grid point is `0`. -/
  pts_zero : pts 0 = 0
  /-- The terminal grid point is `1`. -/
  pts_last : pts (Fin.last n) = 1
  /-- Monotonicity of the grid points `0 = u₀ ≤ u₁ ≤ ⋯ ≤ uₙ = 1`. -/
  mono : Monotone pts

namespace UnitPartition

section Basic

variable {n : ℕ}

/-- Every `UnitPartition n` has `n ≠ 0` since `0 ≠ 1` in `unitInterval`. -/
theorem ne_zero (P : UnitPartition n) : n ≠ 0 := by
  rintro rfl
  have h01 : (0 : unitInterval) = 1 := P.pts_zero.symm.trans P.pts_last
  exact zero_ne_one (congrArg Subtype.val h01)

/-- Every `UnitPartition n` has a positive number of pieces `0 < n`. -/
theorem pos (P : UnitPartition n) : 0 < n := Nat.pos_of_ne_zero P.ne_zero

/-- The `0`-th grid point of a `UnitPartition` is `0`. -/
@[simp, grind =] theorem pts_zero_eq (P : UnitPartition n) : P.pts 0 = 0 := P.pts_zero

/-- The last grid point `Fin.last n` of a `UnitPartition` is `1`. -/
@[simp, grind =] theorem pts_last_eq (P : UnitPartition n) : P.pts (Fin.last n) = 1 := P.pts_last

/-- Monotonicity of grid points on `Fin (n + 1)`. -/
theorem pts_le_pts (P : UnitPartition n) {p q : Fin (n + 1)} (hpq : p ≤ q) :
    P.pts p ≤ P.pts q := P.mono hpq

/-- Real-valued monotonicity of grid points on `Fin (n + 1)`. -/
theorem coe_pts_le_coe_pts (P : UnitPartition n) {p q : Fin (n + 1)} (hpq : p ≤ q) :
    (P.pts p : ℝ) ≤ P.pts q := P.mono hpq

/-- Left endpoint of the `i`-th piece does not exceed its right endpoint. -/
theorem pts_castSucc_le_pts_succ (P : UnitPartition n) (i : Fin n) :
    P.pts i.castSucc ≤ P.pts i.succ := P.mono (Fin.castSucc_le_succ i)

/-- Real-valued ordering `P.pts i.castSucc ≤ P.pts i.succ` on the `i`-th piece. -/
theorem coe_pts_castSucc_le_coe_pts_succ (P : UnitPartition n) (i : Fin n) :
    (P.pts i.castSucc : ℝ) ≤ P.pts i.succ := P.pts_castSucc_le_pts_succ i

/-- Every point `u ∈ unitInterval` lies in at least one closed subinterval
`[P.pts p.castSucc, P.pts p.succ]` of `P`. -/
theorem exists_mem_Icc_pts (P : UnitPartition n) (u : unitInterval) :
    ∃ p : Fin n, P.pts p.castSucc ≤ u ∧ u ≤ P.pts p.succ := by
  have haux : ∀ k : ℕ, (hk : k ≤ n) → 0 < k → u ≤ P.pts ⟨k, Nat.lt_succ_of_le hk⟩ →
      ∃ p : Fin n, p.val < k ∧ P.pts p.castSucc ≤ u ∧ u ≤ P.pts p.succ := by
    intro k; induction k with
    | zero => intro _ hk0; exact absurd hk0 (lt_irrefl 0)
    | succ m ih =>
      intro hm _ hu_le
      rcases eq_or_ne m 0 with rfl | hm0
      · refine ⟨⟨0, P.pos⟩, Nat.zero_lt_one, ?_, hu_le⟩
        change P.pts 0 ≤ u; rw [P.pts_zero_eq]; exact unitInterval.nonneg'
      · rcases le_total u (P.pts ⟨m, by omega⟩) with hum | hum
        · obtain ⟨p, hpm, hp1, hp2⟩ := ih (by omega) (Nat.pos_of_ne_zero hm0) hum
          exact ⟨p, by omega, hp1, hp2⟩
        · exact ⟨⟨m, by omega⟩, Nat.lt_succ_self m, hum, hu_le⟩
  have htop : u ≤ P.pts ⟨n, Nat.lt_succ_self n⟩ := by
    change u ≤ P.pts (Fin.last n); rw [P.pts_last_eq]; exact unitInterval.le_one'
  obtain ⟨p, _, hp1, hp2⟩ := haux n le_rfl P.pos htop
  exact ⟨p, hp1, hp2⟩

/-- Length `(P.pts i.succ : ℝ) - P.pts i.castSucc` of the `i`-th subinterval of `P`. -/
def pieceLen (P : UnitPartition n) (i : Fin n) : ℝ := (P.pts i.succ : ℝ) - P.pts i.castSucc

/-- Unapplied definitional unfolding of `UnitPartition.pieceLen`. -/
theorem pieceLen_def (P : UnitPartition n) :
    P.pieceLen = fun i ↦ (P.pts i.succ : ℝ) - P.pts i.castSucc := (rfl)

/-- Evaluation of `UnitPartition.pieceLen` on the `i`-th piece. -/
@[simp, grind =] theorem pieceLen_apply (P : UnitPartition n) (i : Fin n) :
    P.pieceLen i = (P.pts i.succ : ℝ) - P.pts i.castSucc := (rfl)

/-- Every piece length of a `UnitPartition` is nonnegative. -/
theorem pieceLen_nonneg (P : UnitPartition n) (i : Fin n) : 0 ≤ P.pieceLen i :=
  sub_nonneg.mpr (P.pts_castSucc_le_pts_succ i)

/-- Every piece length of a `UnitPartition` is at most `1`. -/
theorem pieceLen_le_one (P : UnitPartition n) (i : Fin n) : P.pieceLen i ≤ 1 := by
  rw [pieceLen_apply]
  linarith [unitInterval.nonneg (P.pts i.castSucc), unitInterval.le_one (P.pts i.succ)]

/-- Prefix telescoping identity: the sum of the first `k` piece lengths equals `P.pts k`. -/
theorem sum_pieceLen_lt (P : UnitPartition n) (k : Fin (n + 1)) :
    (∑ i : Fin n with i.val < k.val, P.pieceLen i) = (P.pts k : ℝ) := by
  induction k using Fin.induction with
  | zero => simp
  | succ j ih =>
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < j.succ.val) =
        insert j (Finset.univ.filter (fun i : Fin n ↦ i.val < j.castSucc.val)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
        Fin.val_castSucc, Fin.ext_iff]; omega
    rw [hfilt, Finset.sum_insert (by simp), ih, pieceLen_apply]; ring

/-- The piece lengths of a `UnitPartition` sum to `1`. -/
theorem sum_pieceLen (P : UnitPartition n) : ∑ i : Fin n, P.pieceLen i = 1 := by
  have h := P.sum_pieceLen_lt (Fin.last n)
  have hfilt : Finset.univ.filter (fun i : Fin n ↦ i.val < (Fin.last n).val) = Finset.univ := by
    ext i; simp
  rwa [hfilt, P.pts_last_eq, Icc.coe_one] at h

end Basic

/-! ### 2. Permuted Vertical Partitions and Reversed Partitions -/

section ReindexAndRev

variable {n : ℕ}

private lemma sum_filter_perm_lt (P : UnitPartition n) (π : Equiv.Perm (Fin n))
    (k : Fin (n + 1)) :
    (∑ i : Fin n with (π i).val < k.val, P.pieceLen i) =
      ∑ j : Fin n with j.val < k.val, P.pieceLen (π.symm j) := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Equiv.sum_comp π.symm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- The vertical `UnitPartition n` induced by permuting the piece lengths of `P` along
`π : Equiv.Perm (Fin n)`, so that its `(π i)`-th subinterval has length `P.pieceLen i`. -/
def reindex (P : UnitPartition n) (π : Equiv.Perm (Fin n)) : UnitPartition n where
  pts k := ⟨∑ i : Fin n with (π i).val < k.val, P.pieceLen i,
    Finset.sum_nonneg fun i _ ↦ P.pieceLen_nonneg i,
    (Finset.sum_le_univ_sum_of_nonneg fun i ↦ P.pieceLen_nonneg i).trans_eq P.sum_pieceLen⟩
  pts_zero := by ext; simp
  pts_last := by
    ext
    change (∑ i : Fin n with (π i).val < (Fin.last n).val, P.pieceLen i) = 1
    have hfilt : Finset.univ.filter (fun i : Fin n ↦ (π i).val < (Fin.last n).val) =
      Finset.univ := by
      ext i; simp
    rw [hfilt]
    exact P.sum_pieceLen
  mono k₁ k₂ hk := by
    change (∑ i : Fin n with (π i).val < k₁.val, P.pieceLen i) ≤
      ∑ i : Fin n with (π i).val < k₂.val, P.pieceLen i
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ P.pieceLen_nonneg i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_lt_of_le hi hk

/-- Real value of the `k`-th grid point of `P.reindex π` as a sum over `i` with `(π i).1 < k.1`. -/
theorem coe_pts_reindex (P : UnitPartition n) (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    ((P.reindex π).pts k : ℝ) = ∑ i : Fin n with (π i).val < k.val, P.pieceLen i := (rfl)

/-- Equivalent prefix-sum formula for `(P.reindex π).pts k` indexed by `j < k` via `π.symm`. -/
theorem coe_pts_reindex_symm (P : UnitPartition n) (π : Equiv.Perm (Fin n)) (k : Fin (n + 1)) :
    ((P.reindex π).pts k : ℝ) = ∑ j : Fin n with j.val < k.val, P.pieceLen (π.symm j) :=
  sum_filter_perm_lt P π k

/-- The `k`-th piece of `P.reindex π` has length `P.pieceLen (π.symm k)`. -/
theorem pieceLen_reindex (P : UnitPartition n) (π : Equiv.Perm (Fin n)) (k : Fin n) :
    (P.reindex π).pieceLen k = P.pieceLen (π.symm k) := by
  rw [pieceLen_apply, coe_pts_reindex_symm, coe_pts_reindex_symm]
  have hfilt : Finset.univ.filter (fun j : Fin n ↦ j.val < k.succ.val) =
      insert k (Finset.univ.filter (fun j : Fin n ↦ j.val < k.castSucc.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.val_succ,
      Fin.val_castSucc, Fin.ext_iff]; omega
  rw [hfilt, Finset.sum_insert (by simp)]; ring

/-- The `(π i)`-th piece of `P.reindex π` has length `P.pieceLen i`. -/
theorem pieceLen_reindex_apply (P : UnitPartition n) (π : Equiv.Perm (Fin n)) (i : Fin n) :
    (P.reindex π).pieceLen (π i) = P.pieceLen i := by
  rw [pieceLen_reindex, Equiv.symm_apply_apply]

/-- Reindexing a `UnitPartition` by the identity permutation `1` is the identity. -/
@[simp] theorem reindex_one (P : UnitPartition n) : P.reindex 1 = P := by
  ext k; rw [coe_pts_reindex]; exact P.sum_pieceLen_lt k

/-- Sequential reindexing composes via `Equiv.trans` (`(π₁.trans π₂) i = π₂ (π₁ i)`). -/
theorem reindex_reindex (P : UnitPartition n) (π₁ π₂ : Equiv.Perm (Fin n)) :
    (P.reindex π₁).reindex π₂ = P.reindex (π₁.trans π₂) := by
  ext k
  rw [coe_pts_reindex, coe_pts_reindex, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp π₁]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Equiv.trans_apply, pieceLen_reindex, Equiv.symm_apply_apply]

/-- Reindexing by `π` followed by `π.symm` recovers the original partition `P`. -/
@[simp] theorem reindex_reindex_symm (P : UnitPartition n) (π : Equiv.Perm (Fin n)) :
    (P.reindex π).reindex π.symm = P := by
  rw [reindex_reindex, Equiv.self_trans_symm]; exact P.reindex_one

/-- Reversed partition of `unitInterval` obtained by reflecting `P` under `u ↦ 1 - u`
(`unitInterval.symm`). -/
def rev (P : UnitPartition n) : UnitPartition n where
  pts k := unitInterval.symm (P.pts k.rev)
  pts_zero := by simp
  pts_last := by simp
  mono _ _ hk := unitInterval.symm_le_symm.mpr (P.mono (Fin.rev_le_rev.mpr hk))

/-- Grid points of the reversed partition `P.rev`. -/
@[simp, grind =] theorem pts_rev (P : UnitPartition n) (k : Fin (n + 1)) :
    P.rev.pts k = unitInterval.symm (P.pts k.rev) := (rfl)

/-- Reversing a `UnitPartition` reverses the order of its piece lengths. -/
theorem pieceLen_rev (P : UnitPartition n) (i : Fin n) :
    P.rev.pieceLen i = P.pieceLen i.rev := by
  rw [pieceLen_apply, pieceLen_apply, pts_rev, pts_rev, unitInterval.coe_symm_eq,
    unitInterval.coe_symm_eq, Fin.rev_succ, Fin.rev_castSucc]
  ring

/-- Partition reversal is an involution. -/
@[simp] theorem rev_rev (P : UnitPartition n) : P.rev.rev = P := by
  ext k; simp

private lemma one_sub_sum_filter_lt_rev (P : UnitPartition n) (f : Fin n → Fin n)
    (k : Fin (n + 1)) :
    1 - (∑ j : Fin n with (f j).val < (k.rev).val, P.pieceLen j) =
      ∑ j : Fin n with ((f j).rev).val < k.val, P.pieceLen j := by
  have hcompl (j : Fin n) : ((f j).rev).val < k.val ↔ ¬ (f j).val < (k.rev).val := by
    have hj := (f j).isLt
    have hk := k.isLt
    rw [Fin.val_rev, Fin.val_rev]
    omega
  rw [← P.sum_pieceLen, Finset.sum_filter, Finset.sum_filter]
  have hsplit (j : Fin n) :
      P.pieceLen j = (if (f j).val < (k.rev).val then P.pieceLen j else 0) +
        (if ((f j).rev).val < k.val then P.pieceLen j else 0) := by
    by_cases h1 : (f j).val < (k.rev).val
    · have h2 : ¬ ((f j).rev).val < k.val := (hcompl j).not.mpr (not_not.mpr h1)
      simp only [h1, h2, ↓reduceIte, add_zero]
    · have h2 : ((f j).rev).val < k.val := (hcompl j).mpr h1
      simp only [h1, h2, ↓reduceIte, zero_add]
  conv_lhs => rw [Finset.sum_congr rfl fun j _ ↦ hsplit j]
  rw [Finset.sum_add_distrib]
  ring

/-- Reversing a reindexed partition equals reindexing `P.rev` by the `Fin.revPerm`-conjugate of
`π`. -/
theorem rev_reindex (P : UnitPartition n) (π : Equiv.Perm (Fin n)) :
    (P.reindex π).rev = P.rev.reindex (Fin.revPerm.trans (π.trans Fin.revPerm)) := by
  ext k
  rw [pts_rev, unitInterval.coe_symm_eq, coe_pts_reindex, coe_pts_reindex]
  change 1 - (∑ j : Fin n with (π j).val < (k.rev).val, P.pieceLen j) =
    ∑ i : Fin n with ((π i.rev).rev).val < k.val, P.rev.pieceLen i
  rw [one_sub_sum_filter_lt_rev P π k, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.revPerm_apply, pieceLen_rev]

/-- Reindexing `P` by the order-reversing permutation `Fin.revPerm` coincides with `P.rev`. -/
theorem reindex_revPerm (P : UnitPartition n) : P.reindex Fin.revPerm = P.rev := by
  ext k
  rw [coe_pts_reindex, pts_rev, unitInterval.coe_symm_eq, ← P.sum_pieceLen_lt k.rev]
  exact (one_sub_sum_filter_lt_rev P id k).symm

end ReindexAndRev

/-! ### 3. Canonical Partitions and Interior Splitting-Point Constructors -/

section Constructors

/-- Construct an `(m + 1)`-piece `UnitPartition` from `m` nondecreasing interior splitting points
`s : Fin m → unitInterval`, automatically adjoining `0` at index `0` and `1` at `Fin.last (m + 1)`.
-/
def ofSplits {m : ℕ} (s : Fin m → unitInterval) (hs : Monotone s) : UnitPartition (m + 1) where
  pts := Fin.cons (0 : unitInterval) (Fin.snoc s (1 : unitInterval))
  pts_zero := Fin.cons_zero _ _
  pts_last := by rw [← Fin.succ_last m, Fin.cons_succ, Fin.snoc_last]
  mono i j hij := by
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero]; exact unitInterval.nonneg'
    | succ i' =>
      induction j using Fin.cases with
      | zero => exact absurd hij (not_le_of_gt (Fin.succ_pos i'))
      | succ j' =>
        rw [Fin.cons_succ, Fin.cons_succ]
        have hij' : i' ≤ j' := Fin.succ_le_succ_iff.mp hij
        induction j' using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact unitInterval.le_one'
        | cast j'' =>
          induction i' using Fin.lastCases with
          | last => exact absurd hij' (not_le_of_gt (Fin.castSucc_lt_last j''))
          | cast i'' =>
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hs (Fin.castSucc_le_castSucc_iff.mp hij')

/-- Unapplied grid-point function of `UnitPartition.ofSplits`. -/
theorem pts_ofSplits {m : ℕ} (s : Fin m → unitInterval) (hs : Monotone s) :
    (ofSplits s hs).pts = Fin.cons (0 : unitInterval) (Fin.snoc s (1 : unitInterval)) := (rfl)

/-- Interior grid-point evaluation `(ofSplits s hs).pts i.castSucc.succ = s i`. -/
@[simp, grind =] theorem pts_ofSplits_succ_castSucc {m : ℕ} (s : Fin m → unitInterval)
    (hs : Monotone s) (i : Fin m) : (ofSplits s hs).pts i.castSucc.succ = s i := by
  rw [pts_ofSplits, Fin.cons_succ, Fin.snoc_castSucc]

/-- Evaluation of `(ofSplits s hs).pts k` at any interior index `0 < k.1 ≤ m`. -/
theorem pts_ofSplits_of_pos_of_le {m : ℕ} (s : Fin m → unitInterval) (hs : Monotone s)
    {k : Fin (m + 2)} (hk₀ : 0 < k.val) (hkm : k.val ≤ m) :
    (ofSplits s hs).pts k = s ⟨k.val - 1, by omega⟩ := by
  have hk_eq : k = (⟨k.val - 1, by omega⟩ : Fin m).castSucc.succ := by ext; simp; omega
  conv_lhs => rw [hk_eq]
  exact pts_ofSplits_succ_castSucc s hs _

/-- First piece length `(s 0 : ℝ)` of `ofSplits s hs` when `m ≥ 1`. -/
theorem pieceLen_ofSplits_zero {m : ℕ} (s : Fin (m + 1) → unitInterval) (hs : Monotone s) :
    (ofSplits s hs).pieceLen 0 = (s 0 : ℝ) := by
  have h1 : (0 : Fin (m + 2)).succ = (0 : Fin (m + 1)).castSucc.succ := rfl
  rw [pieceLen_apply, h1, pts_ofSplits_succ_castSucc]; simp

/-- Last piece length `1 - (s (Fin.last m) : ℝ)` of `ofSplits s hs` when `m ≥ 1`. -/
theorem pieceLen_ofSplits_last {m : ℕ} (s : Fin (m + 1) → unitInterval) (hs : Monotone s) :
    (ofSplits s hs).pieceLen (Fin.last (m + 1)) = 1 - (s (Fin.last m) : ℝ) := by
  have hcast : (Fin.last (m + 1)).castSucc = (Fin.last m).castSucc.succ := by ext; simp
  have hsucc : (Fin.last (m + 1)).succ = Fin.last (m + 2) := by ext; simp
  rw [pieceLen_apply, hcast, hsucc, pts_ofSplits_succ_castSucc, pts_last_eq, Icc.coe_one]

/-- Interior piece length `(s i.succ : ℝ) - s i.castSucc` of `ofSplits s hs`. -/
theorem pieceLen_ofSplits_succ {m : ℕ} (s : Fin (m + 1) → unitInterval) (hs : Monotone s)
    (i : Fin m) :
    (ofSplits s hs).pieceLen i.castSucc.succ = (s i.succ : ℝ) - s i.castSucc := by
  have hcast : i.castSucc.succ.castSucc = i.castSucc.castSucc.succ := by ext; simp
  have hsucc : i.castSucc.succ.succ = i.succ.castSucc.succ := by ext; simp
  rw [pieceLen_apply, hcast, hsucc, pts_ofSplits_succ_castSucc, pts_ofSplits_succ_castSucc]

/-- Reversing `ofSplits s hs` reverses and reflects its interior splitting points. -/
theorem rev_ofSplits {m : ℕ} (s : Fin m → unitInterval) (hs : Monotone s) :
    (ofSplits s hs).rev =
      ofSplits (fun i ↦ unitInterval.symm (s i.rev))
        (fun _ _ hij ↦ unitInterval.symm_le_symm.mpr (hs (Fin.rev_le_rev.mpr hij))) := by
  refine UnitPartition.ext (funext fun k ↦ ?_)
  induction k using Fin.cases with
  | zero => simp
  | succ k' =>
    induction k' using Fin.lastCases with
    | last => rw [Fin.succ_last, pts_last_eq, pts_last_eq]
    | cast i =>
      have hrev : (i.castSucc.succ).rev = i.rev.castSucc.succ := by
        ext; simp only [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]; omega
      exact (pts_rev _ _).trans ((congrArg unitInterval.symm
        ((congrArg (ofSplits s hs).pts hrev).trans
          (pts_ofSplits_succ_castSucc s hs i.rev))).trans
        (pts_ofSplits_succ_castSucc (fun j ↦ unitInterval.symm (s j.rev)) _ i).symm)

/-- The canonical trivial `1`-piece partition `0 = u₀ < u₁ = 1` of `unitInterval`. -/
def unit : UnitPartition 1 := ofSplits (fun _ : Fin 0 ↦ 0) monotone_const

/-- The sole piece of `UnitPartition.unit` has length `1`. -/
theorem pieceLen_unit (i : Fin 1) : unit.pieceLen i = 1 := by
  rw [Subsingleton.elim i 0, pieceLen_apply]
  have h1 : (0 : Fin 1).succ = Fin.last 1 := rfl
  have h0 : (0 : Fin 1).castSucc = 0 := rfl
  rw [h1, h0, pts_last_eq, pts_zero_eq]; simp

/-- `UnitPartition.unit` is invariant under reversal. -/
@[simp] theorem rev_unit : unit.rev = unit := by
  rw [unit, rev_ofSplits]; congr 1; funext i; exact Fin.elim0 i

/-- Canonical `Inhabited` instance on `UnitPartition (n + 1)` placing interior splits at `0`. -/
instance instInhabitedSucc (n : ℕ) : Inhabited (UnitPartition (n + 1)) :=
  ⟨ofSplits (fun _ ↦ 0) monotone_const⟩

/-- Construct a `2`-piece `UnitPartition` `[0, a] ∪ [a, 1]` from a single splitting point
`a ∈ unitInterval`. -/
def two (a : unitInterval) : UnitPartition 2 := ofSplits (fun _ ↦ a) monotone_const

/-- Interior grid point `(two a).pts 1 = a` of a `2`-piece partition. -/
@[simp, grind =] theorem pts_two_one (a : unitInterval) : (two a).pts 1 = a :=
  pts_ofSplits_succ_castSucc (fun _ ↦ a) monotone_const 0

/-- First piece length `(two a).pieceLen 0 = a` of a `2`-piece partition. -/
theorem pieceLen_two_zero (a : unitInterval) : (two a).pieceLen 0 = (a : ℝ) :=
  pieceLen_ofSplits_zero (fun _ ↦ a) monotone_const

/-- Second piece length `(two a).pieceLen 1 = 1 - a` of a `2`-piece partition. -/
theorem pieceLen_two_one (a : unitInterval) : (two a).pieceLen 1 = 1 - (a : ℝ) :=
  pieceLen_ofSplits_last (fun _ ↦ a) monotone_const

/-- Reversing `two a` produces `two (1 - a)`. -/
@[simp] theorem rev_two (a : unitInterval) : (two a).rev = two (unitInterval.symm a) := by
  rw [two, rev_ofSplits]; rfl

/-- Construct a `3`-piece `UnitPartition` `[0, a] ∪ [a, b] ∪ [b, 1]` from `a ≤ b` in
`unitInterval`. -/
def three (a b : unitInterval) (hab : a ≤ b) : UnitPartition 3 :=
  ofSplits (Fin.cons a fun _ : Fin 1 ↦ b)
    (Fin.monotone_iff_le_succ.mpr fun i ↦ by rw [Subsingleton.elim i 0]; exact hab)

/-- First interior grid point `(three a b hab).pts 1 = a`. -/
@[simp, grind =] theorem pts_three_one (a b : unitInterval) (hab : a ≤ b) :
    (three a b hab).pts 1 = a :=
  pts_ofSplits_succ_castSucc _ _ 0

/-- Second interior grid point `(three a b hab).pts 2 = b`. -/
@[simp, grind =] theorem pts_three_two (a b : unitInterval) (hab : a ≤ b) :
    (three a b hab).pts 2 = b :=
  pts_ofSplits_succ_castSucc _ _ 1

/-- The canonical uniform `n`-piece partition `uₖ = k / n` for `n ≥ 1`. -/
def uniform (n : ℕ) [NeZero n] : UnitPartition n where
  pts k := ⟨(k : ℝ) / n, by positivity,
    (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))).mpr
      (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt))⟩
  pts_zero := by ext; simp
  pts_last := by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    ext; simp [hn]
  mono _ _ hk :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr hk) (Nat.cast_nonneg n)

/-- Grid-point formula `((uniform n).pts k : ℝ) = k / n`. -/
@[simp, grind =] theorem coe_pts_uniform (n : ℕ) [NeZero n] (k : Fin (n + 1)) :
    ((uniform n).pts k : ℝ) = (k : ℝ) / n := (rfl)

/-- Every piece of `UnitPartition.uniform n` has length `(n : ℝ)⁻¹`. -/
theorem pieceLen_uniform (n : ℕ) [NeZero n] (i : Fin n) :
    (uniform n).pieceLen i = (n : ℝ)⁻¹ := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [pieceLen_apply, coe_pts_uniform, coe_pts_uniform, Fin.val_succ, Fin.val_castSucc,
    Nat.cast_add, Nat.cast_one]
  field_simp [hn]; ring

end Constructors

end UnitPartition

/-! ### 4. Shuffles of the Comonotonicity Copula `M` -/

section ShuffleM

private lemma min_max_sub_zero_eq {x a b : ℝ} (hab : a ≤ b) :
    min (max (x - a) 0) (b - a) = min x b - min x a := by
  rcases le_total x a with hxa | hax
  · rw [max_eq_right (by linarith), min_eq_left (by linarith), min_eq_left (hxa.trans hab),
      min_eq_left hxa, sub_self]
  · rcases le_total x b with hxb | hbx
    · rw [max_eq_left (by linarith), min_eq_left (by linarith), min_eq_left hxb, min_eq_right hax]
    · rw [max_eq_left (by linarith), min_eq_right (by linarith), min_eq_right hbx, min_eq_right hax]

private lemma sum_sub_castSucc :
    ∀ {n : ℕ} (g : Fin (n + 1) → ℝ),
      (∑ i : Fin n, (g i.succ - g i.castSucc)) = g (Fin.last n) - g 0
  | 0, g => by simp
  | m + 1, g => by
    rw [Fin.sum_univ_castSucc]
    have hcomp : (∑ i : Fin m, (g i.castSucc.succ - g i.castSucc.castSucc)) =
        ∑ i : Fin m, ((g ∘ Fin.castSucc) i.succ - (g ∘ Fin.castSucc) i.castSucc) :=
      Finset.sum_congr rfl fun i _ ↦ by dsimp only [Function.comp_apply]; rw [← Fin.succ_castSucc]
    rw [hcomp, sum_sub_castSucc (g ∘ Fin.castSucc)]
    simp only [Function.comp_apply, Fin.castSucc_zero, Fin.succ_last]
    ring

private def pieceCoord {n : ℕ} (P : UnitPartition n) (i : Fin n) (u : unitInterval) : ℝ :=
  min (max ((u : ℝ) - P.pts i.castSucc) 0) (P.pieceLen i)

private lemma pieceCoord_eq_min_sub_min {n : ℕ} (P : UnitPartition n) (i : Fin n)
    (u : unitInterval) :
    pieceCoord P i u = min (u : ℝ) (P.pts i.succ) - min (u : ℝ) (P.pts i.castSucc) :=
  min_max_sub_zero_eq (P.coe_pts_castSucc_le_coe_pts_succ i)

private lemma pieceCoord_nonneg {n : ℕ} (P : UnitPartition n) (i : Fin n) (u : unitInterval) :
    0 ≤ pieceCoord P i u := le_min (le_max_right _ _) (P.pieceLen_nonneg i)

private lemma pieceCoord_le_pieceLen {n : ℕ} (P : UnitPartition n) (i : Fin n)
    (u : unitInterval) : pieceCoord P i u ≤ P.pieceLen i := min_le_right _ _

private lemma pieceCoord_zero {n : ℕ} (P : UnitPartition n) (i : Fin n) :
    pieceCoord P i 0 = 0 := by
  simp only [pieceCoord, Icc.coe_zero, zero_sub]
  rw [max_eq_right (neg_nonpos.mpr (unitInterval.nonneg _)), min_eq_left (P.pieceLen_nonneg i)]

private lemma pieceCoord_one {n : ℕ} (P : UnitPartition n) (i : Fin n) :
    pieceCoord P i 1 = P.pieceLen i := by
  rw [pieceCoord_eq_min_sub_min, Icc.coe_one, min_eq_right (unitInterval.le_one _),
    min_eq_right (unitInterval.le_one _), P.pieceLen_apply]

private lemma pieceCoord_mono {n : ℕ} (P : UnitPartition n) (i : Fin n) :
    Monotone (pieceCoord P i) := fun _ _ hu ↦
  min_le_min_right _ (max_le_max_right _ (sub_le_sub_right (Subtype.coe_le_coe.mpr hu) _))

private lemma sum_pieceCoord {n : ℕ} (P : UnitPartition n) (u : unitInterval) :
    (∑ i : Fin n, pieceCoord P i u) = (u : ℝ) := by
  simp_rw [pieceCoord_eq_min_sub_min]
  rw [sum_sub_castSucc (fun k ↦ min (u : ℝ) (P.pts k)), P.pts_last_eq, P.pts_zero_eq,
    Icc.coe_one, Icc.coe_zero, min_eq_left (unitInterval.le_one u),
    min_eq_right (unitInterval.nonneg u), sub_zero]

private lemma pieceCoord_pts {n : ℕ} (P : UnitPartition n) (i : Fin n) (p : Fin (n + 1)) :
    pieceCoord P i (P.pts p) = if i.val < p.val then P.pieceLen i else 0 := by
  split_ifs with hip
  · have hle : (P.pts i.succ : ℝ) ≤ P.pts p := P.mono (Nat.succ_le_of_lt hip)
    rw [pieceCoord_eq_min_sub_min, min_eq_right hle,
      min_eq_right ((P.coe_pts_castSucc_le_coe_pts_succ i).trans hle), P.pieceLen_apply]
  · simp only [pieceCoord]
    rw [max_eq_right (sub_nonpos.mpr (P.coe_pts_le_coe_pts (Nat.le_of_not_lt hip))),
      min_eq_left (P.pieceLen_nonneg i)]

private lemma pieceCoord_of_mem_Icc {n : ℕ} (P : UnitPartition n) (i p : Fin n)
    {u : unitInterval} (hu₁ : P.pts p.castSucc ≤ u) (hu₂ : u ≤ P.pts p.succ) :
    pieceCoord P i u =
      if i.val < p.val then P.pieceLen i else if i = p then (u : ℝ) - P.pts p.castSucc else 0 := by
  rcases lt_trichotomy i.val p.val with hip | hip | hpi
  · simp only [hip, ↓reduceIte]
    have hle : (P.pts i.succ : ℝ) ≤ u :=
      Subtype.coe_le_coe.mpr ((P.mono (Nat.succ_le_of_lt hip)).trans hu₁)
    rw [pieceCoord_eq_min_sub_min, min_eq_right hle,
      min_eq_right ((P.coe_pts_castSucc_le_coe_pts_succ i).trans hle), P.pieceLen_apply]
  · have hip_eq : i = p := Fin.ext hip; subst hip_eq
    simp only [lt_irrefl, ↓reduceIte, pieceCoord]
    rw [max_eq_left (sub_nonneg.mpr (Subtype.coe_le_coe.mpr hu₁)), min_eq_left]
    rw [P.pieceLen_apply]; linarith [Subtype.coe_le_coe.mpr hu₂]
  · have hne : i ≠ p := fun h ↦ hpi.ne' (congrArg Fin.val h)
    simp only [Nat.not_lt.mpr hpi.le, hne, ↓reduceIte, pieceCoord]
    have hle : (u : ℝ) ≤ P.pts i.castSucc :=
      Subtype.coe_le_coe.mpr (hu₂.trans (P.mono (Nat.succ_le_of_lt hpi)))
    rw [max_eq_right (sub_nonpos.mpr hle), min_eq_left (P.pieceLen_nonneg i)]

private lemma pieceCoord_symm {n : ℕ} (P : UnitPartition n) (j : Fin n) (u : unitInterval) :
    pieceCoord P j.rev (unitInterval.symm u) = P.rev.pieceLen j - pieceCoord P.rev j u := by
  rw [pieceCoord_eq_min_sub_min, pieceCoord_eq_min_sub_min, unitInterval.coe_symm_eq]
  have hcast : (P.pts j.rev.castSucc : ℝ) = 1 - P.rev.pts j.succ := by
    rw [P.pts_rev, unitInterval.coe_symm_eq, Fin.rev_succ]; ring
  have hsucc : (P.pts j.rev.succ : ℝ) = 1 - P.rev.pts j.castSucc := by
    rw [P.pts_rev, unitInterval.coe_symm_eq, Fin.rev_castSucc]; ring
  rw [hcast, hsucc, P.rev.pieceLen_apply]
  set a := (P.rev.pts j.castSucc : ℝ); set b := (P.rev.pts j.succ : ℝ)
  have hab : a ≤ b := P.rev.coe_pts_castSucc_le_coe_pts_succ j
  rcases le_total (u : ℝ) a with hua | hau
  · rw [min_eq_left (hua.trans hab), min_eq_left hua, min_eq_right (by linarith),
      min_eq_right (by linarith)]; ring
  · rcases le_total (u : ℝ) b with hub | hbu
    · rw [min_eq_left hub, min_eq_right hau, min_eq_left (by linarith),
        min_eq_right (by linarith)]; ring
    · rw [min_eq_right hbu, min_eq_right hau, min_eq_left (by linarith),
        min_eq_left (by linarith)]; ring

/-- Contribution of the `i`-th active square
`[P.pts i.castSucc, P.pts i.succ] ×
[(P.reindex π).pts (π i).castSucc, (P.reindex π).pts (π i).succ]`
to Nelsen's shuffle of `M`, placing mass `P.pieceLen i` along the main diagonal when `ω i = 1` and
along the opposite diagonal when `ω i = -1`. -/
def shuffleBlock {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n)) (ω : Fin n → ℤˣ)
    (i : Fin n) (u v : unitInterval) : ℝ :=
  let ξ := min (max ((u : ℝ) - P.pts i.castSucc) 0) (P.pieceLen i)
  let η := min (max ((v : ℝ) - (P.reindex π).pts (π i).castSucc) 0) (P.pieceLen i)
  if ω i = 1 then min ξ η else max (ξ + η - P.pieceLen i) 0

/-- Definitional unfolding of `ProbabilityTheory.shuffleBlock`. -/
theorem shuffleBlock_def {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n))
    (ω : Fin n → ℤˣ) (i : Fin n) (u v : unitInterval) :
    shuffleBlock P π ω i u v =
      let ξ := min (max ((u : ℝ) - P.pts i.castSucc) 0) (P.pieceLen i)
      let η := min (max ((v : ℝ) - (P.reindex π).pts (π i).castSucc) 0) (P.pieceLen i)
      if ω i = 1 then min ξ η else max (ξ + η - P.pieceLen i) 0 := (rfl)

/-- Positive-orientation branch (`ω i = 1`) of `shuffleBlock`. -/
theorem shuffleBlock_of_eq_one {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n))
    {ω : Fin n → ℤˣ} {i : Fin n} (hω : ω i = 1) (u v : unitInterval) :
    shuffleBlock P π ω i u v =
      min (min (max ((u : ℝ) - P.pts i.castSucc) 0) (P.pieceLen i))
        (min (max ((v : ℝ) - (P.reindex π).pts (π i).castSucc) 0) (P.pieceLen i)) := by
  simp [shuffleBlock_def, hω]

/-- Negative-orientation branch (`ω i = -1`) of `shuffleBlock`. -/
theorem shuffleBlock_of_eq_neg_one {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n))
    {ω : Fin n → ℤˣ} {i : Fin n} (hω : ω i = -1) (u v : unitInterval) :
    shuffleBlock P π ω i u v =
      max (min (max ((u : ℝ) - P.pts i.castSucc) 0) (P.pieceLen i) +
        min (max ((v : ℝ) - (P.reindex π).pts (π i).castSucc) 0) (P.pieceLen i) - P.pieceLen i)
        0 := by
  have hne : ω i ≠ 1 := by rw [hω]; decide
  simp [shuffleBlock_def, hne]

private def blockKernel (s : ℤˣ) (L ξ η : ℝ) : ℝ :=
  if s = 1 then min ξ η else max (ξ + η - L) 0

private lemma blockKernel_zero_left {s : ℤˣ} {L η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ L) :
    blockKernel s L 0 η = 0 := by
  dsimp only [blockKernel]; split_ifs; exacts [min_eq_left h₀, max_eq_right (by linarith)]

private lemma blockKernel_zero_right {s : ℤˣ} {L ξ : ℝ} (h₀ : 0 ≤ ξ) (h₁ : ξ ≤ L) :
    blockKernel s L ξ 0 = 0 := by
  dsimp only [blockKernel]; split_ifs; exacts [min_eq_right h₀, max_eq_right (by linarith)]

private lemma blockKernel_len_left {s : ℤˣ} {L η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ L) :
    blockKernel s L L η = η := by
  dsimp only [blockKernel]; split_ifs
  · exact min_eq_right h₁
  · rw [add_comm L, add_sub_cancel_right, max_eq_left h₀]

private lemma blockKernel_len_right {s : ℤˣ} {L ξ : ℝ} (h₀ : 0 ≤ ξ) (h₁ : ξ ≤ L) :
    blockKernel s L ξ L = ξ := by
  dsimp only [blockKernel]; split_ifs
  · exact min_eq_left h₁
  · rw [add_sub_cancel_right, max_eq_left h₀]

private lemma shuffleBlock_eq_pieceCoord {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n))
    (ω : Fin n → ℤˣ) (i : Fin n) (u v : unitInterval) :
    shuffleBlock P π ω i u v =
      if ω i = 1 then min (pieceCoord P i u) (pieceCoord (P.reindex π) (π i) v)
      else max (pieceCoord P i u + pieceCoord (P.reindex π) (π i) v - P.pieceLen i) 0 := by
  rw [shuffleBlock_def]; dsimp only [pieceCoord]; rw [P.pieceLen_reindex_apply π i]

private lemma shuffleBlock_eq_blockKernel {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n))
    (ω : Fin n → ℤˣ) (i : Fin n) (u v : unitInterval) :
    shuffleBlock P π ω i u v =
      blockKernel (ω i) (P.pieceLen i) (pieceCoord P i u) (pieceCoord (P.reindex π) (π i) v) :=
  shuffleBlock_eq_pieceCoord P π ω i u v

private lemma shuffleBlock_rectVol_nonneg {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n))
    (ω : Fin n → ℤˣ) (i : Fin n) {u₁ u₂ v₁ v₂ : unitInterval} (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) :
    0 ≤ shuffleBlock P π ω i u₂ v₂ - shuffleBlock P π ω i u₂ v₁ -
      shuffleBlock P π ω i u₁ v₂ + shuffleBlock P π ω i u₁ v₁ := by
  simp only [shuffleBlock_eq_pieceCoord]
  set x₁ := pieceCoord P i u₁; set x₂ := pieceCoord P i u₂
  set y₁ := pieceCoord (P.reindex π) (π i) v₁; set y₂ := pieceCoord (P.reindex π) (π i) v₂
  set L := P.pieceLen i
  have hx : x₁ ≤ x₂ := pieceCoord_mono P i hu
  have hy : y₁ ≤ y₂ := pieceCoord_mono (P.reindex π) (π i) hv
  split_ifs
  · rcases le_total x₁ y₁ with h11 | h11 <;> rcases le_total x₁ y₂ with h12 | h12 <;>
      rcases le_total x₂ y₁ with h21 | h21 <;> rcases le_total x₂ y₂ with h22 | h22 <;>
      simp only [min_eq_left, min_eq_right, *] <;> linarith
  · rcases le_total (x₁ + y₁ - L) 0 with h11 | h11 <;>
      rcases le_total (x₁ + y₂ - L) 0 with h12 | h12 <;>
      rcases le_total (x₂ + y₁ - L) 0 with h21 | h21 <;>
      rcases le_total (x₂ + y₂ - L) 0 with h22 | h22 <;>
      simp only [max_eq_left, max_eq_right, *] <;> linarith

/-- Summing `shuffleBlock P π ω i` over `i : Fin n` produces a bivariate copula (`IsCopula`). -/
theorem isCopula_sum_shuffleBlock {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n))
    (ω : Fin n → ℤˣ) :
    IsCopula (fun u v ↦ ∑ i : Fin n, shuffleBlock P π ω i u v) := by
  rw [isCopula_iff]
  refine ⟨fun u ↦ Finset.sum_eq_zero fun i _ ↦ ?_, fun v ↦ Finset.sum_eq_zero fun i _ ↦ ?_,
    fun u ↦ ?_, fun v ↦ ?_, fun u₁ u₂ v₁ v₂ hu hv ↦ ?_⟩
  · rw [shuffleBlock_eq_blockKernel, pieceCoord_zero]
    exact blockKernel_zero_right (pieceCoord_nonneg P i u) (pieceCoord_le_pieceLen P i u)
  · rw [shuffleBlock_eq_blockKernel, pieceCoord_zero]
    exact blockKernel_zero_left (pieceCoord_nonneg _ _ v)
      ((pieceCoord_le_pieceLen _ _ v).trans_eq (P.pieceLen_reindex_apply π i))
  · have hterm (i : Fin n) : shuffleBlock P π ω i u 1 = pieceCoord P i u := by
      rw [shuffleBlock_eq_blockKernel, pieceCoord_one, P.pieceLen_reindex_apply]
      exact blockKernel_len_right (pieceCoord_nonneg P i u) (pieceCoord_le_pieceLen P i u)
    simp_rw [hterm]; exact sum_pieceCoord P u
  · have hterm (i : Fin n) : shuffleBlock P π ω i 1 v = pieceCoord (P.reindex π) (π i) v := by
      rw [shuffleBlock_eq_blockKernel, pieceCoord_one]
      exact blockKernel_len_left (pieceCoord_nonneg _ _ v)
        ((pieceCoord_le_pieceLen _ _ v).trans_eq (P.pieceLen_reindex_apply π i))
    simp_rw [hterm]
    rw [Equiv.sum_comp π (fun j ↦ pieceCoord (P.reindex π) j v)]
    exact sum_pieceCoord (P.reindex π) v
  · rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_nonneg fun i _ ↦ shuffleBlock_rectVol_nonneg P π ω i hu hv

namespace Copula

/-- Nelsen's **shuffle of `M`** `M(n, P, π, ω)` associated with a finite partition
`P : UnitPartition n`, a strip permutation `π : Equiv.Perm (Fin n)`, and diagonal orientation signs
`ω : Fin n → ℤˣ`. -/
def shuffleM {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n)) (ω : Fin n → ℤˣ) : Copula :=
  ofIsCopula (fun u v ↦ ∑ i : Fin n, shuffleBlock P π ω i u v) (isCopula_sum_shuffleBlock P π ω)

/-- Pointwise evaluation of `Copula.shuffleM` as the sum of its `n` block contributions. -/
@[simp, grind =]
theorem shuffleM_apply {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n)) (ω : Fin n → ℤˣ)
    (u v : unitInterval) :
    shuffleM P π ω u v = ∑ i : Fin n, shuffleBlock P π ω i u v :=
  ofIsCopula_apply _ _ u v

/-- **Grid-vertex formula** for `Copula.shuffleM`: at `(P.pts p, (P.reindex π).pts q)`, the shuffle
copula sums the lengths of pieces `i < p` mapped below `q` (`π i < q`), independently of `ω`. -/
theorem shuffleM_pts_reindex_pts {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n))
    (ω : Fin n → ℤˣ) (p q : Fin (n + 1)) :
    shuffleM P π ω (P.pts p) ((P.reindex π).pts q) =
      ∑ i : Fin n with i.val < p.val ∧ (π i).val < q.val, P.pieceLen i := by
  rw [shuffleM_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shuffleBlock_eq_blockKernel, pieceCoord_pts, pieceCoord_pts, P.pieceLen_reindex_apply]
  by_cases hip : i.val < p.val <;> by_cases hpiq : (π i).val < q.val <;>
    simp only [hip, hpiq, and_self, and_false, false_and, ↓reduceIte]
  · exact blockKernel_len_left (P.pieceLen_nonneg i) le_rfl
  · exact blockKernel_zero_right (P.pieceLen_nonneg i) le_rfl
  · exact blockKernel_zero_left (P.pieceLen_nonneg i) le_rfl
  · exact blockKernel_zero_left le_rfl (P.pieceLen_nonneg i)

/-- **Cellwise evaluation theorem** for `Copula.shuffleM`: explicit closed form on every grid
rectangle
`[P.pts p.castSucc, P.pts p.succ] × [(P.reindex π).pts q.castSucc, (P.reindex π).pts q.succ]`. -/
theorem shuffleM_of_mem_cell {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n))
    (ω : Fin n → ℤˣ) {p q : Fin n} {u v : unitInterval}
    (hu₁ : P.pts p.castSucc ≤ u) (hu₂ : u ≤ P.pts p.succ)
    (hv₁ : (P.reindex π).pts q.castSucc ≤ v) (hv₂ : v ≤ (P.reindex π).pts q.succ) :
    shuffleM P π ω u v =
      (∑ i : Fin n with i.val < p.val ∧ (π i).val < q.val, P.pieceLen i) +
      (if (π p).val < q.val then (u : ℝ) - P.pts p.castSucc else 0) +
      (if (π.symm q).val < p.val then (v : ℝ) - (P.reindex π).pts q.castSucc else 0) +
      (if π p = q then
        (if ω p = 1 then
          min ((u : ℝ) - P.pts p.castSucc) ((v : ℝ) - (P.reindex π).pts q.castSucc)
        else
          max (((u : ℝ) - P.pts p.castSucc) + ((v : ℝ) - (P.reindex π).pts q.castSucc) -
            P.pieceLen p) 0)
      else 0) := by
  set du := (u : ℝ) - P.pts p.castSucc; set dv := (v : ℝ) - (P.reindex π).pts q.castSucc
  have hdu₀ : 0 ≤ du := sub_nonneg.mpr hu₁
  have hdu₁ : du ≤ P.pieceLen p := by rw [P.pieceLen_apply]; linarith [Subtype.coe_le_coe.mpr hu₂]
  set diagTerm := if ω p = 1 then min du dv else max (du + dv - P.pieceLen p) 0
  have hpt (i : Fin n) :
      shuffleBlock P π ω i u v =
        (if i.val < p.val ∧ (π i).val < q.val then P.pieceLen i else 0) +
        (if i = p then (if (π p).val < q.val then du else 0) else 0) +
        (if i = π.symm q then (if (π.symm q).val < p.val then dv else 0) else 0) +
        (if i = p then (if π p = q then diagTerm else 0) else 0) := by
    rw [shuffleBlock_eq_blockKernel, pieceCoord_of_mem_Icc P i p hu₁ hu₂]
    rcases lt_trichotomy i.val p.val with hip | hip | hpi
    · have hip_ne : i ≠ p := fun h ↦ hip.ne (congrArg Fin.val h)
      simp only [hip, hip_ne, true_and, ↓reduceIte, add_zero]
      rw [blockKernel_len_left (pieceCoord_nonneg _ _ v)
          ((pieceCoord_le_pieceLen _ _ v).trans_eq (P.pieceLen_reindex_apply π i)),
        pieceCoord_of_mem_Icc (P.reindex π) (π i) q hv₁ hv₂, P.pieceLen_reindex_apply]
      by_cases hpiq : (π i).val < q.val
      · have hne_symm : i ≠ π.symm q := fun h ↦
          hpiq.ne (congrArg Fin.val ((Equiv.eq_symm_apply π).mp h))
        simp only [hpiq, hne_symm, ↓reduceIte, add_zero]
      · simp only [hpiq, ↓reduceIte, zero_add]
        by_cases heq : π i = q
        · have hisymm : i = π.symm q := (Equiv.eq_symm_apply π).mpr heq
          simp only [heq, iff_true_intro hisymm, hisymm ▸ hip, ↓reduceIte]; rfl
        · have hne_symm : i ≠ π.symm q := fun h ↦ heq ((Equiv.eq_symm_apply π).mp h)
          simp only [heq, hne_symm, ↓reduceIte]
    · have hip_eq : i = p := Fin.ext hip; subst hip_eq
      rw [pieceCoord_of_mem_Icc (P.reindex π) (π i) q hv₁ hv₂, P.pieceLen_reindex_apply]
      rcases lt_trichotomy (π i).val q.val with hpiq | hpiq | hqpi
      · have hpiq_ne : π i ≠ q := fun h ↦ hpiq.ne (congrArg Fin.val h)
        have hsymm_ne : i ≠ π.symm q := fun h ↦ hpiq_ne ((Equiv.eq_symm_apply π).mp h)
        simp only [lt_irrefl, hpiq, hpiq_ne, hsymm_ne, false_and, ↓reduceIte, zero_add, add_zero]
        exact blockKernel_len_right hdu₀ hdu₁
      · have hpiq_eq : π i = q := Fin.ext hpiq
        have hisymm : i = π.symm q := (Equiv.eq_symm_apply π).mpr hpiq_eq
        have hnot_symm : ¬ (π.symm q).val < i.val := by rw [← hisymm]; exact lt_irrefl _
        simp only [lt_irrefl, hpiq_eq, iff_true_intro hisymm, hnot_symm, false_and, ↓reduceIte,
          zero_add, diagTerm]; rfl
      · have hpiq_ne : π i ≠ q := fun h ↦ hqpi.ne' (congrArg Fin.val h)
        have hsymm_ne : i ≠ π.symm q := fun h ↦ hpiq_ne ((Equiv.eq_symm_apply π).mp h)
        simp only [lt_irrefl, Nat.not_lt.mpr hqpi.le, hpiq_ne, hsymm_ne, false_and, ↓reduceIte,
          add_zero]
        exact blockKernel_zero_right hdu₀ hdu₁
    · have hip_ne : i ≠ p := fun h ↦ hpi.ne' (congrArg Fin.val h)
      have hn_ip : ¬ i.val < p.val := Nat.not_lt.mpr hpi.le
      simp only [hn_ip, hip_ne, false_and, ↓reduceIte, zero_add, add_zero]
      rw [blockKernel_zero_left (pieceCoord_nonneg _ _ v)
        ((pieceCoord_le_pieceLen _ _ v).trans_eq (P.pieceLen_reindex_apply π i))]
      split_ifs with h1 h2
      · subst h1; exact absurd h2 hn_ip
      · rfl
      · rfl
  rw [shuffleM_apply, Finset.sum_congr rfl fun i _ ↦ hpt i]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_filter]

/-- The planar `C`-volume of `Copula.shuffleM P π ω` on the `(p, q)` grid rectangle equals
`P.pieceLen p` if `π p = q` and `0` otherwise. -/
theorem rectVol_shuffleM_cell {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n))
    (ω : Fin n → ℤˣ) (p q : Fin n) :
    (shuffleM P π ω).rectVol (P.pts p.castSucc) (P.pts p.succ)
      ((P.reindex π).pts q.castSucc) ((P.reindex π).pts q.succ) =
        if π p = q then P.pieceLen p else 0 := by
  rw [rectVol_def, shuffleM_pts_reindex_pts, shuffleM_pts_reindex_pts,
    shuffleM_pts_reindex_pts, shuffleM_pts_reindex_pts]
  simp only [Finset.sum_filter]
  have hand (A B : Prop) [Decidable A] [Decidable B] (x : ℝ) :
      (if A ∧ B then x else 0) = x * (if A then 1 else 0) * (if B then 1 else 0) := by
    by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]
  have hstep (a b : Fin n) :
      (if a.val < b.val + 1 then (1 : ℝ) else 0) - (if a.val < b.val then 1 else 0) =
        if a = b then 1 else 0 := by
    by_cases hab : a = b
    · subst hab; simp
    · have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
      have hiff : (a.val < b.val + 1) ↔ (a.val < b.val) := by omega
      simp [hab, hiff]
  have hterm (i : Fin n) :
      (if i.val < p.succ.val ∧ (π i).val < q.succ.val then P.pieceLen i else 0) -
        (if i.val < p.succ.val ∧ (π i).val < q.castSucc.val then P.pieceLen i else 0) -
        (if i.val < p.castSucc.val ∧ (π i).val < q.succ.val then P.pieceLen i else 0) +
        (if i.val < p.castSucc.val ∧ (π i).val < q.castSucc.val then P.pieceLen i else 0) =
      if i = p then (if π p = q then P.pieceLen p else 0) else 0 := by
    refine Eq.trans (b := P.pieceLen i *
      ((if i.val < p.val + 1 then 1 else 0) - (if i.val < p.val then 1 else 0)) *
      ((if (π i).val < q.val + 1 then 1 else 0) - (if (π i).val < q.val then 1 else 0)))
      (by simp only [hand, Fin.val_succ, Fin.val_castSucc]; ring) ?_
    rw [hstep i p, hstep (π i) q]
    by_cases hip : i = p
    · subst hip; by_cases hq : π i = q <;> simp [hq]
    · simp [hip]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Transpose formula** for shuffles of `M`: transposing `shuffleM P π ω` exchanges `P` with
`P.reindex π`, inverts `π`, and precomposes `ω` with `π.symm`. -/
theorem swap_shuffleM {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n))
    (ω : Fin n → ℤˣ) :
    (shuffleM P π ω).swap = shuffleM (P.reindex π) π.symm (ω ∘ π.symm) := by
  ext u v; rw [swap_apply, shuffleM_apply, shuffleM_apply]
  conv_rhs => rw [← Equiv.sum_comp π]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shuffleBlock_eq_pieceCoord, shuffleBlock_eq_pieceCoord]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [P.reindex_reindex_symm, P.pieceLen_reindex_apply]
  split_ifs
  · exact min_comm _ _
  · rw [add_comm (pieceCoord P i v)]

/-- **Survival formula** for shuffles of `M`: taking the survival copula reverses `P`, conjugates
`π` by `Fin.revPerm`, and reverses `ω`. -/
theorem survival_shuffleM {n : ℕ} (P : UnitPartition n) (π : Equiv.Perm (Fin n))
    (ω : Fin n → ℤˣ) :
    (shuffleM P π ω).survival =
      shuffleM P.rev (Fin.revPerm.trans (π.trans Fin.revPerm)) (ω ∘ Fin.rev) := by
  set π' : Equiv.Perm (Fin n) := Fin.revPerm.trans (π.trans Fin.revPerm)
  ext u v; rw [survival_apply, shuffleM_apply, shuffleM_apply]
  conv_lhs => rw [← Equiv.sum_comp Fin.revPerm]
  have hu : (u : ℝ) = ∑ j : Fin n, pieceCoord P.rev j u := (sum_pieceCoord P.rev u).symm
  have hv : (v : ℝ) = ∑ j : Fin n, pieceCoord (P.rev.reindex π') (π' j) v := by
    rw [← sum_pieceCoord (P.rev.reindex π') v, ← Equiv.sum_comp π']
  rw [hu, hv, ← P.rev.sum_pieceLen, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Fin.revPerm_apply, shuffleBlock_eq_pieceCoord, shuffleBlock_eq_pieceCoord]
  have hπj : π j.rev = (π' j).rev := by simp [π']
  have hη : pieceCoord (P.reindex π) (π j.rev) (unitInterval.symm v) =
      P.rev.pieceLen j - pieceCoord (P.rev.reindex π') (π' j) v := by
    rw [hπj, pieceCoord_symm (P.reindex π) (π' j) v, P.rev_reindex π,
      P.rev.pieceLen_reindex_apply π' j]
  rw [pieceCoord_symm P j u, hη, ← P.pieceLen_rev j]
  set x := pieceCoord P.rev j u; set y := pieceCoord (P.rev.reindex π') (π' j) v
  set L := P.rev.pieceLen j
  simp only [Function.comp_apply]; split_ifs
  · rcases le_total x y with hxy | hyx
    · rw [min_eq_right (by linarith), min_eq_left hxy]; ring
    · rw [min_eq_left (by linarith), min_eq_right hyx]; ring
  · rcases le_total (x + y - L) 0 with hxy | hxy
    · rw [max_eq_left (by linarith), max_eq_right hxy]; ring
    · rw [max_eq_right (by linarith), max_eq_left hxy]; ring

/-- Slicing `M` along any partition `P : UnitPartition n` with identity permutation `1` and all
positive orientations `fun _ ↦ 1` recovers `Copula.frechetUpper`. -/
theorem shuffleM_one_one {n : ℕ} (P : UnitPartition n) :
    shuffleM P 1 (fun _ ↦ 1) = frechetUpper := by
  ext u v; rw [shuffleM_apply, frechetUpper_apply]
  have hterm (i : Fin n) : shuffleBlock P 1 (fun _ ↦ 1) i u v =
      min (pieceCoord P i u) (pieceCoord P i v) := by
    rw [shuffleBlock_eq_pieceCoord, P.reindex_one]; simp
  simp_rw [hterm]
  rcases le_total u v with huv | hvu
  · simp_rw [min_eq_left (pieceCoord_mono P _ huv)]
    rw [sum_pieceCoord, min_eq_left (Subtype.coe_le_coe.mpr huv)]
  · simp_rw [min_eq_right (pieceCoord_mono P _ hvu)]
    rw [sum_pieceCoord, min_eq_right (Subtype.coe_le_coe.mpr hvu)]

/-- Slicing `M` along any partition `P : UnitPartition n` with order-reversing permutation
`Fin.revPerm` and all negative orientations `fun _ ↦ -1` recovers `Copula.frechetLower`. -/
theorem shuffleM_revPerm_neg_one {n : ℕ} (P : UnitPartition n) :
    shuffleM P Fin.revPerm (fun _ ↦ -1) = frechetLower := by
  ext u v; rw [shuffleM_apply, frechetLower_apply]
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hterm (i : Fin n) : shuffleBlock P Fin.revPerm (fun _ ↦ -1) i u v =
      max (pieceCoord P i u - pieceCoord P i (unitInterval.symm v)) 0 := by
    rw [shuffleBlock_eq_pieceCoord, P.reindex_revPerm, Fin.revPerm_apply]
    simp only [hne, ↓reduceIte]
    have hsymm := pieceCoord_symm P i.rev v
    rw [Fin.rev_rev, P.pieceLen_rev, Fin.rev_rev] at hsymm
    congr 1; linarith
  simp_rw [hterm]
  rcases le_total ((u : ℝ) + v - 1) 0 with huv | huv
  · have huv' : u ≤ unitInterval.symm v := by
      rw [← Subtype.coe_le_coe, unitInterval.coe_symm_eq]; linarith
    simp_rw [max_eq_right (sub_nonpos.mpr (pieceCoord_mono P _ huv'))]
    rw [Finset.sum_const_zero, max_eq_right huv]
  · have huv' : unitInterval.symm v ≤ u := by
      rw [← Subtype.coe_le_coe, unitInterval.coe_symm_eq]; linarith
    simp_rw [max_eq_left (sub_nonneg.mpr (pieceCoord_mono P _ huv'))]
    rw [Finset.sum_sub_distrib, sum_pieceCoord, sum_pieceCoord, unitInterval.coe_symm_eq,
      max_eq_left huv]; ring

/-- The `1`-piece shuffle of `M` with positive orientation `+1` is `Copula.frechetUpper`. -/
@[simp] theorem shuffleM_unit_one :
    shuffleM UnitPartition.unit 1 (fun _ ↦ 1) = frechetUpper :=
  shuffleM_one_one UnitPartition.unit

/-- The `1`-piece shuffle of `M` with negative orientation `-1` is `Copula.frechetLower`. -/
@[simp] theorem shuffleM_unit_neg_one :
    shuffleM UnitPartition.unit 1 (fun _ ↦ -1) = frechetLower := by
  rw [Subsingleton.elim (1 : Equiv.Perm (Fin 1)) Fin.revPerm]
  exact shuffleM_revPerm_neg_one UnitPartition.unit

end Copula

end ShuffleM

end ProbabilityTheory
