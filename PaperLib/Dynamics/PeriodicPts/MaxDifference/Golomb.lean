module

public import PaperLib.Dynamics.PeriodicPts.MaxDifference.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Golomb $(3k - 1)$-Periodicity, Low-Order Classifications, and Open Conjectures

This module builds on `PaperLib.Dynamics.PeriodicPts.MaxDifference.Basic` to establish Golomb's
universal $(3k - 1)$-periodicity on monotone non-negative initial cones, exact minimal period sets
for orders $k = 2$ and $k = 3$, the canonical Linero-Bas and Nieves-Roldán period-set conjecture,
and logarithmic conjugacy resolving the $A = 1$ case of the multiplicative Grove--Ladas conjecture.

## Main definitions

- `PaperLib.Dynamics.GolombMaxPeriodConjecture`: the Linero-Bas and Nieves-Roldán period-set
  conjecture for the $k$-th order max-type difference equation.
- `PaperLib.Dynamics.IsGroveLadasSol`, `PaperLib.Dynamics.GroveLadasConjecture`: positive
  solutions of the multiplicative Grove--Ladas recurrence and its non-convergence conjecture.

## Main results

- `PaperLib.Dynamics.IsMaxDiffSol.periodic_three_mul_sub_one_of_antitone_nonneg`,
  `PaperLib.Dynamics.IsMaxDiffSol.seqPeriod_eq_three_mul_sub_one_of_antitone_pos`,
  `PaperLib.Dynamics.IsMaxDiffSol.periodic_three_mul_sub_one_of_monotone_nonneg`,
  `PaperLib.Dynamics.three_mul_sub_one_mem_maxDiffPeriods`: Golomb's $(3k - 1)$-periodicity theorem
  on monotone non-negative initial cones and realization $3k - 1 \in \mathrm{Per}(F_k)$ ($k \ge 2$).
- `PaperLib.Dynamics.iterate_five_maxDiffStepEquiv_two`,
  `PaperLib.Dynamics.isMaxDiffSol_two_periodic_five`, `PaperLib.Dynamics.maxDiffPeriods_two`,
  `PaperLib.Dynamics.isMaxDiffSol_three_periodic_eight`,
  `PaperLib.Dynamics.iterate_eight_maxDiffStepEquiv_three`,
  `PaperLib.Dynamics.four_notMem_maxDiffPeriods_three`, `PaperLib.Dynamics.maxDiffPeriods_three`:
  global periodicity ($5$ and $8$) and exact minimal period classifications
  $\mathrm{Per}(F_2) = \{1, 5\}$ and $\mathrm{Per}(F_3) = \{1, 2, 8\}$.
- `PaperLib.Dynamics.golombMaxPeriodConjecture_two`,
  `PaperLib.Dynamics.golombMaxPeriodConjecture_three`: unconditional verifications of the period-set
  conjecture at $k = 2, 3$.
- `PaperLib.Dynamics.isGroveLadasSol_one_iff_isMaxDiffSol_three_log`,
  `PaperLib.Dynamics.not_exists_tendsto_of_isGroveLadasSol_one`: logarithmic conjugacy for the
  multiplicative Grove--Ladas recurrence and non-convergence of every non-constant solution at
  $A = 1$.

## Source correspondence

- Section:
  `PaperLib.Dynamics.IsMaxDiffSol.periodic_three_mul_sub_one_of_antitone_nonneg`,
  `PaperLib.Dynamics.iterate_five_maxDiffStepEquiv_two`, `PaperLib.Dynamics.maxDiffPeriods_two`,
  `PaperLib.Dynamics.isMaxDiffSol_three_periodic_eight`, `PaperLib.Dynamics.maxDiffPeriods_three`,
  `PaperLib.Dynamics.GolombMaxPeriodConjecture`, `PaperLib.Dynamics.GroveLadasConjecture`
- Theorem:
  `PaperLib.Dynamics.IsMaxDiffSol.periodic_three_mul_sub_one_of_antitone_nonneg`,
  `PaperLib.Dynamics.IsMaxDiffSol.seqPeriod_eq_three_mul_sub_one_of_antitone_pos`,
  `PaperLib.Dynamics.IsMaxDiffSol.periodic_three_mul_sub_one_of_monotone_nonneg`,
  `PaperLib.Dynamics.three_mul_sub_one_mem_maxDiffPeriods`
- Theorem:
  `PaperLib.Dynamics.iterate_five_maxDiffStepEquiv_two`,
  `PaperLib.Dynamics.isMaxDiffSol_two_periodic_five`, `PaperLib.Dynamics.maxDiffPeriods_two`
- Theorem:
  `PaperLib.Dynamics.isMaxDiffSol_three_periodic_eight`,
  `PaperLib.Dynamics.iterate_eight_maxDiffStepEquiv_three`,
  `PaperLib.Dynamics.four_notMem_maxDiffPeriods_three`, `PaperLib.Dynamics.maxDiffPeriods_three`
- Definition:
  `PaperLib.Dynamics.GolombMaxPeriodConjecture`, `PaperLib.Dynamics.golombMaxPeriodConjecture_def`
- Corollary:
  `PaperLib.Dynamics.golombMaxPeriodConjecture_two`,
  `PaperLib.Dynamics.golombMaxPeriodConjecture_three`
- Definition: `PaperLib.Dynamics.IsGroveLadasSol`,
  `PaperLib.Dynamics.isGroveLadasSol_iff`, `PaperLib.Dynamics.GroveLadasConjecture`,
  `PaperLib.Dynamics.groveLadasConjecture_def`
- Theorem:
  `PaperLib.Dynamics.isGroveLadasSol_one_iff_isMaxDiffSol_three_log`,
  `PaperLib.Dynamics.not_exists_tendsto_of_isGroveLadasSol_one`

## References

- S. Elaydi, *An Introduction to Difference Equations*, 3rd ed., Springer, 2005,
  `doi:10.1007/0-387-27602-5`.
- E. A. Grove and G. Ladas, *Periodicities in Nonlinear Difference Equations*,
  Chapman & Hall/CRC, 2005, `doi:10.1201/9781420037722`.
- G. Papaschinopoulos and V. Hatzifilippidis, *On a max difference equation*,
  J. Math. Anal. Appl. 258 (2001), 258--268, `doi:10.1006/jmaa.2000.7377`.
- A. Linero-Bas and D. Nieves-Roldán, *Periods of a max-type equation*,
  J. Difference Equ. Appl. 28 (2022), 26--56, `doi:10.1080/10236198.2021.2000971`.
-/

public section

namespace PaperLib.Dynamics

section Golomb

private lemma golomb_antitone_blocks {k : ℕ} (hk : 2 ≤ k) {x : ℕ → ℝ} (hx : IsMaxDiffSol k x)
    (hant : ∀ i j, i ≤ j → j < k → x j ≤ x i) (hnonneg : 0 ≤ x (k - 1)) :
    (∀ i : ℕ, i ≤ k - 2 → x (k + i) = x (i + 1) - x i ∧ x (k + i) ≤ 0) ∧
      x (2 * k - 1) = -x (k - 1) ∧
      (∀ i : ℕ, i ≤ k - 2 → x (2 * k + i) = x 0 - x (i + 1) ∧ 0 ≤ x (2 * k + i)) := by
  have hb1 : ∀ i : ℕ, i ≤ k - 2 → x (k + i) = x (i + 1) - x i ∧ x (k + i) ≤ 0 := fun i hi ↦ by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hwin : seqWindowMax k x i = x (i + 1) := le_antisymm
        (seqWindowMax_le_iff.mpr ⟨le_trans hnonneg (hant (i + 1) (k - 1) (by omega) (by omega)),
          fun j hj0 hjk ↦ by
            by_cases hlt : i + j < k
            · exact hant (i + 1) (i + j) (by omega) hlt
            · have hle0 := (ih (i + j - k) (by omega) (by omega)).2
              rw [show k + (i + j - k) = i + j by omega] at hle0
              exact le_trans hle0 (le_trans hnonneg (hant (i + 1) (k - 1) (by omega) (by omega)))⟩)
        (le_seqWindowMax Nat.zero_lt_one (by omega))
      have hstep := hx i; rw [show i + k = k + i by omega, hwin] at hstep
      exact ⟨hstep, by linarith [hant i (i + 1) (by omega) (by omega)]⟩
  have htrans : x (2 * k - 1) = -x (k - 1) := by
    have hw : seqWindowMax k x (k - 1) = 0 := le_antisymm (seqWindowMax_le_iff.mpr ⟨le_rfl,
      fun j hj0 hjk ↦ by rw [show k - 1 + j = k + (j - 1) by omega]
                         exact (hb1 (j - 1) (by omega)).2⟩) (seqWindowMax_nonneg _ _ _)
    have hstep := hx (k - 1); rw [show k - 1 + k = 2 * k - 1 by omega, hw] at hstep; linarith
  have hb2 : ∀ i : ℕ, i ≤ k - 2 → x (2 * k + i) = x 0 - x (i + 1) ∧ 0 ≤ x (2 * k + i) :=
    fun i hi ↦ by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · have hw : seqWindowMax k x k = 0 := le_antisymm (seqWindowMax_le_iff.mpr ⟨le_rfl,
          fun j _ hjk ↦ by
            by_cases hle : j ≤ k - 2
            · exact (hb1 j hle).2
            · rw [show k + j = 2 * k - 1 by omega, htrans]; linarith⟩) (seqWindowMax_nonneg _ _ _)
        have hstep := hx k; rw [show k + k = 2 * k + 0 by omega, hw] at hstep
        have hb10 := (hb1 0 (by omega)).1; rw [add_zero] at hb10
        rw [hb10] at hstep; exact ⟨by linarith, by linarith [hant 0 1 (by omega) (by omega)]⟩
      · have hw : seqWindowMax k x (k + i) = x 0 - x i := by
          refine le_antisymm (seqWindowMax_le_iff.mpr ⟨by linarith [hant 0 i (by omega) (by omega)],
            fun j hj0 hjk ↦ ?_⟩) ?_
          · by_cases hlt : i + j ≤ k - 2
            · rw [show k + i + j = k + (i + j) by omega]
              exact le_trans (hb1 (i + j) hlt).2 (by linarith [hant 0 i (by omega) (by omega)])
            · by_cases heq : i + j = k - 1
              · rw [show k + i + j = 2 * k - 1 by omega, htrans]
                linarith [hant 0 i (by omega) (by omega)]
              · have hr_eq := (ih (i + j - k) (by omega) (by omega)).1
                rw [show 2 * k + (i + j - k) = k + i + j by omega] at hr_eq; rw [hr_eq]
                linarith [hant (i + j - k + 1) i (by omega) (by omega)]
          · have hprev := (ih (i - 1) (by omega) (by omega)).1
            rw [show i - 1 + 1 = i by omega,
              show 2 * k + (i - 1) = k + i + (k - 1) by omega] at hprev
            rw [← hprev]; exact le_seqWindowMax (by omega) (by omega)
        have hstep := hx (k + i); rw [show k + i + k = 2 * k + i by omega, hw, (hb1 i hi).1]
          at hstep
        exact ⟨by linarith, by linarith [hant 0 (i + 1) (by omega) (by omega)]⟩
  exact ⟨hb1, htrans, hb2⟩

/-- Golomb's universal $(3k - 1)$-periodicity on the non-negative non-increasing cone. -/
theorem IsMaxDiffSol.periodic_three_mul_sub_one_of_antitone_nonneg {k : ℕ} (hk : 2 ≤ k)
    {x : ℕ → ℝ} (hx : IsMaxDiffSol k x)
    (hant : ∀ i j, i ≤ j → j < k → x j ≤ x i) (hnonneg : 0 ≤ x (k - 1)) :
    Function.Periodic x (3 * k - 1) := by
  obtain ⟨_, htrans, hb2⟩ := golomb_antitone_blocks hk hx hant hnonneg
  have hx0_nonneg : 0 ≤ x 0 := le_trans hnonneg (hant 0 (k - 1) (by omega) (by omega))
  have hret0 : x (3 * k - 1) = x 0 := by
    have hw : seqWindowMax k x (2 * k - 1) = x 0 - x (k - 1) := by
      refine le_antisymm (seqWindowMax_le_iff.mpr
        ⟨by linarith [hant 0 (k - 1) (by omega) (by omega)], fun j hj0 hjk ↦ by
          rw [show 2 * k - 1 + j = 2 * k + (j - 1) by omega, (hb2 (j - 1) (by omega)).1]
          linarith [hant (j - 1 + 1) (k - 1) (by omega) (by omega)]⟩) ?_
      have hlast := (hb2 (k - 2) (by omega)).1
      rw [show k - 2 + 1 = k - 1 by omega,
        show 2 * k + (k - 2) = 2 * k - 1 + (k - 1) by omega] at hlast
      rw [← hlast]; exact le_seqWindowMax (by omega) (by omega)
    have hstep := hx (2 * k - 1); rw [show 2 * k - 1 + k = 3 * k - 1 by omega, hw, htrans] at hstep
    linarith
  have hret : ∀ r : ℕ, r ≤ k - 2 → x (3 * k + r) = x (r + 1) := fun r hr ↦ by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      have hw : seqWindowMax k x (2 * k + r) = x 0 := by
        refine le_antisymm (seqWindowMax_le_iff.mpr ⟨hx0_nonneg, fun j _ hjk ↦ ?_⟩) ?_
        · by_cases hlt : r + j ≤ k - 2
          · rw [show 2 * k + r + j = 2 * k + (r + j) by omega, (hb2 (r + j) hlt).1]
            linarith [le_trans hnonneg (hant (r + j + 1) (k - 1) (by omega) (by omega))]
          · by_cases heq : r + j = k - 1
            · rw [show 2 * k + r + j = 3 * k - 1 by omega, hret0]
            · rw [show 2 * k + r + j = 3 * k + (r + j - k) by omega,
                ih (r + j - k) (by omega) (by omega)]
              exact hant 0 _ (by omega) (by omega)
        · rw [← hret0, show 3 * k - 1 = 2 * k + r + (k - 1 - r) by omega]
          exact le_seqWindowMax (by omega) (by omega)
      have hstep := hx (2 * k + r); rw [show 2 * k + r + k = 3 * k + r by omega, hw, (hb2 r hr).1]
        at hstep
      linarith
  have hsh : (fun n ↦ x (n + (3 * k - 1))) = x :=
    (hx.shift (3 * k - 1)).eq_of_eq_on_lt hx fun i hi ↦ by
      rcases Nat.eq_zero_or_pos i with rfl | _
      · rw [zero_add, hret0]
      · rw [show i + (3 * k - 1) = 3 * k + (i - 1) by omega, hret (i - 1) (by omega),
          show i - 1 + 1 = i by omega]
  exact fun n ↦ congr_fun hsh n

/-- If in addition $x_0 > 0$, the minimal sequence period on the non-negative non-increasing
cone equals $3k - 1$. -/
theorem IsMaxDiffSol.seqPeriod_eq_three_mul_sub_one_of_antitone_pos {k : ℕ} (hk : 2 ≤ k)
    {x : ℕ → ℝ} (hx : IsMaxDiffSol k x)
    (hant : ∀ i j, i ≤ j → j < k → x j ≤ x i) (hnonneg : 0 ≤ x (k - 1)) (hpos0 : 0 < x 0) :
    Dynamics.seqPeriod x = 3 * k - 1 := by
  have hper := hx.periodic_three_mul_sub_one_of_antitone_nonneg hk hant hnonneg
  obtain ⟨hb1, htrans, hb2⟩ := golomb_antitone_blocks hk hx hant hnonneg
  apply Nat.dvd_antisymm (Dynamics.seqPeriod_dvd_of_periodic hper)
  set p := Dynamics.seqPeriod x
  have hp_pos : 0 < p := by
    have hne : {q : ℕ | 0 < q ∧ Function.Periodic x q}.Nonempty := ⟨3 * k - 1, by omega, hper⟩
    exact (Nat.sInf_mem hne).1
  have hp_dvd : p ∣ 3 * k - 1 := Dynamics.seqPeriod_dvd_of_periodic hper
  by_contra hnot
  have hp_lt : p < 3 * k - 1 :=
    lt_of_le_of_ne (Nat.le_of_dvd (by omega) hp_dvd) fun h ↦ hnot (h ▸ dvd_refl _)
  have hp_le : p ≤ 2 * k - 2 := by
    obtain ⟨m, hm⟩ := hp_dvd
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m
      · simp at hm; omega
      · simp at hm; exact False.elim (hp_lt.ne hm.symm)
      · omega
    have : 2 * p ≤ 3 * k - 1 := by
      calc 2 * p ≤ m * p := Nat.mul_le_mul_right p hm2
        _ = 3 * k - 1 := by rw [mul_comm, ← hm]
    omega
  have hneg_exists : ∃ m : ℕ, k ≤ m ∧ m ≤ 2 * k - 1 ∧ x m < 0 := by
    by_contra hall; push Not at hall
    have hsum : ∑ m ∈ Finset.Icc k (2 * k - 1), x m = -x 0 := by
      have hsplit : Finset.Icc k (2 * k - 1) =
          insert (2 * k - 1) ((Finset.range (k - 1)).image (fun i ↦ k + i)) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨_h1, _h2⟩ ↦ if he : m = 2 * k - 1 then Or.inl he else
            Or.inr ⟨m - k, by omega, by omega⟩,
          fun h ↦ by rcases h with rfl | ⟨i, hi, rfl⟩ <;> omega⟩
      have hnotmem : 2 * k - 1 ∉ (Finset.range (k - 1)).image (fun i ↦ k + i) := by
        simp only [Finset.mem_image, Finset.mem_range]; rintro ⟨i, hi, heq⟩; omega
      rw [hsplit, Finset.sum_insert hnotmem, htrans, Finset.sum_image (fun a _ b _ h ↦ by omega)]
      have hcongr : ∑ i ∈ Finset.range (k - 1), x (k + i) =
          ∑ i ∈ Finset.range (k - 1), (x (i + 1) - x i) :=
        Finset.sum_congr rfl fun i hi ↦ (hb1 i (by rw [Finset.mem_range] at hi; omega)).1
      rw [hcongr, Finset.sum_range_sub (fun i ↦ x i) (k - 1)]; ring
    have hge0 : 0 ≤ ∑ m ∈ Finset.Icc k (2 * k - 1), x m :=
      Finset.sum_nonneg fun m hm ↦ hall m (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2
    linarith
  obtain ⟨m, _, hm2, hm_neg⟩ := hneg_exists
  have hnonneg_block : ∀ n : ℕ, 2 * k ≤ n → n ≤ 4 * k - 2 → 0 ≤ x n := fun n hn1 hn2 ↦ by
    by_cases hn_mid : n ≤ 3 * k - 2
    · have h2 := (hb2 (n - 2 * k) (by omega)).2
      rwa [show 2 * k + (n - 2 * k) = n by omega] at h2
    · have hper_n := hper (n - (3 * k - 1))
      rw [show n - (3 * k - 1) + (3 * k - 1) = n by omega] at hper_n
      rw [hper_n]
      exact le_trans hnonneg (hant _ (k - 1) (by omega) (by omega))
  set q := (2 * k - 1 - m) / p + 1
  have hq_mul : q * p = ((2 * k - 1 - m) / p) * p + p := by
    rw [show q = (2 * k - 1 - m) / p + 1 from rfl, Nat.add_mul, Nat.one_mul]
  have hge_2k : 2 * k ≤ m + q * p := by
    have hdiv := Nat.lt_div_mul_add hp_pos (a := 2 * k - 1 - m)
    rw [hq_mul]
    omega
  have hle_4k : m + q * p ≤ 4 * k - 2 := by
    have hdiv := Nat.div_mul_le_self (2 * k - 1 - m) p
    rw [hq_mul]
    omega
  have hval : x (m + q * p) = x m := by
    simpa [Nat.cast_id] using (Dynamics.periodic_seqPeriod x).nat_mul q m
  linarith [hnonneg_block (m + q * p) hge_2k hle_4k]

/-- Golomb's universal $(3k - 1)$-periodicity on the non-negative non-decreasing cone. -/
theorem IsMaxDiffSol.periodic_three_mul_sub_one_of_monotone_nonneg {k : ℕ} (hk : 2 ≤ k)
    {x : ℕ → ℝ} (hx : IsMaxDiffSol k x) (hnonneg : 0 ≤ x 0)
    (hmono : ∀ i j, i ≤ j → j < k → x i ≤ x j) :
    Function.Periodic x (3 * k - 1) := by
  have hb : ∀ i : ℕ, i ≤ k - 2 → x (k + i) = x (k - 1) - x i := fun i hi ↦ by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hwin : seqWindowMax k x i = x (k - 1) := le_antisymm
        (seqWindowMax_le_iff.mpr ⟨le_trans hnonneg (hmono 0 (k - 1) (by omega) (by omega)),
          fun j _ hjk ↦ by
            by_cases hlt : i + j < k
            · exact hmono (i + j) (k - 1) (by omega) (by omega)
            · have hih := ih (i + j - k) (by omega) (by omega)
              rw [show k + (i + j - k) = i + j by omega] at hih; rw [hih]
              linarith [le_trans hnonneg (hmono 0 (i + j - k) (by omega) (by omega))]⟩)
        (by rw [show x (k - 1) = x (i + (k - 1 - i)) by congr 1; omega]
            exact le_seqWindowMax (by omega) (by omega))
      have hstep := hx i; rw [show i + k = k + i by omega, hwin] at hstep; exact hstep
  let y : ℕ → ℝ := fun n ↦ x (n + (k - 1))
  have hy_ant : ∀ i j, i ≤ j → j < k → y j ≤ y i := fun i j hij hjk ↦ by
    dsimp only [y]
    rcases Nat.eq_zero_or_pos i with rfl | _
    · rcases Nat.eq_zero_or_pos j with rfl | _
      · exact le_rfl
      · rw [zero_add, show j + (k - 1) = k + (j - 1) by omega, hb (j - 1) (by omega)]
        linarith [le_trans hnonneg (hmono 0 (j - 1) (by omega) (by omega))]
    · rw [show i + (k - 1) = k + (i - 1) by omega, show j + (k - 1) = k + (j - 1) by omega,
        hb (i - 1) (by omega), hb (j - 1) (by omega)]
      linarith [hmono (i - 1) (j - 1) (by omega) (by omega)]
  have hy_nonneg : 0 ≤ y (k - 1) := by
    dsimp only [y]; rw [show k - 1 + (k - 1) = k + (k - 2) by omega, hb (k - 2) (by omega)]
    linarith [hmono (k - 2) (k - 1) (by omega) (by omega)]
  have hy_per :=
    (hx.shift (k - 1)).periodic_three_mul_sub_one_of_antitone_nonneg hk hy_ant hy_nonneg
  exact hx.periodic_of_eventually_periodic (by omega) fun (n : ℕ) (hn : k - 1 ≤ n) ↦ by
    have h_eq := hy_per (n - (k - 1))
    dsimp only [y] at h_eq
    rwa [show n - (k - 1) + (3 * k - 1) + (k - 1) = n + (3 * k - 1) by omega,
      show n - (k - 1) + (k - 1) = n by omega] at h_eq

/-- For every $k \ge 2$, $3k - 1 \in \mathrm{Per}(F_k)$. -/
theorem three_mul_sub_one_mem_maxDiffPeriods {k : ℕ} (hk : 2 ≤ k) :
    3 * k - 1 ∈ maxDiffPeriods k := by
  have : NeZero k := ⟨by omega⟩
  let u₀ : Fin k → ℝ := fun i ↦ if (i : ℕ) = 0 then 1 else 0
  have hant : ∀ i j, i ≤ j → j < k → maxDiffSol u₀ j ≤ maxDiffSol u₀ i := fun i j hij hjk ↦ by
    rw [maxDiffSol_coe_fin u₀ ⟨i, by omega⟩, maxDiffSol_coe_fin u₀ ⟨j, hjk⟩]
    dsimp only [u₀]; split_ifs <;> norm_num; omega
  have hnonneg : 0 ≤ maxDiffSol u₀ (k - 1) := by
    rw [maxDiffSol_coe_fin u₀ ⟨k - 1, by omega⟩]; dsimp only [u₀]; split_ifs <;> norm_num
  have hpos0 : 0 < maxDiffSol u₀ 0 := by
    rw [maxDiffSol_coe_fin u₀ ⟨0, by omega⟩]; dsimp only [u₀]; norm_num
  exact (mem_maxDiffPeriods_iff k (3 * k - 1)).mpr ⟨by omega, maxDiffSol u₀,
    isMaxDiffSol_maxDiffSol u₀,
    (isMaxDiffSol_maxDiffSol u₀).seqPeriod_eq_three_mul_sub_one_of_antitone_pos
      hk hant hnonneg hpos0⟩

end Golomb

section LowOrders

private lemma max_three_eq_of_le {a b c : ℝ} (hab : b ≤ a) (hac : c ≤ a) :
    max a (max b c) = a := max_eq_left (max_le hab hac)

private lemma max_three_eq_mid {a b c : ℝ} (hab : a ≤ b) (hcb : c ≤ b) :
    max a (max b c) = b := by rw [max_eq_left hcb, max_eq_right hab]

private lemma order2_step_max {a b : ℝ} :
    let x₂ := max b 0 - a
    let x₃ := max x₂ 0 - b
    let x₄ := max x₃ 0 - x₂
    let x₅ := max x₄ 0 - x₃
    let x₆ := max x₅ 0 - x₄
    x₅ = a ∧ x₆ = b := by
  intro x₂ x₃ x₄ x₅ x₆
  rcases le_total b 0 with hb | hb <;> rcases le_total a 0 with ha | ha
  · have hx2 : x₂ = -a := by dsimp only [x₂]; rw [max_eq_right hb, zero_sub]
    have hx3 : x₃ = -a - b := by dsimp only [x₃]; rw [hx2, max_eq_left (by linarith)]
    have hx4 : x₄ = -b := by dsimp only [x₄]; rw [hx3, hx2, max_eq_left (by linarith)]; ring
    have hx5 : x₅ = a := by dsimp only [x₅]; rw [hx4, hx3, max_eq_left (by linarith)]; ring
    have hx6 : x₆ = b := by dsimp only [x₆]; rw [hx5, hx4, max_eq_right ha]; ring
    exact ⟨hx5, hx6⟩
  · have hx2 : x₂ = -a := by dsimp only [x₂]; rw [max_eq_right hb, zero_sub]
    have hx3 : x₃ = -b := by dsimp only [x₃]; rw [hx2, max_eq_right (by linarith), zero_sub]
    have hx4 : x₄ = a - b := by
      dsimp only [x₄]; rw [hx3, hx2, max_eq_left (by linarith)]; ring
    have hx5 : x₅ = a := by dsimp only [x₅]; rw [hx4, hx3, max_eq_left (by linarith)]; ring
    have hx6 : x₆ = b := by dsimp only [x₆]; rw [hx5, hx4, max_eq_left ha]; ring
    exact ⟨hx5, hx6⟩
  · have hx2 : x₂ = b - a := by dsimp only [x₂]; rw [max_eq_left hb]
    have hx3 : x₃ = -a := by dsimp only [x₃]; rw [hx2, max_eq_left (by linarith)]; ring
    have hx4 : x₄ = -b := by dsimp only [x₄]; rw [hx3, hx2, max_eq_left (by linarith)]; ring
    have hx5 : x₅ = a := by dsimp only [x₅]; rw [hx4, hx3, max_eq_right (by linarith)]; ring
    have hx6 : x₆ = b := by dsimp only [x₆]; rw [hx5, hx4, max_eq_right ha]; ring
    exact ⟨hx5, hx6⟩
  · rcases le_total a b with hab | hba
    · have hx2 : x₂ = b - a := by dsimp only [x₂]; rw [max_eq_left hb]
      have hx3 : x₃ = -a := by dsimp only [x₃]; rw [hx2, max_eq_left (by linarith)]; ring
      have hx4 : x₄ = a - b := by dsimp only [x₄]; rw [hx3, hx2, max_eq_right (by linarith)]; ring
      have hx5 : x₅ = a := by dsimp only [x₅]; rw [hx4, hx3, max_eq_right (by linarith)]; ring
      have hx6 : x₆ = b := by dsimp only [x₆]; rw [hx5, hx4, max_eq_left ha]; ring
      exact ⟨hx5, hx6⟩
    · have hx2 : x₂ = b - a := by dsimp only [x₂]; rw [max_eq_left hb]
      have hx3 : x₃ = -b := by dsimp only [x₃]; rw [hx2, max_eq_right (by linarith), zero_sub]
      have hx4 : x₄ = a - b := by
        dsimp only [x₄]; rw [hx3, hx2, max_eq_right (by linarith)]; ring
      have hx5 : x₅ = a := by dsimp only [x₅]; rw [hx4, hx3, max_eq_left (by linarith)]; ring
      have hx6 : x₆ = b := by dsimp only [x₆]; rw [hx5, hx4, max_eq_left ha]; ring
      exact ⟨hx5, hx6⟩

/-- Every state $u \in \mathbb{R}^2$ satisfies $F_2^5(u) = u$. -/
theorem iterate_five_maxDiffStepEquiv_two (u : Fin 2 → ℝ) :
    (maxDiffStepEquiv 2)^[5] u = u := by
  set a := u 0; set b := u 1
  have hx : ∀ n, maxDiffSol u (n + 2) = max (maxDiffSol u (n + 1)) 0 - maxDiffSol u n :=
    fun n ↦ by have := isMaxDiffSol_maxDiffSol u n; rwa [seqWindowMax_two] at this
  have h0 : maxDiffSol u 0 = a := maxDiffSol_coe_fin u 0
  have h1 : maxDiffSol u 1 = b := maxDiffSol_coe_fin u 1
  have h2 : maxDiffSol u 2 = max b 0 - a := by simpa [h0, h1] using hx 0
  have h3 : maxDiffSol u 3 = max (max b 0 - a) 0 - b := by simpa [h1, h2] using hx 1
  have h4 : maxDiffSol u 4 = max (max (max b 0 - a) 0 - b) 0 - (max b 0 - a) := by
    simpa [h2, h3] using hx 2
  have h5 : maxDiffSol u 5 =
      max (max (max (max b 0 - a) 0 - b) 0 - (max b 0 - a)) 0 -
        (max (max b 0 - a) 0 - b) := by simpa [h3, h4] using hx 3
  have h6 : maxDiffSol u 6 =
      max (maxDiffSol u 5) 0 - (max (max (max b 0 - a) 0 - b) 0 - (max b 0 - a)) := by
    simpa [h4, h5] using hx 4
  obtain ⟨hs5, hs6⟩ := order2_step_max (a := a) (b := b)
  have h5a : maxDiffSol u 5 = a := h5.trans hs5
  have h6b : maxDiffSol u 6 = b := by rw [h6, h5]; exact hs6
  ext i; fin_cases i
  · simpa [maxDiffSol_def] using h5a
  · simpa [maxDiffSol_def] using h6b

/-- Every solution of the second-order max-type difference equation is $5$-periodic. -/
theorem isMaxDiffSol_two_periodic_five {x : ℕ → ℝ} (hx : IsMaxDiffSol 2 x) :
    Function.Periodic x 5 := by
  have hfp := iterate_five_maxDiffStepEquiv_two (fun i : Fin 2 ↦ x i)
  intro n
  rw [hx.eq_maxDiffSol, maxDiffSol_def, maxDiffSol_def, add_comm n 5,
    Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm 5 n,
    Function.iterate_add_apply, hfp]

/-- Exact minimal period set for $k = 2$: $\mathrm{Per}(F_2) = \{1, 5\}$. -/
theorem maxDiffPeriods_two : maxDiffPeriods 2 = {1, 5} := by
  ext p; rw [mem_maxDiffPeriods_iff_minimalPeriod, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, u, rfl⟩
    exact (Nat.dvd_prime (by decide : Nat.Prime 5)).mp
      (Function.isPeriodicPt_iff_minimalPeriod_dvd.mp (iterate_five_maxDiffStepEquiv_two u))
  · rintro (rfl | rfl)
    · exact (mem_maxDiffPeriods_iff_minimalPeriod 1).mp (one_mem_maxDiffPeriods (by omega))
    · exact (mem_maxDiffPeriods_iff_minimalPeriod 5).mp
        (three_mul_sub_one_mem_maxDiffPeriods (by omega))

private lemma order3_valley_periodic_eight {x : ℕ → ℝ} (hx : IsMaxDiffSol 3 x)
    (hba : x 1 ≤ x 0) (hbc : x 1 ≤ x 2) (hb0 : 0 ≤ x 1) :
    Function.Periodic x 8 := by
  set a := x 0; set b := x 1; set c := x 2
  have hs : ∀ n, x (n + 3) = max (x (n + 2)) (max (x (n + 1)) 0) - x n := fun n ↦ by
    have := hx n; rwa [seqWindowMax_three] at this
  have hx3 : x 3 = c - a := by
    have h := hs 0; rw [max_three_eq_of_le hbc (le_trans hb0 hbc)] at h; exact h
  have hx4 : x 4 = c - b := by
    have h := hs 1; rw [hx3, max_three_eq_mid (by linarith) (le_trans hb0 hbc)] at h; exact h
  have hx5 : x 5 = -b := by
    have h := hs 2; rw [hx3, hx4, max_three_eq_of_le (by linarith) (by linarith)] at h; linarith
  have hx6 : x 6 = a - b := by
    have h := hs 3; rw [hx3, hx4, hx5, max_three_eq_mid (by linarith) (by linarith)] at h; linarith
  have hx7 : x 7 = a - c := by
    have h := hs 4
    rw [hx4, hx5, hx6, max_three_eq_of_le (by linarith) (by linarith)] at h
    linarith
  have hx8 : x 8 = a := by
    have h := hs 5
    rw [hx5, hx6, hx7, max_three_eq_mid (by linarith) (by linarith)] at h; linarith
  have hx9 : x 9 = b := by
    have h := hs 6
    rw [hx6, hx7, hx8, max_three_eq_of_le (by linarith) (by linarith)] at h; linarith
  have hx10 : x 10 = c := by
    have h := hs 7
    rw [hx7, hx8, hx9, max_three_eq_mid (by linarith) (by linarith)] at h
    linarith
  have hsh : (fun n ↦ x (n + 8)) = x := by
    refine (hx.shift 8).eq_of_eq_on_lt hx fun i hi ↦ ?_
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> assumption
  exact fun n ↦ congr_fun hsh n

private lemma periodic_eight_of_shift {x : ℕ → ℝ} (hx : IsMaxDiffSol 3 x) (m : ℕ)
    (hsh : Function.Periodic (fun n ↦ x (n + m)) 8) : Function.Periodic x 8 :=
  hx.periodic_of_eventually_periodic (by omega) fun (n : ℕ) (hn : m ≤ n) ↦ by
    have h1 := hsh (n - m)
    change x (n - m + 8 + m) = x (n - m + m) at h1
    rwa [show n - m + 8 + m = n + 8 by omega, show n - m + m = n by omega] at h1

private lemma order3_nonneg_periodic_eight {x : ℕ → ℝ} (hx : IsMaxDiffSol 3 x)
    (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1) (h2 : 0 ≤ x 2) : Function.Periodic x 8 := by
  have hmono_of : ∀ y : ℕ → ℝ, y 0 ≤ y 1 → y 1 ≤ y 2 →
      ∀ i j : ℕ, i ≤ j → j < 3 → y i ≤ y j := fun y h01 h12 i j hij hjk ↦ by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact le_rfl
    · exact h01
    · linarith
    · omega
    · exact le_rfl
    · exact h12
    · omega
    · omega
    · exact le_rfl
  have hant_of : ∀ y : ℕ → ℝ, y 1 ≤ y 0 → y 2 ≤ y 1 →
      ∀ i j : ℕ, i ≤ j → j < 3 → y j ≤ y i := fun y h10 h21 i j hij hjk ↦ by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
    · exact le_rfl
    · exact h10
    · linarith
    · omega
    · exact le_rfl
    · exact h21
    · omega
    · omega
    · exact le_rfl
  by_cases h10 : x 1 ≤ x 0 <;> by_cases h12 : x 1 ≤ x 2
  · exact order3_valley_periodic_eight hx h10 h12 h1
  · by_cases h20 : x 2 ≤ x 0
    · exact hx.periodic_three_mul_sub_one_of_antitone_nonneg (by omega)
        (hant_of x h10 (by linarith)) h2
    · exact False.elim (by linarith)
  · by_cases h02 : x 0 ≤ x 2
    · exact hx.periodic_three_mul_sub_one_of_monotone_nonneg (by omega) h0
        (hmono_of x (by linarith) h12)
    · exact False.elim (by linarith)
  · have hx3 : x 3 = x 1 - x 0 := by
      have h := hx 0; rw [seqWindowMax_three, max_three_eq_mid (by linarith) h1] at h; exact h
    refine periodic_eight_of_shift hx 1 ?_
    by_cases hx23 : x 2 ≤ x 3
    · exact order3_valley_periodic_eight (hx.shift 1) (by linarith) (by linarith) h2
    · exact (hx.shift 1).periodic_three_mul_sub_one_of_antitone_nonneg (by omega)
        (hant_of (fun n ↦ x (n + 1)) (by linarith) (by linarith))
        (by linarith)

private lemma order3_periodic_eight_of_first_neg {x : ℕ → ℝ} (hx : IsMaxDiffSol 3 x)
    (h0 : x 0 < 0) : Function.Periodic x 8 := by
  have hs : ∀ n, x (n + 3) = max (x (n + 2)) (max (x (n + 1)) 0) - x n := fun n ↦ by
    have := hx n; rwa [seqWindowMax_three] at this
  have hx3 : 0 ≤ x 3 := by
    have := hs 0; linarith [le_max_right (x 2) (max (x 1) 0), le_max_right (x 1) 0]
  by_cases h1 : 0 ≤ x 1 <;> by_cases h2 : 0 ≤ x 2
  · exact periodic_eight_of_shift hx 1 (order3_nonneg_periodic_eight (hx.shift 1) h1 h2 hx3)
  · have hx4 : 0 ≤ x 4 := by
      have h0s := hs 0; have h1s := hs 1
      have h13 : x 1 ≤ x 3 := by
        have : x 1 ≤ max (x 2) (max (x 1) 0) := le_max_of_le_right (le_max_left (x 1) 0)
        linarith
      linarith [le_max_left (x 3) (max (x 2) 0)]
    have hx5 : 0 ≤ x 5 := by
      have := hs 2; linarith [le_max_right (x 4) (max (x 3) 0), le_max_right (x 3) 0]
    exact periodic_eight_of_shift hx 3 (order3_nonneg_periodic_eight (hx.shift 3) hx3 hx4 hx5)
  · have hx4 : 0 ≤ x 4 := by
      have := hs 1; linarith [le_max_right (x 3) (max (x 2) 0), le_max_right (x 2) 0]
    exact periodic_eight_of_shift hx 2 (order3_nonneg_periodic_eight (hx.shift 2) h2 hx3 hx4)
  · have hx4 : 0 ≤ x 4 := by
      have := hs 1; linarith [le_max_right (x 3) (max (x 2) 0), le_max_right (x 2) 0]
    have hx5 : 0 ≤ x 5 := by
      have := hs 2; linarith [le_max_right (x 4) (max (x 3) 0), le_max_right (x 3) 0]
    exact periodic_eight_of_shift hx 3 (order3_nonneg_periodic_eight (hx.shift 3) hx3 hx4 hx5)

/-- Every solution of the third-order max-type difference equation is $8$-periodic. -/
theorem isMaxDiffSol_three_periodic_eight {x : ℕ → ℝ} (hx : IsMaxDiffSol 3 x) :
    Function.Periodic x 8 := by
  by_cases h0 : 0 ≤ x 0
  · by_cases h1 : 0 ≤ x 1
    · by_cases h2 : 0 ≤ x 2
      · exact order3_nonneg_periodic_eight hx h0 h1 h2
      · exact periodic_eight_of_shift hx 2 (order3_periodic_eight_of_first_neg (hx.shift 2)
          (by linarith))
    · exact periodic_eight_of_shift hx 1 (order3_periodic_eight_of_first_neg (hx.shift 1)
        (by linarith))
  · exact order3_periodic_eight_of_first_neg hx (by linarith)

/-- Every state $u \in \mathbb{R}^3$ satisfies $F_3^8(u) = u$. -/
theorem iterate_eight_maxDiffStepEquiv_three (u : Fin 3 → ℝ) :
    (maxDiffStepEquiv 3)^[8] u = u := by
  have hper := isMaxDiffSol_three_periodic_eight (isMaxDiffSol_maxDiffSol u)
  ext i; rw [iterate_maxDiffStepEquiv_eq_maxDiffSol, add_comm]
  simpa [maxDiffSol_coe_fin] using hper i

/-- $4$ is not a minimal period of the third-order max-type difference equation:
$4 \notin \mathrm{Per}(F_3)$. -/
theorem four_notMem_maxDiffPeriods_three : 4 ∉ maxDiffPeriods 3 := by
  intro h
  obtain ⟨_, x, hx, hp⟩ := (mem_maxDiffPeriods_iff 3 4).mp h
  have hper4 : Function.Periodic x 4 := hp ▸ Dynamics.periodic_seqPeriod x
  obtain ⟨m₀, _, _, hbound⟩ := hx.exists_nonneg_max_of_periodic (by omega : 0 < 4) hper4
  let y : ℕ → ℝ := fun n ↦ x (n + m₀)
  have hy_sol : IsMaxDiffSol 3 y := hx.shift m₀
  have hy_per4 : Function.Periodic y 4 := fun n ↦ by
    dsimp only [y]; rw [show n + 4 + m₀ = n + m₀ + 4 by omega, hper4]
  have hy_max : ∀ m : ℕ, y m ≤ y 0 := fun m ↦ by dsimp only [y]; rw [zero_add]; exact hbound _
  have hwin1 := hy_sol.sign_window_of_isMax (by omega) (by omega) hy_per4 hy_max
  have hwin2 := hy_sol.sign_window_of_isMax_of_le (by omega) (by omega) (by omega) hy_per4 hy_max
  have hy1_zero : y 1 = 0 := le_antisymm hwin2.2 (hwin1.1 1 (by omega))
  have hy3_zero : y 3 = 0 := le_antisymm hwin1.2.1 (hwin2.1 1 (by omega) (by omega)).2
  have hy2_eq : y 2 = y 0 := by linarith [(hwin2.1 1 (by omega) (by omega)).1]
  have hy_per2 : Function.Periodic y 2 := fun n ↦ by
    have hdiv : ∀ r : ℕ, y r = y (r % 4) := fun r ↦ by
      have h := hy_per4.nat_mul (r / 4) (r % 4)
      rw [Nat.cast_id, show r % 4 + r / 4 * 4 = r by rw [mul_comm, Nat.mod_add_div]] at h; exact h
    rw [hdiv (n + 2), hdiv n]
    have hmod4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hmod4 with hm | hm | hm | hm
    · rw [hm, show (n + 2) % 4 = 2 by omega, hy2_eq]
    · rw [hm, show (n + 2) % 4 = 3 by omega, hy1_zero, hy3_zero]
    · rw [hm, show (n + 2) % 4 = 0 by omega, hy2_eq]
    · rw [hm, show (n + 2) % 4 = 1 by omega, hy1_zero, hy3_zero]
  have hx_per2 : Function.Periodic x 2 := hx.periodic_of_eventually_periodic (by omega)
    fun (n : ℕ) (hn : m₀ ≤ n) ↦ by
      have h1 := hy_per2 (n - m₀); dsimp only [y] at h1
      rwa [show n - m₀ + 2 + m₀ = n + 2 by omega, show n - m₀ + m₀ = n by omega] at h1
  have hdvd := Dynamics.seqPeriod_dvd_of_periodic hx_per2; rw [hp] at hdvd; omega

/-- Exact minimal period set for $k = 3$: $\mathrm{Per}(F_3) = \{1, 2, 8\}$. -/
theorem maxDiffPeriods_three : maxDiffPeriods 3 = {1, 2, 8} := by
  ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hp_mem
    obtain ⟨hp_pos, u, hu⟩ := (mem_maxDiffPeriods_iff_minimalPeriod p).mp hp_mem
    have hdvd : p ∣ 8 :=
      hu ▸ Function.isPeriodicPt_iff_minimalPeriod_dvd.mp (iterate_eight_maxDiffStepEquiv_three u)
    have hle8 : p ≤ 8 := Nat.le_of_dvd (by omega) hdvd
    rcases (by omega : p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · norm_num at hdvd
    · exact False.elim (four_notMem_maxDiffPeriods_three hp_mem)
    · norm_num at hdvd
    · norm_num at hdvd
    · norm_num at hdvd
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact one_mem_maxDiffPeriods (by omega)
    · exact (two_mem_maxDiffPeriods_iff_odd (by omega)).mpr ⟨1, rfl⟩
    · exact three_mul_sub_one_mem_maxDiffPeriods (by omega)

end LowOrders

section Conjectures

/-- The Linero-Bas and Nieves-Roldán period-set conjecture (Linero-Bas and Nieves-Roldán,
*J. Difference Equ. Appl.* 28 (2022), 26--56): for $k \ge 2$, every minimal period of
$x_{n+k} = \max\{x_{n+k-1}, \dots, x_{n+1}, 0\} - x_n$ belongs to $\{1, \delta_k, 2k, 3k - 1\}$
(with $\delta_k = 1$ for even $k$ and $\delta_k = 2$ for odd $k$) or has the form
$(3k - 2)a + (3k - 1)b$ with $a, b \ge 1$ and $\gcd(a, b) = 1$. -/
def GolombMaxPeriodConjecture (k : ℕ) : Prop :=
  2 ≤ k → maxDiffPeriods k ⊆ {1, if Even k then 1 else 2, 2 * k, 3 * k - 1} ∪
    {n : ℕ | ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧ n = (3 * k - 2) * a + (3 * k - 1) * b}

/-- Definitional unfolding of `PaperLib.Dynamics.GolombMaxPeriodConjecture`. -/
lemma golombMaxPeriodConjecture_def (k : ℕ) :
    GolombMaxPeriodConjecture k ↔
      (2 ≤ k → maxDiffPeriods k ⊆ {1, if Even k then 1 else 2, 2 * k, 3 * k - 1} ∪
        {n : ℕ | ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ Nat.Coprime a b ∧
          n = (3 * k - 2) * a + (3 * k - 1) * b}) := Iff.rfl

/-- Unconditional verification of `PaperLib.Dynamics.GolombMaxPeriodConjecture` at order $k = 2$. -/
theorem golombMaxPeriodConjecture_two : GolombMaxPeriodConjecture 2 := fun _ p hp ↦ by
  rw [maxDiffPeriods_two] at hp
  rcases hp with rfl | rfl <;> simp

/-- Unconditional verification of `PaperLib.Dynamics.GolombMaxPeriodConjecture` at order $k = 3$. -/
theorem golombMaxPeriodConjecture_three : GolombMaxPeriodConjecture 3 := fun _ p hp ↦ by
  rw [maxDiffPeriods_three] at hp
  rcases hp with rfl | rfl | rfl
  · simp
  · left; right; left; decide
  · simp

/-- Predicate asserting that `z : ℕ → ℝ` is a positive solution of the multiplicative
Grove--Ladas difference equation $z_{n+3} = \max\{A, z_{n+2}, z_{n+1}\} / z_n$. -/
def IsGroveLadasSol (A : ℝ) (z : ℕ → ℝ) : Prop :=
  (∀ n : ℕ, 0 < z n) ∧ ∀ n : ℕ, z (n + 3) = max A (max (z (n + 2)) (z (n + 1))) / z n

/-- Characterization of `PaperLib.Dynamics.IsGroveLadasSol`. -/
@[grind =]
lemma isGroveLadasSol_iff (A : ℝ) (z : ℕ → ℝ) :
    IsGroveLadasSol A z ↔
      (∀ n : ℕ, 0 < z n) ∧ ∀ n : ℕ, z (n + 3) = max A (max (z (n + 2)) (z (n + 1))) / z n :=
  Iff.rfl

/-- The Grove--Ladas non-convergence conjecture (Grove and Ladas, *Periodicities in Nonlinear
Difference Equations*, Chapman & Hall/CRC, 2005, Chapter 2): for every $A > 0$, no non-constant
positive solution of $z_{n+3} = \max\{A, z_{n+2}, z_{n+1}\} / z_n$ converges to a finite limit as
$n \to \infty$. -/
def GroveLadasConjecture : Prop :=
  ∀ A : ℝ, 0 < A → ∀ z : ℕ → ℝ, IsGroveLadasSol A z → (∃ m n : ℕ, z m ≠ z n) →
    ¬ ∃ L : ℝ, Filter.Tendsto z Filter.atTop (nhds L)

/-- Definitional unfolding of `PaperLib.Dynamics.GroveLadasConjecture`. -/
lemma groveLadasConjecture_def :
    GroveLadasConjecture ↔
      (∀ A : ℝ, 0 < A → ∀ z : ℕ → ℝ, IsGroveLadasSol A z → (∃ m n : ℕ, z m ≠ z n) →
        ¬ ∃ L : ℝ, Filter.Tendsto z Filter.atTop (nhds L)) := Iff.rfl

/-- Logarithmic conjugacy at parameter $A = 1$. -/
theorem isGroveLadasSol_one_iff_isMaxDiffSol_three_log (z : ℕ → ℝ) :
    IsGroveLadasSol 1 z ↔ (∀ n : ℕ, 0 < z n) ∧ IsMaxDiffSol 3 (fun n ↦ Real.log (z n)) := by
  rw [isGroveLadasSol_iff, isMaxDiffSol_iff]
  refine and_congr_right fun hz_pos ↦ forall_congr' fun n ↦ ?_
  have hmax_pos : 0 < max 1 (max (z (n + 2)) (z (n + 1))) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdiv_pos : 0 < max 1 (max (z (n + 2)) (z (n + 1))) / z n := div_pos hmax_pos (hz_pos n)
  rw [← Real.log_injOn_pos.eq_iff (hz_pos (n + 3)) hdiv_pos,
    Real.log_div hmax_pos.ne' (hz_pos n).ne', seqWindowMax_three]
  have hlog_max : Real.log (max 1 (max (z (n + 2)) (z (n + 1)))) =
      max (Real.log (z (n + 2))) (max (Real.log (z (n + 1))) 0) := by
    have hlog_mono : MonotoneOn Real.log (Set.Ioi 0) := fun _ ha _ _ hab ↦ Real.log_le_log ha hab
    rw [hlog_mono.map_max (Set.mem_Ioi.mpr zero_lt_one)
        (Set.mem_Ioi.mpr (lt_max_of_lt_left (hz_pos (n + 2)))),
      hlog_mono.map_max (Set.mem_Ioi.mpr (hz_pos (n + 2))) (Set.mem_Ioi.mpr (hz_pos (n + 1))),
      Real.log_one, max_comm 0 (max (Real.log (z (n + 2))) (Real.log (z (n + 1)))), max_assoc]
  rw [hlog_max]

/-- Unconditional resolution of the $A = 1$ case of `PaperLib.Dynamics.GroveLadasConjecture`. -/
theorem not_exists_tendsto_of_isGroveLadasSol_one {z : ℕ → ℝ} (hz : IsGroveLadasSol 1 z)
    (hnc : ∃ m n : ℕ, z m ≠ z n) : ¬ ∃ L : ℝ, Filter.Tendsto z Filter.atTop (nhds L) := by
  obtain ⟨hz_pos, hlog_sol⟩ := (isGroveLadasSol_one_iff_isMaxDiffSol_three_log z).mp hz
  have hper_x : Function.Periodic (fun n ↦ Real.log (z n)) 8 :=
    isMaxDiffSol_three_periodic_eight hlog_sol
  have hper_z : Function.Periodic z 8 := fun n ↦
    Real.log_injOn_pos (hz_pos (n + 8)) (hz_pos n) (hper_x n)
  rintro ⟨L, hL⟩
  have hconst : ∀ r : ℕ, z r = L := fun r ↦ by
    have hsub : Filter.Tendsto (fun q : ℕ ↦ z (r + 8 * q)) Filter.atTop (nhds L) :=
      hL.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
    have hsub_const : (fun q : ℕ ↦ z (r + 8 * q)) = fun _ ↦ z r := funext fun q ↦ by
      simpa [Nat.cast_id, mul_comm 8 q] using hper_z.nat_mul q r
    rw [hsub_const] at hsub
    exact tendsto_const_nhds_iff.mp hsub
  obtain ⟨m, n, hne⟩ := hnc
  exact hne ((hconst m).trans (hconst n).symm)

end Conjectures

end PaperLib.Dynamics
