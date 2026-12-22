module

public import PaperLib.Optimization.Robust.BudgetedUncertainty.ExtremePoints
public import Mathlib.Data.EReal.Operations

import TauCeti.Data.EReal.Operations

/-!
# Discrete Budgeted Uncertainty Reduction and Lee--Kwon Index Reduction

Discrete combinatorial subset maximization, Bertsimas--Sim threshold reformulation, and
Lee--Kwon (2014) Step-2 index reduction for Bertsimas--Sim budgeted uncertainty over finite index
types:

1. **Discrete subset maximization (`PaperLib.Optimization.discreteBudgetMax`)**: subset-sum max over
   `S.card ≤ Γ`, API, and continuous `PaperLib.Optimization.budgetPolytope` equivalence
   (`PaperLib.Optimization.discreteBudgetMax_eq_sSup_budgetPolytope`).
2. **Bertsimas--Sim discrete threshold identity and minimax reformulation**: `Option ι` threshold
   identities (`PaperLib.Optimization.discreteBudgetMax_eq_iInf_threshold`,
   `PaperLib.Optimization.discreteBudgetMax_mul_eq_iInf_threshold`), `EReal` reformulation
   (`PaperLib.Optimization.iInf_add_discreteBudgetMax_eq_iInf`), and real `sInf` corollary
   (`PaperLib.Optimization.sInf_add_discreteBudgetMax_eq_iInf`).
3. **Lee--Kwon (2014) Step-2 index reduction and pruning**:
   `PaperLib.Optimization.leeKwonIndices`, `PaperLib.Optimization.card_leeKwonIndices`,
   `PaperLib.Optimization.leeKwonSubproblem`, Steps 1--3 dominance, reduction
   (`PaperLib.Optimization.iInf_leeKwonSubproblem_eq`), and sharp pruning
   (`PaperLib.Optimization.iInf_leeKwonSubproblem_gt_eq_of_lt`).

## Main definitions

- `PaperLib.Optimization.discreteBudgetMax`: maximum subset sum over subsets of cardinality at most
  `Γ`.
- `PaperLib.Optimization.leeKwonIndices`: reduced Lee--Kwon threshold index set.
- `PaperLib.Optimization.leeKwonSubproblem`: `EReal`-valued Lee--Kwon subproblem objective.

## Main results

- `PaperLib.Optimization.discreteBudgetMax_def`,
  `PaperLib.Optimization.exists_finset_card_le_eq_discreteBudgetMax`,
  `PaperLib.Optimization.sum_le_discreteBudgetMax`,
  `PaperLib.Optimization.discreteBudgetMax_le_iff`,
  `PaperLib.Optimization.le_discreteBudgetMax_iff`,
  `PaperLib.Optimization.isGreatest_discreteBudgetMax`,
  `PaperLib.Optimization.discreteBudgetMax_eq_sSup`,
  `PaperLib.Optimization.discreteBudgetMax_zero`,
  `PaperLib.Optimization.discreteBudgetMax_nonneg`,
  `PaperLib.Optimization.discreteBudgetMax_eq_sum_of_card_le`,
  `PaperLib.Optimization.discreteBudgetMax_eq_sSup_budgetPolytope`,
  `PaperLib.Optimization.discreteBudgetMax_le_threshold`,
  `PaperLib.Optimization.exists_threshold_eq_discreteBudgetMax`,
  `PaperLib.Optimization.isLeast_threshold_discreteBudgetMax`,
  `PaperLib.Optimization.discreteBudgetMax_eq_iInf_threshold`,
  `PaperLib.Optimization.discreteBudgetMax_mul_eq_iInf_threshold`,
  `PaperLib.Optimization.iInf_add_discreteBudgetMax_eq_iInf`,
  `PaperLib.Optimization.sInf_add_discreteBudgetMax_eq_iInf`.
- `PaperLib.Optimization.leeKwonIndices_def`, `PaperLib.Optimization.mem_leeKwonIndices_iff`,
  `PaperLib.Optimization.last_mem_leeKwonIndices`, `PaperLib.Optimization.leeKwonIndices_nonempty`,
  `PaperLib.Optimization.card_leeKwonIndices`, `PaperLib.Optimization.leeKwonSubproblem_def`,
  `PaperLib.Optimization.leeKwonSubproblem_eq_iInf`,
  `PaperLib.Optimization.leeKwonSubproblem_eq_max`,
  `PaperLib.Optimization.leeKwonSubproblem_succ_le_of_lt_budget`,
  `PaperLib.Optimization.min_leeKwonSubproblem_pred_succ_le`,
  `PaperLib.Optimization.coe_mul_le_leeKwonSubproblem`,
  `PaperLib.Optimization.iInf_leeKwonIndices_eq_iInf`,
  `PaperLib.Optimization.iInf_fin_leeKwonSubproblem_eq`,
  `PaperLib.Optimization.iInf_leeKwonSubproblem_eq`,
  `PaperLib.Optimization.iInf_leeKwonSubproblem_gt_eq_of_lt`.

## References

- D. Bertsimas and M. Sim, *Robust discrete optimization and network flows*, Mathematical
  Programming 98 (2003), 49--71, DOI:10.1007/s10107-003-0396-4.
- T. Lee and C. Kwon, *A short note on the robust combinatorial optimization problems with
  cardinality constrained uncertainty*, Computers & Operations Research 44 (2014), 1--4,
  DOI:10.1016/j.cor.2013.10.008.
* Dennis Adelhütte, Frauke Liers, *Gamma counterparts for robust nonlinear combinatorial and
  discrete optimization*, arXiv:2304.01688 (2023) (source licensed under CC BY 4.0).
-/

public section

open Optimization (IsBinary isBinary_iff)

namespace PaperLib.Optimization

/-! ### Discrete budgeted subset maximization -/

section DiscreteBudgetMax

variable {ι : Type*} [Fintype ι]

/-- Maximum subset sum `∑ i ∈ S, w i` over subsets `S : Finset ι` of cardinality at most `Γ`.
Because `∅` always satisfies `∅.card ≤ Γ`, the feasible family is always nonempty. -/
@[expose] noncomputable def discreteBudgetMax (Γ : ℕ) (w : ι → ℝ) : ℝ :=
  (Finset.univ.powerset.filter fun S : Finset ι ↦ S.card ≤ Γ).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Nat.zero_le Γ⟩⟩
    fun S ↦ ∑ i ∈ S, w i

lemma discreteBudgetMax_def (Γ : ℕ) (w : ι → ℝ) : discreteBudgetMax Γ w =
    (Finset.univ.powerset.filter fun S : Finset ι ↦ S.card ≤ Γ).sup'
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Nat.zero_le Γ⟩⟩
      fun S ↦ ∑ i ∈ S, w i := rfl

/-- There exists a subset `S : Finset ι` with `S.card ≤ Γ` attaining `discreteBudgetMax Γ w`. -/
theorem exists_finset_card_le_eq_discreteBudgetMax (Γ : ℕ) (w : ι → ℝ) :
    ∃ S : Finset ι, S.card ≤ Γ ∧ ∑ i ∈ S, w i = discreteBudgetMax Γ w := by
  have hne : (Finset.univ.powerset.filter fun T : Finset ι ↦ T.card ≤ Γ).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), Nat.zero_le Γ⟩⟩
  obtain ⟨S, hS, hEq⟩ := Finset.exists_mem_eq_sup' hne fun T : Finset ι ↦ ∑ i ∈ T, w i
  exact ⟨S, (Finset.mem_filter.mp hS).2, hEq.symm⟩

/-- Every subset `S : Finset ι` with `S.card ≤ Γ` has sum at most `discreteBudgetMax Γ w`. -/
theorem sum_le_discreteBudgetMax {Γ : ℕ} {w : ι → ℝ} {S : Finset ι} (hS : S.card ≤ Γ) :
    ∑ i ∈ S, w i ≤ discreteBudgetMax Γ w :=
  Finset.le_sup' (fun T : Finset ι ↦ ∑ i ∈ T, w i)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S), hS⟩)

theorem discreteBudgetMax_le_iff {Γ : ℕ} {w : ι → ℝ} {r : ℝ} :
    discreteBudgetMax Γ w ≤ r ↔ ∀ S : Finset ι, S.card ≤ Γ → ∑ i ∈ S, w i ≤ r :=
  ⟨fun h _ hS ↦ (sum_le_discreteBudgetMax hS).trans h, fun h ↦ by
    obtain ⟨S, hS, hEq⟩ := exists_finset_card_le_eq_discreteBudgetMax Γ w; exact hEq ▸ h S hS⟩

theorem le_discreteBudgetMax_iff {Γ : ℕ} {w : ι → ℝ} {r : ℝ} :
    r ≤ discreteBudgetMax Γ w ↔ ∃ S : Finset ι, S.card ≤ Γ ∧ r ≤ ∑ i ∈ S, w i :=
  ⟨fun hr ↦ by
      obtain ⟨S, hS, hEq⟩ := exists_finset_card_le_eq_discreteBudgetMax Γ w
      exact ⟨S, hS, hEq.symm ▸ hr⟩,
    fun ⟨_, hS, hr⟩ ↦ hr.trans (sum_le_discreteBudgetMax hS)⟩

/-- `discreteBudgetMax Γ w` is the greatest subset sum over `{S : Finset ι | S.card ≤ Γ}`. -/
theorem isGreatest_discreteBudgetMax (Γ : ℕ) (w : ι → ℝ) :
    IsGreatest ((fun S : Finset ι ↦ ∑ i ∈ S, w i) '' {S : Finset ι | S.card ≤ Γ})
      (discreteBudgetMax Γ w) := by
  obtain ⟨S, hS, hEq⟩ := exists_finset_card_le_eq_discreteBudgetMax Γ w
  exact ⟨⟨S, hS, hEq⟩, by rintro _ ⟨T, hT, rfl⟩; exact sum_le_discreteBudgetMax hT⟩

/-- Supremum characterization of `discreteBudgetMax Γ w`. -/
theorem discreteBudgetMax_eq_sSup (Γ : ℕ) (w : ι → ℝ) : discreteBudgetMax Γ w =
    sSup ((fun S : Finset ι ↦ ∑ i ∈ S, w i) '' {S : Finset ι | S.card ≤ Γ}) :=
  (isGreatest_discreteBudgetMax Γ w).csSup_eq.symm

@[simp, grind =]
lemma discreteBudgetMax_zero (w : ι → ℝ) : discreteBudgetMax 0 w = 0 := le_antisymm
  (discreteBudgetMax_le_iff.mpr fun S hS ↦ by
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hS)]; simp)
  (by simpa using sum_le_discreteBudgetMax (Γ := 0) (w := w) (S := ∅) (Nat.zero_le 0))

/-- `discreteBudgetMax Γ w` is always nonnegative (since `∅` is feasible with sum `0`). -/
theorem discreteBudgetMax_nonneg (Γ : ℕ) (w : ι → ℝ) : 0 ≤ discreteBudgetMax Γ w := by
  simpa using sum_le_discreteBudgetMax (Γ := Γ) (w := w) (S := ∅) (Nat.zero_le Γ)

/-- Monotonicity of `discreteBudgetMax` in the integer budget `Γ`. -/
theorem discreteBudgetMax_mono_budget {Γ₁ Γ₂ : ℕ} (h : Γ₁ ≤ Γ₂) (w : ι → ℝ) :
    discreteBudgetMax Γ₁ w ≤ discreteBudgetMax Γ₂ w :=
  discreteBudgetMax_le_iff.mpr fun _ hS ↦ sum_le_discreteBudgetMax (hS.trans h)

/-- Monotonicity of `discreteBudgetMax` in the weight vector `w`. -/
theorem discreteBudgetMax_mono_weight {Γ : ℕ} {w₁ w₂ : ι → ℝ} (h : ∀ i, w₁ i ≤ w₂ i) :
    discreteBudgetMax Γ w₁ ≤ discreteBudgetMax Γ w₂ :=
  discreteBudgetMax_le_iff.mpr fun _ hS ↦
    (Finset.sum_le_sum fun i _ ↦ h i).trans (sum_le_discreteBudgetMax hS)

/-- When `w` is nonnegative and `Fintype.card ι ≤ Γ`, `discreteBudgetMax Γ w` equals `∑ i, w i`. -/
theorem discreteBudgetMax_eq_sum_of_card_le {Γ : ℕ} {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hΓ : Fintype.card ι ≤ Γ) : discreteBudgetMax Γ w = ∑ i : ι, w i :=
  le_antisymm (discreteBudgetMax_le_iff.mpr fun S _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun i _ _ ↦ hw i)
    (sum_le_discreteBudgetMax (by simpa [Finset.card_univ] using hΓ))

private lemma mem_budgetPolytope_indicator [DecidableEq ι] {Γ : ℕ} {S : Finset ι}
    (hS : S.card ≤ Γ) :
    (fun i : ι ↦ if i ∈ S then (1 : ℝ) else 0) ∈ budgetPolytope ι (Γ : ℝ) := by
  rw [mem_budgetPolytope_iff]
  exact ⟨fun _ ↦ by split_ifs <;> norm_num, by simpa using (Nat.cast_le (α := ℝ)).mpr hS⟩

private lemma sum_mul_indicator_eq [DecidableEq ι] {S : Finset ι} (w : ι → ℝ) :
    ∑ i : ι, w i * (if i ∈ S then (1 : ℝ) else 0) = ∑ i ∈ S, w i := by
  calc ∑ i : ι, w i * (if i ∈ S then (1 : ℝ) else 0)
      = ∑ i : ι, if i ∈ S then w i else 0 := Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    _ = ∑ i ∈ S, w i := by simp

/-- Equivalence between discrete budgeted subset maximization and continuous linear maximization
over `budgetPolytope ι (Γ : ℝ)` for any `Γ : ℕ` and arbitrary weight vector `w : ι → ℝ`. -/
theorem discreteBudgetMax_eq_sSup_budgetPolytope (Γ : ℕ) (w : ι → ℝ) :
    discreteBudgetMax Γ w =
      sSup ((fun δ ↦ ∑ i, w i * δ i) '' budgetPolytope ι (Γ : ℝ)) := by
  classical
  obtain ⟨δStar, hδStar_ext, hδStar_max⟩ :=
    exists_mem_extremePoints_budgetPolytope_isGreatest (Nat.cast_nonneg Γ) w
  have hδStar_int : δStar ∈ (budgetPolytope ι ((Γ : ℤ) : ℝ)).extremePoints ℝ := by
    simpa using hδStar_ext
  obtain ⟨hbin, hsum⟩ := mem_extremePoints_budgetPolytope_iff_isBinary_of_int.mp hδStar_int
  let S : Finset ι := Finset.univ.filter fun i ↦ δStar i = 1
  have hbin_ite : ∀ (f : ι → ℝ), (∑ i : ι, f i * δStar i) = ∑ i ∈ S, f i := fun f ↦ by
    calc ∑ i : ι, f i * δStar i = ∑ i : ι, if δStar i = 1 then f i else 0 :=
          Finset.sum_congr rfl fun i _ ↦ by
            rcases (isBinary_iff (δStar i)).mp (hbin i) with h | h <;> simp [h]
      _ = ∑ i ∈ S, f i := by rw [← Finset.sum_filter]
  have hS_le : S.card ≤ Γ := by
    have hScard : (S.card : ℝ) = ∑ i : ι, δStar i := by simpa using (hbin_ite (fun _ ↦ 1)).symm
    have hsum' : ∑ i : ι, δStar i ≤ (Γ : ℝ) := by simpa using hsum
    exact_mod_cast hScard.trans_le hsum'
  obtain ⟨S₀, hS₀_le, hS₀_eq⟩ := exists_finset_card_le_eq_discreteBudgetMax Γ w
  rw [hδStar_max.csSup_eq]
  refine le_antisymm ?_ ((hbin_ite w) ▸ sum_le_discreteBudgetMax hS_le)
  rw [← hS₀_eq, ← sum_mul_indicator_eq w]
  exact hδStar_max.2 ⟨_, mem_budgetPolytope_indicator hS₀_le, rfl⟩

end DiscreteBudgetMax

/-! ### Bertsimas--Sim discrete threshold identity and combinatorial reformulation -/

section ThresholdIdentity

private lemma option_elim_nonneg {ι : Type*} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (k : Option ι) :
    0 ≤ Option.elim k 0 w := by cases k with | none => exact le_rfl | some i => exact hw i

variable {ι : Type*} [Fintype ι]

private lemma discreteBudgetMax_le_of_nonneg_threshold (Γ : ℕ) (w : ι → ℝ) {π : ℝ} (hπ : 0 ≤ π) :
    discreteBudgetMax Γ w ≤ (Γ : ℝ) * π + ∑ j : ι, max 0 (w j - π) := by
  classical
  have hdual : IsBertsimasSimDualFeasible w π (fun j ↦ max 0 (w j - π)) := by
    rw [isBertsimasSimDualFeasible_iff]
    exact ⟨hπ, fun _ ↦ le_max_left _ _, fun j ↦ by linarith [le_max_right 0 (w j - π)]⟩
  obtain ⟨S, hS_le, hS_eq⟩ := exists_finset_card_le_eq_discreteBudgetMax Γ w
  have hweak := bertsimasSim_weak_duality (mem_budgetPolytope_indicator hS_le) hdual
  rwa [sum_mul_indicator_eq, hS_eq] at hweak

/-- Upper bound half of the Bertsimas--Sim discrete threshold identity: every threshold
`Option.elim k 0 w` yields a valid upper bound on `discreteBudgetMax Γ w`. -/
theorem discreteBudgetMax_le_threshold (Γ : ℕ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (k : Option ι) :
    discreteBudgetMax Γ w ≤
      (Γ : ℝ) * Option.elim k 0 w + ∑ j : ι, max 0 (w j - Option.elim k 0 w) :=
  discreteBudgetMax_le_of_nonneg_threshold Γ w (option_elim_nonneg hw k)

/-- Attainment half of the Bertsimas--Sim discrete threshold identity: there exists `k : Option ι`
whose threshold objective equals `discreteBudgetMax Γ w`. -/
theorem exists_threshold_eq_discreteBudgetMax (Γ : ℕ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∃ k : Option ι,
      (Γ : ℝ) * Option.elim k 0 w + ∑ j : ι, max 0 (w j - Option.elim k 0 w) =
        discreteBudgetMax Γ w := by
  classical
  by_cases hcard : Fintype.card ι ≤ Γ
  · exact ⟨none, by simp [discreteBudgetMax_eq_sum_of_card_le hw hcard, hw]⟩
  · have hlt : Γ < Fintype.card ι := Nat.lt_of_not_ge hcard
    let P : Finset (Finset ι) := Finset.univ.powersetCard Γ
    obtain ⟨T₀, hT₀_sub, hT₀_card⟩ := Finset.exists_subset_card_eq
      (by simpa [Finset.card_univ] using hlt.le : Γ ≤ (Finset.univ : Finset ι).card)
    obtain ⟨T, hT_mem, hT_max⟩ := P.exists_max_image (fun S ↦ ∑ i ∈ S, w i)
      ⟨T₀, Finset.mem_powersetCard.mpr ⟨hT₀_sub, hT₀_card⟩⟩
    have hT_card : T.card = Γ := (Finset.mem_powersetCard.mp hT_mem).2
    have hcomp_ne : (Finset.univ \ T).Nonempty := by
      by_contra hbot
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hbot
      have hle : Fintype.card ι ≤ T.card := by
        simpa [Finset.card_univ] using Finset.card_le_card hbot
      omega
    obtain ⟨k, hk_mem, hk_max⟩ := Finset.exists_max_image (Finset.univ \ T) w hcomp_ne
    have hk_not_mem : k ∉ T := (Finset.mem_sdiff.mp hk_mem).2
    refine ⟨some k, le_antisymm ?_ (discreteBudgetMax_le_threshold Γ hw (some k))⟩
    have hterm : ∀ j : ι, max 0 (w j - w k) = if j ∈ T then w j - w k else 0 := fun j ↦ by
      by_cases hjT : j ∈ T
      · simp only [hjT, ↓reduceIte]
        have hk_ne : k ∉ T.erase j := fun h ↦ hk_not_mem (Finset.mem_of_mem_erase h)
        have hT'_card : (insert k (T.erase j)).card = Γ := by
          rw [Finset.card_insert_of_notMem hk_ne, Finset.card_erase_of_mem hjT, hT_card]
          have hpos : 0 < Γ := hT_card ▸ Finset.card_pos.mpr ⟨j, hjT⟩; omega
        have hsum_le := hT_max (insert k (T.erase j))
          (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT'_card⟩)
        rw [Finset.sum_insert hk_ne, ← Finset.add_sum_erase T w hjT] at hsum_le
        exact max_eq_right (sub_nonneg.mpr (by linarith))
      · simp [hjT, hk_max j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjT⟩)]
    have hsum_eq : (Γ : ℝ) * w k + ∑ j : ι, max 0 (w j - w k) = ∑ j ∈ T, w j := by
      rw [← hT_card, Finset.sum_congr rfl fun j _ ↦ hterm j]
      simp [Finset.sum_sub_distrib, nsmul_eq_mul]
    simpa only [Option.elim_some, hsum_eq] using sum_le_discreteBudgetMax hT_card.le

/-- `discreteBudgetMax Γ w` is the least threshold objective over `Option ι` whenever `0 ≤ w`. -/
theorem isLeast_threshold_discreteBudgetMax (Γ : ℕ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    IsLeast (Set.range fun k : Option ι ↦
      (Γ : ℝ) * Option.elim k 0 w + ∑ j : ι, max 0 (w j - Option.elim k 0 w))
      (discreteBudgetMax Γ w) := by
  obtain ⟨k₀, hk₀⟩ := exists_threshold_eq_discreteBudgetMax Γ hw
  exact ⟨⟨k₀, hk₀⟩, by rintro _ ⟨k, rfl⟩; exact discreteBudgetMax_le_threshold Γ hw k⟩

/-- **Bertsimas--Sim discrete threshold identity**: for nonnegative weights `w`,
`discreteBudgetMax Γ w` equals the minimum over `k : Option ι` of
`(Γ : ℝ) * Option.elim k 0 w + ∑ j, max 0 (w j - Option.elim k 0 w)`. -/
theorem discreteBudgetMax_eq_iInf_threshold (Γ : ℕ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    discreteBudgetMax Γ w =
      ⨅ k : Option ι, ((Γ : ℝ) * Option.elim k 0 w + ∑ j : ι, max 0 (w j - Option.elim k 0 w)) :=
  (isLeast_threshold_discreteBudgetMax Γ hw).csInf_eq.symm

/-- Binary-weighted Bertsimas--Sim discrete threshold identity: when `0 ≤ w` and `l` is binary,
the thresholds remain `Option.elim k 0 w` with `l j` factored out of
`max 0 (w j - Option.elim k 0 w)`. -/
theorem discreteBudgetMax_mul_eq_iInf_threshold (Γ : ℕ) {w l : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hl : ∀ i, IsBinary (l i)) :
    discreteBudgetMax Γ (fun i ↦ w i * l i) =
      ⨅ k : Option ι,
        ((Γ : ℝ) * Option.elim k 0 w + ∑ j : ι, max 0 (w j - Option.elim k 0 w) * l j) := by
  let w' : ι → ℝ := fun i ↦ w i * l i
  have hw' : ∀ i, 0 ≤ w' i := fun i ↦ mul_nonneg (hw i) (hl i).nonneg
  have hmax_mul : ∀ {π : ℝ}, 0 ≤ π → ∀ j : ι, max 0 (w' j - π) = max 0 (w j - π) * l j :=
    fun hπ j ↦ by rcases (isBinary_iff (l j)).mp (hl j) with hj | hj <;> simp [w', hj, hπ]
  have hle : ∀ k : Option ι, discreteBudgetMax Γ w' ≤
      (Γ : ℝ) * Option.elim k 0 w + ∑ j : ι, max 0 (w j - Option.elim k 0 w) * l j := fun k ↦ by
    have hπ := option_elim_nonneg hw k
    have hsum : ∑ j : ι, max 0 (w' j - Option.elim k 0 w) =
        ∑ j : ι, max 0 (w j - Option.elim k 0 w) * l j :=
      Finset.sum_congr rfl fun j _ ↦ hmax_mul hπ j
    linarith [discreteBudgetMax_le_of_nonneg_threshold Γ w' hπ, hsum]
  obtain ⟨k₀, hk₀⟩ := exists_threshold_eq_discreteBudgetMax Γ hw'
  let k : Option ι := match k₀ with | none => none | some i => if l i = 1 then some i else none
  have hk_elim : Option.elim k 0 w = Option.elim k₀ 0 w' := by
    cases k₀ with
    | none => simp [k]
    | some i =>
      by_cases hi : l i = 1 <;> [simp [k, w', hi]; simp [k, w', (hl i).eq_zero_of_ne_one hi]]
  have hk_eq : (Γ : ℝ) * Option.elim k 0 w + ∑ j : ι, max 0 (w j - Option.elim k 0 w) * l j =
      discreteBudgetMax Γ w' := by
    rw [Finset.sum_congr rfl fun j _ ↦ by
      rw [← hmax_mul (option_elim_nonneg hw k) j, hk_elim], hk_elim, hk₀]
  have hleast : IsLeast (Set.range fun t : Option ι ↦
      (Γ : ℝ) * Option.elim t 0 w + ∑ j : ι, max 0 (w j - Option.elim t 0 w) * l j)
      (discreteBudgetMax Γ w') := ⟨⟨k, hk_eq⟩, by rintro _ ⟨t, rfl⟩; exact hle t⟩
  exact hleast.csInf_eq.symm

private lemma coe_add_iInf_ereal {β : Sort*} (c : ℝ) (f : β → EReal) :
    (c : EReal) + ⨅ b, f b = ⨅ b, ((c : EReal) + f b) := by
  simpa [sub_eq_add_neg, EReal.coe_neg, add_comm] using (EReal.iInf_sub_coe f (-c)).symm

private lemma coe_add_biInf_ereal {α : Type*} (c : ℝ) (X : Set α) (f : α → EReal) :
    (c : EReal) + ⨅ x ∈ X, f x = ⨅ x ∈ X, ((c : EReal) + f x) := by
  rw [coe_add_iInf_ereal]; exact iInf_congr fun _ ↦ coe_add_iInf_ereal c _

private lemma coe_iInf_finite_ereal {κ : Type*} [Finite κ] [Nonempty κ] (g : κ → ℝ) :
    ((⨅ k : κ, g k : ℝ) : EReal) = ⨅ k : κ, (g k : EReal) := by
  let _ := Fintype.ofFinite κ
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  have hle : ∀ k : κ, g k₀ ≤ g k := fun k ↦ hk₀ ▸ Finset.inf'_le g (Finset.mem_univ k)
  have hleast : IsLeast (Set.range g) (g k₀) :=
    ⟨⟨k₀, rfl⟩, by rintro _ ⟨k, rfl⟩; exact hle k⟩
  have heq : ⨅ k : κ, g k = g k₀ := hleast.csInf_eq
  rw [heq]; exact le_antisymm (le_iInf fun k ↦ EReal.coe_le_coe_iff.mpr (hle k)) (iInf_le _ k₀)

/-- **Combinatorial threshold reformulation in `EReal`**: unconditionally for any feasible set
`X : Set α`, nominal cost `f₀`, nonnegative weights `w`, binary indicator maps `l`, and integer
budget `Γ`, minimax discrete budgeted uncertainty optimization commutes into a finite threshold
minimum over `Option ι`. -/
theorem iInf_add_discreteBudgetMax_eq_iInf {α : Type*} (X : Set α) (f₀ : α → ℝ)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (l : α → ι → ℝ) (hl : ∀ x ∈ X, ∀ i, IsBinary (l x i))
    (Γ : ℕ) :
    ⨅ x ∈ X, ((f₀ x + discreteBudgetMax Γ (fun i ↦ w i * l x i) : ℝ) : EReal) =
      ⨅ k : Option ι, ((Γ : EReal) * ((Option.elim k 0 w : ℝ) : EReal) +
        ⨅ x ∈ X, ((f₀ x + ∑ j : ι, max 0 (w j - Option.elim k 0 w) * l x j : ℝ) : EReal)) := by
  have hstep1 : ⨅ x ∈ X, ((f₀ x + discreteBudgetMax Γ (fun i ↦ w i * l x i) : ℝ) : EReal) =
      ⨅ x ∈ X, ⨅ k : Option ι, (((Γ : ℝ) * Option.elim k 0 w +
        (f₀ x + ∑ j : ι, max 0 (w j - Option.elim k 0 w) * l x j) : ℝ) : EReal) :=
    iInf_congr fun x ↦ iInf_congr fun hx ↦ by
      rw [discreteBudgetMax_mul_eq_iInf_threshold Γ hw (hl x hx), EReal.coe_add,
        coe_iInf_finite_ereal, coe_add_iInf_ereal]
      exact iInf_congr fun k ↦ by rw [← EReal.coe_add]; congr 1; ring
  have hcomm : (⨅ x ∈ X, ⨅ k : Option ι, (((Γ : ℝ) * Option.elim k 0 w +
      (f₀ x + ∑ j : ι, max 0 (w j - Option.elim k 0 w) * l x j) : ℝ) : EReal)) =
      ⨅ k : Option ι, ⨅ x ∈ X, (((Γ : ℝ) * Option.elim k 0 w +
        (f₀ x + ∑ j : ι, max 0 (w j - Option.elim k 0 w) * l x j) : ℝ) : EReal) :=
    le_antisymm (le_iInf fun k ↦ le_iInf₂ fun x hx ↦ (iInf₂_le x hx).trans (iInf_le _ k))
      (le_iInf₂ fun x hx ↦ le_iInf fun k ↦ (iInf_le _ k).trans (iInf₂_le x hx))
  rw [hstep1, hcomm]
  refine iInf_congr fun k ↦ ?_
  rw [← EReal.coe_natCast, ← EReal.coe_mul, coe_add_biInf_ereal]
  exact iInf_congr fun _ ↦ iInf_congr fun _ ↦ (EReal.coe_add _ _).symm

private lemma coe_sInf_eq_biInf_ereal {α : Type*} {X : Set α} (hX : X.Nonempty)
    {f : α → ℝ} (hbdd : BddBelow (f '' X)) :
    ((sInf (f '' X) : ℝ) : EReal) = ⨅ x ∈ X, (f x : EReal) := by
  obtain ⟨x₀, hx₀⟩ := hX; obtain ⟨M, hM⟩ := hbdd
  have hne_top : (⨅ x ∈ X, (f x : EReal)) ≠ ⊤ :=
    (lt_of_le_of_lt (iInf₂_le x₀ hx₀) (EReal.coe_lt_top (f x₀))).ne
  have hne_bot : (⨅ x ∈ X, (f x : EReal)) ≠ ⊥ := fun hbot ↦ EReal.coe_ne_bot M (le_bot_iff.mp
    (hbot ▸ le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hM ⟨x, hx, rfl⟩)))
  have hreal := EReal.coe_toReal hne_top hne_bot
  refine le_antisymm
    (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (csInf_le ⟨M, hM⟩ ⟨x, hx, rfl⟩)) ?_
  rw [← hreal, EReal.coe_le_coe_iff]
  refine le_csInf (Set.Nonempty.image f ⟨x₀, hx₀⟩) ?_
  rintro _ ⟨x, hx, rfl⟩; rw [← EReal.coe_le_coe_iff, hreal]; exact iInf₂_le x hx

/-- Real-valued `sInf` corollary of `iInf_add_discreteBudgetMax_eq_iInf` under nonemptiness and
lower boundedness of the discrete budgeted objective on `X`. -/
theorem sInf_add_discreteBudgetMax_eq_iInf {α : Type*} {X : Set α} (hX : X.Nonempty)
    (f₀ : α → ℝ) {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (l : α → ι → ℝ)
    (hl : ∀ x ∈ X, ∀ i, IsBinary (l x i)) (Γ : ℕ)
    (hbdd : BddBelow ((fun x ↦ f₀ x + discreteBudgetMax Γ (fun i ↦ w i * l x i)) '' X)) :
    sInf ((fun x ↦ f₀ x + discreteBudgetMax Γ (fun i ↦ w i * l x i)) '' X) =
      ⨅ k : Option ι, ((Γ : ℝ) * Option.elim k 0 w +
        sInf ((fun x ↦ f₀ x + ∑ j : ι, max 0 (w j - Option.elim k 0 w) * l x j) '' X)) := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_k : ∀ k : Option ι,
      BddBelow ((fun x ↦ f₀ x + ∑ j : ι, max 0 (w j - Option.elim k 0 w) * l x j) '' X) :=
    fun k ↦ ⟨M - (Γ : ℝ) * Option.elim k 0 w, fun _ ⟨x, hx, hxEq⟩ ↦ by
      subst hxEq; have h1 := hM ⟨x, hx, rfl⟩
      have h2 := (discreteBudgetMax_mul_eq_iInf_threshold Γ hw (hl x hx)) ▸
        ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) k
      linarith⟩
  have hE := iInf_add_discreteBudgetMax_eq_iInf X f₀ hw l hl Γ
  rw [← coe_sInf_eq_biInf_ereal hX ⟨M, hM⟩] at hE
  have hR : ⨅ k : Option ι, ((Γ : EReal) * ((Option.elim k 0 w : ℝ) : EReal) +
      ⨅ x ∈ X, ((f₀ x + ∑ j : ι, max 0 (w j - Option.elim k 0 w) * l x j : ℝ) : EReal)) =
      ((⨅ k : Option ι, ((Γ : ℝ) * Option.elim k 0 w + sInf ((fun x ↦ f₀ x +
        ∑ j : ι, max 0 (w j - Option.elim k 0 w) * l x j) '' X)) : ℝ) : EReal) := by
    rw [coe_iInf_finite_ereal]
    exact iInf_congr fun k ↦ by
      rw [← coe_sInf_eq_biInf_ereal hX (hbdd_k k), ← EReal.coe_natCast, ← EReal.coe_mul,
        ← EReal.coe_add]
  rw [hR] at hE; exact EReal.coe_eq_coe_iff.mp hE

end ThresholdIdentity

/-! ### Lee--Kwon (2014) Step-2 index reduction -/

section LeeKwonReduction

/-- Reduced threshold index set of Lee--Kwon (2014): keeps the dummy index `m` (`w m = 0`) and
indices `k` with `Γ ≤ k < m` and `k - Γ` even. -/
@[expose] def leeKwonIndices (m Γ : ℕ) : Finset (Fin (m + 1)) :=
  Finset.univ.filter fun k : Fin (m + 1) ↦ k.val = m ∨ (Γ ≤ k.val ∧ k.val < m ∧ (k.val - Γ) % 2 = 0)

lemma leeKwonIndices_def (m Γ : ℕ) : leeKwonIndices m Γ = Finset.univ.filter fun k : Fin (m + 1) ↦
    k.val = m ∨ (Γ ≤ k.val ∧ k.val < m ∧ (k.val - Γ) % 2 = 0) := rfl

@[simp, grind =]
lemma mem_leeKwonIndices_iff {m Γ : ℕ} {k : Fin (m + 1)} :
    k ∈ leeKwonIndices m Γ ↔ k.val = m ∨ (Γ ≤ k.val ∧ k.val < m ∧ (k.val - Γ) % 2 = 0) :=
  by simp [leeKwonIndices_def]

/-- The final index `⟨m, Nat.lt_succ_self m⟩` always belongs to `leeKwonIndices m Γ`. -/
theorem last_mem_leeKwonIndices (m Γ : ℕ) :
    ⟨m, Nat.lt_succ_self m⟩ ∈ leeKwonIndices m Γ := by simp [mem_leeKwonIndices_iff]

/-- `leeKwonIndices m Γ` is always nonempty. -/
theorem leeKwonIndices_nonempty (m Γ : ℕ) : (leeKwonIndices m Γ).Nonempty :=
  ⟨⟨m, Nat.lt_succ_self m⟩, last_mem_leeKwonIndices m Γ⟩

/-- Exact cardinality of the Lee--Kwon reduced index set when `Γ ≤ m`:
`(leeKwonIndices m Γ).card = (m - Γ + 1) / 2 + 1`. -/
theorem card_leeKwonIndices {m Γ : ℕ} (hΓm : Γ ≤ m) :
    (leeKwonIndices m Γ).card = (m - Γ + 1) / 2 + 1 := by
  let S : Finset (Fin (m + 1)) :=
    Finset.univ.filter fun k : Fin (m + 1) ↦ Γ ≤ k.val ∧ k.val < m ∧ (k.val - Γ) % 2 = 0
  have hsplit : leeKwonIndices m Γ = insert ⟨m, Nat.lt_succ_self m⟩ S := by
    ext k; simp [mem_leeKwonIndices_iff, Fin.ext_iff, S]
  have hS_card : S.card = (Finset.range ((m - Γ + 1) / 2)).card :=
    Finset.card_bij (fun k _ ↦ (k.val - Γ) / 2)
      (fun k hk ↦ Finset.mem_range.mpr (by simp [S] at hk; omega))
      (fun k₁ hk₁ k₂ hk₂ hEq ↦ Fin.ext (by simp [S] at hk₁ hk₂; omega))
      (fun q hq ↦ ⟨⟨Γ + 2 * q, by rw [Finset.mem_range] at hq; omega⟩,
        (by rw [Finset.mem_range] at hq; simp only [S, Finset.mem_filter, Finset.mem_univ,
          true_and]; exact ⟨by omega, by omega, by omega⟩), by dsimp; omega⟩)
  rw [hsplit, Finset.card_insert_of_notMem (by simp [S]), hS_card, Finset.card_range]

/-- Lee--Kwon `EReal`-valued subproblem objective at threshold index `k : Fin (m + 1)`. -/
@[expose] noncomputable def leeKwonSubproblem {α : Type*} (m : ℕ) (X : Set α) (f₀ : α → ℝ)
    (w : Fin (m + 1) → ℝ) (l : α → Fin m → ℝ) (Γ : ℕ) (k : Fin (m + 1)) : EReal :=
  (Γ : EReal) * (w k : EReal) + ⨅ x ∈ X, ((f₀ x + ∑ i : Fin m,
    (if i.val < k.val then w i.castSucc - w k else 0) * l x i : ℝ) : EReal)

lemma leeKwonSubproblem_def {α : Type*} (m : ℕ) (X : Set α) (f₀ : α → ℝ)
    (w : Fin (m + 1) → ℝ) (l : α → Fin m → ℝ) (Γ : ℕ) (k : Fin (m + 1)) :
    leeKwonSubproblem m X f₀ w l Γ k = (Γ : EReal) * (w k : EReal) + ⨅ x ∈ X, ((f₀ x +
      ∑ i : Fin m, (if i.val < k.val then w i.castSucc - w k else 0) * l x i : ℝ) : EReal) := rfl

/-- Absorption of `(Γ : ℝ) * w k` into the `⨅ x ∈ X` inside `leeKwonSubproblem`. -/
theorem leeKwonSubproblem_eq_iInf {α : Type*} (m : ℕ) (X : Set α) (f₀ : α → ℝ)
    (w : Fin (m + 1) → ℝ) (l : α → Fin m → ℝ) (Γ : ℕ) (k : Fin (m + 1)) :
    leeKwonSubproblem m X f₀ w l Γ k =
      ⨅ x ∈ X, (((Γ : ℝ) * w k + f₀ x +
        ∑ i : Fin m, (if i.val < k.val then w i.castSucc - w k else 0) * l x i : ℝ) : EReal) := by
  rw [leeKwonSubproblem_def, ← EReal.coe_natCast, ← EReal.coe_mul, coe_add_biInf_ereal]
  exact iInf_congr fun _ ↦ iInf_congr fun _ ↦ by rw [← EReal.coe_add]; congr 1; ring

private lemma ite_sub_eq_max_of_antitone {m : ℕ} {w : Fin (m + 1) → ℝ} (hw : Antitone w)
    (i : Fin m) (k : Fin (m + 1)) :
    (if i.val < k.val then w i.castSucc - w k else 0) = max 0 (w i.castSucc - w k) := by
  by_cases hik : i.val < k.val
  · have hle : i.castSucc ≤ k := Fin.le_def.mpr (by simpa [Fin.val_castSucc] using hik.le)
    simp [hik, sub_nonneg.mpr (hw hle)]
  · have hle : k ≤ i.castSucc :=
      Fin.le_def.mpr (by simpa [Fin.val_castSucc] using Nat.le_of_not_lt hik)
    simp [hik, sub_nonpos.mpr (hw hle)]

/-- Under `Antitone w`, the truncated index difference in `leeKwonSubproblem` agrees with
`max 0 (w i.castSucc - w k)`. -/
theorem leeKwonSubproblem_eq_max {α : Type*} (m : ℕ) (X : Set α) (f₀ : α → ℝ)
    {w : Fin (m + 1) → ℝ} (hw : Antitone w) (l : α → Fin m → ℝ) (Γ : ℕ) (k : Fin (m + 1)) :
    leeKwonSubproblem m X f₀ w l Γ k =
      (Γ : EReal) * (w k : EReal) +
        ⨅ x ∈ X, ((f₀ x + ∑ i : Fin m, max 0 (w i.castSucc - w k) * l x i : ℝ) : EReal) := by
  rw [leeKwonSubproblem_def]; congr 1
  refine iInf_congr fun _ ↦ iInf_congr fun _ ↦ ?_
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [ite_sub_eq_max_of_antitone hw i k]

private lemma leeKwon_pointwise_sub {α : Type*} (m : ℕ) (f₀ : α → ℝ)
    (w : Fin (m + 1) → ℝ) (l : α → Fin m → ℝ) (Γ : ℕ) {k : ℕ} (hkm : k < m) (x : α) :
    ((Γ : ℝ) * w ⟨k + 1, by omega⟩ + f₀ x +
      ∑ i : Fin m, (if i.val < k + 1 then w i.castSucc - w ⟨k + 1, by omega⟩ else 0) * l x i) -
    ((Γ : ℝ) * w ⟨k, by omega⟩ + f₀ x +
      ∑ i : Fin m, (if i.val < k then w i.castSucc - w ⟨k, by omega⟩ else 0) * l x i) =
    (w ⟨k, by omega⟩ - w ⟨k + 1, by omega⟩) *
      ((∑ i : Fin m, if i.val < k + 1 then l x i else 0) - (Γ : ℝ)) := by
  have hsum :
      (∑ i : Fin m, (if i.val < k + 1 then w i.castSucc - w ⟨k + 1, by omega⟩ else 0) * l x i) -
      (∑ i : Fin m, (if i.val < k then w i.castSucc - w ⟨k, by omega⟩ else 0) * l x i) =
      (w ⟨k, by omega⟩ - w ⟨k + 1, by omega⟩) *
        ∑ i : Fin m, (if i.val < k + 1 then l x i else 0) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi1 : i.val < k
    · simp only [hi1, Nat.lt_succ_of_lt hi1, ↓reduceIte]; ring
    · by_cases hi2 : i.val = k
      · have hcast : i.castSucc = ⟨k, by omega⟩ := Fin.ext (by simp [Fin.val_castSucc, hi2])
        simp only [hi1, show i.val < k + 1 by omega, ↓reduceIte, hcast]; ring
      · simp [hi1, show ¬ i.val < k + 1 by omega]
  linarith

private lemma sum_ite_lt_succ_le_of_binary {m k : ℕ} {v : Fin m → ℝ} (hv : ∀ i, IsBinary (v i)) :
    (∑ i : Fin m, if i.val < k + 1 then v i else 0) ≤ (k + 1 : ℝ) := by
  have hcard : (Finset.univ.filter fun i : Fin m ↦ i.val < k + 1).card ≤
      (Finset.range (k + 1)).card :=
    Finset.card_le_card_of_injOn Fin.val
      (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2) fun _ _ _ _ h ↦ Fin.ext h
  rw [Finset.card_range] at hcard
  calc ∑ i : Fin m, (if i.val < k + 1 then v i else 0)
      ≤ ∑ i : Fin m, (if i.val < k + 1 then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ ↦ by split_ifs <;> [exact (hv i).le_one; exact le_rfl]
    _ = ((Finset.univ.filter fun i : Fin m ↦ i.val < k + 1).card : ℝ) := by simp
    _ ≤ (k + 1 : ℝ) := by exact_mod_cast hcard

/-- **Lee--Kwon Step 1**: for `k < Γ` and `k < m`, advancing from `k` to `k + 1` never increases the
subproblem objective `leeKwonSubproblem`. -/
theorem leeKwonSubproblem_succ_le_of_lt_budget {α : Type*} (m : ℕ) (X : Set α) (f₀ : α → ℝ)
    {w : Fin (m + 1) → ℝ} (hw : Antitone w) (l : α → Fin m → ℝ)
    (hl : ∀ x ∈ X, ∀ i, IsBinary (l x i)) {Γ k : ℕ} (hkΓ : k < Γ) (hkm : k < m) :
    leeKwonSubproblem m X f₀ w l Γ ⟨k + 1, by omega⟩ ≤
      leeKwonSubproblem m X f₀ w l Γ ⟨k, by omega⟩ := by
  rw [leeKwonSubproblem_eq_iInf, leeKwonSubproblem_eq_iInf]
  refine le_iInf₂ fun x hx ↦ (iInf₂_le x hx).trans (EReal.coe_le_coe_iff.mpr ?_)
  have hdiff := leeKwon_pointwise_sub m f₀ w l Γ hkm x
  have hk1 : (k : ℝ) + 1 ≤ (Γ : ℝ) := by exact_mod_cast (hkΓ : k + 1 ≤ Γ)
  have hsum_le : (∑ i : Fin m, if i.val < k + 1 then l x i else 0) ≤ (Γ : ℝ) :=
    (sum_ite_lt_succ_le_of_binary (hl x hx)).trans hk1
  have hnonpos := mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr (hw (by simp [Fin.le_def]) : w ⟨k + 1, by omega⟩ ≤ w ⟨k, by omega⟩))
    (sub_nonpos.mpr hsum_le)
  linarith

/-- **Lee--Kwon Step 2**: for every interior index `1 ≤ k < m`, the smaller of the two neighboring
subproblems `k - 1` and `k + 1` is at most `leeKwonSubproblem` at `k`. -/
theorem min_leeKwonSubproblem_pred_succ_le {α : Type*} (m : ℕ) (X : Set α) (f₀ : α → ℝ)
    {w : Fin (m + 1) → ℝ} (hw : Antitone w) (l : α → Fin m → ℝ)
    (hl : ∀ x ∈ X, ∀ i, IsBinary (l x i)) (Γ : ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    min (leeKwonSubproblem m X f₀ w l Γ ⟨k - 1, by omega⟩)
        (leeKwonSubproblem m X f₀ w l Γ ⟨k + 1, by omega⟩) ≤
      leeKwonSubproblem m X f₀ w l Γ ⟨k, by omega⟩ := by
  classical
  obtain ⟨k', hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one] at hk_eq; subst hk_eq
  rw [leeKwonSubproblem_eq_iInf, leeKwonSubproblem_eq_iInf, leeKwonSubproblem_eq_iInf]
  refine le_iInf₂ fun x hx ↦ ?_
  let N : ℕ := (Finset.univ.filter fun i : Fin m ↦ i.val < k' + 1 ∧ l x i = 1).card
  have hsum_k : (∑ i : Fin m, if i.val < k' + 1 then l x i else 0) = (N : ℝ) := by
    calc ∑ i : Fin m, (if i.val < k' + 1 then l x i else 0)
        = ∑ i : Fin m, if i.val < k' + 1 ∧ l x i = 1 then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun i _ ↦ by
              rcases (isBinary_iff (l x i)).mp (hl x hx i) with h | h <;>
                by_cases hi : i.val < k' + 1 <;> simp [h, hi]
      _ = (N : ℝ) := by simp [N]
  have hsum_succ : (∑ i : Fin m, if i.val < k' + 1 + 1 then l x i else 0) =
      (N : ℝ) + l x ⟨k' + 1, hkm⟩ := by
    calc ∑ i : Fin m, (if i.val < k' + 1 + 1 then l x i else 0)
        = ∑ i : Fin m, ((if i.val < k' + 1 then l x i else 0) +
            (if i = ⟨k' + 1, hkm⟩ then l x i else 0)) :=
          Finset.sum_congr rfl fun i _ ↦ by
            by_cases hi1 : i.val < k' + 1
            · simp [hi1, Nat.lt_succ_of_lt hi1,
                show i ≠ ⟨k' + 1, hkm⟩ from fun h ↦ by simp [h] at hi1]
            · by_cases hi2 : i = ⟨k' + 1, hkm⟩
              · subst hi2; simp
              · have hne : i.val ≠ k' + 1 := fun h ↦ hi2 (Fin.ext h)
                simp [hi1, hi2, show ¬ i.val < k' + 1 + 1 by omega]
      _ = (N : ℝ) + l x ⟨k' + 1, hkm⟩ := by rw [Finset.sum_add_distrib, hsum_k]; simp
  rcases lt_or_ge N Γ with hNlt | hNge
  · refine (min_le_right _ _).trans ((iInf₂_le x hx).trans (EReal.coe_le_coe_iff.mpr ?_))
    have hdiff := leeKwon_pointwise_sub m f₀ w l Γ hkm x
    have hsum_le : (∑ i : Fin m, if i.val < k' + 1 + 1 then l x i else 0) ≤ (Γ : ℝ) := by
      rw [hsum_succ]; linarith [(hl x hx ⟨k' + 1, hkm⟩).le_one,
        (by exact_mod_cast (hNlt : N + 1 ≤ Γ) : (N : ℝ) + 1 ≤ (Γ : ℝ))]
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (hw (by simp [Fin.le_def]) : w ⟨k' + 1 + 1, by omega⟩ ≤ w ⟨k' + 1, by omega⟩))
      (sub_nonpos.mpr hsum_le)
    linarith
  · refine (min_le_left _ _).trans ((iInf₂_le x hx).trans (EReal.coe_le_coe_iff.mpr ?_))
    have hdiff := leeKwon_pointwise_sub m f₀ w l Γ (k := k') (by omega) x
    have hnonneg := mul_nonneg
      (sub_nonneg.mpr (hw (by simp [Fin.le_def]) : w ⟨k' + 1, by omega⟩ ≤ w ⟨k', by omega⟩))
      (sub_nonneg.mpr (by rw [hsum_k]; exact_mod_cast hNge :
        (Γ : ℝ) ≤ ∑ i : Fin m, if i.val < k' + 1 then l x i else 0))
    have hk1' : (⟨k' + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨k', by omega⟩ := Fin.ext (by simp)
    rw [hk1']; linarith

/-- **Lee--Kwon Step 3 (threshold lower bound)**: whenever `0 ≤ f₀` on `X`, `Antitone w`, and `l`
is binary on `X`, every subproblem `leeKwonSubproblem` at index `k` is bounded below by
`((Γ : ℝ) * w k : EReal)`. -/
theorem coe_mul_le_leeKwonSubproblem {α : Type*} (m : ℕ) {X : Set α} {f₀ : α → ℝ}
    (hf₀ : ∀ x ∈ X, 0 ≤ f₀ x) {w : Fin (m + 1) → ℝ} (hw : Antitone w)
    {l : α → Fin m → ℝ} (hl : ∀ x ∈ X, ∀ i, IsBinary (l x i)) (Γ : ℕ) (k : Fin (m + 1)) :
    ((Γ : ℝ) * w k : EReal) ≤ leeKwonSubproblem m X f₀ w l Γ k := by
  rw [leeKwonSubproblem_eq_iInf]
  refine le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr ?_
  have hsum_nonneg : 0 ≤ ∑ i : Fin m, (if i.val < k.val then w i.castSucc - w k else 0) * l x i :=
    Finset.sum_nonneg fun i _ ↦ by
      rw [ite_sub_eq_max_of_antitone hw i k]
      exact mul_nonneg (le_max_left _ _) (hl x hx i).nonneg
  linarith [hf₀ x hx]

private lemma leeKwonSubproblem_congr {α : Type*} {m : ℕ} {X : Set α} {f₀ : α → ℝ}
    {w : Fin (m + 1) → ℝ} {l : α → Fin m → ℝ} {Γ : ℕ} {k₁ k₂ : Fin (m + 1)}
    (h : k₁.val = k₂.val) :
    leeKwonSubproblem m X f₀ w l Γ k₁ = leeKwonSubproblem m X f₀ w l Γ k₂ := by
  cases Fin.ext h; rfl

private lemma leeKwon_step1_le {α : Type*} (m : ℕ) (X : Set α) (f₀ : α → ℝ)
    {w : Fin (m + 1) → ℝ} (hw : Antitone w) (l : α → Fin m → ℝ)
    (hl : ∀ x ∈ X, ∀ i, IsBinary (l x i)) (Γ : ℕ) (j : Fin (m + 1)) (hjΓ : j.val ≤ Γ)
    (hj_mem : j ∈ leeKwonIndices m Γ) :
    ∀ d : ℕ, ∀ k : Fin (m + 1), k.val + d = j.val →
      ⨅ r ∈ leeKwonIndices m Γ, leeKwonSubproblem m X f₀ w l Γ r ≤
        leeKwonSubproblem m X f₀ w l Γ k := by
  intro d; induction d with
  | zero => intro k hk; cases Fin.ext hk; exact iInf₂_le j hj_mem
  | succ d ih =>
    intro k hk
    have hkΓ : k.val < Γ := by omega
    have hkm : k.val < m := by have := j.isLt; omega
    let k1 : Fin (m + 1) := ⟨k.val + 1, by omega⟩
    have h1 := ih k1 (by dsimp [k1]; omega)
    have h2 := leeKwonSubproblem_succ_le_of_lt_budget m X f₀ hw l hl hkΓ hkm
    exact h1.trans ((le_of_eq (leeKwonSubproblem_congr rfl)).trans
      (h2.trans (le_of_eq (leeKwonSubproblem_congr rfl))))

/-- Exact reduction of the threshold index set from `Fin (m + 1)` to `leeKwonIndices m Γ`. -/
theorem iInf_leeKwonIndices_eq_iInf {α : Type*} (m : ℕ) (X : Set α) (f₀ : α → ℝ)
    {w : Fin (m + 1) → ℝ} (hw : Antitone w)
    {l : α → Fin m → ℝ} (hl : ∀ x ∈ X, ∀ i, IsBinary (l x i)) (Γ : ℕ) :
    ⨅ k ∈ leeKwonIndices m Γ, leeKwonSubproblem m X f₀ w l Γ k =
      ⨅ k : Fin (m + 1), leeKwonSubproblem m X f₀ w l Γ k := by
  refine le_antisymm (le_iInf fun k ↦ ?_) (le_iInf₂ fun k _ ↦ iInf_le _ k)
  by_cases hk : k ∈ leeKwonIndices m Γ
  · exact iInf₂_le k hk
  · have hk_lt_m : k.val < m := by
      have hne : k.val ≠ m := fun heq ↦ hk (mem_leeKwonIndices_iff.mpr (Or.inl heq))
      omega
    by_cases hkΓ : k.val < Γ
    · by_cases hmΓ : m ≤ Γ
      · exact leeKwon_step1_le m X f₀ hw l hl Γ ⟨m, Nat.lt_succ_self m⟩ hmΓ
          (last_mem_leeKwonIndices m Γ) (m - k.val) k (by dsimp; omega)
      · have hΓ_lt : Γ < m := Nat.lt_of_not_ge hmΓ
        exact leeKwon_step1_le m X f₀ hw l hl Γ ⟨Γ, by omega⟩ le_rfl
          (mem_leeKwonIndices_iff.mpr (Or.inr ⟨le_rfl, hΓ_lt, by simp⟩)) (Γ - k.val) k
          (by dsimp; omega)
    · have hkΓ_ge : Γ ≤ k.val := Nat.le_of_not_lt hkΓ
      have hodd : (k.val - Γ) % 2 = 1 := by
        have hne : (k.val - Γ) % 2 ≠ 0 := fun hev ↦
          hk (mem_leeKwonIndices_iff.mpr (Or.inr ⟨hkΓ_ge, hk_lt_m, hev⟩))
        omega
      have hk_gt : Γ < k.val := by
        rcases eq_or_lt_of_le hkΓ_ge with heq | hlt
        · rw [← heq] at hodd; simp at hodd
        · exact hlt
      let kPred : Fin (m + 1) := ⟨k.val - 1, by omega⟩
      let kSucc : Fin (m + 1) := ⟨k.val + 1, by omega⟩
      have hpred : kPred ∈ leeKwonIndices m Γ := by
        rw [mem_leeKwonIndices_iff]; right; dsimp [kPred]; omega
      have hsucc : kSucc ∈ leeKwonIndices m Γ := by
        rw [mem_leeKwonIndices_iff]
        by_cases hkm1 : k.val + 1 = m
        · left; dsimp [kSucc]; exact hkm1
        · right; dsimp [kSucc]; omega
      have hmin : min (leeKwonSubproblem m X f₀ w l Γ kPred)
          (leeKwonSubproblem m X f₀ w l Γ kSucc) ≤ leeKwonSubproblem m X f₀ w l Γ k := by
        have h := min_leeKwonSubproblem_pred_succ_le m X f₀ hw l hl Γ (by omega) hk_lt_m
        rw [leeKwonSubproblem_congr (k₂ := kPred) rfl, leeKwonSubproblem_congr (k₂ := kSucc) rfl,
          leeKwonSubproblem_congr (k₂ := k) rfl] at h
        exact h
      exact (le_min (iInf₂_le kPred hpred) (iInf₂_le kSucc hsucc)).trans hmin

/-- Equivalence between `Fin (m + 1)` threshold minimization in `leeKwonSubproblem` and
combinatorial discrete budgeted uncertainty optimization. -/
theorem iInf_fin_leeKwonSubproblem_eq {α : Type*} (m : ℕ) (X : Set α) (f₀ : α → ℝ)
    {w : Fin (m + 1) → ℝ} (hw : Antitone w) (hwm : w ⟨m, Nat.lt_succ_self m⟩ = 0)
    {l : α → Fin m → ℝ} (hl : ∀ x ∈ X, ∀ i, IsBinary (l x i)) (Γ : ℕ) :
    ⨅ k : Fin (m + 1), leeKwonSubproblem m X f₀ w l Γ k =
      ⨅ x ∈ X, ((f₀ x + discreteBudgetMax Γ (fun i ↦ w i.castSucc * l x i) : ℝ) : EReal) := by
  let w' : Fin m → ℝ := fun i ↦ w i.castSucc
  have hw' : ∀ i : Fin m, 0 ≤ w' i := fun i ↦ by
    simpa [w', hwm] using hw (show i.castSucc ≤ ⟨m, Nat.lt_succ_self m⟩ by
      simp [Fin.le_def, Fin.val_castSucc, i.isLt.le])
  let e : Option (Fin m) ≃ Fin (m + 1) :=
    { toFun := fun k ↦ match k with | none => ⟨m, Nat.lt_succ_self m⟩ | some i => i.castSucc
      invFun := fun k ↦ if hk : k.val < m then some ⟨k.val, hk⟩ else none
      left_inv := fun k ↦ by cases k <;> simp [Fin.val_castSucc]
      right_inv := fun k ↦ by
        by_cases hk : k.val < m
        · simp [hk]
        · have hkm : k.val = m := by omega
          simp only [hk, ↓reduceDIte]
          exact Fin.ext hkm.symm }
  rw [iInf_add_discreteBudgetMax_eq_iInf X f₀ hw' l hl Γ]
  symm
  calc ⨅ k : Option (Fin m), ((Γ : EReal) * ((Option.elim k 0 w' : ℝ) : EReal) +
        ⨅ x ∈ X, ((f₀ x + ∑ j : Fin m, max 0 (w' j - Option.elim k 0 w') * l x j : ℝ) : EReal))
      = ⨅ k : Option (Fin m), leeKwonSubproblem m X f₀ w l Γ (e k) := iInf_congr fun k ↦ by
          have helim : Option.elim k 0 w' = w (e k) := by cases k <;> simp [e, hwm, w']
          rw [helim, leeKwonSubproblem_eq_max m X f₀ hw l Γ (e k)]
    _ = ⨅ k : Fin (m + 1), leeKwonSubproblem m X f₀ w l Γ k := Equiv.iInf_comp e

/-- **Main Lee--Kwon (2014) reduction theorem**: under `Antitone w`, `w ⟨m, ...⟩ = 0`, and binary
indicators `l`, minimizing `leeKwonSubproblem` over the reduced index set `leeKwonIndices m Γ`
equals the exact `EReal` discrete budgeted uncertainty infimum. -/
theorem iInf_leeKwonSubproblem_eq {α : Type*} (m : ℕ) (X : Set α) (f₀ : α → ℝ)
    {w : Fin (m + 1) → ℝ} (hw : Antitone w) (hwm : w ⟨m, Nat.lt_succ_self m⟩ = 0)
    {l : α → Fin m → ℝ} (hl : ∀ x ∈ X, ∀ i, IsBinary (l x i)) (Γ : ℕ) :
    ⨅ k ∈ leeKwonIndices m Γ, leeKwonSubproblem m X f₀ w l Γ k =
      ⨅ x ∈ X, ((f₀ x + discreteBudgetMax Γ (fun i ↦ w i.castSucc * l x i) : ℝ) : EReal) :=
  (iInf_leeKwonIndices_eq_iInf m X f₀ hw hl Γ).trans
    (iInf_fin_leeKwonSubproblem_eq m X f₀ hw hwm hl Γ)

private lemma exists_mem_eq_biInf_of_nonempty {β : Type*} {S : Finset β} (hS : S.Nonempty)
    (f : β → EReal) : ∃ j ∈ S, f j = ⨅ i ∈ S, f i := by
  obtain ⟨j, hj, hEq⟩ := Finset.exists_mem_eq_inf' hS f
  exact ⟨j, hj, hEq.symm.trans (le_antisymm (le_iInf₂ fun i hi ↦ Finset.inf'_le f hi)
    (Finset.le_inf' hS f fun i hi ↦ iInf₂_le i hi))⟩

/-- **Lee--Kwon Step-3 sharp pruning theorem**: whenever `0 ≤ f₀` on `X`, `Antitone w`, `l` is
binary on `X`, and some subproblem `k` achieves
`leeKwonSubproblem ... k < ((Γ : ℝ) * w l₀ : EReal)`, all reduced indices `j ≤ l₀` are strictly
suboptimal and can be pruned without changing the infimum over `leeKwonIndices m Γ`. -/
theorem iInf_leeKwonSubproblem_gt_eq_of_lt {α : Type*} (m : ℕ) {X : Set α} {f₀ : α → ℝ}
    (hf₀ : ∀ x ∈ X, 0 ≤ f₀ x) {w : Fin (m + 1) → ℝ} (hw : Antitone w)
    {l : α → Fin m → ℝ} (hl : ∀ x ∈ X, ∀ i, IsBinary (l x i)) {Γ : ℕ} {k l₀ : Fin (m + 1)}
    (hlt : leeKwonSubproblem m X f₀ w l Γ k < ((Γ : ℝ) * w l₀ : EReal)) :
    ((leeKwonIndices m Γ).filter fun j ↦ l₀ < j).Nonempty ∧
      ⨅ j ∈ (leeKwonIndices m Γ).filter fun j ↦ l₀ < j, leeKwonSubproblem m X f₀ w l Γ j =
        ⨅ j ∈ leeKwonIndices m Γ, leeKwonSubproblem m X f₀ w l Γ j := by
  have hle_of_le : ∀ j : Fin (m + 1), j ≤ l₀ →
      ((Γ : ℝ) * w l₀ : EReal) ≤ leeKwonSubproblem m X f₀ w l Γ j := fun j hj ↦
    (EReal.coe_le_coe_iff.mpr (mul_le_mul_of_nonneg_left (hw hj) (Nat.cast_nonneg Γ))).trans
      (coe_mul_le_leeKwonSubproblem m hf₀ hw hl Γ j)
  have hlast_gt : l₀ < ⟨m, Nat.lt_succ_self m⟩ := lt_of_lt_of_le (lt_of_not_ge fun hle ↦
      (lt_of_lt_of_le hlt (hle_of_le k hle)).false) (Fin.le_def.mpr (Nat.le_of_lt_succ k.isLt))
  refine ⟨⟨⟨m, Nat.lt_succ_self m⟩, Finset.mem_filter.mpr ⟨last_mem_leeKwonIndices m Γ, hlast_gt⟩⟩,
    le_antisymm ?_ (le_iInf₂ fun j hj ↦ iInf₂_le j (Finset.mem_filter.mp hj).1)⟩
  obtain ⟨jStar, hjStar_mem, hjStar_eq⟩ :=
    exists_mem_eq_biInf_of_nonempty (leeKwonIndices_nonempty m Γ) (leeKwonSubproblem m X f₀ w l Γ)
  have hjStar_lt : leeKwonSubproblem m X f₀ w l Γ jStar < ((Γ : ℝ) * w l₀ : EReal) :=
    (hjStar_eq ▸ (iInf_leeKwonIndices_eq_iInf m X f₀ hw hl Γ).le.trans (iInf_le _ k)).trans_lt hlt
  have hjStar_gt : l₀ < jStar := lt_of_not_ge fun hle ↦
    (lt_of_lt_of_le hjStar_lt (hle_of_le jStar hle)).false
  rw [← hjStar_eq]; exact iInf₂_le jStar (Finset.mem_filter.mpr ⟨hjStar_mem, hjStar_gt⟩)

end LeeKwonReduction

/-! ### Non-vacuity and sharpness witnesses -/

section DiscreteWitnesses

private lemma discreteBudgetMax_one_eq_max {ι : Type*} [Fintype ι] {w : ι → ℝ} {i₀ : ι}
    (hmax : ∀ i : ι, w i ≤ w i₀) (hnonneg : 0 ≤ w i₀) : discreteBudgetMax 1 w = w i₀ := by
  refine le_antisymm (discreteBudgetMax_le_iff.mpr fun S hS ↦ ?_)
    (by simpa using sum_le_discreteBudgetMax (Γ := 1) (w := w) (S := {i₀}) (by simp))
  rw [Finset.card_le_one] at hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simpa using hnonneg
  · rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨ha, fun b hb ↦ hS b hb a ha⟩,
      Finset.sum_singleton]; exact hmax a

private lemma unit_biInf_eq {f : Unit → ℝ} {r : ℝ} (h : f () = r) :
    (⨅ x ∈ (Set.univ : Set Unit), (f x : EReal)) = (r : EReal) :=
  le_antisymm ((iInf₂_le () (Set.mem_univ ())).trans (EReal.coe_le_coe_iff.mpr h.le))
    (le_iInf₂ fun _ _ ↦ EReal.coe_le_coe_iff.mpr h.symm.le)

private lemma fin2_biInf_eq {f : Fin 2 → ℝ} {r : ℝ} (h1 : f 1 = r) (h0 : r ≤ f 0) :
    (⨅ x ∈ (Set.univ : Set (Fin 2)), (f x : EReal)) = (r : EReal) :=
  le_antisymm ((iInf₂_le (1 : Fin 2) (Set.mem_univ _)).trans (EReal.coe_le_coe_iff.mpr h1.le))
    (le_iInf₂ fun x _ ↦ EReal.coe_le_coe_iff.mpr (by fin_cases x <;> [exact h0; exact h1.ge]))

/-- Positive non-vacuity witness on `Fin 4` with `Γ = 1`: verifies `card_leeKwonIndices = 3`,
the discrete threshold reformulation, the Lee--Kwon index-set reduction (all equal to `6`),
and sharp pruning dropping `l₀ = 1` (`Z(3) = 6 < 7 = 1 * w 1`). -/
private theorem fin4_leeKwon_and_discreteBudgetMax_witness :
    let w : Fin 5 → ℝ := ![8, 7, 3, 1, 0]
    let f₀ : Fin 2 → ℝ := ![0, 3]
    let l : Fin 2 → Fin 4 → ℝ := ![![1, 1, 0, 0], ![0, 0, 1, 1]]
    Antitone w ∧ w ⟨4, Nat.lt_succ_self 4⟩ = 0 ∧
      (∀ x ∈ (Set.univ : Set (Fin 2)), ∀ i, IsBinary (l x i)) ∧
      (leeKwonIndices 4 1).card = 3 ∧
      (⨅ x ∈ (Set.univ : Set (Fin 2)),
        ((f₀ x + discreteBudgetMax 1 (fun i ↦ w i.castSucc * l x i) : ℝ) : EReal)) = (6 : EReal) ∧
      (⨅ k ∈ leeKwonIndices 4 1, leeKwonSubproblem 4 Set.univ f₀ w l 1 k) = (6 : EReal) ∧
      leeKwonSubproblem 4 (Set.univ : Set (Fin 2)) f₀ w l 1 3 < ((1 : ℝ) * w 1 : EReal) ∧
      (⨅ j ∈ (leeKwonIndices 4 1).filter (1 < ·),
        leeKwonSubproblem 4 (Set.univ : Set (Fin 2)) f₀ w l 1 j) = (6 : EReal) := by
  intro w f₀ l
  have hw : Antitone w := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num [w]
  have hwm : w ⟨4, Nat.lt_succ_self 4⟩ = 0 := by norm_num [w]
  have hf₀ : ∀ x ∈ (Set.univ : Set (Fin 2)), 0 ≤ f₀ x := fun x _ ↦ by fin_cases x <;> norm_num [f₀]
  have hl : ∀ x ∈ (Set.univ : Set (Fin 2)), ∀ i : Fin 4, IsBinary (l x i) := fun x _ i ↦ by
    fin_cases x <;> fin_cases i <;> simp [l]
  have hcard : (leeKwonIndices 4 1).card = 3 := by
    simpa using card_leeKwonIndices (m := 4) (by decide)
  have hdisc0 : discreteBudgetMax 1 (fun i : Fin 4 ↦ w i.castSucc * l 0 i) = 8 := by
    simpa [w, l] using discreteBudgetMax_one_eq_max (w := fun i : Fin 4 ↦ w i.castSucc * l 0 i)
      (i₀ := 0) (fun i ↦ by fin_cases i <;> norm_num [w, l]) (by norm_num [w, l])
  have hdisc1 : discreteBudgetMax 1 (fun i : Fin 4 ↦ w i.castSucc * l 1 i) = 3 := by
    simpa [w, l] using discreteBudgetMax_one_eq_max (w := fun i : Fin 4 ↦ w i.castSucc * l 1 i)
      (i₀ := 2) (fun i ↦ by fin_cases i <;> norm_num [w, l]) (by norm_num [w, l])
  have hobj : (⨅ x ∈ (Set.univ : Set (Fin 2)),
      ((f₀ x + discreteBudgetMax 1 (fun i ↦ w i.castSucc * l x i) : ℝ) : EReal)) = (6 : EReal) :=
    fin2_biInf_eq (by rw [hdisc1]; norm_num [f₀]) (by rw [hdisc0]; norm_num [f₀])
  have hred := (iInf_leeKwonSubproblem_eq 4 Set.univ f₀ hw hwm hl 1).trans hobj
  have hz3 : leeKwonSubproblem 4 (Set.univ : Set (Fin 2)) f₀ w l 1 3 = (6 : EReal) :=
    (leeKwonSubproblem_eq_iInf 4 Set.univ f₀ w l 1 3).trans
      (fin2_biInf_eq (by simp [Fin.sum_univ_four, f₀, w, l]; norm_num)
        (by simp [Fin.sum_univ_four, f₀, w, l]; norm_num))
  have hlt : leeKwonSubproblem 4 (Set.univ : Set (Fin 2)) f₀ w l 1 3 < ((1 : ℝ) * w 1 : EReal) :=
    hz3 ▸ EReal.coe_lt_coe_iff.mpr (by norm_num [w])
  exact ⟨hw, hwm, hl, hcard, hobj, hred, hlt,
    (iInf_leeKwonSubproblem_gt_eq_of_lt 4 hf₀ hw hl (by simpa using hlt)).2.trans hred⟩

/-- Sharpness of `0 ≤ w i` in `discreteBudgetMax_eq_iInf_threshold`: on `Fin 1` with `Γ = 1` and
negative weight `w 0 = -1`, `discreteBudgetMax 1 w = 0` whereas the threshold infimum is `-1`. -/
private theorem discreteBudgetMax_threshold_fails_of_neg_weight_witness :
    let w : Fin 1 → ℝ := fun _ ↦ -1
    discreteBudgetMax 1 w = 0 ∧ (⨅ k : Option (Fin 1),
      ((1 : ℝ) * Option.elim k 0 w + ∑ j : Fin 1, max 0 (w j - Option.elim k 0 w))) = -1 ∧
      discreteBudgetMax 1 w ≠ ⨅ k : Option (Fin 1),
        ((1 : ℝ) * Option.elim k 0 w + ∑ j : Fin 1, max 0 (w j - Option.elim k 0 w)) := by
  intro w
  have hmax : discreteBudgetMax 1 w = 0 := le_antisymm
    (discreteBudgetMax_le_iff.mpr fun _ _ ↦ Finset.sum_nonpos fun _ _ ↦ by norm_num [w])
    (discreteBudgetMax_nonneg 1 w)
  have hinf : (⨅ k : Option (Fin 1),
      ((1 : ℝ) * Option.elim k 0 w + ∑ j : Fin 1, max 0 (w j - Option.elim k 0 w))) = -1 := by
    refine IsLeast.csInf_eq ⟨⟨some 0, by simp [w]⟩, fun _ ⟨k, hk⟩ ↦ ?_⟩
    subst hk; cases k with | none => norm_num [w] | some i => fin_cases i; norm_num [w]
  exact ⟨hmax, hinf, by rw [hmax, hinf]; norm_num⟩

/-- Sharpness of adding `(Γ : EReal) * (w k : EReal)` in `iInf_leeKwonSubproblem_gt_eq_of_lt`:
on `m = 2`, `Γ = 1`, `w = ![5, 4, 0]`, `l _ = ![1, 1]`, the inner infimum at `l₀ = 1` is
`1 < 4 = 1 * w 1`, yet `l₀ = 1` is the unique minimizer (`Z(1) = 5` vs `Z(2) = 9`), so pruning
`j ≤ 1` strictly changes the infimum from `5` to `9`. -/
private theorem leeKwon_inner_pruning_unsound_witness :
    let w : Fin 3 → ℝ := ![5, 4, 0]
    let f₀ : Unit → ℝ := fun _ ↦ 0
    let l : Unit → Fin 2 → ℝ := fun _ ↦ ![1, 1]
    let l₀ : Fin 3 := 1
    l₀ ∈ leeKwonIndices 2 1 ∧ Antitone w ∧ w ⟨2, Nat.lt_succ_self 2⟩ = 0 ∧
      (∀ x ∈ (Set.univ : Set Unit), 0 ≤ f₀ x ∧ ∀ i, IsBinary (l x i)) ∧
      (⨅ x ∈ (Set.univ : Set Unit), ((f₀ x + ∑ i : Fin 2,
        (if i.val < l₀.val then w i.castSucc - w l₀ else 0) * l x i : ℝ) : EReal)) <
        ((1 : ℝ) * w l₀ : EReal) ∧
      (⨅ j ∈ (leeKwonIndices 2 1).filter (l₀ < ·),
        leeKwonSubproblem 2 (Set.univ : Set Unit) f₀ w l 1 j) = (9 : EReal) ∧
      (⨅ j ∈ leeKwonIndices 2 1, leeKwonSubproblem 2 Set.univ f₀ w l 1 j) = (5 : EReal) ∧
      (⨅ j ∈ (leeKwonIndices 2 1).filter (l₀ < ·),
        leeKwonSubproblem 2 (Set.univ : Set Unit) f₀ w l 1 j) ≠
      (⨅ j ∈ leeKwonIndices 2 1, leeKwonSubproblem 2 (Set.univ : Set Unit) f₀ w l 1 j) := by
  intro w f₀ l l₀
  have hl₀ : l₀ ∈ leeKwonIndices 2 1 := by simp [l₀, mem_leeKwonIndices_iff]
  have hw : Antitone w := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> norm_num [w]
  have hwm : w ⟨2, Nat.lt_succ_self 2⟩ = 0 := by norm_num [w]
  have hf₀l : ∀ x ∈ (Set.univ : Set Unit), 0 ≤ f₀ x ∧ ∀ i : Fin 2, IsBinary (l x i) := fun _ _ ↦
    ⟨le_rfl, fun i ↦ by fin_cases i <;> simp [l]⟩
  have hinner : (⨅ x ∈ (Set.univ : Set Unit), ((f₀ x + ∑ i : Fin 2,
      (if i.val < l₀.val then w i.castSucc - w l₀ else 0) * l x i : ℝ) : EReal)) <
      ((1 : ℝ) * w l₀ : EReal) := by
    rw [unit_biInf_eq (r := 1) (by simp [f₀, w, l, l₀]; norm_num)]
    exact EReal.coe_lt_coe_iff.mpr (by norm_num [w, l₀])
  have hz1 : leeKwonSubproblem 2 (Set.univ : Set Unit) f₀ w l 1 1 = (5 : EReal) :=
    (leeKwonSubproblem_eq_iInf 2 _ _ _ _ 1 1).trans (unit_biInf_eq (r := 5) (by simp [f₀, w, l]))
  have hz2 : leeKwonSubproblem 2 (Set.univ : Set Unit) f₀ w l 1 2 = (9 : EReal) :=
    (leeKwonSubproblem_eq_iInf 2 _ _ _ _ 1 2).trans
      (unit_biInf_eq (r := 9) (by simp [f₀, w, l]; norm_num))
  have hgt : (⨅ j ∈ (leeKwonIndices 2 1).filter (l₀ < ·),
      leeKwonSubproblem 2 (Set.univ : Set Unit) f₀ w l 1 j) = (9 : EReal) := by
    refine le_antisymm ((iInf₂_le (2 : Fin 3) (Finset.mem_filter.mpr
        ⟨by simp [mem_leeKwonIndices_iff], by simp [l₀]⟩)).trans hz2.le) (le_iInf₂ fun j hj ↦ ?_)
    fin_cases j <;> dsimp <;> [simp [l₀] at hj; simp [l₀] at hj; exact hz2.symm.le]
  have hall : (⨅ j ∈ leeKwonIndices 2 1,
      leeKwonSubproblem 2 (Set.univ : Set Unit) f₀ w l 1 j) = (5 : EReal) := by
    refine le_antisymm ((iInf₂_le (1 : Fin 3) hl₀).trans hz1.le) (le_iInf₂ fun j hj ↦ ?_)
    fin_cases j <;> dsimp <;> [simp [mem_leeKwonIndices_iff] at hj; exact hz1.symm.le;
      (rw [hz2]; exact EReal.coe_le_coe_iff.mpr (by norm_num))]
  exact ⟨hl₀, hw, hwm, hf₀l, hinner, hgt, hall,
    by rw [hgt, hall]; exact EReal.coe_ne_coe_iff.mpr (by norm_num)⟩

end DiscreteWitnesses

end PaperLib.Optimization
