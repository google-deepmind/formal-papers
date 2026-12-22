module

public import PaperLib.NumberTheory.DiophantineApproximation.UnivoqueBase.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Topology.Order.IntermediateValue

/-!
# Greedy and Quasi-Greedy Base-$q$ Expansions of One

Develops Rényi's greedy $q$-expansion $\beta(q)$ and the modified quasi-greedy $q$-expansion
$\alpha(q)$ of $1$ over $\{0, \dots, M\}$, Parry's lexicographic characterizations of
quasi-greedy and greedy sequences, left- and right-continuity of $\alpha$ and $\beta$, and
the lexicographic characterizations of the symbolic univoque code set $\mathcal{U}'_{M,q}$
and univoque bases $\mathcal{U}(M)$.

## Main declarations

* `IsQuasiGreedySeq`, `IsGreedySeq`, `IsGreedySeq.isQuasiGreedySeq`,
  `toLex_quasiGreedy_le_of_piBase_le`, `toLex_greedy_le_of_piBase_le`:
  shift-maximality predicates and `piBase`/lexicographic comparison lemmas.
* `greedyExp`, `quasiGreedyExp`, `greedyExp_one`, `quasiGreedyExp_one`,
  `quasiGreedyExp_add_one`, `greedyExp_add_one`, `piBase_greedyExp`, `piBase_quasiGreedyExp`,
  `greedyExp_lex_maximal`, `quasiGreedyExp_lex_maximal`, `isInfiniteSeq_quasiGreedyExp`:
  greedy and quasi-greedy $q$-expansions of $1$ and their basic properties.
* `isQuasiGreedySeq_quasiGreedyExp`, `isGreedySeq_greedyExp`,
  `strictMonoOn_toLex_quasiGreedyExp`, `strictMonoOn_toLex_greedyExp`,
  `bijOn_quasiGreedyExp`, `bijOn_greedyExp`, `isInfiniteSeq_greedyExp_iff`,
  `quasiGreedyExp_eq_periodicSeq_of_appendZeroSeq`,
  `continuousWithinAt_quasiGreedyExp_Iic`, `continuousWithinAt_greedyExp_Ici`:
  Parry's characterization theorem (`thm:univoque-parry`).
* `mem_univoqueCodeSet_iff_shift`, `univoqueCodeSet_mono`, `mem_univoqueBases_iff_shift`,
  `quasiGreedyExp_mem_univoqueCodeSet_of_mem_univoqueBases`,
  `greedyExp_eq_quasiGreedyExp_of_mem_univoqueBases`:
  lexicographic characterizations of $\mathcal{U}'_{M,q}$ and $\mathcal{U}(M)$
  (`thm:univoque-lex`), plus non-vacuity and sharpness witnesses.

## References

* Derong Kong, Wenxia Li, Fan Lü, Martijn de Vries, *Univoque bases and Hausdorff dimensions*,
  arXiv:1606.03791 (2016) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace PaperLib.Real.BetaExpansion

/-! ### Quasi-Greedy and Greedy Sequence Predicates -/

section Predicates

/-- A sequence `α` over `{0, ..., M}` is quasi-greedy if it is infinite and satisfies
`σ^{n+1} α ≤_lex α` whenever `α n < M`. -/
def IsQuasiGreedySeq {M : ℕ} (α : ℕ → Fin (M + 1)) : Prop :=
  IsInfiniteSeq α ∧ ∀ n, α n < Fin.last M → toLex (shiftSeq^[n + 1] α) ≤ toLex α

/-- Definitional unfolding of `IsQuasiGreedySeq`. -/
lemma isQuasiGreedySeq_def {M : ℕ} (α : ℕ → Fin (M + 1)) :
    IsQuasiGreedySeq α ↔
      IsInfiniteSeq α ∧ ∀ n, α n < Fin.last M → toLex (shiftSeq^[n + 1] α) ≤ toLex α :=
  Iff.rfl

/-- Simp-normal characterization of `IsQuasiGreedySeq`. -/
@[grind =] lemma isQuasiGreedySeq_iff {M : ℕ} {α : ℕ → Fin (M + 1)} :
    IsQuasiGreedySeq α ↔
      IsInfiniteSeq α ∧ ∀ n, α n < Fin.last M → toLex (shiftSeq^[n + 1] α) ≤ toLex α :=
  Iff.rfl

/-- A sequence `β` over `{0, ..., M}` is greedy if it satisfies `σ^{n+1} β <_lex β` whenever
`β n < M`. -/
def IsGreedySeq {M : ℕ} (β : ℕ → Fin (M + 1)) : Prop :=
  ∀ n, β n < Fin.last M → toLex (shiftSeq^[n + 1] β) < toLex β

/-- Definitional unfolding of `IsGreedySeq`. -/
lemma isGreedySeq_def {M : ℕ} (β : ℕ → Fin (M + 1)) :
    IsGreedySeq β ↔ ∀ n, β n < Fin.last M → toLex (shiftSeq^[n + 1] β) < toLex β :=
  Iff.rfl

/-- Simp-normal characterization of `IsGreedySeq`. -/
@[grind =] lemma isGreedySeq_iff {M : ℕ} {β : ℕ → Fin (M + 1)} :
    IsGreedySeq β ↔ ∀ n, β n < Fin.last M → toLex (shiftSeq^[n + 1] β) < toLex β :=
  Iff.rfl

/-- Every infinite greedy sequence is quasi-greedy. -/
lemma IsGreedySeq.isQuasiGreedySeq {M : ℕ} {β : ℕ → Fin (M + 1)} (hβ : IsGreedySeq β)
    (hinf : IsInfiniteSeq β) : IsQuasiGreedySeq β :=
  ⟨hinf, fun n hn ↦ (hβ n hn).le⟩

/-- For an infinite nonzero sequence, every iterated shift is nonzero. -/
lemma shiftSeq_iterate_ne_zero_of_isInfiniteSeq {M : ℕ} {d : ℕ → Fin (M + 1)}
    (hd_inf : IsInfiniteSeq d) (hd0 : d ≠ 0) (k : ℕ) : shiftSeq^[k] d ≠ 0 := by
  obtain ⟨n, hn, hdn⟩ := (isInfiniteSeq_iff_forall_ne_zero hd0).mp hd_inf k
  intro h0
  have hn0 := congrFun h0 (n - k)
  simp only [shiftSeq_iterate, Nat.sub_add_cancel hn, Pi.zero_apply] at hn0
  exact hdn hn0

private lemma piBase_sub_eq_of_first_diff {M : ℕ} {q : ℝ} (hq : 1 < q)
    {c d : ℕ → Fin (M + 1)} {n : ℕ} (hpre : ∀ i < n, c i = d i) :
    piBase q d - piBase q c =
      (((d n : ℝ) - (c n : ℝ)) +
        (piBase q (shiftSeq^[n + 1] d) - piBase q (shiftSeq^[n + 1] c))) / q ^ (n + 1) := by
  have hc := piBase_eq_sum_add_shift hq c (n + 1); have hd := piBase_eq_sum_add_shift hq d (n + 1)
  have hsum : (∑ i ∈ Finset.range n, (c i : ℝ) / q ^ (i + 1)) =
      ∑ i ∈ Finset.range n, (d i : ℝ) / q ^ (i + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hpre i (Finset.mem_range.mp hi)]
  rw [Finset.sum_range_succ, hsum] at hc; rw [Finset.sum_range_succ] at hd
  have hq0 : q ^ (n + 1) ≠ 0 := pow_ne_zero _ (by linarith)
  rw [hc, hd]; field_simp [hq0]; ring

private lemma piBase_le_one_of_step {M : ℕ} {q : ℝ} (hq : 1 < q)
    {α : ℕ → Fin (M + 1)} (hpi : piBase q α ≤ 1)
    {P : (ℕ → Fin (M + 1)) → Prop}
    (hstep : ∀ c, P c → c = α ∨
      ∃ m, (∀ i < m, c i = α i) ∧ c m < α m ∧ P (shiftSeq^[m + 1] c)) :
    ∀ c, P c → piBase q c ≤ 1 := by
  have hq0 : 0 < q := by linarith
  let C : ℝ := max 0 ((M : ℝ) / (q - 1) - 1)
  have hbound : ∀ j : ℕ, ∀ c, P c → max 0 (piBase q c - 1) ≤ C / q ^ j := by
    intro j
    induction j with
    | zero =>
      intro c _
      simpa [C] using max_le_max (le_refl 0) (sub_le_sub_right (piBase_le hq c) 1)
    | succ j ih =>
      intro c hc
      rcases hstep c hc with rfl | ⟨m, hpre, hlt, hc'⟩
      · rw [max_eq_left (sub_nonpos.mpr hpi)]; positivity
      · have hdiff := piBase_sub_eq_of_first_diff hq hpre
        have hlt_real : (c m : ℝ) + 1 ≤ (α m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have htail : 0 ≤ piBase q (shiftSeq^[m + 1] α) := piBase_nonneg hq0.le _
        have hqm : q ≤ q ^ (m + 1) := by simpa using pow_le_pow_right₀ hq.le (Nat.succ_pos m)
        have hpos_pow : (0 : ℝ) < q ^ (m + 1) := pow_pos hq0 _
        have hsub_le : piBase q c - piBase q α ≤
            (piBase q (shiftSeq^[m + 1] c) - 1) / q ^ (m + 1) := by
          rw [show piBase q c - piBase q α = -(piBase q α - piBase q c) by ring, hdiff, ← neg_div]
          exact div_le_div_of_nonneg_right (by linarith) hpos_pow.le
        have hle_max : (piBase q (shiftSeq^[m + 1] c) - 1) / q ^ (m + 1) ≤
            max 0 (piBase q (shiftSeq^[m + 1] c) - 1) / q :=
          (div_le_div_of_nonneg_right (le_max_right _ _) hpos_pow.le).trans
            (div_le_div_of_nonneg_left (le_max_left _ _) hq0 hqm)
        have hih := div_le_div_of_nonneg_right (ih _ hc') hq0.le
        have hpow : C / q ^ j / q = C / q ^ (j + 1) := by rw [pow_succ, div_div]
        exact max_le (div_nonneg (le_max_left _ _) (pow_nonneg hq0.le _)) (by linarith)
  intro c hc
  have htend : Tendsto (fun j : ℕ ↦ C / q ^ j) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hq))
  have hle0 := le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Eventually.of_forall fun j ↦ hbound j c hc)
  linarith [le_max_right (0 : ℝ) (piBase q c - 1)]

private lemma shift_le_piBase_one_of_quasiGreedy {M : ℕ} {q : ℝ} (hq : 1 < q)
    {α : ℕ → Fin (M + 1)} (hpi : piBase q α ≤ 1)
    (hshift : ∀ n, α n < Fin.last M → toLex (shiftSeq^[n + 1] α) ≤ toLex α)
    {k : ℕ} (hk : toLex (shiftSeq^[k] α) ≤ toLex α) :
    piBase q (shiftSeq^[k] α) ≤ 1 := by
  let P : (ℕ → Fin (M + 1)) → Prop := fun c ↦
    toLex c ≤ toLex α ∧ ∀ n, c n < Fin.last M → toLex (shiftSeq^[n + 1] c) ≤ toLex α
  refine piBase_le_one_of_step hq hpi (P := P) (fun c hc ↦ ?_) _ ⟨hk, fun n hn ↦ ?_⟩
  · rcases lt_or_eq_of_le hc.1 with hlt | heq
    · obtain ⟨m, hpre, hm⟩ := lexLt_iff.mp hlt
      refine Or.inr ⟨m, hpre, hm, hc.2 m (lt_of_lt_of_le hm (Fin.le_last _)), fun n hn ↦ ?_⟩
      have hm_lt : c (n + (m + 1)) < Fin.last M := by simpa [shiftSeq_iterate] using hn
      rw [← Function.iterate_add_apply, show n + 1 + (m + 1) = n + (m + 1) + 1 by omega]
      exact hc.2 (n + (m + 1)) hm_lt
    · exact Or.inl (toLex.injective heq)
  · have hn_lt : α (n + k) < Fin.last M := by simpa [shiftSeq_iterate] using hn
    rw [← Function.iterate_add_apply, show n + 1 + k = n + k + 1 by omega]
    exact hshift (n + k) hn_lt

/-- If `α` is quasi-greedy with `piBase q α ≤ 1` and `toLex α < toLex d`, then
`piBase q α ≤ piBase q d`. -/
theorem piBase_le_of_isQuasiGreedySeq_of_toLex_lt {M : ℕ} {q : ℝ} (hq : 1 < q)
    {α d : ℕ → Fin (M + 1)} (hα : IsQuasiGreedySeq α) (hpi : piBase q α ≤ 1)
    (hlt : toLex α < toLex d) : piBase q α ≤ piBase q d := by
  obtain ⟨n, hpre, hlt_n⟩ := lexLt_iff.mp hlt
  have hα_tail := shift_le_piBase_one_of_quasiGreedy hq hpi hα.2
    (hα.2 n (lt_of_lt_of_le hlt_n (Fin.le_last _)))
  have hdiff := piBase_sub_eq_of_first_diff hq hpre
  have hd_real : (α n : ℝ) + 1 ≤ (d n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt_n
  have hnum : (0 : ℝ) ≤ ((d n : ℝ) - (α n : ℝ)) +
      (piBase q (shiftSeq^[n + 1] d) - piBase q (shiftSeq^[n + 1] α)) := by
    linarith [piBase_nonneg (by linarith : 0 ≤ q) (shiftSeq^[n + 1] d)]
  linarith [show 0 ≤ piBase q d - piBase q α by
    rw [hdiff]; exact div_nonneg hnum (pow_nonneg (by linarith : 0 ≤ q) _)]

/-- If `α` is quasi-greedy with `piBase q α ≤ 1`, `d` is infinite, and `piBase q d ≤ piBase q α`,
then `toLex d ≤ toLex α`. -/
theorem toLex_quasiGreedy_le_of_piBase_le {M : ℕ} {q : ℝ} (hq : 1 < q)
    {α d : ℕ → Fin (M + 1)} (hα : IsQuasiGreedySeq α) (hpi_α : piBase q α ≤ 1)
    (hd_inf : IsInfiniteSeq d) (hpi_d : piBase q d ≤ piBase q α) : toLex d ≤ toLex α := by
  by_contra hnot; obtain ⟨n, hpre, hlt_n⟩ := lexLt_iff.mp (lt_of_not_ge hnot)
  have hα_tail := shift_le_piBase_one_of_quasiGreedy hq hpi_α hα.2
    (hα.2 n (lt_of_lt_of_le hlt_n (Fin.le_last _)))
  have hd0 : d ≠ 0 := fun h0 ↦ by simp [h0] at hlt_n
  have htail_pos : 0 < piBase q (shiftSeq^[n + 1] d) :=
    (piBase_pos_iff hq).mpr (shiftSeq_iterate_ne_zero_of_isInfiniteSeq hd_inf hd0 (n + 1))
  have hdiff := piBase_sub_eq_of_first_diff hq hpre
  have hd_real : (α n : ℝ) + 1 ≤ (d n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt_n
  have hpos : 0 < piBase q d - piBase q α := by
    rw [hdiff]; exact div_pos (by linarith) (pow_pos (by linarith) _)
  linarith

/-- If `α` is quasi-greedy with `piBase q α ≤ 1` and `piBase q d < piBase q α`, then
`toLex d < toLex α`. -/
theorem toLex_quasiGreedy_lt_of_piBase_lt {M : ℕ} {q : ℝ} (hq : 1 < q)
    {α d : ℕ → Fin (M + 1)} (hα : IsQuasiGreedySeq α) (hpi_α : piBase q α ≤ 1)
    (hpi_d : piBase q d < piBase q α) : toLex d < toLex α := by
  by_contra hnot; rcases eq_or_lt_of_le (le_of_not_gt hnot) with heq | hlt
  · exact lt_irrefl _ (toLex.injective heq.symm ▸ hpi_d)
  · linarith [piBase_le_of_isQuasiGreedySeq_of_toLex_lt hq hα hpi_α hlt]

/-- If `β` is greedy with `piBase q β ≤ 1` and `toLex β < toLex d`, then
`piBase q β < piBase q d`. -/
theorem piBase_lt_of_isGreedySeq_of_toLex_lt {M : ℕ} {q : ℝ} (hq : 1 < q)
    {β d : ℕ → Fin (M + 1)} (hβ : IsGreedySeq β) (hpi_β : piBase q β ≤ 1)
    (hlt : toLex β < toLex d) : piBase q β < piBase q d := by
  obtain ⟨n, hpre, hlt_n⟩ := lexLt_iff.mp hlt
  have hshift_lt := hβ n (lt_of_lt_of_le hlt_n (Fin.le_last _))
  have hβ_le : ∀ r, β r < Fin.last M → toLex (shiftSeq^[r + 1] β) ≤ toLex β :=
    fun r hr ↦ (hβ r hr).le
  have hβ_tail_le := shift_le_piBase_one_of_quasiGreedy hq hpi_β hβ_le hshift_lt.le
  have hβ_tail_lt : piBase q (shiftSeq^[n + 1] β) < 1 := by
    refine lt_of_le_of_ne hβ_tail_le fun heq ↦ ?_
    obtain ⟨m, hpre_m, hlt_m⟩ := lexLt_iff.mp hshift_lt
    have hm_lt : β (m + (n + 1)) < Fin.last M :=
      lt_of_lt_of_le (by simpa [shiftSeq_iterate] using hlt_m) (Fin.le_last _)
    have h_m_le := shift_le_piBase_one_of_quasiGreedy hq hpi_β hβ_le (hβ_le _ hm_lt)
    have hdiff_m := piBase_sub_eq_of_first_diff hq (c := shiftSeq^[n + 1] β) (d := β) hpre_m
    have hm_real : ((shiftSeq^[n + 1] β m).val : ℝ) + 1 ≤ ((β m).val : ℝ) := by
      exact_mod_cast (hlt_m : (shiftSeq^[n + 1] β m).val + 1 ≤ (β m).val)
    have hcomp : shiftSeq^[m + 1] (shiftSeq^[n + 1] β) = shiftSeq^[m + (n + 1) + 1] β := by
      rw [← Function.iterate_add_apply]; congr 1; omega
    have hnum_le : 0 ≤ piBase q (shiftSeq^[m + 1] β) := piBase_nonneg (by linarith) _
    have hpos_q : (0 : ℝ) < q ^ (m + 1) := pow_pos (by linarith) _
    have hsub_ge : (1 + piBase q (shiftSeq^[m + 1] β) -
        piBase q (shiftSeq^[m + (n + 1) + 1] β)) / q ^ (m + 1) ≤
        piBase q β - piBase q (shiftSeq^[n + 1] β) := by
      rw [hdiff_m, hcomp]; exact div_le_div_of_nonneg_right (by linarith) hpos_q.le
    have hnum0 : 1 + piBase q (shiftSeq^[m + 1] β) -
        piBase q (shiftSeq^[m + (n + 1) + 1] β) ≤ 0 := by
      by_contra hpos_n
      have hdiv_pos : (0 : ℝ) < (1 + piBase q (shiftSeq^[m + 1] β) -
          piBase q (shiftSeq^[m + (n + 1) + 1] β)) / q ^ (m + 1) :=
        div_pos (lt_of_not_ge hpos_n) hpos_q
      linarith
    have h_zero : piBase q (shiftSeq^[m + 1] β) = 0 := by linarith
    have hzero_shift : shiftSeq^[m + (n + 1) + 1] β = 0 := by
      rw [show shiftSeq^[m + (n + 1) + 1] β = shiftSeq^[n + 1] (shiftSeq^[m + 1] β) from by
        rw [← Function.iterate_add_apply]; congr 1; omega, (piBase_eq_zero_iff hq).mp h_zero]
      ext k; simp
    rw [h_zero, hzero_shift, piBase_zero] at hsub_ge; linarith [div_pos zero_lt_one hpos_q]
  have hdiff := piBase_sub_eq_of_first_diff hq hpre
  have hd_real : (β n : ℝ) + 1 ≤ (d n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt_n
  have hpos : 0 < piBase q d - piBase q β := by
    rw [hdiff]; refine div_pos ?_ (pow_pos (by linarith) _)
    linarith [piBase_nonneg (by linarith : 0 ≤ q) (shiftSeq^[n + 1] d)]
  linarith

/-- If `β` is greedy with `piBase q β ≤ 1` and `piBase q d ≤ piBase q β`, then
`toLex d ≤ toLex β`. -/
theorem toLex_greedy_le_of_piBase_le {M : ℕ} {q : ℝ} (hq : 1 < q)
    {β d : ℕ → Fin (M + 1)} (hβ : IsGreedySeq β) (hpi_β : piBase q β ≤ 1)
    (hpi_d : piBase q d ≤ piBase q β) : toLex d ≤ toLex β := by
  by_contra hnot
  linarith [piBase_lt_of_isGreedySeq_of_toLex_lt hq hβ hpi_β (lt_of_not_ge hnot)]

/-- If `β` is greedy with `piBase q β ≤ 1` and `piBase q d < piBase q β`, then
`toLex d < toLex β`. -/
theorem toLex_greedy_lt_of_piBase_lt {M : ℕ} {q : ℝ} (hq : 1 < q)
    {β d : ℕ → Fin (M + 1)} (hβ : IsGreedySeq β) (hpi_β : piBase q β ≤ 1)
    (hpi_d : piBase q d < piBase q β) : toLex d < toLex β := by
  refine lt_of_le_of_ne (toLex_greedy_le_of_piBase_le hq hβ hpi_β hpi_d.le) fun heq ↦ ?_
  exact lt_irrefl _ (toLex.injective heq ▸ hpi_d)

private lemma piBase_lt_one_of_toLex_lt {M : ℕ} {q : ℝ} (hq : 1 < q)
    {α e : ℕ → Fin (M + 1)} (hα_inf : IsInfiniteSeq α) (hpi_α : piBase q α = 1)
    (he_lt : toLex e < toLex α)
    (he_shift : ∀ k, e k < Fin.last M → toLex (shiftSeq^[k + 1] e) < toLex α) :
    piBase q e < 1 := by
  let P : (ℕ → Fin (M + 1)) → Prop := fun c ↦
    toLex c < toLex α ∧ ∀ k, c k < Fin.last M → toLex (shiftSeq^[k + 1] c) < toLex α
  have hle : ∀ c, P c → piBase q c ≤ 1 := by
    refine piBase_le_one_of_step hq hpi_α.le fun c hc ↦ ?_
    obtain ⟨m, hpre, hm⟩ := lexLt_iff.mp hc.1
    refine Or.inr ⟨m, hpre, hm, hc.2 m (lt_of_lt_of_le hm (Fin.le_last _)), fun k hk ↦ ?_⟩
    have hk_lt : c (k + (m + 1)) < Fin.last M := by simpa [shiftSeq_iterate] using hk
    rw [← Function.iterate_add_apply, show k + 1 + (m + 1) = k + (m + 1) + 1 by omega]
    exact hc.2 (k + (m + 1)) hk_lt
  obtain ⟨m, hpre, hm⟩ := lexLt_iff.mp he_lt
  have htail_e : piBase q (shiftSeq^[m + 1] e) ≤ 1 :=
    hle (shiftSeq^[m + 1] e) ⟨he_shift m (lt_of_lt_of_le hm (Fin.le_last _)), fun k hk ↦ by
      have hk_lt : e (k + (m + 1)) < Fin.last M := by simpa [shiftSeq_iterate] using hk
      rw [← Function.iterate_add_apply, show k + 1 + (m + 1) = k + (m + 1) + 1 by omega]
      exact he_shift (k + (m + 1)) hk_lt⟩
  have hα0 : α ≠ 0 := fun h0 ↦ by simp [h0] at hpi_α
  have htail_α : 0 < piBase q (shiftSeq^[m + 1] α) :=
    (piBase_pos_iff hq).mpr (shiftSeq_iterate_ne_zero_of_isInfiniteSeq hα_inf hα0 (m + 1))
  have hdiff := piBase_sub_eq_of_first_diff hq hpre
  have hm_real : (e m : ℝ) + 1 ≤ (α m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hm
  have hpos : 0 < piBase q α - piBase q e := by
    rw [hdiff]; exact div_pos (by linarith) (pow_pos (by linarith) _)
  linarith

end Predicates

/-! ### Greedy and Quasi-Greedy Expansions of One -/

section GreedyDefinitions

private noncomputable def greedyRem (M : ℕ) (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => q * greedyRem M q n - ((min M ⌊q * greedyRem M q n⌋₊ : ℕ) : ℝ)

private noncomputable def greedyDigit (M : ℕ) (q : ℝ) (n : ℕ) : Fin (M + 1) :=
  ⟨min M ⌊q * greedyRem M q n⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

private noncomputable def quasiGreedyRem (M : ℕ) (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    q * quasiGreedyRem M q n - ((min M (⌈q * quasiGreedyRem M q n⌉₊ - 1) : ℕ) : ℝ)

private noncomputable def quasiGreedyDigit (M : ℕ) (q : ℝ) (n : ℕ) : Fin (M + 1) :=
  ⟨min M (⌈q * quasiGreedyRem M q n⌉₊ - 1), Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- Rényi's greedy $q$-expansion $\beta(q)$ of $1$ over $\{0, \dots, M\}$, equal to $1 0^\infty$
at $q = 1$ when $M \ge 1$ and $0^\infty$ outside $[1, M + 1]$. -/
noncomputable def greedyExp (M : ℕ) (q : ℝ) : ℕ → Fin (M + 1) :=
  if 1 < q ∧ q ≤ (M : ℝ) + 1 then fun n ↦
    ⟨min M ⌊q * Nat.rec (motive := fun _ ↦ ℝ) 1
      (fun _ x ↦ q * x - ((min M ⌊q * x⌋₊ : ℕ) : ℝ)) n⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩
  else if hM : 0 < M then
    if q = 1 then appendZeroSeq [(⟨1, by omega⟩ : Fin (M + 1))] else 0
  else 0

/-- The modified quasi-greedy $q$-expansion $\alpha(q)$ of $1$ over $\{0, \dots, M\}$ on
$(1, M + 1]$, equal to $0^\infty$ at $q = 1$ and outside $(1, M + 1]$. -/
noncomputable def quasiGreedyExp (M : ℕ) (q : ℝ) : ℕ → Fin (M + 1) :=
  if 1 < q ∧ q ≤ (M : ℝ) + 1 then fun n ↦
    ⟨min M (⌈q * Nat.rec (motive := fun _ ↦ ℝ) 1
      (fun _ x ↦ q * x - ((min M (⌈q * x⌉₊ - 1) : ℕ) : ℝ)) n⌉₊ - 1),
      Nat.lt_succ_of_le (min_le_left _ _)⟩
  else 0

private lemma greedyRem_eq_rec (M : ℕ) (q : ℝ) (n : ℕ) :
    greedyRem M q n = Nat.rec (motive := fun _ ↦ ℝ) 1
      (fun _ x ↦ q * x - ((min M ⌊q * x⌋₊ : ℕ) : ℝ)) n := by
  induction n with | zero => rfl | succ n ih => simp [greedyRem, ih]

private lemma quasiGreedyRem_eq_rec (M : ℕ) (q : ℝ) (n : ℕ) :
    quasiGreedyRem M q n = Nat.rec (motive := fun _ ↦ ℝ) 1
      (fun _ x ↦ q * x - ((min M (⌈q * x⌉₊ - 1) : ℕ) : ℝ)) n := by
  induction n with | zero => rfl | succ n ih => simp [quasiGreedyRem, ih]

private lemma greedyDigit_eq (M : ℕ) (q : ℝ) (hq : 1 < q ∧ q ≤ (M : ℝ) + 1) :
    greedyExp M q = greedyDigit M q := by
  rw [greedyExp, ite_eq_left hq]; ext n; simp [greedyDigit, greedyRem_eq_rec]

private lemma quasiGreedyDigit_eq (M : ℕ) (q : ℝ) (hq : 1 < q ∧ q ≤ (M : ℝ) + 1) :
    quasiGreedyExp M q = quasiGreedyDigit M q := by
  rw [quasiGreedyExp, ite_eq_left hq]; ext n; simp [quasiGreedyDigit, quasiGreedyRem_eq_rec]

/-- At `q = 1` with `0 < M`, `greedyExp M 1 = appendZeroSeq [⟨1, _⟩]`. -/
@[simp] theorem greedyExp_one {M : ℕ} (hM : 0 < M) :
    greedyExp M 1 = appendZeroSeq [(⟨1, by omega⟩ : Fin (M + 1))] := by
  simp [greedyExp, hM]

/-- At `q = 1`, `quasiGreedyExp M 1 = 0`. -/
@[simp] theorem quasiGreedyExp_one (M : ℕ) : quasiGreedyExp M 1 = 0 := by
  simp [quasiGreedyExp]

/-- Outside `[1, M + 1]`, `greedyExp M q = 0`. -/
theorem greedyExp_of_notMem_Icc {M : ℕ} {q : ℝ} (hq : q ∉ Set.Icc (1 : ℝ) ((M : ℝ) + 1)) :
    greedyExp M q = 0 := by
  have hnot1 : ¬ (1 < q ∧ q ≤ (M : ℝ) + 1) := fun h ↦ hq ⟨h.1.le, h.2⟩
  by_cases hM : 0 < M
  · simp [greedyExp, hnot1, hM, show q ≠ 1 from fun h1 ↦ hq ⟨h1.symm.le, by linarith⟩]
  · simp [greedyExp, hnot1, hM]

/-- Outside `(1, M + 1]`, `quasiGreedyExp M q = 0`. -/
theorem quasiGreedyExp_of_notMem_Ioc {M : ℕ} {q : ℝ} (hq : q ∉ Set.Ioc (1 : ℝ) ((M : ℝ) + 1)) :
    quasiGreedyExp M q = 0 := by
  simp [quasiGreedyExp, show ¬ (1 < q ∧ q ≤ (M : ℝ) + 1) from hq]

private lemma greedyDigit_one {M : ℕ} (hM : 0 < M) :
    greedyDigit M 1 = appendZeroSeq [(⟨1, by omega⟩ : Fin (M + 1))] := by
  have h1 : greedyRem M 1 1 = 0 := by
    simp only [greedyRem, one_mul, Nat.floor_one, min_eq_right (Nat.succ_le_of_lt hM)]; norm_num
  have hrem : ∀ n, greedyRem M 1 (n + 1) = 0 := fun n ↦ by
    induction n with | zero => exact h1 | succ n ih => rw [greedyRem, ih]; simp
  ext n; cases n with
  | zero => simp [greedyDigit, greedyRem, min_eq_right (Nat.succ_le_of_lt hM)]
  | succ n => simp [greedyDigit, hrem n]

private lemma greedyExp_eq_greedyDigit_of_mem_Icc {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1)) : greedyExp M q = greedyDigit M q := by
  rcases eq_or_lt_of_le hq.1 with rfl | hq1
  · rw [greedyExp_one hM, greedyDigit_one hM]
  · exact greedyDigit_eq M q ⟨hq1, hq.2⟩

private lemma greedyRem_bounds_Icc {M : ℕ} (_ : 0 < M) {q : ℝ}
    (hq1 : 1 ≤ q) (hqM : q ≤ (M : ℝ) + 1) (n : ℕ) :
    0 ≤ greedyRem M q n ∧ (1 < q → greedyRem M q n ≤ (M : ℝ) / (q - 1)) := by
  have hq0 : 0 < q := by linarith
  induction n with
  | zero => exact ⟨zero_le_one, fun hgt ↦ (one_le_div (by linarith)).mpr (by linarith)⟩
  | succ n ih =>
    obtain ⟨hn0, hnM⟩ := ih; simp only [greedyRem]
    have hmul0 : 0 ≤ q * greedyRem M q n := mul_nonneg hq0.le hn0
    refine ⟨sub_nonneg.mpr (le_trans (by exact_mod_cast min_le_right M _)
      (Nat.floor_le hmul0)), fun hgt ↦ ?_⟩
    have hq_sub : 0 < q - 1 := by linarith
    by_cases hlt : ⌊q * greedyRem M q n⌋₊ < M
    · have hmin : ((min M ⌊q * greedyRem M q n⌋₊ : ℕ) : ℝ) = (⌊q * greedyRem M q n⌋₊ : ℝ) := by
        rw [min_eq_right hlt.le]
      rw [hmin]; have h1M : 1 ≤ (M : ℝ) / (q - 1) := (one_le_div hq_sub).mpr (by linarith)
      linarith [Nat.lt_floor_add_one (q * greedyRem M q n)]
    · have hmin : ((min M ⌊q * greedyRem M q n⌋₊ : ℕ) : ℝ) = (M : ℝ) := by
        rw [min_eq_left (Nat.le_of_not_lt hlt)]
      rw [hmin]
      calc q * greedyRem M q n - (M : ℝ) ≤ q * ((M : ℝ) / (q - 1)) - (M : ℝ) := by
            gcongr; exact hnM hgt
        _ = (M : ℝ) / (q - 1) := by field_simp [hq_sub.ne']; ring

private lemma greedyRem_sum_eq {M : ℕ} {q : ℝ} (hq0 : q ≠ 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, (greedyDigit M q i : ℝ) / q ^ (i + 1)) +
      greedyRem M q n / q ^ n = 1 := by
  induction n with
  | zero => simp [greedyRem]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep : (greedyDigit M q n : ℝ) / q ^ (n + 1) +
        greedyRem M q (n + 1) / q ^ (n + 1) = greedyRem M q n / q ^ n := by
      simp only [greedyDigit, greedyRem, Fin.val_mk, Nat.cast_min]; field_simp [hq0]; ring
    linarith

private lemma quasiGreedyRem_bounds {M : ℕ} {q : ℝ} (hq1 : 1 < q) (hqM : q ≤ (M : ℝ) + 1)
    (n : ℕ) : 0 < quasiGreedyRem M q n ∧ quasiGreedyRem M q n ≤ (M : ℝ) / (q - 1) := by
  have hq0 : 0 < q := by linarith
  have hq_sub : 0 < q - 1 := by linarith
  have h1M : 1 ≤ (M : ℝ) / (q - 1) := (one_le_div hq_sub).mpr (by linarith)
  induction n with
  | zero => exact ⟨zero_lt_one, h1M⟩
  | succ n ih =>
    obtain ⟨hn0, hnM⟩ := ih; simp only [quasiGreedyRem]
    have hmul0 : 0 < q * quasiGreedyRem M q n := mul_pos hq0 hn0
    let a : ℕ := ⌈q * quasiGreedyRem M q n⌉₊ - 1
    have hc_pos : 0 < ⌈q * quasiGreedyRem M q n⌉₊ := Nat.ceil_pos.mpr hmul0
    have ha1 : ⌈q * quasiGreedyRem M q n⌉₊ = a + 1 := (Nat.sub_add_cancel hc_pos).symm
    have hceil_lt : (a : ℝ) < q * quasiGreedyRem M q n := Nat.lt_ceil.mp (by omega)
    have hmin_lt : ((min M a : ℕ) : ℝ) < q * quasiGreedyRem M q n :=
      lt_of_le_of_lt (by exact_mod_cast min_le_right M a) hceil_lt
    refine ⟨sub_pos.mpr hmin_lt, ?_⟩
    by_cases hleM : a ≤ M
    · have hmin : ((min M a : ℕ) : ℝ) = (a : ℝ) := by exact_mod_cast min_eq_right hleM
      have hle_ceil : q * quasiGreedyRem M q n ≤ (a : ℝ) + 1 := by
        simpa [ha1] using Nat.le_ceil (q * quasiGreedyRem M q n)
      change q * quasiGreedyRem M q n - ((min M a : ℕ) : ℝ) ≤ (M : ℝ) / (q - 1)
      rw [hmin]; linarith
    · have hmin : ((min M a : ℕ) : ℝ) = (M : ℝ) := by
        exact_mod_cast min_eq_left (Nat.le_of_not_ge hleM)
      change q * quasiGreedyRem M q n - ((min M a : ℕ) : ℝ) ≤ (M : ℝ) / (q - 1)
      rw [hmin]
      calc q * quasiGreedyRem M q n - (M : ℝ) ≤ q * ((M : ℝ) / (q - 1)) - (M : ℝ) := by gcongr
        _ = (M : ℝ) / (q - 1) := by field_simp [hq_sub.ne']; ring

private lemma quasiGreedyRem_sum_eq {M : ℕ} {q : ℝ} (hq0 : q ≠ 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, (quasiGreedyDigit M q i : ℝ) / q ^ (i + 1)) +
      quasiGreedyRem M q n / q ^ n = 1 := by
  induction n with
  | zero => simp [quasiGreedyRem]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    have hstep : (quasiGreedyDigit M q n : ℝ) / q ^ (n + 1) +
        quasiGreedyRem M q (n + 1) / q ^ (n + 1) = quasiGreedyRem M q n / q ^ n := by
      simp only [quasiGreedyDigit, quasiGreedyRem, Fin.val_mk]; field_simp [hq0]; ring
    linarith

/-- At `q = M + 1` with `0 < M`, `quasiGreedyExp M (M + 1) = fun _ ↦ Fin.last M`. -/
@[simp] theorem quasiGreedyExp_add_one {M : ℕ} (hM : 0 < M) :
    quasiGreedyExp M ((M : ℝ) + 1) = fun _ ↦ Fin.last M := by
  have hq1 : 1 < (M : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hM
  have hceil : ⌈(M : ℝ) + 1⌉₊ = M + 1 := by exact_mod_cast Nat.ceil_natCast (M + 1)
  have hrem : ∀ n, quasiGreedyRem M ((M : ℝ) + 1) n = 1 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [quasiGreedyRem, ih, mul_one, hceil, Nat.add_sub_cancel, min_self]; ring
  rw [quasiGreedyDigit_eq M _ ⟨hq1, le_rfl⟩]; ext n; simp [quasiGreedyDigit, hrem n, hceil]

/-- At `q = M + 1` with `0 < M`, `greedyExp M (M + 1) = fun _ ↦ Fin.last M`. -/
@[simp] theorem greedyExp_add_one {M : ℕ} (hM : 0 < M) :
    greedyExp M ((M : ℝ) + 1) = fun _ ↦ Fin.last M := by
  have hq1 : 1 < (M : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hM
  have hfloor : ⌊(M : ℝ) + 1⌋₊ = M + 1 := by exact_mod_cast Nat.floor_natCast (M + 1)
  have hrem : ∀ n, greedyRem M ((M : ℝ) + 1) n = 1 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => simp only [greedyRem, ih, mul_one, hfloor, min_eq_left (Nat.le_succ M)]; ring
  rw [greedyDigit_eq M _ ⟨hq1, le_rfl⟩]; ext n; simp [greedyDigit, hrem n, hfloor]

private lemma piBase_eq_one_of_rem {M : ℕ} {q : ℝ} (hq1 : 1 < q)
    (d : ℕ → Fin (M + 1)) (rem : ℕ → ℝ)
    (hbounds : ∀ n, 0 ≤ rem n ∧ rem n ≤ (M : ℝ) / (q - 1))
    (hsum_eq : ∀ n, (∑ i ∈ Finset.range n, (d i : ℝ) / q ^ (i + 1)) + rem n / q ^ n = 1) :
    piBase q d = 1 := by
  have hsum : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (d i : ℝ) / q ^ (i + 1))
      atTop (𝓝 (piBase q d)) := by
    rw [piBase_def]; exact (summable_piBase hq1 d).hasSum.tendsto_sum_nat
  have hrem : Tendsto (fun n ↦ rem n / q ^ n) atTop (𝓝 0) := by
    have hgeom : Tendsto (fun n : ℕ ↦ ((M : ℝ) / (q - 1)) * (q⁻¹) ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ hq1)).const_mul ((M : ℝ) / (q - 1))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom
      (fun n ↦ div_nonneg (hbounds n).1 (by positivity)) fun n ↦ ?_
    simpa [div_eq_mul_inv, inv_pow, mul_comm] using mul_le_mul_of_nonneg_right
      (hbounds n).2 (by positivity : (0 : ℝ) ≤ (q ^ n)⁻¹)
  have hadd := hsum.add hrem; rw [add_zero] at hadd
  rw [show (fun n ↦ (∑ i ∈ Finset.range n, (d i : ℝ) / q ^ (i + 1)) + rem n / q ^ n) =
      fun _ ↦ 1 from funext hsum_eq] at hadd
  exact tendsto_nhds_unique hadd tendsto_const_nhds

/-- For `0 < M` and `1 < q ≤ M + 1`, `greedyExp M q` is a `q`-expansion of `1`. -/
theorem piBase_greedyExp {M : ℕ} (hM : 0 < M) {q : ℝ} (hq1 : 1 < q) (hqM : q ≤ (M : ℝ) + 1) :
    piBase q (greedyExp M q) = 1 := by
  rw [greedyExp_eq_greedyDigit_of_mem_Icc hM ⟨hq1.le, hqM⟩]
  exact piBase_eq_one_of_rem hq1 (greedyDigit M q) (greedyRem M q) (fun n ↦
    ⟨(greedyRem_bounds_Icc hM hq1.le hqM n).1, (greedyRem_bounds_Icc hM hq1.le hqM n).2 hq1⟩)
    (greedyRem_sum_eq (by linarith))

/-- For `0 < M` and `1 < q ≤ M + 1`, `quasiGreedyExp M q` is a `q`-expansion of `1`. -/
theorem piBase_quasiGreedyExp {M : ℕ} (_ : 0 < M) {q : ℝ} (hq1 : 1 < q)
    (hqM : q ≤ (M : ℝ) + 1) : piBase q (quasiGreedyExp M q) = 1 := by
  rw [quasiGreedyDigit_eq M q ⟨hq1, hqM⟩]
  exact piBase_eq_one_of_rem hq1 (quasiGreedyDigit M q) (quasiGreedyRem M q)
    (fun n ↦ ⟨(quasiGreedyRem_bounds hq1 hqM n).1.le, (quasiGreedyRem_bounds hq1 hqM n).2⟩)
    (quasiGreedyRem_sum_eq (by linarith))

private lemma piBase_shift_greedyExp {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq1 : 1 < q) (hqM : q ≤ (M : ℝ) + 1) (n : ℕ) :
    piBase q (shiftSeq^[n] (greedyExp M q)) = greedyRem M q n := by
  have hpi := piBase_greedyExp hM hq1 hqM; rw [piBase_eq_sum_add_shift hq1 _ n] at hpi
  have hsum := greedyRem_sum_eq (M := M) (q := q) (by linarith) n
  rw [← greedyExp_eq_greedyDigit_of_mem_Icc hM ⟨hq1.le, hqM⟩] at hsum
  have hdiv : piBase q (shiftSeq^[n] (greedyExp M q)) / q ^ n = greedyRem M q n / q ^ n := by
    linarith
  exact (div_left_inj₀ (pow_ne_zero n (by linarith))).mp hdiv

private lemma piBase_shift_quasiGreedyExp {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq1 : 1 < q) (hqM : q ≤ (M : ℝ) + 1) (n : ℕ) :
    piBase q (shiftSeq^[n] (quasiGreedyExp M q)) = quasiGreedyRem M q n := by
  have hpi := piBase_quasiGreedyExp hM hq1 hqM; rw [piBase_eq_sum_add_shift hq1 _ n] at hpi
  have hsum := quasiGreedyRem_sum_eq (M := M) (q := q) (by linarith) n
  rw [← quasiGreedyDigit_eq M q ⟨hq1, hqM⟩] at hsum
  have hdiv : piBase q (shiftSeq^[n] (quasiGreedyExp M q)) / q ^ n =
      quasiGreedyRem M q n / q ^ n := by linarith
  exact (div_left_inj₀ (pow_ne_zero n (by linarith))).mp hdiv

/-- Digit formula for `greedyExp M q` on `(1, M + 1]` in terms of `piBase` tails. -/
theorem greedyExp_apply_of_mem_Ioc {M : ℕ} (hM : 0 < M) {q : ℝ} (hq1 : 1 < q)
    (hqM : q ≤ (M : ℝ) + 1) (n : ℕ) :
    (greedyExp M q n : ℕ) = min M ⌊q * piBase q (shiftSeq^[n] (greedyExp M q))⌋₊ := by
  rw [piBase_shift_greedyExp hM hq1 hqM n,
    greedyExp_eq_greedyDigit_of_mem_Icc hM ⟨hq1.le, hqM⟩]; rfl

/-- Digit formula for `quasiGreedyExp M q` on `(1, M + 1]` in terms of `piBase` tails. -/
theorem quasiGreedyExp_apply_of_mem_Ioc {M : ℕ} (hM : 0 < M) {q : ℝ} (hq1 : 1 < q)
    (hqM : q ≤ (M : ℝ) + 1) (n : ℕ) :
    (quasiGreedyExp M q n : ℕ) =
      min M (⌈q * piBase q (shiftSeq^[n] (quasiGreedyExp M q))⌉₊ - 1) := by
  rw [piBase_shift_quasiGreedyExp hM hq1 hqM n, quasiGreedyDigit_eq M q ⟨hq1, hqM⟩]; rfl

/-- For every `M` and `q`, `quasiGreedyExp M q` is an infinite sequence. -/
theorem isInfiniteSeq_quasiGreedyExp (M : ℕ) (q : ℝ) :
    IsInfiniteSeq (quasiGreedyExp M q) := by
  by_cases hq : 1 < q ∧ q ≤ (M : ℝ) + 1
  · have hM : 0 < M := by exact_mod_cast (by linarith : (0 : ℝ) < M)
    rw [isInfiniteSeq_iff]; right; intro N
    have hpos : 0 < piBase q (shiftSeq^[N] (quasiGreedyExp M q)) := by
      rw [piBase_shift_quasiGreedyExp hM hq.1 hq.2 N]; exact (quasiGreedyRem_bounds hq.1 hq.2 N).1
    obtain ⟨k, hk⟩ := Function.ne_iff.mp ((piBase_pos_iff hq.1).mp hpos)
    exact ⟨k + N, by omega, by simpa [shiftSeq_iterate] using hk⟩
  · rw [quasiGreedyExp_of_notMem_Ioc hq]; exact isInfiniteSeq_zero

private lemma piBase_shift_le_of_eq_prefix {M : ℕ} {q : ℝ} (hq : 1 < q)
    {c d : ℕ → Fin (M + 1)} {n : ℕ} (hpre : ∀ i < n, c i = d i)
    (hle : piBase q d ≤ piBase q c) :
    piBase q (shiftSeq^[n] d) ≤ piBase q (shiftSeq^[n] c) := by
  have h1 := piBase_eq_sum_add_shift hq d n; have h2 := piBase_eq_sum_add_shift hq c n
  have hsum : (∑ i ∈ Finset.range n, (c i : ℝ) / q ^ (i + 1)) =
      ∑ i ∈ Finset.range n, (d i : ℝ) / q ^ (i + 1) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hpre i (Finset.mem_range.mp hi)]
  rw [hsum] at h2
  have hdiv : piBase q (shiftSeq^[n] d) / q ^ n ≤ piBase q (shiftSeq^[n] c) / q ^ n := by linarith
  exact (div_le_div_iff_of_pos_right (pow_pos (by linarith) n)).mp hdiv

private lemma toLex_le_greedyExp_of_piBase_le {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq1 : 1 < q) (hqM : q ≤ (M : ℝ) + 1) {d : ℕ → Fin (M + 1)} (hd : piBase q d ≤ 1) :
    toLex d ≤ toLex (greedyExp M q) := by
  by_contra hnot; obtain ⟨n, hpre, hlt⟩ := lexLt_iff.mp (lt_of_not_ge hnot)
  have hdig := greedyExp_eq_greedyDigit_of_mem_Icc hM ⟨hq1.le, hqM⟩
  have htail_le : piBase q (shiftSeq^[n] d) ≤ greedyRem M q n := by
    rw [← piBase_shift_greedyExp hM hq1 hqM n]
    exact piBase_shift_le_of_eq_prefix hq1 hpre (by rw [piBase_greedyExp hM hq1 hqM]; exact hd)
  have hmin_lt : min M ⌊q * greedyRem M q n⌋₊ < M := by
    have hdn : (greedyExp M q n : ℕ) < (d n : ℕ) := hlt
    rw [hdig] at hdn; exact lt_of_lt_of_le hdn (Nat.le_of_lt_succ (d n).isLt)
  have hfloor_lt : ⌊q * greedyRem M q n⌋₊ < (d n : ℕ) := by
    have h1 : (greedyExp M q n : ℕ) = ⌊q * greedyRem M q n⌋₊ := by
      rw [hdig]; dsimp [greedyDigit]; exact min_eq_right (by omega)
    exact h1 ▸ hlt
  have hq_lt : q * greedyRem M q n < (d n : ℝ) := by
    have h2 : (⌊q * greedyRem M q n⌋₊ : ℝ) + 1 ≤ (d n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hfloor_lt
    linarith [Nat.lt_floor_add_one (q * greedyRem M q n)]
  have hshift_d := piBase_shift hq1 (shiftSeq^[n] d); rw [shiftSeq_iterate, zero_add] at hshift_d
  have hdiv1 : greedyRem M q n < (d n : ℝ) / q := by
    rw [lt_div_iff₀ (by linarith), mul_comm]; exact hq_lt
  linarith [div_nonneg (piBase_nonneg (by linarith : 0 ≤ q) (shiftSeq (shiftSeq^[n] d)))
    (by linarith : 0 ≤ q)]

/-- Every `q`-expansion of `1` is lexicographically `≤ greedyExp M q`. -/
theorem greedyExp_lex_maximal {M : ℕ} (hM : 0 < M) {q : ℝ} (hq1 : 1 < q)
    (hqM : q ≤ (M : ℝ) + 1) {d : ℕ → Fin (M + 1)} (hd : piBase q d = 1) :
    toLex d ≤ toLex (greedyExp M q) :=
  toLex_le_greedyExp_of_piBase_le hM hq1 hqM hd.le

private lemma toLex_le_quasiGreedyExp_of_piBase_le {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq1 : 1 < q) (hqM : q ≤ (M : ℝ) + 1) {d : ℕ → Fin (M + 1)}
    (hd_inf : IsInfiniteSeq d) (hd : piBase q d ≤ 1) :
    toLex d ≤ toLex (quasiGreedyExp M q) := by
  by_contra hnot; obtain ⟨n, hpre, hlt⟩ := lexLt_iff.mp (lt_of_not_ge hnot)
  have hdig := quasiGreedyDigit_eq M q ⟨hq1, hqM⟩
  have htail_le : piBase q (shiftSeq^[n] d) ≤ quasiGreedyRem M q n := by
    rw [← piBase_shift_quasiGreedyExp hM hq1 hqM n]
    exact piBase_shift_le_of_eq_prefix hq1 hpre (by rw [piBase_quasiGreedyExp hM hq1 hqM]; exact hd)
  have hmin_lt : min M (⌈q * quasiGreedyRem M q n⌉₊ - 1) < M := by
    have hdn : (quasiGreedyExp M q n : ℕ) < (d n : ℕ) := hlt
    rw [hdig] at hdn; exact lt_of_lt_of_le hdn (Nat.le_of_lt_succ (d n).isLt)
  have hceil_le : ⌈q * quasiGreedyRem M q n⌉₊ ≤ (d n : ℕ) := by
    have h1 : (quasiGreedyExp M q n : ℕ) = ⌈q * quasiGreedyRem M q n⌉₊ - 1 := by
      rw [hdig]; dsimp [quasiGreedyDigit]; exact min_eq_right (by omega)
    have hlt' : ⌈q * quasiGreedyRem M q n⌉₊ - 1 < (d n : ℕ) := h1 ▸ hlt
    have hpos : 0 < ⌈q * quasiGreedyRem M q n⌉₊ :=
      Nat.ceil_pos.mpr (mul_pos (by linarith) (quasiGreedyRem_bounds hq1 hqM n).1)
    omega
  have hq_le : q * quasiGreedyRem M q n ≤ (d n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hceil_le)
  have hd0 : d ≠ 0 := fun h0 ↦ by simp [h0] at hlt
  have htail_pos : 0 < piBase q (shiftSeq^[n + 1] d) :=
    (piBase_pos_iff hq1).mpr (shiftSeq_iterate_ne_zero_of_isInfiniteSeq hd_inf hd0 (n + 1))
  have hshift_d := piBase_shift hq1 (shiftSeq^[n] d)
  rw [shiftSeq_iterate, zero_add, show shiftSeq (shiftSeq^[n] d) = shiftSeq^[n + 1] d from
      (Function.iterate_succ_apply' shiftSeq n d).symm] at hshift_d
  have hdiv1 : quasiGreedyRem M q n ≤ (d n : ℝ) / q := by
    rw [le_div_iff₀ (by linarith), mul_comm]; exact hq_le
  linarith [div_pos htail_pos (by linarith : 0 < q)]

/-- Every infinite `q`-expansion of `1` is lexicographically `≤ quasiGreedyExp M q`. -/
theorem quasiGreedyExp_lex_maximal {M : ℕ} (hM : 0 < M) {q : ℝ} (hq1 : 1 < q)
    (hqM : q ≤ (M : ℝ) + 1) {d : ℕ → Fin (M + 1)} (hd_inf : IsInfiniteSeq d)
    (hd : piBase q d = 1) : toLex d ≤ toLex (quasiGreedyExp M q) :=
  toLex_le_quasiGreedyExp_of_piBase_le hM hq1 hqM hd_inf hd.le

end GreedyDefinitions

/-! ### Parry's Theorem -/

section ParryTheorem

/-- For `0 < M` and `q ∈ [1, M + 1]`, `quasiGreedyExp M q` is a quasi-greedy sequence. -/
theorem isQuasiGreedySeq_quasiGreedyExp {M : ℕ} (hM : 0 < M) :
    ∀ q ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1), IsQuasiGreedySeq (quasiGreedyExp M q) := by
  intro q hq; refine ⟨isInfiniteSeq_quasiGreedyExp M q, fun n hn ↦ ?_⟩
  rcases eq_or_lt_of_le hq.1 with rfl | hq1
  · rw [quasiGreedyExp_one, show shiftSeq^[n + 1] (0 : ℕ → Fin (M + 1)) = 0 by ext k; simp]
  · have hdig := quasiGreedyDigit_eq M q ⟨hq1, hq.2⟩
    have hlt_M : min M (⌈q * quasiGreedyRem M q n⌉₊ - 1) < M := by
      have hqn : (quasiGreedyExp M q n : ℕ) < M := hn; rwa [hdig] at hqn
    have hc_pos := Nat.ceil_pos.mpr (mul_pos (by linarith) (quasiGreedyRem_bounds hq1 hq.2 n).1)
    have hrem_le : quasiGreedyRem M q (n + 1) ≤ 1 := by
      simp only [quasiGreedyRem]
      rw [min_eq_right (by omega), Nat.cast_sub hc_pos, Nat.cast_one]
      linarith [Nat.le_ceil (q * quasiGreedyRem M q n)]
    exact toLex_le_quasiGreedyExp_of_piBase_le hM hq1 hq.2
      ((isInfiniteSeq_quasiGreedyExp M q).shift_iterate (n + 1))
      (by rw [piBase_shift_quasiGreedyExp hM hq1 hq.2 (n + 1)]; exact hrem_le)

/-- For `0 < M` and `q ∈ [1, M + 1]`, `greedyExp M q` is a greedy sequence. -/
theorem isGreedySeq_greedyExp {M : ℕ} (hM : 0 < M) :
    ∀ q ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1), IsGreedySeq (greedyExp M q) := by
  intro q hq n hn
  rcases eq_or_lt_of_le hq.1 with rfl | hq1
  · rw [greedyExp_one hM, show shiftSeq^[n + 1] (appendZeroSeq [(⟨1, by omega⟩ : Fin (M + 1))]) =
      0 by ext k; rw [shiftSeq_iterate, appendZeroSeq_of_le _ (by simp; omega)]; rfl]
    exact ⟨0, fun i hi ↦ (Nat.not_lt_zero _ hi).elim, by
      dsimp only [Pi.toLex_apply]; rw [Pi.zero_apply, appendZeroSeq_of_lt _ (by simp)]
      exact Fin.lt_def.mpr (by simp)⟩
  · have hdig := greedyExp_eq_greedyDigit_of_mem_Icc hM hq
    have hlt_M : min M ⌊q * greedyRem M q n⌋₊ < M := by
      have hgn : (greedyExp M q n : ℕ) < M := hn; rwa [hdig] at hgn
    have hrem_lt : greedyRem M q (n + 1) < 1 := by
      simp only [greedyRem]; rw [min_eq_right (by omega)]
      linarith [Nat.lt_floor_add_one (q * greedyRem M q n)]
    have hpi_tail : piBase q (shiftSeq^[n + 1] (greedyExp M q)) < 1 := by
      rw [piBase_shift_greedyExp hM hq1 hq.2 (n + 1)]; exact hrem_lt
    refine lt_of_le_of_ne (toLex_le_greedyExp_of_piBase_le hM hq1 hq.2 hpi_tail.le) fun heq ↦ ?_
    linarith [piBase_greedyExp hM hq1 hq.2, (toLex.injective heq) ▸ hpi_tail]

/-- On `[1, M + 1]`, `q ↦ toLex (quasiGreedyExp M q)` is strictly increasing. -/
theorem strictMonoOn_toLex_quasiGreedyExp {M : ℕ} (hM : 0 < M) :
    StrictMonoOn (fun q ↦ toLex (quasiGreedyExp M q)) (Set.Icc (1 : ℝ) ((M : ℝ) + 1)) := by
  intro q hq r hr hqr; dsimp only
  rcases eq_or_lt_of_le hq.1 with rfl | hq1
  · rw [quasiGreedyExp_one]
    have hne : quasiGreedyExp M r ≠ 0 := fun h0 ↦ by
      have := piBase_quasiGreedyExp hM hqr hr.2; simp [h0] at this
    have hle : toLex (0 : ℕ → Fin (M + 1)) ≤ toLex (quasiGreedyExp M r) := by
      rw [lexLe_iff_prefix]; intro n _; exact Fin.zero_le _
    exact lt_of_le_of_ne hle fun heq ↦ hne (toLex.injective heq).symm
  · have hr1 : 1 < r := lt_trans hq1 hqr
    have hq_ne : quasiGreedyExp M q ≠ 0 := fun h0 ↦ by
      have := piBase_quasiGreedyExp hM hq1 hq.2; simp [h0] at this
    have hpi_lt : piBase r (quasiGreedyExp M q) < 1 :=
      (strictAntiOn_piBase_base hq_ne hq1 hr1 hqr).trans_eq (piBase_quasiGreedyExp hM hq1 hq.2)
    refine lt_of_le_of_ne (toLex_le_quasiGreedyExp_of_piBase_le hM hr1 hr.2
      (isInfiniteSeq_quasiGreedyExp M q) hpi_lt.le) fun heq ↦ ?_
    rw [toLex.injective heq, piBase_quasiGreedyExp hM hr1 hr.2] at hpi_lt; exact lt_irrefl 1 hpi_lt

/-- On `[1, M + 1]`, `q ↦ toLex (greedyExp M q)` is strictly increasing. -/
theorem strictMonoOn_toLex_greedyExp {M : ℕ} (hM : 0 < M) :
    StrictMonoOn (fun q ↦ toLex (greedyExp M q)) (Set.Icc (1 : ℝ) ((M : ℝ) + 1)) := by
  intro q hq r hr hqr; dsimp only; have hr1 : 1 < r := lt_of_le_of_lt hq.1 hqr
  have hpi_lt : piBase r (greedyExp M q) < 1 := by
    rcases eq_or_lt_of_le hq.1 with rfl | hq1
    · rw [greedyExp_one hM, piBase_shift hr1]
      have hshift0 : shiftSeq (appendZeroSeq [(⟨1, by omega⟩ : Fin (M + 1))]) = 0 := by
        simpa using shiftSeq_iterate_appendZeroSeq [(⟨1, by omega⟩ : Fin (M + 1))]
      rw [hshift0, piBase_zero, appendZeroSeq_apply, prependWord_of_lt _ _ (by simp)]
      simp only [List.getElem_cons_zero, Fin.val_mk, Nat.cast_one, zero_div, add_zero, one_div]
      exact inv_lt_one_of_one_lt₀ hr1
    · have hq_ne : greedyExp M q ≠ 0 := fun h0 ↦ by
        have := piBase_greedyExp hM hq1 hq.2; simp [h0] at this
      exact (strictAntiOn_piBase_base hq_ne hq1 hr1 hqr).trans_eq (piBase_greedyExp hM hq1 hq.2)
  refine lt_of_le_of_ne (toLex_le_greedyExp_of_piBase_le hM hr1 hr.2 hpi_lt.le) fun heq ↦ ?_
  rw [toLex.injective heq, piBase_greedyExp hM hr1 hr.2] at hpi_lt; exact lt_irrefl 1 hpi_lt

private lemma exists_base_piBase_eq_one {M : ℕ} (hM : 0 < M) {d : ℕ → Fin (M + 1)}
    {q₁ : ℝ} (hq₁1 : 1 < q₁) (hq₁M : q₁ ≤ (M : ℝ) + 1) (hgt : 1 < piBase q₁ d) :
    ∃ q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1), piBase q d = 1 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM; have hM1 : 1 < (M : ℝ) + 1 := by linarith
  have htop : piBase ((M : ℝ) + 1) d ≤ 1 := by
    have hle := piBase_le hM1 d; rwa [add_sub_cancel_right, div_self hM_pos.ne'] at hle
  obtain ⟨q, hq_mem, hq_eq⟩ := intermediate_value_Icc' hq₁M
    ((continuousOn_piBase_base d).mono fun x hx ↦ lt_of_lt_of_le hq₁1 hx.1) ⟨htop, hgt.le⟩
  exact ⟨q, ⟨lt_of_lt_of_le hq₁1 hq_mem.1, hq_mem.2⟩, hq_eq⟩

/-- Parry's theorem for quasi-greedy sequences (`thm:univoque-parry` (1)):
`q ↦ toLex (quasiGreedyExp M q)` is a bijection from `[1, M + 1]` onto the set of
quasi-greedy sequences. -/
theorem bijOn_quasiGreedyExp {M : ℕ} (hM : 0 < M) :
    Set.BijOn (fun q ↦ toLex (quasiGreedyExp M q)) (Set.Icc (1 : ℝ) ((M : ℝ) + 1))
      {α : Lex (ℕ → Fin (M + 1)) | IsQuasiGreedySeq (ofLex α)} := by
  refine ⟨fun q hq ↦ isQuasiGreedySeq_quasiGreedyExp hM q hq,
    (strictMonoOn_toLex_quasiGreedyExp hM).injOn, fun α hα ↦ ?_⟩
  have hα' : IsQuasiGreedySeq (ofLex α) := hα
  by_cases h0 : ofLex α = 0
  · refine ⟨1, ⟨le_rfl, by linarith⟩, ?_⟩
    rw [← toLex_ofLex α]; exact congrArg toLex (by rw [quasiGreedyExp_one, h0])
  · have hM1 : (1 : ℝ) < (M : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hM
    have hev : ∀ᶠ q : ℝ in 𝓝[>] 1,
        q ∈ Set.Ioi 1 ∧ q < (M : ℝ) + 1 ∧ 1 < piBase q (ofLex α) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hM1),
        (tendsto_piBase_nhdsGT_one hα'.1 h0) (Ioi_mem_atTop 1)] with q h1 h2 h3
      exact ⟨h1, h2, h3⟩
    obtain ⟨q₁, hq₁1, hq₁M, hpi_gt⟩ := hev.exists
    obtain ⟨q, hq_mem, hq_eq⟩ := exists_base_piBase_eq_one hM hq₁1 hq₁M.le hpi_gt
    refine ⟨q, ⟨hq_mem.1.le, hq_mem.2⟩, ?_⟩; rw [← toLex_ofLex α]
    have hle1 := quasiGreedyExp_lex_maximal hM hq_mem.1 hq_mem.2 hα'.1 hq_eq
    have hle2 : toLex (quasiGreedyExp M q) ≤ toLex (ofLex α) := by
      refine toLex_quasiGreedy_le_of_piBase_le hq_mem.1 hα' hq_eq.le
        (isInfiniteSeq_quasiGreedyExp M q) ?_
      rw [hq_eq, piBase_quasiGreedyExp hM hq_mem.1 hq_mem.2]
    exact le_antisymm hle2 hle1

/-- Parry's theorem for greedy sequences (`thm:univoque-parry` (2)):
`q ↦ toLex (greedyExp M q)` is a bijection from `[1, M + 1]` onto the set of greedy sequences. -/
theorem bijOn_greedyExp {M : ℕ} (hM : 0 < M) :
    Set.BijOn (fun q ↦ toLex (greedyExp M q)) (Set.Icc (1 : ℝ) ((M : ℝ) + 1))
      {β : Lex (ℕ → Fin (M + 1)) | IsGreedySeq (ofLex β)} := by
  refine ⟨fun q hq ↦ isGreedySeq_greedyExp hM q hq,
    (strictMonoOn_toLex_greedyExp hM).injOn, fun β hβ ↦ ?_⟩
  have hβ' : IsGreedySeq (ofLex β) := hβ; let b := ofLex β
  have hb0 : b 0 ≠ 0 := by
    intro hb0
    have hb0_lt : b 0 < Fin.last M := by rw [hb0, Fin.lt_def, Fin.val_zero, Fin.val_last]; exact hM
    by_cases hzero : b = 0
    · have hlt := hβ' 0 hb0_lt; have hshift : shiftSeq^[1] b = 0 := by ext k; simp [hzero]
      change toLex (shiftSeq^[1] b) < toLex b at hlt
      rw [hshift, hzero] at hlt; exact lt_irrefl _ hlt
    · classical
      have hne := Function.ne_iff.mp hzero; let k := Nat.find hne
      have hk_spec : b k ≠ 0 := Nat.find_spec hne
      have hk_min : ∀ i < k, b i = 0 := fun i hi ↦ not_not.mp (Nat.find_min hne hi)
      have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hk_spec (by rw [hk0]; exact hb0)
      have hlt_shift : toLex b < toLex (shiftSeq^[1] b) := ⟨k - 1, fun i hi ↦ by
          dsimp only [Pi.toLex_apply]
          rw [shiftSeq_iterate, hk_min i (by omega), hk_min (i + 1) (by omega)], by
          dsimp only [Pi.toLex_apply]
          rw [shiftSeq_iterate, Nat.sub_add_cancel hk_pos, hk_min (k - 1) (by omega)]
          exact Fin.pos_iff_ne_zero.mpr hk_spec⟩
      exact lt_irrefl (toLex b) (hlt_shift.trans (hβ' 0 hb0_lt))
  let w₁ : ℕ → Fin (M + 1) := appendZeroSeq [(⟨1, by omega⟩ : Fin (M + 1))]
  by_cases hbw : b = w₁
  · refine ⟨1, ⟨le_rfl, by linarith⟩, ?_⟩
    rw [← toLex_ofLex β]; change toLex (greedyExp M 1) = toLex b; rw [greedyExp_one hM, hbw]
  · have hex : ∃ N : ℕ, (1 : ℝ) < ∑ i ∈ Finset.range N, (b i : ℝ) := by
      have hb0_pos : 1 ≤ (b 0 : ℕ) := Nat.succ_le_of_lt (Fin.pos_iff_ne_zero.mpr hb0)
      rcases eq_or_lt_of_le hb0_pos with hb01 | hb0gt
      · have hne_k : ∃ k, 1 ≤ k ∧ b k ≠ 0 := by
          by_contra hnone; apply hbw; ext n; cases n with
          | zero => simp [w₁, appendZeroSeq_apply, ← hb01]
          | succ n =>
            have hn : b (n + 1) = 0 := not_not.mp fun h ↦ hnone ⟨n + 1, by omega, h⟩
            simp [w₁, appendZeroSeq_apply, hn]
        obtain ⟨k, hk1, hbk⟩ := hne_k; refine ⟨k + 1, ?_⟩
        have hsum2 := Finset.add_le_sum (f := fun i ↦ (b i : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
          (Finset.mem_range.mpr (Nat.succ_pos k)) (Finset.mem_range.mpr (Nat.lt_succ_self k))
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hk1))
        have hbk_pos : (1 : ℝ) ≤ (b k : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Fin.pos_iff_ne_zero.mpr hbk)
        have hb0_real : (b 0 : ℝ) = 1 := by exact_mod_cast hb01.symm
        linarith
      · exact ⟨1, by simpa using (by exact_mod_cast hb0gt : (1 : ℝ) < (b 0 : ℝ))⟩
    obtain ⟨N, hN⟩ := hex
    have hlim : Tendsto (fun q : ℝ ↦ ∑ i ∈ Finset.range N, (b i : ℝ) / q ^ (i + 1))
        (𝓝[>] 1) (𝓝 (∑ i ∈ Finset.range N, (b i : ℝ))) :=
      tendsto_finsetSum (Finset.range N) fun i _ ↦ by
        have hc : ContinuousWithinAt (fun q : ℝ ↦ (b i : ℝ) / q ^ (i + 1)) (Set.Ioi 1) 1 :=
          (continuousAt_const.div (continuousAt_id.pow _) (by norm_num)).continuousWithinAt
        simpa using hc.tendsto
    have hM1 : (1 : ℝ) < (M : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hM
    have hev1 : ∀ᶠ q : ℝ in 𝓝[>] 1, q ∈ Set.Ioi 1 := self_mem_nhdsWithin
    have hev2 : ∀ᶠ q : ℝ in 𝓝[>] 1, q < (M : ℝ) + 1 := nhdsWithin_le_nhds (Iio_mem_nhds hM1)
    have hev3 : ∀ᶠ q : ℝ in 𝓝[>] 1, 1 < ∑ i ∈ Finset.range N, (b i : ℝ) / q ^ (i + 1) :=
      hlim (Ioi_mem_nhds hN)
    obtain ⟨q₁, hq₁1, hq₁M, hsum_gt⟩ := (hev1.and (hev2.and hev3)).exists
    have hq₁_gt1 : 1 < q₁ := hq₁1
    have hpi_gt : 1 < piBase q₁ b := by
      rw [piBase_def]
      exact lt_of_lt_of_le hsum_gt
        ((summable_piBase hq₁_gt1 b).sum_le_tsum (Finset.range N)
          (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)))
    obtain ⟨q, hq_mem, hq_eq⟩ := exists_base_piBase_eq_one hM hq₁_gt1 hq₁M.le hpi_gt
    refine ⟨q, ⟨hq_mem.1.le, hq_mem.2⟩, ?_⟩; rw [← toLex_ofLex β]
    have hle1 : toLex b ≤ toLex (greedyExp M q) :=
      greedyExp_lex_maximal hM hq_mem.1 hq_mem.2 hq_eq
    have hle2 : toLex (greedyExp M q) ≤ toLex b := by
      refine toLex_greedy_le_of_piBase_le hq_mem.1 hβ' hq_eq.le ?_
      rw [hq_eq, piBase_greedyExp hM hq_mem.1 hq_mem.2]
    exact le_antisymm hle2 hle1

/-- For `q ∈ [1, M + 1]`, `greedyExp M q` is infinite if and only if
`greedyExp M q = quasiGreedyExp M q` (`thm:univoque-parry` (3)). -/
theorem isInfiniteSeq_greedyExp_iff {M : ℕ} (hM : 0 < M) :
    ∀ q ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1),
      IsInfiniteSeq (greedyExp M q) ↔ greedyExp M q = quasiGreedyExp M q := by
  intro q hq
  refine ⟨fun hinf ↦ ?_, fun heq ↦ heq ▸ isInfiniteSeq_quasiGreedyExp M q⟩
  rcases eq_or_lt_of_le hq.1 with rfl | hq1
  · exfalso; rw [greedyExp_one hM] at hinf
    have hne : appendZeroSeq [(⟨1, by omega⟩ : Fin (M + 1))] ≠ 0 := fun h0 ↦ by
      have h00 := congrFun h0 0; simp [appendZeroSeq_apply] at h00
    obtain ⟨n, hn, hdn⟩ := (isInfiniteSeq_iff_forall_ne_zero hne).mp hinf 1
    exact hdn (appendZeroSeq_of_le _ (by simpa using hn))
  · have hpi_g := piBase_greedyExp hM hq1 hq.2
    have hpi_qg := piBase_quasiGreedyExp hM hq1 hq.2
    have hle1 : toLex (greedyExp M q) ≤ toLex (quasiGreedyExp M q) :=
      quasiGreedyExp_lex_maximal hM hq1 hq.2 hinf hpi_g
    have hle2 : toLex (quasiGreedyExp M q) ≤ toLex (greedyExp M q) := by
      refine toLex_greedy_le_of_piBase_le hq1 (isGreedySeq_greedyExp hM q hq) hpi_g.le ?_
      rw [hpi_g, hpi_qg]
    exact toLex.injective (le_antisymm hle1 hle2)

private lemma fin_val_sub_one_real {M : ℕ} {a : Fin (M + 1)} (ha : 0 < a) :
    ((a - 1 : Fin (M + 1)) : ℝ) = (a : ℝ) - 1 := by
  have ha_pos : 0 < a.val := ha
  have hM : 0 < M := by have := a.isLt; omega
  have h1 : ((1 : Fin (M + 1)) : ℕ) = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ hM)
  have hfin : (1 : Fin (M + 1)) ≤ a := by rw [Fin.le_def, h1]; exact ha_pos
  have hnat : ((a - 1 : Fin (M + 1)) : ℕ) = a.val - 1 := by rw [Fin.sub_val_of_le hfin, h1]
  rw [hnat, Nat.cast_sub ha_pos, Nat.cast_one]

/-- When `greedyExp M q = appendZeroSeq w` with nonempty `w` and `0 < w.getLast hw`,
`quasiGreedyExp M q` is the purely periodic sequence `(wordPred w)^∞` (`thm:univoque-parry` (3)). -/
theorem quasiGreedyExp_eq_periodicSeq_of_appendZeroSeq {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Icc (1 : ℝ) ((M : ℝ) + 1)) {w : List (Fin (M + 1))} (hw : w ≠ [])
    (hlast : 0 < w.getLast hw) (hgreedy : greedyExp M q = appendZeroSeq w) :
    quasiGreedyExp M q =
      periodicSeq (wordPred w) (by simpa [wordPred_length] using List.length_pos_of_ne_nil hw) := by
  have hm_pos : 0 < w.length := List.length_pos_of_ne_nil hw
  let w' := wordPred w
  have hw'_pos : 0 < w'.length := by simpa [w', wordPred_length] using hm_pos
  let α := periodicSeq w' hw'_pos
  have hα_lt : ∀ i (hi : i < w.length - 1), α i = w[i] := fun i hi ↦ by
    dsimp only [α]
    rw [periodicSeq_of_lt _ _ (by simpa [w', wordPred_length] using (by omega : i < w.length))]
    exact wordPred_getElem_of_lt w (by omega)
  rcases eq_or_lt_of_le hq.1 with rfl | hq1
  · rw [greedyExp_one hM] at hgreedy
    have hm1 : w.length = 1 := by
      by_contra hne1
      have hge2 : 2 ≤ w.length := by omega
      have hz := congrFun hgreedy (w.length - 1)
      rw [appendZeroSeq_of_le _ (by simp; omega),
        appendZeroSeq_of_lt w (Nat.sub_lt hm_pos zero_lt_one)] at hz
      rw [List.getLast_eq_getElem] at hlast
      rw [← hz] at hlast; exact lt_irrefl 0 hlast
    have hval0 : w[0] = ⟨1, by omega⟩ := by
      have hz := congrFun hgreedy 0
      rw [appendZeroSeq_of_lt _ (by simp), appendZeroSeq_of_lt _ hm_pos] at hz; exact hz.symm
    ext n; rw [quasiGreedyExp_one, periodicSeq_apply]
    have hmod : n % w'.length = 0 := by rw [wordPred_length, hm1, Nat.mod_one]
    simp only [hmod, w', wordPred_getElem, hm1, lt_self_iff_false, ↓reduceIte, Pi.zero_apply]
    have hpos0 : 0 < w[0] := by simpa [List.getLast_eq_getElem, hm1] using hlast
    have h11 : (1 : Fin (M + 1)) = ⟨1, by omega⟩ := by
      ext; exact Nat.mod_eq_of_lt (Nat.succ_lt_succ hM)
    have hsub : (if 0 < w[0] then w[0] - 1 else w[0]) = 0 := by
      rw [ite_eq_left hpos0, hval0, ← h11, sub_self]
    exact congrArg Fin.val hsub.symm
  · have hpi_b : piBase q (appendZeroSeq w) = 1 := by
      rw [← hgreedy]; exact piBase_greedyExp hM hq1 hq.2
    have hsum_w : ∑ i ∈ Finset.range w.length, (appendZeroSeq w i : ℝ) / q ^ (i + 1) = 1 := by
      have hsplit := piBase_eq_sum_add_shift hq1 (appendZeroSeq w) w.length
      rw [hpi_b, shiftSeq_iterate_appendZeroSeq, piBase_zero, zero_div, add_zero] at hsplit
      exact hsplit.symm
    have hsum_w' : ∑ i ∈ Finset.range w.length, (α i : ℝ) / q ^ (i + 1) = 1 - 1 / q ^ w.length := by
      have hsub1 : w.length = (w.length - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
      have hsum_split : ∑ i ∈ Finset.range (w.length - 1),
          (appendZeroSeq w i : ℝ) / q ^ (i + 1) +
          (appendZeroSeq w (w.length - 1) : ℝ) / q ^ w.length = 1 := by
        nth_rw 1 [hsub1] at hsum_w; rw [Finset.sum_range_succ] at hsum_w
        simpa [← hsub1] using hsum_w
      rw [hsub1, Finset.sum_range_succ, ← hsub1]
      have hpre : ∑ i ∈ Finset.range (w.length - 1), (α i : ℝ) / q ^ (i + 1) =
          ∑ i ∈ Finset.range (w.length - 1), (appendZeroSeq w i : ℝ) / q ^ (i + 1) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hi_lt : i < w.length - 1 := Finset.mem_range.mp hi
          rw [hα_lt i hi_lt, appendZeroSeq_of_lt w (by omega)]
      have hlast_eq : (α (w.length - 1) : ℝ) = (appendZeroSeq w (w.length - 1) : ℝ) - 1 := by
        have hlt_w : w.length - 1 < w.length := Nat.sub_lt hm_pos zero_lt_one
        have hlt_w' : w.length - 1 < w'.length := by simpa [w', wordPred_length] using hlt_w
        dsimp only [α]; rw [periodicSeq_of_lt _ _ hlt_w', appendZeroSeq_of_lt w hlt_w]
        simp only [w', wordPred_getElem, Nat.sub_add_cancel hm_pos, lt_self_iff_false, ↓reduceIte]
        have hpos_last : 0 < w[w.length - 1] := by simpa [List.getLast_eq_getElem] using hlast
        rw [ite_eq_left hpos_last]; exact fin_val_sub_one_real hpos_last
      rw [hpre, hlast_eq, sub_div]; linarith
    have hpi_α : piBase q α = 1 := by
      have hsplit := piBase_eq_sum_add_shift hq1 α w.length
      have hper : shiftSeq^[w.length] α = α := by
        simpa [w', wordPred_length] using shiftSeq_iterate_periodicSeq w' hw'_pos
      rw [hper, hsum_w'] at hsplit
      have hne0 : 1 - 1 / q ^ w.length ≠ 0 := by
        have : 1 / q ^ w.length < 1 := (div_lt_one (by positivity)).mpr (one_lt_pow₀ hq1 hm_pos.ne')
        linarith
      exact mul_left_cancel₀ hne0 (by
        calc (1 - 1 / q ^ w.length) * piBase q α = piBase q α - piBase q α / q ^ w.length := by ring
          _ = 1 - 1 / q ^ w.length := by linarith [hsplit]
          _ = (1 - 1 / q ^ w.length) * 1 := by ring)
    have hα_qg : IsQuasiGreedySeq α := by
      refine ⟨isInfiniteSeq_periodicSeq w' hw'_pos, fun n hn ↦ ?_⟩
      let r := n % w.length; have hr_lt : r < w.length := Nat.mod_lt n hm_pos
      have hshift_eq : shiftSeq^[n + 1] α = shiftSeq^[r + 1] α := by
        ext k; simp only [shiftSeq_iterate, α, periodicSeq_apply]
        have hmod : (k + (n + 1)) % w'.length = (k + (r + 1)) % w'.length := by
          rw [wordPred_length, Nat.add_mod k (n + 1), Nat.add_mod k (r + 1),
            show (n + 1) % w.length = (r + 1) % w.length by
              rw [Nat.add_mod, Nat.add_mod r 1, Nat.mod_mod]]
        simp_rw [hmod]
      rw [hshift_eq]
      rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hr_lt) with hr_lt_pred | hr_eq
      · have hr_w : α r < Fin.last M := by
          have hr_eq_n : α r = α n := by
            dsimp only [α]; simp only [periodicSeq_apply]
            congr 1; rw [wordPred_length]; exact Nat.mod_mod n w.length
          rwa [hr_eq_n]
        have hβ_lt : toLex (shiftSeq^[r + 1] (appendZeroSeq w)) < toLex (appendZeroSeq w) := by
          rw [← hgreedy]; refine isGreedySeq_greedyExp hM q hq r ?_
          rw [hgreedy, appendZeroSeq_of_lt w hr_lt, ← hα_lt r hr_lt_pred]; exact hr_w
        let L := w.length - (r + 1); obtain ⟨k, hpre_k, hlt_k⟩ := lexLt_iff.mp hβ_lt
        have hpre_w : ∀ i < k, i < L - 1 → α (i + (r + 1)) = α i := fun i hik hiL ↦ by
          have hbi := hpre_k i hik
          rw [shiftSeq_iterate, appendZeroSeq_of_lt w (by omega),
            appendZeroSeq_of_lt w (by omega)] at hbi
          rw [hα_lt (i + (r + 1)) (by omega), hα_lt i (by omega), hbi]
        by_cases hkL : k < L
        · refine le_of_lt ⟨k, fun i hi ↦ ?_, ?_⟩
          · dsimp only [Pi.toLex_apply]; rw [shiftSeq_iterate]; exact hpre_w i hi (by omega)
          · rw [shiftSeq_iterate, appendZeroSeq_of_lt w (by omega),
              appendZeroSeq_of_lt w (by omega)] at hlt_k
            have hαrk : α (k + (r + 1)) ≤ w[k + (r + 1)] := by
              dsimp only [α]; rw [periodicSeq_of_lt _ _ (by simpa [w', wordPred_length] using
                (by omega : k + (r + 1) < w.length))]
              simp only [w', wordPred_getElem]; split_ifs with h1 h2
              · exact le_rfl
              · rw [Fin.le_def]; exact_mod_cast (by linarith [fin_val_sub_one_real h2] :
                    ((w[k + (r + 1)] - 1 : Fin (M + 1)).val : ℝ) ≤ (w[k + (r + 1)].val : ℝ))
              · exact le_rfl
            dsimp only [Pi.toLex_apply]; rw [shiftSeq_iterate, hα_lt k (by omega)]
            exact lt_of_le_of_lt hαrk hlt_k
        · refine le_of_lt ⟨L - 1, fun i hi ↦ ?_, ?_⟩
          · dsimp only [Pi.toLex_apply]; rw [shiftSeq_iterate]; exact hpre_w i (by omega) hi
          · have hbL := hpre_k (L - 1) (by omega)
            rw [shiftSeq_iterate, appendZeroSeq_of_lt w (by omega),
              appendZeroSeq_of_lt w (by omega)] at hbL
            have hidx : L - 1 + (r + 1) = w.length - 1 := by omega
            have hbL' : w[w.length - 1] = w[L - 1] := by convert hbL using 2; exact hidx.symm
            have hαrL : α (w.length - 1) < w[w.length - 1] := by
              dsimp only [α]; rw [periodicSeq_of_lt _ _ (by simpa [w', wordPred_length] using
                (Nat.sub_lt hm_pos zero_lt_one))]
              simp only [w', wordPred_getElem, Nat.sub_add_cancel hm_pos, lt_self_iff_false,
                ↓reduceIte]
              have hpos_last : 0 < w[w.length - 1] := by simpa [List.getLast_eq_getElem] using hlast
              rw [ite_eq_left hpos_last, Fin.lt_def]; exact_mod_cast (by
                linarith [fin_val_sub_one_real hpos_last] :
                  ((w[w.length - 1] - 1 : Fin (M + 1)).val : ℝ) < (w[w.length - 1].val : ℝ))
            dsimp only [Pi.toLex_apply]
            rw [shiftSeq_iterate, hidx, hα_lt (L - 1) (by omega), ← hbL']; exact hαrL
      · have hper : shiftSeq^[w.length] α = α := by
          simpa [w', wordPred_length] using shiftSeq_iterate_periodicSeq w' hw'_pos
        rw [show r + 1 = w.length by omega, hper]
    have hle1 := quasiGreedyExp_lex_maximal hM hq1 hq.2 (isInfiniteSeq_periodicSeq w' hw'_pos) hpi_α
    have hle2 := toLex_quasiGreedy_le_of_piBase_le hq1 hα_qg hpi_α.le
      (isInfiniteSeq_quasiGreedyExp M q) (by rw [hpi_α, piBase_quasiGreedyExp hM hq1 hq.2])
    exact toLex.injective (le_antisymm hle1 hle2).symm

private lemma quasiGreedyRem_ceil_eventually {M : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1)) (n : ℕ)
    (htend : Tendsto (fun r ↦ quasiGreedyRem M r n) (𝓝[Set.Icc (1 : ℝ) q] q)
      (𝓝 (quasiGreedyRem M q n)))
    (hle : ∀ᶠ r in 𝓝[Set.Icc (1 : ℝ) q] q, quasiGreedyRem M r n ≤ quasiGreedyRem M q n) :
    ∀ᶠ r in 𝓝[Set.Icc (1 : ℝ) q] q, 1 < r ∧
      ⌈r * quasiGreedyRem M r n⌉₊ = ⌈q * quasiGreedyRem M q n⌉₊ ∧
      r * quasiGreedyRem M r n ≤ q * quasiGreedyRem M q n := by
  have hq0 : 0 < q := by linarith [hq.1]
  have hk_pos : 0 < ⌈q * quasiGreedyRem M q n⌉₊ :=
    Nat.ceil_pos.mpr (mul_pos hq0 (quasiGreedyRem_bounds hq.1 hq.2 n).1)
  have hk_lb : ((⌈q * quasiGreedyRem M q n⌉₊ - 1 : ℕ) : ℝ) < q * quasiGreedyRem M q n :=
    Nat.lt_ceil.mp (by omega)
  have htend_mul : Tendsto (fun r ↦ r * quasiGreedyRem M r n) (𝓝[Set.Icc (1 : ℝ) q] q)
      (𝓝 (q * quasiGreedyRem M q n)) := continuousWithinAt_id.tendsto.mul htend
  have hev_gt1 : ∀ᶠ r : ℝ in 𝓝[Set.Icc (1 : ℝ) q] q, 1 < r :=
    nhdsWithin_le_nhds (Ioi_mem_nhds hq.1)
  filter_upwards [htend_mul (Ioi_mem_nhds hk_lb), hle, hev_gt1, self_mem_nhdsWithin] with r
    hr_lb hr_le hr1 hr_mem
  have hry_nn := (quasiGreedyRem_bounds hr1 (hr_mem.2.trans hq.2) n).1.le
  have hmul_le := mul_le_mul hr_mem.2 hr_le hry_nn hq0.le
  exact ⟨hr1, (Nat.ceil_eq_iff hk_pos.ne').mpr ⟨hr_lb, hmul_le.trans (Nat.le_ceil _)⟩, hmul_le⟩

private lemma quasiGreedyRem_tendsto_left {M : ℕ} (_ : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1)) (n : ℕ) :
    Tendsto (fun r ↦ quasiGreedyRem M r n) (𝓝[Set.Icc (1 : ℝ) q] q)
      (𝓝 (quasiGreedyRem M q n)) ∧
      ∀ᶠ r in 𝓝[Set.Icc (1 : ℝ) q] q, quasiGreedyRem M r n ≤ quasiGreedyRem M q n := by
  induction n with
  | zero => exact ⟨tendsto_const_nhds, Eventually.of_forall fun _ ↦ le_rfl⟩
  | succ n ih =>
    have hceil_ev := quasiGreedyRem_ceil_eventually hq n ih.1 ih.2
    have htend_mul : Tendsto (fun r ↦ r * quasiGreedyRem M r n) (𝓝[Set.Icc (1 : ℝ) q] q)
        (𝓝 (q * quasiGreedyRem M q n)) := continuousWithinAt_id.tendsto.mul ih.1
    refine ⟨Tendsto.congr' ?_
        (htend_mul.sub_const ((min M (⌈q * quasiGreedyRem M q n⌉₊ - 1) : ℕ) : ℝ)), ?_⟩
    · filter_upwards [hceil_ev] with r hr; simp only [quasiGreedyRem, hr.2.1]
    · filter_upwards [hceil_ev] with r hr; simp only [quasiGreedyRem, hr.2.1]; linarith [hr.2.2]

/-- `quasiGreedyExp M` is left-continuous on `(1, M + 1]` (`thm:univoque-parry` (4)). -/
theorem continuousWithinAt_quasiGreedyExp_Iic {M : ℕ} (hM : 0 < M) :
    ∀ q ∈ Set.Ioc (1 : ℝ) ((M : ℝ) + 1),
      ContinuousWithinAt (quasiGreedyExp M) (Set.Icc 1 q) q := by
  intro q hq; rw [continuousWithinAt_pi]; intro n
  rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
  obtain ⟨htend_n, hle_n⟩ := quasiGreedyRem_tendsto_left hM hq n
  filter_upwards [quasiGreedyRem_ceil_eventually hq n htend_n hle_n, self_mem_nhdsWithin] with r
    hr hr_mem
  rw [quasiGreedyDigit_eq M r ⟨hr.1, hr_mem.2.trans hq.2⟩, quasiGreedyDigit_eq M q ⟨hq.1, hq.2⟩]
  simp only [quasiGreedyDigit, hr.2.1]

private lemma greedyRem_floor_eventually {M : ℕ} {q : ℝ}
    (hq : q ∈ Set.Ico (1 : ℝ) ((M : ℝ) + 1)) (n : ℕ) (hx_nn : 0 ≤ greedyRem M q n)
    (htend : Tendsto (fun r ↦ greedyRem M r n) (𝓝[Set.Icc q ((M : ℝ) + 1)] q)
      (𝓝 (greedyRem M q n)))
    (hle : ∀ᶠ r in 𝓝[Set.Icc q ((M : ℝ) + 1)] q, greedyRem M q n ≤ greedyRem M r n) :
    ∀ᶠ r in 𝓝[Set.Icc q ((M : ℝ) + 1)] q,
      ⌊r * greedyRem M r n⌋₊ = ⌊q * greedyRem M q n⌋₊ ∧
      q * greedyRem M q n ≤ r * greedyRem M r n := by
  have hq0 : 0 < q := by linarith [hq.1]
  have hmul_nn : 0 ≤ q * greedyRem M q n := mul_nonneg hq0.le hx_nn
  have htend_mul : Tendsto (fun r ↦ r * greedyRem M r n) (𝓝[Set.Icc q ((M : ℝ) + 1)] q)
      (𝓝 (q * greedyRem M q n)) := continuousWithinAt_id.tendsto.mul htend
  filter_upwards [htend_mul (Iio_mem_nhds (Nat.lt_floor_add_one _)), hle,
    self_mem_nhdsWithin] with r hr_ub hr_le hr_mem
  have hmul_ge := mul_le_mul hr_mem.1 hr_le hx_nn (by linarith [hr_mem.1])
  exact ⟨(Nat.floor_eq_iff (hmul_nn.trans hmul_ge)).mpr
    ⟨(Nat.floor_le hmul_nn).trans hmul_ge, hr_ub⟩, hmul_ge⟩

private lemma greedyRem_tendsto_right {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ Set.Ico (1 : ℝ) ((M : ℝ) + 1)) (n : ℕ) :
    Tendsto (fun r ↦ greedyRem M r n) (𝓝[Set.Icc q ((M : ℝ) + 1)] q)
      (𝓝 (greedyRem M q n)) ∧
      ∀ᶠ r in 𝓝[Set.Icc q ((M : ℝ) + 1)] q, greedyRem M q n ≤ greedyRem M r n := by
  induction n with
  | zero => exact ⟨tendsto_const_nhds, Eventually.of_forall fun _ ↦ le_rfl⟩
  | succ n ih =>
    have hfloor_ev := greedyRem_floor_eventually hq n (greedyRem_bounds_Icc hM hq.1 hq.2.le n).1
      ih.1 ih.2
    have htend_mul : Tendsto (fun r ↦ r * greedyRem M r n) (𝓝[Set.Icc q ((M : ℝ) + 1)] q)
        (𝓝 (q * greedyRem M q n)) := continuousWithinAt_id.tendsto.mul ih.1
    refine ⟨Tendsto.congr' ?_
        (htend_mul.sub_const ((min M ⌊q * greedyRem M q n⌋₊ : ℕ) : ℝ)), ?_⟩
    · filter_upwards [hfloor_ev] with r hr; simp only [greedyRem, hr.1]
    · filter_upwards [hfloor_ev] with r hr; simp only [greedyRem, hr.1]; linarith [hr.2]

/-- `greedyExp M` is right-continuous on `[1, M + 1)` (`thm:univoque-parry` (4)). -/
theorem continuousWithinAt_greedyExp_Ici {M : ℕ} (hM : 0 < M) :
    ∀ q ∈ Set.Ico (1 : ℝ) ((M : ℝ) + 1),
      ContinuousWithinAt (greedyExp M) (Set.Icc q ((M : ℝ) + 1)) q := by
  intro q hq; rw [continuousWithinAt_pi]; intro n
  rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
  obtain ⟨htend_n, hle_n⟩ := greedyRem_tendsto_right hM hq n
  have hfloor_ev := greedyRem_floor_eventually hq n (greedyRem_bounds_Icc hM hq.1 hq.2.le n).1
    htend_n hle_n
  filter_upwards [hfloor_ev, self_mem_nhdsWithin] with r hr hr_mem
  rw [greedyExp_eq_greedyDigit_of_mem_Icc hM ⟨hq.1.trans hr_mem.1, hr_mem.2⟩,
    greedyExp_eq_greedyDigit_of_mem_Icc hM ⟨hq.1, hq.2.le⟩]
  simp only [greedyDigit, hr.1]

end ParryTheorem

/-! ### Lexicographic Characterizations of Univoque Sets and Bases -/

section LexCharacterization

private lemma reflectSeq_mem_univoqueCodeSet_iff {M : ℕ} {q : ℝ} (hq : 1 < q)
    {d : ℕ → Fin (M + 1)} :
    reflectSeq d ∈ univoqueCodeSet M q ↔ d ∈ univoqueCodeSet M q := by
  simp only [mem_univoqueCodeSet_iff]
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
  · exact reflectSeq_injective (h (reflectSeq e) (by simp only [piBase_reflect hq, he]))
  · have he' : piBase q (reflectSeq e) = piBase q d := by
      rw [piBase_reflect hq, he, piBase_reflect hq]; ring
    exact reflectSeq_injective (by simpa [reflectSeq_reflectSeq] using h (reflectSeq e) he')

private lemma univoqueCodeSet_shift_piBase_lt_one {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq1 : 1 < q) (hqM : q ≤ (M : ℝ) + 1) {d : ℕ → Fin (M + 1)}
    (hd : d ∈ univoqueCodeSet M q) :
    ∀ n, d n < Fin.last M → piBase q (shiftSeq^[n + 1] d) < 1 := by
  intro n hn; by_contra hle
  obtain ⟨c, -, hc⟩ := surjOn_piBase hq1 hqM (⟨sub_nonneg.mpr (le_of_not_gt hle),
    by linarith [piBase_le hq1 (shiftSeq^[n + 1] d)]⟩ :
      piBase q (shiftSeq^[n + 1] d) - 1 ∈ Set.Icc 0 ((M : ℝ) / (q - 1)))
  let e : ℕ → Fin (M + 1) := fun k ↦
    if k < n then d k else if k = n then d n + 1 else c (k - (n + 1))
  have he_pre : ∀ i < n, e i = d i := fun i hi ↦ ite_eq_left hi
  have he_n : e n = d n + 1 := by simp [e]
  have he_shift : shiftSeq^[n + 1] e = c := by
    ext k; simp [e, shiftSeq_iterate, show ¬ k + (n + 1) < n by omega,
      show k + (n + 1) ≠ n by omega]
  have hdiff := piBase_sub_eq_of_first_diff hq1 he_pre
  have he_val : (e n : ℝ) = (d n : ℝ) + 1 := by
    rw [he_n]; have h1 : ((1 : Fin (M + 1)) : ℕ) = 1 := Nat.mod_eq_of_lt (Nat.succ_lt_succ hM)
    exact_mod_cast (show ((d n + 1 : Fin (M + 1)) : ℕ) = (d n : ℕ) + 1 by
      rw [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (Nat.succ_lt_succ hn))
  have hpi_eq : piBase q e = piBase q d := by
    have hnum0 : ((d n : ℝ) - (e n : ℝ)) + (piBase q (shiftSeq^[n + 1] d) -
        piBase q (shiftSeq^[n + 1] e)) = 0 := by rw [he_val, he_shift, hc]; ring
    rw [hnum0, zero_div] at hdiff; linarith
  have hne : e n ≠ d n := fun heq ↦ by
    have hreal := congrArg (fun x : Fin (M + 1) ↦ (x : ℝ)) heq; linarith
  exact hne (congrFun ((mem_univoqueCodeSet_iff M q d).mp hd e hpi_eq) n)

private lemma piBase_ne_of_toLex_lt_of_shift_lt {M : ℕ} {q : ℝ} (hq1 : 1 < q)
    {c e : ℕ → Fin (M + 1)} (hlt : toLex c < toLex e)
    (hc : ∀ n, c n < Fin.last M → piBase q (shiftSeq^[n + 1] c) < 1) :
    piBase q e ≠ piBase q c := by
  intro he; obtain ⟨n, hpre, hn⟩ := lexLt_iff.mp hlt
  have hdiff := piBase_sub_eq_of_first_diff hq1 hpre; rw [he, sub_self] at hdiff
  have hnum0 : ((e n : ℝ) - (c n : ℝ)) + (piBase q (shiftSeq^[n + 1] e) -
      piBase q (shiftSeq^[n + 1] c)) = 0 :=
    (div_eq_zero_iff.mp hdiff.symm).resolve_right (pow_ne_zero _ (by linarith))
  have hcn_real : (c n : ℝ) + 1 ≤ (e n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hn
  linarith [hc n (lt_of_lt_of_le hn (Fin.le_last _)),
    piBase_nonneg (by linarith : 0 ≤ q) (shiftSeq^[n + 1] e)]

private lemma mem_univoqueCodeSet_of_shift_piBase_lt_one {M : ℕ} {q : ℝ} (hq1 : 1 < q)
    {d : ℕ → Fin (M + 1)}
    (h1 : ∀ n, d n < Fin.last M → piBase q (shiftSeq^[n + 1] d) < 1)
    (h2 : ∀ n, 0 < d n → piBase q (shiftSeq^[n + 1] (reflectSeq d)) < 1) :
    d ∈ univoqueCodeSet M q := by
  rw [mem_univoqueCodeSet_iff]; intro e he; by_contra hne
  rcases lt_trichotomy (toLex d) (toLex e) with hlt | heq | hgt
  · exact piBase_ne_of_toLex_lt_of_shift_lt hq1 hlt h1 he
  · exact hne (toLex.injective heq).symm
  · have h2' : ∀ n, reflectSeq d n < Fin.last M → piBase q (shiftSeq^[n + 1] (reflectSeq d)) < 1 :=
      fun n hn ↦ h2 n (by
        have hrev : (reflectSeq d n).val < M := hn; have hdn_lt : (d n).val < M + 1 := (d n).isLt
        rw [reflectSeq_apply, Fin.val_rev] at hrev; rw [Fin.lt_def, Fin.val_zero]; omega)
    exact piBase_ne_of_toLex_lt_of_shift_lt hq1 (toLex_reflectSeq_lt_iff.mpr hgt) h2'
      (by simp only [piBase_reflect hq1, he])

private lemma shift_piBase_lt_one_iff_shift_lex_lt {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq1 : 1 < q) (hqM : q ≤ (M : ℝ) + 1) (d : ℕ → Fin (M + 1)) :
    (∀ n, d n < Fin.last M → piBase q (shiftSeq^[n + 1] d) < 1) ↔
      (∀ n, d n < Fin.last M → toLex (shiftSeq^[n + 1] d) < toLex (quasiGreedyExp M q)) := by
  have hα_qg := isQuasiGreedySeq_quasiGreedyExp hM q ⟨hq1.le, hqM⟩
  have hpi_α := piBase_quasiGreedyExp hM hq1 hqM
  refine ⟨fun h n hn ↦ toLex_quasiGreedy_lt_of_piBase_lt hq1 hα_qg hpi_α.le
    (by rw [hpi_α]; exact h n hn), fun h n hn ↦ ?_⟩
  refine piBase_lt_one_of_toLex_lt hq1 hα_qg.1 hpi_α (h n hn) fun k hk ↦ ?_
  have hk_lt : d (k + (n + 1)) < Fin.last M := by simpa [shiftSeq_iterate] using hk
  rw [← Function.iterate_add_apply, show k + 1 + (n + 1) = (k + (n + 1)) + 1 by omega]
  exact h (k + (n + 1)) hk_lt

/-- Lexicographic characterization of `univoqueCodeSet M q` (`thm:univoque-lex` (1)). -/
theorem mem_univoqueCodeSet_iff_shift {M : ℕ} (hM : 0 < M) {q : ℝ} (hq1 : 1 < q)
    (hqM : q ≤ (M : ℝ) + 1) (d : ℕ → Fin (M + 1)) :
    d ∈ univoqueCodeSet M q ↔
      (∀ n, d n < Fin.last M → toLex (shiftSeq^[n + 1] d) < toLex (quasiGreedyExp M q)) ∧
      (∀ n, 0 < d n → toLex (reflectSeq (quasiGreedyExp M q)) < toLex (shiftSeq^[n + 1] d)) := by
  have hiff1 : d ∈ univoqueCodeSet M q ↔
      (∀ n, d n < Fin.last M → piBase q (shiftSeq^[n + 1] d) < 1) ∧
      (∀ n, 0 < d n → piBase q (shiftSeq^[n + 1] (reflectSeq d)) < 1) := by
    refine ⟨fun hd ↦ ⟨univoqueCodeSet_shift_piBase_lt_one hM hq1 hqM hd, fun n hn ↦ ?_⟩,
      fun h ↦ mem_univoqueCodeSet_of_shift_piBase_lt_one hq1 h.1 h.2⟩
    have hrev : reflectSeq d n < Fin.last M := by
      rw [reflectSeq_apply, Fin.lt_def, Fin.val_rev, Fin.val_last]
      have : 0 < (d n : ℕ) := hn; omega
    exact univoqueCodeSet_shift_piBase_lt_one hM hq1 hqM
      ((reflectSeq_mem_univoqueCodeSet_iff hq1).mpr hd) n hrev
  rw [hiff1, shift_piBase_lt_one_iff_shift_lex_lt hM hq1 hqM d]
  have href0 := shift_piBase_lt_one_iff_shift_lex_lt hM hq1 hqM (reflectSeq d)
  have hcond : ∀ n, (reflectSeq d) n < Fin.last M ↔ 0 < d n := fun n ↦ by
    rw [reflectSeq_apply, Fin.lt_def, Fin.val_rev, Fin.val_last, Fin.lt_def, Fin.val_zero]
    have := (d n).isLt; omega
  have hlt_eq : ∀ n, (toLex (shiftSeq^[n + 1] (reflectSeq d)) < toLex (quasiGreedyExp M q)) ↔
      (toLex (reflectSeq (quasiGreedyExp M q)) < toLex (shiftSeq^[n + 1] d)) := fun n ↦ by
    rw [← reflectSeq_shift_iterate]; nth_rw 1 [← reflectSeq_reflectSeq (quasiGreedyExp M q)]
    rw [toLex_reflectSeq_lt_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun n hn ↦ (hlt_eq n).mp (href0.mp (fun m hm ↦ h2 m ((hcond m).mp hm))
    n ((hcond n).mpr hn))⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun n hn ↦ href0.mpr
    (fun m hm ↦ (hlt_eq m).mpr (h2 m ((hcond m).mp hm))) n ((hcond n).mpr hn)⟩⟩

/-- Monotonicity of symbolic univoque code sets (`thm:univoque-lex` (1)):
`univoqueCodeSet M q ⊆ univoqueCodeSet M r` for `1 < q ≤ r ≤ M + 1`. -/
theorem univoqueCodeSet_mono {M : ℕ} (hM : 0 < M) {q r : ℝ} (hq1 : 1 < q)
    (hqr : q ≤ r) (hrM : r ≤ (M : ℝ) + 1) :
    univoqueCodeSet M q ⊆ univoqueCodeSet M r := by
  intro d hd
  have hr1 : 1 < r := lt_of_lt_of_le hq1 hqr; have hqM : q ≤ (M : ℝ) + 1 := hqr.trans hrM
  rw [mem_univoqueCodeSet_iff_shift hM hq1 hqM] at hd
  rw [mem_univoqueCodeSet_iff_shift hM hr1 hrM]
  have hmono := (strictMonoOn_toLex_quasiGreedyExp hM).monotoneOn ⟨hq1.le, hqM⟩ ⟨hr1.le, hrM⟩ hqr
  have href := toLex_reflectSeq_le_iff.mpr hmono
  exact ⟨fun n hn ↦ lt_of_lt_of_le (hd.1 n hn) hmono,
    fun n hn ↦ lt_of_le_of_lt href (hd.2 n hn)⟩

private lemma shift_lt_of_step {M : ℕ} {α β : ℕ → Fin (M + 1)} {n : ℕ}
    (hα_le : ∀ d < n, toLex (shiftSeq^[d] α) ≤ toLex α)
    (hex : ∃ r < n, β r < Fin.last M)
    (hβ : ∀ k, β k < Fin.last M → toLex (shiftSeq^[k + 1] β) < toLex α) :
    toLex (shiftSeq^[n] β) < toLex α := by
  let S := (Finset.range n).filter fun i ↦ β i < Fin.last M
  have hS_ne : S.Nonempty := let ⟨r, hrn, hr⟩ := hex; ⟨r, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hrn, hr⟩⟩
  let r := S.max' hS_ne; have hr_mem := Finset.mem_filter.mp (S.max'_mem hS_ne)
  have hrn : r < n := Finset.mem_range.mp hr_mem.1
  have hmax : ∀ i, r < i → i < n → β i = Fin.last M := fun i hri hin ↦ by
    by_contra hne; exact absurd (S.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hin,
      lt_of_le_of_ne (Fin.le_last _) hne⟩)) (not_le_of_gt hri)
  let d := n - (r + 1); have hshift_r : toLex (shiftSeq^[r + 1] β) < toLex α := hβ r hr_mem.2
  have hpre : ∀ i < d, shiftSeq^[r + 1] β i = α i := fun i hi ↦ by
    induction i using Nat.strong_induction_on with
    | _ i ih_i =>
      have hlast_r : shiftSeq^[r + 1] β i = Fin.last M := by
        rw [shiftSeq_iterate]; exact hmax (i + (r + 1)) (by omega) (by omega)
      rw [hlast_r]; by_contra hne_i
      exact lt_irrefl _ (hshift_r.trans ⟨i, fun j hj ↦ by
          dsimp only [Pi.toLex_apply]; exact (ih_i j hj (hj.trans hi)).symm, by
          dsimp only [Pi.toLex_apply]; rw [hlast_r]
          exact lt_of_le_of_ne (Fin.le_last _) (Ne.symm hne_i)⟩)
  have hlt_d := shiftSeq_lexLt_of_eq_prefix hpre hshift_r
  rw [show shiftSeq^[d] (shiftSeq^[r + 1] β) = shiftSeq^[n] β from by
    rw [← Function.iterate_add_apply]; congr 1; omega] at hlt_d
  exact hlt_d.trans_le (hα_le d (by omega))

private lemma shift_lt_of_forall_lt {M : ℕ} {α : ℕ → Fin (M + 1)}
    (hne : α ≠ fun _ ↦ Fin.last M)
    (h : ∀ k, α k < Fin.last M → toLex (shiftSeq^[k + 1] α) < toLex α) :
    ∀ n ≥ 1, toLex (shiftSeq^[n] α) < toLex α := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hex : ∃ r < n, α r < Fin.last M
    · refine shift_lt_of_step (fun d hd ↦
        (Nat.eq_zero_or_pos d).elim (fun h0 ↦ h0 ▸ le_rfl) fun hd0 ↦ (ih d hd hd0).le) hex h
    · classical
      have hne_fun := Function.ne_iff.mp hne; let j := Nat.find hne_fun
      have hj_lt : α j < Fin.last M := lt_of_le_of_ne (Fin.le_last _) (Nat.find_spec hne_fun)
      have hj_min : ∀ i < j, α i = Fin.last M := fun i hi ↦ not_not.mp (Nat.find_min hne_fun hi)
      have hnj : n ≤ j := by by_contra hlt_j; exact hex ⟨j, lt_of_not_ge hlt_j, hj_lt⟩
      exact ⟨j - n, fun i hi ↦ by
          dsimp only [Pi.toLex_apply]
          rw [shiftSeq_iterate, hj_min (i + n) (by omega), hj_min i (by omega)], by
          dsimp only [Pi.toLex_apply]
          rw [shiftSeq_iterate, Nat.sub_add_cancel hnj, hj_min (j - n) (by omega)]; exact hj_lt⟩

/-- When `0 < M` and `q ∈ univoqueBases M`, `quasiGreedyExp M q ∈ univoqueCodeSet M q`. -/
theorem quasiGreedyExp_mem_univoqueCodeSet_of_mem_univoqueBases {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ univoqueBases M) : quasiGreedyExp M q ∈ univoqueCodeSet M q := by
  have hmem := univoqueBases_subset_Ioc M hq
  obtain ⟨_, d, _, hd_uniq⟩ := (mem_univoqueBases_iff M q).mp hq
  have hpi := piBase_quasiGreedyExp hM hmem.1 hmem.2; have heq := hd_uniq _ hpi
  rw [mem_univoqueCodeSet_iff]; exact fun e he ↦ (hd_uniq e (he.trans hpi)).trans heq.symm

/-- When `0 < M` and `q ∈ univoqueBases M`, `greedyExp M q = quasiGreedyExp M q`. -/
theorem greedyExp_eq_quasiGreedyExp_of_mem_univoqueBases {M : ℕ} (hM : 0 < M) {q : ℝ}
    (hq : q ∈ univoqueBases M) : greedyExp M q = quasiGreedyExp M q := by
  have hmem := univoqueBases_subset_Ioc M hq
  obtain ⟨_, _, _, hd_uniq⟩ := (mem_univoqueBases_iff M q).mp hq
  exact (hd_uniq _ (piBase_greedyExp hM hmem.1 hmem.2)).trans
    (hd_uniq _ (piBase_quasiGreedyExp hM hmem.1 hmem.2)).symm

/-- Lexicographic shift characterization of univoque bases `q ∈ (1, M + 1)`
(`thm:univoque-lex` (2)). -/
theorem mem_univoqueBases_iff_shift {M : ℕ} (hM : 0 < M) {q : ℝ} (hq1 : 1 < q)
    (hqM : q < (M : ℝ) + 1) :
    q ∈ univoqueBases M ↔
      ∀ n ≥ 1, toLex (reflectSeq (quasiGreedyExp M q)) <
          toLex (shiftSeq^[n] (quasiGreedyExp M q)) ∧
        toLex (shiftSeq^[n] (quasiGreedyExp M q)) < toLex (quasiGreedyExp M q) := by
  have hpi := piBase_quasiGreedyExp hM hq1 hqM.le
  constructor
  · intro hq
    have hcode := quasiGreedyExp_mem_univoqueCodeSet_of_mem_univoqueBases hM hq
    rw [mem_univoqueCodeSet_iff_shift hM hq1 hqM.le] at hcode
    have hne_last : quasiGreedyExp M q ≠ fun _ ↦ Fin.last M := fun hlast ↦ by
      have hgt1 : 1 < (M : ℝ) / (q - 1) := (one_lt_div (by linarith)).mpr (by linarith)
      rw [hlast, piBase_const_last hq1] at hpi; linarith
    have hne0 : quasiGreedyExp M q ≠ 0 := fun h0 ↦ by simp [h0] at hpi
    have h1 := shift_lt_of_forall_lt hne_last hcode.1
    have hα_le : ∀ d, toLex (shiftSeq^[d] (quasiGreedyExp M q)) ≤ toLex (quasiGreedyExp M q) :=
      fun d ↦ (Nat.eq_zero_or_pos d).elim (fun h ↦ h ▸ le_rfl) fun hd ↦ (h1 d hd).le
    have hα0_pos : 0 < quasiGreedyExp M q 0 := by
      by_cases hz0 : quasiGreedyExp M q 0 = 0
      · exfalso; have hqg := (isQuasiGreedySeq_quasiGreedyExp hM q ⟨hq1.le, hqM.le⟩).2
        refine hne0 (funext fun k ↦ show quasiGreedyExp M q k = 0 from ?_)
        induction k with
        | zero => exact hz0
        | succ k ih =>
          have hlt_M : quasiGreedyExp M q k < Fin.last M := by
            rw [ih, Fin.lt_def, Fin.val_zero, Fin.val_last]; exact hM
          have h0_le : quasiGreedyExp M q (k + 1) ≤ quasiGreedyExp M q 0 := by
            simpa [shiftSeq_iterate] using
              Pi.apply_le_of_toLex (hqg k hlt_M) (i := 0) (fun _ h ↦ (Nat.not_lt_zero _ h).elim)
          rw [hz0] at h0_le; exact le_antisymm h0_le (Fin.zero_le _)
      · exact Fin.pos_iff_ne_zero.mpr hz0
    have href0 : reflectSeq (quasiGreedyExp M q) 0 < Fin.last M := by
      have hlt_M := (quasiGreedyExp M q 0).isLt
      have h0_nat : 0 < (quasiGreedyExp M q 0).val := hα0_pos
      rw [reflectSeq_apply, Fin.lt_def, Fin.val_rev, Fin.val_last]; omega
    have h2 : ∀ n ≥ 1, toLex (reflectSeq (quasiGreedyExp M q)) <
        toLex (shiftSeq^[n] (quasiGreedyExp M q)) := fun n hn ↦ by
      have hlt := shift_lt_of_step (fun d _ ↦ hα_le d) ⟨0, hn, href0⟩ (fun k hk ↦ by
        have hpos : 0 < quasiGreedyExp M q k := by
          have hk' : (reflectSeq (quasiGreedyExp M q) k).val < M := hk
          have hlt_M := (quasiGreedyExp M q k).isLt
          rw [reflectSeq_apply, Fin.val_rev] at hk'; rw [Fin.lt_def, Fin.val_zero]; omega
        rw [← reflectSeq_shift_iterate]; nth_rw 2 [← reflectSeq_reflectSeq (quasiGreedyExp M q)]
        rw [toLex_reflectSeq_lt_iff]; exact hcode.2 k hpos)
      rw [← reflectSeq_shift_iterate] at hlt
      nth_rw 2 [← reflectSeq_reflectSeq (quasiGreedyExp M q)] at hlt
      rwa [toLex_reflectSeq_lt_iff] at hlt
    exact fun n hn ↦ ⟨h2 n hn, h1 n hn⟩
  · intro hshift
    have hcode : quasiGreedyExp M q ∈ univoqueCodeSet M q := by
      rw [mem_univoqueCodeSet_iff_shift hM hq1 hqM.le]
      exact ⟨fun n _ ↦ (hshift (n + 1) (by omega)).2, fun n _ ↦ (hshift (n + 1) (by omega)).1⟩
    exact (mem_univoqueBases_iff M q).mpr ⟨hq1, quasiGreedyExp M q, hpi, fun e he ↦
      (mem_univoqueCodeSet_iff M q _).mp hcode e (he.trans hpi.symm)⟩

end LexCharacterization

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Over `{0, 1}` in base `2`, the quasi-greedy expansion of `1` is `1^∞`. -/
theorem quasiGreedyExp_one_two : quasiGreedyExp 1 2 = fun _ ↦ (1 : Fin 2) := by
  have h := quasiGreedyExp_add_one (M := 1) one_pos; norm_num at h; exact h

/-- Over `{0, 1}` in base `2`, the greedy expansion of `1` is `1^∞`. -/
theorem greedyExp_one_two : greedyExp 1 2 = fun _ ↦ (1 : Fin 2) := by
  have h := greedyExp_add_one (M := 1) one_pos; norm_num at h; exact h

/-- Witness that `fun _ ↦ (1 : Fin 2)` is a quasi-greedy sequence. -/
theorem isQuasiGreedySeq_const_one : IsQuasiGreedySeq (fun _ : ℕ ↦ (1 : Fin 2)) := by
  simpa [quasiGreedyExp_one_two] using
    isQuasiGreedySeq_quasiGreedyExp (M := 1) one_pos 2 (by norm_num)

/-- Witness that `fun _ ↦ (1 : Fin 2)` is a greedy sequence. -/
theorem isGreedySeq_const_one : IsGreedySeq (fun _ : ℕ ↦ (1 : Fin 2)) := by
  have h := isGreedySeq_greedyExp (M := 1) one_pos 2 (by norm_num); rwa [greedyExp_one_two] at h

private lemma goldenRatio_bounds :
    1 < (1 + Real.sqrt 5) / 2 ∧ (1 + Real.sqrt 5) / 2 < 2 := by
  have h2 : (2 : ℝ) < Real.sqrt 5 := by
    simpa [Real.sqrt_sq zero_le_two] using
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) ^ 2 < 5)
  have h3 : Real.sqrt 5 < 3 := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 : ℝ) < 3 ^ 2)
  exact ⟨by linarith, by linarith⟩

/-- At the golden ratio `φ = (1 + √5) / 2` over `{0, 1}`, the greedy expansion of `1` is
`1 1 0^∞`. -/
theorem greedyExp_one_goldenRatio :
    greedyExp 1 ((1 + Real.sqrt 5) / 2) = appendZeroSeq [(1 : Fin 2), 1] := by
  let φ : ℝ := (1 + Real.sqrt 5) / 2; change greedyExp 1 φ = appendZeroSeq [(1 : Fin 2), 1]
  have hφ1 : 1 < φ := goldenRatio_bounds.1; have hφ2 : φ < 2 := goldenRatio_bounds.2
  have hφ_eq : φ * (φ - 1) = 1 := by
    calc φ * (φ - 1) = (Real.sqrt 5 ^ 2 - 1) / 4 := by dsimp only [φ]; ring
      _ = 1 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hr0 : greedyRem 1 φ 0 = 1 := rfl
  have hf0 : ⌊φ * greedyRem 1 φ 0⌋₊ = 1 := (Nat.floor_eq_iff (by rw [hr0, mul_one]; linarith)).mpr
    ⟨by rw [hr0, mul_one, Nat.cast_one]; linarith, by rw [hr0, mul_one, Nat.cast_one]; linarith⟩
  have hr1 : greedyRem 1 φ 1 = φ - 1 := by rw [greedyRem, hf0, hr0]; simp
  have hf1 : ⌊φ * greedyRem 1 φ 1⌋₊ = 1 := by rw [hr1, hφ_eq, Nat.floor_one]
  have hr2 : greedyRem 1 φ 2 = 0 := by
    rw [greedyRem, hf1, hr1]; simp only [min_self, Nat.cast_one]; linarith
  have hrem_zero : ∀ k, greedyRem 1 φ (k + 2) = 0 := fun k ↦ by
    induction k with | zero => exact hr2 | succ k ih => rw [greedyRem, ih]; simp
  have h2 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  rw [greedyDigit_eq 1 φ ⟨hφ1, by linarith⟩]
  ext n; rcases n with _ | _ | n
  · simp [greedyDigit, hf0, appendZeroSeq_apply]
  · simp [greedyDigit, hf1, appendZeroSeq_apply]
  · simp only [greedyDigit, hrem_zero n, mul_zero, Nat.floor_zero, min_zero]
    rw [appendZeroSeq_of_le _ (by simp)]; rfl

/-- At the golden ratio `φ = (1 + √5) / 2` over `{0, 1}`, the quasi-greedy expansion of `1`
is the purely periodic sequence `(1 0)^∞`. -/
theorem quasiGreedyExp_one_goldenRatio :
    quasiGreedyExp 1 ((1 + Real.sqrt 5) / 2) = periodicSeq [(1 : Fin 2), 0] (by simp) := by
  have ⟨hφ1, hφ2⟩ := goldenRatio_bounds
  have hw : wordPred [(1 : Fin 2), 1] = [(1 : Fin 2), 0] := by simp
  have hq := quasiGreedyExp_eq_periodicSeq_of_appendZeroSeq (M := 1) one_pos
    ⟨hφ1.le, by linarith⟩ (w := [(1 : Fin 2), 1]) (by simp) (by simp) greedyExp_one_goldenRatio
  ext n; rw [hq, periodicSeq_apply, periodicSeq_apply]; simp [hw]

/-- Sharpness witness: the golden ratio `(1 + √5) / 2` is not in `univoqueBases 1`, and its
greedy expansion `1 1 0^∞` differs from its quasi-greedy expansion `(1 0)^∞`. -/
theorem goldenRatio_notMem_univoqueBases_one : (1 + Real.sqrt 5) / 2 ∉ univoqueBases 1 := by
  intro hmem; have heq := greedyExp_eq_quasiGreedyExp_of_mem_univoqueBases one_pos hmem
  rw [greedyExp_one_goldenRatio, quasiGreedyExp_one_goldenRatio] at heq
  have h2 := congrFun heq 2; simp [appendZeroSeq_apply, periodicSeq_apply] at h2

end Witnesses

end PaperLib.Real.BetaExpansion
