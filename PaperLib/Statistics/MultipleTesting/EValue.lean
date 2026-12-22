module

public import PaperLib.Statistics.MultipleTesting.StepUp
public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.Data.Fin.Tuple.Sort

import PaperLib.Statistics.MultipleTesting.BenjaminiHochberg
import PaperLib.Data.Fintype.OrderStatistic
import PaperLib.Data.Fin.DescendingSort

/-!
# E-Value Multiple Testing: Familywise Error Rate, e-BH, and Closed e-BH

Reusable multiple testing theory for familywise error rate (`fwer`), decreasing order
statistics (`descOrderStat`), the Wang--Ramdas (2022) e-BH step-up procedure on `ℝ` and `ℝ≥0∞`,
the reciprocal calibration bridge to classical Benjamini--Hochberg, arbitrary-dependence e-BH
`fdr` control, and closed e-BH / closed arithmetic-mean FWER procedures:

1. **Familywise error rate and global-null identity**: `Statistics.fwer`, bounds, `fwer_mono`,
   `fdr_le_fwer`, and `fdp_eq_ite_nonempty_of_trueNulls_eq_univ` /
   `fdr_eq_fwer_of_trueNulls_eq_univ`.
2. **Decreasing order statistics**: `Statistics.descOrderStat`, `descOrderStat_antitone_on`,
   `le_descOrderStat_iff_card_ge`, and `descOrderStat_mono`.
3. **Wang--Ramdas e-BH on `ℝ` and `ℝ≥0∞`**: `ebhThreshold`, `ebhCount`, `ebhRejectionSet`,
   `ebhThresholdENNReal`, `ebhCountENNReal`, `ebhRejectionSetENNReal`, self-consistency,
   order-statistic equivalence, monotonicity, measurability, `ENNReal.ofReal` bridge, and
   `Fin 2` characterizations.
4. **Reciprocal calibration bridge**: `ennrealToPValue`,
   `ebhRejectionSetENNReal_eq_bhRejectionSet`, `measureReal_ennrealToPValue_le`, and
   `fdr_ebhRejectionSetENNReal_le_of_iIndepFun`.
5. **Arbitrary-dependence e-BH FDR control**: `fdr_ebhRejectionSet_le_of_measurable`,
   `fdr_ebhRejectionSet_le`, and `fdr_ebhRejectionSetENNReal_le`.
6. **Closed e-BH and closed mean FWER**: `IsClosedEbhAdmissible`, `closedEbhRejectionSet`,
   `closedMeanFwerSet`, strict dominance over e-BH on `Fin 2`, `fdr` and `fwer` validity, and
   `Fin 2` dominance of `closedMeanFwerSet`.

## Main declarations

- `Statistics.fwer`, `Statistics.fdr_le_fwer`,
  `Statistics.fdp_eq_ite_nonempty_of_trueNulls_eq_univ`,
  `Statistics.fdr_eq_fwer_of_trueNulls_eq_univ`.
- `Statistics.descOrderStat`, `Statistics.descOrderStat_antitone_on`,
  `Statistics.le_descOrderStat_iff_card_ge`, `Statistics.descOrderStat_mono`.
- `Statistics.ebhThreshold`, `Statistics.ebhCount`, `Statistics.ebhRejectionSet`,
  `Statistics.ebhThresholdENNReal`, `Statistics.ebhCountENNReal`,
  `Statistics.ebhRejectionSetENNReal`, `Statistics.card_ebhRejectionSet`,
  `Statistics.card_ebhRejectionSetENNReal`, `Statistics.ebhCountENNReal_ofReal`,
  `Statistics.ebhRejectionSetENNReal_ofReal`.
- `Statistics.ennrealToPValue`, `Statistics.ebhRejectionSetENNReal_eq_bhRejectionSet`,
  `Statistics.measureReal_ennrealToPValue_le`,
  `Statistics.fdr_ebhRejectionSetENNReal_le_of_iIndepFun`.
- `Statistics.fdr_ebhRejectionSet_le_of_measurable`, `Statistics.fdr_ebhRejectionSet_le`,
  `Statistics.fdr_ebhRejectionSetENNReal_le`.
- `Statistics.IsClosedEbhAdmissible`, `Statistics.closedEbhRejectionSet`,
  `Statistics.isClosedEbhAdmissible_closedEbhRejectionSet`,
  `Statistics.ebhRejectionSet_subset_closedEbhRejectionSet`,
  `Statistics.exists_ebhRejectionSet_ssubset_closedEbhRejectionSet`,
  `Statistics.fdr_le_of_ae_isClosedEbhAdmissible`, `Statistics.fdr_closedEbhRejectionSet_le`,
  `Statistics.closedMeanFwerSet`, `Statistics.fwer_closedMeanFwerSet_le`,
  `Statistics.closedMeanFwerSet_fin_two_nonempty_of_ebhRejectionSet_nonempty`,
  `Statistics.one_div_le_avg_fin_two_of_ebhRejectionSet_nonempty`.

## References

* Yury Tavyrikov, Jelle J. Goeman, Rianne de Heide, *Carefree multiple testing with
  e-processes*, arXiv:2501.19360 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Set PaperLib.Statistics
open scoped ENNReal Finset

namespace Statistics

/-! ### Familywise error rate and global-null reduction -/

section FWER
variable {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]

private theorem measurable_of_finset_domain {α β : Type*} [Finite α] [MeasurableSpace β]
    (f : Finset α → β) : Measurable f := fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

/-- The familywise error rate (`FWER`) of `Shat : 𝒳 → Finset ι` under `H` and `μ`. -/
noncomputable def fwer (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) : ℝ := by
  classical exact μ.real {x | (Shat x ∩ trueNulls H μ).Nonempty}

lemma fwer_def [DecidableEq ι] (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳)
    (Shat : 𝒳 → Finset ι) : fwer H μ Shat = μ.real {x | (Shat x ∩ trueNulls H μ).Nonempty} := by
  unfold fwer; congr!
@[simp] lemma fwer_empty (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) :
    fwer H μ (fun _ ↦ ∅) = 0 := by classical rw [fwer_def]; simp
lemma fwer_nonneg (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) :
    0 ≤ fwer H μ Shat := by classical rw [fwer_def]; exact measureReal_nonneg
lemma fwer_le_one (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    (Shat : 𝒳 → Finset ι) : fwer H μ Shat ≤ 1 := by classical rw [fwer_def]; simp

/-- Pointwise inclusion of rejection sets implies monotonicity of `fwer`. -/
theorem fwer_mono (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsFiniteMeasure μ]
    {Shat₁ Shat₂ : 𝒳 → Finset ι} (hsub : ∀ x, Shat₁ x ⊆ Shat₂ x) :
    fwer H μ Shat₁ ≤ fwer H μ Shat₂ := by
  let := Classical.decEq ι; rw [fwer_def, fwer_def]
  exact measureReal_mono fun x hx ↦ hx.mono (Finset.inter_subset_inter_right (hsub x))

lemma fwer_eq_measureReal_nonempty_of_trueNulls_eq_univ (H : ι → Set (Measure 𝒳))
    (μ : Measure 𝒳) (Shat : 𝒳 → Finset ι) (h0 : trueNulls H μ = Finset.univ) :
    fwer H μ Shat = μ.real {x | (Shat x).Nonempty} := by classical rw [fwer_def, h0]; simp

section WithDecidableEq
variable [DecidableEq ι]

/-- For a measurable rejection rule on a finite measure space, `fdr ≤ fwer`. -/
theorem fdr_le_fwer (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) [IsFiniteMeasure μ]
    {Shat : 𝒳 → Finset ι} (hS : Measurable Shat) : fdr H μ Shat ≤ fwer H μ Shat := by
  let A : Set 𝒳 := {x | (Shat x ∩ trueNulls H μ).Nonempty}
  let p : Finset ι → Bool := fun S ↦ decide (S ∩ trueNulls H μ).Nonempty
  have hA : MeasurableSet A := by
    have hset : A = (fun x ↦ p (Shat x)) ⁻¹' {true} := by ext x; simp [A, p]
    exact hset ▸ ((measurable_of_finset_domain p).comp hS) (measurableSet_singleton true)
  rw [fdr_def, fwer_def]
  calc
    ∫ x, fdp H μ (Shat x) ∂μ
      ≤ ∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂μ := by
        refine integral_mono (integrable_fdp_comp H μ hS) ((integrable_const 1).indicator hA)
          fun x ↦ ?_
        by_cases hx : x ∈ A
        · simpa [hx] using fdp_le_one H μ (Shat x)
        · have hem : Shat x ∩ trueNulls H μ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hx
          simp [hx, fdp_def, falseDiscoveries_def, hem]
    _ = μ.real A := by rw [integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]

/-- Under the global null `trueNulls H μ = Finset.univ`, `fdp H μ S` equals `1` if `S.Nonempty`
and `0` otherwise. -/
theorem fdp_eq_ite_nonempty_of_trueNulls_eq_univ {H : ι → Set (Measure 𝒳)} {μ : Measure 𝒳}
    (h0 : trueNulls H μ = Finset.univ) (S : Finset ι) :
    fdp H μ S = if S.Nonempty then 1 else 0 := by
  by_cases hS : S.Nonempty
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hS h]
    rw [fdp_eq_div_card H μ hS, falseDiscoveries_def, h0, Finset.inter_univ,
      div_self (Nat.cast_ne_zero.mpr (Finset.Nonempty.card_pos hS).ne')]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS,
      Finset.not_nonempty_iff_eq_empty.mp hS, fdp_empty]

lemma fdp_mono_of_trueNulls_eq_univ {H : ι → Set (Measure 𝒳)} {μ : Measure 𝒳}
    (h0 : trueNulls H μ = Finset.univ) {S T : Finset ι} (hST : S ⊆ T) :
    fdp H μ S ≤ fdp H μ T := by
  rw [fdp_eq_ite_nonempty_of_trueNulls_eq_univ h0 S, fdp_eq_ite_nonempty_of_trueNulls_eq_univ h0 T]
  by_cases hS : S.Nonempty
  · simp [hS, hS.mono hST]
  · split_ifs <;> norm_num

/-- Under the global null `trueNulls H μ = Finset.univ`, `fdr` coincides with `fwer`. -/
theorem fdr_eq_fwer_of_trueNulls_eq_univ {H : ι → Set (Measure 𝒳)} {μ : Measure 𝒳}
    {Shat : 𝒳 → Finset ι} (hS : Measurable Shat)
    (h0 : trueNulls H μ = Finset.univ) : fdr H μ Shat = fwer H μ Shat := by
  let B : Set 𝒳 := {x | (Shat x).Nonempty}
  let q : Finset ι → Bool := fun S ↦ decide S.Nonempty
  have hB : MeasurableSet B := by
    have hset : B = (fun x ↦ q (Shat x)) ⁻¹' {true} := by ext x; simp [B, q]
    exact hset ▸ ((measurable_of_finset_domain q).comp hS) (measurableSet_singleton true)
  rw [fdr_def, fwer_eq_measureReal_nonempty_of_trueNulls_eq_univ H μ Shat h0]
  have h_ind : (fun x ↦ fdp H μ (Shat x)) = B.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; rw [fdp_eq_ite_nonempty_of_trueNulls_eq_univ h0]; simp [B, Set.indicator]
  rw [h_ind, integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]

lemma fdr_eq_measureReal_nonempty_of_trueNulls_eq_univ {H : ι → Set (Measure 𝒳)}
    {μ : Measure 𝒳} {Shat : 𝒳 → Finset ι} (hS : Measurable Shat)
    (h0 : trueNulls H μ = Finset.univ) : fdr H μ Shat = μ.real {x | (Shat x).Nonempty} :=
  (fdr_eq_fwer_of_trueNulls_eq_univ hS h0).trans
    (fwer_eq_measureReal_nonempty_of_trueNulls_eq_univ H μ Shat h0)

end WithDecidableEq
end FWER

/-! ### Decreasing order statistics on finite index sets -/

section OrderStatistics
variable {ι L : Type*} [Fintype ι] [LinearOrder L] [Inhabited L]

/-- The `k`-th decreasing order statistic `v_{[k]}` (`1 ≤ k ≤ Fintype.card ι`) of `v : ι → L`,
returning `default` outside `1 ≤ k ≤ Fintype.card ι`. -/
noncomputable def descOrderStat (v : ι → L) (k : ℕ) : L :=
  if hk : 1 ≤ k ∧ k ≤ Fintype.card ι then
    PaperLib.Fintype.orderStatistic ⟨Fintype.card ι - k, by omega⟩ v
  else default

lemma descOrderStat_def (v : ι → L) (k : ℕ) :
    descOrderStat v k = if hk : 1 ≤ k ∧ k ≤ Fintype.card ι then
      let e := (Fintype.equivFin ι).symm; (v ∘ e ∘ Tuple.sortDesc (v ∘ e)) ⟨k - 1, by omega⟩
    else default := by
  unfold descOrderStat
  split_ifs with hk
  · let e := (Fintype.equivFin ι).symm
    change PaperLib.Fintype.orderStatistic ⟨Fintype.card ι - k, by omega⟩ v =
      Tuple.descendingSort (v ∘ e) ⟨k - 1, by omega⟩
    rw [PaperLib.Fintype.orderStatistic_def, Tuple.descendingSort_apply_eq_orderStatistic_rev]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega
  · rfl
@[simp] lemma descOrderStat_zero (v : ι → L) : descOrderStat v 0 = default := by
  simp [descOrderStat_def]
lemma descOrderStat_of_gt_card (v : ι → L) {k : ℕ} (hk : Fintype.card ι < k) :
    descOrderStat v k = default := by simp [descOrderStat_def, not_le.mpr hk]

/-- Decreasing order statistics are antitone on `{1, ..., Fintype.card ι}`. -/
theorem descOrderStat_antitone_on (v : ι → L) {k₁ k₂ : ℕ}
    (hk₁ : 1 ≤ k₁) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ Fintype.card ι) :
    descOrderStat v k₂ ≤ descOrderStat v k₁ := by
  unfold descOrderStat
  split_ifs with h2 h1
  · exact PaperLib.Fintype.orderStatistic_mono v (Fin.mk_le_mk.mpr (by omega))
  · exact absurd ⟨hk₁, hk₁₂.trans hk₂⟩ h1
  · exact absurd ⟨hk₁.trans hk₁₂, hk₂⟩ h2
  · exact absurd ⟨hk₁.trans hk₁₂, hk₂⟩ h2

/-- Superlevel cardinality characterization: for `1 ≤ k ≤ Fintype.card ι`,
`c ≤ descOrderStat v k` iff at least `k` indices satisfy `c ≤ v i`. -/
theorem le_descOrderStat_iff_card_ge (v : ι → L) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card ι) (c : L) :
    c ≤ descOrderStat v k ↔ k ≤ #(Finset.univ.filter fun i ↦ c ≤ v i) := by
  unfold descOrderStat
  split_ifs with hk
  · rw [← not_lt, PaperLib.Fintype.orderStatistic_lt_iff]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun i ↦ c ≤ v i)
    simp only [Finset.card_univ, not_le] at hsum
    dsimp only
    omega
  · exact absurd ⟨hk₁, hk₂⟩ hk

/-- Coordinatewise monotonicity of decreasing order statistics on `{1, …, Fintype.card ι}`. -/
theorem descOrderStat_mono {v₁ v₂ : ι → L} (hv : ∀ i, v₁ i ≤ v₂ i) {k : ℕ}
    (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card ι) :
    descOrderStat v₁ k ≤ descOrderStat v₂ k := by
  rw [le_descOrderStat_iff_card_ge v₂ hk₁ hk₂]
  have h₁ : k ≤ #(Finset.univ.filter fun i ↦ descOrderStat v₁ k ≤ v₁ i) :=
    (le_descOrderStat_iff_card_ge v₁ hk₁ hk₂ _).mp le_rfl
  exact h₁.trans (Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, ((Finset.mem_filter.mp hi).2).trans (hv i)⟩)

end OrderStatistics

/-! ### Private generic superlevel step-up engine -/

section GenericDescStepUp

private theorem measurable_finset_sup_nat {𝒳 κ : Type*} [MeasurableSpace 𝒳]
    (s : Finset κ) (f : κ → 𝒳 → ℕ) (hf : ∀ k ∈ s, Measurable (f k)) :
    Measurable fun x ↦ s.sup (f · x) := by
  classical
  induction s using Finset.induction with
  | empty => simp [measurable_const]
  | insert a s _ ih =>
    have h_eq : (fun x ↦ (insert a s).sup (f · x)) =
        fun x ↦ if f a x ≤ s.sup (f · x) then s.sup (f · x) else f a x := by
      ext x; rw [Finset.sup_insert]; change max (f a x) (s.sup (f · x)) = _; split_ifs <;> omega
    rw [h_eq]
    exact Measurable.ite (measurableSet_le (hf a (Finset.mem_insert_self a s))
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)))
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)) (hf a (Finset.mem_insert_self a s))

private noncomputable def descStepUpCount {ι L : Type*} [Fintype ι] [LinearOrder L]
    (α : ℝ) (τ : ℕ → L) (e : ι → L) : ℕ :=
  if α ≤ 0 then 0 else (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
    if k ≤ #(Finset.univ.filter fun i ↦ τ k ≤ e i) then k else 0

private noncomputable def descStepUpSet {ι L : Type*} [Fintype ι] [LinearOrder L]
    (α : ℝ) (τ : ℕ → L) (e : ι → L) : Finset ι :=
  if α ≤ 0 ∨ descStepUpCount α τ e = 0 then ∅
  else Finset.univ.filter fun i ↦ τ (descStepUpCount α τ e) ≤ e i

private theorem descStepUpCount_le_card {ι L : Type*} [Fintype ι] [LinearOrder L]
    (α : ℝ) (τ : ℕ → L) (e : ι → L) : descStepUpCount α τ e ≤ Fintype.card ι := by
  unfold descStepUpCount; split_ifs
  · exact Nat.zero_le _
  · refine Finset.sup_le fun k hk ↦ ?_; split_ifs
    · exact (Finset.mem_Icc.mp hk).2
    · exact Nat.zero_le _

private theorem pos_alpha_of_descStepUpCount_pos {ι L : Type*} [Fintype ι] [LinearOrder L]
    {α : ℝ} {τ : ℕ → L} {e : ι → L} (hpos : 0 < descStepUpCount α τ e) : 0 < α := by
  by_contra hle; push Not at hle; unfold descStepUpCount at hpos; simp [hle] at hpos
private theorem le_descStepUpCount_of_le_card {ι L : Type*} [Fintype ι] [LinearOrder L]
    {α : ℝ} (hα : 0 < α) (τ : ℕ → L) (e : ι → L) {k : ℕ} (hk₁ : 1 ≤ k) (hk₂ : k ≤ Fintype.card ι)
    (hcard : k ≤ #(Finset.univ.filter fun i ↦ τ k ≤ e i)) : k ≤ descStepUpCount α τ e := by
  unfold descStepUpCount; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hα)]
  have hle := Finset.le_sup (f := fun m ↦ if m ≤ #(Finset.univ.filter fun i ↦ τ m ≤ e i)
    then m else 0) (Finset.mem_Icc.mpr ⟨hk₁, hk₂⟩)
  simpa [hcard] using hle

private theorem descStepUpCount_le_card_filter_of_pos {ι L : Type*} [Fintype ι] [LinearOrder L]
    {α : ℝ} {τ : ℕ → L} {e : ι → L} (hpos : 0 < descStepUpCount α τ e) :
    descStepUpCount α τ e ≤ #(Finset.univ.filter fun i ↦ τ (descStepUpCount α τ e) ≤ e i) := by
  have hα : ¬ α ≤ 0 := not_le.mpr (pos_alpha_of_descStepUpCount_pos hpos)
  have hne : (Finset.Icc 1 (Fintype.card ι)).Nonempty := by
    by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
    unfold descStepUpCount at hpos; simp [hα, hem] at hpos
  set m := descStepUpCount α τ e
  have hm_eq : (Finset.Icc 1 (Fintype.card ι)).sup
      (fun k ↦ if k ≤ #(Finset.univ.filter fun i ↦ τ k ≤ e i) then k else 0) = m := by
    unfold m descStepUpCount; simp [hα]
  obtain ⟨k, _, hkeq⟩ := Finset.exists_mem_eq_sup (Finset.Icc 1 (Fintype.card ι)) hne
    fun r ↦ if r ≤ #(Finset.univ.filter fun i ↦ τ r ≤ e i) then r else 0
  rw [hm_eq] at hkeq; split_ifs at hkeq with hcond <;> [subst hkeq; omega]; exact hcond

private theorem mem_descStepUpSet_iff {ι L : Type*} [Fintype ι] [LinearOrder L]
    (α : ℝ) (τ : ℕ → L) (e : ι → L) (i : ι) :
    i ∈ descStepUpSet α τ e ↔ 0 < descStepUpCount α τ e ∧ τ (descStepUpCount α τ e) ≤ e i := by
  unfold descStepUpSet; by_cases h0 : descStepUpCount α τ e = 0
  · simp [h0]
  · have hpos : 0 < descStepUpCount α τ e := Nat.pos_of_ne_zero h0
    simp [h0, not_le.mpr (pos_alpha_of_descStepUpCount_pos hpos), hpos]

private theorem card_descStepUpSet {ι L : Type*} [Fintype ι] [LinearOrder L]
    (α : ℝ) {τ : ℕ → L} (hτ : 0 < α → AntitoneOn τ (Set.Icc 1 (Fintype.card ι)))
    (e : ι → L) : #(descStepUpSet α τ e) = descStepUpCount α τ e := by
  by_cases h0 : descStepUpCount α τ e = 0
  · unfold descStepUpSet; simp [h0]
  · have hpos : 0 < descStepUpCount α τ e := Nat.pos_of_ne_zero h0
    have hα : 0 < α := pos_alpha_of_descStepUpCount_pos hpos
    have hset : descStepUpSet α τ e =
        Finset.univ.filter fun i ↦ τ (descStepUpCount α τ e) ≤ e i := by
      unfold descStepUpSet; simp [not_le.mpr hα, h0]
    refine le_antisymm ?_ (hset ▸ descStepUpCount_le_card_filter_of_pos hpos)
    by_contra hgt; have hlt : descStepUpCount α τ e < #(descStepUpSet α τ e) := Nat.lt_of_not_ge hgt
    set m := #(descStepUpSet α τ e); have hm_le : m ≤ Fintype.card ι := Finset.card_le_univ _
    have hτ_le := hτ hα ⟨hpos, descStepUpCount_le_card α τ e⟩ ⟨by omega, hm_le⟩ hlt.le
    have hsub : descStepUpSet α τ e ⊆ Finset.univ.filter fun i ↦ τ m ≤ e i := fun i hi ↦
      Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, hτ_le.trans ((mem_descStepUpSet_iff α τ e i).mp hi).2⟩
    have := le_descStepUpCount_of_le_card hα τ e (by omega) hm_le (Finset.card_le_card hsub); omega

private theorem descStepUpCount_eq_sup_descOrderStat {ι L : Type*} [Fintype ι] [LinearOrder L]
    [Inhabited L] {α : ℝ} (hα : 0 < α) (τ : ℕ → L) (e : ι → L) :
    descStepUpCount α τ e = (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
      if τ k ≤ descOrderStat e k then k else 0 := by
  unfold descStepUpCount; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hα)]
  refine Finset.sup_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk; simp only [le_descOrderStat_iff_card_ge e hk.1 hk.2 (τ k)]

private theorem descStepUpCount_mono {ι L : Type*} [Fintype ι] [LinearOrder L]
    (α : ℝ) (τ : ℕ → L) {e₁ e₂ : ι → L} (he : ∀ i, e₁ i ≤ e₂ i) :
    descStepUpCount α τ e₁ ≤ descStepUpCount α τ e₂ := by
  by_cases h0 : descStepUpCount α τ e₁ = 0
  · simp [h0]
  · have hpos : 0 < descStepUpCount α τ e₁ := Nat.pos_of_ne_zero h0
    refine le_descStepUpCount_of_le_card (pos_alpha_of_descStepUpCount_pos hpos) τ e₂ hpos
      (descStepUpCount_le_card α τ e₁) ?_
    exact (descStepUpCount_le_card_filter_of_pos hpos).trans (Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, ((Finset.mem_filter.mp hi).2).trans (he i)⟩)

private theorem descStepUpSet_mono {ι L : Type*} [Fintype ι] [LinearOrder L]
    (α : ℝ) {τ : ℕ → L} (hτ : 0 < α → AntitoneOn τ (Set.Icc 1 (Fintype.card ι)))
    {e₁ e₂ : ι → L} (he : ∀ i, e₁ i ≤ e₂ i) : descStepUpSet α τ e₁ ⊆ descStepUpSet α τ e₂ := by
  intro i hi; rw [mem_descStepUpSet_iff] at hi ⊢
  have hk := descStepUpCount_mono α τ he
  have hpos₂ : 0 < descStepUpCount α τ e₂ := lt_of_lt_of_le hi.1 hk
  have hτ_le := hτ (pos_alpha_of_descStepUpCount_pos hi.1)
    ⟨hi.1, descStepUpCount_le_card α τ e₁⟩ ⟨hpos₂, descStepUpCount_le_card α τ e₂⟩ hk
  exact ⟨hpos₂, (hτ_le.trans hi.2).trans (he i)⟩

private theorem descStepUpCount_mono_level {ι L : Type*} [Fintype ι] [LinearOrder L]
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) {τ₁ τ₂ : ℕ → L}
    (hτ : 0 < α₁ → ∀ k ∈ Finset.Icc 1 (Fintype.card ι), τ₂ k ≤ τ₁ k) (e : ι → L) :
    descStepUpCount α₁ τ₁ e ≤ descStepUpCount α₂ τ₂ e := by
  by_cases h0 : descStepUpCount α₁ τ₁ e = 0
  · simp [h0]
  · have hpos : 0 < descStepUpCount α₁ τ₁ e := Nat.pos_of_ne_zero h0
    have hα₁ : 0 < α₁ := pos_alpha_of_descStepUpCount_pos hpos
    have hk_le : descStepUpCount α₁ τ₁ e ≤ Fintype.card ι := descStepUpCount_le_card α₁ τ₁ e
    refine le_descStepUpCount_of_le_card (hα₁.trans_le hα) τ₂ e hpos hk_le ?_
    exact (descStepUpCount_le_card_filter_of_pos hpos).trans (Finset.card_le_card fun i hi ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        (hτ hα₁ _ (Finset.mem_Icc.mpr ⟨hpos, hk_le⟩)).trans (Finset.mem_filter.mp hi).2⟩)

private theorem descStepUpSet_mono_level {ι L : Type*} [Fintype ι] [LinearOrder L]
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) {τ₁ τ₂ : ℕ → L}
    (hτ₂ : 0 < α₂ → AntitoneOn τ₂ (Set.Icc 1 (Fintype.card ι)))
    (hτ : 0 < α₁ → ∀ k ∈ Finset.Icc 1 (Fintype.card ι), τ₂ k ≤ τ₁ k) (e : ι → L) :
    descStepUpSet α₁ τ₁ e ⊆ descStepUpSet α₂ τ₂ e := by
  intro i hi; rw [mem_descStepUpSet_iff] at hi ⊢
  have hα₁ : 0 < α₁ := pos_alpha_of_descStepUpCount_pos hi.1
  have hk := descStepUpCount_mono_level hα hτ e
  have hpos₂ : 0 < descStepUpCount α₂ τ₂ e := lt_of_lt_of_le hi.1 hk
  have hk₁_mem : descStepUpCount α₁ τ₁ e ∈ Set.Icc 1 (Fintype.card ι) :=
    ⟨hi.1, descStepUpCount_le_card α₁ τ₁ e⟩
  have hτ_step := (hτ₂ (hα₁.trans_le hα) hk₁_mem ⟨hpos₂, descStepUpCount_le_card α₂ τ₂ e⟩ hk).trans
    (hτ hα₁ _ (Finset.mem_Icc.mpr hk₁_mem))
  exact ⟨hpos₂, hτ_step.trans hi.2⟩

private theorem measurable_descStepUpCount {ι 𝒳 L : Type*} [Fintype ι] [LinearOrder L]
    [MeasurableSpace 𝒳] (α : ℝ) (τ : ℕ → L) {E : ι → 𝒳 → L}
    (hmeas : ∀ i k, MeasurableSet {x | τ k ≤ E i x}) :
    Measurable fun x ↦ descStepUpCount α τ (fun i ↦ E i x) := by
  by_cases hα : α ≤ 0
  · have h0 : (fun x ↦ descStepUpCount α τ (fun i ↦ E i x)) = fun _ ↦ 0 := by
      ext x; unfold descStepUpCount; simp [hα]
    rw [h0]; exact measurable_const
  · have h_eq : (fun x ↦ descStepUpCount α τ (fun i ↦ E i x)) =
        fun x ↦ (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
          if k ≤ ∑ i : ι, (if τ k ≤ E i x then (1 : ℕ) else 0) then k else 0 := by
      ext x; unfold descStepUpCount; simp only [hα, ↓reduceIte]
      refine Finset.sup_congr rfl fun k _ ↦ ?_; rw [Finset.card_filter]
    rw [h_eq]; refine measurable_finset_sup_nat _ _ fun k _ ↦ ?_
    have hsum : Measurable fun x ↦ ∑ i : ι, if τ k ≤ E i x then (1 : ℕ) else 0 :=
      Finset.measurable_fun_sum _ fun i _ ↦
        Measurable.ite (hmeas i k) measurable_const measurable_const
    exact Measurable.ite (measurableSet_le measurable_const hsum) measurable_const measurable_const

private theorem measurable_descStepUpSet {ι 𝒳 L : Type*} [Fintype ι] [LinearOrder L]
    [MeasurableSpace 𝒳] (α : ℝ) (τ : ℕ → L) {E : ι → 𝒳 → L}
    (hmeas : ∀ i k, MeasurableSet {x | τ k ≤ E i x}) :
    Measurable fun x ↦ descStepUpSet α τ (fun i ↦ E i x) := by
  rw [measurable_finset_iff]; intro i; refine measurableSet_setOfPred.mp ?_
  have h_eq : {x | i ∈ descStepUpSet α τ (fun j ↦ E j x)} =
      ⋃ k ∈ Finset.Icc 1 (Fintype.card ι),
        ({x | descStepUpCount α τ (fun j ↦ E j x) = k} ∩ {x | τ k ≤ E i x}) := by
    ext x; simp only [mem_descStepUpSet_iff, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq,
      Finset.mem_Icc]
    exact ⟨fun ⟨hpos, hle⟩ ↦ ⟨_, ⟨hpos, descStepUpCount_le_card α τ _⟩, rfl, hle⟩,
      fun ⟨_, hk, hkeq, hle⟩ ↦ ⟨hkeq ▸ hk.1, hkeq ▸ hle⟩⟩
  rw [h_eq]; exact Finset.measurableSet_biUnion _ fun k _ ↦
    (measurableSet_eq_fun (measurable_descStepUpCount α τ hmeas) measurable_const).inter (hmeas i k)

private theorem antitoneOn_fin_two {L : Type*} [LinearOrder L] {α : ℝ} {τ : ℕ → L}
    (hτ : τ 2 ≤ τ 1) : 0 < α → AntitoneOn τ (Set.Icc 1 (Fintype.card (Fin 2))) := by
  intro _ a ha b hb hab; simp only [Fintype.card_fin, Set.mem_Icc] at ha hb
  rcases (by omega : a = 1 ∧ b = 1 ∨ a = 1 ∧ b = 2 ∨ a = 2 ∧ b = 2) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact le_rfl; exact hτ; exact le_rfl]

private theorem descStepUpSet_fin_two_eq_univ_iff {L : Type*} [LinearOrder L]
    {α : ℝ} (hα : 0 < α) {τ : ℕ → L} (hτ : τ 2 ≤ τ 1) (e : Fin 2 → L) :
    descStepUpSet α τ e = Finset.univ ↔ τ 2 ≤ e 0 ∧ τ 2 ≤ e 1 := by
  constructor
  · intro huniv
    have hcard : descStepUpCount α τ e = 2 := by
      rw [← card_descStepUpSet α (antitoneOn_fin_two hτ) e, huniv]; simp
    have h0 := (mem_descStepUpSet_iff α τ e 0).mp (huniv ▸ Finset.mem_univ 0)
    have h1 := (mem_descStepUpSet_iff α τ e 1).mp (huniv ▸ Finset.mem_univ 1)
    rw [hcard] at h0 h1; exact ⟨h0.2, h1.2⟩
  · rintro ⟨h0, h1⟩
    have hfilt : (Finset.univ.filter fun i : Fin 2 ↦ τ 2 ≤ e i) = Finset.univ := by
      ext i; fin_cases i <;> simp [h0, h1]
    have hcard_eq : #(Finset.univ.filter fun i : Fin 2 ↦ τ 2 ≤ e i) = 2 := by rw [hfilt]; simp
    have hge := le_descStepUpCount_of_le_card hα τ e (by omega) (by simp) hcard_eq.ge
    have hle : descStepUpCount α τ e ≤ 2 := by simpa using descStepUpCount_le_card α τ e
    exact Finset.eq_univ_of_card _
      ((card_descStepUpSet α (antitoneOn_fin_two hτ) e).trans (le_antisymm hle hge))

private theorem mem_descStepUpSet_fin_two_iff {L : Type*} [LinearOrder L]
    {α : ℝ} (hα : 0 < α) {τ : ℕ → L} (hτ : τ 2 ≤ τ 1) (e : Fin 2 → L) (i : Fin 2) :
    i ∈ descStepUpSet α τ e ↔ τ 1 ≤ e i ∨ (τ 2 ≤ e 0 ∧ τ 2 ≤ e 1) := by
  constructor
  · intro hi; rw [mem_descStepUpSet_iff] at hi
    have hle : descStepUpCount α τ e ≤ 2 := by simpa using descStepUpCount_le_card α τ e
    rcases (by omega : descStepUpCount α τ e = 1 ∨ descStepUpCount α τ e = 2) with hk1 | hk2
    · left; exact hk1 ▸ hi.2
    · right; rw [← descStepUpSet_fin_two_eq_univ_iff hα hτ e]
      exact Finset.eq_univ_of_card _ ((card_descStepUpSet α (antitoneOn_fin_two hτ) e).trans hk2)
  · rintro (hi1 | h2)
    · have hge := le_descStepUpCount_of_le_card hα τ e le_rfl (by simp)
        (Finset.one_le_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi1⟩⟩)
      have hle : descStepUpCount α τ e ≤ 2 := by simpa using descStepUpCount_le_card α τ e
      rw [mem_descStepUpSet_iff]; refine ⟨hge, ?_⟩
      rcases (by omega : descStepUpCount α τ e = 1 ∨ descStepUpCount α τ e = 2) with hk1 | hk2
      · exact hk1 ▸ hi1
      · rw [hk2]; exact hτ.trans hi1
    · rw [(descStepUpSet_fin_two_eq_univ_iff hα hτ e).mpr h2]; exact Finset.mem_univ i

private theorem descStepUpSet_fin_two_nonempty_iff {L : Type*} [LinearOrder L]
    {α : ℝ} (hα : 0 < α) {τ : ℕ → L} (hτ : τ 2 ≤ τ 1) (e : Fin 2 → L) :
    (descStepUpSet α τ e).Nonempty ↔ τ 1 ≤ e 0 ∨ τ 1 ≤ e 1 ∨ (τ 2 ≤ e 0 ∧ τ 2 ≤ e 1) := by
  constructor
  · rintro ⟨i, hi⟩; rw [mem_descStepUpSet_fin_two_iff hα hτ] at hi; fin_cases i
    · exact hi.elim Or.inl (Or.inr ∘ Or.inr)
    · exact hi.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr)
  · rintro (h0 | h1 | hboth)
    · exact ⟨0, (mem_descStepUpSet_fin_two_iff hα hτ e 0).mpr (Or.inl h0)⟩
    · exact ⟨1, (mem_descStepUpSet_fin_two_iff hα hτ e 1).mpr (Or.inl h1)⟩
    · exact ⟨0, (mem_descStepUpSet_fin_two_iff hα hτ e 0).mpr (Or.inr hboth)⟩

end GenericDescStepUp

/-! ### Wang--Ramdas (2022) e-BH procedure on `ℝ` and `ℝ≥0∞` -/

section EBHThresholds

/-- The Wang--Ramdas e-BH critical threshold `(#ι : ℝ) / (α * k)` at level `α` and rank `k`. -/
noncomputable def ebhThreshold (ι : Type*) [Fintype ι] (α : ℝ) (k : ℕ) : ℝ :=
  (Fintype.card ι : ℝ) / (α * (k : ℝ))

lemma ebhThreshold_def (ι : Type*) [Fintype ι] (α : ℝ) (k : ℕ) :
    ebhThreshold ι α k = (Fintype.card ι : ℝ) / (α * (k : ℝ)) := by unfold ebhThreshold; rfl
lemma ebhThreshold_nonneg (ι : Type*) [Fintype ι] {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    0 ≤ ebhThreshold ι α k := by rw [ebhThreshold_def]; positivity
lemma ebhThreshold_pos (ι : Type*) [Fintype ι] [Nonempty ι] {α : ℝ} (hα : 0 < α)
    {k : ℕ} (hk : 1 ≤ k) : 0 < ebhThreshold ι α k := by
  rw [ebhThreshold_def]; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hK_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos; positivity
lemma ebhThreshold_anti_rank (ι : Type*) [Fintype ι] {α : ℝ} (hα : 0 < α)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) : ebhThreshold ι α k₂ ≤ ebhThreshold ι α k₁ := by
  rw [ebhThreshold_def, ebhThreshold_def]; have hk₁_pos : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk₁
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hα hk₁_pos)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hα.le)

lemma ebhThreshold_anti_level (ι : Type*) [Fintype ι] {α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    (hα : α₁ ≤ α₂) (k : ℕ) : ebhThreshold ι α₂ k ≤ ebhThreshold ι α₁ k := by
  rw [ebhThreshold_def, ebhThreshold_def]; by_cases hk : k = 0
  · simp [hk]
  · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (mul_pos hα₁ hk_pos)
      (mul_le_mul_of_nonneg_right hα hk_pos.le)

/-- The extended nonnegative e-BH critical threshold `ENNReal.ofReal (ebhThreshold ι α k)`. -/
noncomputable def ebhThresholdENNReal (ι : Type*) [Fintype ι] (α : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (ebhThreshold ι α k)

lemma ebhThresholdENNReal_def (ι : Type*) [Fintype ι] (α : ℝ) (k : ℕ) :
    ebhThresholdENNReal ι α k = ENNReal.ofReal (ebhThreshold ι α k) := by
  unfold ebhThresholdENNReal; rfl
lemma ebhThresholdENNReal_anti_rank (ι : Type*) [Fintype ι] {α : ℝ} (hα : 0 < α)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂) :
    ebhThresholdENNReal ι α k₂ ≤ ebhThresholdENNReal ι α k₁ :=
  ENNReal.ofReal_le_ofReal (ebhThreshold_anti_rank ι hα hk₁ hk)
lemma ebhThresholdENNReal_anti_level (ι : Type*) [Fintype ι] {α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    (hα : α₁ ≤ α₂) (k : ℕ) : ebhThresholdENNReal ι α₂ k ≤ ebhThresholdENNReal ι α₁ k :=
  ENNReal.ofReal_le_ofReal (ebhThreshold_anti_level ι hα₁ hα k)

end EBHThresholds

section EBH
variable {ι : Type*} [Fintype ι]

/-- The Wang--Ramdas e-BH rejection count on `ℝ`. -/
noncomputable def ebhCount (α : ℝ) (e : ι → ℝ) : ℕ :=
  if α ≤ 0 then 0 else (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
    if k ≤ #(Finset.univ.filter fun i ↦ ebhThreshold ι α k ≤ e i) then k else 0

lemma ebhCount_def (α : ℝ) (e : ι → ℝ) :
    ebhCount α e = if α ≤ 0 then 0 else (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
      if k ≤ #(Finset.univ.filter fun i ↦ ebhThreshold ι α k ≤ e i) then k else 0 := by
  unfold ebhCount; rfl
lemma ebhCount_eq_zero_of_nonpos {α : ℝ} (hα : α ≤ 0) (e : ι → ℝ) :
    ebhCount α e = 0 := by simp [ebhCount_def, hα]
@[simp] lemma ebhCount_zero_level (e : ι → ℝ) : ebhCount 0 e = 0 :=
  ebhCount_eq_zero_of_nonpos le_rfl e
@[simp] lemma ebhCount_of_isEmpty [IsEmpty ι] (α : ℝ) (e : ι → ℝ) : ebhCount α e = 0 := by
  rw [ebhCount_def]; simp
lemma ebhCount_le_card (α : ℝ) (e : ι → ℝ) : ebhCount α e ≤ Fintype.card ι :=
  descStepUpCount_le_card α (ebhThreshold ι α) e

/-- The Wang--Ramdas e-BH rejection set on `ℝ`. -/
noncomputable def ebhRejectionSet (α : ℝ) (e : ι → ℝ) : Finset ι :=
  if α ≤ 0 ∨ ebhCount α e = 0 then ∅
  else Finset.univ.filter fun i ↦ ebhThreshold ι α (ebhCount α e) ≤ e i

lemma ebhRejectionSet_def (α : ℝ) (e : ι → ℝ) :
    ebhRejectionSet α e = if α ≤ 0 ∨ ebhCount α e = 0 then ∅
      else Finset.univ.filter fun i ↦ ebhThreshold ι α (ebhCount α e) ≤ e i := by
  unfold ebhRejectionSet; rfl
@[simp, grind =] lemma mem_ebhRejectionSet_iff (α : ℝ) (e : ι → ℝ) (i : ι) :
    i ∈ ebhRejectionSet α e ↔ 0 < ebhCount α e ∧ ebhThreshold ι α (ebhCount α e) ≤ e i :=
  mem_descStepUpSet_iff α (ebhThreshold ι α) e i
lemma ebhRejectionSet_eq_empty_of_nonpos {α : ℝ} (hα : α ≤ 0) (e : ι → ℝ) :
    ebhRejectionSet α e = ∅ := by simp [ebhRejectionSet_def, hα]
@[simp] lemma ebhRejectionSet_zero_level (e : ι → ℝ) : ebhRejectionSet 0 e = ∅ :=
  ebhRejectionSet_eq_empty_of_nonpos le_rfl e
lemma ebhRejectionSet_of_isEmpty [IsEmpty ι] (α : ℝ) (e : ι → ℝ) :
    ebhRejectionSet α e = ∅ := Finset.eq_empty_of_isEmpty _

/-- Self-consistency of e-BH on `ℝ`: `#(ebhRejectionSet α e) = ebhCount α e`. -/
theorem card_ebhRejectionSet (α : ℝ) (e : ι → ℝ) : #(ebhRejectionSet α e) = ebhCount α e :=
  card_descStepUpSet α (fun hα _ ha _ _ hab ↦ ebhThreshold_anti_rank ι hα ha.1 hab) e
lemma ebhRejectionSet_eq_empty_iff (α : ℝ) (e : ι → ℝ) :
    ebhRejectionSet α e = ∅ ↔ ebhCount α e = 0 := by
  rw [← Finset.card_eq_zero, card_ebhRejectionSet]

/-- Order-statistic representation of `ebhCount` for `0 < α`. -/
theorem ebhCount_eq_sup_descOrderStat {α : ℝ} (hα : 0 < α) (e : ι → ℝ) :
    ebhCount α e = (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
      if ebhThreshold ι α k ≤ descOrderStat e k then k else 0 :=
  descStepUpCount_eq_sup_descOrderStat hα (ebhThreshold ι α) e
lemma ebhCount_mono (α : ℝ) {e₁ e₂ : ι → ℝ} (he : ∀ i, e₁ i ≤ e₂ i) :
    ebhCount α e₁ ≤ ebhCount α e₂ := descStepUpCount_mono α (ebhThreshold ι α) he
lemma ebhRejectionSet_mono (α : ℝ) {e₁ e₂ : ι → ℝ} (he : ∀ i, e₁ i ≤ e₂ i) :
    ebhRejectionSet α e₁ ⊆ ebhRejectionSet α e₂ :=
  descStepUpSet_mono α (fun hα _ ha _ _ hab ↦ ebhThreshold_anti_rank ι hα ha.1 hab) he
lemma ebhCount_mono_level {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (e : ι → ℝ) :
    ebhCount α₁ e ≤ ebhCount α₂ e :=
  descStepUpCount_mono_level hα (fun hα₁ k _ ↦ ebhThreshold_anti_level ι hα₁ hα k) e
lemma ebhRejectionSet_mono_level {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (e : ι → ℝ) :
    ebhRejectionSet α₁ e ⊆ ebhRejectionSet α₂ e :=
  descStepUpSet_mono_level hα (fun hα₂ _ ha _ _ hab ↦ ebhThreshold_anti_rank ι hα₂ ha.1 hab)
    (fun hα₁ k _ ↦ ebhThreshold_anti_level ι hα₁ hα k) e
lemma measurable_ebhCount {𝒳 : Type*} [MeasurableSpace 𝒳] (α : ℝ)
    {E : ι → 𝒳 → ℝ} (hE : ∀ i, Measurable (E i)) :
    Measurable fun x ↦ ebhCount α (fun i ↦ E i x) :=
  measurable_descStepUpCount α (ebhThreshold ι α) fun i _ ↦ measurableSet_le measurable_const (hE i)
lemma measurable_ebhRejectionSet {𝒳 : Type*} [MeasurableSpace 𝒳] (α : ℝ)
    {E : ι → 𝒳 → ℝ} (hE : ∀ i, Measurable (E i)) :
    Measurable fun x ↦ ebhRejectionSet α (fun i ↦ E i x) :=
  measurable_descStepUpSet α (ebhThreshold ι α) fun i _ ↦ measurableSet_le measurable_const (hE i)

/-- The Wang--Ramdas e-BH rejection count for extended nonnegative inputs `e : ι → ℝ≥0∞`. -/
noncomputable def ebhCountENNReal (α : ℝ) (e : ι → ℝ≥0∞) : ℕ :=
  if α ≤ 0 then 0 else (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
    if k ≤ #(Finset.univ.filter fun i ↦ ebhThresholdENNReal ι α k ≤ e i) then k else 0

lemma ebhCountENNReal_def (α : ℝ) (e : ι → ℝ≥0∞) :
    ebhCountENNReal α e = if α ≤ 0 then 0 else (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
      if k ≤ #(Finset.univ.filter fun i ↦ ebhThresholdENNReal ι α k ≤ e i) then k else 0 := by
  unfold ebhCountENNReal; rfl
lemma ebhCountENNReal_eq_zero_of_nonpos {α : ℝ} (hα : α ≤ 0) (e : ι → ℝ≥0∞) :
    ebhCountENNReal α e = 0 := by simp [ebhCountENNReal_def, hα]
@[simp] lemma ebhCountENNReal_zero_level (e : ι → ℝ≥0∞) : ebhCountENNReal 0 e = 0 :=
  ebhCountENNReal_eq_zero_of_nonpos le_rfl e
@[simp] lemma ebhCountENNReal_of_isEmpty [IsEmpty ι] (α : ℝ) (e : ι → ℝ≥0∞) :
    ebhCountENNReal α e = 0 := by rw [ebhCountENNReal_def]; simp
lemma ebhCountENNReal_le_card (α : ℝ) (e : ι → ℝ≥0∞) :
    ebhCountENNReal α e ≤ Fintype.card ι := descStepUpCount_le_card α (ebhThresholdENNReal ι α) e

/-- The Wang--Ramdas e-BH rejection set for extended nonnegative inputs `e : ι → ℝ≥0∞`. -/
noncomputable def ebhRejectionSetENNReal (α : ℝ) (e : ι → ℝ≥0∞) : Finset ι :=
  if α ≤ 0 ∨ ebhCountENNReal α e = 0 then ∅
  else Finset.univ.filter fun i ↦ ebhThresholdENNReal ι α (ebhCountENNReal α e) ≤ e i

lemma ebhRejectionSetENNReal_def (α : ℝ) (e : ι → ℝ≥0∞) :
    ebhRejectionSetENNReal α e = if α ≤ 0 ∨ ebhCountENNReal α e = 0 then ∅
      else Finset.univ.filter fun i ↦ ebhThresholdENNReal ι α (ebhCountENNReal α e) ≤ e i := by
  unfold ebhRejectionSetENNReal; rfl
@[simp, grind =] lemma mem_ebhRejectionSetENNReal_iff (α : ℝ) (e : ι → ℝ≥0∞) (i : ι) :
    i ∈ ebhRejectionSetENNReal α e ↔
      0 < ebhCountENNReal α e ∧ ebhThresholdENNReal ι α (ebhCountENNReal α e) ≤ e i :=
  mem_descStepUpSet_iff α (ebhThresholdENNReal ι α) e i
lemma ebhRejectionSetENNReal_eq_empty_of_nonpos {α : ℝ} (hα : α ≤ 0) (e : ι → ℝ≥0∞) :
    ebhRejectionSetENNReal α e = ∅ := by simp [ebhRejectionSetENNReal_def, hα]
@[simp] lemma ebhRejectionSetENNReal_zero_level (e : ι → ℝ≥0∞) :
    ebhRejectionSetENNReal 0 e = ∅ := ebhRejectionSetENNReal_eq_empty_of_nonpos le_rfl e
lemma ebhRejectionSetENNReal_of_isEmpty [IsEmpty ι] (α : ℝ) (e : ι → ℝ≥0∞) :
    ebhRejectionSetENNReal α e = ∅ := Finset.eq_empty_of_isEmpty _

/-- Self-consistency of e-BH on `ℝ≥0∞`: `#(ebhRejectionSetENNReal α e) = ebhCountENNReal α e`. -/
theorem card_ebhRejectionSetENNReal (α : ℝ) (e : ι → ℝ≥0∞) :
    #(ebhRejectionSetENNReal α e) = ebhCountENNReal α e :=
  card_descStepUpSet α (fun hα _ ha _ _ hab ↦ ebhThresholdENNReal_anti_rank ι hα ha.1 hab) e
lemma ebhRejectionSetENNReal_eq_empty_iff (α : ℝ) (e : ι → ℝ≥0∞) :
    ebhRejectionSetENNReal α e = ∅ ↔ ebhCountENNReal α e = 0 := by
  rw [← Finset.card_eq_zero, card_ebhRejectionSetENNReal]

/-- Order-statistic representation of `ebhCountENNReal` for `0 < α`. -/
theorem ebhCountENNReal_eq_sup_descOrderStat {α : ℝ} (hα : 0 < α) (e : ι → ℝ≥0∞) :
    ebhCountENNReal α e = (Finset.Icc 1 (Fintype.card ι)).sup fun k ↦
      if ebhThresholdENNReal ι α k ≤ descOrderStat e k then k else 0 :=
  descStepUpCount_eq_sup_descOrderStat hα (ebhThresholdENNReal ι α) e
lemma ebhCountENNReal_mono (α : ℝ) {e₁ e₂ : ι → ℝ≥0∞} (he : ∀ i, e₁ i ≤ e₂ i) :
    ebhCountENNReal α e₁ ≤ ebhCountENNReal α e₂ :=
  descStepUpCount_mono α (ebhThresholdENNReal ι α) he
lemma ebhRejectionSetENNReal_mono (α : ℝ) {e₁ e₂ : ι → ℝ≥0∞} (he : ∀ i, e₁ i ≤ e₂ i) :
    ebhRejectionSetENNReal α e₁ ⊆ ebhRejectionSetENNReal α e₂ :=
  descStepUpSet_mono α (fun hα _ ha _ _ hab ↦ ebhThresholdENNReal_anti_rank ι hα ha.1 hab) he
lemma ebhCountENNReal_mono_level {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (e : ι → ℝ≥0∞) :
    ebhCountENNReal α₁ e ≤ ebhCountENNReal α₂ e :=
  descStepUpCount_mono_level hα (fun hα₁ k _ ↦ ebhThresholdENNReal_anti_level ι hα₁ hα k) e
lemma ebhRejectionSetENNReal_mono_level {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) (e : ι → ℝ≥0∞) :
    ebhRejectionSetENNReal α₁ e ⊆ ebhRejectionSetENNReal α₂ e :=
  descStepUpSet_mono_level hα
    (fun hα₂ _ ha _ _ hab ↦ ebhThresholdENNReal_anti_rank ι hα₂ ha.1 hab)
    (fun hα₁ k _ ↦ ebhThresholdENNReal_anti_level ι hα₁ hα k) e

lemma measurable_ebhCountENNReal {𝒳 : Type*} [MeasurableSpace 𝒳] (α : ℝ)
    {E : ι → 𝒳 → ℝ≥0∞} (hE : ∀ i, Measurable (E i)) :
    Measurable fun x ↦ ebhCountENNReal α (fun i ↦ E i x) :=
  measurable_descStepUpCount α (ebhThresholdENNReal ι α) fun i _ ↦
    measurableSet_le measurable_const (hE i)

lemma measurable_ebhRejectionSetENNReal {𝒳 : Type*} [MeasurableSpace 𝒳] (α : ℝ)
    {E : ι → 𝒳 → ℝ≥0∞} (hE : ∀ i, Measurable (E i)) :
    Measurable fun x ↦ ebhRejectionSetENNReal α (fun i ↦ E i x) :=
  measurable_descStepUpSet α (ebhThresholdENNReal ι α) fun i _ ↦
    measurableSet_le measurable_const (hE i)

/-- Compatibility of `ebhCountENNReal` and `ebhCount` along `ENNReal.ofReal`. -/
@[simp] theorem ebhCountENNReal_ofReal (α : ℝ) (e : ι → ℝ) :
    ebhCountENNReal α (fun i ↦ ENNReal.ofReal (e i)) = ebhCount α e := by
  by_cases hι : IsEmpty ι
  · simp
  · rw [not_isEmpty_iff] at hι
    by_cases hα : α ≤ 0
    · rw [ebhCountENNReal_eq_zero_of_nonpos hα, ebhCount_eq_zero_of_nonpos hα]
    · push Not at hα
      rw [ebhCountENNReal_def, ebhCount_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hα)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hα))]
      refine Finset.sup_congr rfl fun k hk ↦ ?_
      have hpos : 0 < ebhThreshold ι α k := ebhThreshold_pos ι hα (Finset.mem_Icc.mp hk).1
      have hfilt : (Finset.univ.filter fun i ↦ ebhThresholdENNReal ι α k ≤ ENNReal.ofReal (e i)) =
          Finset.univ.filter fun i ↦ ebhThreshold ι α k ≤ e i := by
        ext i; rw [Finset.mem_filter, Finset.mem_filter, ebhThresholdENNReal_def]
        simp only [Finset.mem_univ, true_and]
        exact ⟨fun h ↦ (ENNReal.ofReal_le_ofReal_iff
          (ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hpos).trans_le h)).le).mp h,
          ENNReal.ofReal_le_ofReal⟩
      rw [hfilt]

/-- Compatibility of `ebhRejectionSetENNReal` and `ebhRejectionSet` along `ENNReal.ofReal`. -/
@[simp] theorem ebhRejectionSetENNReal_ofReal (α : ℝ) (e : ι → ℝ) :
    ebhRejectionSetENNReal α (fun i ↦ ENNReal.ofReal (e i)) = ebhRejectionSet α e := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  · rw [not_isEmpty_iff] at hι; ext i
    rw [mem_ebhRejectionSetENNReal_iff, mem_ebhRejectionSet_iff, ebhCountENNReal_ofReal,
      ebhThresholdENNReal_def]
    refine and_congr_right fun hpos ↦ ?_
    have hα : 0 < α := pos_alpha_of_descStepUpCount_pos hpos
    have ht_pos : 0 < ebhThreshold ι α (ebhCount α e) := ebhThreshold_pos ι hα hpos
    exact ⟨fun h ↦ (ENNReal.ofReal_le_ofReal_iff
      (ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr ht_pos).trans_le h)).le).mp h,
      ENNReal.ofReal_le_ofReal⟩

end EBH

/-! ### Explicit two-hypothesis (`Fin 2`) e-BH characterizations -/

section FinTwoEBH

private theorem ebhThreshold_fin_two_one (α : ℝ) : ebhThreshold (Fin 2) α 1 = 2 / α := by
  rw [ebhThreshold_def]; simp
private theorem ebhThreshold_fin_two_two (α : ℝ) : ebhThreshold (Fin 2) α 2 = 1 / α := by
  rw [ebhThreshold_def, Fintype.card_fin]; push_cast; field_simp

/-- On `Fin 2` with `0 < α`, `ebhRejectionSet α e = Finset.univ` iff both coordinates ≥ `1 / α`. -/
theorem ebhRejectionSet_fin_two_eq_univ_iff {α : ℝ} (hα : 0 < α) (e : Fin 2 → ℝ) :
    ebhRejectionSet α e = Finset.univ ↔ 1 / α ≤ e 0 ∧ 1 / α ≤ e 1 := by
  simpa only [show descStepUpSet α (ebhThreshold (Fin 2) α) e = ebhRejectionSet α e from rfl,
    ebhThreshold_fin_two_two] using
    descStepUpSet_fin_two_eq_univ_iff hα (ebhThreshold_anti_rank (Fin 2) hα le_rfl (by omega)) e

lemma mem_ebhRejectionSet_fin_two_iff {α : ℝ} (hα : 0 < α) (e : Fin 2 → ℝ) (i : Fin 2) :
    i ∈ ebhRejectionSet α e ↔ 2 / α ≤ e i ∨ (1 / α ≤ e 0 ∧ 1 / α ≤ e 1) := by
  simpa only [show descStepUpSet α (ebhThreshold (Fin 2) α) e = ebhRejectionSet α e from rfl,
    ebhThreshold_fin_two_one, ebhThreshold_fin_two_two] using
    mem_descStepUpSet_fin_two_iff hα (ebhThreshold_anti_rank (Fin 2) hα le_rfl (by omega)) e i

lemma ebhRejectionSet_fin_two_nonempty_iff {α : ℝ} (hα : 0 < α) (e : Fin 2 → ℝ) :
    (ebhRejectionSet α e).Nonempty ↔
      2 / α ≤ e 0 ∨ 2 / α ≤ e 1 ∨ (1 / α ≤ e 0 ∧ 1 / α ≤ e 1) := by
  simpa only [show descStepUpSet α (ebhThreshold (Fin 2) α) e = ebhRejectionSet α e from rfl,
    ebhThreshold_fin_two_one, ebhThreshold_fin_two_two] using
    descStepUpSet_fin_two_nonempty_iff hα (ebhThreshold_anti_rank (Fin 2) hα le_rfl (by omega)) e

lemma ebhRejectionSetENNReal_fin_two_eq_univ_iff {α : ℝ} (hα : 0 < α) (e : Fin 2 → ℝ≥0∞) :
    ebhRejectionSetENNReal α e = Finset.univ ↔
      ENNReal.ofReal (1 / α) ≤ e 0 ∧ ENNReal.ofReal (1 / α) ≤ e 1 := by
  simpa only [show descStepUpSet α (ebhThresholdENNReal (Fin 2) α) e = ebhRejectionSetENNReal α e
    from rfl, ebhThresholdENNReal_def, ebhThreshold_fin_two_two] using
    descStepUpSet_fin_two_eq_univ_iff hα
      (ebhThresholdENNReal_anti_rank (Fin 2) hα le_rfl (by omega)) e

lemma mem_ebhRejectionSetENNReal_fin_two_iff {α : ℝ} (hα : 0 < α) (e : Fin 2 → ℝ≥0∞)
    (i : Fin 2) :
    i ∈ ebhRejectionSetENNReal α e ↔
      ENNReal.ofReal (2 / α) ≤ e i ∨
        (ENNReal.ofReal (1 / α) ≤ e 0 ∧ ENNReal.ofReal (1 / α) ≤ e 1) := by
  simpa only [show descStepUpSet α (ebhThresholdENNReal (Fin 2) α) e = ebhRejectionSetENNReal α e
    from rfl, ebhThresholdENNReal_def, ebhThreshold_fin_two_one, ebhThreshold_fin_two_two] using
    mem_descStepUpSet_fin_two_iff hα
      (ebhThresholdENNReal_anti_rank (Fin 2) hα le_rfl (by omega)) e i

lemma ebhRejectionSetENNReal_fin_two_nonempty_iff {α : ℝ} (hα : 0 < α) (e : Fin 2 → ℝ≥0∞) :
    (ebhRejectionSetENNReal α e).Nonempty ↔
      ENNReal.ofReal (2 / α) ≤ e 0 ∨ ENNReal.ofReal (2 / α) ≤ e 1 ∨
        (ENNReal.ofReal (1 / α) ≤ e 0 ∧ ENNReal.ofReal (1 / α) ≤ e 1) := by
  simpa only [show descStepUpSet α (ebhThresholdENNReal (Fin 2) α) e = ebhRejectionSetENNReal α e
    from rfl, ebhThresholdENNReal_def, ebhThreshold_fin_two_one, ebhThreshold_fin_two_two] using
    descStepUpSet_fin_two_nonempty_iff hα
      (ebhThresholdENNReal_anti_rank (Fin 2) hα le_rfl (by omega)) e

end FinTwoEBH

/-! ### Reciprocal calibration bridge to classical Benjamini--Hochberg -/

section CalibrationBridge

/-- Reciprocal calibration map `ψ : ℝ≥0∞ → ℝ` sending `0 ↦ 2`, `⊤ ↦ 0`, and `u ↦ u⁻¹.toReal` for
`0 < u < ⊤`. -/
noncomputable def ennrealToPValue (u : ℝ≥0∞) : ℝ :=
  if u = 0 then 2 else if u = ⊤ then 0 else u⁻¹.toReal

lemma ennrealToPValue_def (u : ℝ≥0∞) :
    ennrealToPValue u = if u = 0 then 2 else if u = ⊤ then 0 else u⁻¹.toReal := by
  unfold ennrealToPValue; rfl
@[simp] lemma ennrealToPValue_zero : ennrealToPValue 0 = 2 := by simp [ennrealToPValue_def]
@[simp] lemma ennrealToPValue_top : ennrealToPValue ⊤ = 0 := by simp [ennrealToPValue_def]
lemma ennrealToPValue_of_ne_zero_ne_top {u : ℝ≥0∞} (hu₀ : u ≠ 0) (hu_top : u ≠ ⊤) :
    ennrealToPValue u = u⁻¹.toReal := by simp [ennrealToPValue_def, hu₀, hu_top]
lemma ennrealToPValue_nonneg (u : ℝ≥0∞) : 0 ≤ ennrealToPValue u := by
  rw [ennrealToPValue_def]; split_ifs <;> positivity
lemma measurable_ennrealToPValue : Measurable ennrealToPValue := by
  unfold ennrealToPValue
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite (measurableSet_singleton ⊤) measurable_const
      (ENNReal.measurable_toReal.comp measurable_inv))

lemma ennrealToPValue_anti {u v : ℝ≥0∞} (hu : 0 < u) (huv : u ≤ v) :
    ennrealToPValue v ≤ ennrealToPValue u := by
  have hu₀ : u ≠ 0 := hu.ne'; have hv₀ : v ≠ 0 := (hu.trans_le huv).ne'
  by_cases hv_top : v = ⊤
  · rw [hv_top, ennrealToPValue_top]; exact ennrealToPValue_nonneg u
  · have hu_top : u ≠ ⊤ := fun h ↦ hv_top (top_le_iff.mp (h ▸ huv))
    rw [ennrealToPValue_of_ne_zero_ne_top hv₀ hv_top, ennrealToPValue_of_ne_zero_ne_top hu₀ hu_top]
    exact ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr hu₀) (ENNReal.inv_le_inv.mpr huv)

/-- For `t ∈ (0, 1]` and `u : ℝ≥0∞`, `ennrealToPValue u ≤ t` iff `ENNReal.ofReal (1 / t) ≤ u`. -/
theorem ennrealToPValue_le_iff {u : ℝ≥0∞} {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
    ennrealToPValue u ≤ t ↔ ENNReal.ofReal (1 / t) ≤ u := by
  by_cases hu₀ : u = 0
  · subst hu₀; rw [ennrealToPValue_zero]
    have hpos : 0 < ENNReal.ofReal (1 / t) := ENNReal.ofReal_pos.mpr (one_div_pos.mpr ht₀)
    exact ⟨fun h ↦ by linarith, fun h ↦ absurd (hpos.trans_le h) (lt_irrefl 0)⟩
  · by_cases hu_top : u = ⊤
    · subst hu_top; simp [ht₀.le]
    · rw [ennrealToPValue_of_ne_zero_ne_top hu₀ hu_top,
        ← ENNReal.le_ofReal_iff_toReal_le (ENNReal.inv_ne_top.mpr hu₀) ht₀.le,
        one_div, ENNReal.ofReal_inv_of_pos ht₀, ENNReal.inv_le_iff_inv_le]

/-- Exact rank-count bridge between `ebhCountENNReal` and `bhCount` for `α ∈ (0, 1]`. -/
theorem ebhCountENNReal_eq_bhCount {ι : Type*} [Fintype ι] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (e : ι → ℝ≥0∞) :
    ebhCountENNReal α e = bhCount α (fun i ↦ ennrealToPValue (e i)) := by
  by_cases hι : IsEmpty ι
  · rw [ebhCountENNReal_of_isEmpty, bhCount_def, stepUpCount_def]; simp
  · rw [not_isEmpty_iff] at hι
    rw [ebhCountENNReal_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hα₀)),
      bhCount_def, stepUpCount_def]
    refine Finset.sup_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
    have hbh_pos : 0 < bhThreshold ι α k := by
      rw [bhThreshold_def]; have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
      have hK_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos; positivity
    have hinv : 1 / bhThreshold ι α k = ebhThreshold ι α k := by
      rw [bhThreshold_def, ebhThreshold_def, one_div_div]
    have hfilt : (Finset.univ.filter fun i ↦ ebhThresholdENNReal ι α k ≤ e i) =
        @Finset.filter ι (fun i ↦ ennrealToPValue (e i) ≤ bhThreshold ι α k)
          (Classical.decPred _) Finset.univ := by
      ext i; rw [Finset.mem_filter, Finset.mem_filter, ebhThresholdENNReal_def, ← hinv]
      simp only [Finset.mem_univ, true_and]
      exact (ennrealToPValue_le_iff hbh_pos (bhThreshold_le_one ι hα₁ hk.2)).symm
    rw [hfilt]

/-- Exact set-level bridge between `ebhRejectionSetENNReal` and classical `bhRejectionSet` for
`α ∈ (0, 1]`. -/
theorem ebhRejectionSetENNReal_eq_bhRejectionSet {ι : Type*} [Fintype ι] {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (e : ι → ℝ≥0∞) :
    ebhRejectionSetENNReal α e = bhRejectionSet α (fun i ↦ ennrealToPValue (e i)) := by
  by_cases hι : IsEmpty ι
  · exact Subsingleton.elim _ _
  · rw [not_isEmpty_iff] at hι; ext i
    rw [mem_ebhRejectionSetENNReal_iff, bhRejectionSet_def, mem_stepUpSet_iff, ← bhCount_def,
      ← ebhCountENNReal_eq_bhCount hα₀ hα₁ e]
    refine and_congr_right fun hpos ↦ ?_
    have hbh_pos : 0 < bhThreshold ι α (ebhCountENNReal α e) := by
      rw [bhThreshold_def]; have hk_pos : (0 : ℝ) < ebhCountENNReal α e := Nat.cast_pos.mpr hpos
      have hK_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos; positivity
    have hinv : 1 / bhThreshold ι α (ebhCountENNReal α e) =
        ebhThreshold ι α (ebhCountENNReal α e) := by
      rw [bhThreshold_def, ebhThreshold_def, one_div_div]
    rw [ebhThresholdENNReal_def, ← hinv]
    exact (ennrealToPValue_le_iff hbh_pos
      (bhThreshold_le_one ι hα₁ (ebhCountENNReal_le_card α e))).symm

/-- Super-uniformity of `ennrealToPValue ∘ M` on `[0, 1]` under Ville's tail bound. -/
theorem measureReal_ennrealToPValue_le {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳}
    {M : 𝒳 → ℝ≥0∞} (htop : μ {x | M x = ⊤} = 0)
    (hville : ∀ u ∈ Set.Ioc (0 : ℝ) 1, μ.real {x | ENNReal.ofReal (1 / u) ≤ M x} ≤ u)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : μ.real {x | ennrealToPValue (M x) ≤ u} ≤ u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · have hset : {x | ennrealToPValue (M x) ≤ 0} = {x | M x = ⊤} := by
      ext x; simp only [Set.mem_ofPred_eq]; constructor
      · intro hx; by_contra hne; by_cases h0 : M x = 0
        · rw [h0, ennrealToPValue_zero] at hx; linarith
        · rw [ennrealToPValue_of_ne_zero_ne_top h0 hne] at hx
          have hpos : 0 < (M x)⁻¹.toReal :=
            ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hne) (ENNReal.inv_ne_top.mpr h0)
          linarith
      · intro hx; simp [hx]
    rw [hset, measureReal_def, htop, ENNReal.toReal_zero]
  · have hset : {x | ennrealToPValue (M x) ≤ u} = {x | ENNReal.ofReal (1 / u) ≤ M x} := by
      ext x; exact ennrealToPValue_le_iff hu_pos hu.2
    rw [hset]; exact hville u ⟨hu_pos, hu.2⟩

/-- Independent Ville `fdr` control for `ebhRejectionSetENNReal` when `α ∈ (0, 1]`. -/
theorem fdr_ebhRejectionSetENNReal_le_of_iIndepFun {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳}
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {M : ι → 𝒳 → ℝ≥0∞} (hM_meas : ∀ i, Measurable (M i)) (hM_indep : iIndepFun M μ)
    (hM_top : ∀ i ∈ trueNulls H μ, μ {x | M i x = ⊤} = 0)
    (hM_ville : ∀ i ∈ trueNulls H μ, ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      μ.real {x | ENNReal.ofReal (1 / u) ≤ M i x} ≤ u) :
    fdr H μ (fun x ↦ ebhRejectionSetENNReal α (fun i ↦ M i x)) ≤
      (#(trueNulls H μ) : ℝ) * α / (Fintype.card ι : ℝ) := by
  by_cases hι : IsEmpty ι
  · have hI₀ : trueNulls H μ = ∅ := Finset.eq_empty_of_isEmpty _
    simp [hI₀, ebhRejectionSetENNReal_of_isEmpty, fdr_def]
  · rw [not_isEmpty_iff] at hι
    let P : ι → 𝒳 → ℝ := fun i x ↦ ennrealToPValue (M i x)
    have h_eq : (fun x ↦ ebhRejectionSetENNReal α (fun i ↦ M i x)) =
        fun x ↦ bhRejectionSet α (fun i ↦ P i x) :=
      funext fun x ↦ ebhRejectionSetENNReal_eq_bhRejectionSet hα₀ hα₁ (fun i ↦ M i x)
    rw [h_eq]
    have hP_meas : ∀ i, Measurable (P i) := fun i ↦ measurable_ennrealToPValue.comp (hM_meas i)
    have hP_indep : iIndepFun P μ :=
      hM_indep.comp (fun _ ↦ ennrealToPValue) (fun _ ↦ measurable_ennrealToPValue)
    have hP_unif : ∀ i ∈ trueNulls H μ, ∀ u ∈ Set.Icc (0 : ℝ) 1, μ.real {x | P i x ≤ u} ≤ u :=
      fun i hi _ hu ↦ measureReal_ennrealToPValue_le (hM_top i hi) (hM_ville i hi) hu
    have hle := fdr_bhRejectionSet_le_of_iIndepFun H hα₀.le hP_meas hP_indep hP_unif
    have hmax : max (Fintype.card ι : ℝ) 1 = (Fintype.card ι : ℝ) :=
      max_eq_left (by exact_mod_cast Fintype.card_pos)
    rwa [hmax, mul_comm α] at hle

end CalibrationBridge

/-! ### Wang--Ramdas arbitrary-dependence FDR control for e-BH -/

section ArbitraryDependenceFDR

private theorem card_trueNulls_mul_div_card_le {ι : Type*} [Fintype ι] {α : ℝ} (hα : 0 ≤ α)
    (I₀ : Finset ι) : (#I₀ : ℝ) * α / (Fintype.card ι : ℝ) ≤ α := by
  by_cases hι : IsEmpty ι
  · simp [Fintype.card_eq_zero, hα]
  · rw [not_isEmpty_iff] at hι; rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos), mul_comm α]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_univ I₀)) hα

variable {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝒳]

private theorem fdp_ebhRejectionSet_le_sum {α : ℝ} (hα : 0 < α) [Nonempty ι]
    (H : ι → Set (Measure 𝒳)) (μ : Measure 𝒳) {e : ι → ℝ}
    (he_nn : ∀ i ∈ trueNulls H μ, 0 ≤ e i) :
    fdp H μ (ebhRejectionSet α e) ≤ (α / (Fintype.card ι : ℝ)) * ∑ i ∈ trueNulls H μ, e i := by
  set R := ebhRejectionSet α e; set I₀ := trueNulls H μ; set K : ℝ := (Fintype.card ι : ℝ)
  have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hR : R.Nonempty
  · set m := #R; have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hR)
    have hm_eq : m = ebhCount α e := card_ebhRejectionSet α e
    have hcard_inter : #(R ∩ I₀) = ∑ i ∈ I₀, if i ∈ R then 1 else 0 := by
      rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
    rw [fdp_eq_div_card H μ hR, falseDiscoveries_def, hcard_inter, Nat.cast_sum, Finset.sum_div,
      Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    by_cases hiR : i ∈ R
    · simp only [hiR, ↓reduceIte, Nat.cast_one]
      have hthr : K / (α * (m : ℝ)) ≤ e i := by
        have hmem := (mem_ebhRejectionSet_iff α e i).mp hiR
        simpa [← hm_eq, ebhThreshold_def, K] using hmem.2
      calc
        (1 : ℝ) / (m : ℝ) = (α / K) * (K / (α * (m : ℝ))) := by
          field_simp [hα.ne', hK_pos.ne', hm_pos.ne']
        _ ≤ (α / K) * e i := mul_le_mul_of_nonneg_left hthr (by positivity)
    · simp only [hiR, ↓reduceIte, Nat.cast_zero, zero_div]
      exact mul_nonneg (by positivity) (he_nn i hi)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hR, fdp_empty]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg he_nn)

/-- Wang--Ramdas arbitrary-dependence `fdr` bound (`(#(trueNulls H μ) * α) / #ι`) under
measurability of the rejection-set map. -/
theorem fdr_ebhRejectionSet_le_of_measurable (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {E : ι → 𝒳 → ℝ}
    (hE_null : ∀ i ∈ trueNulls H μ, ProbabilityTheory.IsEVariable (E i) μ)
    (hR_meas : Measurable fun x ↦ ebhRejectionSet α (fun i ↦ E i x)) :
    fdr H μ (fun x ↦ ebhRejectionSet α (fun i ↦ E i x)) ≤
      (#(trueNulls H μ) : ℝ) * α / (Fintype.card ι : ℝ) := by
  by_cases hι : IsEmpty ι
  · have hI₀ : trueNulls H μ = ∅ := Finset.eq_empty_of_isEmpty _
    simp [hI₀, ebhRejectionSet_of_isEmpty, fdr_def]
  · rw [not_isEmpty_iff] at hι
    set I₀ := trueNulls H μ; set K : ℝ := (Fintype.card ι : ℝ)
    have hae_nn : ∀ᵐ x ∂μ, ∀ i ∈ I₀, 0 ≤ E i x :=
      (ae_ball_iff I₀.countable_toSet).mpr fun i hi ↦ (hE_null i hi).ae_nonneg
    have h_int_rhs : Integrable (fun x ↦ (α / K) * ∑ i ∈ I₀, E i x) μ :=
      (MeasureTheory.integrable_finsetSum I₀ fun i hi ↦ (hE_null i hi).integrable).const_mul _
    rw [fdr_def]
    calc
      ∫ x, fdp H μ (ebhRejectionSet α (fun i ↦ E i x)) ∂μ
        ≤ ∫ x, (α / K) * ∑ i ∈ I₀, E i x ∂μ := by
          refine integral_mono_ae (integrable_fdp_comp H μ hR_meas) h_int_rhs ?_
          filter_upwards [hae_nn] with x hx; exact fdp_ebhRejectionSet_le_sum hα H μ hx
      _ = (α / K) * ∑ i ∈ I₀, ∫ x, E i x ∂μ := by
          rw [integral_const_mul,
            MeasureTheory.integral_finsetSum I₀ fun i hi ↦ (hE_null i hi).integrable]
      _ ≤ (α / K) * ∑ _i ∈ I₀, (1 : ℝ) := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i hi ↦ (hE_null i hi).integral_le_one) (by positivity)
      _ = (#I₀ : ℝ) * α / K := by simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem fdr_ebhRejectionSet_le_alpha_of_measurable (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {E : ι → 𝒳 → ℝ}
    (hE_null : ∀ i ∈ trueNulls H μ, ProbabilityTheory.IsEVariable (E i) μ)
    (hR_meas : Measurable fun x ↦ ebhRejectionSet α (fun i ↦ E i x)) :
    fdr H μ (fun x ↦ ebhRejectionSet α (fun i ↦ E i x)) ≤ α :=
  (fdr_ebhRejectionSet_le_of_measurable H hα hE_null hR_meas).trans
    (card_trueNulls_mul_div_card_le hα.le (trueNulls H μ))

/-- Wang--Ramdas arbitrary-dependence `fdr` bound (`(#(trueNulls H μ) * α) / #ι`) for
coordinatewise measurable real inputs. -/
theorem fdr_ebhRejectionSet_le (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {E : ι → 𝒳 → ℝ}
    (hE_meas : ∀ i, Measurable (E i))
    (hE_null : ∀ i ∈ trueNulls H μ, ProbabilityTheory.IsEVariable (E i) μ) :
    fdr H μ (fun x ↦ ebhRejectionSet α (fun i ↦ E i x)) ≤
      (#(trueNulls H μ) : ℝ) * α / (Fintype.card ι : ℝ) :=
  fdr_ebhRejectionSet_le_of_measurable H hα hE_null (measurable_ebhRejectionSet α hE_meas)

theorem fdr_ebhRejectionSet_le_alpha (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {E : ι → 𝒳 → ℝ}
    (hE_meas : ∀ i, Measurable (E i))
    (hE_null : ∀ i ∈ trueNulls H μ, ProbabilityTheory.IsEVariable (E i) μ) :
    fdr H μ (fun x ↦ ebhRejectionSet α (fun i ↦ E i x)) ≤ α :=
  (fdr_ebhRejectionSet_le H hα hE_meas hE_null).trans
    (card_trueNulls_mul_div_card_le hα.le (trueNulls H μ))

/-- Wang--Ramdas arbitrary-dependence `fdr` bound (`(#(trueNulls H μ) * α) / #ι`) for extended
nonnegative measurable inputs `E : ι → 𝒳 → ℝ≥0∞` satisfying `∫⁻ x, E i x ∂μ ≤ 1` on
`trueNulls H μ`. -/
theorem fdr_ebhRejectionSetENNReal_le (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {E : ι → 𝒳 → ℝ≥0∞}
    (hE_meas : ∀ i, Measurable (E i)) (hE_null : ∀ i ∈ trueNulls H μ, ∫⁻ x, E i x ∂μ ≤ 1) :
    fdr H μ (fun x ↦ ebhRejectionSetENNReal α (fun i ↦ E i x)) ≤
      (#(trueNulls H μ) : ℝ) * α / (Fintype.card ι : ℝ) := by
  by_cases hι : IsEmpty ι
  · have hI₀ : trueNulls H μ = ∅ := Finset.eq_empty_of_isEmpty _
    simp [hI₀, ebhRejectionSetENNReal_of_isEmpty, fdr_def]
  · rw [not_isEmpty_iff] at hι
    set I₀ := trueNulls H μ; set K : ℝ := (Fintype.card ι : ℝ)
    have hK_pos : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
    let R : 𝒳 → Finset ι := fun x ↦ ebhRejectionSetENNReal α (fun i ↦ E i x)
    have h_int : Integrable (fun x ↦ fdp H μ (R x)) μ :=
      integrable_fdp_comp H μ (measurable_ebhRejectionSetENNReal α hE_meas)
    have h_pt (x : 𝒳) : ENNReal.ofReal (fdp H μ (R x)) ≤
        ENNReal.ofReal (α / K) * ∑ i ∈ I₀, E i x := by
      by_cases hRx : (R x).Nonempty
      · set m := #(R x)
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hRx)
        have hm_eq : m = ebhCountENNReal α (fun i ↦ E i x) := card_ebhRejectionSetENNReal α _
        have hcard_inter : #(R x ∩ I₀) = ∑ i ∈ I₀, if i ∈ R x then 1 else 0 := by
          rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.card_filter]
        rw [fdp_eq_div_card H μ hRx, falseDiscoveries_def, hcard_inter, Nat.cast_sum,
          Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> positivity),
          Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        by_cases hiR : i ∈ R x
        · simp only [hiR, ↓reduceIte, Nat.cast_one]
          have hthr : ENNReal.ofReal (K / (α * (m : ℝ))) ≤ E i x := by
            have hmem := (mem_ebhRejectionSetENNReal_iff α (fun j ↦ E j x) i).mp hiR
            simpa [← hm_eq, ebhThresholdENNReal_def, ebhThreshold_def, K] using hmem.2
          have halg : (1 : ℝ) / (m : ℝ) = (α / K) * (K / (α * (m : ℝ))) := by
            field_simp [hα.ne', hK_pos.ne', hm_pos.ne']
          rw [halg, ENNReal.ofReal_mul (by positivity)]
          exact mul_le_mul_of_nonneg_left hthr bot_le
        · simp [hiR]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hRx, fdp_empty, ENNReal.ofReal_zero]; exact bot_le
    have h_lint : ENNReal.ofReal (fdr H μ R) ≤ ENNReal.ofReal ((#I₀ : ℝ) * α / K) := by
      rw [fdr_def, ofReal_integral_eq_lintegral_ofReal h_int
        (ae_of_all μ fun x ↦ fdp_nonneg H μ (R x))]
      calc
        ∫⁻ x, ENNReal.ofReal (fdp H μ (R x)) ∂μ
          ≤ ∫⁻ x, ENNReal.ofReal (α / K) * ∑ i ∈ I₀, E i x ∂μ := lintegral_mono h_pt
        _ = ENNReal.ofReal (α / K) * ∑ i ∈ I₀, ∫⁻ x, E i x ∂μ := by
            rw [lintegral_const_mul _ (Finset.measurable_fun_sum I₀ fun i _ ↦ hE_meas i),
              lintegral_finsetSum I₀ fun i _ ↦ hE_meas i]
        _ ≤ ENNReal.ofReal (α / K) * ∑ _i ∈ I₀, (1 : ℝ≥0∞) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hE_null) bot_le
        _ = ENNReal.ofReal ((#I₀ : ℝ) * α / K) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_lint

theorem fdr_ebhRejectionSetENNReal_le_alpha (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳}
    [IsProbabilityMeasure μ] {α : ℝ} (hα : 0 < α) {E : ι → 𝒳 → ℝ≥0∞}
    (hE_meas : ∀ i, Measurable (E i)) (hE_null : ∀ i ∈ trueNulls H μ, ∫⁻ x, E i x ∂μ ≤ 1) :
    fdr H μ (fun x ↦ ebhRejectionSetENNReal α (fun i ↦ E i x)) ≤ α :=
  (fdr_ebhRejectionSetENNReal_le H hα hE_meas hE_null).trans
    (card_trueNulls_mul_div_card_le hα.le (trueNulls H μ))

end ArbitraryDependenceFDR

/-! ### Closed e-BH and closed arithmetic-mean FWER procedures -/

section ClosedEBHAndFWER

/-- A candidate rejection set `R : Finset ι` is closed e-BH admissible at level `α` for
`e : ι → ℝ` when `R.Nonempty → 0 < α` and every `J : Finset ι` meeting `R` satisfies
`(#(R ∩ J) : ℝ) * (#J : ℝ) ≤ α * (#R : ℝ) * ∑ j ∈ J, e j`. -/
def IsClosedEbhAdmissible {ι : Type*} (α : ℝ) (e : ι → ℝ) (R : Finset ι) : Prop := by
  classical
  exact (R.Nonempty → 0 < α) ∧
    ∀ J : Finset ι, (R ∩ J).Nonempty → (#(R ∩ J) : ℝ) * (#J : ℝ) ≤ α * (#R : ℝ) * ∑ j ∈ J, e j

theorem isClosedEbhAdmissible_def {ι : Type*} [DecidableEq ι] (α : ℝ) (e : ι → ℝ)
    (R : Finset ι) :
    IsClosedEbhAdmissible α e R =
      ((R.Nonempty → 0 < α) ∧
        ∀ J : Finset ι, (R ∩ J).Nonempty →
          (#(R ∩ J) : ℝ) * (#J : ℝ) ≤ α * (#R : ℝ) * ∑ j ∈ J, e j) := by
  unfold IsClosedEbhAdmissible
  refine congrArg (And (R.Nonempty → 0 < α)) (propext (forall_congr' fun J ↦ ?_))
  have hinter : (let := Classical.propDecidable; R ∩ J) = R ∩ J := by ext x; simp
  simpa using congrArg (fun S : Finset ι ↦
    S.Nonempty → (#S : ℝ) * (#J : ℝ) ≤ α * (#R : ℝ) * ∑ j ∈ J, e j) hinter

@[simp, grind =] theorem isClosedEbhAdmissible_iff {ι : Type*} [DecidableEq ι] (α : ℝ)
    (e : ι → ℝ) (R : Finset ι) :
    IsClosedEbhAdmissible α e R ↔ (R.Nonempty → 0 < α) ∧
      ∀ J : Finset ι, (R ∩ J).Nonempty →
        (#(R ∩ J) : ℝ) * (#J : ℝ) ≤ α * (#R : ℝ) * ∑ j ∈ J, e j := by
  rw [isClosedEbhAdmissible_def]

@[simp] theorem isClosedEbhAdmissible_empty {ι : Type*} (α : ℝ) (e : ι → ℝ) :
    IsClosedEbhAdmissible α e ∅ := by classical rw [isClosedEbhAdmissible_iff]; simp

/-- The closed e-BH rejection set (Goeman--de Heide--Solari, 2025; Xu--Fischer--Ramdas, 2025):
`∅` when `α ≤ 0`, else the union of admissible superlevel sets `{j | e i ≤ e j}`. -/
noncomputable def closedEbhRejectionSet {ι : Type*} [Fintype ι] (α : ℝ) (e : ι → ℝ) :
    Finset ι := by
  classical
  exact if α ≤ 0 then ∅ else (Finset.univ.filter fun i ↦
    IsClosedEbhAdmissible α e (Finset.univ.filter fun j ↦ e i ≤ e j)).biUnion
      fun i ↦ Finset.univ.filter fun j ↦ e i ≤ e j

theorem closedEbhRejectionSet_def {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ℝ) (e : ι → ℝ) :
    closedEbhRejectionSet α e =
      if α ≤ 0 then ∅
      else @Finset.biUnion ι ι _
        (@Finset.filter ι (fun i ↦
          IsClosedEbhAdmissible α e (Finset.univ.filter fun j ↦ e i ≤ e j))
          (Classical.decPred _) Finset.univ)
        (fun i ↦ Finset.univ.filter fun j ↦ e i ≤ e j) := by
  classical unfold closedEbhRejectionSet; convert rfl

@[simp, grind =] theorem mem_closedEbhRejectionSet_iff {ι : Type*} [Fintype ι] (α : ℝ)
    (e : ι → ℝ) (j : ι) :
    j ∈ closedEbhRejectionSet α e ↔ 0 < α ∧ ∃ i : ι,
      IsClosedEbhAdmissible α e (Finset.univ.filter fun k ↦ e i ≤ e k) ∧ e i ≤ e j := by
  classical rw [closedEbhRejectionSet_def]
  by_cases hα : α ≤ 0
  · simp [hα, not_lt.mpr hα]
  · simp [hα, not_le.mp hα]

theorem closedEbhRejectionSet_eq_empty_of_nonpos {ι : Type*} [Fintype ι] {α : ℝ}
    (hα : α ≤ 0) (e : ι → ℝ) : closedEbhRejectionSet α e = ∅ := by ext j; simp [not_lt.mpr hα]
@[simp] theorem closedEbhRejectionSet_zero_level {ι : Type*} [Fintype ι] (e : ι → ℝ) :
    closedEbhRejectionSet 0 e = ∅ := closedEbhRejectionSet_eq_empty_of_nonpos le_rfl e
theorem closedEbhRejectionSet_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (α : ℝ)
    (e : ι → ℝ) : closedEbhRejectionSet α e = ∅ := Finset.eq_empty_of_isEmpty _

/-- `closedEbhRejectionSet α e` is itself closed e-BH admissible at level `α`. -/
theorem isClosedEbhAdmissible_closedEbhRejectionSet {ι : Type*} [Fintype ι] (α : ℝ)
    (e : ι → ℝ) : IsClosedEbhAdmissible α e (closedEbhRejectionSet α e) := by
  classical
  by_cases hα : α ≤ 0
  · rw [closedEbhRejectionSet_eq_empty_of_nonpos hα]; exact isClosedEbhAdmissible_empty α e
  · push Not at hα
    let L (i : ι) : Finset ι := Finset.univ.filter fun j ↦ e i ≤ e j
    let S : Finset ι := Finset.univ.filter fun i ↦ IsClosedEbhAdmissible α e (L i)
    by_cases hS : S.Nonempty
    · obtain ⟨i₀, hi₀S, hi₀_min⟩ := Finset.exists_min_image S e hS
      have h_eq : closedEbhRejectionSet α e = L i₀ := by
        ext j; simp only [mem_closedEbhRejectionSet_iff, hα, true_and, L, Finset.mem_filter,
          Finset.mem_univ]
        exact ⟨fun ⟨i, hi, hij⟩ ↦ (hi₀_min i (Finset.mem_filter.mpr
          ⟨Finset.mem_univ i, hi⟩)).trans hij,
          fun hij ↦ ⟨i₀, (Finset.mem_filter.mp hi₀S).2, hij⟩⟩
      rw [h_eq]; exact (Finset.mem_filter.mp hi₀S).2
    · have hem : closedEbhRejectionSet α e = ∅ := by
        ext j; simp only [mem_closedEbhRejectionSet_iff, Finset.notMem_empty, iff_false, not_and,
          not_exists]
        intro _ i hadm _; exact hS ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hadm⟩⟩
      rw [hem]; exact isClosedEbhAdmissible_empty α e

/-- For nonnegative `e`, `closedEbhRejectionSet α e` contains `ebhRejectionSet α e`. -/
theorem ebhRejectionSet_subset_closedEbhRejectionSet {ι : Type*} [Fintype ι] (α : ℝ)
    {e : ι → ℝ} (he : ∀ i, 0 ≤ e i) : ebhRejectionSet α e ⊆ closedEbhRejectionSet α e := by
  classical
  set R := ebhRejectionSet α e
  by_cases hR : R.Nonempty
  · obtain ⟨j₀, hj₀⟩ := hR
    have hpos : 0 < ebhCount α e := ((mem_ebhRejectionSet_iff α e j₀).mp hj₀).1
    have hα : 0 < α := pos_alpha_of_descStepUpCount_pos hpos
    set k := #R; have hk_eq : k = ebhCount α e := card_ebhRejectionSet α e
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.Nonempty.card_pos ⟨j₀, hj₀⟩)
    obtain ⟨i₀, hi₀R, hi₀_min⟩ := Finset.exists_min_image R e ⟨j₀, hj₀⟩
    have hR_eq : R = Finset.univ.filter fun j ↦ e i₀ ≤ e j := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hj ↦ hi₀_min j hj, fun hle ↦ (mem_ebhRejectionSet_iff α e j).mpr
        ⟨hpos, (((mem_ebhRejectionSet_iff α e i₀).mp hi₀R).2).trans hle⟩⟩
    have hadm : IsClosedEbhAdmissible α e R := by
      rw [isClosedEbhAdmissible_iff]; refine ⟨fun _ ↦ hα, fun J hJ ↦ ?_⟩
      have hsum_sub : ∑ j ∈ R ∩ J, e j ≤ ∑ j ∈ J, e j :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun j _ _ ↦ he j
      have hsum_lb : (#(R ∩ J) : ℝ) * ((Fintype.card ι : ℝ) / (α * (k : ℝ))) ≤
          ∑ j ∈ R ∩ J, e j := by
        calc
          (#(R ∩ J) : ℝ) * ((Fintype.card ι : ℝ) / (α * (k : ℝ)))
            = ∑ _j ∈ R ∩ J, (Fintype.card ι : ℝ) / (α * (k : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ R ∩ J, e j := Finset.sum_le_sum fun j hj ↦ by
              have hmem := (mem_ebhRejectionSet_iff α e j).mp (Finset.mem_inter.mp hj).1
              simpa [← hk_eq, ebhThreshold_def] using hmem.2
      calc
        (#(R ∩ J) : ℝ) * (#J : ℝ) ≤ (#(R ∩ J) : ℝ) * (Fintype.card ι : ℝ) :=
          mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_univ J)) (Nat.cast_nonneg _)
        _ = α * (k : ℝ) * ((#(R ∩ J) : ℝ) * ((Fintype.card ι : ℝ) / (α * (k : ℝ)))) := by
            field_simp [hα.ne', hk_pos.ne']
        _ ≤ α * (k : ℝ) * ∑ j ∈ R ∩ J, e j := mul_le_mul_of_nonneg_left hsum_lb (by positivity)
        _ ≤ α * (#R : ℝ) * ∑ j ∈ J, e j := mul_le_mul_of_nonneg_left hsum_sub (by positivity)
    intro j hj; rw [mem_closedEbhRejectionSet_iff]; exact ⟨hα, i₀, hR_eq ▸ hadm, hi₀_min j hj⟩
  · rw [Finset.not_nonempty_iff_eq_empty.mp hR]; exact Finset.empty_subset _

/-- Strict dominance witness on `Fin 2`: `fun i ↦ if i = 0 then 3 / α else 1 / (2 * α)`. -/
theorem exists_ebhRejectionSet_ssubset_closedEbhRejectionSet {α : ℝ} (hα : 0 < α) :
    ∃ e : Fin 2 → ℝ, (∀ i, 0 ≤ e i) ∧ ebhRejectionSet α e ⊂ closedEbhRejectionSet α e := by
  let e : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / α else 1 / (2 * α)
  have he_nn : ∀ i, 0 ≤ e i := fun i ↦ by
    fin_cases i <;> [change 0 ≤ 3 / α; change 0 ≤ 1 / (2 * α)] <;> positivity
  refine ⟨e, he_nn, ?_⟩
  have he0 : e 0 = 3 / α := rfl; have he1 : e 1 = 1 / (2 * α) := rfl
  have h1_lt : e 1 < 1 / α := by rw [he1, div_lt_div_iff₀ (by positivity) hα]; linarith
  have hebh : ebhRejectionSet α e = {0} := by
    ext i; rw [mem_ebhRejectionSet_fin_two_iff hα, Finset.mem_singleton]; fin_cases i
    · have h0 : 2 / α ≤ e 0 := by rw [he0]; exact div_le_div_of_nonneg_right (by norm_num) hα.le
      simp [h0]
    · constructor
      · rintro (h | ⟨_, h⟩)
        · exact absurd ((div_le_div_of_nonneg_right (by norm_num) hα.le).trans h) (not_le.mpr h1_lt)
        · exact absurd h (not_le.mpr h1_lt)
      · intro h; exact absurd h (by decide)
  have hL1 : (Finset.univ.filter fun k : Fin 2 ↦ e 1 ≤ e k) = Finset.univ := by
    ext k; fin_cases k
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; change e 1 ≤ e 0
      rw [he0, he1, div_le_div_iff₀ (by positivity) hα]; linarith
    · simp
  have hadm : IsClosedEbhAdmissible α e Finset.univ := by
    rw [isClosedEbhAdmissible_iff]; refine ⟨fun _ ↦ hα, fun J hJ ↦ ?_⟩
    rw [Finset.univ_inter] at hJ ⊢
    have hJ_cases : J = {0} ∨ J = {1} ∨ J = Finset.univ := by
      by_cases h0 : (0 : Fin 2) ∈ J <;> by_cases h1 : (1 : Fin 2) ∈ J
      · right; right; ext x; fin_cases x <;> simp [h0, h1]
      · left; ext x; fin_cases x <;> simp [h0, h1]
      · right; left; ext x; fin_cases x <;> simp [h0, h1]
      · exfalso; obtain ⟨x, hx⟩ := hJ; fin_cases x <;> contradiction
    have hcard : (#(Finset.univ : Finset (Fin 2)) : ℝ) = 2 := by simp
    rcases hJ_cases with rfl | rfl | rfl
    · simp only [Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_singleton, he0]
      have hmul : α * 2 * (3 / α) = 6 := by field_simp [hα.ne']; ring
      rw [hcard, hmul]; norm_num
    · simp only [Finset.card_singleton, Nat.cast_one, mul_one, Finset.sum_singleton, he1]
      have hmul : α * 2 * (1 / (2 * α)) = 1 := by field_simp [hα.ne']
      rw [hcard, hmul]
    · simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, Fin.sum_univ_two, he0, he1]
      have hmul : α * 2 * (3 / α + 1 / (2 * α)) = 7 := by field_simp [hα.ne']; ring
      linarith
  have hclosed : closedEbhRejectionSet α e = Finset.univ := by
    ext j; simp only [mem_closedEbhRejectionSet_iff, Finset.mem_univ, iff_true]
    refine ⟨hα, 1, hL1.symm ▸ hadm, ?_⟩
    have hj : j ∈ (Finset.univ : Finset (Fin 2)) := Finset.mem_univ j
    rw [← hL1, Finset.mem_filter] at hj; exact hj.2
  rw [hebh, hclosed, Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.subset_univ _, fun h ↦ ?_⟩
  have h1 : (1 : Fin 2) ∈ ({0} : Finset (Fin 2)) := h.symm ▸ Finset.mem_univ 1; simp at h1

theorem measurable_closedEbhRejectionSet {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]
    (α : ℝ) {E : ι → 𝒳 → ℝ} (hE : ∀ i, Measurable (E i)) :
    Measurable fun x ↦ closedEbhRejectionSet α (fun i ↦ E i x) := by
  classical
  by_cases hα : α ≤ 0
  · have h0 : (fun x ↦ closedEbhRejectionSet α (fun i ↦ E i x)) = fun _ ↦ ∅ :=
      funext fun _ ↦ closedEbhRejectionSet_eq_empty_of_nonpos hα _
    rw [h0]; exact measurable_const
  · push Not at hα; rw [measurable_finset_iff]; intro j; refine measurableSet_setOfPred.mp ?_
    have h_eq : {x | j ∈ closedEbhRejectionSet α (fun i ↦ E i x)} =
        ⋃ i : ι, ⋃ L : Finset ι,
          ({x | (Finset.univ.filter fun k ↦ E i x ≤ E k x) = L} ∩
            {x | IsClosedEbhAdmissible α (fun k ↦ E k x) L} ∩ {x | E i x ≤ E j x}) := by
      ext x; simp only [mem_closedEbhRejectionSet_iff, Set.mem_iUnion, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      constructor
      · intro hx; exact ⟨hx.2.choose, _, ⟨rfl, hx.2.choose_spec.1⟩, hx.2.choose_spec.2⟩
      · rintro ⟨i, L, ⟨hL, hadm⟩, hij⟩; exact ⟨hα, i, hL ▸ hadm, hij⟩
    rw [h_eq]; refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun L ↦ ?_
    have h_sup : MeasurableSet {x | (Finset.univ.filter fun k ↦ E i x ≤ E k x) = L} := by
      have h_iff : {x | (Finset.univ.filter fun k ↦ E i x ≤ E k x) = L} =
          ⋂ k : ι, if k ∈ L then {x | E i x ≤ E k x} else {x | E k x < E i x} := by
        ext x; simp only [Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
          Set.mem_iInter, Set.mem_ofPred_eq]
        refine forall_congr' fun k ↦ ?_; by_cases hk : k ∈ L <;> simp [hk, not_le]
      rw [h_iff]; refine MeasurableSet.iInter fun k ↦ ?_; split_ifs
      · exact measurableSet_le (hE i) (hE k)
      · exact measurableSet_lt (hE k) (hE i)
    have h_adm : MeasurableSet {x | IsClosedEbhAdmissible α (fun k ↦ E k x) L} := by
      have h_iff : {x | IsClosedEbhAdmissible α (fun k ↦ E k x) L} =
          ⋂ J : Finset ι, if (L ∩ J).Nonempty then
            {x | (#(L ∩ J) : ℝ) * (#J : ℝ) ≤ α * (#L : ℝ) * ∑ k ∈ J, E k x} else Set.univ := by
        ext x; simp only [isClosedEbhAdmissible_iff, hα, imp_true_iff, true_and, Set.mem_iInter,
          Set.mem_ofPred_eq]
        refine forall_congr' fun J ↦ ?_; by_cases hLJ : (L ∩ J).Nonempty <;> simp [hLJ]
      rw [h_iff]; refine MeasurableSet.iInter fun J ↦ ?_; split_ifs
      · exact measurableSet_le measurable_const
          (measurable_const.mul (Finset.measurable_fun_sum J fun k _ ↦ hE k))
      · exact MeasurableSet.univ
    exact (h_sup.inter h_adm).inter (measurableSet_le (hE i) (hE j))

/-- Arbitrary-dependence `fdr` control for any measurable rule `Shat` that is `μ`-a.e. closed
e-BH admissible at level `α > 0`. -/
theorem fdr_le_of_ae_isClosedEbhAdmissible {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) {E : ι → 𝒳 → ℝ}
    (hE_null : ∀ i ∈ trueNulls H μ, ProbabilityTheory.IsEVariable (E i) μ)
    {Shat : 𝒳 → Finset ι} (hS_meas : Measurable Shat)
    (hS_adm : ∀ᵐ x ∂μ, IsClosedEbhAdmissible α (fun i ↦ E i x) (Shat x)) : fdr H μ Shat ≤ α := by
  set I₀ := trueNulls H μ
  by_cases hI₀ : I₀.Nonempty
  · have hI₀_pos : (0 : ℝ) < #I₀ := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hI₀)
    have hae_nn : ∀ᵐ x ∂μ, ∀ i ∈ I₀, 0 ≤ E i x :=
      (ae_ball_iff I₀.countable_toSet).mpr fun i hi ↦ (hE_null i hi).ae_nonneg
    have h_int_rhs : Integrable (fun x ↦ (α / (#I₀ : ℝ)) * ∑ i ∈ I₀, E i x) μ :=
      (MeasureTheory.integrable_finsetSum I₀ fun i hi ↦ (hE_null i hi).integrable).const_mul _
    rw [fdr_def]
    calc
      ∫ x, fdp H μ (Shat x) ∂μ
        ≤ ∫ x, (α / (#I₀ : ℝ)) * ∑ i ∈ I₀, E i x ∂μ := by
          refine integral_mono_ae (integrable_fdp_comp H μ hS_meas) h_int_rhs ?_
          filter_upwards [hS_adm, hae_nn] with x hadm hx_nn
          by_cases h_inter : (Shat x ∩ I₀).Nonempty
          · have hS_ne : (Shat x).Nonempty := h_inter.mono Finset.inter_subset_left
            have hS_pos : (0 : ℝ) < #(Shat x) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hS_ne)
            have hbound := ((isClosedEbhAdmissible_iff α (fun i ↦ E i x) (Shat x)).mp hadm).2
              I₀ h_inter
            rw [fdp_eq_div_card H μ hS_ne, falseDiscoveries_def, div_le_iff₀ hS_pos]
            calc
              (#(Shat x ∩ I₀) : ℝ)
                = ((#(Shat x ∩ I₀) : ℝ) * (#I₀ : ℝ)) / (#I₀ : ℝ) := by field_simp [hI₀_pos.ne']
              _ ≤ (α * (#(Shat x) : ℝ) * ∑ i ∈ I₀, E i x) / (#I₀ : ℝ) :=
                  div_le_div_of_nonneg_right hbound hI₀_pos.le
              _ = (α / (#I₀ : ℝ)) * (∑ i ∈ I₀, E i x) * (#(Shat x) : ℝ) := by ring
          · have hem : Shat x ∩ trueNulls H μ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h_inter
            rw [fdp_def, falseDiscoveries_def, hem]; simp only [Finset.card_empty, Nat.cast_zero,
              zero_div]
            exact mul_nonneg (div_nonneg hα.le hI₀_pos.le) (Finset.sum_nonneg hx_nn)
      _ = (α / (#I₀ : ℝ)) * ∑ i ∈ I₀, ∫ x, E i x ∂μ := by
          rw [integral_const_mul,
            MeasureTheory.integral_finsetSum I₀ fun i hi ↦ (hE_null i hi).integrable]
      _ ≤ (α / (#I₀ : ℝ)) * ∑ _i ∈ I₀, (1 : ℝ) := mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun i hi ↦ (hE_null i hi).integral_le_one) (by positivity)
      _ = α := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]; exact div_mul_cancel₀ α hI₀_pos.ne'
  · have hem : trueNulls H μ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI₀
    have h0 : fdr H μ Shat = 0 := by simp [fdr_def, fdp_def, falseDiscoveries_def, hem]
    rw [h0]; exact hα.le

theorem fdr_closedEbhRejectionSet_le {ι 𝒳 : Type*} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace 𝒳] (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) {E : ι → 𝒳 → ℝ} (hE_meas : ∀ i, Measurable (E i))
    (hE_null : ∀ i ∈ trueNulls H μ, ProbabilityTheory.IsEVariable (E i) μ) :
    fdr H μ (fun x ↦ closedEbhRejectionSet α (fun i ↦ E i x)) ≤ α :=
  fdr_le_of_ae_isClosedEbhAdmissible H hα hE_null (measurable_closedEbhRejectionSet α hE_meas)
    (ae_of_all μ fun x ↦ isClosedEbhAdmissible_closedEbhRejectionSet α (fun i ↦ E i x))

/-- The closed arithmetic-mean FWER rejection set: `∅` when `α ≤ 0`, else the set of
`i : ι` such that every `J : Finset ι` containing `i` satisfies `(#J : ℝ) ≤ α * ∑ j ∈ J, e j`. -/
noncomputable def closedMeanFwerSet {ι : Type*} [Fintype ι] (α : ℝ) (e : ι → ℝ) : Finset ι := by
  classical
  exact if α ≤ 0 then ∅
    else Finset.univ.filter fun i ↦ ∀ J : Finset ι, i ∈ J → (#J : ℝ) ≤ α * ∑ j ∈ J, e j

theorem closedMeanFwerSet_def {ι : Type*} [Fintype ι] (α : ℝ) (e : ι → ℝ) :
    closedMeanFwerSet α e = if α ≤ 0 then ∅
      else @Finset.filter ι (fun i ↦ ∀ J : Finset ι, i ∈ J → (#J : ℝ) ≤ α * ∑ j ∈ J, e j)
        (Classical.decPred _) Finset.univ := by
  classical unfold closedMeanFwerSet; convert rfl

@[simp, grind =] theorem mem_closedMeanFwerSet_iff {ι : Type*} [Fintype ι] (α : ℝ) (e : ι → ℝ)
    (i : ι) :
    i ∈ closedMeanFwerSet α e ↔ 0 < α ∧ ∀ J : Finset ι, i ∈ J → (#J : ℝ) ≤ α * ∑ j ∈ J, e j := by
  classical rw [closedMeanFwerSet_def]
  by_cases hα : α ≤ 0
  · simp [hα, not_lt.mpr hα]
  · simp [hα, not_le.mp hα]

theorem closedMeanFwerSet_eq_empty_of_nonpos {ι : Type*} [Fintype ι] {α : ℝ}
    (hα : α ≤ 0) (e : ι → ℝ) : closedMeanFwerSet α e = ∅ := by ext i; simp [not_lt.mpr hα]
@[simp] theorem closedMeanFwerSet_zero_level {ι : Type*} [Fintype ι] (e : ι → ℝ) :
    closedMeanFwerSet 0 e = ∅ := closedMeanFwerSet_eq_empty_of_nonpos le_rfl e
theorem closedMeanFwerSet_of_isEmpty {ι : Type*} [Fintype ι] [IsEmpty ι] (α : ℝ) (e : ι → ℝ) :
    closedMeanFwerSet α e = ∅ := Finset.eq_empty_of_isEmpty _
theorem measurable_closedMeanFwerSet {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]
    (α : ℝ) {E : ι → 𝒳 → ℝ} (hE : ∀ i, Measurable (E i)) :
    Measurable fun x ↦ closedMeanFwerSet α (fun i ↦ E i x) := by
  classical
  by_cases hα : α ≤ 0
  · have h0 : (fun x ↦ closedMeanFwerSet α (fun i ↦ E i x)) = fun _ ↦ ∅ :=
      funext fun _ ↦ closedMeanFwerSet_eq_empty_of_nonpos hα _
    rw [h0]; exact measurable_const
  · push Not at hα; rw [measurable_finset_iff]; intro i; refine measurableSet_setOfPred.mp ?_
    have h_eq : {x | i ∈ closedMeanFwerSet α (fun j ↦ E j x)} =
        ⋂ J : Finset ι, if i ∈ J then {x | (#J : ℝ) ≤ α * ∑ j ∈ J, E j x} else Set.univ := by
      ext x; simp only [mem_closedMeanFwerSet_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun ⟨_, hJ⟩ J ↦ by by_cases hiJ : i ∈ J <;> simp [hiJ, hJ],
        fun hJ ↦ ⟨hα, fun J hiJ ↦ by simpa [hiJ] using hJ J⟩⟩
    rw [h_eq]; refine MeasurableSet.iInter fun J ↦ ?_; split_ifs
    · exact measurableSet_le measurable_const
        (measurable_const.mul (Finset.measurable_fun_sum J fun j _ ↦ hE j))
    · exact MeasurableSet.univ

/-- Arbitrary-dependence `fwer` control for `closedMeanFwerSet` at level `α > 0`. -/
theorem fwer_closedMeanFwerSet_le {ι 𝒳 : Type*} [Fintype ι] [MeasurableSpace 𝒳]
    (H : ι → Set (Measure 𝒳)) {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {α : ℝ} (hα : 0 < α) {E : ι → 𝒳 → ℝ}
    (hE_null : ∀ i ∈ trueNulls H μ, ProbabilityTheory.IsEVariable (E i) μ) :
    fwer H μ (fun x ↦ closedMeanFwerSet α (fun i ↦ E i x)) ≤ α := by
  classical
  set I₀ := trueNulls H μ
  by_cases hI₀ : I₀.Nonempty
  · have hI₀_pos : (0 : ℝ) < #I₀ := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hI₀)
    have hE_avg : ProbabilityTheory.IsEVariable
        (fun x ↦ ∑ j ∈ I₀, (#I₀ : ℝ)⁻¹ * E j x) μ := by
      refine ProbabilityTheory.IsEVariable.sum_mul (fun _ _ ↦ by positivity) ?_ hE_null
      simp only [Finset.sum_const, nsmul_eq_mul]; exact (mul_inv_cancel₀ hI₀_pos.ne').le
    have hsub : {x | (closedMeanFwerSet α (fun i ↦ E i x) ∩ I₀).Nonempty} ⊆
        {x | 1 / α ≤ ∑ j ∈ I₀, (#I₀ : ℝ)⁻¹ * E j x} := by
      rintro x ⟨i, hi⟩; rw [Finset.mem_inter] at hi
      have hbound := ((mem_closedMeanFwerSet_iff α (fun j ↦ E j x) i).mp hi.1).2 I₀ hi.2
      rw [Set.mem_ofPred_eq, ← Finset.mul_sum, div_le_iff₀ hα]
      calc
        (1 : ℝ) = (#I₀ : ℝ)⁻¹ * (#I₀ : ℝ) := (inv_mul_cancel₀ hI₀_pos.ne').symm
        _ ≤ (#I₀ : ℝ)⁻¹ * (α * ∑ j ∈ I₀, E j x) := mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = (#I₀ : ℝ)⁻¹ * (∑ j ∈ I₀, E j x) * α := by ring
    rw [fwer_def]; exact (measureReal_mono hsub).trans (hE_avg.measureReal_one_div_le hα)
  · have hem : trueNulls H μ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hI₀
    rw [fwer_def]; simp [hem, hα.le]

theorem one_div_le_avg_fin_two_of_ebhRejectionSet_nonempty {α : ℝ} (hα : 0 < α)
    {e : Fin 2 → ℝ} (he : ∀ i, 0 ≤ e i) (hne : (ebhRejectionSet α e).Nonempty) :
    1 / α ≤ (e 0 + e 1) / 2 := by
  have h0 := he 0; have h1 := he 1
  have hsum : 2 / α ≤ e 0 + e 1 := by
    rcases (ebhRejectionSet_fin_two_nonempty_iff hα e).mp hne with he0 | he1 | ⟨he0, he1⟩
    · linarith
    · linarith
    · rw [show (2 : ℝ) / α = 1 / α + 1 / α by ring]; linarith
  calc
    1 / α = (2 / α) / 2 := by ring
    _ ≤ (e 0 + e 1) / 2 := div_le_div_of_nonneg_right hsum (by norm_num)

theorem closedMeanFwerSet_fin_two_nonempty_of_ebhRejectionSet_nonempty {α : ℝ} (hα : 0 < α)
    {e : Fin 2 → ℝ} (he : ∀ i, 0 ≤ e i) (hne : (ebhRejectionSet α e).Nonempty) :
    (closedMeanFwerSet α e).Nonempty := by
  have single_mem {i : Fin 2} (hi : 2 / α ≤ e i) : i ∈ closedMeanFwerSet α e := by
    refine (mem_closedMeanFwerSet_iff α e i).mpr ⟨hα, fun J hJ ↦ ?_⟩
    have hcard : (#J : ℝ) ≤ 2 := by simpa using (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ J)
    calc
      (#J : ℝ) ≤ 2 := hcard
      _ = α * (2 / α) := by field_simp [hα.ne']
      _ ≤ α * e i := mul_le_mul_of_nonneg_left hi hα.le
      _ ≤ α * ∑ j ∈ J, e j :=
          mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ he j) hJ) hα.le
  rcases (ebhRejectionSet_fin_two_nonempty_iff hα e).mp hne with he0 | he1 | ⟨he0, he1⟩
  · exact ⟨0, single_mem he0⟩
  · exact ⟨1, single_mem he1⟩
  · refine ⟨0, (mem_closedMeanFwerSet_iff α e 0).mpr ⟨hα, fun J _ ↦ ?_⟩⟩
    have hsum : (#J : ℝ) * (1 / α) ≤ ∑ j ∈ J, e j :=
      (by simp [Finset.sum_const, nsmul_eq_mul] :
        (#J : ℝ) * (1 / α) = ∑ _j ∈ J, (1 / α)).trans_le
        (Finset.sum_le_sum fun j _ ↦ by fin_cases j <;> assumption)
    calc
      (#J : ℝ) = α * ((#J : ℝ) * (1 / α)) := by field_simp [hα.ne']
      _ ≤ α * ∑ j ∈ J, e j := mul_le_mul_of_nonneg_left hsum hα.le

end ClosedEBHAndFWER

end Statistics
