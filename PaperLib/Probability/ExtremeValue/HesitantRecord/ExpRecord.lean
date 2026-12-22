module

public import PaperLib.Probability.ExtremeValue.RecordPointProcess.RenyiRecords
public import Mathlib.Probability.Distributions.Exponential

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import PaperLib.Probability.ExtremeValue.OrderStatisticSpacing.Renyi
import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf
import TauCeti.Probability.Independence.InfinitePi

/-!
# Exponential Record-Value Theory and Continuous-CDF Hazard Transform

This module develops the classical discrete record-value theory for i.i.d. standard exponential
sequences `X : ℕ → Ω → ℝ` (`expMeasure 1`), the continuous-CDF hazard probability integral
transform, and a strict lower-record contrast witness:

1. **Hazard probability integral transform**:
   `PaperLib.ProbabilityTheory.hasLaw_neg_log_one_sub_cdf_expMeasure` transforms any random variable
   `X` with
   continuous CDF `F` into a unit-rate exponential variable `-Real.log (1 - F (X ω))`.
2. **Unboundedness and infinitude of strict upper records**:
   applying the second Borel–Cantelli lemma to `{ω | (M : ℝ) ≤ X n ω}` yields almost-sure
   unboundedness above, infinitely many strict upper records, and almost-sure strict monotonicity
   of `nthRecordTime` and `nthRecordValue`.
3. **Memoryless record-increment Markov theorem**:
   defining `nthRecordIncrement Y k := nthRecordValue Y (k + 1) - nthRecordValue Y k`, induction
   on `k` via partitioning on `nthRecordTime` and the inter-record waiting time `d` shows that
   `nthRecordValue · 0` and `nthRecordIncrement · k` are mutually independent `expMeasure 1`
   random variables; consequently `nthRecordValue · k` has law `gammaMeasure (k + 1) 1` and exact
   Erlang upper tail `Real.exp (-r) * ∑ s ∈ Finset.range (k + 1), r ^ s / (s.factorial : ℝ)` for
   `0 ≤ r`.
4. **Strict lower records and contrast witness**:
   defining `IsStrictLowerRecord`, `nthLowerRecordTime`, and `nthLowerRecordValue`, an i.i.d.
   `expMeasure 1` sequence visits arbitrarily small positive levels infinitely often and therefore
   has infinitely many strict lower records and strictly decreasing lower record values almost
   surely, yielding `P.real {ω | r < nthLowerRecordValue (fun j ↦ X j ω) k} < ...` for `1 ≤ k`
   and `0 < r`.

## Main declarations

- `PaperLib.ProbabilityTheory.hasLaw_neg_log_one_sub_cdf_expMeasure`: continuous-CDF hazard
  transform to
  `expMeasure 1`.
- `PaperLib.ProbabilityTheory.measurable_nthRecordTime`,
  `PaperLib.ProbabilityTheory.measurable_nthRecordValue`,
  `PaperLib.ProbabilityTheory.nthRecordIncrement`,
  `PaperLib.ProbabilityTheory.measurable_nthRecordIncrement`:
  measurability and increment primitives for strict upper records.
- `PaperLib.ProbabilityTheory.ae_not_bddAbove_expMeasure`,
  `PaperLib.ProbabilityTheory.ae_infinite_isStrictRecord_expMeasure`,
  `PaperLib.ProbabilityTheory.ae_strictMono_nthRecordTime_expMeasure`,
  `PaperLib.ProbabilityTheory.ae_strictMono_nthRecordValue_expMeasure`,
  `PaperLib.ProbabilityTheory.ae_tendsto_nthRecordValue_atTop_expMeasure`: almost-sure unboundedness
  and
  record infinitude for i.i.d. `expMeasure 1` sequences.
- `PaperLib.ProbabilityTheory.hasLaw_prefixRecordIncrements_expMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_nthRecordIncrement_expMeasure`,
  `PaperLib.ProbabilityTheory.iIndepFun_nthRecordIncrements_expMeasure`,
  `PaperLib.ProbabilityTheory.hasLaw_nthRecordValue_expMeasure`,
  `PaperLib.ProbabilityTheory.probReal_gt_nthRecordValue_expMeasure`: memoryless record-increment
  Markov theorem and Erlang upper-tail identity.
- `PaperLib.ProbabilityTheory.IsStrictLowerRecord`, `PaperLib.ProbabilityTheory.nthLowerRecordTime`,
  `PaperLib.ProbabilityTheory.nthLowerRecordValue`: strict lower-record primitives and API.
- `PaperLib.ProbabilityTheory.ae_infinite_isStrictLowerRecord_expMeasure`,
  `PaperLib.ProbabilityTheory.ae_strictMono_nthLowerRecordTime_expMeasure`,
  `PaperLib.ProbabilityTheory.ae_strictAnti_nthLowerRecordValue_expMeasure`,
  `PaperLib.ProbabilityTheory.ae_nthLowerRecordValue_lt_eval_zero_expMeasure`,
  `PaperLib.ProbabilityTheory.probReal_gt_nthLowerRecordValue_lt_expMeasure`,
  `PaperLib.ProbabilityTheory.probReal_gt_nthLowerRecordValue_lt_nthRecordValue_expMeasure`: strict
  lower-record contrast witnesses showing the upper-record Erlang tail formula strictly
  overestimates lower-record tails.

## References

* Rohan Rele, Zelda Zabinsky, Giulia Pedrielli, Aleksandr Aravkin, *A Stochastic Record-Value
  Approach to Global Simulation Optimization*, arXiv:2407.13576 (2024) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Continuous-CDF Hazard Transform -/

section HazardTransform

/-- **Continuous-CDF hazard transform**: if `X : Ω → ℝ` is `P`-a.e. measurable on a probability
space `(Ω, P)` and its law `P.map X` has continuous CDF, then `-Real.log (1 - cdf (P.map X) (X ω))`
has the unit-rate exponential law `expMeasure 1`. -/
theorem hasLaw_neg_log_one_sub_cdf_expMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hcont : Continuous (cdf (P.map X))) :
    HasLaw (fun ω ↦ -Real.log (1 - cdf (P.map X) (X ω))) (expMeasure 1) P := by
  let μ : Measure ℝ := P.map X
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  let f : ℝ → ℝ := fun x ↦ -Real.log (1 - cdf μ x)
  have hf_meas : Measurable f :=
    (Real.measurable_log.comp (measurable_const.sub (monotone_cdf μ).measurable)).neg
  have hf_law : HasLaw f (expMeasure 1) μ :=
    ⟨hf_meas.aemeasurable, map_neg_log_one_sub_cdf_eq_expMeasure hcont⟩
  exact hf_law.fun_comp (hasLaw_map hX)

end HazardTransform

/-! ### 2. Record Primitives, Measurability, and Unboundedness -/

section RecordMeasurability

private lemma nth_eq_iff_of_ne_zero {q : ℕ → Prop} [DecidablePred q] {k m : ℕ} (hm : m ≠ 0) :
    Nat.nth q k = m ↔ q m ∧ Nat.count q m = k := by
  constructor
  · intro h
    have hne : Nat.nth q k ≠ 0 := h ▸ hm
    have hqm : q m := h ▸ Nat.nth_mem_of_ne_zero hne
    have hlt : ∀ hf : (Set.ofPred q).Finite, k < #hf.toFinset :=
      Nat.lt_card_toFinset_of_nth_ne_zero hne
    have hcnt : Nat.count q m = k := h ▸ Nat.count_nth hlt
    exact ⟨hqm, hcnt⟩
  · rintro ⟨hqm, rfl⟩
    exact Nat.nth_count hqm

private lemma measurable_natCount_of_measurableSet {p : (ℕ → ℝ) → ℕ → Prop}
    [∀ y j, Decidable (p y j)] (hp : ∀ j : ℕ, MeasurableSet {y : ℕ → ℝ | p y j}) (r : ℕ) :
    Measurable (fun y : ℕ → ℝ ↦ Nat.count (p y) r) := by
  have hsum : (fun y : ℕ → ℝ ↦ Nat.count (p y) r) =
      fun y ↦ ∑ j ∈ Finset.range r, if p y j then 1 else 0 := by
    funext y
    rw [Nat.count_eq_card_filter_range, Finset.card_filter]
  rw [hsum]
  exact Finset.measurable_sum _ fun j _ ↦
    Measurable.ite (hp j) measurable_const measurable_const

private lemma measurable_nth_of_measurableSet {p : (ℕ → ℝ) → ℕ → Prop}
    (hp : ∀ j : ℕ, MeasurableSet {y : ℕ → ℝ | p y j}) (k : ℕ) :
    Measurable (fun y : ℕ → ℝ ↦ Nat.nth (p y) k) := by
  classical
  refine measurable_to_countable' fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm
    have hpre : (fun y : ℕ → ℝ ↦ Nat.nth (p y) k) ⁻¹' {0} =
        (⋃ r : ℕ, ⋃ (_ : 0 < r), {y : ℕ → ℝ | Nat.nth (p y) k = r})ᶜ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, not_exists, Nat.pos_iff_ne_zero]
      exact ⟨fun h0 r hr heq ↦ hr (h0 ▸ heq.symm),
        fun h ↦ by_contra fun hne ↦ h (Nat.nth (p y) k) hne rfl⟩
    rw [hpre]
    refine MeasurableSet.compl (MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun hr ↦ ?_)
    have heq : {y : ℕ → ℝ | Nat.nth (p y) k = r} =
        {y : ℕ → ℝ | p y r} ∩ {y : ℕ → ℝ | Nat.count (p y) r = k} := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact nth_eq_iff_of_ne_zero hr.ne'
    rw [heq]
    exact (hp r).inter (measurable_natCount_of_measurableSet hp r (measurableSet_singleton k))
  · have heq : (fun y : ℕ → ℝ ↦ Nat.nth (p y) k) ⁻¹' {m} =
        {y : ℕ → ℝ | p y m} ∩ {y : ℕ → ℝ | Nat.count (p y) m = k} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_inter_iff]
      exact nth_eq_iff_of_ne_zero hm
    rw [heq]
    exact (hp m).inter (measurable_natCount_of_measurableSet hp m (measurableSet_singleton k))

private lemma measurable_apply_nth_of_measurableSet {p : (ℕ → ℝ) → ℕ → Prop}
    (hp : ∀ j : ℕ, MeasurableSet {y : ℕ → ℝ | p y j}) (k : ℕ) :
    Measurable (fun y : ℕ → ℝ ↦ y (Nat.nth (p y) k)) := by
  intro S hS
  have hpre : (fun y : ℕ → ℝ ↦ y (Nat.nth (p y) k)) ⁻¹' S =
      ⋃ m : ℕ, {y : ℕ → ℝ | Nat.nth (p y) k = m} ∩ {y : ℕ → ℝ | y m ∈ S} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun hy ↦ ⟨Nat.nth (p y) k, rfl, hy⟩, fun ⟨m, hm, hy⟩ ↦ hm ▸ hy⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun m ↦ ?_
  exact ((measurable_nth_of_measurableSet hp k) (measurableSet_singleton m)).inter
    ((measurable_pi_apply m) hS)

private lemma measurableSet_isStrictRecord (j : ℕ) :
    MeasurableSet {y : ℕ → ℝ | IsStrictRecord y j} := by
  have heq : {y : ℕ → ℝ | IsStrictRecord y j} =
      ⋂ m : Fin j, {y : ℕ → ℝ | y m.val < y j} := by
    ext y
    simp [isStrictRecord_iff, Fin.forall_iff]
  rw [heq]
  exact MeasurableSet.iInter fun m ↦
    measurableSet_lt (measurable_pi_apply m.val) (measurable_pi_apply j)

/-- `nthRecordTime · k` is measurable as a function on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_nthRecordTime (k : ℕ) :
    Measurable (fun Y : ℕ → ℝ ↦ nthRecordTime Y k) := by
  have heq : (fun Y : ℕ → ℝ ↦ nthRecordTime Y k) =
      fun Y ↦ Nat.nth (IsStrictRecord Y) k := by
    funext Y; exact nthRecordTime_def Y k
  rw [heq]
  exact measurable_nth_of_measurableSet measurableSet_isStrictRecord k

/-- `nthRecordValue · k` is measurable as a function on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_nthRecordValue (k : ℕ) :
    Measurable (fun Y : ℕ → ℝ ↦ nthRecordValue Y k) := by
  have heq : (fun Y : ℕ → ℝ ↦ nthRecordValue Y k) =
      fun Y ↦ Y (Nat.nth (IsStrictRecord Y) k) := by
    funext Y; rw [nthRecordValue_def, nthRecordTime_def]
  rw [heq]
  exact measurable_apply_nth_of_measurableSet measurableSet_isStrictRecord k

/-- The `k`-th strict upper-record increment `nthRecordValue Y (k + 1) - nthRecordValue Y k`. -/
def nthRecordIncrement (Y : ℕ → ℝ) (k : ℕ) : ℝ :=
  nthRecordValue Y (k + 1) - nthRecordValue Y k

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.nthRecordIncrement`. -/
theorem nthRecordIncrement_def (Y : ℕ → ℝ) (k : ℕ) :
    nthRecordIncrement Y k = nthRecordValue Y (k + 1) - nthRecordValue Y k := (rfl)

/-- Pointwise evaluation of `PaperLib.ProbabilityTheory.nthRecordIncrement`. -/
@[simp, grind =]
theorem nthRecordIncrement_apply (Y : ℕ → ℝ) (k : ℕ) :
    nthRecordIncrement Y k = nthRecordValue Y (k + 1) - nthRecordValue Y k := (rfl)

/-- `nthRecordIncrement · k` is measurable as a function on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_nthRecordIncrement (k : ℕ) :
    Measurable (fun Y : ℕ → ℝ ↦ nthRecordIncrement Y k) :=
  (measurable_nthRecordValue (k + 1)).sub (measurable_nthRecordValue k)

private lemma sum_prefixRecordIncrements_eq_nthRecordValue (Y : ℕ → ℝ) (k : ℕ) :
    ∑ i : Fin (k + 1),
      (if _ : i.val = 0 then nthRecordValue Y 0 else nthRecordIncrement Y (i.val - 1)) =
      nthRecordValue Y k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hfront : ∑ i : Fin (k + 1),
        (if _ : i.castSucc.val = 0 then nthRecordValue Y 0
          else nthRecordIncrement Y (i.castSucc.val - 1)) =
        nthRecordValue Y k := by
      simpa only [Fin.val_castSucc] using ih
    have hlast : (if _ : (Fin.last (k + 1)).val = 0 then nthRecordValue Y 0
        else nthRecordIncrement Y ((Fin.last (k + 1)).val - 1)) =
        nthRecordIncrement Y k := by
      simp
    rw [hfront, hlast, nthRecordIncrement_apply]
    ring

end RecordMeasurability

section UpperRecordInfinitude

private lemma ae_frequently_mem_of_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) {U : Set ℝ} (hU : MeasurableSet U)
    (hpos : (expMeasure 1) U ≠ 0) :
    ∀ᵐ ω ∂P, ∃ᶠ n in atTop, X n ω ∈ U := by
  let Y : ℕ → Ω → ℝ := fun j ↦ (hlaw j).aemeasurable.mk (X j)
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ (hlaw j).aemeasurable.measurable_mk
  have hXY_ae : ∀ᵐ ω ∂P, ∀ j, X j ω = Y j ω :=
    ae_all_iff.mpr fun j ↦ (hlaw j).aemeasurable.ae_eq_mk
  have hY_ind : iIndepFun Y P := hind.congr fun j ↦ (hlaw j).aemeasurable.ae_eq_mk
  have hY_law : ∀ j, HasLaw (Y j) (expMeasure 1) P :=
    fun j ↦ (hlaw j).congr (hlaw j).aemeasurable.ae_eq_mk.symm
  let s : ℕ → Set Ω := fun n ↦ Y n ⁻¹' U
  have hsm : ∀ n, MeasurableSet (s n) := fun n ↦ hU.preimage (hY_meas n)
  have hs_ind : iIndepSet s P := by
    rw [iIndepSet_iff_meas_biInter hsm]
    intro t
    exact hY_ind.meas_biInter (S := t) (s := s) fun i _ ↦ ⟨U, hU, rfl⟩
  have hmeas_s : ∀ n, P (s n) = (expMeasure 1) U := fun n ↦ by
    rw [show s n = Y n ⁻¹' U from rfl, ← Measure.map_apply (hY_meas n) hU, (hY_law n).map_eq]
  have hsum : (∑' n, P (s n)) = ∞ := by
    simp_rw [hmeas_s]
    exact ENNReal.tsum_const_eq_top_of_ne_zero hpos
  have hlimsup : P (limsup s atTop) = 1 := measure_limsup_eq_one hsm hs_ind hsum
  have hae_lim : ∀ᵐ ω ∂P, ω ∈ limsup s atTop := by
    rw [ae_iff, show {a | a ∉ limsup s atTop} = (limsup s atTop)ᶜ from rfl,
      prob_compl_eq_zero_iff (MeasurableSet.measurableSet_limsup hsm)]
    exact hlimsup
  filter_upwards [hae_lim, hXY_ae] with ω hω hXY
  rw [Filter.mem_limsup_iff_frequently_mem] at hω
  exact hω.mono fun n hn ↦ by simpa [s, hXY n] using hn

/-- Almost surely, an i.i.d. sequence of `expMeasure 1` random variables is not bounded above. -/
theorem ae_not_bddAbove_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, ¬ BddAbove (Set.range fun n ↦ X n ω) := by
  have hM : ∀ M : ℕ, ∀ᵐ ω ∂P, ∃ᶠ n in atTop, X n ω ∈ Set.Ici (M : ℝ) := fun M ↦ by
    have hpos : (expMeasure 1) (Set.Ici (M : ℝ)) ≠ 0 := by
      have hIoi : (expMeasure 1) (Set.Ioi (M : ℝ)) ≠ 0 := by
        rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos (M : ℝ),
          ite_eq_left (Nat.cast_nonneg M)]
        exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
      exact fun h0 ↦ hIoi (measure_mono_null Set.Ioi_subset_Ici_self h0)
    exact ae_frequently_mem_of_expMeasure hind hlaw measurableSet_Ici hpos
  filter_upwards [ae_all_iff.mpr hM] with ω hω
  rintro ⟨B, hB⟩
  obtain ⟨M, hBM⟩ := exists_nat_gt B
  obtain ⟨n, -, hn⟩ := (frequently_atTop.mp (hω M)) 0
  have hnM : (M : ℝ) ≤ X n ω := hn
  have hnB : X n ω ≤ B := hB ⟨n, rfl⟩
  linarith

/-- Almost surely, an i.i.d. sequence of `expMeasure 1` random variables has infinitely many
strict upper record times. -/
theorem ae_infinite_isStrictRecord_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, {j : ℕ | IsStrictRecord (fun n ↦ X n ω) j}.Infinite :=
  (ae_not_bddAbove_expMeasure hind hlaw).mono fun _ hnb ↦
    infinite_isStrictRecord_of_not_bddAbove hnb

/-- Almost surely, the strict upper record times `nthRecordTime (X · ω)` of an i.i.d.
`expMeasure 1` sequence form a strictly increasing sequence. -/
theorem ae_strictMono_nthRecordTime_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, StrictMono (nthRecordTime (fun n ↦ X n ω)) :=
  (ae_infinite_isStrictRecord_expMeasure hind hlaw).mono fun _ hinf ↦
    strictMono_nthRecordTime hinf

/-- Almost surely, the strict upper record values `nthRecordValue (X · ω)` of an i.i.d.
`expMeasure 1` sequence form a strictly increasing sequence. -/
theorem ae_strictMono_nthRecordValue_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, StrictMono (nthRecordValue (fun n ↦ X n ω)) :=
  (ae_infinite_isStrictRecord_expMeasure hind hlaw).mono fun _ hinf ↦
    strictMono_nthRecordValue hinf

/-- Almost surely, `nthRecordValue (X · ω) k → +∞` as `k → ∞` for an i.i.d. `expMeasure 1`
sequence. -/
theorem ae_tendsto_nthRecordValue_atTop_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, Tendsto (nthRecordValue (fun n ↦ X n ω)) atTop atTop :=
  (ae_not_bddAbove_expMeasure hind hlaw).mono fun _ hnb ↦
    tendsto_nthRecordValue_atTop_of_not_bddAbove hnb

end UpperRecordInfinitude

/-! ### 3. Memoryless Record-Increment Markov Theorem and Erlang Tail -/

section RecordIncrementMarkov

private def prefixRecordIncrements (k : ℕ) (Y : ℕ → ℝ) (i : Fin (k + 1)) : ℝ :=
  if _ : i.val = 0 then nthRecordValue Y 0 else nthRecordIncrement Y (i.val - 1)

private lemma measurable_prefixRecordIncrements (k : ℕ) :
    Measurable (prefixRecordIncrements k) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  dsimp only [prefixRecordIncrements]
  by_cases hi : i.val = 0
  · simp_rw [dite_eq_left hi]; exact measurable_nthRecordValue 0
  · simp_rw [dite_eq_right hi]; exact measurable_nthRecordIncrement (i.val - 1)

private def padPrefixSeq {m : ℕ} (x : Fin (m + 1) → ℝ) (j : ℕ) : ℝ :=
  if h : j ≤ m then x ⟨j, Nat.lt_succ_of_le h⟩ else x (Fin.last m) + ((j - m : ℕ) : ℝ)

private lemma measurable_padPrefixSeq (m : ℕ) : Measurable (padPrefixSeq (m := m)) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  dsimp only [padPrefixSeq]
  split_ifs with hj
  · exact measurable_pi_apply _
  · exact (measurable_pi_apply (Fin.last m)).add measurable_const

private lemma infinite_isStrictRecord_padPrefixSeq {m : ℕ} (x : Fin (m + 1) → ℝ) :
    {j : ℕ | IsStrictRecord (padPrefixSeq x) j}.Infinite := by
  refine infinite_isStrictRecord_of_not_bddAbove ?_
  rintro ⟨B, hB⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (B - x (Fin.last m))
  let j : ℕ := m + max n 1
  have hjm : ¬ j ≤ m := by omega
  have hval : padPrefixSeq x j = x (Fin.last m) + ((j - m : ℕ) : ℝ) := dite_eq_right hjm
  have hjB : padPrefixSeq x j ≤ B := hB ⟨j, rfl⟩
  have hn' : (n : ℝ) ≤ ((j - m : ℕ) : ℝ) := by
    exact_mod_cast (show n ≤ j - m by omega)
  linarith

private lemma padPrefixSeq_isStrictRecord_iff {m : ℕ} (y : ℕ → ℝ) {j : ℕ} (hj : j ≤ m) :
    IsStrictRecord (padPrefixSeq (fun r : Fin (m + 1) ↦ y r.val)) j ↔ IsStrictRecord y j := by
  simp only [isStrictRecord_iff]
  refine forall₂_congr fun i hi ↦ ?_
  have him : i ≤ m := hi.le.trans hj
  simp [padPrefixSeq, him, hj]

private lemma padPrefixSeq_count_eq {m : ℕ} (y : ℕ → ℝ) {r : ℕ} (hr : r ≤ m)
    [DecidablePred (IsStrictRecord (padPrefixSeq (fun j : Fin (m + 1) ↦ y j.val)))]
    [DecidablePred (IsStrictRecord y)] :
    Nat.count (IsStrictRecord (padPrefixSeq (fun j : Fin (m + 1) ↦ y j.val))) r =
      Nat.count (IsStrictRecord y) r := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hjr, hrec⟩
    exact ⟨hjr, (padPrefixSeq_isStrictRecord_iff y (hjr.le.trans hr)).mp hrec⟩
  · rintro ⟨hjr, hrec⟩
    exact ⟨hjr, (padPrefixSeq_isStrictRecord_iff y (hjr.le.trans hr)).mpr hrec⟩

private lemma nthRecordTime_padPrefixSeq_eq {y : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictRecord y j}.Infinite) {k m : ℕ}
    (hk : nthRecordTime y k = m) {i : ℕ} (hik : i ≤ k) :
    nthRecordTime (padPrefixSeq (fun j : Fin (m + 1) ↦ y j.val)) i = nthRecordTime y i := by
  classical
  let x : Fin (m + 1) → ℝ := fun j ↦ y j.val
  let r : ℕ := nthRecordTime y i
  have hrm : r ≤ m := hk ▸ (strictMono_nthRecordTime hinf).monotone hik
  have hrec_y : IsStrictRecord y r := isStrictRecord_nthRecordTime hinf i
  have hrec_pad : IsStrictRecord (padPrefixSeq x) r :=
    (padPrefixSeq_isStrictRecord_iff y hrm).mpr hrec_y
  have hcnt_y : Nat.count (IsStrictRecord y) r = i := by
    dsimp only [r]
    rw [nthRecordTime_def]
    exact Nat.count_nth_of_infinite hinf i
  have hcnt_pad : Nat.count (IsStrictRecord (padPrefixSeq x)) r = i := by
    rw [padPrefixSeq_count_eq y hrm, hcnt_y]
  change nthRecordTime (padPrefixSeq x) i = r
  rw [nthRecordTime_def, ← hcnt_pad, Nat.nth_count hrec_pad]

private lemma prefixRecordIncrements_padPrefixSeq_eq {y : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictRecord y j}.Infinite) {k m : ℕ}
    (hk : nthRecordTime y k = m) :
    prefixRecordIncrements k (padPrefixSeq (fun j : Fin (m + 1) ↦ y j.val)) =
      prefixRecordIncrements k y := by
  let x : Fin (m + 1) → ℝ := fun j ↦ y j.val
  have hval : ∀ i ≤ k, nthRecordValue (padPrefixSeq x) i = nthRecordValue y i := fun i hi ↦ by
    have htm : nthRecordTime (padPrefixSeq x) i = nthRecordTime y i :=
      nthRecordTime_padPrefixSeq_eq hinf hk hi
    have hrm : nthRecordTime y i ≤ m := hk ▸ (strictMono_nthRecordTime hinf).monotone hi
    rw [nthRecordValue_def, nthRecordValue_def, htm]
    exact dite_eq_left hrm
  funext i
  dsimp only [prefixRecordIncrements]
  split_ifs with hi
  · exact hval 0 (Nat.zero_le k)
  · have hi1 : i.val - 1 + 1 ≤ k := by omega
    have hi0 : i.val - 1 ≤ k := by omega
    rw [nthRecordIncrement_apply, nthRecordIncrement_apply, hval (i.val - 1 + 1) hi1, hval _ hi0]

private lemma nthRecordTime_eq_of_padPrefixSeq {y : ℕ → ℝ} {k m : ℕ}
    (hpad : nthRecordTime (padPrefixSeq (fun j : Fin (m + 1) ↦ y j.val)) k = m) :
    nthRecordTime y k = m := by
  classical
  let x : Fin (m + 1) → ℝ := fun j ↦ y j.val
  have hinf_pad := infinite_isStrictRecord_padPrefixSeq x
  have hrec_pad : IsStrictRecord (padPrefixSeq x) m := by
    have h := isStrictRecord_nthRecordTime hinf_pad k
    rw [hpad] at h
    exact h
  have hrec_y : IsStrictRecord y m := (padPrefixSeq_isStrictRecord_iff y le_rfl).mp hrec_pad
  have hcnt_pad : Nat.count (IsStrictRecord (padPrefixSeq x)) m = k := by
    have h := Nat.count_nth_of_infinite hinf_pad k
    rw [show Nat.nth (fun j ↦ IsStrictRecord (padPrefixSeq x) j) k = m by
      rw [← nthRecordTime_def]; exact hpad] at h
    exact h
  have hcnt_y : Nat.count (IsStrictRecord y) m = k := by
    rw [← padPrefixSeq_count_eq y le_rfl, hcnt_pad]
  rw [nthRecordTime_def, ← hcnt_y, Nat.nth_count hrec_y]

private lemma padPrefixSeq_time_ne_of_lt {y : ℕ → ℝ} {k m₁ m₂ : ℕ} (hlt : m₁ < m₂)
    (h1 : nthRecordTime (padPrefixSeq (fun j : Fin (m₁ + 1) ↦ y j.val)) k = m₁) :
    nthRecordTime (padPrefixSeq (fun j : Fin (m₂ + 1) ↦ y j.val)) k ≠ m₂ := by
  classical
  let x₁ : Fin (m₁ + 1) → ℝ := fun j ↦ y j.val
  let x₂ : Fin (m₂ + 1) → ℝ := fun j ↦ y j.val
  have hinf₁ := infinite_isStrictRecord_padPrefixSeq x₁
  have hrec₁ : IsStrictRecord (padPrefixSeq x₁) m₁ := by
    have h := isStrictRecord_nthRecordTime hinf₁ k
    rw [h1] at h
    exact h
  have hcnt₁ : Nat.count (IsStrictRecord (padPrefixSeq x₁)) m₁ = k := by
    have h := Nat.count_nth_of_infinite hinf₁ k
    rw [show Nat.nth (fun j ↦ IsStrictRecord (padPrefixSeq x₁) j) k = m₁ by
      rw [← nthRecordTime_def]; exact h1] at h
    exact h
  have hrec₂ : IsStrictRecord (padPrefixSeq x₂) m₁ := by
    rw [padPrefixSeq_isStrictRecord_iff y hlt.le]
    exact (padPrefixSeq_isStrictRecord_iff y le_rfl).mp hrec₁
  have hcnt₂ : Nat.count (IsStrictRecord (padPrefixSeq x₂)) m₁ = k := by
    rw [padPrefixSeq_count_eq y (m := m₂) hlt.le, ← padPrefixSeq_count_eq y (r := m₁) le_rfl, hcnt₁]
  have htime₂ : nthRecordTime (padPrefixSeq x₂) k = m₁ := by
    rw [nthRecordTime_def, ← hcnt₂, Nat.nth_count hrec₂]
  rw [htime₂]
  exact hlt.ne

private lemma nthRecordIncrement_of_firstExceed {y : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictRecord y j}.Infinite) {k m d : ℕ}
    (hk : nthRecordTime y k = m)
    (hwait : ∀ i < d, y (m + 1 + i) ≤ y m) (hexceed : y m < y (m + 1 + d)) :
    nthRecordIncrement y k = y (m + 1 + d) - y m := by
  classical
  have hrec_m : IsStrictRecord y m := by
    rw [← hk]
    exact isStrictRecord_nthRecordTime hinf k
  have hcnt_m : Nat.count (IsStrictRecord y) m = k := by
    rw [← hk, nthRecordTime_def]
    exact Nat.count_nth_of_infinite hinf k
  have hnot_between : ∀ j, m < j → j < m + 1 + d → ¬ IsStrictRecord y j := by
    intro j hmj hjmd hrec
    rw [isStrictRecord_iff] at hrec
    have hlt_j := hrec m hmj
    have hle_j : y j ≤ y m := by
      have heq : j = m + 1 + (j - (m + 1)) := by omega
      rw [heq]
      exact hwait _ (by omega)
    linarith
  have hrec_next : IsStrictRecord y (m + 1 + d) := by
    rw [isStrictRecord_iff]
    intro u hu
    rcases lt_trichotomy u m with hum | rfl | hmu
    · exact ((isStrictRecord_iff y m).mp hrec_m u hum).trans hexceed
    · exact hexceed
    · have heq : u = m + 1 + (u - (m + 1)) := by omega
      rw [heq]
      exact (hwait _ (by omega)).trans_lt hexceed
  have hfilter : {j ∈ Finset.range (m + 1 + d) | IsStrictRecord y j} =
      insert m {j ∈ Finset.range m | IsStrictRecord y j} := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, hrec⟩
      rcases lt_trichotomy j m with hjm | rfl | hmj
      · exact Or.inr ⟨hjm, hrec⟩
      · exact Or.inl rfl
      · exact False.elim (hnot_between j hmj hj hrec)
    · rintro (rfl | ⟨hjm, hrec⟩)
      · exact ⟨by omega, hrec_m⟩
      · exact ⟨by omega, hrec⟩
  have hcnt_next : Nat.count (IsStrictRecord y) (m + 1 + d) = k + 1 := by
    rw [Nat.count_eq_card_filter_range, hfilter, Finset.card_insert_of_notMem,
      ← Nat.count_eq_card_filter_range, hcnt_m]
    simp
  have htime_next : nthRecordTime y (k + 1) = m + 1 + d := by
    rw [nthRecordTime_def, ← hcnt_next, Nat.nth_count hrec_next]
  rw [nthRecordIncrement_apply, nthRecordValue_def, nthRecordValue_def, htime_next, hk]

private lemma exists_firstExceed_of_not_bddAbove {y : ℕ → ℝ}
    (hnb : ¬ BddAbove (Set.range y)) (m : ℕ) :
    ∃ d : ℕ, (∀ i < d, y (m + 1 + i) ≤ y m) ∧ y m < y (m + 1 + d) := by
  classical
  have hex : ∃ d : ℕ, y m < y (m + 1 + d) := by
    by_contra h
    push Not at h
    let M : ℝ := (Finset.range (m + 1)).sup' Finset.nonempty_range_add_one y
    refine hnb ⟨M, ?_⟩
    rintro _ ⟨j, rfl⟩
    by_cases hj : j ≤ m
    · exact Finset.le_sup' y (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    · have hj' : j = m + 1 + (j - (m + 1)) := by omega
      have hmM : y m ≤ M := Finset.le_sup' y (Finset.mem_range.mpr (Nat.lt_succ_self m))
      have hj_le : y j ≤ y m := by rw [hj']; exact h (j - (m + 1))
      exact hj_le.trans hmM
  let d : ℕ := Nat.find hex
  exact ⟨d, fun i hi ↦ not_lt.mp (Nat.find_min hex hi), Nat.find_spec hex⟩

private lemma infinitePi_expMeasure_firstExceed_eq (r : ℝ) (hr : 0 ≤ r) (d : ℕ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
      {z : ℕ → ℝ | (∀ i < d, z i ≤ r) ∧ r < z d ∧ z d - r ∈ B} =
      ENNReal.ofReal ((1 - Real.exp (-r)) ^ d * Real.exp (-r)) * expMeasure 1 B := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let T : ℕ → Set ℝ := fun i ↦ if i = d then Set.Ioi r ∩ (fun x ↦ x - r) ⁻¹' B else Set.Iic r
  have hT_meas : ∀ i, MeasurableSet (T i) := fun i ↦ by
    dsimp only [T]
    split_ifs
    · exact measurableSet_Ioi.inter (hB.preimage (measurable_id.sub measurable_const))
    · exact measurableSet_Iic
  have hset_eq : {z : ℕ → ℝ | (∀ i < d, z i ≤ r) ∧ r < z d ∧ z d - r ∈ B} =
      ⋂ i ∈ Finset.range (d + 1), (fun z : ℕ → ℝ ↦ z i) ⁻¹' T i := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2, h3⟩ i hi
      dsimp only [T]
      split_ifs with hid
      · subst hid; exact ⟨h2, h3⟩
      · exact h1 i (by omega)
    · intro h
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · have hi' := h i (by omega)
        simpa [T, hi.ne] using hi'
      · have hd' := h d (Nat.lt_succ_self d)
        simpa [T] using hd'
  have hind : iIndepFun (fun i (z : ℕ → ℝ) ↦ z i) P₀ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hprod_eq : P₀ (⋂ i ∈ Finset.range (d + 1), (fun z : ℕ → ℝ ↦ z i) ⁻¹' T i) =
      ∏ i ∈ Finset.range (d + 1), (expMeasure 1) (T i) := by
    rw [hind.meas_biInter (S := Finset.range (d + 1)) fun i _ ↦ ⟨T i, hT_meas i, rfl⟩]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Measure.map_apply (measurable_pi_apply i) (hT_meas i), Measure.infinitePi_map_eval]
  have hcond_eq : (expMeasure 1) (Set.Ioi r ∩ (fun x ↦ x - r) ⁻¹' B) =
      ENNReal.ofReal (Real.exp (-r)) * expMeasure 1 B := by
    have hmap := congrArg (fun ν : Measure ℝ ↦ ν B)
      (TauCeti.Probability.map_sub_cond_expMeasure (r := 1) (s := r) one_pos hr)
    rw [Measure.map_apply (by fun_prop : Measurable fun x : ℝ ↦ x - r) hB,
      cond_apply measurableSet_Ioi] at hmap
    have htail : (expMeasure 1) (Set.Ioi r) = ENNReal.ofReal (Real.exp (-r)) := by
      rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos r, ite_eq_left hr, one_mul]
    have hne0 : (expMeasure 1) (Set.Ioi r) ≠ 0 := by
      rw [htail]; exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
    have hnetop : (expMeasure 1) (Set.Ioi r) ≠ ⊤ := measure_ne_top _ _
    have hmul := congrArg ((expMeasure 1) (Set.Ioi r) * ·) hmap
    rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 hnetop, one_mul, htail] at hmul
    exact hmul
  have hIic_eq : (expMeasure 1) (Set.Iic r) = ENNReal.ofReal (1 - Real.exp (-r)) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, ← cdf_eq_real,
      cdf_expMeasure_eq one_pos r, ite_eq_left hr, one_mul]
  rw [hset_eq, hprod_eq, Finset.prod_range_succ]
  have hfront : ∏ i ∈ Finset.range d, (expMeasure 1) (T i) =
      ENNReal.ofReal ((1 - Real.exp (-r)) ^ d) := by
    have heq : ∏ i ∈ Finset.range d, (expMeasure 1) (T i) =
        ∏ _i ∈ Finset.range d, (expMeasure 1) (Set.Iic r) := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [T, (Finset.mem_range.mp hi).ne]
    rw [heq, Finset.prod_const, Finset.card_range, hIic_eq,
      ENNReal.ofReal_pow (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr)))]
  have hback : (expMeasure 1) (T d) = ENNReal.ofReal (Real.exp (-r)) * expMeasure 1 B := by
    simpa [T] using hcond_eq
  have hp_nn : 0 ≤ 1 - Real.exp (-r) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))
  rw [hfront, hback, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hp_nn d)]

private lemma tsum_ofReal_one_sub_exp_pow_mul_exp {r : ℝ} (hr : 0 ≤ r) :
    (∑' d : ℕ, ENNReal.ofReal ((1 - Real.exp (-r)) ^ d * Real.exp (-r))) = 1 := by
  have hp_nn : 0 ≤ 1 - Real.exp (-r) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))
  have hrew : (fun d : ℕ ↦ ENNReal.ofReal ((1 - Real.exp (-r)) ^ d * Real.exp (-r))) =
      fun d ↦ (ENNReal.ofReal (1 - Real.exp (-r))) ^ d * ENNReal.ofReal (Real.exp (-r)) := by
    funext d
    rw [ENNReal.ofReal_mul (pow_nonneg hp_nn d), ENNReal.ofReal_pow hp_nn]
  rw [hrew, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  nth_rw 1 [← ENNReal.ofReal_one]
  rw [← ENNReal.ofReal_sub _ hp_nn, show (1 : ℝ) - (1 - Real.exp (-r)) = Real.exp (-r) by ring]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top

private lemma infinitePi_prefix_tail_firstExceed_slice (m d : ℕ)
    {W : Set (Fin (m + 1) → ℝ)} (hW : MeasurableSet W)
    (hW_pos : ∀ x ∈ W, 0 < x (Fin.last m)) {B : Set ℝ} (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
        {y : ℕ → ℝ | (fun j : Fin (m + 1) ↦ y j.val) ∈ W ∧
          (∀ i < d, y (m + 1 + i) ≤ y m) ∧ y m < y (m + 1 + d) ∧
          y (m + 1 + d) - y m ∈ B} =
      ∫⁻ x, W.indicator (fun x ↦
        ENNReal.ofReal ((1 - Real.exp (-(x (Fin.last m)))) ^ d * Real.exp (-(x (Fin.last m)))) *
          expMeasure 1 B) x
        ∂((Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).map
          (fun (y : ℕ → ℝ) (j : Fin (m + 1)) ↦ y j.val)) := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let pref (y : ℕ → ℝ) : Fin (m + 1) → ℝ := fun j ↦ y j.val
  let tail (y : ℕ → ℝ) : ℕ → ℝ := fun n ↦ y (m + 1 + n)
  have hpref_meas : Measurable pref := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
  have htail_meas : Measurable tail := measurable_pi_iff.mpr fun n ↦ measurable_pi_apply (m + 1 + n)
  have hprod_law : P₀.map (fun y ↦ (pref y, tail y)) = (P₀.map pref).prod P₀ := by
    have hg : Function.Injective (fun n : ℕ ↦ m + 1 + n) := by
      intro a b h
      dsimp only at h
      omega
    have hdisj : Disjoint (Set.range (Fin.val : Fin (m + 1) → ℕ))
        (Set.range (fun n : ℕ ↦ m + 1 + n)) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨j, rfl⟩ ⟨n, hn⟩
      dsimp only at hn
      have hj : (j : ℕ) < m + 1 := j.isLt
      omega
    exact TauCeti.Probability.infinitePi_map_pair_comp (fun _ : ℕ ↦ expMeasure 1) hg hdisj
  let Q : Set ((Fin (m + 1) → ℝ) × (ℕ → ℝ)) :=
    {p | p.1 ∈ W ∧ (∀ i < d, p.2 i ≤ p.1 (Fin.last m)) ∧
      p.1 (Fin.last m) < p.2 d ∧ p.2 d - p.1 (Fin.last m) ∈ B}
  have hQ_meas : MeasurableSet Q := by
    have h1 : MeasurableSet {p : (Fin (m + 1) → ℝ) × (ℕ → ℝ) | p.1 ∈ W} :=
      hW.preimage measurable_fst
    have h2 : MeasurableSet {p : (Fin (m + 1) → ℝ) × (ℕ → ℝ) |
        ∀ i < d, p.2 i ≤ p.1 (Fin.last m)} := by
      have heq : {p : (Fin (m + 1) → ℝ) × (ℕ → ℝ) | ∀ i < d, p.2 i ≤ p.1 (Fin.last m)} =
          ⋂ i : Fin d, {p | p.2 i.val ≤ p.1 (Fin.last m)} := by
        ext p; simp [Fin.forall_iff]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦ measurableSet_le
        ((measurable_pi_apply i.val).comp measurable_snd)
        ((measurable_pi_apply (Fin.last m)).comp measurable_fst)
    have h3 : MeasurableSet {p : (Fin (m + 1) → ℝ) × (ℕ → ℝ) | p.1 (Fin.last m) < p.2 d} :=
      measurableSet_lt ((measurable_pi_apply (Fin.last m)).comp measurable_fst)
        ((measurable_pi_apply d).comp measurable_snd)
    have h4 : MeasurableSet {p : (Fin (m + 1) → ℝ) × (ℕ → ℝ) | p.2 d - p.1 (Fin.last m) ∈ B} :=
      hB.preimage (((measurable_pi_apply d).comp measurable_snd).sub
        ((measurable_pi_apply (Fin.last m)).comp measurable_fst))
    exact h1.inter (h2.inter (h3.inter h4))
  have hpre_Q : {y : ℕ → ℝ | (fun j : Fin (m + 1) ↦ y j.val) ∈ W ∧
      (∀ i < d, y (m + 1 + i) ≤ y m) ∧ y m < y (m + 1 + d) ∧
      y (m + 1 + d) - y m ∈ B} = (fun y ↦ (pref y, tail y)) ⁻¹' Q := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Q, pref, tail, Fin.val_last]
  have _ : IsProbabilityMeasure (P₀.map pref) :=
    (Measure.isProbabilityMeasure_map_iff hpref_meas.aemeasurable).mpr inferInstance
  rw [hpre_Q, ← Measure.map_apply (hpref_meas.prodMk htail_meas) hQ_meas, hprod_law,
    Measure.prod_apply hQ_meas]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ W
  · rw [Set.indicator_of_mem hx]
    have hpre_x : Prod.mk x ⁻¹' Q =
        {z : ℕ → ℝ | (∀ i < d, z i ≤ x (Fin.last m)) ∧ x (Fin.last m) < z d ∧
          z d - x (Fin.last m) ∈ B} := by
      ext z; simp [Q, hx]
    rw [hpre_x]
    exact infinitePi_expMeasure_firstExceed_eq (x (Fin.last m)) (hW_pos x hx).le d hB
  · rw [Set.indicator_of_notMem hx]
    have hpre_x : Prod.mk x ⁻¹' Q = ∅ := by
      ext z; simp [Q, hx]
    rw [hpre_x, measure_empty]

private lemma infinitePi_prefix_tail_firstExceed_tsum (m : ℕ)
    {W : Set (Fin (m + 1) → ℝ)} (hW : MeasurableSet W)
    (hW_pos : ∀ x ∈ W, 0 < x (Fin.last m)) {B : Set ℝ} (hB : MeasurableSet B) :
    (∑' d : ℕ, (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
        {y : ℕ → ℝ | (fun j : Fin (m + 1) ↦ y j.val) ∈ W ∧
          (∀ i < d, y (m + 1 + i) ≤ y m) ∧ y m < y (m + 1 + d) ∧
          y (m + 1 + d) - y m ∈ B}) =
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
        ((fun (y : ℕ → ℝ) (j : Fin (m + 1)) ↦ y j.val) ⁻¹' W) * expMeasure 1 B := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  let pref (y : ℕ → ℝ) : Fin (m + 1) → ℝ := fun j ↦ y j.val
  have hpref_meas : Measurable pref := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
  simp_rw [infinitePi_prefix_tail_firstExceed_slice m _ hW hW_pos hB]
  have hm_ind (d : ℕ) : Measurable (W.indicator fun x : Fin (m + 1) → ℝ ↦
      ENNReal.ofReal ((1 - Real.exp (-(x (Fin.last m)))) ^ d * Real.exp (-(x (Fin.last m)))) *
        expMeasure 1 B) := by
    refine Measurable.indicator ?_ hW
    have h1 : Measurable fun x : Fin (m + 1) → ℝ ↦ x (Fin.last m) := measurable_pi_apply _
    have h2 : Measurable fun r : ℝ ↦
        ENNReal.ofReal ((1 - Real.exp (-r)) ^ d * Real.exp (-r)) * expMeasure 1 B := by
      fun_prop
    exact h2.comp h1
  rw [← lintegral_tsum fun d ↦ (hm_ind d).aemeasurable]
  have hfun : (fun x : Fin (m + 1) → ℝ ↦ ∑' d : ℕ, W.indicator (fun x ↦
        ENNReal.ofReal ((1 - Real.exp (-(x (Fin.last m)))) ^ d * Real.exp (-(x (Fin.last m)))) *
          expMeasure 1 B) x) =
      W.indicator (fun _ ↦ expMeasure 1 B) := by
    funext x
    by_cases hx : x ∈ W
    · simp_rw [Set.indicator_of_mem hx, ENNReal.tsum_mul_right,
        tsum_ofReal_one_sub_exp_pow_mul_exp (hW_pos x hx).le, one_mul]
    · simp [Set.indicator_of_notMem hx]
  rw [hfun, lintegral_indicator hW, setLIntegral_const, Measure.map_apply hpref_meas hW, mul_comm]

private lemma prefixRecordIncrements_indep_next_infinitePi (k : ℕ)
    {S : Set (Fin (k + 1) → ℝ)} (hS : MeasurableSet S) {B : Set ℝ} (hB : MeasurableSet B) :
    (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
        {y : ℕ → ℝ | prefixRecordIncrements k y ∈ S ∧ nthRecordIncrement y k ∈ B} =
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)
        {y : ℕ → ℝ | prefixRecordIncrements k y ∈ S} * expMeasure 1 B := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hind₀ : iIndepFun (fun i (y : ℕ → ℝ) ↦ y i) P₀ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hlaw₀ : ∀ j, HasLaw (fun y : ℕ → ℝ ↦ y j) (expMeasure 1) P₀ := fun j ↦
    ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩
  have hG_ae : ∀ᵐ y ∂P₀, ¬ BddAbove (Set.range y) ∧ ∀ n : ℕ, 0 < y n :=
    (ae_not_bddAbove_expMeasure hind₀ hlaw₀).and
      (ae_all_iff.mpr fun n ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hlaw₀ n))
  let pref (m : ℕ) (y : ℕ → ℝ) : Fin (m + 1) → ℝ := fun j ↦ y j.val
  let W (m : ℕ) : Set (Fin (m + 1) → ℝ) :=
    {x | 0 < x (Fin.last m) ∧ nthRecordTime (padPrefixSeq x) k = m ∧
      prefixRecordIncrements k (padPrefixSeq x) ∈ S}
  have hW_meas (m : ℕ) : MeasurableSet (W m) :=
    (measurableSet_lt measurable_const (measurable_pi_apply (Fin.last m))).inter
      (((measurable_nthRecordTime k).comp (measurable_padPrefixSeq m)
        (measurableSet_singleton m)).inter
        (((measurable_prefixRecordIncrements k).comp (measurable_padPrefixSeq m)) hS))
  have hpref_meas (m : ℕ) : Measurable (pref m) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply j.val
  let E (m d : ℕ) : Set (ℕ → ℝ) :=
    {y | pref m y ∈ W m ∧ (∀ i < d, y (m + 1 + i) ≤ y m) ∧ y m < y (m + 1 + d) ∧
      y (m + 1 + d) - y m ∈ B}
  have hE_meas (m d : ℕ) : MeasurableSet (E m d) := by
    have hE_eq : E m d = (pref m ⁻¹' W m) ∩
        ({y : ℕ → ℝ | ∀ i < d, y (m + 1 + i) ≤ y m} ∩
          ({y : ℕ → ℝ | y m < y (m + 1 + d)} ∩
            {y : ℕ → ℝ | y (m + 1 + d) - y m ∈ B})) := rfl
    rw [hE_eq]
    refine ((hW_meas m).preimage (hpref_meas m)).inter ?_
    have h1 : MeasurableSet {y : ℕ → ℝ | ∀ i < d, y (m + 1 + i) ≤ y m} := by
      have heq : {y : ℕ → ℝ | ∀ i < d, y (m + 1 + i) ≤ y m} =
          ⋂ i : Fin d, {y : ℕ → ℝ | y (m + 1 + i.val) ≤ y m} := by
        ext y; simp [Fin.forall_iff]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_le (measurable_pi_apply (m + 1 + i.val)) (measurable_pi_apply m)
    have h2 : MeasurableSet {y : ℕ → ℝ | y m < y (m + 1 + d)} :=
      measurableSet_lt (measurable_pi_apply m) (measurable_pi_apply (m + 1 + d))
    have h3 : MeasurableSet {y : ℕ → ℝ | y (m + 1 + d) - y m ∈ B} :=
      hB.preimage ((measurable_pi_apply (m + 1 + d)).sub (measurable_pi_apply m))
    exact h1.inter (h2.inter h3)
  have hW_disj : Pairwise (Disjoint on fun m : ℕ ↦ pref m ⁻¹' W m) := by
    intro m₁ m₂ hm
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · exact padPrefixSeq_time_ne_of_lt hlt hy₁.2.1 hy₂.2.1
    · exact padPrefixSeq_time_ne_of_lt hgt hy₂.2.1 hy₁.2.1
  have hE_disj : Pairwise (Disjoint on fun p : ℕ × ℕ ↦ E p.1 p.2) := by
    rintro ⟨m₁, d₁⟩ ⟨m₂, d₂⟩ hne
    refine Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_
    have hm : m₁ = m₂ := by
      by_contra hne_m
      exact Set.disjoint_left.mp (hW_disj hne_m) hy₁.1 hy₂.1
    subst hm
    rcases lt_trichotomy d₁ d₂ with hlt | rfl | hgt
    · exact False.elim (not_lt_of_ge (hy₂.2.1 d₁ hlt) hy₁.2.2.1)
    · rfl
    · exact False.elim (not_lt_of_ge (hy₁.2.1 d₂ hgt) hy₂.2.2.1)
  have hae_E : {y : ℕ → ℝ | prefixRecordIncrements k y ∈ S ∧ nthRecordIncrement y k ∈ B} =ᵐ[P₀]
      ⋃ p : ℕ × ℕ, E p.1 p.2 := by
    filter_upwards [hG_ae] with y ⟨hnb, hpos⟩
    have hinf := infinite_isStrictRecord_of_not_bddAbove hnb
    constructor
    · rintro ⟨hS_y, hB_y⟩
      let m := nthRecordTime y k
      obtain ⟨d, hwait, hexceed⟩ := exists_firstExceed_of_not_bddAbove hnb m
      have hWm : pref m y ∈ W m :=
        ⟨hpos m, nthRecordTime_padPrefixSeq_eq hinf rfl le_rfl,
          by rwa [prefixRecordIncrements_padPrefixSeq_eq hinf rfl]⟩
      have hinc := nthRecordIncrement_of_firstExceed hinf rfl hwait hexceed
      exact Set.mem_iUnion.mpr ⟨(m, d), ⟨hWm, hwait, hexceed, hinc ▸ hB_y⟩⟩
    · rintro hy
      obtain ⟨⟨m, d⟩, ⟨hWm, hwait, hexceed, hB_p⟩⟩ := Set.mem_iUnion.mp hy
      have htm : nthRecordTime y k = m := nthRecordTime_eq_of_padPrefixSeq hWm.2.1
      have hS_y : prefixRecordIncrements k y ∈ S := by
        rw [← prefixRecordIncrements_padPrefixSeq_eq hinf htm]
        exact hWm.2.2
      have hinc := nthRecordIncrement_of_firstExceed hinf htm hwait hexceed
      exact ⟨hS_y, hinc ▸ hB_p⟩
  have hae_W : {y : ℕ → ℝ | prefixRecordIncrements k y ∈ S} =ᵐ[P₀]
      ⋃ m : ℕ, pref m ⁻¹' W m := by
    filter_upwards [hG_ae] with y ⟨hnb, hpos⟩
    have hinf := infinite_isStrictRecord_of_not_bddAbove hnb
    constructor
    · intro hS_y
      let m := nthRecordTime y k
      refine Set.mem_iUnion.mpr ⟨m, ⟨hpos m, nthRecordTime_padPrefixSeq_eq hinf rfl le_rfl, ?_⟩⟩
      rwa [prefixRecordIncrements_padPrefixSeq_eq hinf rfl]
    · intro hy
      obtain ⟨m, hWm⟩ := Set.mem_iUnion.mp hy
      have htm : nthRecordTime y k = m := nthRecordTime_eq_of_padPrefixSeq hWm.2.1
      rw [← prefixRecordIncrements_padPrefixSeq_eq hinf htm]
      exact hWm.2.2
  rw [measure_congr hae_E, measure_iUnion hE_disj fun p ↦ hE_meas p.1 p.2, tsum_prod',
    measure_congr hae_W, measure_iUnion hW_disj fun m ↦ (hW_meas m).preimage (hpref_meas m)]
  have hE_sum_m (m : ℕ) : (∑' d : ℕ, P₀ (E m d)) = P₀ (pref m ⁻¹' W m) * expMeasure 1 B :=
    infinitePi_prefix_tail_firstExceed_tsum m (hW_meas m) (fun _ hx ↦ hx.1) hB
  simp_rw [hE_sum_m]
  exact ENNReal.tsum_mul_right

private lemma hasLaw_prefixRecordIncrements_infinitePi (k : ℕ) :
    HasLaw (prefixRecordIncrements k) (Measure.pi fun _ : Fin (k + 1) ↦ expMeasure 1)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) := by
  let P₀ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ expMeasure 1
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  induction k with
  | zero =>
    refine ⟨(measurable_prefixRecordIncrements 0).aemeasurable, ?_⟩
    have hfun : prefixRecordIncrements 0 =
        (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ∘ (fun y : ℕ → ℝ ↦ y 0) := by
      funext y i
      simp [prefixRecordIncrements, nthRecordValue_zero, MeasurableEquiv.funUnique]
    rw [hfun, ← Measure.map_map (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurable
      (measurable_pi_apply 0), Measure.infinitePi_map_eval]
    exact (measurePreserving_funUnique (expMeasure 1) (Fin 1)).symm.map_eq
  | succ k ih =>
    let U := prefixRecordIncrements k
    let V := fun y : ℕ → ℝ ↦ nthRecordIncrement y k
    have hU_meas : Measurable U := measurable_prefixRecordIncrements k
    have hV_meas : Measurable V := measurable_nthRecordIncrement k
    have hpair : P₀.map (fun y ↦ (V y, U y)) =
        (expMeasure 1).prod (Measure.pi fun _ : Fin (k + 1) ↦ expMeasure 1) := by
      refine (Measure.prod_eq fun B S hB hS ↦ ?_).symm
      rw [Measure.map_apply (hV_meas.prodMk hU_meas) (hB.prod hS)]
      have hpre : (fun y ↦ (V y, U y)) ⁻¹' (B ×ˢ S) =
          {y : ℕ → ℝ | U y ∈ S ∧ V y ∈ B} := by
        ext y; simp [and_comm]
      rw [hpre, prefixRecordIncrements_indep_next_infinitePi k hS hB]
      change P₀ (U ⁻¹' S) * expMeasure 1 B = _
      rw [← Measure.map_apply hU_meas hS, ih.map_eq, mul_comm]
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ ℝ) (Fin.last (k + 1))).symm
    have he_mp : MeasurePreserving e
        ((expMeasure 1).prod (Measure.pi fun _ : Fin (k + 1) ↦ expMeasure 1))
        (Measure.pi fun _ : Fin (k + 2) ↦ expMeasure 1) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 2) ↦ expMeasure 1)
        (Fin.last (k + 1))).symm
    have hcomp : prefixRecordIncrements (k + 1) = e ∘ (fun y ↦ (V y, U y)) := by
      funext y i
      simp only [Function.comp_apply, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [prefixRecordIncrements, V]
      · dsimp only [Fin.insertNthEquiv, Equiv.coe_fn_mk]
        rw [← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
        simp [prefixRecordIncrements, U]
    refine ⟨(measurable_prefixRecordIncrements (k + 1)).aemeasurable, ?_⟩
    rw [hcomp, ← Measure.map_map e.measurable (hV_meas.prodMk hU_meas), hpair, he_mp.map_eq]

/-- **Memoryless record-increment Markov theorem (prefix joint law)**: for an i.i.d. sequence
`X : ℕ → Ω → ℝ` of `expMeasure 1` random variables, the initial record value `nthRecordValue · 0`
together with the first `k` record increments
`nthRecordIncrement · 0, ..., nthRecordIncrement · (k - 1)` has the product law
`Measure.pi (fun _ : Fin (k + 1) ↦ expMeasure 1)`. -/
theorem hasLaw_prefixRecordIncrements_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) (k : ℕ) :
    HasLaw
      (fun ω (i : Fin (k + 1)) ↦
        if _ : i.val = 0 then nthRecordValue (fun j ↦ X j ω) 0
        else nthRecordIncrement (fun j ↦ X j ω) (i.val - 1))
      (Measure.pi fun _ : Fin (k + 1) ↦ expMeasure 1) P := by
  let Y : ℕ → Ω → ℝ := fun j ↦ (hlaw j).aemeasurable.mk (X j)
  have hY_meas : ∀ j, Measurable (Y j) := fun j ↦ (hlaw j).aemeasurable.measurable_mk
  have hXY_ae : ∀ᵐ ω ∂P, ∀ j, X j ω = Y j ω :=
    ae_all_iff.mpr fun j ↦ (hlaw j).aemeasurable.ae_eq_mk
  have hY_ind : iIndepFun Y P := hind.congr fun j ↦ (hlaw j).aemeasurable.ae_eq_mk
  have hY_law : ∀ j, HasLaw (Y j) (expMeasure 1) P :=
    fun j ↦ (hlaw j).congr (hlaw j).aemeasurable.ae_eq_mk.symm
  have hY_pi : HasLaw (fun ω j ↦ Y j ω) (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) P :=
    hY_ind.hasLaw_infinitePi hY_law (measurable_pi_iff.mpr hY_meas).aemeasurable
  have hcomp := (hasLaw_prefixRecordIncrements_infinitePi k).comp hY_pi
  refine hcomp.congr ?_
  filter_upwards [hXY_ae] with ω hω
  funext i
  have hseq : (fun j ↦ X j ω) = fun j ↦ Y j ω := funext hω
  simp only [Function.comp_apply, prefixRecordIncrements, hseq]

/-- Every strict upper-record increment `nthRecordIncrement (fun j ↦ X j ω) k` of an i.i.d.
`expMeasure 1` sequence has law `expMeasure 1`. -/
theorem hasLaw_nthRecordIncrement_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) (k : ℕ) :
    HasLaw (fun ω ↦ nthRecordIncrement (fun j ↦ X j ω) k) (expMeasure 1) P := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hpref := hasLaw_prefixRecordIncrements_expMeasure hind hlaw (k + 1)
  have heval := (measurePreserving_eval (fun _ : Fin (k + 2) ↦ expMeasure 1)
    (Fin.last (k + 1))).fun_comp_hasLaw hpref
  simpa using heval

/-- **Mutual independence of record increments**: for an i.i.d. `expMeasure 1` sequence
`X : ℕ → Ω → ℝ`, the initial value `nthRecordValue · 0` and all subsequent increments
`nthRecordIncrement · (i - 1)` (`i ≥ 1`) are mutually independent `expMeasure 1` random
variables. -/
theorem iIndepFun_nthRecordIncrements_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) :
    iIndepFun
      (fun (i : ℕ) ω ↦
        if i = 0 then nthRecordValue (fun j ↦ X j ω) 0
        else nthRecordIncrement (fun j ↦ X j ω) (i - 1)) P := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  refine iIndepFun_iff_finset.mpr fun s ↦ ?_
  let k : ℕ := s.sup id
  have hpref := hasLaw_prefixRecordIncrements_expMeasure hind hlaw k
  have hmarg (i : Fin (k + 1)) :
      HasLaw (fun ω ↦ if _ : i.val = 0 then nthRecordValue (fun j ↦ X j ω) 0
        else nthRecordIncrement (fun j ↦ X j ω) (i.val - 1)) (expMeasure 1) P :=
    (measurePreserving_eval (fun _ : Fin (k + 1) ↦ expMeasure 1) i).fun_comp_hasLaw hpref
  have hindFin : iIndepFun (fun (i : Fin (k + 1)) ω ↦
      if _ : i.val = 0 then nthRecordValue (fun j ↦ X j ω) 0
      else nthRecordIncrement (fun j ↦ X j ω) (i.val - 1)) P :=
    (iIndepFun_iff_hasLaw_pi_pi hmarg).mpr hpref
  let emb : s → Fin (k + 1) := fun i ↦ ⟨i.val, Nat.lt_succ_of_le (Finset.le_sup (f :=
      id) i.property)⟩
  have hemb : Function.Injective emb := fun a b hab ↦ Subtype.ext (congrArg Fin.val hab)
  exact hindFin.precomp (g := emb) hemb

/-- **Gamma law of the `k`-th upper record value**: for an i.i.d. `expMeasure 1` sequence
`X : ℕ → Ω → ℝ`, `nthRecordValue (fun j ↦ X j ω) k` has law `gammaMeasure (k + 1) 1`. -/
theorem hasLaw_nthRecordValue_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) (k : ℕ) :
    HasLaw (fun ω ↦ nthRecordValue (fun j ↦ X j ω) k) (gammaMeasure (k + 1) 1) P := by
  have hpref := hasLaw_prefixRecordIncrements_expMeasure hind hlaw k
  have hsum_meas : Measurable (fun z : Fin (k + 1) → ℝ ↦ ∑ i : Fin (k + 1), z i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i
  have hpush := (hasLaw_map hsum_meas.aemeasurable).comp hpref
  rw [map_sum_pi_expMeasure_eq_gammaMeasure (Nat.succ_pos k) one_pos, Nat.cast_succ] at hpush
  refine hpush.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact (sum_prefixRecordIncrements_eq_nthRecordValue (fun j ↦ X j ω) k).symm

/-- **Erlang upper-tail identity for exponential records**: for an i.i.d. `expMeasure 1` sequence
`X : ℕ → Ω → ℝ`, `k : ℕ`, and `0 ≤ r`, the survival probability
`P.real {ω | r < nthRecordValue (fun j ↦ X j ω) k}` equals
`Real.exp (-r) * ∑ s ∈ Finset.range (k + 1), r ^ s / (s.factorial : ℝ)`. -/
theorem probReal_gt_nthRecordValue_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    P.real {ω | r < nthRecordValue (fun j ↦ X j ω) k} =
      Real.exp (-r) * ∑ s ∈ Finset.range (k + 1), r ^ s / (s.factorial : ℝ) := by
  have hval := hasLaw_nthRecordValue_expMeasure hind hlaw k
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [hval.measureReal_eq (p := fun y ↦ r < y) measurableSet_Ioi, Set.Ioi_def,
    TauCeti.Probability.measureReal_Ioi_gammaMeasure hk_pos one_pos r, one_mul,
    ← Nat.cast_succ, ← Real.regularizedUpperGamma_eq_one_sub (by exact_mod_cast Nat.succ_pos k),
    Real.regularizedUpperGamma_natCast (Nat.succ_ne_zero k) hr]

end RecordIncrementMarkov

/-! ### 4. Strict Lower Records and Exponential Tail Contrast Witness -/

section LowerRecords

/-- Index `j : ℕ` is a **strict lower record time** of `Y : ℕ → ℝ` if `Y j < Y m` for every
strictly earlier index `m < j`. In particular `j = 0` is always a strict lower record time. -/
def IsStrictLowerRecord (Y : ℕ → ℝ) (j : ℕ) : Prop :=
  ∀ m < j, Y j < Y m

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.IsStrictLowerRecord`. -/
theorem isStrictLowerRecord_def (Y : ℕ → ℝ) (j : ℕ) :
    IsStrictLowerRecord Y j = ∀ m < j, Y j < Y m := (rfl)

/-- Logical characterization of `PaperLib.ProbabilityTheory.IsStrictLowerRecord`. -/
theorem isStrictLowerRecord_iff (Y : ℕ → ℝ) (j : ℕ) :
    IsStrictLowerRecord Y j ↔ ∀ m < j, Y j < Y m := Iff.rfl

/-- Index `0` is always a strict lower record time of any sequence `Y : ℕ → ℝ`. -/
@[simp]
theorem isStrictLowerRecord_zero (Y : ℕ → ℝ) : IsStrictLowerRecord Y 0 :=
  fun _ hm ↦ False.elim (Nat.not_lt_zero _ hm)

/-- Index `j + 1` is a strict lower record time if and only if `Y (j + 1)` is strictly less than
the minimum of `Y` over `{0, …, j}`. -/
theorem isStrictLowerRecord_succ_iff (Y : ℕ → ℝ) (j : ℕ) :
    IsStrictLowerRecord Y (j + 1) ↔
      Y (j + 1) < (Finset.range (j + 1)).inf' Finset.nonempty_range_add_one Y := by
  rw [isStrictLowerRecord_iff, Finset.lt_inf'_iff]
  simp only [Finset.mem_range]

/-- The `k`-th strict lower record time of `Y : ℕ → ℝ` (zero-indexed, so `0`-th is `0`), defined
via `Nat.nth`. -/
def nthLowerRecordTime (Y : ℕ → ℝ) (k : ℕ) : ℕ :=
  Nat.nth (IsStrictLowerRecord Y) k

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.nthLowerRecordTime`. -/
theorem nthLowerRecordTime_def (Y : ℕ → ℝ) (k : ℕ) :
    nthLowerRecordTime Y k = Nat.nth (IsStrictLowerRecord Y) k := (rfl)

/-- The `k`-th strict lower record value `Y (nthLowerRecordTime Y k)`. -/
def nthLowerRecordValue (Y : ℕ → ℝ) (k : ℕ) : ℝ :=
  Y (nthLowerRecordTime Y k)

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.nthLowerRecordValue`. -/
theorem nthLowerRecordValue_def (Y : ℕ → ℝ) (k : ℕ) :
    nthLowerRecordValue Y k = Y (nthLowerRecordTime Y k) := (rfl)

/-- The `0`-th strict lower record time is always `0`. -/
@[simp, grind =]
theorem nthLowerRecordTime_zero (Y : ℕ → ℝ) : nthLowerRecordTime Y 0 = 0 := by
  rw [nthLowerRecordTime_def, Nat.nth_zero]
  exact Nat.sInf_eq_zero.mpr (Or.inl (isStrictLowerRecord_zero Y))

/-- The `0`-th strict lower record value is `Y 0`. -/
@[simp, grind =]
theorem nthLowerRecordValue_zero (Y : ℕ → ℝ) : nthLowerRecordValue Y 0 = Y 0 := by
  rw [nthLowerRecordValue_def, nthLowerRecordTime_zero]

/-- When `Y` has infinitely many strict lower records, `nthLowerRecordTime Y k` is a strict lower
record time for every `k : ℕ`. -/
theorem isStrictLowerRecord_nthLowerRecordTime {Y : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictLowerRecord Y j}.Infinite) (k : ℕ) :
    IsStrictLowerRecord Y (nthLowerRecordTime Y k) :=
  Nat.nth_mem_of_infinite hinf k

/-- When `Y` has infinitely many strict lower records, `nthLowerRecordTime Y` is strictly
increasing. -/
theorem strictMono_nthLowerRecordTime {Y : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictLowerRecord Y j}.Infinite) :
    StrictMono (nthLowerRecordTime Y) :=
  Nat.nth_strictMono hinf

/-- When `Y` has infinitely many strict lower records, `nthLowerRecordValue Y` is strictly
decreasing. -/
theorem strictAnti_nthLowerRecordValue {Y : ℕ → ℝ}
    (hinf : {j : ℕ | IsStrictLowerRecord Y j}.Infinite) :
    StrictAnti (nthLowerRecordValue Y) := by
  intro a b hab
  exact isStrictLowerRecord_nthLowerRecordTime hinf b _ (strictMono_nthLowerRecordTime hinf hab)

/-- A sequence `Y : ℕ → ℝ` attaining no global minimum (`∀ m, ∃ n, Y n < Y m`) has infinitely many
strict lower records. -/
theorem infinite_isStrictLowerRecord_of_forall_exists_lt {Y : ℕ → ℝ}
    (hno_min : ∀ m : ℕ, ∃ n : ℕ, Y n < Y m) :
    {j : ℕ | IsStrictLowerRecord Y j}.Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hne : hfin.toFinset.Nonempty := ⟨0, hfin.mem_toFinset.mpr (isStrictLowerRecord_zero Y)⟩
  obtain ⟨m₀, -, hm₀⟩ := Finset.exists_mem_eq_inf' hne Y
  let M : ℝ := hfin.toFinset.inf' hne Y
  have hbound : ∀ n : ℕ, M ≤ Y n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hrec : IsStrictLowerRecord Y n
      · exact Finset.inf'_le Y (hfin.mem_toFinset.mpr hrec)
      · rw [isStrictLowerRecord_iff] at hrec
        push Not at hrec
        obtain ⟨m, hmn, hle⟩ := hrec
        exact (ih m hmn).trans hle
  obtain ⟨n, hn⟩ := hno_min m₀
  have h1 : M ≤ Y n := hbound n
  have h2 : M = Y m₀ := hm₀
  linarith

private lemma measurableSet_isStrictLowerRecord (j : ℕ) :
    MeasurableSet {y : ℕ → ℝ | IsStrictLowerRecord y j} := by
  have heq : {y : ℕ → ℝ | IsStrictLowerRecord y j} =
      ⋂ m : Fin j, {y : ℕ → ℝ | y j < y m.val} := by
    ext y
    simp [isStrictLowerRecord_iff, Fin.forall_iff]
  rw [heq]
  exact MeasurableSet.iInter fun m ↦
    measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply m.val)

/-- `nthLowerRecordTime · k` is measurable as a function on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_nthLowerRecordTime (k : ℕ) :
    Measurable (fun Y : ℕ → ℝ ↦ nthLowerRecordTime Y k) := by
  have heq : (fun Y : ℕ → ℝ ↦ nthLowerRecordTime Y k) =
      fun Y ↦ Nat.nth (IsStrictLowerRecord Y) k := by
    funext Y; exact nthLowerRecordTime_def Y k
  rw [heq]
  exact measurable_nth_of_measurableSet measurableSet_isStrictLowerRecord k

/-- `nthLowerRecordValue · k` is measurable as a function on `ℕ → ℝ`. -/
@[fun_prop]
theorem measurable_nthLowerRecordValue (k : ℕ) :
    Measurable (fun Y : ℕ → ℝ ↦ nthLowerRecordValue Y k) := by
  have heq : (fun Y : ℕ → ℝ ↦ nthLowerRecordValue Y k) =
      fun Y ↦ Y (Nat.nth (IsStrictLowerRecord Y) k) := by
    funext Y; rw [nthLowerRecordValue_def, nthLowerRecordTime_def]
  rw [heq]
  exact measurable_apply_nth_of_measurableSet measurableSet_isStrictLowerRecord k

/-- Almost surely, an i.i.d. sequence of `expMeasure 1` random variables visits every positive
neighborhood of `0` infinitely often and therefore has infinitely many strict lower records. -/
theorem ae_infinite_isStrictLowerRecord_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, {j : ℕ | IsStrictLowerRecord (fun n ↦ X n ω) j}.Infinite := by
  have hpos_ae : ∀ᵐ ω ∂P, ∀ j : ℕ, 0 < X j ω :=
    ae_all_iff.mpr fun j ↦ TauCeti.Probability.ae_pos_of_hasLaw_expMeasure (hlaw j)
  have hm_ae : ∀ m : ℕ, ∀ᵐ ω ∂P, ∃ᶠ n in atTop, X n ω ∈ Set.Iio (((m : ℝ) + 1)⁻¹) := by
    intro m
    let ε : ℝ := ((m : ℝ) + 1)⁻¹
    have hε : 0 < ε := inv_pos.mpr (by positivity)
    have hIio_pos : (expMeasure 1) (Set.Iio ε) ≠ 0 := by
      have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
      have hreal : 0 < (expMeasure 1).real (Set.Iio ε) := by
        rw [measureReal_congr (Iio_ae_eq_Iic (μ := expMeasure 1)), ← cdf_eq_real,
          cdf_expMeasure_eq one_pos ε, ite_eq_left hε.le, one_mul, sub_pos,
          Real.exp_lt_one_iff]
        linarith
      rw [measureReal_def] at hreal
      exact (ENNReal.toReal_pos_iff.mp hreal).1.ne'
    exact ae_frequently_mem_of_expMeasure hind hlaw measurableSet_Iio hIio_pos
  filter_upwards [hpos_ae, ae_all_iff.mpr hm_ae] with ω hpos hfreq
  refine infinite_isStrictLowerRecord_of_forall_exists_lt fun j ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (hpos j)
  obtain ⟨n, -, hn⟩ := (frequently_atTop.mp (hfreq m)) 0
  refine ⟨n, lt_trans hn ?_⟩
  simpa only [one_div] using hm

/-- Almost surely, the strict lower record times `nthLowerRecordTime (X · ω)` of an i.i.d.
`expMeasure 1` sequence form a strictly increasing sequence. -/
theorem ae_strictMono_nthLowerRecordTime_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, StrictMono (nthLowerRecordTime (fun n ↦ X n ω)) :=
  (ae_infinite_isStrictLowerRecord_expMeasure hind hlaw).mono fun _ hinf ↦
    strictMono_nthLowerRecordTime hinf

/-- Almost surely, the strict lower record values `nthLowerRecordValue (X · ω)` of an i.i.d.
`expMeasure 1` sequence form a strictly decreasing sequence. -/
theorem ae_strictAnti_nthLowerRecordValue_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) :
    ∀ᵐ ω ∂P, StrictAnti (nthLowerRecordValue (fun n ↦ X n ω)) :=
  (ae_infinite_isStrictLowerRecord_expMeasure hind hlaw).mono fun _ hinf ↦
    strictAnti_nthLowerRecordValue hinf

/-- Almost surely, for every `k ≥ 1`, the `k`-th strict lower record value of an i.i.d.
`expMeasure 1` sequence is strictly below `X 0 ω`. -/
theorem ae_nthLowerRecordValue_lt_eval_zero_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂P, nthLowerRecordValue (fun j ↦ X j ω) k < X 0 ω := by
  filter_upwards [ae_strictAnti_nthLowerRecordValue_expMeasure hind hlaw] with ω hanti
  have hlt := hanti hk
  rwa [nthLowerRecordValue_zero] at hlt

/-- **Lower-record contrast witness**: for an i.i.d. `expMeasure 1` sequence `X : ℕ → Ω → ℝ`,
`1 ≤ k`, and `0 < r`, the upper tail probability `P.real {ω | r < nthLowerRecordValue (X · ω) k}`
is strictly smaller than the upper-record Erlang tail
`Real.exp (-r) * ∑ s ∈ Finset.range (k + 1), r ^ s / (s.factorial : ℝ)` (and in particular
strictly smaller than `P.real {ω | r < nthRecordValue (X · ω) k}`). -/
theorem probReal_gt_nthLowerRecordValue_lt_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hind : iIndepFun X P)
    (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r) :
    P.real {ω | r < nthLowerRecordValue (fun j ↦ X j ω) k} <
      Real.exp (-r) * ∑ s ∈ Finset.range (k + 1), r ^ s / (s.factorial : ℝ) := by
  have hsub_ae : {ω | r < nthLowerRecordValue (fun j ↦ X j ω) k} ≤ᵐ[P] {ω | r < X 0 ω} := by
    filter_upwards [ae_nthLowerRecordValue_lt_eval_zero_expMeasure hind hlaw hk] with ω hlt hr_lt
    exact hr_lt.trans hlt
  have hle : P.real {ω | r < nthLowerRecordValue (fun j ↦ X j ω) k} ≤ P.real {ω | r < X 0 ω} := by
    rw [measureReal_def, measureReal_def]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
  have hx0 : P.real {ω | r < X 0 ω} = Real.exp (-r) := by
    rw [(hlaw 0).measureReal_eq (p := fun y ↦ r < y) measurableSet_Ioi, Set.Ioi_def,
      TauCeti.Probability.measureReal_Ioi_expMeasure one_pos r, ite_eq_left hr.le, one_mul]
  have hsum_gt : 1 < ∑ s ∈ Finset.range (k + 1), r ^ s / (s.factorial : ℝ) := by
    have hsplit : ∑ s ∈ Finset.range (k + 1), r ^ s / (s.factorial : ℝ) =
        1 + r + ∑ s ∈ (Finset.range (k + 1)).filter (fun s ↦ 2 ≤ s),
          r ^ s / (s.factorial : ℝ) := by
      have hsub : Finset.range 2 ⊆ Finset.range (k + 1) := Finset.range_mono (by omega)
      rw [← Finset.sum_sdiff hsub]
      have h01 : ∑ s ∈ Finset.range 2, r ^ s / (s.factorial : ℝ) = 1 + r := by
        simp [Finset.sum_range_succ]
      have hsdiff : Finset.range (k + 1) \ Finset.range 2 =
          (Finset.range (k + 1)).filter (fun s ↦ 2 ≤ s) := by
        ext s
        simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_filter]
        omega
      rw [h01, hsdiff, add_comm]
    have hrest_nn : 0 ≤ ∑ s ∈ (Finset.range (k + 1)).filter (fun s ↦ 2 ≤ s),
        r ^ s / (s.factorial : ℝ) :=
      Finset.sum_nonneg fun s _ ↦ div_nonneg (pow_nonneg hr.le s) (Nat.cast_nonneg _)
    linarith
  have hmul_lt : Real.exp (-r) <
      Real.exp (-r) * ∑ s ∈ Finset.range (k + 1), r ^ s / (s.factorial : ℝ) :=
    lt_mul_of_one_lt_right (Real.exp_pos _) hsum_gt
  exact (hle.trans_eq hx0).trans_lt hmul_lt

/-- Direct contrast between lower and upper strict record tails for i.i.d. `expMeasure 1`
variables: for `1 ≤ k` and `0 < r`,
`P.real {ω | r < nthLowerRecordValue (X · ω) k} < P.real {ω | r < nthRecordValue (X · ω) k}`. -/
theorem probReal_gt_nthLowerRecordValue_lt_nthRecordValue_expMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (expMeasure 1) P) {k : ℕ} (hk : 1 ≤ k)
    {r : ℝ} (hr : 0 < r) :
    P.real {ω | r < nthLowerRecordValue (fun j ↦ X j ω) k} <
      P.real {ω | r < nthRecordValue (fun j ↦ X j ω) k} := by
  rw [probReal_gt_nthRecordValue_expMeasure hind hlaw k hr.le]
  exact probReal_gt_nthLowerRecordValue_lt_expMeasure hind hlaw hk hr

end LowerRecords

end PaperLib.ProbabilityTheory

end
