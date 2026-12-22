module

public import PaperLib.Analysis.Complex.NonarchimedeanNevanlinna.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.RingTheory.PowerSeries.Weierstrass.ZeroCount

/-!
# Non-Archimedean Counting and Valence Functions

This module defines the counting functions `entireZeroCount`, `entireReducedZeroCount`,
and the integral valence functions `entireValence`, `entireReducedValence`, `valence`,
`reducedValence`, together with target-valued versions (`targetValence`, `targetReducedValence`),
truncated valence functions (`targetReducedValenceLE`, `targetReducedValenceGT`,
`targetValenceGT`, `targetValenceLE`), and sharing sets `targetZeroSet` ($\overline{E}(a, k, f)$)
for non-Archimedean meromorphic functions over an algebraically closed complete ultrametric
normed field `K`.

## Main declarations

* `PaperLib.NonarchimedeanNevanlinna.entireZeroFinset`,
  `PaperLib.NonarchimedeanNevanlinna.entireZeroCount`,
  `PaperLib.NonarchimedeanNevanlinna.entireReducedZeroCount`: finite zero sets and open-disc
  counting functions on entire series.
* `PaperLib.NonarchimedeanNevanlinna.entireValence`,
  `PaperLib.NonarchimedeanNevanlinna.entireReducedValence`: valence functions defined by the
  integral formula `∫ t in 0..r, (n(t) - n(0)) / t + n(0) * log r` and proved equal to the explicit
  logarithmic zero sum `ord_0(h) * log r + ∑_{0 < ‖α‖ ≤ r} ord_α(h) * log (r / ‖α‖)`.
* `PaperLib.NonarchimedeanNevanlinna.valence`, `PaperLib.NonarchimedeanNevanlinna.reducedValence`,
  `PaperLib.NonarchimedeanNevanlinna.targetValence`,
  `PaperLib.NonarchimedeanNevanlinna.targetReducedValence`: meromorphic pole and target valence
  functions.
* `PaperLib.NonarchimedeanNevanlinna.targetReducedValenceLE`,
  `PaperLib.NonarchimedeanNevanlinna.targetReducedValenceGT`,
  `PaperLib.NonarchimedeanNevanlinna.targetValenceGT`,
  `PaperLib.NonarchimedeanNevanlinna.targetValenceLE`,
  `PaperLib.NonarchimedeanNevanlinna.targetZeroSet`: truncated valence functions and sharing sets
  $\overline{E}(a, k, f)$.

## References

* Ta Thi Hoai An, Nguyen Viet Phuong, *Non-Archimedean second main theorem sharing small
  functions*, arXiv:2111.08917 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NonarchimedeanNevanlinna

open Filter MeasureTheory PowerSeries Real Set
open scoped Topology

section WeightedLogIntegral

/-- Interval integrability of the shifted reciprocal indicator `t ↦ if a < t then t⁻¹ else 0`
on `0..r` when `0 < a ≤ r`. -/
private theorem intervalIntegrable_ite_lt_inv {a r : ℝ} (ha : 0 < a) (har : a ≤ r) :
    IntervalIntegrable (fun t : ℝ ↦ if a < t then t⁻¹ else 0) volume 0 r := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ if a < t then t⁻¹ else 0) volume 0 a := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun t ht ↦ ?_
    rw [Set.uIoo_of_le ha.le] at ht
    simp [not_lt.mpr ht.2.le]
  have h2 : IntervalIntegrable (fun t : ℝ ↦ if a < t then t⁻¹ else 0) volume a r := by
    have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume a r :=
      intervalIntegral.intervalIntegrable_inv (fun t ht ↦ by
        rw [Set.uIcc_of_le har] at ht
        linarith [ht.1]) continuousOn_id
    refine hinv.congr_uIoo fun t ht ↦ ?_
    rw [Set.uIoo_of_le har] at ht
    simp [ht.1]
  exact h1.trans h2

/-- For `0 < a ≤ r`, the indicator `fun t ↦ if a < t then t⁻¹ else 0` integrates over `0..r` to
`Real.log (r / a)`. -/
private theorem intervalIntegral_ite_lt_inv {a r : ℝ} (ha : 0 < a) (har : a ≤ r) :
    ∫ t in (0 : ℝ)..r, (if a < t then t⁻¹ else 0) = Real.log (r / a) := by
  have h1 : IntervalIntegrable (fun t : ℝ ↦ if a < t then t⁻¹ else 0) volume 0 a := by
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_uIoo fun t ht ↦ ?_
    rw [Set.uIoo_of_le ha.le] at ht
    simp [not_lt.mpr ht.2.le]
  have h2 : IntervalIntegrable (fun t : ℝ ↦ if a < t then t⁻¹ else 0) volume a r := by
    have hinv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume a r :=
      intervalIntegral.intervalIntegrable_inv (fun t ht ↦ by
        rw [Set.uIcc_of_le har] at ht
        linarith [ht.1]) continuousOn_id
    refine hinv.congr_uIoo fun t ht ↦ ?_
    rw [Set.uIoo_of_le har] at ht
    simp [ht.1]
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hz : ∫ t in (0 : ℝ)..a, (if a < t then t⁻¹ else 0) = 0 := by
    have heq : ∫ t in (0 : ℝ)..a, (if a < t then t⁻¹ else 0) = ∫ _ in (0 : ℝ)..a, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le ha.le] at ht
      simp [not_lt.mpr ht.2]
    rw [heq, intervalIntegral.integral_zero]
  have hpos : ∫ t in a..r, (if a < t then t⁻¹ else 0) = ∫ t in a..r, t⁻¹ := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le har] at ht
    simp [ht.1]
  rw [hz, zero_add, hpos, integral_inv_of_pos ha (ha.trans_le har)]

/-- Interval integral of a finite sum of interval-integrable functions. -/
private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ t in a..b, (∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hfs : IntervalIntegrable (fun t ↦ ∑ j ∈ s, f j t) volume a b := by
      have hfun : (fun t ↦ ∑ j ∈ s, f j t) = ∑ j ∈ s, f j := by
        funext t
        simp [Finset.sum_apply]
      rw [hfun]
      exact IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add hfi hfs,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Generalized weighted counting-integral identity: for any finite set `S` of points in a normed
group with `∀ z ∈ S, ‖z‖ ≤ r`, any weight `w : E → ℕ`, and `r > 0`, the classical Nevanlinna
valence integral equals `w 0 * log r + ∑_{z ∈ S, 0 < ‖z‖} w z * log (r / ‖z‖)`. -/
private theorem weighted_valence_integral_eq_sum {E : Type*} [SeminormedAddCommGroup E]
    (S : Finset E) (w : E → ℕ) {r : ℝ} (hr : 0 < r)
    (hS : ∀ z ∈ S, ‖z‖ ≤ r)
    (hcount : ∀ t, 0 < t → t ≤ r →
      (∑ z ∈ S.filter (fun z ↦ 0 < ‖z‖ ∧ ‖z‖ < t), (w z : ℝ)) =
        ∑ z ∈ S.filter (fun z ↦ 0 < ‖z‖), if ‖z‖ < t then (w z : ℝ) else 0) :
    (∫ t in (0 : ℝ)..r,
        (∑ z ∈ S.filter (fun z ↦ 0 < ‖z‖ ∧ ‖z‖ < t), (w z : ℝ)) / t) +
      (w 0 : ℝ) * Real.log r =
    (w 0 : ℝ) * Real.log r +
      ∑ z ∈ S.filter (fun z ↦ 0 < ‖z‖), (w z : ℝ) * Real.log (r / ‖z‖) := by
  rw [add_comm ((w 0 : ℝ) * Real.log r)]
  congr 1
  have hfun : ∫ t in (0 : ℝ)..r,
      (∑ z ∈ S.filter (fun z ↦ 0 < ‖z‖ ∧ ‖z‖ < t), (w z : ℝ)) / t =
      ∫ t in (0 : ℝ)..r,
        ∑ z ∈ S.filter (fun z ↦ 0 < ‖z‖),
          (w z : ℝ) * (if ‖z‖ < t then t⁻¹ else 0) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le hr.le] at ht
    rw [hcount t ht.1 ht.2, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    split_ifs <;> simp [div_eq_mul_inv]
  rw [hfun, intervalIntegral_finset_sum]
  · refine Finset.sum_congr rfl fun z hz ↦ ?_
    have hzS : z ∈ S := (Finset.mem_filter.mp hz).1
    have hzpos : 0 < ‖z‖ := (Finset.mem_filter.mp hz).2
    have hzle : ‖z‖ ≤ r := hS z hzS
    rw [intervalIntegral.integral_const_mul, intervalIntegral_ite_lt_inv hzpos hzle]
  · intro z hz
    have hzS : z ∈ S := (Finset.mem_filter.mp hz).1
    have hzpos : 0 < ‖z‖ := (Finset.mem_filter.mp hz).2
    have hzle : ‖z‖ ≤ r := hS z hzS
    exact (intervalIntegrable_ite_lt_inv hzpos hzle).const_mul (w z : ℝ)

end WeightedLogIntegral

section EntireCountingDef

variable {K : Type*} [NormedField K]

/-- The finite set of distinct zeros of an entire series `h` in the closed disc `‖z‖ ≤ r`
(empty when `h = 0` or `r < 0`). -/
noncomputable def entireZeroFinset (h : PowerSeries.IsEntire.subring K) (r : ℝ) : Finset K := by
  classical
  exact if 0 < r then ((h : K⟦X⟧).zeroMultiset r K).toFinset
  else if h ≠ 0 ∧ r = 0 ∧ (h : K⟦X⟧).evalAt (0 : K) = 0 then {0}
  else ∅

/-- General weighted zero counting function for an entire series `h` with weight `w : ℕ → ℕ`:
for `r > 0`, sums `w (entireOrder h z)` over zeros in the open disc `‖z‖ < r`; for `r = 0`,
returns `w (entireOrder h 0)`; for `r < 0` or `h = 0`, returns `0`. -/
noncomputable def entireWeightedCount (w : ℕ → ℕ) (h : PowerSeries.IsEntire.subring K) (r : ℝ) :
    ℕ := by
  classical
  exact if h = 0 then 0
  else if 0 < r then
    ∑ z ∈ (entireZeroFinset h r).filter (fun z ↦ ‖z‖ < r), w (entireOrder h z)
  else if r = 0 then w (entireOrder h 0)
  else 0

/-- Unfolding of `entireWeightedCount` at `r = 0` for `h ≠ 0`. -/
theorem entireWeightedCount_zero (w : ℕ → ℕ) {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0) :
    entireWeightedCount w h 0 = w (entireOrder h 0) := by
  classical
  simp [entireWeightedCount, hh]

/-- Unfolding of `entireWeightedCount` at `r > 0` for `h ≠ 0`. -/
theorem entireWeightedCount_pos (w : ℕ → ℕ) {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    entireWeightedCount w h r =
      ∑ z ∈ (entireZeroFinset h r).filter (fun z ↦ ‖z‖ < r), w (entireOrder h z) := by
  classical
  simp [entireWeightedCount, hh, hr]

/-- `entireWeightedCount w 0 r = 0`. -/
@[simp]
theorem entireWeightedCount_of_zero (w : ℕ → ℕ) (r : ℝ) :
    entireWeightedCount w (0 : PowerSeries.IsEntire.subring K) r = 0 := by
  classical
  simp [entireWeightedCount]

/-- Counting function `n(r, 1/h)`: number of zeros of `h` in `‖z‖ < r` counted with multiplicity
(and `ord_0(h)` at `r = 0`). -/
noncomputable def entireZeroCount (h : PowerSeries.IsEntire.subring K) (r : ℝ) : ℕ :=
  entireWeightedCount id h r

/-- Reduced counting function `\overline{n}(r, 1/h)`: number of distinct zeros of `h` in
`‖z‖ < r` (and `min(ord_0(h), 1)` at `r = 0`). -/
noncomputable def entireReducedZeroCount (h : PowerSeries.IsEntire.subring K) (r : ℝ) : ℕ :=
  entireWeightedCount (fun m ↦ if m = 0 then 0 else 1) h r

/-- Unfolding of `entireZeroCount`. -/
theorem entireZeroCount_def (h : PowerSeries.IsEntire.subring K) (r : ℝ) :
    entireZeroCount h r = entireWeightedCount id h r := by
  rw [entireZeroCount]

/-- Unfolding of `entireReducedZeroCount`. -/
theorem entireReducedZeroCount_def (h : PowerSeries.IsEntire.subring K) (r : ℝ) :
    entireReducedZeroCount h r = entireWeightedCount (fun m ↦ if m = 0 then 0 else 1) h r := by
  rw [entireReducedZeroCount]

/-- Weighted valence integral
`N_w(r, 1/h) = ∫_0^r ((n_w(t) - n_w(0)) / t) dt + n_w(0) * log r` for `r > 0`
(defaulting to `0` for `r ≤ 0`). -/
noncomputable def entireWeightedValence (w : ℕ → ℕ) (h : PowerSeries.IsEntire.subring K)
    (r : ℝ) : ℝ :=
  if 0 < r then
    (∫ t in (0 : ℝ)..r,
      (((entireWeightedCount w h t : ℝ) - (entireWeightedCount w h 0 : ℝ)) / t)) +
      (entireWeightedCount w h 0 : ℝ) * Real.log r
  else 0

/-- At `r ≤ 0`, `entireWeightedValence w h r = 0`. -/
@[simp]
theorem entireWeightedValence_of_nonpos (w : ℕ → ℕ) (h : PowerSeries.IsEntire.subring K) {r : ℝ}
    (hr : r ≤ 0) : entireWeightedValence w h r = 0 := by
  rw [entireWeightedValence, ite_eq_right hr.not_gt]

/-- `entireWeightedValence w 0 r = 0`. -/
@[simp]
theorem entireWeightedValence_of_zero (w : ℕ → ℕ) (r : ℝ) :
    entireWeightedValence w (0 : PowerSeries.IsEntire.subring K) r = 0 := by
  rcases le_or_gt r 0 with hr | hr
  · exact entireWeightedValence_of_nonpos w 0 hr
  · simp [entireWeightedValence, hr]

/-- Valence function `N(r, 1/h)` of an entire series `h`. -/
noncomputable def entireValence (h : PowerSeries.IsEntire.subring K) (r : ℝ) : ℝ :=
  entireWeightedValence id h r

/-- Reduced valence function `\overline{N}(r, 1/h)` of an entire series `h`. -/
noncomputable def entireReducedValence (h : PowerSeries.IsEntire.subring K) (r : ℝ) : ℝ :=
  entireWeightedValence (fun m ↦ if m = 0 then 0 else 1) h r

/-- Unfolding of `entireValence`. -/
theorem entireValence_def (h : PowerSeries.IsEntire.subring K) (r : ℝ) :
    entireValence h r = entireWeightedValence id h r := by
  rw [entireValence]

/-- Unfolding of `entireReducedValence`. -/
theorem entireReducedValence_def (h : PowerSeries.IsEntire.subring K) (r : ℝ) :
    entireReducedValence h r = entireWeightedValence (fun m ↦ if m = 0 then 0 else 1) h r := by
  rw [entireReducedValence]

end EntireCountingDef

section EntireCounting

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- Membership in `entireZeroFinset h r` for `h ≠ 0` and `r > 0`. -/
theorem mem_entireZeroFinset_iff {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0) {r : ℝ}
    (hr : 0 < r) {z : K} :
    z ∈ entireZeroFinset h r ↔ ‖z‖ ≤ r ∧ (h : K⟦X⟧).evalAt z = 0 := by
  classical
  rw [entireZeroFinset, ite_eq_left hr, Multiset.mem_toFinset]
  have hmem := ((isEntire_coe h).isRestricted r).mem_zeroMultiset_iff hr
    (Subtype.coe_ne_coe.mpr hh) (x := z)
  simpa using hmem

/-- For `h ≠ 0`, `r > 0`, and `‖z‖ ≤ r`, `entireOrder h z` equals the multiplicity of `z` in
`(h : K⟦X⟧).zeroMultiset r K`. -/
theorem entireOrder_eq_count_zeroMultiset [DecidableEq K]
    {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0) {r : ℝ} (hr : 0 < r)
    {z : K} (hz : ‖z‖ ≤ r) :
    entireOrder h z = ((h : K⟦X⟧).zeroMultiset r K).count z := by
  have hc := ((isEntire_coe h).isRestricted r).order_taylor_eq_count_zeroMultiset hr
    (Subtype.coe_ne_coe.mpr hh) hz
  simp only [Algebra.algebraMap_self, PowerSeries.map_id, id_eq] at hc
  apply Nat.cast_injective (R := ℕ∞)
  rw [coe_entireOrder hh z, hc]

/-- For nonzero `h`, the finite set of points `z : K` with `‖z‖ ≤ r` and `0 < entireOrder h z`
equals `entireZeroFinset h r`. -/
theorem mem_entireZeroFinset_iff_order_pos {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0)
    {r : ℝ} (hr : 0 < r) {z : K} :
    z ∈ entireZeroFinset h r ↔ ‖z‖ ≤ r ∧ 0 < entireOrder h z := by
  rw [mem_entireZeroFinset_iff hh hr, entireOrder_pos_iff hh z]

/-- Monotonicity of `entireZeroFinset` in the radius. -/
theorem entireZeroFinset_subset_of_le {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) :
    entireZeroFinset h r ⊆ entireZeroFinset h s := by
  intro z hz
  rw [mem_entireZeroFinset_iff hh hr] at hz
  rw [mem_entireZeroFinset_iff hh (hr.trans_le hrs)]
  exact ⟨hz.1.trans hrs, hz.2⟩

/-- Exact logarithmic zero-sum formula for `entireWeightedValence`: for any weight `w` with
`w 0 = 0`, nonzero entire series `h`, and `r > 0`,
`N_w(r, 1/h) = w(ord_0(h)) * log r + ∑_{0 < ‖z‖ ≤ r} w(ord_z(h)) * log (r / ‖z‖)`. -/
theorem entireWeightedValence_eq_sum {w : ℕ → ℕ} (hw0 : w 0 = 0)
    {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0) {r : ℝ} (hr : 0 < r) :
    entireWeightedValence w h r =
      (w (entireOrder h 0) : ℝ) * Real.log r +
        ∑ z ∈ (entireZeroFinset h r).filter (fun z ↦ 0 < ‖z‖),
          (w (entireOrder h z) : ℝ) * Real.log (r / ‖z‖) := by
  classical
  rw [entireWeightedValence, ite_eq_left hr, entireWeightedCount_zero w hh]
  have hS : ∀ z ∈ entireZeroFinset h r, ‖z‖ ≤ r := fun z hz ↦
    ((mem_entireZeroFinset_iff hh hr).mp hz).1
  have hdiff : ∀ t, 0 < t → t ≤ r →
      (entireWeightedCount w h t : ℝ) - (w (entireOrder h 0) : ℝ) =
        ∑ z ∈ (entireZeroFinset h r).filter (fun z ↦ 0 < ‖z‖ ∧ ‖z‖ < t),
          (w (entireOrder h z) : ℝ) := by
    intro t ht htr
    rw [entireWeightedCount_pos w hh ht]
    have hfilt : (entireZeroFinset h t).filter (fun z ↦ ‖z‖ < t) =
        (entireZeroFinset h r).filter (fun z ↦ ‖z‖ < t) := by
      ext z
      simp only [Finset.mem_filter, mem_entireZeroFinset_iff hh ht, mem_entireZeroFinset_iff hh hr]
      constructor
      · rintro ⟨⟨_, hev⟩, hlt⟩
        exact ⟨⟨hlt.le.trans htr, hev⟩, hlt⟩
      · rintro ⟨⟨_, hev⟩, hlt⟩
        exact ⟨⟨hlt.le, hev⟩, hlt⟩
    rw [hfilt]
    by_cases h0 : (0 : K) ∈ entireZeroFinset h r
    · have h0lt : (0 : K) ∈ (entireZeroFinset h r).filter (fun z ↦ ‖z‖ < t) := by
        simp [h0, ht]
      have herase : ((entireZeroFinset h r).filter (fun z ↦ ‖z‖ < t)).erase 0 =
          (entireZeroFinset h r).filter (fun z ↦ 0 < ‖z‖ ∧ ‖z‖ < t) := by
        ext z
        simp only [Finset.mem_erase, Finset.mem_filter, norm_pos_iff]
        tauto
      rw [← Finset.add_sum_erase _ _ h0lt, herase, Nat.cast_add, add_sub_cancel_left]
      push_cast
      rfl
    · have hord0 : entireOrder h 0 = 0 := by
        by_contra hne
        exact h0 ((mem_entireZeroFinset_iff_order_pos hh hr).mpr
          ⟨by simp [hr.le], Nat.pos_of_ne_zero hne⟩)
      have hfilt0 : (entireZeroFinset h r).filter (fun z ↦ ‖z‖ < t) =
          (entireZeroFinset h r).filter (fun z ↦ 0 < ‖z‖ ∧ ‖z‖ < t) := by
        ext z
        simp only [Finset.mem_filter, norm_pos_iff]
        refine ⟨fun ⟨hz, hlt⟩ ↦ ⟨hz, ⟨fun hzeq ↦ h0 (hzeq ▸ hz), hlt⟩⟩,
          fun ⟨hz, ⟨_, hlt⟩⟩ ↦ ⟨hz, hlt⟩⟩
      rw [hord0, hw0, Nat.cast_zero, sub_zero, hfilt0]
      push_cast
      rfl
  have hint_eq : ∫ t in (0 : ℝ)..r,
      ((entireWeightedCount w h t : ℝ) - (w (entireOrder h 0) : ℝ)) / t =
      ∫ t in (0 : ℝ)..r,
        (∑ z ∈ (entireZeroFinset h r).filter (fun z ↦ 0 < ‖z‖ ∧ ‖z‖ < t),
          (w (entireOrder h z) : ℝ)) / t := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le hr.le] at ht
    rw [hdiff t ht.1 ht.2]
  rw [hint_eq]
  refine weighted_valence_integral_eq_sum (entireZeroFinset h r) (fun z ↦ w (entireOrder h z))
    hr hS fun t _ _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_filter]

/-- Exact logarithmic zero-sum formula for `entireValence h r`. -/
theorem entireValence_eq_sum {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0) {r : ℝ}
    (hr : 0 < r) :
    entireValence h r =
      (entireOrder h 0 : ℝ) * Real.log r +
        ∑ z ∈ (entireZeroFinset h r).filter (fun z ↦ 0 < ‖z‖),
          (entireOrder h z : ℝ) * Real.log (r / ‖z‖) :=
  entireWeightedValence_eq_sum rfl hh hr

/-- Exact logarithmic zero-sum formula for `entireReducedValence h r`. -/
theorem entireReducedValence_eq_sum {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0) {r : ℝ}
    (hr : 0 < r) :
    entireReducedValence h r =
      ((if entireOrder h 0 = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) * Real.log r +
        ∑ z ∈ (entireZeroFinset h r).filter (fun z ↦ 0 < ‖z‖),
          Real.log (r / ‖z‖) := by
  rw [entireReducedValence_def, entireWeightedValence_eq_sum (by simp) hh hr]
  congr 1
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hzpos : 0 < entireOrder h z :=
    ((mem_entireZeroFinset_iff_order_pos hh hr).mp (Finset.mem_filter.mp hz).1).2
  simp [hzpos.ne']

/-- Evaluating `entireWeightedValence` on any finite superset `S` of `entireZeroFinset h r` lying in
the closed disc `‖z‖ ≤ r`. -/
theorem entireWeightedValence_eq_sum_of_subset {w : ℕ → ℕ} (hw0 : w 0 = 0)
    {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0) {r : ℝ} (hr : 0 < r)
    {S : Finset K} (hsub : entireZeroFinset h r ⊆ S) (hSr : ∀ z ∈ S, ‖z‖ ≤ r) :
    entireWeightedValence w h r =
      (w (entireOrder h 0) : ℝ) * Real.log r +
        ∑ z ∈ S.filter (fun z ↦ 0 < ‖z‖),
          (w (entireOrder h z) : ℝ) * Real.log (r / ‖z‖) := by
  classical
  rw [entireWeightedValence_eq_sum hw0 hh hr]
  congr 1
  refine Finset.sum_subset (Finset.filter_subset_filter _ hsub) fun z hzS hzn ↦ ?_
  have hzS' : z ∈ S := (Finset.mem_filter.mp hzS).1
  have hzpos : 0 < ‖z‖ := (Finset.mem_filter.mp hzS).2
  have hnotmem : z ∉ entireZeroFinset h r := fun hm ↦ hzn (Finset.mem_filter.mpr ⟨hm, hzpos⟩)
  have hord0 : entireOrder h z = 0 := by
    by_contra hne
    exact hnotmem ((mem_entireZeroFinset_iff_order_pos hh hr).mpr
      ⟨hSr z hzS', Nat.pos_of_ne_zero hne⟩)
  simp [hord0, hw0]

/-- `entireWeightedValence` of a constant entire series is `0`. -/
theorem entireWeightedValence_C {w : ℕ → ℕ} (hw0 : w 0 = 0) (c : K) (r : ℝ) :
    entireWeightedValence w
      ⟨PowerSeries.C c, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C c)⟩ r = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · have h0 : (⟨PowerSeries.C (0 : K),
        PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C 0)⟩ :
        PowerSeries.IsEntire.subring K) = 0 := Subtype.ext (map_zero PowerSeries.C)
    rw [h0, entireWeightedValence_of_zero]
  · rcases le_or_gt r 0 with hr | hr
    · exact entireWeightedValence_of_nonpos w _ hr
    · have hh : (⟨PowerSeries.C c,
          PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C c)⟩ :
          PowerSeries.IsEntire.subring K) ≠ 0 := by
        intro h0
        have hv := congrArg Subtype.val h0
        rw [ZeroMemClass.coe_zero, ← map_zero PowerSeries.C] at hv
        exact hc (PowerSeries.C_injective hv)
      rw [entireWeightedValence_eq_sum hw0 hh hr, entireOrder_algebraMap, hw0, Nat.cast_zero,
        zero_mul, zero_add]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      simp [entireOrder_algebraMap, hw0]

/-- Additivity of `entireValence` on products of nonzero entire series. -/
theorem entireValence_mul {h₁ h₂ : PowerSeries.IsEntire.subring K} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (r : ℝ) : entireValence (h₁ * h₂) r = entireValence h₁ r + entireValence h₂ r := by
  classical
  rcases le_or_gt r 0 with hr | hr
  · simp [entireValence_def, entireWeightedValence_of_nonpos _ _ hr]
  · set S := entireZeroFinset h₁ r ∪ entireZeroFinset h₂ r
    have hSr : ∀ z ∈ S, ‖z‖ ≤ r := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · exact ((mem_entireZeroFinset_iff hh₁ hr).mp h).1
      · exact ((mem_entireZeroFinset_iff hh₂ hr).mp h).1
    have hsub12 : entireZeroFinset (h₁ * h₂) r ⊆ S := by
      intro z hz
      rw [mem_entireZeroFinset_iff (mul_ne_zero hh₁ hh₂) hr, Subring.coe_mul,
        (isEntire_coe h₁).evalAt_mul (isEntire_coe h₂), mul_eq_zero] at hz
      rcases hz.2 with h | h
      · exact Finset.mem_union_left _ ((mem_entireZeroFinset_iff hh₁ hr).mpr ⟨hz.1, h⟩)
      · exact Finset.mem_union_right _ ((mem_entireZeroFinset_iff hh₂ hr).mpr ⟨hz.1, h⟩)
    rw [entireValence_def, entireValence_def, entireValence_def,
      entireWeightedValence_eq_sum_of_subset rfl (mul_ne_zero hh₁ hh₂) hr hsub12 hSr,
      entireWeightedValence_eq_sum_of_subset rfl hh₁ hr Finset.subset_union_left hSr,
      entireWeightedValence_eq_sum_of_subset rfl hh₂ hr Finset.subset_union_right hSr]
    simp only [id_eq, entireOrder_mul hh₁ hh₂, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    ring

/-- Scaling an entire series by a nonzero constant does not change `entireWeightedValence`. -/
theorem entireWeightedValence_C_mul {w : ℕ → ℕ} (hw0 : w 0 = 0) {c : K} (hc : c ≠ 0)
    (h : PowerSeries.IsEntire.subring K) (r : ℝ) :
    entireWeightedValence w
      (⟨PowerSeries.C c,
        PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C c)⟩ * h) r =
      entireWeightedValence w h r := by
  classical
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  rcases le_or_gt r 0 with hr | hr
  · simp [entireWeightedValence_of_nonpos _ _ hr]
  have hcsub : (⟨PowerSeries.C c,
      PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C c)⟩ :
      PowerSeries.IsEntire.subring K) ≠ 0 := by
    intro h0
    have hv := congrArg Subtype.val h0
    rw [ZeroMemClass.coe_zero, ← map_zero PowerSeries.C] at hv
    exact hc (PowerSeries.C_injective hv)
  have hord : ∀ z : K,
      entireOrder (⟨PowerSeries.C c,
        PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C c)⟩ * h) z =
        entireOrder h z := fun z ↦ by
    rw [entireOrder_mul hcsub hh z, entireOrder_algebraMap, zero_add]
  have hfin : entireZeroFinset (⟨PowerSeries.C c,
      PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C c)⟩ * h) r =
      entireZeroFinset h r := by
    ext z
    rw [mem_entireZeroFinset_iff_order_pos (mul_ne_zero hcsub hh) hr,
      mem_entireZeroFinset_iff_order_pos hh hr, hord]
  rw [entireWeightedValence_eq_sum hw0 (mul_ne_zero hcsub hh) hr,
    entireWeightedValence_eq_sum hw0 hh hr, hfin]
  simp only [hord]

/-- Nonnegativity of `entireWeightedValence` for `r ≥ 1`. -/
theorem entireWeightedValence_nonneg {w : ℕ → ℕ} (hw0 : w 0 = 0)
    (h : PowerSeries.IsEntire.subring K) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ entireWeightedValence w h r := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · have hrpos : 0 < r := zero_lt_one.trans_le hr
    rw [entireWeightedValence_eq_sum hw0 hh hrpos]
    refine add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hr))
      (Finset.sum_nonneg fun z hz ↦ ?_)
    have hzS : z ∈ entireZeroFinset h r := (Finset.mem_filter.mp hz).1
    have hzpos : 0 < ‖z‖ := (Finset.mem_filter.mp hz).2
    have hzle : ‖z‖ ≤ r := ((mem_entireZeroFinset_iff hh hrpos).mp hzS).1
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg ((one_le_div hzpos).mpr hzle))

end EntireCounting

section MeromorphicCounting

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

/-- Weighted pole valence function `N_w(r, f)` of a meromorphic function `f` for a weight
`w : ℕ → ℕ` with `w 0 = 0`, defined via any common-zero-free representation `f = h / g` as
`entireWeightedValence w g r`. -/
noncomputable def weightedValence (w : ℕ → ℕ) (f : MeromorphicFun K) (r : ℝ) : ℝ :=
  entireWeightedValence w (exists_coprime_entire_rep f).choose_spec.choose r

/-- For any common-zero-free representation `f = h / g` (`g ≠ 0`), `weightedValence w f r` equals
`entireWeightedValence w g r` whenever `w 0 = 0`. -/
theorem weightedValence_of_coprime {w : ℕ → ℕ} (hw0 : w 0 = 0)
    {h g : PowerSeries.IsEntire.subring K} (hg : g ≠ 0) (hc : AreCoprimeEntire h g) (r : ℝ) :
    weightedValence w (ofEntire K h / ofEntire K g) r = entireWeightedValence w g r := by
  rw [weightedValence]
  have hspec := (exists_coprime_entire_rep (ofEntire K h / ofEntire K g)).choose_spec.choose_spec
  obtain ⟨u, hu, _, hg₁⟩ := coprime_entire_rep_unique hspec.1 hg hspec.2.1 hc hspec.2.2.symm
  rw [hg₁, entireWeightedValence_C_mul hw0 hu g r]

/-- At `r ≤ 0`, `weightedValence w f r = 0`. -/
@[simp]
theorem weightedValence_of_nonpos (w : ℕ → ℕ) (f : MeromorphicFun K) {r : ℝ} (hr : r ≤ 0) :
    weightedValence w f r = 0 :=
  entireWeightedValence_of_nonpos w _ hr

/-- For any `f : MeromorphicFun K`, the finite set of poles of `f` in the closed disc `‖z‖ ≤ r`. -/
noncomputable def poleFinset (f : MeromorphicFun K) (r : ℝ) : Finset K :=
  entireZeroFinset (exists_coprime_entire_rep f).choose_spec.choose r

omit [IsUltrametricDist K] [IsAlgClosed K] in
/-- For any common-zero-free representation `f = h / g` (`g ≠ 0`), `entireOrder g z = poleOrder f z`
(including the case `h = 0`, where `f = 0` and `g` is nowhere vanishing). -/
private theorem entireOrder_den_eq_poleOrder {h g : PowerSeries.IsEntire.subring K}
    (hg : g ≠ 0) (hc : AreCoprimeEntire h g) (z : K) :
    entireOrder g z = poleOrder (ofEntire K h / ofEntire K g) z := by
  rcases eq_or_ne h 0 with rfl | hh
  · have hg_ne : (g : K⟦X⟧).evalAt z ≠ 0 := by
      have h0 : ((0 : PowerSeries.IsEntire.subring K) : K⟦X⟧).evalAt z = 0 := by
        rw [ZeroMemClass.coe_zero, PowerSeries.evalAt_zero]
      exact ((areCoprimeEntire_def 0 g).mp hc z).resolve_left (not_not.mpr h0)
    rw [map_zero, zero_div, poleOrder_zero, (entireOrder_eq_zero_iff hg z).mpr hg_ne]
  · exact (poleOrder_of_coprime hh hg hc z).symm

/-- Membership in `poleFinset f r` for `r > 0`:
`z ∈ poleFinset f r ↔ ‖z‖ ≤ r ∧ 0 < poleOrder f z`. -/
theorem mem_poleFinset_iff (f : MeromorphicFun K) {r : ℝ} (hr : 0 < r) {z : K} :
    z ∈ poleFinset f r ↔ ‖z‖ ≤ r ∧ 0 < poleOrder f z := by
  rw [poleFinset]
  have hspec := (exists_coprime_entire_rep f).choose_spec.choose_spec
  rw [mem_entireZeroFinset_iff_order_pos hspec.1 hr,
    entireOrder_den_eq_poleOrder hspec.1 hspec.2.1 z, ← hspec.2.2]

/-- Exact logarithmic pole-sum formula for `weightedValence w f r` at `r > 0`. -/
theorem weightedValence_eq_sum {w : ℕ → ℕ} (hw0 : w 0 = 0) (f : MeromorphicFun K) {r : ℝ}
    (hr : 0 < r) :
    weightedValence w f r =
      (w (poleOrder f 0) : ℝ) * Real.log r +
        ∑ z ∈ (poleFinset f r).filter (fun z ↦ 0 < ‖z‖),
          (w (poleOrder f z) : ℝ) * Real.log (r / ‖z‖) := by
  rw [weightedValence, poleFinset]
  have hspec := (exists_coprime_entire_rep f).choose_spec.choose_spec
  rw [entireWeightedValence_eq_sum hw0 hspec.1 hr]
  have hord : ∀ z : K, entireOrder (exists_coprime_entire_rep f).choose_spec.choose z =
      poleOrder f z := fun z ↦ by
    rw [entireOrder_den_eq_poleOrder hspec.1 hspec.2.1 z, ← hspec.2.2]
  simp only [hord]

/-- Evaluating `weightedValence w f r` over any finite superset `S` of `poleFinset f r` inside
`‖z‖ ≤ r`. -/
theorem weightedValence_eq_sum_of_subset {w : ℕ → ℕ} (hw0 : w 0 = 0) (f : MeromorphicFun K) {r : ℝ}
    (hr : 0 < r) {S : Finset K} (hsub : poleFinset f r ⊆ S) (hSr : ∀ z ∈ S, ‖z‖ ≤ r) :
    weightedValence w f r =
      (w (poleOrder f 0) : ℝ) * Real.log r +
        ∑ z ∈ S.filter (fun z ↦ 0 < ‖z‖),
          (w (poleOrder f z) : ℝ) * Real.log (r / ‖z‖) := by
  classical
  rw [weightedValence_eq_sum hw0 f hr]
  congr 1
  refine Finset.sum_subset (Finset.filter_subset_filter _ hsub) fun z hzS hzn ↦ ?_
  have hzS' : z ∈ S := (Finset.mem_filter.mp hzS).1
  have hzpos : 0 < ‖z‖ := (Finset.mem_filter.mp hzS).2
  have hnotmem : z ∉ poleFinset f r := fun hm ↦ hzn (Finset.mem_filter.mpr ⟨hm, hzpos⟩)
  have hord0 : poleOrder f z = 0 := by
    by_contra hne
    exact hnotmem ((mem_poleFinset_iff f hr).mpr ⟨hSr z hzS', Nat.pos_of_ne_zero hne⟩)
  simp [hord0, hw0]

/-- Nonnegativity of `weightedValence` for `r ≥ 1`. -/
theorem weightedValence_nonneg {w : ℕ → ℕ} (hw0 : w 0 = 0) (f : MeromorphicFun K) {r : ℝ}
    (hr : 1 ≤ r) : 0 ≤ weightedValence w f r :=
  entireWeightedValence_nonneg hw0 _ hr

/-- Pointwise linear comparison principle for weighted pole valences: if
`c₁ * w₁(ord_z⁻(f₁)) ≤ c₂ * w₂(ord_z⁻(f₂))` at every `z : K`, then
`c₁ * weightedValence w₁ f₁ r ≤ c₂ * weightedValence w₂ f₂ r` for every `r ≥ 1`. -/
theorem weightedValence_le_of_pointwise {w₁ w₂ : ℕ → ℕ} (hw₁ : w₁ 0 = 0) (hw₂ : w₂ 0 = 0)
    {f₁ f₂ : MeromorphicFun K} {c₁ c₂ : ℝ}
    (hle : ∀ z : K, c₁ * (w₁ (poleOrder f₁ z) : ℝ) ≤ c₂ * (w₂ (poleOrder f₂ z) : ℝ))
    {r : ℝ} (hr : 1 ≤ r) :
    c₁ * weightedValence w₁ f₁ r ≤ c₂ * weightedValence w₂ f₂ r := by
  classical
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  set S := poleFinset f₁ r ∪ poleFinset f₂ r
  have hSr : ∀ z ∈ S, ‖z‖ ≤ r := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · exact ((mem_poleFinset_iff f₁ hrpos).mp h).1
    · exact ((mem_poleFinset_iff f₂ hrpos).mp h).1
  rw [weightedValence_eq_sum_of_subset hw₁ f₁ hrpos Finset.subset_union_left hSr,
    weightedValence_eq_sum_of_subset hw₂ f₂ hrpos Finset.subset_union_right hSr,
    mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add ?_ (Finset.sum_le_sum fun z hz ↦ ?_)
  · rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle 0) (Real.log_nonneg hr)
  · have hzpos : 0 < ‖z‖ := (Finset.mem_filter.mp hz).2
    have hzle : ‖z‖ ≤ r := hSr z (Finset.mem_filter.mp hz).1
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hle z) (Real.log_nonneg ((one_le_div hzpos).mpr hzle))

/-- Pointwise finite-sum linear comparison principle for weighted pole valences: if
`∑ i ∈ s, a i * wᵢ (poleOrder (u i) z) ≤ ∑ j ∈ t, b j * vⱼ (poleOrder (f j) z)` for all `z : K`,
then the same inequality holds for weighted valences at every `r ≥ 1`. -/
theorem sum_weightedValence_le_of_pointwise {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (a : ι → ℝ) (w : ι → ℕ → ℕ) (u : ι → MeromorphicFun K)
    (b : κ → ℝ) (v : κ → ℕ → ℕ) (f : κ → MeromorphicFun K)
    (hw0 : ∀ i ∈ s, w i 0 = 0) (hv0 : ∀ j ∈ t, v j 0 = 0)
    (hle : ∀ z : K,
      ∑ i ∈ s, a i * (w i (poleOrder (u i) z) : ℝ) ≤
        ∑ j ∈ t, b j * (v j (poleOrder (f j) z) : ℝ))
    {r : ℝ} (hr : 1 ≤ r) :
    ∑ i ∈ s, a i * weightedValence (w i) (u i) r ≤
      ∑ j ∈ t, b j * weightedValence (v j) (f j) r := by
  classical
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  set S : Finset K := s.biUnion (fun i ↦ poleFinset (u i) r) ∪
    t.biUnion (fun j ↦ poleFinset (f j) r)
  have hSr : ∀ z ∈ S, ‖z‖ ≤ r := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
      exact ((mem_poleFinset_iff (u i) hrpos).mp hi).1
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
      exact ((mem_poleFinset_iff (f j) hrpos).mp hj).1
  have hL : ∑ i ∈ s, a i * weightedValence (w i) (u i) r =
      (∑ i ∈ s, a i * (w i (poleOrder (u i) 0) : ℝ)) * Real.log r +
        ∑ z ∈ S.filter (fun z ↦ 0 < ‖z‖),
          (∑ i ∈ s, a i * (w i (poleOrder (u i) z) : ℝ)) * Real.log (r / ‖z‖) := by
    have hterm : ∀ i ∈ s, a i * weightedValence (w i) (u i) r =
        (a i * (w i (poleOrder (u i) 0) : ℝ)) * Real.log r +
          ∑ z ∈ S.filter (fun z ↦ 0 < ‖z‖),
            (a i * (w i (poleOrder (u i) z) : ℝ)) * Real.log (r / ‖z‖) := by
      intro i hi
      have hsub : poleFinset (u i) r ⊆ S :=
        (Finset.subset_biUnion_of_mem (fun x ↦ poleFinset (u x) r) hi).trans
          Finset.subset_union_left
      rw [weightedValence_eq_sum_of_subset (hw0 i hi) (u i) hrpos hsub hSr, mul_add,
        ← mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ by rw [← Finset.sum_mul]
  have hR : ∑ j ∈ t, b j * weightedValence (v j) (f j) r =
      (∑ j ∈ t, b j * (v j (poleOrder (f j) 0) : ℝ)) * Real.log r +
        ∑ z ∈ S.filter (fun z ↦ 0 < ‖z‖),
          (∑ j ∈ t, b j * (v j (poleOrder (f j) z) : ℝ)) * Real.log (r / ‖z‖) := by
    have hterm : ∀ j ∈ t, b j * weightedValence (v j) (f j) r =
        (b j * (v j (poleOrder (f j) 0) : ℝ)) * Real.log r +
          ∑ z ∈ S.filter (fun z ↦ 0 < ‖z‖),
            (b j * (v j (poleOrder (f j) z) : ℝ)) * Real.log (r / ‖z‖) := by
      intro j hj
      have hsub : poleFinset (f j) r ⊆ S :=
        (Finset.subset_biUnion_of_mem (fun x ↦ poleFinset (f x) r) hj).trans
          Finset.subset_union_right
      rw [weightedValence_eq_sum_of_subset (hv0 j hj) (f j) hrpos hsub hSr, mul_add,
        ← mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun z _ ↦ by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ by rw [← Finset.sum_mul]
  rw [hL, hR]
  refine add_le_add (mul_le_mul_of_nonneg_right (hle 0) (Real.log_nonneg hr))
    (Finset.sum_le_sum fun z hz ↦ ?_)
  have hzpos : 0 < ‖z‖ := (Finset.mem_filter.mp hz).2
  have hzle : ‖z‖ ≤ r := hSr z (Finset.mem_filter.mp hz).1
  exact mul_le_mul_of_nonneg_right (hle z) (Real.log_nonneg ((one_le_div hzpos).mpr hzle))

/-- Pole valence function `N(r, f)` of a meromorphic function `f`. -/
noncomputable def valence (f : MeromorphicFun K) (r : ℝ) : ℝ :=
  weightedValence id f r

/-- Reduced pole valence function `\overline{N}(r, f)` of a meromorphic function `f`. -/
noncomputable def reducedValence (f : MeromorphicFun K) (r : ℝ) : ℝ :=
  weightedValence (fun m ↦ if m = 0 then 0 else 1) f r

/-- Unfolding of `valence`. -/
theorem valence_def (f : MeromorphicFun K) (r : ℝ) :
    valence f r = weightedValence id f r := by
  rw [valence]

/-- Unfolding of `reducedValence`. -/
theorem reducedValence_def (f : MeromorphicFun K) (r : ℝ) :
    reducedValence f r = weightedValence (fun m ↦ if m = 0 then 0 else 1) f r := by
  rw [reducedValence]

/-- `valence f r = entireValence g r` for any common-zero-free representation `f = h / g`. -/
theorem valence_of_coprime {h g : PowerSeries.IsEntire.subring K} (hg : g ≠ 0)
    (hc : AreCoprimeEntire h g) (r : ℝ) :
    valence (ofEntire K h / ofEntire K g) r = entireValence g r :=
  weightedValence_of_coprime rfl hg hc r

/-- `valence (ofEntire h / ofEntire g)⁻¹ r = entireValence h r` for coprime `h, g` with `h ≠ 0`. -/
theorem valence_inv_of_coprime {h g : PowerSeries.IsEntire.subring K} (hh : h ≠ 0)
    (hc : AreCoprimeEntire h g) (r : ℝ) :
    valence (ofEntire K h / ofEntire K g)⁻¹ r = entireValence h r := by
  have hinv : (ofEntire K h / ofEntire K g)⁻¹ = ofEntire K g / ofEntire K h := inv_div _ _
  have hc' : AreCoprimeEntire g h :=
    (areCoprimeEntire_def g h).mpr fun z ↦ ((areCoprimeEntire_def h g).mp hc z).symm
  rw [hinv, valence_of_coprime hh hc' r]

/-- `valence` of an entire function is `0`. -/
@[simp]
theorem valence_ofEntire (h : PowerSeries.IsEntire.subring K) (r : ℝ) :
    valence (ofEntire K h) r = 0 := by
  have h1 : ofEntire K h = ofEntire K h / ofEntire K 1 := by simp
  have hc : AreCoprimeEntire h 1 :=
    (areCoprimeEntire_def h 1).mpr fun z ↦ Or.inr (by simp)
  rw [h1, valence_of_coprime one_ne_zero hc r]
  have h1C : (1 : PowerSeries.IsEntire.subring K) =
      ⟨PowerSeries.C 1, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C 1)⟩ :=
    Subtype.ext (map_one PowerSeries.C).symm
  rw [entireValence_def, h1C, entireWeightedValence_C rfl 1 r]

/-- `reducedValence` of an entire function is `0`. -/
@[simp]
theorem reducedValence_ofEntire (h : PowerSeries.IsEntire.subring K) (r : ℝ) :
    reducedValence (ofEntire K h) r = 0 := by
  have h1 : ofEntire K h = ofEntire K h / ofEntire K 1 := by simp
  have hc : AreCoprimeEntire h 1 :=
    (areCoprimeEntire_def h 1).mpr fun z ↦ Or.inr (by simp)
  rw [h1, reducedValence_def, weightedValence_of_coprime (by simp) one_ne_zero hc r]
  have h1C : (1 : PowerSeries.IsEntire.subring K) =
      ⟨PowerSeries.C 1, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C 1)⟩ :=
    Subtype.ext (map_one PowerSeries.C).symm
  rw [h1C, entireWeightedValence_C (by simp) 1 r]

@[simp]
theorem valence_zero (r : ℝ) : valence (0 : MeromorphicFun K) r = 0 := by
  simpa using valence_ofEntire (0 : PowerSeries.IsEntire.subring K) r

@[simp]
theorem valence_one (r : ℝ) : valence (1 : MeromorphicFun K) r = 0 := by
  simpa using valence_ofEntire (1 : PowerSeries.IsEntire.subring K) r

@[simp]
theorem valence_algebraMap (c : K) (r : ℝ) :
    valence (algebraMap K (MeromorphicFun K) c) r = 0 := by
  rw [algebraMap_eq_ofEntire, valence_ofEntire]

@[simp]
theorem reducedValence_zero (r : ℝ) : reducedValence (0 : MeromorphicFun K) r = 0 := by
  simpa using reducedValence_ofEntire (0 : PowerSeries.IsEntire.subring K) r

@[simp]
theorem reducedValence_one (r : ℝ) : reducedValence (1 : MeromorphicFun K) r = 0 := by
  simpa using reducedValence_ofEntire (1 : PowerSeries.IsEntire.subring K) r

@[simp]
theorem reducedValence_algebraMap (c : K) (r : ℝ) :
    reducedValence (algebraMap K (MeromorphicFun K) c) r = 0 := by
  rw [algebraMap_eq_ofEntire, reducedValence_ofEntire]

/-- Negation preserves `weightedValence`. -/
@[simp]
theorem weightedValence_neg {w : ℕ → ℕ} (hw0 : w 0 = 0) (f : MeromorphicFun K) (r : ℝ) :
    weightedValence w (-f) r = weightedValence w f r := by
  obtain ⟨h, g, hg, hc, rfl⟩ := exists_coprime_entire_rep f
  have hneg : -(ofEntire K h / ofEntire K g) = ofEntire K (-h) / ofEntire K g := by
    rw [map_neg]; ring
  have hc' : AreCoprimeEntire (-h) g := by
    rw [areCoprimeEntire_def]
    intro z
    rcases (areCoprimeEntire_def h g).mp hc z with h1 | h2
    · left
      have hneg_eval : ((-h : PowerSeries.IsEntire.subring K) : K⟦X⟧).evalAt z =
          -((h : K⟦X⟧).evalAt z) := by
        change (-(h : K⟦X⟧)).evalAt z = -((h : K⟦X⟧).evalAt z)
        rw [← neg_one_smul K (h : K⟦X⟧), (isEntire_coe h).evalAt_smul (-1) z, neg_one_smul]
      rw [hneg_eval, neg_ne_zero]
      exact h1
    · exact Or.inr h2
  rw [hneg, weightedValence_of_coprime hw0 hg hc' r, weightedValence_of_coprime hw0 hg hc r]

@[simp]
theorem valence_neg (f : MeromorphicFun K) (r : ℝ) : valence (-f) r = valence f r :=
  weightedValence_neg rfl f r

@[simp]
theorem reducedValence_neg (f : MeromorphicFun K) (r : ℝ) :
    reducedValence (-f) r = reducedValence f r :=
  weightedValence_neg (by simp) f r

/-- Nonnegativity of `valence` and `reducedValence` for `r ≥ 1`. -/
theorem valence_nonneg (f : MeromorphicFun K) {r : ℝ} (hr : 1 ≤ r) : 0 ≤ valence f r :=
  weightedValence_nonneg rfl f hr

theorem reducedValence_nonneg (f : MeromorphicFun K) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ reducedValence f r :=
  weightedValence_nonneg (by simp) f hr

/-- `\overline{N}(r, f) ≤ N(r, f)` for all `r ≥ 1`. -/
theorem reducedValence_le_valence (f : MeromorphicFun K) {r : ℝ} (hr : 1 ≤ r) :
    reducedValence f r ≤ valence f r := by
  rw [reducedValence_def, valence_def]
  simpa using weightedValence_le_of_pointwise (c₁ := 1) (c₂ := 1) (by simp) rfl
    (f₁ := f) (f₂ := f) (fun z ↦ by
      simp only [one_mul, id_eq]
      split_ifs with h
      · simp
      · exact_mod_cast Nat.one_le_iff_ne_zero.mpr h) hr

/-- `N(r, f + g) ≤ N(r, f) + N(r, g)` for `r ≥ 1`. -/
theorem valence_add_le (f g : MeromorphicFun K) {r : ℝ} (hr : 1 ≤ r) :
    valence (f + g) r ≤ valence f r + valence g r := by
  have h := sum_weightedValence_le_of_pointwise
    (s := ({0} : Finset (Fin 1))) (t := (Finset.univ : Finset (Fin 2)))
    (a := fun _ ↦ 1) (w := fun _ ↦ id) (u := fun _ ↦ f + g)
    (b := fun _ ↦ 1) (v := fun _ ↦ id) (f := ![f, g])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun z ↦ by
      simp only [Finset.sum_singleton, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, id_eq]
      have hle := poleOrder_add_le_max f g z
      exact_mod_cast hle.trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))) hr
  simpa [valence_def, Fin.sum_univ_two] using h

/-- `N(r, f - g) ≤ N(r, f) + N(r, g)` for `r ≥ 1`. -/
theorem valence_sub_le (f g : MeromorphicFun K) {r : ℝ} (hr : 1 ≤ r) :
    valence (f - g) r ≤ valence f r + valence g r := by
  rw [sub_eq_add_neg]
  simpa using valence_add_le f (-g) hr

/-- `N(r, f * g) ≤ N(r, f) + N(r, g)` for `r ≥ 1`. -/
theorem valence_mul_le (f g : MeromorphicFun K) {r : ℝ} (hr : 1 ≤ r) :
    valence (f * g) r ≤ valence f r + valence g r := by
  have h := sum_weightedValence_le_of_pointwise
    (s := ({0} : Finset (Fin 1))) (t := (Finset.univ : Finset (Fin 2)))
    (a := fun _ ↦ 1) (w := fun _ ↦ id) (u := fun _ ↦ f * g)
    (b := fun _ ↦ 1) (v := fun _ ↦ id) (f := ![f, g])
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun z ↦ by
      simp only [Finset.sum_singleton, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, one_mul, id_eq]
      exact_mod_cast poleOrder_mul_le f g z) hr
  simpa [valence_def, Fin.sum_univ_two] using h

/-- `N(r, f / g) ≤ N(r, f) + N(r, g⁻¹)` for `r ≥ 1`. -/
theorem valence_div_le (f g : MeromorphicFun K) {r : ℝ} (hr : 1 ≤ r) :
    valence (f / g) r ≤ valence f r + valence g⁻¹ r := by
  rw [div_eq_mul_inv]
  exact valence_mul_le f g⁻¹ hr

/-- `N(r, f) = N(r, f - c)` for any constant `c : K` and any `r : ℝ`. -/
theorem valence_sub_algebraMap (f : MeromorphicFun K) (c : K) (r : ℝ) :
    valence (f - algebraMap K (MeromorphicFun K) c) r = valence f r := by
  obtain ⟨h, g, hg, hc, rfl⟩ := exists_coprime_entire_rep f
  let cSub : PowerSeries.IsEntire.subring K :=
    ⟨PowerSeries.C c, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C c)⟩
  have hsub : ofEntire K h / ofEntire K g - algebraMap K (MeromorphicFun K) c =
      ofEntire K (h - cSub * g) / ofEntire K g := by
    have hg' : ofEntire K g ≠ 0 := by simpa using hg
    rw [algebraMap_eq_ofEntire, map_sub, map_mul]
    field_simp
    rfl
  have hc' : AreCoprimeEntire (h - cSub * g) g := by
    rw [areCoprimeEntire_def]
    intro z
    rcases (areCoprimeEntire_def h g).mp hc z with h1 | h2
    · by_cases hgz : (g : K⟦X⟧).evalAt z = 0
      · left
        have heval : ((h - cSub * g : PowerSeries.IsEntire.subring K) : K⟦X⟧).evalAt z =
            (h : K⟦X⟧).evalAt z := by
          have := map_sub (PowerSeries.IsEntire.evalAtHom K z) h (cSub * g)
          rw [map_mul] at this
          simp only [PowerSeries.IsEntire.evalAtHom_apply] at this
          rw [this, hgz, mul_zero, sub_zero]
        rwa [heval]
      · exact Or.inr hgz
    · exact Or.inr h2
  rw [hsub, valence_of_coprime hg hc' r, valence_of_coprime hg hc r]

/-- For nonzero `f, g` and any `r : ℝ`,
`N(r, 1/(f * g)) - N(r, f * g) = (N(r, 1/f) - N(r, f)) + (N(r, 1/g) - N(r, g))`. -/
theorem valence_inv_sub_valence_mul {f g : MeromorphicFun K} (hf : f ≠ 0) (hg : g ≠ 0) (r : ℝ) :
    valence (f * g)⁻¹ r - valence (f * g) r =
      (valence f⁻¹ r - valence f r) + (valence g⁻¹ r - valence g r) := by
  obtain ⟨h₁, g₁, hg₁, hc₁, rfl⟩ := exists_coprime_entire_rep f
  obtain ⟨h₂, g₂, hg₂, hc₂, rfl⟩ := exists_coprime_entire_rep g
  have hh₁ : h₁ ≠ 0 := by rintro rfl; exact hf (by simp)
  have hh₂ : h₂ ≠ 0 := by rintro rfl; exact hg (by simp)
  obtain ⟨h₃, g₃, hg₃, hc₃, hrep⟩ := exists_coprime_entire_rep
    ((ofEntire K h₁ / ofEntire K g₁) * (ofEntire K h₂ / ofEntire K g₂))
  have hh₃ : h₃ ≠ 0 := by
    rintro rfl
    exact mul_ne_zero hf hg (by rw [hrep]; simp)
  have hcross : h₁ * h₂ * g₃ = h₃ * (g₁ * g₂) := by
    apply ofEntire_injective
    have hg₁' : ofEntire K g₁ ≠ 0 := by simpa using hg₁
    have hg₂' : ofEntire K g₂ ≠ 0 := by simpa using hg₂
    have hg₃' : ofEntire K g₃ ≠ 0 := by simpa using hg₃
    simp only [map_mul]
    have hmul : (ofEntire K h₁ * ofEntire K h₂) / (ofEntire K g₁ * ofEntire K g₂) =
        ofEntire K h₃ / ofEntire K g₃ := by
      calc (ofEntire K h₁ * ofEntire K h₂) / (ofEntire K g₁ * ofEntire K g₂)
          = (ofEntire K h₁ / ofEntire K g₁) * (ofEntire K h₂ / ofEntire K g₂) := by ring
        _ = ofEntire K h₃ / ofEntire K g₃ := hrep
    rw [div_eq_div_iff (mul_ne_zero hg₁' hg₂') hg₃'] at hmul
    exact hmul
  have hval := congrArg (fun u ↦ entireValence u r) hcross
  rw [entireValence_mul (mul_ne_zero hh₁ hh₂) hg₃ r, entireValence_mul hh₁ hh₂ r,
    entireValence_mul hh₃ (mul_ne_zero hg₁ hg₂) r, entireValence_mul hg₁ hg₂ r] at hval
  rw [hrep, valence_inv_of_coprime hh₃ hc₃ r, valence_of_coprime hg₃ hc₃ r,
    valence_inv_of_coprime hh₁ hc₁ r, valence_of_coprime hg₁ hc₁ r,
    valence_inv_of_coprime hh₂ hc₂ r, valence_of_coprime hg₂ hc₂ r]
  linarith

end MeromorphicCounting

section TargetWeights

/-- Weight `m ↦ if 0 < m ∧ m ≤ k then 1 else 0` for reduced counting truncated at multiplicity
at most `k : ℕ∞`. -/
def truncLEWeight (k : ℕ∞) (m : ℕ) : ℕ :=
  if 0 < m ∧ (m : ℕ∞) ≤ k then 1 else 0

/-- Weight `m ↦ if k < m then 1 else 0` for reduced counting of points with multiplicity
strictly greater than `k : ℕ∞` (i.e. at least `k + 1`). -/
def truncGTWeight (k : ℕ∞) (m : ℕ) : ℕ :=
  if k < (m : ℕ∞) then 1 else 0

/-- Weight `m ↦ if k < m then m else 0` for full-multiplicity counting of points with multiplicity
strictly greater than `k : ℕ∞` (i.e. at least `k + 1`). -/
def fullGTWeight (k : ℕ∞) (m : ℕ) : ℕ :=
  if k < (m : ℕ∞) then m else 0

/-- Weight `m ↦ if m ≤ k then m else 0` for full-multiplicity counting of points with multiplicity
at most `k : ℕ∞`. -/
def fullLEWeight (k : ℕ∞) (m : ℕ) : ℕ :=
  if (m : ℕ∞) ≤ k then m else 0

@[simp] theorem truncLEWeight_zero (k : ℕ∞) : truncLEWeight k 0 = 0 := by simp [truncLEWeight]

@[simp] theorem truncGTWeight_zero (k : ℕ∞) : truncGTWeight k 0 = 0 := by simp [truncGTWeight]

@[simp] theorem fullGTWeight_zero (k : ℕ∞) : fullGTWeight k 0 = 0 := by simp [fullGTWeight]

@[simp] theorem fullLEWeight_zero (k : ℕ∞) : fullLEWeight k 0 = 0 := by simp [fullLEWeight]

theorem truncLEWeight_def (k : ℕ∞) (m : ℕ) :
    truncLEWeight k m = if 0 < m ∧ (m : ℕ∞) ≤ k then 1 else 0 := by
  rw [truncLEWeight]

theorem truncGTWeight_def (k : ℕ∞) (m : ℕ) :
    truncGTWeight k m = if k < (m : ℕ∞) then 1 else 0 := by
  rw [truncGTWeight]

theorem fullGTWeight_def (k : ℕ∞) (m : ℕ) :
    fullGTWeight k m = if k < (m : ℕ∞) then m else 0 := by
  rw [fullGTWeight]

theorem fullLEWeight_def (k : ℕ∞) (m : ℕ) :
    fullLEWeight k m = if (m : ℕ∞) ≤ k then m else 0 := by
  rw [fullLEWeight]

theorem truncLEWeight_le_one (k : ℕ∞) (m : ℕ) : truncLEWeight k m ≤ 1 := by
  rw [truncLEWeight_def]
  split_ifs <;> omega

theorem truncGTWeight_le_one (k : ℕ∞) (m : ℕ) : truncGTWeight k m ≤ 1 := by
  rw [truncGTWeight_def]
  split_ifs <;> omega

@[simp]
theorem truncGTWeight_top (m : ℕ) : truncGTWeight ⊤ m = 0 := by
  simp [truncGTWeight]

@[simp]
theorem fullGTWeight_top (m : ℕ) : fullGTWeight ⊤ m = 0 := by
  simp [fullGTWeight]

@[simp]
theorem truncLEWeight_top (m : ℕ) : truncLEWeight ⊤ m = if m = 0 then 0 else 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [truncLEWeight]
  · simp [truncLEWeight, hm, Nat.pos_of_ne_zero hm]

variable {K : Type*} [NormedField K]

/-- The meromorphic function whose poles represent the `a`-points of `f`: `f` when `a = ⊤` (`∞`),
and `(f - u)⁻¹` when `a = (u : WithTop (MeromorphicFun K))`. -/
noncomputable def targetRecip (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K)) :
    MeromorphicFun K :=
  match a with
  | ⊤ => f
  | (u : MeromorphicFun K) => (f - u)⁻¹

@[simp]
theorem targetRecip_top (f : MeromorphicFun K) : targetRecip f ⊤ = f := by
  rw [targetRecip.eq_def]

@[simp]
theorem targetRecip_coe (f u : MeromorphicFun K) : targetRecip f (u : WithTop _) = (f - u)⁻¹ := by
  rw [targetRecip.eq_def]

/-- The set `\overline{E}(a, k, f)` of distinct `a`-points of `f` (poles of `f` when `a = ⊤`,
zeros of `f - u` when `a = u`) having multiplicity at most `k : ℕ∞`. -/
def targetZeroSet [CompleteSpace K] (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (k : ℕ∞) : Set K :=
  {z : K | 0 < poleOrder (targetRecip f a) z ∧ (poleOrder (targetRecip f a) z : ℕ∞) ≤ k}

/-- Unfolding of `targetZeroSet`. -/
theorem mem_targetZeroSet_iff [CompleteSpace K] {f : MeromorphicFun K}
    {a : WithTop (MeromorphicFun K)} {k : ℕ∞} {z : K} :
    z ∈ targetZeroSet f a k ↔
      0 < poleOrder (targetRecip f a) z ∧ (poleOrder (targetRecip f a) z : ℕ∞) ≤ k := by
  rw [targetZeroSet]; rfl

/-- At `k = ⊤`, `targetZeroSet f a ⊤` is the set of all distinct `a`-points of `f` (ignoring
multiplicities). -/
@[simp]
theorem mem_targetZeroSet_top_iff [CompleteSpace K] {f : MeromorphicFun K}
    {a : WithTop (MeromorphicFun K)} {z : K} :
    z ∈ targetZeroSet f a ⊤ ↔ 0 < poleOrder (targetRecip f a) z := by
  simp [mem_targetZeroSet_iff]

end TargetWeights

section TargetAndTruncated

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

/-- Target valence function `N(r, 1/(f - a))` for `a : WithTop (MeromorphicFun K)`
(meaning `N(r, f)` when `a = ⊤`). -/
noncomputable def targetValence (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (r : ℝ) : ℝ :=
  valence (targetRecip f a) r

/-- Reduced target valence function `\overline{N}(r, 1/(f - a))` for
`a : WithTop (MeromorphicFun K)`. -/
noncomputable def targetReducedValence (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (r : ℝ) : ℝ :=
  reducedValence (targetRecip f a) r

/-- Truncated reduced valence `\overline{N}_{k)}(r, 1/(f - a))` counting distinct `a`-points of `f`
of multiplicity at most `k : ℕ∞` once each. -/
noncomputable def targetReducedValenceLE (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (k : ℕ∞) (r : ℝ) : ℝ :=
  weightedValence (truncLEWeight k) (targetRecip f a) r

/-- Truncated reduced valence `\overline{N}_{(k+1}(r, 1/(f - a))` counting distinct `a`-points of
`f` of multiplicity at least `k + 1` once each (vanishing when `k = ⊤`). -/
noncomputable def targetReducedValenceGT (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (k : ℕ∞) (r : ℝ) : ℝ :=
  weightedValence (truncGTWeight k) (targetRecip f a) r

/-- Truncated valence `N_{(k+1}(r, 1/(f - a))` counting `a`-points of `f` of multiplicity at least
`k + 1` with their full multiplicity (vanishing when `k = ⊤`). -/
noncomputable def targetValenceGT (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (k : ℕ∞) (r : ℝ) : ℝ :=
  weightedValence (fullGTWeight k) (targetRecip f a) r

/-- Truncated valence `N_{k)}(r, 1/(f - a))` counting `a`-points of `f` of multiplicity at most
`k` with their full multiplicity. -/
noncomputable def targetValenceLE (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (k : ℕ∞) (r : ℝ) : ℝ :=
  weightedValence (fullLEWeight k) (targetRecip f a) r

/-- Unfolding of `targetValence`. -/
theorem targetValence_def (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K)) (r : ℝ) :
    targetValence f a r = valence (targetRecip f a) r := by
  rw [targetValence]

/-- Unfolding of `targetReducedValence`. -/
theorem targetReducedValence_def (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (r : ℝ) : targetReducedValence f a r = reducedValence (targetRecip f a) r := by
  rw [targetReducedValence]

/-- Unfolding of `targetReducedValenceLE`. -/
theorem targetReducedValenceLE_def (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (k : ℕ∞) (r : ℝ) :
    targetReducedValenceLE f a k r = weightedValence (truncLEWeight k) (targetRecip f a) r := by
  rw [targetReducedValenceLE]

/-- Unfolding of `targetReducedValenceGT`. -/
theorem targetReducedValenceGT_def (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (k : ℕ∞) (r : ℝ) :
    targetReducedValenceGT f a k r = weightedValence (truncGTWeight k) (targetRecip f a) r := by
  rw [targetReducedValenceGT]

/-- Unfolding of `targetValenceGT`. -/
theorem targetValenceGT_def (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (k : ℕ∞) (r : ℝ) :
    targetValenceGT f a k r = weightedValence (fullGTWeight k) (targetRecip f a) r := by
  rw [targetValenceGT]

/-- Unfolding of `targetValenceLE`. -/
theorem targetValenceLE_def (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (k : ℕ∞) (r : ℝ) :
    targetValenceLE f a k r = weightedValence (fullLEWeight k) (targetRecip f a) r := by
  rw [targetValenceLE]

@[simp]
theorem targetValence_top (f : MeromorphicFun K) (r : ℝ) :
    targetValence f ⊤ r = valence f r := by
  rw [targetValence_def, targetRecip_top]

@[simp]
theorem targetValence_coe (f u : MeromorphicFun K) (r : ℝ) :
    targetValence f (u : WithTop _) r = valence (f - u)⁻¹ r := by
  rw [targetValence_def, targetRecip_coe]

@[simp]
theorem targetReducedValence_top (f : MeromorphicFun K) (r : ℝ) :
    targetReducedValence f ⊤ r = reducedValence f r := by
  rw [targetReducedValence_def, targetRecip_top]

@[simp]
theorem targetReducedValence_coe (f u : MeromorphicFun K) (r : ℝ) :
    targetReducedValence f (u : WithTop _) r = reducedValence (f - u)⁻¹ r := by
  rw [targetReducedValence_def, targetRecip_coe]

/-- When `k = ⊤`, `\overline{N}_{∞)}(r, 1/(f - a)) = \overline{N}(r, 1/(f - a))`. -/
@[simp]
theorem targetReducedValenceLE_top (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (r : ℝ) : targetReducedValenceLE f a ⊤ r = targetReducedValence f a r := by
  have hw : truncLEWeight ⊤ = fun m ↦ if m = 0 then 0 else 1 := funext truncLEWeight_top
  rw [targetReducedValenceLE_def, targetReducedValence_def, reducedValence_def, hw]

/-- When `k = ⊤`, `\overline{N}_{(∞+1}(r, 1/(f - a)) = 0`. -/
@[simp]
theorem targetReducedValenceGT_top (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (r : ℝ) : targetReducedValenceGT f a ⊤ r = 0 := by
  rcases le_or_gt r 0 with hr | hr
  · exact weightedValence_of_nonpos _ _ hr
  · rw [targetReducedValenceGT_def, weightedValence_eq_sum (truncGTWeight_zero ⊤) _ hr]
    simp

/-- When `k = ⊤`, `N_{(∞+1}(r, 1/(f - a)) = 0`. -/
@[simp]
theorem targetValenceGT_top (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (r : ℝ) : targetValenceGT f a ⊤ r = 0 := by
  rcases le_or_gt r 0 with hr | hr
  · exact weightedValence_of_nonpos _ _ hr
  · rw [targetValenceGT_def, weightedValence_eq_sum (fullGTWeight_zero ⊤) _ hr]
    simp

/-- Nonnegativity of `targetReducedValenceGT` for `r ≥ 1`. -/
theorem targetReducedValenceGT_nonneg (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (k : ℕ∞) {r : ℝ} (hr : 1 ≤ r) : 0 ≤ targetReducedValenceGT f a k r :=
  weightedValence_nonneg (truncGTWeight_zero k) _ hr

/-- Nonnegativity of `targetReducedValenceLE` for `r ≥ 1`. -/
theorem targetReducedValenceLE_nonneg (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (k : ℕ∞) {r : ℝ} (hr : 1 ≤ r) : 0 ≤ targetReducedValenceLE f a k r :=
  weightedValence_nonneg (truncLEWeight_zero k) _ hr

/-- Nonnegativity of `targetValenceGT` for `r ≥ 1`. -/
theorem targetValenceGT_nonneg (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (k : ℕ∞) {r : ℝ} (hr : 1 ≤ r) : 0 ≤ targetValenceGT f a k r :=
  weightedValence_nonneg (fullGTWeight_zero k) _ hr

/-- Decomposition `\overline{N}_{k)} + \overline{N}_{(k+1} = \overline{N}` for every `r : ℝ`. -/
theorem targetReducedValenceLE_add_targetReducedValenceGT (f : MeromorphicFun K)
    (a : WithTop (MeromorphicFun K)) (k : ℕ∞) (r : ℝ) :
    targetReducedValenceLE f a k r + targetReducedValenceGT f a k r =
      targetReducedValence f a r := by
  rcases le_or_gt r 0 with hr | hr
  · simp [targetReducedValenceLE_def, targetReducedValenceGT_def, targetReducedValence_def,
      reducedValence_def, hr]
  · rw [targetReducedValenceLE_def, targetReducedValenceGT_def, targetReducedValence_def,
      reducedValence_def, weightedValence_eq_sum (truncLEWeight_zero k) _ hr,
      weightedValence_eq_sum (truncGTWeight_zero k) _ hr,
      weightedValence_eq_sum (by simp) _ hr]
    have hpt : ∀ m : ℕ, (truncLEWeight k m : ℝ) + (truncGTWeight k m : ℝ) =
        ((if m = 0 then (0 : ℕ) else 1 : ℕ) : ℝ) := by
      intro m
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · by_cases hmk : (m : ℕ∞) ≤ k
        · simp [truncLEWeight, truncGTWeight, hm, Nat.pos_of_ne_zero hm, hmk]
        · have hgt : k < (m : ℕ∞) := lt_of_not_ge hmk
          simp [truncLEWeight, truncGTWeight, hm, hmk, hgt]
    rw [add_add_add_comm, ← add_mul, hpt, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← add_mul, hpt]

/-- Decomposition `N_{k)} + N_{(k+1} = N` for every `r : ℝ`. -/
theorem targetValenceLE_add_targetValenceGT (f : MeromorphicFun K)
    (a : WithTop (MeromorphicFun K)) (k : ℕ∞) (r : ℝ) :
    targetValenceLE f a k r + targetValenceGT f a k r = targetValence f a r := by
  rcases le_or_gt r 0 with hr | hr
  · simp [targetValenceLE_def, targetValenceGT_def, targetValence_def, valence_def, hr]
  · rw [targetValenceLE_def, targetValenceGT_def, targetValence_def, valence_def,
      weightedValence_eq_sum (fullLEWeight_zero k) _ hr,
      weightedValence_eq_sum (fullGTWeight_zero k) _ hr,
      weightedValence_eq_sum rfl _ hr]
    have hpt : ∀ m : ℕ, (fullLEWeight k m : ℝ) + (fullGTWeight k m : ℝ) = (m : ℝ) := by
      intro m
      by_cases hmk : (m : ℕ∞) ≤ k
      · simp [fullLEWeight, fullGTWeight, hmk]
      · have hgt : k < (m : ℕ∞) := lt_of_not_ge hmk
        simp [fullLEWeight, fullGTWeight, hmk, hgt]
    rw [add_add_add_comm, ← add_mul, hpt, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← add_mul, hpt]
    rfl

/-- `N_{(k+1}(r, 1/(f - a)) ≤ N(r, 1/(f - a))` for all `r ≥ 1`. -/
theorem targetValenceGT_le_targetValence (f : MeromorphicFun K)
    (a : WithTop (MeromorphicFun K)) (k : ℕ∞) {r : ℝ} (hr : 1 ≤ r) :
    targetValenceGT f a k r ≤ targetValence f a r := by
  have hle : 0 ≤ targetValenceLE f a k r :=
    weightedValence_nonneg (fullLEWeight_zero k) (targetRecip f a) hr
  rw [← targetValenceLE_add_targetValenceGT f a k r]
  linarith

/-- For `k : ℕ` (finite truncation), `(k + 1) * \overline{N}_{(k+1}(r, 1/(f - a)) ≤ N_{(k+1}`
for every `r ≥ 1`. -/
theorem mul_targetReducedValenceGT_le_targetValenceGT (f : MeromorphicFun K)
    (a : WithTop (MeromorphicFun K)) (k : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    ((k : ℝ) + 1) * targetReducedValenceGT f a k r ≤ targetValenceGT f a k r := by
  have h := weightedValence_le_of_pointwise (w₁ := truncGTWeight k) (w₂ := fullGTWeight k)
    (f₁ := targetRecip f a) (f₂ := targetRecip f a)
    (c₁ := (k : ℝ) + 1) (c₂ := 1) (truncGTWeight_zero k) (fullGTWeight_zero k)
    (fun z ↦ by
      simp only [truncGTWeight, fullGTWeight, one_mul]
      split_ifs with hlt
      · rw [Nat.cast_one, mul_one]
        have hk1 : k + 1 ≤ poleOrder (targetRecip f a) z := by
          have : k < poleOrder (targetRecip f a) z := Nat.cast_lt.mp hlt
          omega
        exact_mod_cast hk1
      · simp) hr
  simpa [targetReducedValenceGT_def, targetValenceGT_def] using h

/-- For `k : ℕ` and `r ≥ 1`, `k * \overline{N}_{(k+1} + \overline{N} ≤ N`. -/
theorem mul_targetReducedValenceGT_add_targetReducedValence_le (f : MeromorphicFun K)
    (a : WithTop (MeromorphicFun K)) (k : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    (k : ℝ) * targetReducedValenceGT f a k r + targetReducedValence f a r ≤
      targetValence f a r := by
  have h1 : (k : ℝ) * targetReducedValenceGT f a k r + targetReducedValence f a r =
      ((k : ℝ) + 1) * targetReducedValenceGT f a k r + targetReducedValenceLE f a k r := by
    rw [← targetReducedValenceLE_add_targetReducedValenceGT f a k r]
    ring
  rw [h1, ← targetValenceLE_add_targetValenceGT f a k r, add_comm (targetValenceLE _ _ _ _)]
  refine add_le_add (mul_targetReducedValenceGT_le_targetValenceGT f a k hr) ?_
  simpa [targetReducedValenceLE_def, targetValenceLE_def] using
    weightedValence_le_of_pointwise (w₁ := truncLEWeight k) (w₂ := fullLEWeight k)
      (f₁ := targetRecip f a) (f₂ := targetRecip f a)
      (c₁ := 1) (c₂ := 1) (truncLEWeight_zero k) (fullLEWeight_zero k)
      (fun z ↦ by
        simp only [truncLEWeight, fullLEWeight, one_mul]
        split_ifs with h1 h2
        · exact_mod_cast h1.1
        · exact absurd h1.2 h2
        · simp
        · simp) hr

/-- If `\overline{E}(a, k, f) = \overline{E}(a, k, g)`, then
`\overline{N}_{k)}(r, 1/(f - a)) = \overline{N}_{k)}(r, 1/(g - a))` for every `r : ℝ`. -/
theorem targetReducedValenceLE_eq_of_targetZeroSet_eq {f g : MeromorphicFun K}
    {a : WithTop (MeromorphicFun K)} {k : ℕ∞}
    (hE : targetZeroSet f a k = targetZeroSet g a k) (r : ℝ) :
    targetReducedValenceLE f a k r = targetReducedValenceLE g a k r := by
  rcases le_or_gt r 0 with hr | hr
  · simp [targetReducedValenceLE_def, hr]
  · have hpt : ∀ z : K,
        truncLEWeight k (poleOrder (targetRecip f a) z) =
          truncLEWeight k (poleOrder (targetRecip g a) z) := by
      intro z
      have hiff : (0 < poleOrder (targetRecip f a) z ∧
            (poleOrder (targetRecip f a) z : ℕ∞) ≤ k) ↔
          (0 < poleOrder (targetRecip g a) z ∧
            (poleOrder (targetRecip g a) z : ℕ∞) ≤ k) := by
        simpa [mem_targetZeroSet_iff] using Set.ext_iff.mp hE z
      simp only [truncLEWeight, hiff]
    classical
    set S := poleFinset (targetRecip f a) r ∪ poleFinset (targetRecip g a) r
    have hSr : ∀ z ∈ S, ‖z‖ ≤ r := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h
      · exact ((mem_poleFinset_iff _ hr).mp h).1
      · exact ((mem_poleFinset_iff _ hr).mp h).1
    rw [targetReducedValenceLE_def, targetReducedValenceLE_def,
      weightedValence_eq_sum_of_subset (truncLEWeight_zero k) _ hr Finset.subset_union_left hSr,
      weightedValence_eq_sum_of_subset (truncLEWeight_zero k) _ hr Finset.subset_union_right hSr]
    simp only [hpt]

end TargetAndTruncated

end PaperLib.NonarchimedeanNevanlinna
