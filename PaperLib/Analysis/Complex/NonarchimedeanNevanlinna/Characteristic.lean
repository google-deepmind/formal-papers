module

public import PaperLib.Analysis.Complex.NonarchimedeanNevanlinna.Counting
public import PaperLib.Analysis.Complex.NonarchimedeanNevanlinna.Derivative
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.PowerSeries.Restricted
import TauCeti.RingTheory.PowerSeries.Weierstrass.DiscPreparation
import TauCeti.RingTheory.PowerSeries.Weierstrass.ZeroCount

/-!
# Non-Archimedean Poisson–Jensen Formula, Characteristic Function, and Small Functions

This module develops the core Nevanlinna value-distribution invariants for non-Archimedean
meromorphic functions `f : MeromorphicFun K` over an algebraically closed complete ultrametric
normed field `K`:

1. **Non-Archimedean Poisson–Jensen formula** (`entire_poisson_jensen`, `poisson_jensen`):
   for every nonzero entire series `h` and `r > 0`,
   `log |h|_r = N(r, 1/h) + log ‖c_h‖`,
   where `c_h` is the leading (first nonzero) Maclaurin coefficient of `h`. For any nonzero
   meromorphic function `f`, `log |f|_r = N(r, 1/f) - N(r, f) + log ‖c_f‖`.
2. **Proximity and characteristic functions** (`proximity`, `characteristic`, `targetProximity`,
   `targetCharacteristic`): `m(r, f) = log⁺ |f|_r` and `T(r, f) = m(r, f) + N(r, f)`.
3. **First Main Theorem** (`characteristic_inv_eq_add_const`, `characteristic_target_sub_const_eq`,
   `characteristic_inv_sub_isBigO_one`, `first_main_theorem`):
   `T(r, 1/(f - c)) = T(r, f) + O(1)` for every constant `c : K`.
4. **Unboundedness of `T(r, f)` for nonconstant `f`** (`tendsto_characteristic_atTop`):
   `¬ f.IsConst → Tendsto (characteristic f) atTop atTop`, hence `T(r, f) > 0` eventually.
5. **Logarithmic Derivative Lemma in proximity form** (`proximity_iterate_deriv_div_self_eq_zero`,
   `proximity_deriv_div_self_eq_zero`, `proximity_iterate_deriv_div_self_isBigO_one`):
   `m(r, f⁽ᵏ⁾ / f) = 0` for all `r ≥ 1`, hence `m(r, f⁽ᵏ⁾ / f) = O(1)` as `r → ∞`.
6. **Characteristic calculus and small functions** (`IsSmallError`, `IsSmallFun`):
   `S(r, f)` means `S =o[atTop] characteristic f`, and `IsSmallFun f a` means
   `IsSmallError f (targetCharacteristic a)`. Closure under arithmetic operations,
   differentiation, and `T(r, 1/(f - a)) ≤ T(r, f) + S(r, f)`.

## Main declarations

* `PaperLib.NonarchimedeanNevanlinna.entireLeadingCoeff`: first nonzero Maclaurin coefficient of
  an entire series.
* `PaperLib.NonarchimedeanNevanlinna.entire_poisson_jensen`,
  `PaperLib.NonarchimedeanNevanlinna.poisson_jensen`: non-Archimedean Poisson–Jensen formulas.
* `PaperLib.NonarchimedeanNevanlinna.proximity`,
  `PaperLib.NonarchimedeanNevanlinna.characteristic`,
  `PaperLib.NonarchimedeanNevanlinna.targetProximity`,
  `PaperLib.NonarchimedeanNevanlinna.targetCharacteristic`: compensation/proximity and Nevanlinna
  characteristic functions.
* `PaperLib.NonarchimedeanNevanlinna.first_main_theorem`: non-Archimedean First Main Theorem.
* `PaperLib.NonarchimedeanNevanlinna.tendsto_characteristic_atTop`: `T(r, f) → ∞` for
  nonconstant `f`.
* `PaperLib.NonarchimedeanNevanlinna.proximity_iterate_deriv_div_self_eq_zero`,
  `PaperLib.NonarchimedeanNevanlinna.proximity_iterate_deriv_div_self_isBigO_one`: Logarithmic
  Derivative Lemma in proximity form.
* `PaperLib.NonarchimedeanNevanlinna.IsSmallError`,
  `PaperLib.NonarchimedeanNevanlinna.IsSmallFun`: `S(r, f)` error quantities and small functions
  with respect to `f`.

## References

* Ta Thi Hoai An, Nguyen Viet Phuong, *Non-Archimedean second main theorem sharing small
  functions*, arXiv:2111.08917 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NonarchimedeanNevanlinna

open Filter PowerSeries Real Set
open scoped Topology Asymptotics

section PoissonJensen

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The first nonzero Maclaurin coefficient of an entire series `h` (at index `entireOrder h 0`;
returns `0` when `h = 0`). -/
noncomputable def entireLeadingCoeff (h : PowerSeries.IsEntire.subring K) : K :=
  PowerSeries.coeff (entireOrder h 0) (h : K⟦X⟧)

omit [IsUltrametricDist K] in
/-- For nonzero `h`, `entireLeadingCoeff h ≠ 0`. -/
theorem entireLeadingCoeff_ne_zero {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0) :
    entireLeadingCoeff h ≠ 0 := by
  have hord : (h : K⟦X⟧).order = entireOrder h 0 := by
    have ht := coe_entireOrder hh (0 : K)
    rw [PowerSeries.taylor_zero] at ht
    exact ht.symm
  exact ((PowerSeries.order_eq_nat (n := entireOrder h 0)).mp hord).1

omit [IsUltrametricDist K] [CompleteSpace K] in
/-- Gauss norm of the linear factor `1 - α⁻¹ X` at `r > 0` when `0 < ‖α‖ ≤ r`: it equals
`r / ‖α‖`. -/
private theorem gaussNorm_one_sub_inv_mul_X {α : K} (hα : α ≠ 0) {r : ℝ} (hr : 0 < r)
    (hαr : ‖α‖ ≤ r) :
    ((1 - Polynomial.C α⁻¹ * Polynomial.X : Polynomial K) : K⟦X⟧).gaussNorm norm r =
      r / ‖α‖ := by
  have hnorm_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hone_le : (1 : ℝ) ≤ r / ‖α‖ := (one_le_div hnorm_pos).mpr hαr
  have hcoeff0 : PowerSeries.coeff 0
      ((1 - Polynomial.C α⁻¹ * Polynomial.X : Polynomial K) : K⟦X⟧) = 1 := by
    rw [Polynomial.coeff_coe]
    simp
  have hcoeff1 : PowerSeries.coeff 1
      ((1 - Polynomial.C α⁻¹ * Polynomial.X : Polynomial K) : K⟦X⟧) = -α⁻¹ := by
    rw [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul_X]
    simp
  have hcoeff_ge : ∀ m : ℕ, 2 ≤ m → PowerSeries.coeff m
      ((1 - Polynomial.C α⁻¹ * Polynomial.X : Polynomial K) : K⟦X⟧) = 0 := by
    intro m hm
    rw [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_C_mul_X]
    have hm0 : m ≠ 0 := by omega
    have hm1 : m ≠ 1 := by omega
    simp [hm0, hm1]
  have hdom : ∀ m : ℕ,
      ‖PowerSeries.coeff m ((1 - Polynomial.C α⁻¹ * Polynomial.X : Polynomial K) : K⟦X⟧)‖ *
        r ^ m ≤
      ‖PowerSeries.coeff 1 ((1 - Polynomial.C α⁻¹ * Polynomial.X : Polynomial K) : K⟦X⟧)‖ *
        r ^ 1 := by
    intro m
    match m with
    | 0 =>
      rw [hcoeff0, hcoeff1, norm_one, pow_zero, mul_one, norm_neg, norm_inv, pow_one,
        inv_mul_eq_div]
      exact hone_le
    | 1 => exact le_rfl
    | n + 2 =>
      rw [hcoeff_ge (n + 2) (by omega), norm_zero, zero_mul]
      exact mul_nonneg (norm_nonneg _) (pow_nonneg hr.le 1)
  rw [TauCeti.PowerSeries.gaussNorm_eq_of_forall_le hdom, hcoeff1, norm_neg, norm_inv, pow_one,
    inv_mul_eq_div]

omit [CompleteSpace K] in
/-- Gauss norm of a product of factors `1 - α⁻¹ X` over a multiset `M` of points with
`0 < ‖α‖ ≤ r`. -/
private theorem gaussNorm_prod_one_sub_inv_mul_X (M : Multiset K) {r : ℝ} (hr : 0 < r)
    (hM : ∀ α ∈ M, α ≠ 0 ∧ ‖α‖ ≤ r) :
    (((M.map fun α ↦ 1 - Polynomial.C α⁻¹ * Polynomial.X).prod : Polynomial K) : K⟦X⟧).gaussNorm
        norm r =
      (M.map fun α ↦ r / ‖α‖).prod := by
  induction M using Multiset.induction_on with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Polynomial.coe_one]
    simpa [entireGaussNorm_def] using entireGaussNorm_one (K := K) r
  | cons a s ih =>
    have ha : a ≠ 0 ∧ ‖a‖ ≤ r := hM a (Multiset.mem_cons_self a s)
    have hs : ∀ α ∈ s, α ≠ 0 ∧ ‖α‖ ≤ r := fun α hα ↦ hM α (Multiset.mem_cons_of_mem hα)
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul]
    rw [TauCeti.PowerSeries.gaussNorm_mul_of_isRestricted hr
      (TauCeti.PowerSeries.isRestricted_polynomial _)
      (TauCeti.PowerSeries.isRestricted_polynomial _),
      gaussNorm_one_sub_inv_mul_X ha.1 hr ha.2, ih hs]

/-- Sum of `f` over a multiset `M` equals `∑ x ∈ M.toFinset, M.count x • f x`. -/
private theorem multiset_map_sum_eq_sum_toFinset {α : Type*} [DecidableEq α] (M : Multiset α)
    (f : α → ℝ) :
    (M.map f).sum = ∑ x ∈ M.toFinset, (M.count x : ℝ) * f x := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.toFinset_cons]
    by_cases ha : a ∈ s.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have hsplit1 : ∑ x ∈ s.toFinset, ((a ::ₘ s).count x : ℝ) * f x =
          ((a ::ₘ s).count a : ℝ) * f a +
            ∑ x ∈ s.toFinset.erase a, ((a ::ₘ s).count x : ℝ) * f x :=
        (Finset.add_sum_erase _ _ ha).symm
      have hsplit2 : ∑ x ∈ s.toFinset, (s.count x : ℝ) * f x =
          (s.count a : ℝ) * f a + ∑ x ∈ s.toFinset.erase a, (s.count x : ℝ) * f x :=
        (Finset.add_sum_erase _ _ ha).symm
      rw [hsplit1, hsplit2, Multiset.count_cons_self, Nat.cast_add_one]
      have hrest : ∑ x ∈ s.toFinset.erase a, ((a ::ₘ s).count x : ℝ) * f x =
          ∑ x ∈ s.toFinset.erase a, (s.count x : ℝ) * f x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        rw [Multiset.count_cons_of_ne (Finset.ne_of_mem_erase hx)]
      rw [hrest]
      ring
    · rw [Finset.sum_insert ha, Multiset.count_cons_self,
        Multiset.count_eq_zero.mpr (by simpa using ha), zero_add, Nat.cast_one, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
      rw [Multiset.count_cons_of_ne hxa]

/-- **Non-Archimedean Poisson–Jensen formula** for an entire series `h` with constant coefficient
`1`: for every `r > 0`, `log |h|_r = N(r, 1/h)`. -/
private theorem log_entireGaussNorm_eq_entireValence_of_const_one [IsAlgClosed K]
    {h : PowerSeries.IsEntire.subring K} (h0 : PowerSeries.constantCoeff (h : K⟦X⟧) = 1)
    {r : ℝ} (hr : 0 < r) :
    Real.log (entireGaussNorm h r) = entireValence h r := by
  classical
  have hh : h ≠ 0 := by
    rintro rfl
    simp at h0
  obtain ⟨d, U, hprep⟩ :=
    ((isEntire_coe h).isRestricted r).exists_isDiscPreparation_prod_zeroMultiset hr h0
  let P : Polynomial K :=
    (((h : K⟦X⟧).zeroMultiset r K).map fun α ↦ 1 - Polynomial.C α⁻¹ * Polynomial.X).prod
  have hgn : entireGaussNorm h r = (P : K⟦X⟧).gaussNorm norm r := by
    rw [entireGaussNorm_def, ← hprep.gaussNorm_coe hr]
  have heval0 : (h : K⟦X⟧).evalAt (0 : K) = 1 := by
    rw [← PowerSeries.constantCoeff_taylor (0 : K) (h : K⟦X⟧), PowerSeries.taylor_zero]
    exact h0
  have hM : ∀ α ∈ (h : K⟦X⟧).zeroMultiset r K, α ≠ 0 ∧ ‖α‖ ≤ r := by
    intro α hα
    have hmem := ((isEntire_coe h).isRestricted r).mem_zeroMultiset_iff hr
      (Subtype.coe_ne_coe.mpr hh) (x := α)
    simp only [Algebra.algebraMap_self, PowerSeries.map_id, id_eq] at hmem
    obtain ⟨hnorm, hev⟩ := hmem.mp hα
    refine ⟨?_, hnorm⟩
    rintro rfl
    rw [heval0] at hev
    exact one_ne_zero hev
  rw [hgn, gaussNorm_prod_one_sub_inv_mul_X _ hr hM]
  have hpos : ∀ x ∈ ((h : K⟦X⟧).zeroMultiset r K).map (fun α ↦ r / ‖α‖), x ≠ 0 := by
    intro x hx
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hx
    exact (div_pos hr (norm_pos_iff.mpr (hM α hα).1)).ne'
  rw [Real.log_multiset_prod hpos, Multiset.map_map, Function.comp_def,
    multiset_map_sum_eq_sum_toFinset]
  have hord0 : entireOrder h 0 = 0 := by
    rw [entireOrder_eq_zero_iff hh 0, heval0]
    exact one_ne_zero
  rw [entireValence_eq_sum hh hr, hord0, Nat.cast_zero, zero_mul, zero_add]
  have hfin : ((h : K⟦X⟧).zeroMultiset r K).toFinset =
      (entireZeroFinset h r).filter (fun z ↦ 0 < ‖z‖) := by
    ext z
    simp only [Multiset.mem_toFinset, Finset.mem_filter, mem_entireZeroFinset_iff hh hr,
      norm_pos_iff]
    have hmem := ((isEntire_coe h).isRestricted r).mem_zeroMultiset_iff hr
      (Subtype.coe_ne_coe.mpr hh) (x := z)
    simp only [Algebra.algebraMap_self, PowerSeries.map_id, id_eq] at hmem
    rw [hmem]
    refine ⟨fun ⟨hzr, hev⟩ ↦ ⟨⟨hzr, hev⟩, ?_⟩, fun ⟨h1, _⟩ ↦ h1⟩
    rintro rfl
    rw [heval0] at hev
    exact one_ne_zero hev
  rw [hfin]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  have hzr : ‖z‖ ≤ r := ((mem_entireZeroFinset_iff hh hr).mp (Finset.mem_filter.mp hz).1).1
  rw [entireOrder_eq_count_zeroMultiset hh hr hzr]

omit [IsUltrametricDist K] in
/-- Factoring out `X^m` and the leading coefficient from any nonzero entire series `h` yields
`h = C c * X^m * h₁` where `c = entireLeadingCoeff h ≠ 0`, `m = entireOrder h 0`, and `h₁` is an
entire series with `constantCoeff h₁ = 1`. -/
private theorem exists_entire_factor_X_pow {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0) :
    ∃ h₁ : PowerSeries.IsEntire.subring K,
      PowerSeries.constantCoeff (h₁ : K⟦X⟧) = 1 ∧
      h = ⟨PowerSeries.C (entireLeadingCoeff h),
          PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C _)⟩ *
        ⟨(PowerSeries.X : K⟦X⟧),
          PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_X (R := K))⟩ ^
            entireOrder h 0 * h₁ := by
  set m := entireOrder h 0
  set c := entireLeadingCoeff h
  have hc : c ≠ 0 := entireLeadingCoeff_ne_zero hh
  have hord : (h : K⟦X⟧).order = m := by
    have ht := coe_entireOrder hh (0 : K)
    rw [PowerSeries.taylor_zero] at ht
    exact ht.symm
  have hlt_zero : ∀ j < m, PowerSeries.coeff j (h : K⟦X⟧) = 0 :=
    ((PowerSeries.order_eq_nat (n := m)).mp hord).2
  let f₁ : K⟦X⟧ := PowerSeries.mk fun n ↦ c⁻¹ * PowerSeries.coeff (n + m) (h : K⟦X⟧)
  have hf₁_ent : f₁.IsEntire := by
    rw [PowerSeries.isEntire_iff]
    intro r
    rw [PowerSeries.isRestricted_iff']
    have hhr : Tendsto (fun n ↦ ‖PowerSeries.coeff n (h : K⟦X⟧)‖ * r ^ n) atTop (𝓝 0) :=
      (PowerSeries.isRestricted_iff' (c := r) (f := (h : K⟦X⟧))).mp
        ((isEntire_coe h).isRestricted r)
    have hshift : Tendsto (fun n ↦ ‖PowerSeries.coeff (n + m) (h : K⟦X⟧)‖ * r ^ (n + m))
        atTop (𝓝 0) :=
      hhr.comp (tendsto_add_atTop_nat m)
    by_cases hr0 : r = 0
    · subst hr0
      refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by omega
      simp [f₁, zero_pow hn0]
    · have hrm : r ^ m ≠ 0 := pow_ne_zero m hr0
      have hscaled : Tendsto
          (fun n ↦ (‖c⁻¹‖ * (r ^ m)⁻¹) *
            (‖PowerSeries.coeff (n + m) (h : K⟦X⟧)‖ * r ^ (n + m))) atTop (𝓝 0) := by
        simpa using hshift.const_mul (‖c⁻¹‖ * (r ^ m)⁻¹)
      refine hscaled.congr fun n ↦ ?_
      simp only [f₁, PowerSeries.coeff_mk, norm_mul, pow_add]
      field_simp [hrm]
  refine ⟨⟨f₁, PowerSeries.IsEntire.mem_subring.mpr hf₁_ent⟩, ?_, ?_⟩
  · change PowerSeries.constantCoeff f₁ = 1
    rw [PowerSeries.constantCoeff_mk, zero_add]
    exact inv_mul_cancel₀ hc
  · apply Subtype.ext
    ext n
    simp only [Subring.coe_mul, Subring.coe_pow]
    rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hnm
    · simp only [f₁, PowerSeries.coeff_mk]
      rw [Nat.sub_add_cancel hnm, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    · rw [hlt_zero n (lt_of_not_ge hnm), mul_zero]

/-- **Non-Archimedean Poisson–Jensen formula** for an entire series: for every nonzero entire
series `h` and every `r > 0`,
`log |h|_r = N(r, 1/h) + log ‖entireLeadingCoeff h‖`. -/
theorem entire_poisson_jensen [IsAlgClosed K] {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    Real.log (entireGaussNorm h r) = entireValence h r + Real.log ‖entireLeadingCoeff h‖ := by
  obtain ⟨h₁, h₁0, hfac⟩ := exists_entire_factor_X_pow hh
  set c := entireLeadingCoeff h
  set m := entireOrder h 0
  have hc : c ≠ 0 := entireLeadingCoeff_ne_zero hh
  have hcsub : (⟨PowerSeries.C c,
      PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C c)⟩ :
      PowerSeries.IsEntire.subring K) ≠ 0 := by
    intro h0
    have hv := congrArg Subtype.val h0
    rw [ZeroMemClass.coe_zero, ← map_zero PowerSeries.C] at hv
    exact hc (PowerSeries.C_injective hv)
  have hXsub : (⟨(PowerSeries.X : K⟦X⟧),
      PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_X (R := K))⟩ :
      PowerSeries.IsEntire.subring K) ≠ 0 := by
    intro h0
    have hv := congrArg (fun u : PowerSeries.IsEntire.subring K ↦ PowerSeries.coeff 1 (u : K⟦X⟧)) h0
    simp at hv
  have hh₁ : h₁ ≠ 0 := by
    rintro rfl
    simp at h₁0
  have hgn_pow : entireGaussNorm
      ((⟨(PowerSeries.X : K⟦X⟧),
        PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_X (R := K))⟩ :
        PowerSeries.IsEntire.subring K) ^ m) r = r ^ m := by
    induction m with
    | zero => simp [entireGaussNorm_one]
    | succ k ih =>
      rw [pow_succ, pow_succ, entireGaussNorm_mul _ _ hr, ih, entireGaussNorm_X hr.le]
  have hval_X : entireValence
      (⟨(PowerSeries.X : K⟦X⟧),
        PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_X (R := K))⟩ :
        PowerSeries.IsEntire.subring K) r = Real.log r := by
    rw [entireValence_eq_sum hXsub hr]
    have hordX0 : entireOrder
        (⟨(PowerSeries.X : K⟦X⟧),
          PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_X (R := K))⟩ :
          PowerSeries.IsEntire.subring K) 0 = 1 := by
      have ht : (PowerSeries.taylor (0 : K) (PowerSeries.X : K⟦X⟧)).order = 1 := by
        rw [PowerSeries.taylor_zero, PowerSeries.order_X]
      rw [entireOrder_def, ht]
      rfl
    have hfilt : (entireZeroFinset
        (⟨(PowerSeries.X : K⟦X⟧),
          PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_X (R := K))⟩ :
          PowerSeries.IsEntire.subring K) r).filter (fun z ↦ 0 < ‖z‖) = ∅ := by
      ext z
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_lt,
        mem_entireZeroFinset_iff hXsub hr]
      rintro ⟨_, hev⟩
      have hz0 : z = 0 := by simpa using hev
      simp [hz0]
    rw [hordX0, hfilt, Finset.sum_empty, add_zero, Nat.cast_one, one_mul]
  have hval_pow : entireValence
      ((⟨(PowerSeries.X : K⟦X⟧),
        PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_X (R := K))⟩ :
        PowerSeries.IsEntire.subring K) ^ m) r = (m : ℝ) * Real.log r := by
    induction m with
    | zero =>
      rw [pow_zero, Nat.cast_zero, zero_mul]
      have h1 : (1 : PowerSeries.IsEntire.subring K) =
          ⟨PowerSeries.C 1, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C 1)⟩ :=
        Subtype.ext (map_one PowerSeries.C).symm
      rw [entireValence_def, h1, entireWeightedValence_C rfl 1 r]
    | succ k ih =>
      rw [pow_succ, entireValence_mul (pow_ne_zero k hXsub) hXsub r, ih, hval_X]
      push_cast
      ring
  have hgn_h : entireGaussNorm h r = ‖c‖ * r ^ m * entireGaussNorm h₁ r := by
    conv_lhs => rw [hfac]
    rw [entireGaussNorm_mul _ _ hr, entireGaussNorm_mul _ _ hr, entireGaussNorm_C c r,
      hgn_pow]
  have hval_h : entireValence h r = (m : ℝ) * Real.log r + entireValence h₁ r := by
    conv_lhs => rw [hfac]
    rw [entireValence_mul (mul_ne_zero hcsub (pow_ne_zero m hXsub)) hh₁ r,
      entireValence_mul hcsub (pow_ne_zero m hXsub) r, entireValence_def,
      entireWeightedValence_C rfl c r, zero_add, hval_pow]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have hrm_pos : 0 < r ^ m := pow_pos hr m
  have hh₁_pos : 0 < entireGaussNorm h₁ r := entireGaussNorm_pos hh₁ hr
  rw [hgn_h, Real.log_mul (mul_pos hc_pos hrm_pos).ne' hh₁_pos.ne',
    Real.log_mul hc_pos.ne' hrm_pos.ne', Real.log_pow,
    log_entireGaussNorm_eq_entireValence_of_const_one h₁0 hr, hval_h]
  ring

/-- **Non-Archimedean Poisson–Jensen formula** for a nonzero meromorphic function `f`: there exists
a constant `C_f : ℝ` (namely `log ‖c_h‖ - log ‖c_g‖` for a coprime representation `f = h / g`) such
that `log |f|_r = N(r, 1/f) - N(r, f) + C_f` for every `r > 0`. -/
theorem poisson_jensen [IsAlgClosed K] {f : MeromorphicFun K} (hf : f ≠ 0) :
    ∃ C : ℝ, ∀ {r : ℝ}, 0 < r →
      Real.log (gaussNorm f r) = valence f⁻¹ r - valence f r + C := by
  obtain ⟨h, g, hg, hc, rfl⟩ := exists_coprime_entire_rep f
  have hh : h ≠ 0 := by rintro rfl; exact hf (by simp)
  refine ⟨Real.log ‖entireLeadingCoeff h‖ - Real.log ‖entireLeadingCoeff g‖, fun {r} hr ↦ ?_⟩
  rw [gaussNorm_ofEntire_div h g hg hr,
    Real.log_div (entireGaussNorm_pos hh hr).ne' (entireGaussNorm_pos hg hr).ne',
    entire_poisson_jensen hh hr, entire_poisson_jensen hg hr,
    valence_inv_of_coprime hh hc r, valence_of_coprime hg hc r]
  ring

end PoissonJensen

section CharacteristicDef

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- The Nevanlinna proximity (compensation) function `m(r, f) = log⁺ |f|_r = max(0, log |f|_r)`. -/
noncomputable def proximity (f : MeromorphicFun K) (r : ℝ) : ℝ :=
  Real.posLog (gaussNorm f r)

/-- Unfolding of `proximity`. -/
theorem proximity_def (f : MeromorphicFun K) (r : ℝ) :
    proximity f r = Real.posLog (gaussNorm f r) := by
  rw [proximity]

/-- `m(r, f) ≥ 0` for all `f` and `r`. -/
theorem proximity_nonneg (f : MeromorphicFun K) (r : ℝ) : 0 ≤ proximity f r :=
  Real.posLog_nonneg

@[simp]
theorem proximity_zero (r : ℝ) : proximity (0 : MeromorphicFun K) r = 0 := by
  rw [proximity_def, gaussNorm_zero, Real.posLog_zero]

@[simp]
theorem proximity_one {r : ℝ} (hr : 0 < r) : proximity (1 : MeromorphicFun K) r = 0 := by
  rw [proximity_def, gaussNorm_one hr, Real.posLog_one]

@[simp]
theorem proximity_neg (f : MeromorphicFun K) (r : ℝ) : proximity (-f) r = proximity f r := by
  rw [proximity_def, proximity_def, gaussNorm_neg]

@[simp]
theorem proximity_algebraMap (c : K) {r : ℝ} (hr : 0 < r) :
    proximity (algebraMap K (MeromorphicFun K) c) r = Real.posLog ‖c‖ := by
  rw [proximity_def, gaussNorm_algebraMap c hr]

/-- `m(r, f * g) ≤ m(r, f) + m(r, g)` for `r > 0`. -/
theorem proximity_mul_le (f g : MeromorphicFun K) {r : ℝ} (hr : 0 < r) :
    proximity (f * g) r ≤ proximity f r + proximity g r := by
  rw [proximity_def, proximity_def, proximity_def, gaussNorm_mul f g hr]
  exact Real.posLog_mul

/-- `m(r, f / g) ≤ m(r, f) + m(r, g⁻¹)` for `r > 0`. -/
theorem proximity_div_le (f g : MeromorphicFun K) {r : ℝ} (hr : 0 < r) :
    proximity (f / g) r ≤ proximity f r + proximity g⁻¹ r := by
  rw [div_eq_mul_inv]
  exact proximity_mul_le f g⁻¹ hr

/-- Ultrametric proximity bound for sums:
`m(r, f + g) ≤ max (m(r, f)) (m(r, g)) ≤ m(r, f) + m(r, g)`
(with zero `log 2` overhead in the non-Archimedean setting!). -/
theorem proximity_add_le_max (f g : MeromorphicFun K) {r : ℝ} (hr : 0 < r) :
    proximity (f + g) r ≤ max (proximity f r) (proximity g r) := by
  rw [proximity_def, proximity_def, proximity_def]
  have hle := gaussNorm_add_le f g hr
  have h0 : (-1 : ℝ) ≤ gaussNorm (f + g) r := by linarith [gaussNorm_nonneg (f + g) r]
  have h1 : Real.posLog (gaussNorm (f + g) r) ≤
      Real.posLog (max (gaussNorm f r) (gaussNorm g r)) :=
    Real.posLog_le_posLog h0 hle
  rcases le_total (gaussNorm f r) (gaussNorm g r) with hfg | hgf
  · rw [max_eq_right hfg] at h1
    exact h1.trans (le_max_right _ _)
  · rw [max_eq_left hgf] at h1
    exact h1.trans (le_max_left _ _)

/-- `m(r, f + g) ≤ m(r, f) + m(r, g)` for `r > 0`. -/
theorem proximity_add_le (f g : MeromorphicFun K) {r : ℝ} (hr : 0 < r) :
    proximity (f + g) r ≤ proximity f r + proximity g r :=
  (proximity_add_le_max f g hr).trans
    (max_le (le_add_of_nonneg_right (proximity_nonneg g r))
      (le_add_of_nonneg_left (proximity_nonneg f r)))

/-- `m(r, f - g) ≤ m(r, f) + m(r, g)` for `r > 0`. -/
theorem proximity_sub_le (f g : MeromorphicFun K) {r : ℝ} (hr : 0 < r) :
    proximity (f - g) r ≤ proximity f r + proximity g r := by
  rw [sub_eq_add_neg]
  simpa using proximity_add_le f (-g) hr

/-- `m(r, f ^ n) = n * m(r, f)` for `r > 0`. -/
theorem proximity_pow (f : MeromorphicFun K) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    proximity (f ^ n) r = (n : ℝ) * proximity f r := by
  rw [proximity_def, proximity_def, gaussNorm_pow f n hr, Real.posLog_pow]

/-- `m(r, ∑ i ∈ s, u i) ≤ ∑ i ∈ s, m(r, u i)` for `r > 0`. -/
theorem proximity_sum_le {ι : Type*} (s : Finset ι) (u : ι → MeromorphicFun K) {r : ℝ}
    (hr : 0 < r) :
    proximity (∑ i ∈ s, u i) r ≤ ∑ i ∈ s, proximity (u i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (proximity_add_le _ _ hr).trans (add_le_add_right ih _)

/-- `m(r, ∏ i ∈ s, u i) ≤ ∑ i ∈ s, m(r, u i)` for `r > 0`. -/
theorem proximity_prod_le {ι : Type*} (s : Finset ι) (u : ι → MeromorphicFun K) {r : ℝ}
    (hr : 0 < r) :
    proximity (∏ i ∈ s, u i) r ≤ ∑ i ∈ s, proximity (u i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [proximity_one hr]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (proximity_mul_le _ _ hr).trans (add_le_add_right ih _)

/-- `m(r, f) - m(r, 1/f) = log |f|_r` for every `f` and `r > 0`. -/
theorem proximity_sub_proximity_inv (f : MeromorphicFun K) {r : ℝ} (hr : 0 < r) :
    proximity f r - proximity f⁻¹ r = Real.log (gaussNorm f r) := by
  rw [proximity_def, proximity_def, gaussNorm_inv f hr, Real.posLog_sub_posLog_inv]

/-- Target proximity `m(r, 1/(f - a))` (meaning `m(r, f)` when `a = ⊤`). -/
noncomputable def targetProximity (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K))
    (r : ℝ) : ℝ :=
  proximity (targetRecip f a) r

/-- Unfolding of `targetProximity`. -/
theorem targetProximity_def (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K)) (r : ℝ) :
    targetProximity f a r = proximity (targetRecip f a) r := by
  rw [targetProximity]

@[simp]
theorem targetProximity_top (f : MeromorphicFun K) (r : ℝ) :
    targetProximity f ⊤ r = proximity f r := by
  rw [targetProximity_def, targetRecip_top]

@[simp]
theorem targetProximity_coe (f u : MeromorphicFun K) (r : ℝ) :
    targetProximity f (u : WithTop _) r = proximity (f - u)⁻¹ r := by
  rw [targetProximity_def, targetRecip_coe]

/-- **Non-Archimedean Logarithmic Derivative Lemma** (exact sharp form for `r ≥ 1`):
`m(r, f⁽ᵏ⁾ / f) = 0` for every `f : MeromorphicFun K`, `k : ℕ`, and `r ≥ 1`. -/
theorem proximity_iterate_deriv_div_self_eq_zero (f : MeromorphicFun K) (k : ℕ) {r : ℝ}
    (hr : 1 ≤ r) :
    proximity ((deriv^[k] f) / f) r = 0 := by
  rw [proximity_def, Real.posLog_eq_zero_iff, abs_of_nonneg (gaussNorm_nonneg _ r)]
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have hrpos : 0 < r := zero_lt_one.trans_le hr
    have hle := gaussNorm_iterate_deriv_div_le hf k hrpos
    have hpow : r⁻¹ ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hrpos.le) (inv_le_one_of_one_le₀ hr)
    exact hle.trans hpow

/-- Sharp first-order Logarithmic Derivative Lemma: `m(r, f' / f) = 0` for all `r ≥ 1`. -/
theorem proximity_deriv_div_self_eq_zero (f : MeromorphicFun K) {r : ℝ} (hr : 1 ≤ r) :
    proximity (deriv f / f) r = 0 := by
  simpa using proximity_iterate_deriv_div_self_eq_zero f 1 hr

/-- **Logarithmic Derivative Lemma** (`O(1)` form): `m(r, f⁽ᵏ⁾ / f) = O(1)` as `r → ∞`. -/
theorem proximity_iterate_deriv_div_self_isBigO_one (f : MeromorphicFun K) (k : ℕ) :
    (fun r ↦ proximity ((deriv^[k] f) / f) r) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 0 ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  simp [proximity_iterate_deriv_div_self_eq_zero f k hr]

/-- First-order Logarithmic Derivative Lemma (`O(1)` form): `m(r, f' / f) = O(1)` as `r → ∞`. -/
theorem proximity_deriv_div_self_isBigO_one (f : MeromorphicFun K) :
    (fun r ↦ proximity (deriv f / f) r) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  simpa using proximity_iterate_deriv_div_self_isBigO_one f 1

end CharacteristicDef

section CharacteristicTheory

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

/-- The Nevanlinna characteristic function `T(r, f) = m(r, f) + N(r, f)`. -/
noncomputable def characteristic (f : MeromorphicFun K) (r : ℝ) : ℝ :=
  proximity f r + valence f r

/-- Unfolding of `characteristic`. -/
theorem characteristic_def (f : MeromorphicFun K) (r : ℝ) :
    characteristic f r = proximity f r + valence f r := by
  rw [characteristic]

/-- Target characteristic `T(r, a)` for `a : WithTop (MeromorphicFun K)` (defining `T(r, ⊤) = 0`,
matching the convention that `∞` is a constant / small function with respect to every nonconstant
`f`). -/
noncomputable def targetCharacteristic (a : WithTop (MeromorphicFun K)) (r : ℝ) : ℝ :=
  match a with
  | ⊤ => 0
  | (u : MeromorphicFun K) => characteristic u r

@[simp]
theorem targetCharacteristic_top (r : ℝ) :
    targetCharacteristic (⊤ : WithTop (MeromorphicFun K)) r = 0 := by
  rw [targetCharacteristic.eq_def]

@[simp]
theorem targetCharacteristic_coe (u : MeromorphicFun K) (r : ℝ) :
    targetCharacteristic (u : WithTop (MeromorphicFun K)) r = characteristic u r := by
  rw [targetCharacteristic.eq_def]

/-- `T(r, f) ≥ 0` for `r ≥ 1`. -/
theorem characteristic_nonneg (f : MeromorphicFun K) {r : ℝ} (hr : 1 ≤ r) :
    0 ≤ characteristic f r :=
  add_nonneg (proximity_nonneg f r) (valence_nonneg f hr)

/-- `m(r, f) ≤ T(r, f)` for `r ≥ 1`. -/
theorem proximity_le_characteristic (f : MeromorphicFun K) {r : ℝ} (hr : 1 ≤ r) :
    proximity f r ≤ characteristic f r := by
  rw [characteristic_def]
  linarith [valence_nonneg f hr]

/-- `N(r, f) ≤ T(r, f)` for all `r : ℝ`. -/
theorem valence_le_characteristic (f : MeromorphicFun K) (r : ℝ) :
    valence f r ≤ characteristic f r := by
  rw [characteristic_def]
  linarith [proximity_nonneg f r]

/-- `\overline{N}(r, f) ≤ T(r, f)` for `r ≥ 1`. -/
theorem reducedValence_le_characteristic (f : MeromorphicFun K) {r : ℝ} (hr : 1 ≤ r) :
    reducedValence f r ≤ characteristic f r :=
  (reducedValence_le_valence f hr).trans (valence_le_characteristic f r)

@[simp]
theorem characteristic_zero (r : ℝ) : characteristic (0 : MeromorphicFun K) r = 0 := by
  rw [characteristic_def, proximity_zero, valence_zero, add_zero]

@[simp]
theorem characteristic_one {r : ℝ} (hr : 0 < r) : characteristic (1 : MeromorphicFun K) r = 0 := by
  rw [characteristic_def, proximity_one hr, valence_one, add_zero]

@[simp]
theorem characteristic_neg (f : MeromorphicFun K) (r : ℝ) :
    characteristic (-f) r = characteristic f r := by
  rw [characteristic_def, characteristic_def, proximity_neg, valence_neg]

@[simp]
theorem characteristic_algebraMap (c : K) {r : ℝ} (hr : 0 < r) :
    characteristic (algebraMap K (MeromorphicFun K) c) r = Real.posLog ‖c‖ := by
  rw [characteristic_def, proximity_algebraMap c hr, valence_algebraMap, add_zero]

/-- `T(r, z) = log r` for `r ≥ 1`. -/
theorem characteristic_coord {r : ℝ} (hr : 1 ≤ r) :
    characteristic (coord K) r = Real.log r := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  rw [characteristic_def, proximity_def, gaussNorm_coord hrpos, coord_def, valence_ofEntire,
    add_zero, Real.posLog_eq_log (by rw [abs_of_pos hrpos]; exact hr)]

/-- `T(r, f + g) ≤ T(r, f) + T(r, g)` for `r ≥ 1`. -/
theorem characteristic_add_le (f g : MeromorphicFun K) {r : ℝ} (hr : 1 ≤ r) :
    characteristic (f + g) r ≤ characteristic f r + characteristic g r := by
  rw [characteristic_def, characteristic_def, characteristic_def]
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  linarith [proximity_add_le f g hrpos, valence_add_le f g hr]

/-- `T(r, f - g) ≤ T(r, f) + T(r, g)` for `r ≥ 1`. -/
theorem characteristic_sub_le (f g : MeromorphicFun K) {r : ℝ} (hr : 1 ≤ r) :
    characteristic (f - g) r ≤ characteristic f r + characteristic g r := by
  rw [sub_eq_add_neg]
  simpa using characteristic_add_le f (-g) hr

/-- `T(r, f * g) ≤ T(r, f) + T(r, g)` for `r ≥ 1`. -/
theorem characteristic_mul_le (f g : MeromorphicFun K) {r : ℝ} (hr : 1 ≤ r) :
    characteristic (f * g) r ≤ characteristic f r + characteristic g r := by
  rw [characteristic_def, characteristic_def, characteristic_def]
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  linarith [proximity_mul_le f g hrpos, valence_mul_le f g hr]

/-- `T(r, ∑ i ∈ s, u i) ≤ ∑ i ∈ s, T(r, u i)` for `r ≥ 1`. -/
theorem characteristic_sum_le {ι : Type*} (s : Finset ι) (u : ι → MeromorphicFun K) {r : ℝ}
    (hr : 1 ≤ r) :
    characteristic (∑ i ∈ s, u i) r ≤ ∑ i ∈ s, characteristic (u i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (characteristic_add_le _ _ hr).trans (add_le_add_right ih _)

/-- `T(r, ∏ i ∈ s, u i) ≤ ∑ i ∈ s, T(r, u i)` for `r ≥ 1`. -/
theorem characteristic_prod_le {ι : Type*} (s : Finset ι) (u : ι → MeromorphicFun K) {r : ℝ}
    (hr : 1 ≤ r) :
    characteristic (∏ i ∈ s, u i) r ≤ ∑ i ∈ s, characteristic (u i) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [characteristic_one (zero_lt_one.trans_le hr)]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (characteristic_mul_le _ _ hr).trans (add_le_add_right ih _)

/-- Exact inversion identity (Jensen's formula for characteristic): for nonzero `f`, there exists
`C : ℝ` such that `T(r, 1/f) = T(r, f) - C` for all `r > 0`. -/
theorem characteristic_inv_eq_sub_const {f : MeromorphicFun K} (hf : f ≠ 0) :
    ∃ C : ℝ, ∀ {r : ℝ}, 0 < r → characteristic f⁻¹ r = characteristic f r - C := by
  obtain ⟨C, hPJ⟩ := poisson_jensen hf
  refine ⟨C, fun {r} hr ↦ ?_⟩
  have h1 := proximity_sub_proximity_inv f hr
  have h2 := hPJ hr
  rw [characteristic_def, characteristic_def]
  linarith

/-- `T(r, 1/f) - T(r, f) = O(1)` for nonzero `f`. -/
theorem characteristic_inv_sub_isBigO_one {f : MeromorphicFun K} (hf : f ≠ 0) :
    (fun r ↦ characteristic f⁻¹ r - characteristic f r) =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  obtain ⟨C, hC⟩ := characteristic_inv_eq_sub_const hf
  refine Asymptotics.IsBigO.of_bound |C| ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
  rw [hC hr]
  simp

/-- `|T(r, f - c) - T(r, f)| ≤ log⁺ ‖c‖` for all `r > 0` and any constant `c : K`. -/
theorem abs_characteristic_sub_algebraMap_sub_le (f : MeromorphicFun K) (c : K) {r : ℝ}
    (hr : 0 < r) :
    |characteristic (f - algebraMap K (MeromorphicFun K) c) r - characteristic f r| ≤
      Real.posLog ‖c‖ := by
  rw [characteristic_def, characteristic_def, valence_sub_algebraMap]
  have h1 : proximity (f - algebraMap K (MeromorphicFun K) c) r ≤
      proximity f r + Real.posLog ‖c‖ := by
    simpa [proximity_algebraMap c hr] using
      proximity_sub_le f (algebraMap K (MeromorphicFun K) c) hr
  have h2 : proximity f r ≤
      proximity (f - algebraMap K (MeromorphicFun K) c) r + Real.posLog ‖c‖ := by
    have hadd := proximity_add_le (f - algebraMap K (MeromorphicFun K) c)
      (algebraMap K (MeromorphicFun K) c) hr
    simpa [sub_add_cancel, proximity_algebraMap c hr] using hadd
  rw [abs_le]
  constructor <;> linarith

/-- **First Main Theorem** of non-Archimedean Nevanlinna theory: for any `f : MeromorphicFun K` and
any constant `c : K` with `f ≠ algebraMap K _ c`,
`T(r, 1/(f - c)) - T(r, f) = O(1)` as `r → ∞`. -/
theorem first_main_theorem {f : MeromorphicFun K} {c : K}
    (hfc : f ≠ algebraMap K (MeromorphicFun K) c) :
    (fun r ↦ characteristic (f - algebraMap K (MeromorphicFun K) c)⁻¹ r - characteristic f r)
      =O[atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hsub : f - algebraMap K (MeromorphicFun K) c ≠ 0 := sub_ne_zero.mpr hfc
  obtain ⟨C, hC⟩ := characteristic_inv_eq_sub_const hsub
  refine Asymptotics.IsBigO.of_bound (Real.posLog ‖c‖ + |C|) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
  rw [hC hr]
  have habs := abs_characteristic_sub_algebraMap_sub_le f c hr
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  have htri : |characteristic (f - algebraMap K (MeromorphicFun K) c) r - C - characteristic f r| ≤
      |characteristic (f - algebraMap K (MeromorphicFun K) c) r - characteristic f r| + |C| := by
    have heq : characteristic (f - algebraMap K (MeromorphicFun K) c) r - C - characteristic f r =
        (characteristic (f - algebraMap K (MeromorphicFun K) c) r - characteristic f r) + (-C) := by
      ring
    rw [heq]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  linarith

/-- `T(r, 1/(f - c)) ≤ T(r, f) + C` for all `r > 0` (explicit constant form of the First Main
Theorem). -/
theorem exists_characteristic_sub_algebraMap_inv_sub_le {f : MeromorphicFun K} {c : K}
    (hfc : f ≠ algebraMap K (MeromorphicFun K) c) :
    ∃ C : ℝ, ∀ {r : ℝ}, 0 < r →
      |characteristic (f - algebraMap K (MeromorphicFun K) c)⁻¹ r - characteristic f r| ≤ C := by
  have hsub : f - algebraMap K (MeromorphicFun K) c ≠ 0 := sub_ne_zero.mpr hfc
  obtain ⟨C, hC⟩ := characteristic_inv_eq_sub_const hsub
  refine ⟨Real.posLog ‖c‖ + |C|, fun {r} hr ↦ ?_⟩
  rw [hC hr]
  have habs := abs_characteristic_sub_algebraMap_sub_le f c hr
  have htri : |characteristic (f - algebraMap K (MeromorphicFun K) c) r - C - characteristic f r| ≤
      |characteristic (f - algebraMap K (MeromorphicFun K) c) r - characteristic f r| + |C| := by
    have heq : characteristic (f - algebraMap K (MeromorphicFun K) c) r - C - characteristic f r =
        (characteristic (f - algebraMap K (MeromorphicFun K) c) r - characteristic f r) + (-C) := by
      ring
    rw [heq]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  linarith

/-- `T(r, f ^ n) = n * T(r, f)` for all `n : ℕ` and `r ≥ 1` (for `n ≥ 1`, and also `n = 0` at
`r ≥ 1`). -/
theorem characteristic_pow (f : MeromorphicFun K) (n : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    characteristic (f ^ n) r = (n : ℝ) * characteristic f r := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  cases n with
  | zero => simp [characteristic_one hrpos]
  | succ k =>
    rw [characteristic_def, characteristic_def, proximity_pow f (k + 1) hrpos]
    have hval : valence (f ^ (k + 1)) r = ((k + 1 : ℕ) : ℝ) * valence f r := by
      rcases eq_or_ne f 0 with rfl | hf
      · simp
      · obtain ⟨h, g, hg, hc, rfl⟩ := exists_coprime_entire_rep f
        have hpow : (ofEntire K h / ofEntire K g) ^ (k + 1) =
            ofEntire K (h ^ (k + 1)) / ofEntire K (g ^ (k + 1)) := by
          rw [div_pow, map_pow, map_pow]
        have hc' : AreCoprimeEntire (h ^ (k + 1)) (g ^ (k + 1)) := by
          rw [areCoprimeEntire_def]
          intro z
          rcases (areCoprimeEntire_def h g).mp hc z with h1 | h2
          · left
            have : ((h ^ (k + 1) : PowerSeries.IsEntire.subring K) : K⟦X⟧).evalAt z =
                ((h : K⟦X⟧).evalAt z) ^ (k + 1) := by
              simpa using map_pow (PowerSeries.IsEntire.evalAtHom K z) h (k + 1)
            rw [this]
            exact pow_ne_zero _ h1
          · right
            have : ((g ^ (k + 1) : PowerSeries.IsEntire.subring K) : K⟦X⟧).evalAt z =
                ((g : K⟦X⟧).evalAt z) ^ (k + 1) := by
              simpa using map_pow (PowerSeries.IsEntire.evalAtHom K z) g (k + 1)
            rw [this]
            exact pow_ne_zero _ h2
        rw [hpow, valence_of_coprime (pow_ne_zero _ hg) hc' r, valence_of_coprime hg hc r]
        clear hpow hc' hc h hf
        induction (k + 1) with
        | zero =>
          rw [pow_zero, Nat.cast_zero, zero_mul]
          have h1 : (1 : PowerSeries.IsEntire.subring K) =
              ⟨PowerSeries.C 1, PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C 1)⟩ :=
            Subtype.ext (map_one PowerSeries.C).symm
          rw [entireValence_def, h1, entireWeightedValence_C rfl 1 r]
        | succ m ih =>
          rw [pow_succ, entireValence_mul (pow_ne_zero m hg) hg r, ih]
          push_cast
          ring
    rw [hval]
    ring

omit [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] in
/-- For any nonconstant entire series `h`, `log |h|_r → ∞` as `r → ∞` (in fact
`log |h|_r ≥ log r + C` for some constant `C` and all `r ≥ 1`). -/
private theorem exists_log_entireGaussNorm_ge_log {h : PowerSeries.IsEntire.subring K}
    (hnc : ¬ (ofEntire K h).IsConst) :
    ∃ C : ℝ, ∀ {r : ℝ}, 1 ≤ r → Real.log r + C ≤ Real.log (entireGaussNorm h r) := by
  have hex : ∃ n : ℕ, 1 ≤ n ∧ PowerSeries.coeff n (h : K⟦X⟧) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnc
    rw [isConst_def]
    refine ⟨PowerSeries.coeff 0 (h : K⟦X⟧), ?_⟩
    rw [algebraMap_eq_ofEntire, ofEntire_inj]
    apply Subtype.ext
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [hall n (Nat.one_le_iff_ne_zero.mpr hn), PowerSeries.coeff_C, ite_eq_right hn]
  obtain ⟨n, hn1, hcn⟩ := hex
  refine ⟨Real.log ‖PowerSeries.coeff n (h : K⟦X⟧)‖, fun {r} hr ↦ ?_⟩
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hle : ‖PowerSeries.coeff n (h : K⟦X⟧)‖ * r ^ n ≤ entireGaussNorm h r := by
    rw [entireGaussNorm_def]
    exact PowerSeries.le_gaussNorm norm r (h : K⟦X⟧)
      (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted ((isEntire_coe h).isRestricted r)) n
  have hpos : 0 < ‖PowerSeries.coeff n (h : K⟦X⟧)‖ * r ^ n :=
    mul_pos (norm_pos_iff.mpr hcn) (pow_pos hrpos n)
  have hlog := Real.log_le_log hpos hle
  rw [Real.log_mul (norm_pos_iff.mpr hcn).ne' (pow_pos hrpos n).ne', Real.log_pow] at hlog
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hlogr : Real.log r ≤ (n : ℝ) * Real.log r :=
    le_mul_of_one_le_left (Real.log_nonneg hr) h1n
  linarith

/-- Lower bound `log r - C ≤ T(r, f)` for any nonconstant meromorphic function `f` and `r ≥ 1`. -/
theorem exists_log_sub_const_le_characteristic {f : MeromorphicFun K} (hf : ¬ f.IsConst) :
    ∃ C : ℝ, ∀ {r : ℝ}, 1 ≤ r → Real.log r - C ≤ characteristic f r := by
  obtain ⟨h, g, hg, hc, rfl⟩ := exists_coprime_entire_rep f
  by_cases hg_const : (ofEntire K g).IsConst
  · rcases isConst_def.mp hg_const with ⟨cg, hcg⟩
    have hcg0 : cg ≠ 0 := by
      rintro rfl
      rw [map_zero, ofEntire_eq_zero_iff] at hcg
      exact hg hcg
    have hh_nc : ¬ (ofEntire K h).IsConst := by
      intro hh_const
      exact hf (hh_const.div hg_const)
    obtain ⟨C₁, hC₁⟩ := exists_log_entireGaussNorm_ge_log hh_nc
    refine ⟨Real.log ‖cg‖ - C₁, fun {r} hr ↦ ?_⟩
    have hrpos : 0 < r := zero_lt_one.trans_le hr
    have hgn : gaussNorm (ofEntire K h / ofEntire K g) r = entireGaussNorm h r / ‖cg‖ := by
      rw [gaussNorm_div _ _ hrpos, gaussNorm_ofEntire h hrpos, hcg, gaussNorm_algebraMap cg hrpos]
    have hlog : Real.log (gaussNorm (ofEntire K h / ofEntire K g) r) ≤
        characteristic (ofEntire K h / ofEntire K g) r := by
      calc Real.log (gaussNorm (ofEntire K h / ofEntire K g) r)
          ≤ Real.posLog (gaussNorm (ofEntire K h / ofEntire K g) r) := by
            rw [Real.posLog_apply]; exact le_max_right _ _
        _ ≤ characteristic (ofEntire K h / ofEntire K g) r :=
            proximity_le_characteristic _ hr
    have hh0 : h ≠ 0 := by rintro rfl; exact hh_nc (by simp)
    rw [hgn, Real.log_div (entireGaussNorm_pos hh0 hrpos).ne' (norm_pos_iff.mpr hcg0).ne'] at hlog
    linarith [hC₁ hr]
  · obtain ⟨C₁, hC₁⟩ := exists_log_entireGaussNorm_ge_log hg_const
    refine ⟨Real.log ‖entireLeadingCoeff g‖ - C₁, fun {r} hr ↦ ?_⟩
    have hrpos : 0 < r := zero_lt_one.trans_le hr
    have hval : valence (ofEntire K h / ofEntire K g) r = entireValence g r :=
      valence_of_coprime hg hc r
    have hPJ := entire_poisson_jensen hg hrpos
    have hle := valence_le_characteristic (ofEntire K h / ofEntire K g) r
    linarith [hC₁ hr]

/-- For every nonconstant meromorphic function `f`, `T(r, f) → ∞` as `r → ∞`. -/
theorem tendsto_characteristic_atTop {f : MeromorphicFun K} (hf : ¬ f.IsConst) :
    Tendsto (characteristic f) atTop atTop := by
  obtain ⟨C, hC⟩ := exists_log_sub_const_le_characteristic hf
  have hlog : Tendsto (fun r : ℝ ↦ Real.log r - C) atTop atTop :=
    Real.tendsto_log_atTop.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  exact hC hr

/-- For every nonconstant meromorphic function `f`, `0 < T(r, f)` eventually as `r → ∞`. -/
theorem eventually_characteristic_pos {f : MeromorphicFun K} (hf : ¬ f.IsConst) :
    ∀ᶠ r in atTop, 0 < characteristic f r :=
  (tendsto_characteristic_atTop hf).eventually (Filter.eventually_gt_atTop 0)

/-- `T(r, f') ≤ 2 * T(r, f)` for all `r ≥ 1` in characteristic zero (even better than `+ O(1)`
because `m(r, f'/f) = 0` for `r ≥ 1`!). -/
theorem characteristic_deriv_le [CharZero K] (f : MeromorphicFun K) {r : ℝ} (hr : 1 ≤ r) :
    characteristic (deriv f) r ≤ 2 * characteristic f r := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hm : proximity (deriv f) r ≤ proximity f r := by
    have hfac : deriv f = (deriv f / f) * f := (div_mul_cancel₀ _ hf).symm
    calc proximity (deriv f) r
        = proximity ((deriv f / f) * f) r := by rw [← hfac]
      _ ≤ proximity (deriv f / f) r + proximity f r := proximity_mul_le _ _ hrpos
      _ = proximity f r := by rw [proximity_deriv_div_self_eq_zero f hr, zero_add]
  have hN : valence (deriv f) r ≤ 2 * valence f r := by
    rw [valence_def, valence_def]
    simpa using weightedValence_le_of_pointwise (w₁ := id) (w₂ := id) (c₁ := 1) (c₂ := 2)
      rfl rfl (f₁ := deriv f) (f₂ := f)
      (fun z ↦ by
        simp only [one_mul, id_eq]
        exact_mod_cast poleOrder_deriv_le f z) hr
  rw [characteristic_def, characteristic_def]
  linarith [proximity_nonneg f r]

/-- Sharper bound `T(r, f') ≤ T(r, f) + \overline{N}(r, f)` for all `r ≥ 1`
in characteristic zero. -/
theorem characteristic_deriv_le_add_reducedValence [CharZero K] (f : MeromorphicFun K) {r : ℝ}
    (hr : 1 ≤ r) :
    characteristic (deriv f) r ≤ characteristic f r + reducedValence f r := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hm : proximity (deriv f) r ≤ proximity f r := by
    have hfac : deriv f = (deriv f / f) * f := (div_mul_cancel₀ _ hf).symm
    calc proximity (deriv f) r
        = proximity ((deriv f / f) * f) r := by rw [← hfac]
      _ ≤ proximity (deriv f / f) r + proximity f r := proximity_mul_le _ _ hrpos
      _ = proximity f r := by rw [proximity_deriv_div_self_eq_zero f hr, zero_add]
  have hN : valence (deriv f) r ≤ valence f r + reducedValence f r := by
    have h := sum_weightedValence_le_of_pointwise
      (s := ({0} : Finset (Fin 1))) (t := (Finset.univ : Finset (Fin 2)))
      (a := fun _ ↦ 1) (w := fun _ ↦ id) (u := fun _ ↦ deriv f)
      (b := fun _ ↦ 1) (v := ![id, fun m ↦ if m = 0 then 0 else 1]) (f := ![f, f])
      (fun _ _ ↦ rfl) (fun j _ ↦ by fin_cases j <;> simp) (fun z ↦ by
        simp only [Finset.sum_singleton, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, id_eq]
        exact_mod_cast poleOrder_deriv_le_add_one f z) hr
    simpa [valence_def, reducedValence_def, Fin.sum_univ_two] using h
  rw [characteristic_def, characteristic_def]
  linarith

end CharacteristicTheory

section SmallFunctions

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

/-- An error quantity `S : ℝ → ℝ` is `S(r, f)` (denoted `IsSmallError f S`) if
`S =o[atTop] characteristic f`, i.e., `S(r) = o(T(r, f))` as `r → ∞`. -/
def IsSmallError (f : MeromorphicFun K) (S : ℝ → ℝ) : Prop :=
  S =o[atTop] characteristic f

/-- Unfolding of `IsSmallError`. -/
theorem isSmallError_def {f : MeromorphicFun K} {S : ℝ → ℝ} :
    IsSmallError f S ↔ S =o[atTop] characteristic f :=
  Iff.rfl

/-- A target `a : WithTop (MeromorphicFun K)` is a *small function with respect to `f`* if
`T(r, a) = S(r, f)` (where `T(r, ⊤) = 0`, so `∞` is automatically small with respect to every
function). -/
def IsSmallFun (f : MeromorphicFun K) (a : WithTop (MeromorphicFun K)) : Prop :=
  IsSmallError f (targetCharacteristic a)

/-- Unfolding of `IsSmallFun`. -/
theorem isSmallFun_def {f : MeromorphicFun K} {a : WithTop (MeromorphicFun K)} :
    IsSmallFun f a ↔ IsSmallError f (targetCharacteristic a) :=
  Iff.rfl

/-- For a finite function `u : MeromorphicFun K`, `IsSmallFun f u ↔ T(r, u) = o(T(r, f))`. -/
theorem isSmallFun_coe_iff {f u : MeromorphicFun K} :
    IsSmallFun f (u : WithTop (MeromorphicFun K)) ↔ IsSmallError f (characteristic u) := by
  have heq : targetCharacteristic (u : WithTop (MeromorphicFun K)) = characteristic u :=
    funext fun r ↦ targetCharacteristic_coe u r
  rw [isSmallFun_def, heq]

@[simp]
theorem isSmallError_zero (f : MeromorphicFun K) : IsSmallError f (fun _ ↦ 0) :=
  Asymptotics.isLittleO_zero _ _

@[simp]
theorem isSmallFun_top (f : MeromorphicFun K) : IsSmallFun f ⊤ := by
  have heq : targetCharacteristic (⊤ : WithTop (MeromorphicFun K)) = fun _ ↦ 0 :=
    funext targetCharacteristic_top
  rw [isSmallFun_def, heq]
  exact isSmallError_zero f

theorem IsSmallError.add {f : MeromorphicFun K} {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsSmallError f S₁) (h₂ : IsSmallError f S₂) :
    IsSmallError f (fun r ↦ S₁ r + S₂ r) :=
  Asymptotics.IsLittleO.add h₁ h₂

theorem IsSmallError.sub {f : MeromorphicFun K} {S₁ S₂ : ℝ → ℝ}
    (h₁ : IsSmallError f S₁) (h₂ : IsSmallError f S₂) :
    IsSmallError f (fun r ↦ S₁ r - S₂ r) :=
  Asymptotics.IsLittleO.sub h₁ h₂

theorem IsSmallError.neg {f : MeromorphicFun K} {S : ℝ → ℝ} (h : IsSmallError f S) :
    IsSmallError f (fun r ↦ -S r) :=
  Asymptotics.IsLittleO.neg_left h

theorem IsSmallError.const_mul {f : MeromorphicFun K} {S : ℝ → ℝ} (c : ℝ)
    (h : IsSmallError f S) :
    IsSmallError f (fun r ↦ c * S r) :=
  Asymptotics.IsLittleO.const_mul_left h c

theorem IsSmallError.mul_const {f : MeromorphicFun K} {S : ℝ → ℝ} (c : ℝ)
    (h : IsSmallError f S) :
    IsSmallError f (fun r ↦ S r * c) := by
  simpa [mul_comm] using h.const_mul c

theorem IsSmallError.sum {ι : Type*} (s : Finset ι) {f : MeromorphicFun K} (S : ι → ℝ → ℝ)
    (h : ∀ i ∈ s, IsSmallError f (S i)) :
    IsSmallError f (fun r ↦ ∑ i ∈ s, S i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun r ↦ ∑ i ∈ insert a s, S i r) = fun r ↦ S a r + ∑ i ∈ s, S i r := by
      funext r; exact Finset.sum_insert ha
    rw [hsum]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Any bounded (`O(1)`) error is `S(r, f)` whenever `f` is nonconstant. -/
theorem isSmallError_of_isBigO_one {f : MeromorphicFun K} (hf : ¬ f.IsConst) {S : ℝ → ℝ}
    (hS : S =O[atTop] (fun _ : ℝ ↦ (1 : ℝ))) :
    IsSmallError f S := by
  have h1 : (fun _ : ℝ ↦ (1 : ℝ)) =o[atTop] characteristic f := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [(tendsto_characteristic_atTop hf).eventually (Filter.eventually_ge_atTop c⁻¹),
      eventually_characteristic_pos hf] with r hr hpos
    rw [Real.norm_eq_abs, abs_one, Real.norm_eq_abs, abs_of_pos hpos]
    have hcpos : 0 < c := hc
    have := mul_le_mul_of_nonneg_left hr hcpos.le
    rwa [mul_inv_cancel₀ hcpos.ne'] at this
  exact hS.trans_isLittleO h1

/-- Every constant function `r ↦ C` is `S(r, f)` whenever `f` is nonconstant. -/
theorem isSmallError_const {f : MeromorphicFun K} (hf : ¬ f.IsConst) (C : ℝ) :
    IsSmallError f (fun _ ↦ C) :=
  isSmallError_of_isBigO_one hf
    (Asymptotics.IsBigO.of_bound |C| (Eventually.of_forall fun _ ↦ by simp))

/-- Comparison for `IsSmallError`: if `0 ≤ g r ≤ S r` eventually and `IsSmallError f S`, then
`IsSmallError f g`. -/
theorem isSmallError_of_eventually_nonneg_le {f : MeromorphicFun K} {g S : ℝ → ℝ}
    (h0 : ∀ᶠ r in atTop, 0 ≤ g r) (hle : ∀ᶠ r in atTop, g r ≤ S r) (hS : IsSmallError f S) :
    IsSmallError f g := by
  have hO : g =O[atTop] S := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [h0, hle] with r hr0 hrle
    rw [Real.norm_eq_abs, abs_of_nonneg hr0, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (hr0.trans hrle)]
    exact hrle
  exact hO.trans_isLittleO hS

/-- Absolute-value comparison for `IsSmallError`: if `|g r| ≤ S r` eventually and
`IsSmallError f S`, then `IsSmallError f g`. -/
theorem isSmallError_of_eventually_abs_le {f : MeromorphicFun K} {g S : ℝ → ℝ}
    (hle : ∀ᶠ r in atTop, |g r| ≤ S r) (hS : IsSmallError f S) :
    IsSmallError f g := by
  have hO : g =O[atTop] S := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [hle] with r hr
    rw [Real.norm_eq_abs, one_mul, Real.norm_eq_abs, abs_of_nonneg ((abs_nonneg _).trans hr)]
    exact hr
  exact hO.trans_isLittleO hS

/-- Squeeze theorem for `IsSmallError`: if `S₁ r ≤ g r ≤ S₂ r` eventually with `S₁, S₂` both
`S(r, f)`, then `g` is `S(r, f)`. -/
theorem isSmallError_of_eventually_le_le {f : MeromorphicFun K} {g S₁ S₂ : ℝ → ℝ}
    (h1 : ∀ᶠ r in atTop, S₁ r ≤ g r) (h2 : ∀ᶠ r in atTop, g r ≤ S₂ r)
    (hS₁ : IsSmallError f S₁) (hS₂ : IsSmallError f S₂) :
    IsSmallError f g := by
  have hdiff : IsSmallError f (fun r ↦ g r - S₁ r) :=
    isSmallError_of_eventually_nonneg_le
      (by filter_upwards [h1] with r hr; linarith)
      (by filter_upwards [h2] with r hr; linarith)
      (hS₂.sub hS₁)
  simpa using hdiff.add hS₁

/-- If `c * T(r, f) ≤ S(r)` eventually for some `c > 0` and `IsSmallError f S`, then `f` must be
constant. -/
theorem false_of_mul_characteristic_le_isSmallError {f : MeromorphicFun K} (hf : ¬ f.IsConst)
    {c : ℝ} (hc : 0 < c) {S : ℝ → ℝ} (hS : IsSmallError f S)
    (hle : ∀ᶠ r in atTop, c * characteristic f r ≤ S r) : False := by
  have hlt := (Asymptotics.isLittleO_iff.mp hS) (half_pos hc)
  have hev := (hlt.and hle).and (eventually_characteristic_pos hf)
  obtain ⟨r, ⟨⟨hSr, hcr⟩, hpos⟩⟩ := hev.exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpos] at hSr
  have hle' : c * characteristic f r ≤ |S r| := hcr.trans (le_abs_self _)
  nlinarith

/-- Two-function contradiction principle: if `c * (T(r, f) + T(r, g)) ≤ S₁(r) + S₂(r)` eventually
for `c > 0`, `IsSmallError f S₁`, `IsSmallError g S₂`, and both `f, g` are nonconstant, then
`False`. -/
theorem false_of_mul_add_characteristic_le_isSmallError {f g : MeromorphicFun K}
    (hf : ¬ f.IsConst) (hg : ¬ g.IsConst) {c : ℝ} (hc : 0 < c) {S₁ S₂ : ℝ → ℝ}
    (hS₁ : IsSmallError f S₁) (hS₂ : IsSmallError g S₂)
    (hle : ∀ᶠ r in atTop, c * (characteristic f r + characteristic g r) ≤ S₁ r + S₂ r) :
    False := by
  have h1 := (Asymptotics.isLittleO_iff.mp hS₁) (half_pos hc)
  have h2 := (Asymptotics.isLittleO_iff.mp hS₂) (half_pos hc)
  have hev := (((h1.and h2).and hle).and (eventually_characteristic_pos hf)).and
    (eventually_characteristic_pos hg)
  obtain ⟨r, ⟨⟨⟨⟨h1r, h2r⟩, hcr⟩, hpf⟩, hpg⟩⟩ := hev.exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpf] at h1r
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpg] at h2r
  have h1' : S₁ r ≤ |S₁ r| := le_abs_self _
  have h2' : S₂ r ≤ |S₂ r| := le_abs_self _
  nlinarith

/-- Every constant `c : K` is a small function with respect to any nonconstant `f`. -/
theorem isSmallFun_algebraMap {f : MeromorphicFun K} (hf : ¬ f.IsConst) (c : K) :
    IsSmallFun f (algebraMap K (MeromorphicFun K) c : MeromorphicFun K) := by
  rw [isSmallFun_coe_iff]
  refine isSmallError_of_isBigO_one hf ?_
  refine Asymptotics.IsBigO.of_bound (Real.posLog ‖c‖) ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
  rw [characteristic_algebraMap c hr, Real.norm_eq_abs, abs_of_nonneg Real.posLog_nonneg,
    Real.norm_eq_abs, abs_one, mul_one]

/-- `0` is small with respect to every `f`. -/
@[simp]
theorem isSmallFun_zero (f : MeromorphicFun K) :
    IsSmallFun f (0 : WithTop (MeromorphicFun K)) := by
  rw [← WithTop.coe_zero, isSmallFun_coe_iff]
  have heq : characteristic (0 : MeromorphicFun K) = fun _ ↦ 0 := funext characteristic_zero
  rw [heq]
  exact isSmallError_zero f

/-- `1` is small with respect to every nonconstant `f`. -/
theorem isSmallFun_one {f : MeromorphicFun K} (hf : ¬ f.IsConst) :
    IsSmallFun f ((1 : MeromorphicFun K) : WithTop (MeromorphicFun K)) := by
  simpa using isSmallFun_algebraMap hf 1

/-- If `a` is small with respect to `f`, then `m(r, a) = S(r, f)`. -/
theorem IsSmallFun.proximity {f a : MeromorphicFun K}
    (ha : IsSmallFun f (a : WithTop (MeromorphicFun K))) :
    IsSmallError f (proximity a) :=
  isSmallError_of_eventually_nonneg_le
    (Eventually.of_forall fun r ↦ proximity_nonneg a r)
    (by filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
        exact proximity_le_characteristic a hr)
    (isSmallFun_coe_iff.mp ha)

/-- If `a` is small with respect to `f`, then `N(r, a) = S(r, f)`. -/
theorem IsSmallFun.valence {f a : MeromorphicFun K}
    (ha : IsSmallFun f (a : WithTop (MeromorphicFun K))) :
    IsSmallError f (valence a) :=
  isSmallError_of_eventually_nonneg_le
    (by filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
        exact valence_nonneg a hr)
    (Eventually.of_forall fun r ↦ valence_le_characteristic a r)
    (isSmallFun_coe_iff.mp ha)

/-- If `a` is small with respect to `f`, then `\overline{N}(r, a) = S(r, f)`. -/
theorem IsSmallFun.reducedValence {f a : MeromorphicFun K}
    (ha : IsSmallFun f (a : WithTop (MeromorphicFun K))) :
    IsSmallError f (reducedValence a) :=
  isSmallError_of_eventually_nonneg_le
    (by filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
        exact reducedValence_nonneg a hr)
    (by filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
        exact reducedValence_le_characteristic a hr)
    (isSmallFun_coe_iff.mp ha)

/-- Closure of small functions under negation. -/
theorem IsSmallFun.neg {f a : MeromorphicFun K}
    (ha : IsSmallFun f (a : WithTop (MeromorphicFun K))) :
    IsSmallFun f ((-a : MeromorphicFun K) : WithTop (MeromorphicFun K)) := by
  rw [isSmallFun_coe_iff] at ha ⊢
  have heq : characteristic (-a) = characteristic a := funext fun r ↦ characteristic_neg a r
  rwa [heq]

/-- Closure of small functions under addition. -/
theorem IsSmallFun.add {f a b : MeromorphicFun K}
    (ha : IsSmallFun f (a : WithTop (MeromorphicFun K)))
    (hb : IsSmallFun f (b : WithTop (MeromorphicFun K))) :
    IsSmallFun f ((a + b : MeromorphicFun K) : WithTop (MeromorphicFun K)) := by
  rw [isSmallFun_coe_iff] at ha hb ⊢
  exact isSmallError_of_eventually_nonneg_le
    (by filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
        exact characteristic_nonneg (a + b) hr)
    (by filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
        exact characteristic_add_le a b hr)
    (ha.add hb)

/-- Closure of small functions under subtraction. -/
theorem IsSmallFun.sub {f a b : MeromorphicFun K}
    (ha : IsSmallFun f (a : WithTop (MeromorphicFun K)))
    (hb : IsSmallFun f (b : WithTop (MeromorphicFun K))) :
    IsSmallFun f ((a - b : MeromorphicFun K) : WithTop (MeromorphicFun K)) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

/-- Closure of small functions under multiplication. -/
theorem IsSmallFun.mul {f a b : MeromorphicFun K}
    (ha : IsSmallFun f (a : WithTop (MeromorphicFun K)))
    (hb : IsSmallFun f (b : WithTop (MeromorphicFun K))) :
    IsSmallFun f ((a * b : MeromorphicFun K) : WithTop (MeromorphicFun K)) := by
  rw [isSmallFun_coe_iff] at ha hb ⊢
  exact isSmallError_of_eventually_nonneg_le
    (by filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
        exact characteristic_nonneg (a * b) hr)
    (by filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
        exact characteristic_mul_le a b hr)
    (ha.add hb)

/-- Closure of small functions under inversion (for nonconstant `f`). -/
theorem IsSmallFun.inv {f a : MeromorphicFun K} (hf : ¬ f.IsConst)
    (ha : IsSmallFun f (a : WithTop (MeromorphicFun K))) :
    IsSmallFun f ((a⁻¹ : MeromorphicFun K) : WithTop (MeromorphicFun K)) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp
  · rw [isSmallFun_coe_iff] at ha ⊢
    have hdiff : IsSmallError f (fun r ↦ characteristic a⁻¹ r - characteristic a r) :=
      isSmallError_of_isBigO_one hf (characteristic_inv_sub_isBigO_one ha0)
    simpa using hdiff.add ha

/-- Closure of small functions under division (for nonconstant `f`). -/
theorem IsSmallFun.div {f a b : MeromorphicFun K} (hf : ¬ f.IsConst)
    (ha : IsSmallFun f (a : WithTop (MeromorphicFun K)))
    (hb : IsSmallFun f (b : WithTop (MeromorphicFun K))) :
    IsSmallFun f ((a / b : MeromorphicFun K) : WithTop (MeromorphicFun K)) := by
  rw [div_eq_mul_inv]
  exact ha.mul (hb.inv hf)

/-- Closure of small functions under differentiation (in characteristic zero). -/
theorem IsSmallFun.deriv [CharZero K] {f a : MeromorphicFun K}
    (ha : IsSmallFun f (a : WithTop (MeromorphicFun K))) :
    IsSmallFun f ((PaperLib.NonarchimedeanNevanlinna.deriv a : MeromorphicFun K) :
      WithTop (MeromorphicFun K)) := by
  rw [isSmallFun_coe_iff] at ha ⊢
  exact isSmallError_of_eventually_nonneg_le
    (by filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
        exact characteristic_nonneg (PaperLib.NonarchimedeanNevanlinna.deriv a) hr)
    (by filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
        exact characteristic_deriv_le a hr)
    (ha.const_mul 2)

/-- A nonconstant meromorphic function `f` is never small with respect to itself. -/
theorem not_isSmallFun_self {f : MeromorphicFun K} (hf : ¬ f.IsConst) :
    ¬ IsSmallFun f (f : WithTop (MeromorphicFun K)) := by
  intro hsmall
  exact false_of_mul_characteristic_le_isSmallError hf zero_lt_one
    (isSmallFun_coe_iff.mp hsmall) (Eventually.of_forall fun r ↦ by linarith)

/-- Small-target First Main Theorem: if `a` is small with respect to nonconstant `f` (including
`a = ⊤`), then `|T(r, targetRecip f a) - T(r, f)| = S(r, f)` (and in particular
`m(r, 1/(f - a)) + N(r, 1/(f - a)) = T(r, f) + S(r, f)`). -/
theorem target_characteristic_sub_isSmallError {f : MeromorphicFun K} (hf : ¬ f.IsConst)
    {a : WithTop (MeromorphicFun K)} (ha : IsSmallFun f a) :
    IsSmallError f (fun r ↦ characteristic (targetRecip f a) r - characteristic f r) := by
  cases a with
  | top => simp
  | coe u =>
    have hfu : f - u ≠ 0 := by
      intro h0
      have heq : f = u := sub_eq_zero.mp h0
      exact not_isSmallFun_self hf (heq ▸ ha)
    have hinv : IsSmallError f (fun r ↦ characteristic (f - u)⁻¹ r - characteristic (f - u) r) :=
      isSmallError_of_isBigO_one hf (characteristic_inv_sub_isBigO_one hfu)
    have hsub : IsSmallError f (fun r ↦ characteristic (f - u) r - characteristic f r) := by
      refine isSmallError_of_eventually_abs_le (S := characteristic u) ?_ (isSmallFun_coe_iff.mp ha)
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
      rw [abs_le]
      have h1 := characteristic_sub_le f u hr
      have h2 : characteristic f r ≤ characteristic (f - u) r + characteristic u r := by
        simpa [sub_add_cancel] using characteristic_add_le (f - u) u hr
      constructor <;> linarith
    have heq : (fun r ↦ characteristic (targetRecip f (u : WithTop _)) r - characteristic f r) =
        fun r ↦ (characteristic (f - u)⁻¹ r - characteristic (f - u) r) +
          (characteristic (f - u) r - characteristic f r) := by
      funext r
      simp
    rw [heq]
    exact hinv.add hsub

/-- For any small target `a` of nonconstant `f`,
`N(r, 1/(f - a)) ≤ T(r, f) + S(r, f)` (specifically, `∃ S, IsSmallError f S ∧ ...`). -/
theorem targetValence_le_characteristic_add_isSmallError {f : MeromorphicFun K} (hf : ¬ f.IsConst)
    {a : WithTop (MeromorphicFun K)} (ha : IsSmallFun f a) :
    ∃ S : ℝ → ℝ, IsSmallError f S ∧ ∀ r : ℝ, targetValence f a r ≤ characteristic f r + S r := by
  refine ⟨fun r ↦ characteristic (targetRecip f a) r - characteristic f r,
    target_characteristic_sub_isSmallError hf ha, fun r ↦ ?_⟩
  rw [targetValence_def]
  linarith [valence_le_characteristic (targetRecip f a) r]

/-- If `T(r, f) - T(r, g) = S(r, f)`, then `IsSmallError f S ↔ IsSmallError g S` whenever
`f, g` are nonconstant. -/
theorem isSmallError_iff_of_characteristic_sub {f g : MeromorphicFun K}
    (hf : ¬ f.IsConst) (hg : ¬ g.IsConst)
    (hdiff : IsSmallError f (fun r ↦ characteristic g r - characteristic f r)) :
    ∀ {S : ℝ → ℝ}, IsSmallError f S ↔ IsSmallError g S := by
  have hO1 : characteristic g =O[atTop] characteristic f := by
    have h := hdiff.isBigO.add (Asymptotics.isBigO_refl (characteristic f) atTop)
    simpa [sub_add_cancel] using h
  have hO2 : characteristic f =O[atTop] characteristic g := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    have hlt := (Asymptotics.isLittleO_iff.mp hdiff) (by norm_num : (0 : ℝ) < 1 / 2)
    filter_upwards [hlt, eventually_characteristic_pos hf, eventually_characteristic_pos hg]
      with r hr hpf hpg
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpf] at hr ⊢
    rw [abs_of_pos hpg]
    have hlo : -(1 / 2 * characteristic f r) ≤ characteristic g r - characteristic f r :=
      (abs_le.mp hr).1
    linarith
  intro S
  exact ⟨fun hS ↦ hS.trans_isBigO hO2, fun hS ↦ hS.trans_isBigO hO1⟩

end SmallFunctions

end PaperLib.NonarchimedeanNevanlinna
