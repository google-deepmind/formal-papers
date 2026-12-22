module

public import PaperLib.Probability.Moments.StieltjesMoment
public import PaperLib.RingTheory.PowerSeries.BinomialJFraction

import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import PaperLib.Probability.Moments.ShohatTamarkin
import PaperLib.RingTheory.PowerSeries.PairedHankel
import PaperLib.RingTheory.PowerSeries.StieltjesHankel
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Stieltjes Continued-Fraction Moment Theorem

This module develops Stieltjes's 1894 continued-fraction characterization of moment sequences on
`[0, ∞)` in `ℝ` under standard Lean axioms:

1. Algebraic S-fraction tools (`PowerSeries` namespace): finite-prefix congruence of `sFracNum` and
   `sFracDen`, exact finite-prefix sensitivity of `sFraction` coefficients, exact rational identity
   when an S-fraction parameter vanishes, and scaling compatibility `sFraction (fun k ↦ r * α k)`.
2. **Stieltjes's 1894 theorem** (`MeasureTheory.exists_representsStieltjesMoment_iff_sFraction`,
   `MeasureTheory.exists_representsStieltjesMoment_of_sFraction`,
   `PowerSeries.eq_of_sFraction_repr_eq`): a sequence `a : ℕ → ℝ` is a Stieltjes moment sequence
   on `[0, ∞)` if and only if `mk a = C c * sFraction α` for some `c ≥ 0` and standard
   nonnegative `α : ℕ → ℝ`, uniquely when `a 0 ≠ 0`.

## Main declarations

* `PowerSeries.sFracNum_congr`, `PowerSeries.sFracDen_congr`,
  `PowerSeries.coeff_sFraction_congr`, `PowerSeries.coeff_succ_sFraction_sub`,
  `PowerSeries.sFraction_mul_sFracNum_eq_sFracDen_of_eq_zero`, `PowerSeries.sFraction_const_mul`
* `PowerSeries.eq_of_sFraction_repr_eq`,
  `MeasureTheory.exists_representsStieltjesMoment_of_sFraction`,
  `MeasureTheory.exists_representsStieltjesMoment_iff_sFraction`

## References

* Alan D. Sokal, James Walrad, *Continued-fraction characterization of Stieltjes moment
  sequences with support in $[\xi, \infty)$*, arXiv:2404.12131 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open PaperLib.Polynomial

open scoped BigOperators ENNReal NNReal Polynomial

section PowerSeriesAlgebra

namespace PowerSeries

open PaperLib.PowerSeries

section CommRingAlgebra

variable {R : Type*} [CommRing R]

private lemma sFracNum_sFracDen_congr_aux {d₁ d₂ : ℕ → R} (m : ℕ)
    (hd : ∀ j < m, d₁ j = d₂ j) :
    sFracNum d₁ m = sFracNum d₂ m ∧ sFracDen d₁ m = sFracDen d₂ m := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp [hd 0 (Nat.zero_lt_one)]
  | more k ih0 ih1 =>
    have h0 := ih0 fun j hj ↦ hd j (by omega)
    have h1 := ih1 fun j hj ↦ hd j (by omega)
    have hdk : d₁ (k + 1) = d₂ (k + 1) := hd (k + 1) (by omega)
    exact ⟨by simp [h0.1, h1.1, hdk], by simp [h0.2, h1.2, hdk]⟩

/-- Finite-prefix congruence for `PowerSeries.sFracNum`: `sFracNum d m` depends only on `d j` for
`j < m`. -/
theorem sFracNum_congr {d₁ d₂ : ℕ → R} {m : ℕ} (hd : ∀ j < m, d₁ j = d₂ j) :
    sFracNum d₁ m = sFracNum d₂ m :=
  (sFracNum_sFracDen_congr_aux m hd).1

/-- Finite-prefix congruence for `PowerSeries.sFracDen`: `sFracDen d m` depends only on `d j` for
`j < m`. -/
theorem sFracDen_congr {d₁ d₂ : ℕ → R} {m : ℕ} (hd : ∀ j < m, d₁ j = d₂ j) :
    sFracDen d₁ m = sFracDen d₂ m :=
  (sFracNum_sFracDen_congr_aux m hd).2

private lemma coeff_sFraction_sub_mul_sFracNum_eq_zero {d₁ d₂ : ℕ → R} {m k : ℕ}
    (hd : ∀ j < m, d₁ j = d₂ j) (hk : k ≤ m) :
    coeff k ((sFraction d₁ - sFraction d₂) * (sFracNum d₁ m : R⟦X⟧)) = 0 := by
  have hN : sFracNum d₁ m = sFracNum d₂ m := sFracNum_congr hd
  have hD : sFracDen d₁ m = sFracDen d₂ m := sFracDen_congr hd
  have hid : (sFraction d₁ - sFraction d₂) * (sFracNum d₁ m : R⟦X⟧) =
      (stieltjesUnit d₁ * (sFracNum d₁ m : R⟦X⟧) - (sFracDen d₁ m : R⟦X⟧)) -
        (stieltjesUnit d₂ * (sFracNum d₂ m : R⟦X⟧) - (sFracDen d₂ m : R⟦X⟧)) := by
    rw [stieltjesUnit_eq_sFraction, stieltjesUnit_eq_sFraction, hN, hD]
    ring
  rw [hid, map_sub, coeff_stieltjesUnit_mul_sFracNum_sub_sFracDen_eq_zero d₁ hk,
    coeff_stieltjesUnit_mul_sFracNum_sub_sFracDen_eq_zero d₂ hk, sub_zero]

/-- Finite-prefix agreement of S-fractions: if `d₁ j = d₂ j` for all `j < m`, then
`coeff k (sFraction d₁) = coeff k (sFraction d₂)` for all `k ≤ m`. -/
theorem coeff_sFraction_congr {d₁ d₂ : ℕ → R} {m k : ℕ} (hd : ∀ j < m, d₁ j = d₂ j)
    (hk : k ≤ m) :
    coeff k (sFraction d₁) = coeff k (sFraction d₂) := by
  induction k using Nat.strong_induction_on with | ind k ih =>
  have hmul := coeff_sFraction_sub_mul_sFracNum_eq_zero hd hk
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    Nat.sub_self, Polynomial.coeff_coe, coeff_zero_sFracNum, mul_one] at hmul
  have hprev : ∑ i ∈ Finset.range k,
      coeff i (sFraction d₁ - sFraction d₂) * coeff (k - i) (sFracNum d₁ m : R⟦X⟧) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hik : i < k := Finset.mem_range.mp hi
      rw [map_sub, ih i hik (hik.le.trans hk), sub_self, zero_mul]
  rw [hprev, zero_add, map_sub, sub_eq_zero] at hmul
  exact hmul

/-- First-difference sensitivity of S-fractions: if `d₁ j = d₂ j` for all `j < m`, then
`coeff (m + 1) (sFraction d₁) - coeff (m + 1) (sFraction d₂) =`
`(∏ j ∈ Finset.range m, d₁ j) * (d₁ m - d₂ m)`. -/
theorem coeff_succ_sFraction_sub {d₁ d₂ : ℕ → R} {m : ℕ} (hd : ∀ j < m, d₁ j = d₂ j) :
    coeff (m + 1) (sFraction d₁) - coeff (m + 1) (sFraction d₂) =
      (∏ j ∈ Finset.range m, d₁ j) * (d₁ m - d₂ m) := by
  have hN : sFracNum d₁ m = sFracNum d₂ m := sFracNum_congr hd
  have hD : sFracDen d₁ m = sFracDen d₂ m := sFracDen_congr hd
  have hid : (sFraction d₁ - sFraction d₂) * (sFracNum d₁ m : R⟦X⟧) =
      (stieltjesUnit d₁ * (sFracNum d₁ m : R⟦X⟧) - (sFracDen d₁ m : R⟦X⟧)) -
        (stieltjesUnit d₂ * (sFracNum d₂ m : R⟦X⟧) - (sFracDen d₂ m : R⟦X⟧)) := by
    rw [stieltjesUnit_eq_sFraction, stieltjesUnit_eq_sFraction, hN, hD]
    ring
  have hlhs : coeff (m + 1) ((sFraction d₁ - sFraction d₂) * (sFracNum d₁ m : R⟦X⟧)) =
      coeff (m + 1) (sFraction d₁) - coeff (m + 1) (sFraction d₂) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Nat.sub_self, Polynomial.coeff_coe, coeff_zero_sFracNum, mul_one]
    have hprev : ∑ i ∈ Finset.range (m + 1),
        coeff i (sFraction d₁ - sFraction d₂) *
          coeff (m + 1 - i) (sFracNum d₁ m : R⟦X⟧) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [map_sub, coeff_sFraction_congr hd him, sub_self, zero_mul]
    rw [hprev, zero_add, map_sub]
  have hcon := congrArg (coeff (m + 1)) hid
  rw [hlhs, map_sub, coeff_succ_stieltjesUnit_mul_sFracNum_sub_sFracDen,
    coeff_succ_stieltjesUnit_mul_sFracNum_sub_sFracDen] at hcon
  have hprod2 : ∏ j ∈ Finset.range (m + 1), d₂ j =
      (∏ j ∈ Finset.range m, d₁ j) * d₂ m := by
    rw [Finset.prod_range_succ]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ (hd j (Finset.mem_range.mp hj)).symm
  rw [hcon, Finset.prod_range_succ, hprod2]
  ring

private lemma sFraction_mul_trunc_aux (d : ℕ → R) (m : ℕ) :
    let T : ℕ → R⟦X⟧ := fun k ↦ sFraction fun j ↦ d (k + j)
    T 0 * ((sFracNum d (m + 1) : R⟦X⟧) - C (d (m + 1)) * X * T (m + 2) *
        (sFracNum d m : R⟦X⟧)) =
      (sFracDen d (m + 1) : R⟦X⟧) - C (d (m + 1)) * X * T (m + 2) *
        (sFracDen d m : R⟦X⟧) := by
  intro T
  have hT : ∀ k, T k * (1 - C (d k) * X * T (k + 1)) = 1 := fun k ↦ by
    have hm := sFraction_mul_one_sub (fun j ↦ d (k + j))
    have htail : (fun j ↦ d (k + (j + 1))) = fun j ↦ d (k + 1 + j) :=
      funext fun j ↦ congrArg d (by omega)
    simpa [T, htail] using hm
  have hTu : ∀ k, IsUnit (T k) := fun k ↦ isUnit_sFraction _
  induction m with
  | zero =>
    have h0 := hT 0
    have h1 := hT 1
    have hmul : T 1 * (T 0 * ((sFracNum d 1 : R⟦X⟧) -
          C (d 1) * X * T 2 * (sFracNum d 0 : R⟦X⟧))) =
        T 1 * ((sFracDen d 1 : R⟦X⟧) - C (d 1) * X * T 2 * (sFracDen d 0 : R⟦X⟧)) := by
      simp only [sFracNum_zero, sFracNum_one, sFracDen_zero, sFracDen_one,
        Polynomial.coe_one, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X, mul_one]
      calc
        T 1 * (T 0 * (1 - C (d 0) * X - C (d 1) * X * T 2))
          = T 0 * (T 1 * (1 - C (d 1) * X * T 2)) - C (d 0) * X * T 0 * T 1 := by ring
        _ = T 0 * 1 - C (d 0) * X * T 0 * T 1 := by rw [h1]
        _ = T 0 * (1 - C (d 0) * X * T 1) := by ring
        _ = 1 := h0
        _ = T 1 * (1 - C (d 1) * X * T 2) := h1.symm
    exact (hTu 1).mul_right_inj.mp hmul
  | succ m ih =>
    have hTm : T (m + 2) * (1 - C (d (m + 2)) * X * T (m + 3)) = 1 := hT (m + 2)
    have hN : T (m + 2) * ((sFracNum d (m + 2) : R⟦X⟧) -
          C (d (m + 2)) * X * T (m + 3) * (sFracNum d (m + 1) : R⟦X⟧)) =
        (sFracNum d (m + 1) : R⟦X⟧) - C (d (m + 1)) * X * T (m + 2) *
          (sFracNum d m : R⟦X⟧) := by
      simp only [sFracNum_add_two, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X]
      calc
        T (m + 2) * ((sFracNum d (m + 1) : R⟦X⟧) -
              C (d (m + 1)) * X * (sFracNum d m : R⟦X⟧) -
              C (d (m + 2)) * X * T (m + 3) * (sFracNum d (m + 1) : R⟦X⟧))
          = (T (m + 2) * (1 - C (d (m + 2)) * X * T (m + 3))) *
              (sFracNum d (m + 1) : R⟦X⟧) -
            C (d (m + 1)) * X * T (m + 2) * (sFracNum d m : R⟦X⟧) := by ring
        _ = (sFracNum d (m + 1) : R⟦X⟧) - C (d (m + 1)) * X * T (m + 2) *
              (sFracNum d m : R⟦X⟧) := by rw [hTm, one_mul]
    have hD : T (m + 2) * ((sFracDen d (m + 2) : R⟦X⟧) -
          C (d (m + 2)) * X * T (m + 3) * (sFracDen d (m + 1) : R⟦X⟧)) =
        (sFracDen d (m + 1) : R⟦X⟧) - C (d (m + 1)) * X * T (m + 2) *
          (sFracDen d m : R⟦X⟧) := by
      simp only [sFracDen_add_two, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X]
      calc
        T (m + 2) * ((sFracDen d (m + 1) : R⟦X⟧) -
              C (d (m + 1)) * X * (sFracDen d m : R⟦X⟧) -
              C (d (m + 2)) * X * T (m + 3) * (sFracDen d (m + 1) : R⟦X⟧))
          = (T (m + 2) * (1 - C (d (m + 2)) * X * T (m + 3))) *
              (sFracDen d (m + 1) : R⟦X⟧) -
            C (d (m + 1)) * X * T (m + 2) * (sFracDen d m : R⟦X⟧) := by ring
        _ = (sFracDen d (m + 1) : R⟦X⟧) - C (d (m + 1)) * X * T (m + 2) *
              (sFracDen d m : R⟦X⟧) := by rw [hTm, one_mul]
    have hmul : T (m + 2) * (T 0 * ((sFracNum d (m + 2) : R⟦X⟧) -
          C (d (m + 2)) * X * T (m + 3) * (sFracNum d (m + 1) : R⟦X⟧))) =
        T (m + 2) * ((sFracDen d (m + 2) : R⟦X⟧) -
          C (d (m + 2)) * X * T (m + 3) * (sFracDen d (m + 1) : R⟦X⟧)) := by
      rw [← mul_assoc, mul_comm (T (m + 2)) (T 0), mul_assoc, hN, hD, ih]
    have hm1 : m + 1 + 1 = m + 2 := by omega
    have hm2 : m + 1 + 2 = m + 3 := by omega
    rw [hm1, hm2]
    exact (hTu (m + 2)).mul_right_inj.mp hmul

/-- Exact rational identity for truncated S-fractions: if `d M = 0`, then
`sFraction d * (sFracNum d M : R⟦X⟧) = (sFracDen d M : R⟦X⟧)`. -/
theorem sFraction_mul_sFracNum_eq_sFracDen_of_eq_zero {d : ℕ → R} {M : ℕ} (hd : d M = 0) :
    sFraction d * (sFracNum d M : R⟦X⟧) = (sFracDen d M : R⟦X⟧) := by
  cases M with
  | zero =>
    have hm := sFraction_mul_one_sub d
    have hs1 : sFraction d = 1 := by simpa [hd] using hm
    simp [hs1]
  | succ m =>
    have h := sFraction_mul_trunc_aux d m
    have hd0 : (fun j ↦ d (0 + j)) = d := by funext j; simp
    simpa [hd, hd0] using h

/-- Scalar rescaling of an S-fraction: `sFraction (fun k ↦ r * α k) = rescale r (sFraction α)`. -/
theorem sFraction_const_mul (r : R) (α : ℕ → R) :
    sFraction (fun k ↦ r * α k) = rescale r (sFraction α) := by
  let g : ℕ → R⟦X⟧ := fun k ↦ rescale r (sFraction fun j ↦ α (k + j))
  have hC (c : R) : rescale r (C c) = C c := by
    ext n
    cases n with
    | zero => simp [coeff_rescale]
    | succ n => simp [coeff_rescale]
  have hg : ∀ k, g k * (1 - C (r * α k) * X * g (k + 1)) = 1 := fun k ↦ by
    have hm := congrArg (rescale r) (sFraction_mul_one_sub (fun j ↦ α (k + j)))
    have htail : (fun j ↦ α (k + (j + 1))) = fun j ↦ α (k + 1 + j) :=
      funext fun j ↦ congrArg α (by omega)
    rw [map_mul, map_one, map_sub, map_one, map_mul, map_mul, hC, rescale_X, htail] at hm
    have heq : C (α (k + 0)) * (C r * X) = C (r * α k) * X := by
      rw [add_zero, ← mul_assoc, ← map_mul, mul_comm (α k) r]
    rw [heq] at hm
    simpa only [g, mul_assoc] using hm
  simpa [g] using (eq_sFraction_of_shift hg).symm

end CommRingAlgebra

section FieldUniqueness

/-- Uniqueness of Stieltjes continued-fraction representations over a field `F`: if `c₁ ≠ 0`,
`α₁` and `α₂` are standard, and `C c₁ * sFraction α₁ = C c₂ * sFraction α₂`, then `c₁ = c₂` and
`α₁ = α₂`. -/
theorem eq_of_sFraction_repr_eq {F : Type*} [Field F] {c₁ c₂ : F} {α₁ α₂ : ℕ → F}
    (hc1 : c₁ ≠ 0) (h1 : IsStandardSFrac α₁) (h2 : IsStandardSFrac α₂)
    (heq : C c₁ * sFraction α₁ = C c₂ * sFraction α₂) :
    c₁ = c₂ ∧ α₁ = α₂ := by
  have hc : c₁ = c₂ := by
    have h0 := congrArg (coeff 0) heq
    rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, map_mul, map_mul,
      constantCoeff_C, constantCoeff_C, constantCoeff_sFraction, constantCoeff_sFraction,
      mul_one, mul_one] at h0
    exact h0
  subst hc
  have hunit : IsUnit (C c₁ : F⟦X⟧) := isUnit_iff_constantCoeff.mpr (by simpa using hc1)
  exact ⟨rfl, eq_of_sFraction_eq_of_standard h1 h2 (hunit.mul_right_inj.mp heq)⟩

end FieldUniqueness

end PowerSeries

end PowerSeriesAlgebra

section StieltjesMomentCharacterization

open MeasureTheory Filter Topology PowerSeries PaperLib.PowerSeries

private lemma tendsto_finset_sum_seq {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun M : ℕ ↦ ∑ i ∈ s, f i M) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_motzkinWeight_add_inv {α : ℕ → ℝ} {p j l : ℕ}
    (ω : Combinatorics.MotzkinPath p j l) :
    Tendsto
      (fun M : ℕ ↦
        ω.weight (fun _ ↦ (0 : ℝ))
          (fun y ↦ match y with | 0 => 0 | y' + 1 => α y' + ((M : ℝ) + 1)⁻¹))
      atTop
      (𝓝 (ω.weight (fun _ ↦ (0 : ℝ)) (fun y ↦ match y with | 0 => 0 | y' + 1 => α y'))) := by
  induction ω with
  | nil _ => simp
  | @cons _ j _ _ s _ tail ih =>
    simp_rw [Combinatorics.MotzkinPath.weight_cons]
    refine Filter.Tendsto.mul ?_ ih
    cases s with
    | up => simp
    | level => simp
    | down =>
      cases j with
      | zero => simp
      | succ j' =>
        simpa using (tendsto_const_nhds (x := α j')).add tendsto_one_div_add_atTop_nhds_zero_nat

private lemma tendsto_coeff_sFraction_add_inv (α : ℕ → ℝ) (n : ℕ) :
    Tendsto (fun M : ℕ ↦ coeff n (sFraction fun k ↦ α k + ((M : ℝ) + 1)⁻¹)) atTop
      (𝓝 (coeff n (sFraction α))) := by
  simp_rw [← PaperLib.Combinatorics.dyckGeneratingSeries_eq_sFraction,
    PaperLib.Combinatorics.coeff_dyckGeneratingSeries, Combinatorics.motzkinWeightSum_def]
  exact tendsto_finset_sum_seq _ _ _ fun ω _ ↦ tendsto_motzkinWeight_add_inv ω

/-- **Stieltjes (1894), sufficient direction**: if `0 ≤ c`, `0 ≤ α k` for all `k`, and
`mk a = C c * sFraction α`, then `a` is represented by a finite Borel measure on `[0, ∞)`. -/
theorem MeasureTheory.exists_representsStieltjesMoment_of_sFraction {c : ℝ} {α a : ℕ → ℝ}
    (hc : 0 ≤ c) (hα : ∀ k : ℕ, 0 ≤ α k) (ha : mk a = C c * sFraction α) :
    ∃ ρ : Measure ℝ, RepresentsStieltjesMoment ρ a := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have ha0 : a = 0 := funext fun n ↦ by simpa using congrArg (coeff n) ha
    subst ha0
    exact ⟨0, RepresentsStieltjesMoment.zero⟩
  · have hcoeff : ∀ n : ℕ, a n = c * coeff n (sFraction α) := fun n ↦ by
      simpa [coeff_C_mul] using congrArg (coeff n) ha
    let αM : ℕ → ℕ → ℝ := fun M k ↦ α k + ((M : ℝ) + 1)⁻¹
    let cM : ℕ → ℕ → ℝ := fun M k ↦ match k with | 0 => c | k' + 1 => αM M k'
    let aM : ℕ → ℕ → ℝ := fun M n ↦ coeff n (stieltjesFraction (cM M))
    have hαM_pos : ∀ M k, 0 < αM M k := fun M k ↦ add_pos_of_nonneg_of_pos (hα k) (by positivity)
    have hcM_pos : ∀ M k, 0 < cM M k := fun M k ↦ by
      cases k with
      | zero => exact hc_pos
      | succ _ => exact hαM_pos _ _
    have hpos_even : ∀ M N : ℕ, (hankelMatrix (aM M) N).PosSemidef := fun M N ↦ by
      refine Matrix.PosDef.posSemidef <|
        (isHermitian_hankelMatrix (aM M) N).posDef_iff_leadingPrincipalMinor_pos.mpr fun p hp ↦ ?_
      have hlead : (hankelMatrix (aM M) N).leadingPrincipalMinor hp =
          shiftedHankelDet (stieltjesFraction (cM M)) 0 p := by
        rw [Matrix.leadingPrincipalMinor_def, shiftedHankelDet_def]
        congr 1
        ext i j
        simp [MeasureTheory.hankelMatrix_apply, shiftedHankelMatrix_apply, aM,
          Matrix.leadingPrincipalSubmatrix_apply]
      rw [hlead, shiftedHankelDet_stieltjesFraction_zero_prod]
      exact Finset.prod_pos fun r _ ↦ Finset.prod_pos fun k _ ↦ hcM_pos M k
    have hpos_odd : ∀ M N : ℕ, (hankelMatrix (fun n ↦ aM M (n + 1)) N).PosSemidef := fun M N ↦ by
      refine Matrix.PosDef.posSemidef <|
        (isHermitian_hankelMatrix (fun n ↦ aM M (n + 1)) N).posDef_iff_leadingPrincipalMinor_pos.mpr
          fun p hp ↦ ?_
      have hlead : (hankelMatrix (fun n ↦ aM M (n + 1)) N).leadingPrincipalMinor hp =
          shiftedHankelDet (stieltjesFraction (cM M)) 1 p := by
        rw [Matrix.leadingPrincipalMinor_def, shiftedHankelDet_def]
        congr 1
        ext i j
        simp only [Matrix.leadingPrincipalSubmatrix_apply, MeasureTheory.hankelMatrix_apply,
          shiftedHankelMatrix_apply, aM]
        exact congrArg (fun k ↦ coeff k (stieltjesFraction (cM M))) (by simp; omega)
      rw [hlead, shiftedHankelDet_stieltjesFraction_one_prod]
      exact Finset.prod_pos fun r _ ↦ Finset.prod_pos fun k _ ↦ hcM_pos M k
    have htend : ∀ n : ℕ, Tendsto (fun M : ℕ ↦ aM M n) atTop (𝓝 (a n)) := fun n ↦ by
      have haM_eq : ∀ M, aM M n = c * coeff n (sFraction (αM M)) := fun M ↦ by
        have hc0 : cM M 0 = c := rfl
        have hcs : (fun k ↦ cM M (k + 1)) = αM M := rfl
        rw [show aM M n = coeff n (stieltjesFraction (cM M)) from rfl,
          stieltjesFraction_eq_C_mul_sFraction, hc0, hcs, coeff_C_mul]
      simp_rw [haM_eq, hcoeff n]
      exact tendsto_const_nhds.mul (tendsto_coeff_sFraction_add_inv α n)
    refine exists_representsStieltjesMoment_iff.mpr ⟨fun N v ↦ ?_, fun N v ↦ ?_⟩
    · refine ge_of_tendsto (tendsto_finset_sum_seq _ _ _ fun j _ ↦
          tendsto_finset_sum_seq _ _ _ fun k _ ↦ ((htend _).mul_const (v j)).mul_const (v k))
        (Eventually.of_forall fun M ↦ ?_)
      have hpsd := (hpos_even M N).dotProduct_mulVec_nonneg v
      simpa [Matrix.mulVec, dotProduct, MeasureTheory.hankelMatrix_apply, Finset.mul_sum,
        mul_assoc, mul_left_comm, mul_comm] using hpsd
    · refine ge_of_tendsto (tendsto_finset_sum_seq _ _ _ fun j _ ↦
          tendsto_finset_sum_seq _ _ _ fun k _ ↦ ((htend _).mul_const (v j)).mul_const (v k))
        (Eventually.of_forall fun M ↦ ?_)
      have hpsd := (hpos_odd M N).dotProduct_mulVec_nonneg v
      simpa [Matrix.mulVec, dotProduct, MeasureTheory.hankelMatrix_apply, Finset.mul_sum,
        mul_assoc, mul_left_comm, mul_comm] using hpsd

private lemma representsStieltjesMoment_ae_nonneg {ρ : Measure ℝ} {b : ℕ → ℝ}
    (hρ : RepresentsStieltjesMoment ρ b) : ∀ᵐ x ∂ρ, (0 : ℝ) ≤ x := by
  rw [ae_iff]
  convert hρ.measure_Iio_zero using 2
  ext x
  simp

private lemma not_mem_support_of_lt_zero {ρ : Measure ℝ} {b : ℕ → ℝ}
    (hρ : RepresentsStieltjesMoment ρ b) {x : ℝ} (hx : x < 0) : x ∉ Measure.support ρ := by
  intro hmem
  have hpos := (Measure.mem_support_iff_forall x).mp hmem (Set.Iio 0) (isOpen_Iio.mem_nhds hx)
  exact hpos.ne' hρ.measure_Iio_zero

private lemma withDensity_x_represents {ρ : Measure ℝ} {b : ℕ → ℝ}
    (hρ : RepresentsStieltjesMoment ρ b) :
    RepresentsStieltjesMoment (ρ.withDensity fun x ↦ ENNReal.ofReal x) (fun m ↦ b (m + 1)) := by
  have := hρ.isFiniteMeasure
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal x
  have hf_meas : Measurable f := ENNReal.measurable_ofReal
  have hae_nonneg := representsStieltjesMoment_ae_nonneg hρ
  have hf_lt_top : ∀ᵐ x ∂ρ, f x < ⊤ := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  have hfin_univ : (ρ.withDensity f) Set.univ < ⊤ := by
    rw [withDensity_apply f MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        ((hρ.integrable_pow 1).congr (ae_of_all _ fun x ↦ by simp)) hae_nonneg]
    exact ENNReal.ofReal_lt_top
  have hfin : IsFiniteMeasure (ρ.withDensity f) := ⟨hfin_univ⟩
  have hIio : (ρ.withDensity f) (Set.Iio 0) = 0 := by
    rw [withDensity_apply f measurableSet_Iio]
    refine (setLIntegral_eq_zero_iff' (measurableSet_Iio (a := (0 : ℝ)))
      hf_meas.aemeasurable).mpr ?_
    filter_upwards with x hx
    exact ENNReal.ofReal_of_nonpos hx.le
  refine ⟨hfin, hIio, fun m ↦ ?_⟩
  have hint_ν : Integrable (fun x : ℝ ↦ x ^ m) (ρ.withDensity f) := by
    refine ⟨(continuous_id.pow m).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_withDensity_eq_lintegral_mul ρ hf_meas
      (by fun_prop : Measurable fun x : ℝ ↦ ‖x ^ m‖ₑ)]
    have heq_lint :
        ∫⁻ x : ℝ, ((f * fun y : ℝ ↦ ‖y ^ m‖ₑ : ℝ → ℝ≥0∞) x) ∂ρ =
          ∫⁻ x : ℝ, ‖x ^ (m + 1)‖ₑ ∂ρ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_nonneg] with x hx
      change f x * ‖x ^ m‖ₑ = ‖x ^ (m + 1)‖ₑ
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (pow_nonneg hx m), abs_of_nonneg (pow_nonneg hx (m + 1)),
        ← ENNReal.ofReal_mul hx, pow_succ']
    rw [heq_lint]
    exact (hρ.integrable_pow (m + 1)).hasFiniteIntegral
  refine ⟨hint_ν, ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul hf_meas hf_lt_top (fun x : ℝ ↦ x ^ m)]
  simp_rw [smul_eq_mul]
  have heq : (fun x : ℝ ↦ (f x).toReal * x ^ m) =ᵐ[ρ] fun x : ℝ ↦ x ^ (m + 1) :=
    hae_nonneg.mono fun x hx ↦ by dsimp only [f]; rw [ENNReal.toReal_ofReal hx, pow_succ']
  rw [integral_congr_ae heq, hρ.integral_pow_eq (m + 1)]

private lemma diff_singleton_subset_support_withDensity_x {ρ : Measure ℝ} {b : ℕ → ℝ}
    (hρ : RepresentsStieltjesMoment ρ b) :
    Measure.support ρ \ {0} ⊆ Measure.support (ρ.withDensity fun x ↦ ENNReal.ofReal x) := by
  have := hρ.isFiniteMeasure
  let ν := ρ.withDensity fun x ↦ ENNReal.ofReal x
  rintro x ⟨hx_supp, hx0⟩
  have hx_pos : 0 < x :=
    lt_of_le_of_ne (not_lt.mp fun hlt ↦ not_mem_support_of_lt_zero hρ hlt hx_supp) (Ne.symm hx0)
  rw [Measure.mem_support_iff_forall]
  intro U hU
  obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp hU
  let V : Set ℝ := W ∩ Set.Ioi (x / 2)
  have hVo : IsOpen V := hWo.inter isOpen_Ioi
  have hρV : 0 < ρ V :=
    (Measure.mem_support_iff_forall x).mp hx_supp V (hVo.mem_nhds ⟨hxW, half_lt_self hx_pos⟩)
  have hbound : ENNReal.ofReal (x / 2) * ρ V ≤ ν V := by
    dsimp only [ν]
    rw [withDensity_apply _ hVo.measurableSet, ← setLIntegral_const V (ENNReal.ofReal (x / 2))]
    exact setLIntegral_mono' hVo.measurableSet fun y hy ↦ ENNReal.ofReal_le_ofReal hy.2.le
  have hmul_pos : 0 < ENNReal.ofReal (x / 2) * ρ V :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (half_pos hx_pos)).ne' hρV.ne'
  exact lt_of_lt_of_le (hmul_pos.trans_le hbound)
    (measure_mono (Set.inter_subset_left.trans hWU))

private lemma support_withDensity_x_eq {ρ : Measure ℝ} {b : ℕ → ℝ}
    (hρ : RepresentsStieltjesMoment ρ b) (hfin_supp : (Measure.support ρ).Finite) :
    Measure.support (ρ.withDensity fun x ↦ ENNReal.ofReal x) = Measure.support ρ \ {0} := by
  have := hρ.isFiniteMeasure
  let ν := ρ.withDensity fun x ↦ ENNReal.ofReal x
  have hν_fin : IsFiniteMeasure ν := (withDensity_x_represents hρ).isFiniteMeasure
  ext x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun h ↦ diff_singleton_subset_support_withDensity_x hρ h⟩
  have hx_supp : x ∈ Measure.support ρ := by
    by_contra hnot
    obtain ⟨U, hU, hρU⟩ := Measure.notMem_support_iff_exists.mp hnot
    obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.mp hU
    have hνW : ν W = 0 := by
      dsimp only [ν]
      rw [withDensity_apply _ hWo.measurableSet]
      exact setLIntegral_measure_zero W _ (measure_mono_null hWU hρU)
    exact ((Measure.mem_support_iff_forall x).mp hx W (hWo.mem_nhds hxW)).ne' hνW
  refine ⟨hx_supp, ?_⟩
  rintro rfl
  let Z : Finset ℝ := hfin_supp.toFinset.erase 0
  have hopen : IsOpen ((Z : Set ℝ)ᶜ) := Z.finite_toSet.isClosed.isOpen_compl
  have h0_mem : (0 : ℝ) ∈ (Z : Set ℝ)ᶜ := by simp [Z]
  have hpos : 0 < ν (Z : Set ℝ)ᶜ :=
    (Measure.mem_support_iff_forall 0).mp hx _ (hopen.mem_nhds h0_mem)
  have hρ_compl : ρ ((Z : Set ℝ)ᶜ \ {0}) = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) ρ.measure_compl_support
    intro hy_supp
    apply hy.1
    rw [Finset.mem_coe, Finset.mem_erase]
    exact ⟨hy.2, hfin_supp.mem_toFinset.mpr hy_supp⟩
  have hν0 : ν {0} = 0 := by
    dsimp only [ν]
    rw [withDensity_apply _ (measurableSet_singleton (0 : ℝ))]
    refine (setLIntegral_eq_zero_iff' (measurableSet_singleton (0 : ℝ)) (by fun_prop)).mpr ?_
    filter_upwards with y hy
    simp [Set.mem_singleton_iff.mp hy]
  have hν_compl : ν ((Z : Set ℝ)ᶜ \ {0}) = 0 := by
    dsimp only [ν]
    rw [withDensity_apply _ (hopen.measurableSet.diff (measurableSet_singleton (0 : ℝ)))]
    exact setLIntegral_measure_zero _ _ hρ_compl
  have hle : ν (Z : Set ℝ)ᶜ ≤ ν ((Z : Set ℝ)ᶜ \ {0}) + ν {0} :=
    (measure_mono (Set.subset_sdiff_union _ _)).trans (measure_union_le _ _)
  rw [hν_compl, hν0, add_zero] at hle
  exact hpos.not_ge hle

private lemma support_withDensity_x_infinite {ρ : Measure ℝ} {b : ℕ → ℝ}
    (hρ : RepresentsStieltjesMoment ρ b) (hinf : (Measure.support ρ).Infinite) :
    (Measure.support (ρ.withDensity fun x ↦ ENNReal.ofReal x)).Infinite :=
  (hinf.sdiff (Set.finite_singleton 0)).mono (diff_singleton_subset_support_withDensity_x hρ)

private lemma det_updateRow_last_eq_add_mul_scf {R : Type*} [CommRing R] (n : ℕ)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (δ : R) :
    (M.updateRow (Fin.last n) (M (Fin.last n) + δ • Pi.single (Fin.last n) 1)).det =
      M.det + δ * (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_updateRow_add, Matrix.updateRow_eq_self, add_right_inj, Matrix.det_updateRow_smul,
    Matrix.det_succ_row _ (Fin.last n), Finset.sum_eq_single (Fin.last n)]
  · have hup : (M.updateRow (Fin.last n) (Pi.single (Fin.last n) (1 : R))).submatrix
        Fin.castSucc Fin.castSucc = M.submatrix Fin.castSucc Fin.castSucc := by
      ext i j; simp
    simp [hup, ← two_mul, pow_mul]
  · intro j _ hj; simp [Matrix.updateRow_self, Pi.single_eq_of_ne hj]
  · simp

private lemma shiftedHankelDet_sub_eq_of_coeff_lt_scf {R : Type*} [CommRing R]
    {G₁ G₂ : R⟦X⟧} (s m : ℕ)
    (hprev : ∀ k < s + 2 * m, coeff k G₁ = coeff k G₂) :
    shiftedHankelDet G₂ s (m + 1) - shiftedHankelDet G₁ s (m + 1) =
      (coeff (s + 2 * m) G₂ - coeff (s + 2 * m) G₁) * shiftedHankelDet G₁ s m := by
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R := shiftedHankelMatrix G₁ s (m + 1)
  have hM2 : shiftedHankelMatrix G₂ s (m + 1) =
      M.updateRow (Fin.last m)
        (M (Fin.last m) + (coeff (s + 2 * m) G₂ - coeff (s + 2 * m) G₁) •
          Pi.single (Fin.last m) 1) := by
    ext i j
    by_cases hi : i = Fin.last m
    · subst hi
      by_cases hj : j = Fin.last m
      · subst hj; simp [M, two_mul, add_assoc]
      · have hjlt : (j : ℕ) < m := Fin.val_lt_last hj
        simp [M, hj, hprev _ (by omega : s + m + (j : ℕ) < s + 2 * m)]
    · have hilt : (i : ℕ) < m := Fin.val_lt_last hi
      have hjle : (j : ℕ) ≤ m := Fin.is_le j
      simp [M, hi, hprev _ (by omega : s + (i : ℕ) + (j : ℕ) < s + 2 * m)]
  have hsub : M.submatrix Fin.castSucc Fin.castSucc = shiftedHankelMatrix G₁ s m := by
    ext i j; simp [M]
  rw [shiftedHankelDet_def, shiftedHankelDet_def, hM2, det_updateRow_last_eq_add_mul_scf, hsub,
    shiftedHankelDet_def]
  dsimp only [M]
  rw [← shiftedHankelDet_def]
  ring

private lemma finite_support_sFraction_mul_num_eq_den {ρ₀ : Measure ℝ} {b α : ℕ → ℝ}
    (hρ₀ : RepresentsStieltjesMoment ρ₀ b) {k M s : ℕ} (hs : s ≤ 1) (hk : 1 ≤ k)
    (hαM : α M = 0)
    (hN_deg : (sFracNum α M).natDegree ≤ k - s)
    (hD_deg : (sFracDen α M).natDegree < k)
    (hcoeff_match : ∀ n ≤ 2 * k, coeff n (mk b) = coeff n (sFraction α)) :
    mk b * (sFracNum α M : ℝ⟦X⟧) = (sFracDen α M : ℝ⟦X⟧) := by
  let G : ℝ⟦X⟧ := mk b
  let N : ℝ[X] := sFracNum α M
  let D : ℝ[X] := sFracDen α M
  let P : ℝ[X] := Polynomial.recipPoly (k - s) N
  have hND : sFraction α * (N : ℝ⟦X⟧) = (D : ℝ⟦X⟧) :=
    sFraction_mul_sFracNum_eq_sFracDen_of_eq_zero hαM
  have hP_deg : P.natDegree ≤ k - s := Polynomial.natDegree_recipPoly_le (k - s) N
  have hevalP : PaperLib.Polynomial.evalAtInf P =
      HahnSeries.single (-((k - s : ℕ) : ℤ)) (1 : ℝ) * ((N : ℝ⟦X⟧) : LaurentSeries ℝ) :=
    Polynomial.evalAtInf_recipPoly_eq hN_deg
  have hlaurent : ((sFraction α : LaurentSeries ℝ) * PaperLib.Polynomial.evalAtInf P) =
      HahnSeries.single (-((k - s : ℕ) : ℤ)) (1 : ℝ) * ((D : ℝ⟦X⟧) : LaurentSeries ℝ) := by
    rw [hevalP, ← mul_assoc, mul_comm (sFraction α : LaurentSeries ℝ) (HahnSeries.single _ _),
      mul_assoc, ← PowerSeries.coe_mul, hND]
  have hD_coeff_zero : ∀ m : ℕ,
      (HahnSeries.single (-((k - s : ℕ) : ℤ)) (1 : ℝ) *
        ((D : ℝ⟦X⟧) : LaurentSeries ℝ)).coeff ((s + m : ℕ) : ℤ) = 0 := fun m ↦ by
    have hD_sum : D = ∑ j ∈ Finset.range k, Polynomial.C (D.coeff j) * Polynomial.X ^ j :=
      Polynomial.as_sum_range_C_mul_X_pow' D hD_deg
    have hcoe : (D : ℝ⟦X⟧) =
        ∑ j ∈ Finset.range k, C (D.coeff j) * X ^ j := by
      conv_lhs => rw [hD_sum]
      change (Polynomial.coeToPowerSeries.ringHom (R := ℝ))
        (∑ j ∈ Finset.range k, Polynomial.C (D.coeff j) * Polynomial.X ^ j) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]
    have hcoeL : ((D : ℝ⟦X⟧) : LaurentSeries ℝ) =
        ∑ j ∈ Finset.range k, HahnSeries.C (D.coeff j) * HahnSeries.single (j : ℤ) (1 : ℝ) := by
      rw [hcoe]
      induction Finset.range k using Finset.induction with
      | empty => simp
      | @insert j t hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, PowerSeries.coe_add, ih,
          PowerSeries.coe_mul, PowerSeries.coe_C, PowerSeries.coe_pow, PowerSeries.coe_X,
          HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
    rw [hcoeL, Finset.mul_sum, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [← mul_assoc, mul_comm (HahnSeries.single _ 1) (HahnSeries.C (D.coeff j)), mul_assoc,
      HahnSeries.single_mul_single, one_mul, HahnSeries.C_apply, HahnSeries.single_mul_single,
      HahnSeries.coeff_single, ite_eq_right (by omega)]
  have hL_alpha : shiftedMomentFunctional (sFraction α) s (P ^ 2) = 0 := by
    rw [sq]
    refine shiftedMomentFunctional_mul_eq_zero_of_coeff_lt (sFraction α) s (i := k - s + 1)
      (fun m _ ↦ ?_)
      (Polynomial.degree_le_natDegree.trans_lt
        (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hP_deg)))
    rw [hlaurent, hD_coeff_zero m]
  have hL_G : momentLinearMap b (Polynomial.X ^ s * P ^ 2) = 0 := by
    have hdeg_le : (P ^ 2).natDegree ≤ 2 * (k - s) :=
      Polynomial.natDegree_pow_le.trans (by omega)
    have heq_func : momentLinearMap b (Polynomial.X ^ s * P ^ 2) =
        shiftedMomentFunctional (sFraction α) s (P ^ 2) := by
      rw [(P ^ 2).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hdeg_le), Finset.mul_sum,
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ 2 * (k - s) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : Polynomial.X ^ s * (Polynomial.C ((P ^ 2).coeff j) * Polynomial.X ^ j) =
          ((P ^ 2).coeff j) • Polynomial.X ^ (s + j) := by
        rw [Polynomial.smul_eq_C_mul, pow_add]; ring
      have h2 : Polynomial.C ((P ^ 2).coeff j) * Polynomial.X ^ j =
          ((P ^ 2).coeff j) • Polynomial.X ^ j := by
        rw [Polynomial.smul_eq_C_mul]
      rw [h1, h2, map_smul, map_smul, momentLinearMap_X_pow,
        shiftedMomentFunctional_X_pow, ← coeff_mk (s + j) b, hcoeff_match (s + j) (by omega)]
    exact heq_func.trans hL_alpha
  have hvanish : ∀ x ∈ Measure.support ρ₀, (Polynomial.X ^ s * P).eval x = 0 := by
    let g : ℝ → ℝ := fun x ↦ max 0 ((Polynomial.X ^ s * P ^ 2).eval x)
    have hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ (Polynomial.X ^ s * P ^ 2).eval x := fun x hx ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X]
      exact mul_nonneg (pow_nonneg hx s) (sq_nonneg _)
    have hae0 := representsStieltjesMoment_ae_nonneg hρ₀
    have hint_g : Integrable g ρ₀ := (hρ₀.representsHamburgerMoment.integrable_eval
      (Polynomial.X ^ s * P ^ 2)).congr (hae0.mono fun x hx ↦ (max_eq_right (hnn x hx)).symm)
    have hg0 : ∫ x : ℝ, g x ∂ρ₀ = 0 := by
      have heq_int : ∫ x : ℝ, g x ∂ρ₀ = ∫ x : ℝ, (Polynomial.X ^ s * P ^ 2).eval x ∂ρ₀ :=
        integral_congr_ae (hae0.mono fun x hx ↦ max_eq_right (hnn x hx))
      rw [heq_int, hρ₀.representsHamburgerMoment.integral_eval_eq, hL_G]
    have hv := (integral_eq_zero_iff_forall_mem_support
      (continuous_const.max (Polynomial.X ^ s * P ^ 2).continuous)
      (fun x ↦ le_max_left _ _) hint_g).mp hg0
    intro x hx
    have hx_nn : 0 ≤ x := not_lt.mp fun hlt ↦ not_mem_support_of_lt_zero hρ₀ hlt hx
    have hxx := hv x hx
    rw [max_eq_right (hnn x hx_nn), Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_pow, Polynomial.eval_X] at hxx
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    rcases mul_eq_zero.mp hxx with hxs | hP2
    · have hx0 : x = 0 := by
        rcases Nat.eq_zero_or_pos s with rfl | hs_pos
        · simp at hxs
        · exact eq_zero_of_pow_eq_zero hxs
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · simp at hxs
      · simp [hx0, zero_pow hs_pos.ne']
    · rw [sq_eq_zero_iff.mp hP2, mul_zero]
  have hG_P_zero : ∀ m : ℕ,
      shiftedMomentFunctional G 0 (Polynomial.X ^ m * (Polynomial.X ^ s * P)) = 0 := fun m ↦ by
    have hG_eq : PaperLib.Polynomial.momentFunctional (fun n ↦ coeff n G) = momentLinearMap b := by
      rw [PaperLib.Polynomial.linearMap_ext_X_pow]
      intro n
      rw [PaperLib.Polynomial.momentFunctional_X_pow, momentLinearMap_X_pow, coeff_mk]
    rw [shiftedMomentFunctional_zero_eq, PaperLib.Polynomial.seriesFunctional_def, hG_eq,
      ← hρ₀.representsHamburgerMoment.integral_eval_eq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_iff.mpr ρ₀.measure_compl_support] with x hx
    simp [hvanish x hx]
  ext q
  by_cases hqk : q < k
  · rw [← hND, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hiq : i < k := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans_lt hqk
    rw [hcoeff_match i (by omega)]
  · obtain ⟨m, rfl⟩ : ∃ m, q = k + m := ⟨q - k, by omega⟩
    have hD0 : coeff (k + m) (D : ℝ⟦X⟧) = 0 := by
      rw [Polynomial.coeff_coe]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (hD_deg.trans_le (Nat.le_add_right k m))
    have hG0 : coeff (k + m) (G * (N : ℝ⟦X⟧)) = 0 := by
      have hm0 := hG_P_zero m
      rw [show Polynomial.X ^ m * (Polynomial.X ^ s * P) = Polynomial.X ^ (s + m) * P by
          rw [pow_add]; ring,
        shiftedMomentFunctional_X_pow_mul_eq_coeff, zero_add, hevalP, ← mul_assoc,
        mul_comm (G : LaurentSeries ℝ) (HahnSeries.single _ _), mul_assoc,
        ← PowerSeries.coe_mul] at hm0
      have hc := HahnSeries.coeff_mul_single_add
        (x := ((G * (N : ℝ⟦X⟧) : ℝ⟦X⟧) : LaurentSeries ℝ))
        (r := (1 : ℝ)) (a := ((k + m : ℕ) : ℤ)) (b := -((k - s : ℕ) : ℤ))
      rw [show ((k + m : ℕ) : ℤ) + -((k - s : ℕ) : ℤ) = ((s + m : ℕ) : ℤ) by omega,
        mul_one] at hc
      rw [mul_comm, hc, HahnSeries.ofPowerSeries_apply_coeff] at hm0
      exact hm0
    rw [hG0, hD0]

private lemma mk_b_eq_sFraction_of_finite_support {ρ₀ : Measure ℝ} {b : ℕ → ℝ}
    (hρ₀ : RepresentsStieltjesMoment ρ₀ b) (hb0 : b 0 = 1)
    (hfin : (Measure.support ρ₀).Finite) :
    ∃ α : ℕ → ℝ, (∀ k, 0 ≤ α k) ∧ IsStandardSFrac α ∧ mk b = sFraction α := by
  have := hρ₀.isFiniteMeasure
  let ν := ρ₀.withDensity fun x ↦ ENNReal.ofReal x
  have hν : RepresentsStieltjesMoment ν (fun m ↦ b (m + 1)) := withDensity_x_represents hρ₀
  have hν_supp : Measure.support ν = Measure.support ρ₀ \ {0} :=
    support_withDensity_x_eq hρ₀ hfin
  have hν_fin : (Measure.support ν).Finite := hfin.subset (hν_supp ▸ Set.sdiff_subset)
  let k : ℕ := (Measure.support ρ₀).ncard
  let r : ℕ := (Measure.support ν).ncard
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hsupp_empty : Measure.support ρ₀ = ∅ := (Set.ncard_eq_zero hfin).mp (by omega)
    have hρ0_zero : ρ₀ = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← Set.compl_empty, ← hsupp_empty]
      exact ρ₀.measure_compl_support
    have hb0_zero : b 0 = 0 := by rw [← hρ₀.integral_pow_eq 0, hρ0_zero]; simp
    linarith
  have hr_cases : (0 ∉ Measure.support ρ₀ ∧ r = k) ∨
      (0 ∈ Measure.support ρ₀ ∧ r + 1 = k) := by
    by_cases h0 : (0 : ℝ) ∈ Measure.support ρ₀
    · right; refine ⟨h0, ?_⟩
      have heq : insert (0 : ℝ) (Measure.support ν) = Measure.support ρ₀ := by
        rw [hν_supp, Set.insert_sdiff_singleton, Set.insert_eq_of_mem h0]
      have hnot : (0 : ℝ) ∉ Measure.support ν := by rw [hν_supp]; simp
      dsimp only [r, k]
      rw [← heq, Set.ncard_insert_of_notMem hnot hν_fin]
    · left; refine ⟨h0, ?_⟩
      dsimp only [r, k]
      rw [hν_supp, Set.sdiff_singleton_eq_self h0]
  have hOrd_b : IsHankelPosDefOfOrder b k :=
    hρ₀.representsHamburgerMoment.isHankelPosDefOfOrder_of_ncard_support_eq hfin rfl
  have hOrd_b1 : IsHankelPosDefOfOrder (fun m ↦ b (m + 1)) r :=
    hν.representsHamburgerMoment.isHankelPosDefOfOrder_of_ncard_support_eq hν_fin rfl
  let G : ℝ⟦X⟧ := mk b
  let H : ℕ → ℝ := shiftedHankelDet G 0
  let K : ℕ → ℝ := shiftedHankelDet G 1
  have hH_det_eq : ∀ n, H n = (hankelMatrix b n).det := fun n ↦ by
    simp only [H, shiftedHankelDet_def]
    congr 1; ext i j
    simp [G, shiftedHankelMatrix_apply, MeasureTheory.hankelMatrix_apply]
  have hK_det_eq : ∀ n, K n = (hankelMatrix (fun m ↦ b (m + 1)) n).det := fun n ↦ by
    simp only [K, shiftedHankelDet_def]
    congr 1; ext i j
    simp only [G, shiftedHankelMatrix_apply, coeff_mk, MeasureTheory.hankelMatrix_apply]
    congr 1; omega
  have hH0 : H 0 = 1 := shiftedHankelDet_zero G 0
  have hH1 : H 1 = 1 := by dsimp only [H]; rw [shiftedHankelDet_one, coeff_mk, hb0]
  have hK0 : K 0 = 1 := shiftedHankelDet_zero G 1
  have hH_pos : ∀ n ≤ k, 0 < H n := fun n hn ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [hH0]; exact zero_lt_one
    · rw [hH_det_eq]; exact hOrd_b.det_pos hn1 hn
  have hH_zero : ∀ n, k < n → H n = 0 := fun n hn ↦ by
    rw [hH_det_eq]; exact hOrd_b.det_eq_zero hn
  have hK_pos : ∀ n ≤ r, 0 < K n := fun n hn ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn1
    · rw [hK0]; exact zero_lt_one
    · rw [hK_det_eq]; exact hOrd_b1.det_pos hn1 hn
  have hK_zero : ∀ n, r < n → K n = 0 := fun n hn ↦ by
    rw [hK_det_eq]; exact hOrd_b1.det_eq_zero hn
  let M : ℕ := k + r - 1
  let c : ℕ → ℝ := fun j ↦ if j ≤ M then pairedStieltjesCoeff H K j else 0
  let α : ℕ → ℝ := fun j ↦ c (j + 1)
  have hc0 : c 0 = 1 := by simp [c, pairedStieltjesCoeff_zero, hH1]
  have hc_pos : ∀ j ≤ M, 0 < c j := fun j hj ↦ by
    dsimp only [c]
    split_ifs
    rcases Nat.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
    · cases m with
      | zero => rw [show j = 0 by omega, pairedStieltjesCoeff_zero, hH1]; exact zero_lt_one
      | succ t =>
        rw [show j = 2 * t + 2 by omega, pairedStieltjesCoeff_two_mul_add_two]
        have hbounds : t + 2 ≤ k ∧ t + 1 ≤ r := by
          rcases hr_cases with ⟨_, hrk⟩ | ⟨_, hrk⟩ <;> omega
        exact div_pos (mul_pos (hH_pos _ hbounds.1) (hK_pos _ (by omega)))
          (mul_pos (hH_pos _ (by omega)) (hK_pos _ hbounds.2))
    · rw [hm, pairedStieltjesCoeff_two_mul_add_one]
      have hbounds : m + 1 ≤ k ∧ m + 1 ≤ r := by
        rcases hr_cases with ⟨_, hrk⟩ | ⟨_, hrk⟩ <;> omega
      exact div_pos (mul_pos (hH_pos _ (by omega)) (hK_pos _ hbounds.2))
        (mul_pos (hH_pos _ hbounds.1) (hK_pos _ (by omega)))
  have hα_nn : ∀ j, 0 ≤ α j := fun j ↦ by
    by_cases h : j + 1 ≤ M
    · exact (hc_pos (j + 1) h).le
    · dsimp only [α, c]; split_ifs; exact le_rfl
  have hα_std : IsStandardSFrac α := isStandardSFrac_iff.mpr fun i j hij hi ↦ by
    by_cases hj_le : j + 1 ≤ M
    · exact absurd hi (hc_pos (i + 1) (by omega)).ne'
    · dsimp only [α, c]; split_ifs; rfl
  have hGc_eq : stieltjesFraction c = sFraction α := by
    rw [stieltjesFraction_eq_C_mul_sFraction, hc0, map_one, one_mul]
  let Hc := fun n ↦ shiftedHankelDet (sFraction α) 0 n
  let Kc := fun n ↦ shiftedHankelDet (sFraction α) 1 n
  have hc_match : ∀ j ≤ M, c j = pairedStieltjesCoeff H K j := fun j hj ↦ by
    dsimp only [c]; split_ifs; rfl
  have hprod_c_even : ∀ t < k, ∏ j ∈ Finset.range (2 * t + 1), c j = H (t + 1) / H t := by
    intro t ht
    induction t with
    | zero =>
      simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.prod_singleton, hc0, hH0,
        div_one, hH1]
    | succ m ih =>
      have h2m1 : 2 * m + 1 ≤ M := by rcases hr_cases with ⟨_, hrk⟩ | ⟨_, hrk⟩ <;> omega
      have h2m2 : 2 * m + 2 ≤ M := by rcases hr_cases with ⟨_, hrk⟩ | ⟨_, hrk⟩ <;> omega
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by omega, Finset.prod_range_succ,
        Finset.prod_range_succ, ih (by omega), hc_match (2 * m + 1) h2m1,
        hc_match (2 * m + 2) h2m2, pairedStieltjesCoeff_two_mul_add_one,
        pairedStieltjesCoeff_two_mul_add_two]
      have h1 := (hH_pos m (by omega)).ne'
      have h2 := (hH_pos (m + 1) (by omega)).ne'
      have h3 := (hK_pos m (by rcases hr_cases with ⟨_, hrk⟩ | ⟨_, hrk⟩ <;> omega)).ne'
      have h4 := (hK_pos (m + 1) (by rcases hr_cases with ⟨_, hrk⟩ | ⟨_, hrk⟩ <;> omega)).ne'
      field_simp
  have hprod_c_odd : ∀ t < r, ∏ j ∈ Finset.range (2 * t + 2), c j = K (t + 1) / K t := by
    intro t ht
    have htk : t < k := by rcases hr_cases with ⟨_, hrk⟩ | ⟨_, hrk⟩ <;> omega
    have h2t1 : 2 * t + 1 ≤ M := by rcases hr_cases with ⟨_, hrk⟩ | ⟨_, hrk⟩ <;> omega
    rw [Finset.prod_range_succ, hprod_c_even t htk, hc_match (2 * t + 1) h2t1,
      pairedStieltjesCoeff_two_mul_add_one]
    have h1 := (hH_pos t (by omega)).ne'
    have h2 := (hH_pos (t + 1) (by omega)).ne'
    have h3 := (hK_pos t (by omega)).ne'
    field_simp
  have hHc_eq : ∀ n, Hc n = H n := fun n ↦ by
    dsimp only [Hc]; rw [← hGc_eq]
    by_cases hn : n ≤ k
    · rw [shiftedHankelDet_stieltjesFraction_zero_prod]
      induction n with
      | zero => simp [hH0]
      | succ m ih =>
        rw [Finset.prod_range_succ, ih (by omega), hprod_c_even m (by omega)]
        have hHm := (hH_pos m (by omega)).ne'
        field_simp
    · push Not at hn; rw [hH_zero n hn]
      refine shiftedHankelDet_stieltjesFraction_zero_coeff_zero (m := M + 1) (by simp [c]) ?_
      rcases hr_cases with ⟨_, hrk⟩ | ⟨_, hrk⟩ <;> omega
  have hKc_eq : ∀ n, Kc n = K n := fun n ↦ by
    dsimp only [Kc]; rw [← hGc_eq]
    by_cases hn : n ≤ r
    · rw [shiftedHankelDet_stieltjesFraction_one_prod]
      induction n with
      | zero => simp [hK0]
      | succ m ih =>
        rw [Finset.prod_range_succ, ih (by omega), hprod_c_odd m (by omega)]
        have hKm := (hK_pos m (by omega)).ne'
        field_simp
    · push Not at hn; rw [hK_zero n hn]
      refine shiftedHankelDet_stieltjesFraction_zero_coeff_one (m := M + 1) (by simp [c]) ?_
      rcases hr_cases with ⟨_, hrk⟩ | ⟨_, hrk⟩ <;> omega
  have hcoeff_match : ∀ n ≤ 2 * k, coeff n G = coeff n (sFraction α) := by
    intro n hn
    induction n using Nat.strong_induction_on with | ind n ih =>
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · subst hm
      have hdiff := shiftedHankelDet_sub_eq_of_coeff_lt_scf (G₁ := G) (G₂ := sFraction α) 0 m
        fun j hj ↦ ih j (by omega) (by omega)
      change Hc (m + 1) - H (m + 1) =
          (coeff (0 + 2 * m) (sFraction α) - coeff (0 + 2 * m) G) * H m at hdiff
      rw [hHc_eq (m + 1), sub_self, zero_add] at hdiff
      rcases mul_eq_zero.mp hdiff.symm with hsub | hHz
      · rw [show m + m = 2 * m by omega]; exact (sub_eq_zero.mp hsub).symm
      · exact absurd hHz (hH_pos m (by omega)).ne'
    · subst hm
      have hm_le : m ≤ r := by rcases hr_cases with ⟨_, hrk⟩ | ⟨_, hrk⟩ <;> omega
      have hdiff := shiftedHankelDet_sub_eq_of_coeff_lt_scf (G₁ := G) (G₂ := sFraction α) 1 m
        fun j hj ↦ ih j (by omega) (by omega)
      change Kc (m + 1) - K (m + 1) =
          (coeff (1 + 2 * m) (sFraction α) - coeff (1 + 2 * m) G) * K m at hdiff
      rw [hKc_eq (m + 1), sub_self, add_comm 1 (2 * m)] at hdiff
      rcases mul_eq_zero.mp hdiff.symm with hsub | hKz
      · exact (sub_eq_zero.mp hsub).symm
      · exact absurd hKz (hK_pos m hm_le).ne'
  have hαM : α M = 0 := by simp [α, c]
  have hD_deg : (sFracDen α M).natDegree < k :=
    (natDegree_sFracDen_le α M).trans_lt (by rcases hr_cases with ⟨_, hrk⟩ | ⟨_, hrk⟩ <;> omega)
  have hG_mul_N : G * (sFracNum α M : ℝ⟦X⟧) = (sFracDen α M : ℝ⟦X⟧) := by
    rcases hr_cases with ⟨_, hrk⟩ | ⟨_, hrk⟩
    · exact finite_support_sFraction_mul_num_eq_den hρ₀ (s := 0) (Nat.zero_le 1) hk_pos hαM
        ((natDegree_sFracNum_le α M).trans (by omega)) hD_deg hcoeff_match
    · exact finite_support_sFraction_mul_num_eq_den hρ₀ (s := 1) le_rfl hk_pos hαM
        ((natDegree_sFracNum_le α M).trans (by omega)) hD_deg hcoeff_match
  have hN_unit : IsUnit (sFracNum α M : ℝ⟦X⟧) := isUnit_iff_constantCoeff.mpr (by
    rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, coeff_zero_sFracNum]
    exact isUnit_one)
  have hND := sFraction_mul_sFracNum_eq_sFracDen_of_eq_zero hαM
  exact ⟨α, hα_nn, hα_std,
    mul_left_injective₀ hN_unit.ne_zero (hG_mul_N.trans hND.symm)⟩

/-- **Stieltjes (1894), necessary and sufficient continued-fraction characterization**: a real
sequence `a : ℕ → ℝ` is represented by a finite Borel measure on `[0, ∞)` if and only if there
exist `c ≥ 0` and a standard nonnegative sequence `α : ℕ → ℝ` such that
`mk a = C c * sFraction α`. -/
theorem MeasureTheory.exists_representsStieltjesMoment_iff_sFraction {a : ℕ → ℝ} :
    (∃ ρ : Measure ℝ, RepresentsStieltjesMoment ρ a) ↔
      ∃ (c : ℝ) (α : ℕ → ℝ), 0 ≤ c ∧ (∀ k : ℕ, 0 ≤ α k) ∧ IsStandardSFrac α ∧
        mk a = C c * sFraction α := by
  refine ⟨?_, fun ⟨c, α, hc, hα, _, ha⟩ ↦ exists_representsStieltjesMoment_of_sFraction hc hα ha⟩
  rintro ⟨ρ, hρ⟩
  rcases eq_or_ne (a 0) 0 with ha0 | ha0
  · refine ⟨0, 0, le_rfl, fun _ ↦ le_rfl, isStandardSFrac_iff.mpr fun _ _ _ _ ↦ rfl, ?_⟩
    have ha_zero : a = 0 := funext fun n ↦ by
      have hsq := hρ.isHankelPosSemidef.sq_add_le_mul 0 n
      rw [zero_add, ha0, zero_mul] at hsq
      exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    subst ha_zero
    ext n
    simp
  · have ha0_pos : 0 < a 0 := by
      have hae : a 0 = ρ.real Set.univ := by simpa using (hρ.integral_pow_eq 0).symm
      exact lt_of_le_of_ne (by rw [hae]; exact ENNReal.toReal_nonneg) (Ne.symm ha0)
    let b : ℕ → ℝ := fun n ↦ (a 0)⁻¹ * a n
    let ρ₀ : Measure ℝ := ENNReal.ofReal (a 0)⁻¹ • ρ
    have hρ₀ : RepresentsStieltjesMoment ρ₀ b := hρ.smul (inv_pos.mpr ha0_pos).le
    have hb0 : b 0 = 1 := by simp [b, ha0]
    have ha_eq_c_mul_b : mk a = C (a 0) * mk b := by
      ext n
      rw [coeff_C_mul, coeff_mk, coeff_mk]
      dsimp only [b]
      rw [mul_inv_cancel_left₀ ha0]
    by_cases hinf : (Measure.support ρ₀).Infinite
    · have hν_inf := support_withDensity_x_infinite hρ₀ hinf
      have hν := withDensity_x_represents hρ₀
      have hOrd_b :=
        hρ₀.representsHamburgerMoment.isHankelPosDefInfiniteOrder_of_infinite_support hinf
      have hOrd_b1 :=
        hν.representsHamburgerMoment.isHankelPosDefInfiniteOrder_of_infinite_support hν_inf
      let H : ℕ → ℝ := shiftedHankelDet (mk b) 0
      let K : ℕ → ℝ := shiftedHankelDet (mk b) 1
      have hH_pos : ∀ n, 0 < H n := fun n ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn1
        · dsimp only [H]; rw [shiftedHankelDet_zero]; exact zero_lt_one
        · simp only [H, shiftedHankelDet_def]
          have heq : shiftedHankelMatrix (mk b) 0 n = hankelMatrix b n := by
            ext i j; simp [shiftedHankelMatrix_apply, MeasureTheory.hankelMatrix_apply]
          rw [heq]
          exact hOrd_b n hn1
      have hK_pos : ∀ n, 0 < K n := fun n ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn1
        · dsimp only [K]; rw [shiftedHankelDet_zero]; exact zero_lt_one
        · simp only [K, shiftedHankelDet_def]
          have heq : shiftedHankelMatrix (mk b) 1 n = hankelMatrix (fun m ↦ b (m + 1)) n := by
            ext i j
            simp only [shiftedHankelMatrix_apply, coeff_mk, MeasureTheory.hankelMatrix_apply]
            congr 1; omega
          rw [heq]
          exact hOrd_b1 n hn1
      let c := pairedStieltjesCoeff H K
      have hmkb := eq_stieltjesFraction_pairedStieltjesCoeff (G := mk b)
        (fun n _ ↦ (hH_pos n).ne') (fun n _ ↦ (hK_pos n).ne')
      have hc0 : c 0 = 1 := by
        simp only [c, pairedStieltjesCoeff_zero, H, shiftedHankelDet_one, coeff_mk, hb0]
      let α : ℕ → ℝ := fun k ↦ c (k + 1)
      have hα_pos : ∀ k, 0 < α k := fun k ↦ by
        dsimp only [α, c]
        rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
          rw [show k + 1 = 2 * t + 2 by omega, pairedStieltjesCoeff_two_mul_add_two]
          exact div_pos (mul_pos (hH_pos _) (hK_pos _)) (mul_pos (hH_pos _) (hK_pos _))
        · rw [hm, pairedStieltjesCoeff_two_mul_add_one]
          exact div_pos (mul_pos (hH_pos _) (hK_pos _)) (mul_pos (hH_pos _) (hK_pos _))
      have hα_std : IsStandardSFrac α :=
        isStandardSFrac_iff.mpr fun i _ _ hi ↦ absurd hi (hα_pos i).ne'
      have hmkb_s : mk b = sFraction α := by
        rw [hmkb, stieltjesFraction_eq_C_mul_sFraction]
        change C (c 0) * sFraction (fun k ↦ c (k + 1)) = sFraction α
        rw [hc0, map_one, one_mul]
      exact ⟨a 0, α, ha0_pos.le, fun k ↦ (hα_pos k).le, hα_std, by rw [ha_eq_c_mul_b, hmkb_s]⟩
    · rw [Set.not_infinite] at hinf
      obtain ⟨α, hα_nn, hα_std, hmkb_s⟩ := mk_b_eq_sFraction_of_finite_support hρ₀ hb0 hinf
      exact ⟨a 0, α, ha0_pos.le, hα_nn, hα_std, by rw [ha_eq_c_mul_b, hmkb_s]⟩

end StieltjesMomentCharacterization
