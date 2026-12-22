module

public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform Polynomial Approximation of the Absolute Value and Bernstein's Lower Bound

This module develops best uniform polynomial approximation of the continuous absolute-value map
`x ↦ |x|` on symmetric compact intervals `Set.Icc (-r) r` and `Set.Icc (-1 : ℝ) 1`, establishing
homogeneous interval scaling, even-parity degree reduction, exact best errors at degrees `0`
through `3`, and Bernstein's 1914 quantitative `Ω(n⁻¹)` lower bound on `E_{2n}(|x|; [-1, 1])`.

## Main declarations

* `ContinuousMap.absRadiusIcc` and `ContinuousMap.absIcc`: the continuous restrictions `x ↦ |x|`
  on `Set.Icc (-r) r` and `Set.Icc (-1 : ℝ) 1`, together with `ContinuousMap.norm_absRadiusIcc`
  and `ContinuousMap.norm_absIcc`.
* `Polynomial.bestUniformError_absRadiusIcc`: homogeneous interval scaling
  `E_n(|x|; [-r, r]) = r * E_n(|x|; [-1, 1])` for `0 < r`.
* `Polynomial.bestUniformError_neg_one_one_two_mul_add_one_of_even` and
  `Polynomial.bestUniformError_absIcc_two_mul_add_one`: even-parity degree reduction
  `E_{2n+1}(f; [-1, 1]) = E_{2n}(f; [-1, 1])` for even `f : C(Set.Icc (-1 : ℝ) 1, ℝ)`.
* `Polynomial.bestUniformError_absIcc_zero`, `Polynomial.bestUniformError_absIcc_one`,
  `Polynomial.bestUniformError_absIcc_two`, and `Polynomial.bestUniformError_absIcc_three`: exact
  low-degree best uniform errors `E_0 = E_1 = 1 / 2` and `E_2 = E_3 = 1 / 8`, together with
  `Polynomial.isEquioscillatingOn_absIcc_one` and `Polynomial.isEquioscillatingOn_absIcc_three`.
* `Polynomial.lt_bestUniformError_absIcc_two_mul`: Bernstein's quantitative lower bound
  `1 / (4 * (1 + √2) * (2 * n - 1)) < E_{2n}(|x|; [-1, 1])` for every `1 ≤ n`.
* `Polynomial.one_div_twenty_mul_lt_of_bestUniformError_absIcc_le` and
  `Polynomial.one_div_twenty_mul_lt_of_forall_abs_sub_le`: degree-complexity lower bound
  `1 / (20 * ε) < n` whenever `0 < ε < 1 / 2` and `E_{2n}(|x|; [-1, 1]) ≤ ε`.

## References

* Lloyd N. Trefethen, *Spectacularly large expansion coefficients in M\"untz's theorem*,
  arXiv:2208.04176 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial Real

namespace ContinuousMap

/-- The continuous absolute-value map `x ↦ |x|` on the symmetric compact interval
`Set.Icc (-r) r`. -/
def absRadiusIcc (r : ℝ) : C(Set.Icc (-r) r, ℝ) :=
  ⟨fun x ↦ |x.val|, continuous_abs.comp continuous_subtypeVal⟩

/-- Definitional unfolding of `ContinuousMap.absRadiusIcc`. -/
theorem absRadiusIcc_def (r : ℝ) :
    absRadiusIcc r = ⟨fun x ↦ |x.val|, continuous_abs.comp continuous_subtypeVal⟩ := by
  rfl

@[simp, grind =]
theorem absRadiusIcc_apply (r : ℝ) (x : Set.Icc (-r) r) : absRadiusIcc r x = |x.val| := by
  rfl

/-- On `Set.Icc (-r) r` with `0 ≤ r`, the uniform norm of `x ↦ |x|` equals `r`. -/
theorem norm_absRadiusIcc {r : ℝ} (hr : 0 ≤ r) : ‖absRadiusIcc r‖ = r := by
  refine le_antisymm ((ContinuousMap.norm_le _ hr).mpr fun x ↦ ?_) ?_
  · rw [absRadiusIcc_apply, Real.norm_eq_abs, abs_abs]
    exact abs_le.mpr x.property
  · have hmem : r ∈ Set.Icc (-r) r := ⟨by linarith, le_rfl⟩
    have hle := ContinuousMap.norm_coe_le_norm (absRadiusIcc r) ⟨r, hmem⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg hr] using hle

/-- The continuous absolute-value map `x ↦ |x|` on `Set.Icc (-1 : ℝ) 1`. -/
def absIcc : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  absRadiusIcc 1

/-- Definitional unfolding of `ContinuousMap.absIcc` as `ContinuousMap.absRadiusIcc 1`. -/
theorem absIcc_def : absIcc = absRadiusIcc 1 := by
  rfl

@[simp, grind =]
theorem absIcc_apply (x : Set.Icc (-1 : ℝ) 1) : absIcc x = |x.val| := by
  rfl

/-- The uniform norm of `ContinuousMap.absIcc` on `Set.Icc (-1 : ℝ) 1` is `1`. -/
@[simp, grind =]
theorem norm_absIcc : ‖absIcc‖ = 1 :=
  norm_absRadiusIcc zero_le_one

end ContinuousMap

namespace Polynomial

private lemma mem_degreeLE_of_natDegree_le {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    p ∈ Polynomial.degreeLE ℝ n :=
  Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_natDegree.trans (Nat.cast_le.mpr hp))

/-! ### Homogeneous Interval Scaling and Even-Parity Degree Reduction -/

private lemma scale_comp_mem_degreeLE {n : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ n)
    (a c : ℝ) :
    Polynomial.C a * p.comp (Polynomial.C c * Polynomial.X) ∈ Polynomial.degreeLE ℝ n := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · refine mem_degreeLE_of_natDegree_le ?_
    have hp_nat : p.natDegree ≤ n :=
      Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)
    have hlin : (Polynomial.C c * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le c Polynomial.X).trans (by simp)
    refine (Polynomial.natDegree_C_mul_le a _).trans ?_
    rw [Polynomial.natDegree_comp]
    exact (Nat.mul_le_mul hp_nat hlin).trans (Nat.mul_one n).le

/-- **Homogeneous interval scaling for `|x|`**: for `0 < r` and `n : ℕ`, the degree-`n` best
uniform approximation error of `x ↦ |x|` on `Set.Icc (-r) r` equals `r` times that on
`Set.Icc (-1 : ℝ) 1`. -/
theorem bestUniformError_absRadiusIcc {r : ℝ} (hr : 0 < r) (n : ℕ) :
    bestUniformError (-r) r n (ContinuousMap.absRadiusIcc r) =
      r * bestUniformError (-1) 1 n ContinuousMap.absIcc := by
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hperr⟩ := exists_bestUniformApproximant (-1) 1 n ContinuousMap.absIcc
    let q : ℝ[X] := Polynomial.C r * p.comp (Polynomial.C r⁻¹ * Polynomial.X)
    have hq : q ∈ Polynomial.degreeLE ℝ n := scale_comp_mem_degreeLE hp r r⁻¹
    refine (bestUniformError_le_of_mem_degreeLE _ hq).trans ?_
    have hnonneg : 0 ≤ r * bestUniformError (-1) 1 n ContinuousMap.absIcc :=
      mul_nonneg hr.le (bestUniformError_nonneg (-1) 1 n _)
    refine (ContinuousMap.norm_le _ hnonneg).mpr fun x ↦ ?_
    have hy_mem : r⁻¹ * x.val ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨(le_inv_mul_iff₀ hr).mpr (by linarith [x.property.1]),
        (inv_mul_le_iff₀ hr).mpr (by linarith [x.property.2])⟩
    let y : Set.Icc (-1 : ℝ) 1 := ⟨r⁻¹ * x.val, hy_mem⟩
    have hx_eq : x.val = r * y.val := by simp [y, mul_inv_cancel_left₀ hr.ne']
    have hval : (ContinuousMap.absRadiusIcc r - q.toContinuousMapOn (Set.Icc (-r) r)) x =
        r * (ContinuousMap.absIcc - p.toContinuousMapOn (Set.Icc (-1) 1)) y := by
      simp only [sub_apply, ContinuousMap.absRadiusIcc_apply,
        ContinuousMap.absIcc_apply, Polynomial.toContinuousMapOn_apply,
        Polynomial.toContinuousMap_apply, q, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_X]
      change |x.val| - r * p.eval y.val = r * (|y.val| - p.eval y.val)
      rw [hx_eq, abs_mul, abs_of_pos hr, mul_sub]
    rw [hval, norm_mul, Real.norm_of_nonneg hr.le, ← hperr]
    exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ y) hr.le
  · obtain ⟨q, hq, hqerr⟩ :=
      exists_bestUniformApproximant (-r) r n (ContinuousMap.absRadiusIcc r)
    let p : ℝ[X] := Polynomial.C r⁻¹ * q.comp (Polynomial.C r * Polynomial.X)
    have hp : p ∈ Polynomial.degreeLE ℝ n := scale_comp_mem_degreeLE hq r⁻¹ r
    have hle : bestUniformError (-1) 1 n ContinuousMap.absIcc ≤
        r⁻¹ * bestUniformError (-r) r n (ContinuousMap.absRadiusIcc r) := by
      refine (bestUniformError_le_of_mem_degreeLE _ hp).trans ?_
      have hnonneg : 0 ≤ r⁻¹ * bestUniformError (-r) r n (ContinuousMap.absRadiusIcc r) :=
        mul_nonneg (inv_nonneg.mpr hr.le) (bestUniformError_nonneg (-r) r n _)
      refine (ContinuousMap.norm_le _ hnonneg).mpr fun y ↦ ?_
      let x : Set.Icc (-r) r :=
          ⟨r * y.val, ⟨by nlinarith [y.property.1], by nlinarith [y.property.2]⟩⟩
      have hy_eq : y.val = r⁻¹ * x.val := by simp [x, inv_mul_cancel_left₀ hr.ne']
      have hval : (ContinuousMap.absIcc - p.toContinuousMapOn (Set.Icc (-1) 1)) y =
          r⁻¹ * (ContinuousMap.absRadiusIcc r - q.toContinuousMapOn (Set.Icc (-r) r)) x := by
        simp only [sub_apply, ContinuousMap.absRadiusIcc_apply,
          ContinuousMap.absIcc_apply, Polynomial.toContinuousMapOn_apply,
          Polynomial.toContinuousMap_apply, p, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_comp, Polynomial.eval_X]
        change |y.val| - r⁻¹ * q.eval x.val = r⁻¹ * (|x.val| - q.eval x.val)
        rw [hy_eq, abs_mul, abs_of_pos (inv_pos.mpr hr), mul_sub]
      rw [hval, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← hqerr]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm _ x) (inv_nonneg.mpr hr.le)
    calc r * bestUniformError (-1) 1 n ContinuousMap.absIcc
        ≤ r * (r⁻¹ * bestUniformError (-r) r n (ContinuousMap.absRadiusIcc r)) :=
          mul_le_mul_of_nonneg_left hle hr.le
      _ = bestUniformError (-r) r n (ContinuousMap.absRadiusIcc r) :=
          mul_inv_cancel_left₀ hr.ne' _

private lemma coeff_comp_neg_X (p : ℝ[X]) (k : ℕ) :
    (p.comp (-Polynomial.X)).coeff k = (-1 : ℝ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial m a =>
    have hneg : (-Polynomial.X : ℝ[X]) ^ m = Polynomial.C ((-1 : ℝ) ^ m) * Polynomial.X ^ m := by
      rw [show (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X by simp, mul_pow,
        ← Polynomial.C_pow]
    rw [Polynomial.monomial_comp, hneg, ← mul_assoc, ← Polynomial.C_mul,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    rcases eq_or_ne k m with rfl | hkm
    · simp [mul_comm]
    · simp [hkm]

private noncomputable def evenSymm (p : ℝ[X]) : ℝ[X] :=
  Polynomial.C (1 / 2 : ℝ) * (p + p.comp (-Polynomial.X))

private lemma evenSymm_eval (p : ℝ[X]) (x : ℝ) :
    (evenSymm p).eval x = (p.eval x + p.eval (-x)) / 2 := by
  simp [evenSymm]
  ring

private lemma evenSymm_coeff_odd (p : ℝ[X]) (m : ℕ) :
    (evenSymm p).coeff (2 * m + 1) = 0 := by
  simp only [evenSymm, Polynomial.coeff_C_mul, Polynomial.coeff_add, coeff_comp_neg_X]
  have hpow : (-1 : ℝ) ^ (2 * m + 1) = -1 := by rw [pow_add, pow_mul]; norm_num
  rw [hpow]; ring

private lemma evenSymm_mem_degreeLE_two_mul_of_succ {n : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ (2 * n + 1)) :
    evenSymm p ∈ Polynomial.degreeLE ℝ (2 * n) := by
  rw [Polynomial.mem_degreeLE, Polynomial.degree_le_iff_coeff_zero]
  intro k hk
  have hk_nat : 2 * n < k := by exact_mod_cast hk
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_nat) with rfl | hgt
  · exact evenSymm_coeff_odd p n
  · have hp_zero : p.coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_degree_lt
        ((Polynomial.mem_degreeLE.mp hp).trans_lt (by exact_mod_cast hgt))
    simp [evenSymm, coeff_comp_neg_X, hp_zero]

private lemma evenSymm_mem_degreeLE_two_mul {n : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ (2 * n)) :
    evenSymm p ∈ Polynomial.degreeLE ℝ (2 * n) :=
  evenSymm_mem_degreeLE_two_mul_of_succ
    (Polynomial.degreeLE_mono (Nat.cast_le.mpr (Nat.le_succ (2 * n))) hp)

private lemma sum_range_two_mul_add_one_of_odd_eq_zero {a : ℕ → ℝ}
    (hodd : ∀ m : ℕ, a (2 * m + 1) = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n + 1), a k = ∑ r ∈ Finset.range (n + 1), a (2 * r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, hodd n, add_zero]
    conv_rhs => rw [Finset.sum_range_succ]
    rw [show 2 * n + 1 + 1 = 2 * (n + 1) by omega]

private lemma evenSymm_eval_eq_sum {n : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ (2 * n))
    (x : ℝ) :
    (evenSymm p).eval x =
      ∑ r ∈ Finset.range (n + 1), (evenSymm p).coeff (2 * r) * x ^ (2 * r) := by
  have hq : evenSymm p ∈ Polynomial.degreeLE ℝ (2 * n) := evenSymm_mem_degreeLE_two_mul hp
  have hq_lt : (evenSymm p).natDegree < 2 * n + 1 := by
    by_cases h0 : evenSymm p = 0
    · simp [h0]
    · exact Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hq))
  rw [Polynomial.eval_eq_sum_range' hq_lt x]
  exact sum_range_two_mul_add_one_of_odd_eq_zero
    (fun m ↦ by simp [evenSymm_coeff_odd p m]) n

private lemma norm_sub_evenSymm_le {f : C(Set.Icc (-1 : ℝ) 1, ℝ)}
    (hf : ∀ x : Set.Icc (-1 : ℝ) 1,
      f ⟨-x.val, ⟨by linarith [x.property.2], by linarith [x.property.1]⟩⟩ = f x)
    (p : ℝ[X]) :
    ‖f - (evenSymm p).toContinuousMapOn (Set.Icc (-1) 1)‖ ≤
      ‖f - p.toContinuousMapOn (Set.Icc (-1) 1)‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
  let nx : Set.Icc (-1 : ℝ) 1 := ⟨-x.val, ⟨by linarith [x.property.2], by linarith [x.property.1]⟩⟩
  have hdecomp : (f - (evenSymm p).toContinuousMapOn (Set.Icc (-1) 1)) x =
      ((f - p.toContinuousMapOn (Set.Icc (-1) 1)) x +
        (f - p.toContinuousMapOn (Set.Icc (-1) 1)) nx) / 2 := by
    simp only [sub_apply, Polynomial.toContinuousMapOn_apply,
      Polynomial.toContinuousMap_apply, evenSymm_eval, nx]
    rw [hf x]
    ring
  rw [hdecomp, Real.norm_eq_abs, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have h1 := ContinuousMap.norm_coe_le_norm (f - p.toContinuousMapOn (Set.Icc (-1) 1)) x
  have h2 := ContinuousMap.norm_coe_le_norm (f - p.toContinuousMapOn (Set.Icc (-1) 1)) nx
  rw [Real.norm_eq_abs] at h1 h2
  linarith [abs_add_le ((f - p.toContinuousMapOn (Set.Icc (-1) 1)) x)
    ((f - p.toContinuousMapOn (Set.Icc (-1) 1)) nx)]

/-- **Even-parity degree reduction**: for any even continuous function
`f : C(Set.Icc (-1 : ℝ) 1, ℝ)` and `n : ℕ`, the best uniform polynomial approximation errors at
degrees `2 * n + 1` and `2 * n` coincide. -/
theorem bestUniformError_neg_one_one_two_mul_add_one_of_even {f : C(Set.Icc (-1 : ℝ) 1, ℝ)}
    (hf : ∀ x : Set.Icc (-1 : ℝ) 1,
      f ⟨-x.val, ⟨by linarith [x.property.2], by linarith [x.property.1]⟩⟩ = f x)
    (n : ℕ) :
    bestUniformError (-1) 1 (2 * n + 1) f = bestUniformError (-1) 1 (2 * n) f := by
  refine le_antisymm (bestUniformError_anti (-1) 1 (Nat.le_succ (2 * n)) f) ?_
  obtain ⟨p, hp, hperr⟩ := exists_bestUniformApproximant (-1) 1 (2 * n + 1) f
  calc bestUniformError (-1) 1 (2 * n) f
      ≤ ‖f - (evenSymm p).toContinuousMapOn (Set.Icc (-1) 1)‖ :=
        bestUniformError_le_of_mem_degreeLE f (evenSymm_mem_degreeLE_two_mul_of_succ hp)
    _ ≤ ‖f - p.toContinuousMapOn (Set.Icc (-1) 1)‖ := norm_sub_evenSymm_le hf p
    _ = bestUniformError (-1) 1 (2 * n + 1) f := hperr

/-- Even-parity degree reduction specialized to `ContinuousMap.absIcc`:
`E_{2n+1}(|x|; [-1, 1]) = E_{2n}(|x|; [-1, 1])` for every `n : ℕ`. -/
theorem bestUniformError_absIcc_two_mul_add_one (n : ℕ) :
    bestUniformError (-1) 1 (2 * n + 1) ContinuousMap.absIcc =
      bestUniformError (-1) 1 (2 * n) ContinuousMap.absIcc :=
  bestUniformError_neg_one_one_two_mul_add_one_of_even (fun x ↦ by simp) n

/-! ### Exact Low-Degree Best Uniform Errors (`n = 0, 1, 2, 3`) -/

/-- The constant polynomial `1 / 2` approximates `x ↦ |x|` on `Set.Icc (-1 : ℝ) 1` with exact
uniform error `1 / 2`. -/
theorem norm_absIcc_sub_C_one_div_two :
    ‖ContinuousMap.absIcc - (Polynomial.C (1 / 2 : ℝ)).toContinuousMapOn (Set.Icc (-1) 1)‖ =
      1 / 2 := by
  refine le_antisymm ((ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_) ?_
  · simp only [sub_apply, ContinuousMap.absIcc_apply,
      Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, Polynomial.eval_C,
      Real.norm_eq_abs, abs_le]
    constructor <;> linarith [abs_le.mpr x.property, abs_nonneg x.val]
  · have hle := ContinuousMap.norm_coe_le_norm
      (ContinuousMap.absIcc - (Polynomial.C (1 / 2 : ℝ)).toContinuousMapOn (Set.Icc (-1) 1))
      ⟨1, by norm_num⟩
    simp only [sub_apply, ContinuousMap.absIcc_apply,
      Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, Polynomial.eval_C,
      Real.norm_eq_abs] at hle
    norm_num at hle
    exact hle

/-- The constant polynomial `1 / 2` equioscillates at degree `1` for `ContinuousMap.absIcc` on
`Set.Icc (-1 : ℝ) 1` along `(-1, 0, 1)`. -/
theorem isEquioscillatingOn_absIcc_one :
    IsEquioscillatingOn (-1) 1 1 ContinuousMap.absIcc (Polynomial.C (1 / 2 : ℝ)) := by
  rw [isEquioscillatingOn_iff]
  refine ⟨mem_degreeLE_of_natDegree_le (by simp),
    ![(-1 : ℝ), 0, 1], fun k ↦ by fin_cases k <;> norm_num, 1,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
    Or.inl rfl, fun k ↦ ?_⟩
  rw [norm_absIcc_sub_C_one_div_two]
  fin_cases k <;> norm_num

/-- On `Set.Icc (-1 : ℝ) 1`, the degree-`0` best uniform polynomial error of `x ↦ |x|` is
`1 / 2`. -/
theorem bestUniformError_absIcc_zero :
    bestUniformError (-1) 1 0 ContinuousMap.absIcc = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · calc bestUniformError (-1) 1 0 ContinuousMap.absIcc
        ≤ ‖ContinuousMap.absIcc -
            (Polynomial.C (1 / 2 : ℝ)).toContinuousMapOn (Set.Icc (-1) 1)‖ :=
          bestUniformError_le_of_mem_degreeLE _ (mem_degreeLE_of_natDegree_le (by simp))
      _ = 1 / 2 := norm_absIcc_sub_C_one_div_two
  · refine le_bestUniformError_of_forall_le_alternating ContinuousMap.absIcc
      (p := Polynomial.C (1 / 2 : ℝ)) (mem_degreeLE_of_natDegree_le (by simp))
      (x := ![(-1 : ℝ), 0])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
      (fun k ↦ by fin_cases k <;> norm_num)
      (σ := 1) (Or.inl rfl) fun k ↦ ?_
    fin_cases k <;> norm_num

/-- On `Set.Icc (-1 : ℝ) 1`, the degree-`1` best uniform polynomial error of `x ↦ |x|` is
`1 / 2`. -/
theorem bestUniformError_absIcc_one :
    bestUniformError (-1) 1 1 ContinuousMap.absIcc = 1 / 2 :=
  (bestUniformError_absIcc_two_mul_add_one 0).trans bestUniformError_absIcc_zero

private lemma natDegree_quad_le :
    (Polynomial.C (1 / 8 : ℝ) + Polynomial.X ^ 2).natDegree ≤ 2 :=
  (Polynomial.natDegree_add_le _ _).trans (by simp)

/-- The quadratic polynomial `1 / 8 + X ^ 2` approximates `x ↦ |x|` on `Set.Icc (-1 : ℝ) 1` with
exact uniform error `1 / 8`. -/
theorem norm_absIcc_sub_quad :
    ‖ContinuousMap.absIcc -
        (Polynomial.C (1 / 8 : ℝ) + Polynomial.X ^ 2).toContinuousMapOn (Set.Icc (-1) 1)‖ =
      1 / 8 := by
  refine le_antisymm ((ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_) ?_
  · simp only [sub_apply, ContinuousMap.absIcc_apply,
      Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Real.norm_eq_abs]
    have hsq_id : |x.val| - (1 / 8 + x.val ^ 2) = 1 / 8 - (|x.val| - 1 / 2) ^ 2 := by
      nlinarith [sq_abs x.val]
    rw [hsq_id, abs_le]
    constructor <;> nlinarith [abs_le.mpr x.property, abs_nonneg x.val]
  · have hle := ContinuousMap.norm_coe_le_norm
      (ContinuousMap.absIcc -
        (Polynomial.C (1 / 8 : ℝ) + Polynomial.X ^ 2).toContinuousMapOn (Set.Icc (-1) 1))
      ⟨0, by norm_num⟩
    simp only [sub_apply, ContinuousMap.absIcc_apply,
      Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Real.norm_eq_abs] at hle
    norm_num at hle
    exact hle

/-- The quadratic polynomial `1 / 8 + X ^ 2` equioscillates at degree `3` for
`ContinuousMap.absIcc` on `Set.Icc (-1 : ℝ) 1` along `(-1, -1 / 2, 0, 1 / 2, 1)`. -/
theorem isEquioscillatingOn_absIcc_three :
    IsEquioscillatingOn (-1) 1 3 ContinuousMap.absIcc
      (Polynomial.C (1 / 8 : ℝ) + Polynomial.X ^ 2) := by
  rw [isEquioscillatingOn_iff]
  refine ⟨mem_degreeLE_of_natDegree_le (natDegree_quad_le.trans (by omega)),
    ![(-1 : ℝ), -1 / 2, 0, 1 / 2, 1], fun k ↦ by fin_cases k <;> norm_num, -1,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num,
    Or.inr rfl, fun k ↦ ?_⟩
  rw [norm_absIcc_sub_quad]
  fin_cases k <;> norm_num

/-- On `Set.Icc (-1 : ℝ) 1`, the degree-`2` best uniform polynomial error of `x ↦ |x|` is
`1 / 8`. -/
theorem bestUniformError_absIcc_two :
    bestUniformError (-1) 1 2 ContinuousMap.absIcc = 1 / 8 := by
  let p : ℝ[X] := Polynomial.C (1 / 8 : ℝ) + Polynomial.X ^ 2
  have hp : p ∈ Polynomial.degreeLE ℝ 2 := mem_degreeLE_of_natDegree_le natDegree_quad_le
  refine le_antisymm ?_ ?_
  · exact (bestUniformError_le_of_mem_degreeLE ContinuousMap.absIcc hp).trans
      norm_absIcc_sub_quad.le
  · refine le_bestUniformError_of_forall_le_alternating ContinuousMap.absIcc hp
      (x := ![(-1 : ℝ), -1 / 2, 0, 1 / 2])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num)
      (fun k ↦ by fin_cases k <;> norm_num)
      (σ := -1) (Or.inr rfl) fun k ↦ ?_
    fin_cases k <;> norm_num [p]

/-- On `Set.Icc (-1 : ℝ) 1`, the degree-`3` best uniform polynomial error of `x ↦ |x|` is
`1 / 8`. -/
theorem bestUniformError_absIcc_three :
    bestUniformError (-1) 1 3 ContinuousMap.absIcc = 1 / 8 :=
  (bestUniformError_absIcc_two_mul_add_one 1).trans bestUniformError_absIcc_two

/-! ### Bernstein's 1914 Quantitative Lower Bound -/

private lemma sqrt_two_gt_d3 : (1414 / 1000 : ℝ) < √2 := by
  rw [Real.lt_sqrt (by positivity)]; norm_num

private lemma sqrt_two_lt_three_halves : √2 < (3 / 2 : ℝ) := by
  rw [Real.sqrt_lt' (by positivity)]; norm_num

private lemma lt_bestUniformError_absIcc_two :
    1 / (4 * (1 + √2) * (2 * (1 : ℝ) - 1)) < bestUniformError (-1) 1 2 ContinuousMap.absIcc := by
  rw [bestUniformError_absIcc_two]
  have hs := sqrt_two_gt_d3
  rw [div_lt_div_iff₀ (by linarith) (by positivity)]
  linarith

private lemma lt_bestUniformError_absIcc_four :
    1 / (4 * (1 + √2) * (2 * (2 : ℝ) - 1)) < bestUniformError (-1) 1 4 ContinuousMap.absIcc := by
  let p : ℝ[X] := Polynomial.C (23 / 500 : ℝ) +
    Polynomial.C (3749 / 2000 : ℝ) * Polynomial.X ^ 2 -
    Polynomial.C (1933 / 2000 : ℝ) * Polynomial.X ^ 4
  have hp : p ∈ Polynomial.degreeLE ℝ 4 := by
    refine mem_degreeLE_of_natDegree_le ((Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)) ?_))
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hdlvp : (9 / 200 : ℝ) ≤ bestUniformError (-1) 1 4 ContinuousMap.absIcc := by
    refine le_bestUniformError_of_forall_le_alternating ContinuousMap.absIcc hp
      (x := ![(-17 / 20 : ℝ), -1 / 2, 0, 1 / 2, 17 / 20, 1])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num)
      (fun k ↦ by fin_cases k <;> norm_num)
      (σ := -1) (Or.inr rfl) fun k ↦ ?_
    fin_cases k <;> norm_num [p]
  refine lt_of_lt_of_le ?_ hdlvp
  have hs := sqrt_two_gt_d3
  rw [div_lt_div_iff₀ (by linarith) (by positivity)]
  linarith

private lemma lt_bestUniformError_absIcc_six :
    1 / (4 * (1 + √2) * (2 * (3 : ℝ) - 1)) < bestUniformError (-1) 1 6 ContinuousMap.absIcc := by
  let p : ℝ[X] := Polynomial.C (3 / 125 : ℝ) +
    Polynomial.C (5423 / 2000 : ℝ) * Polynomial.X ^ 2 -
    Polynomial.C (3489 / 1000 : ℝ) * Polynomial.X ^ 4 +
    Polynomial.C (711 / 400 : ℝ) * Polynomial.X ^ 6
  have hp : p ∈ Polynomial.degreeLE ℝ 6 := by
    refine mem_degreeLE_of_natDegree_le ((Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)) ?_)) ?_))
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hdlvp : (3 / 125 : ℝ) ≤ bestUniformError (-1) 1 6 ContinuousMap.absIcc := by
    refine le_bestUniformError_of_forall_le_alternating ContinuousMap.absIcc hp
      (x := ![(-9 / 10 : ℝ), -7 / 10, -2 / 5, 0, 2 / 5, 7 / 10, 9 / 10, 1])
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num)
      (fun k ↦ by fin_cases k <;> norm_num)
      (σ := 1) (Or.inl rfl) fun k ↦ ?_
    fin_cases k <;> norm_num [p]
  refine lt_of_lt_of_le ?_ hdlvp
  have hs := sqrt_two_gt_d3
  rw [div_lt_div_iff₀ (by linarith) (by positivity)]
  linarith

/-! #### Trigonometric Orthogonality and Shifted Fejér Kernel -/

private lemma two_cos_mul_cos (a b : ℝ) :
    2 * Real.cos a * Real.cos b = Real.cos (a - b) + Real.cos (a + b) := by
  linarith [Real.cos_sub a b, Real.cos_add a b]

private lemma sin_mul_neg_two_cos (a b : ℝ) :
    Real.sin b * (-2 * Real.cos a) = Real.sin (a - b) - Real.sin (a + b) := by
  linarith [Real.sin_sub a b, Real.sin_add a b]

private lemma one_sub_cos_two_mul_eq (φ : ℝ) :
    1 - Real.cos (2 * φ) = 2 * Real.sin φ ^ 2 := by
  linarith [Real.cos_two_mul' φ, Real.sin_sq_add_cos_sq φ]

private lemma cint {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable f MeasureTheory.volume 0 (Real.pi / 2) :=
  hf.intervalIntegrable 0 (Real.pi / 2)

private lemma integral_add_pi_half {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ φ in (0 : ℝ)..(Real.pi / 2), f φ + g φ) =
      (∫ φ in (0 : ℝ)..(Real.pi / 2), f φ) + ∫ φ in (0 : ℝ)..(Real.pi / 2), g φ :=
  intervalIntegral.integral_add (cint hf) (cint hg)

private lemma integral_sub_pi_half {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (∫ φ in (0 : ℝ)..(Real.pi / 2), f φ - g φ) =
      (∫ φ in (0 : ℝ)..(Real.pi / 2), f φ) - ∫ φ in (0 : ℝ)..(Real.pi / 2), g φ :=
  intervalIntegral.integral_sub (cint hf) (cint hg)

private lemma integral_sum_pi_half {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ φ in (0 : ℝ)..(Real.pi / 2), ∑ i ∈ s, f i φ) =
      ∑ i ∈ s, ∫ φ in (0 : ℝ)..(Real.pi / 2), f i φ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hca : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hcs : Continuous fun φ ↦ ∑ i ∈ s, f i φ :=
      continuous_finsetSum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add_pi_half hca hcs, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_cos_two_mul_zero_pi_div_two {k : ℕ} (hk : 1 ≤ k) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * (k : ℝ) * φ) = 0 := by
  let c : ℝ := 2 * (k : ℝ)
  have hc : c ≠ 0 := by positivity
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t ↦ Real.sin (c * t) / c) (Real.cos (c * φ)) φ := fun φ _ ↦ by
    have hd := ((Real.hasDerivAt_sin (c * φ)).comp φ ((hasDerivAt_id φ).const_mul c)).div_const c
    simpa [mul_one, mul_div_cancel_right₀ _ hc] using hd
  rw [show (fun φ : ℝ ↦ Real.cos (2 * (k : ℝ) * φ)) = (fun φ : ℝ ↦ Real.cos (c * φ)) from rfl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (cint (by fun_prop))]
  rw [show c * (Real.pi / 2) = (k : ℝ) * Real.pi by dsimp [c]; ring,
    Real.sin_nat_mul_pi, mul_zero, Real.sin_zero, zero_div, sub_self]

private lemma integral_cos_mul_cos_zero_pi_div_two {s m : ℕ} (hsm : s < m) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2),
      Real.cos (2 * (s : ℝ) * φ) * Real.cos (2 * (m : ℝ) * φ) = 0 := by
  have hrew : (fun φ : ℝ ↦ Real.cos (2 * (s : ℝ) * φ) * Real.cos (2 * (m : ℝ) * φ)) =
      fun φ : ℝ ↦ (1 / 2 : ℝ) * (Real.cos (2 * ((m - s : ℕ) : ℝ) * φ) +
        Real.cos (2 * ((m + s : ℕ) : ℝ) * φ)) := by
    ext φ
    have hp := two_cos_mul_cos (2 * (m : ℝ) * φ) (2 * (s : ℝ) * φ)
    have hm1 : Real.cos (2 * ((m - s : ℕ) : ℝ) * φ) =
        Real.cos (2 * (m : ℝ) * φ - 2 * (s : ℝ) * φ) := by
      congr 1; rw [Nat.cast_sub hsm.le]; ring
    have hm2 : Real.cos (2 * ((m + s : ℕ) : ℝ) * φ) =
        Real.cos (2 * (m : ℝ) * φ + 2 * (s : ℝ) * φ) := by
      congr 1; push_cast; ring
    rw [hm1, hm2]; linarith
  rw [hrew, intervalIntegral.integral_const_mul, integral_add_pi_half (by fun_prop) (by fun_prop),
    integral_cos_two_mul_zero_pi_div_two (by omega),
    integral_cos_two_mul_zero_pi_div_two (by omega), add_zero, mul_zero]

private lemma integral_sin_odd_mul_zero_pi_div_two {k : ℕ} (hk : 1 ≤ k) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin ((2 * (k : ℝ) - 1) * φ) =
      1 / (2 * (k : ℝ) - 1) := by
  let c : ℝ := 2 * (k : ℝ) - 1
  have hc_pos : 0 < c := by
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    dsimp [c]; linarith
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun t ↦ -Real.cos (c * t) / c) (Real.sin (c * φ)) φ := fun φ _ ↦ by
    have hd := (((Real.hasDerivAt_cos (c * φ)).comp φ
      ((hasDerivAt_id φ).const_mul c)).neg).div_const c
    simpa [mul_one, neg_neg, mul_div_cancel_right₀ _ hc_pos.ne'] using hd
  rw [show (fun φ : ℝ ↦ Real.sin ((2 * (k : ℝ) - 1) * φ)) =
      (fun φ : ℝ ↦ Real.sin (c * φ)) from rfl,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (cint (by fun_prop))]
  have hcos_top : Real.cos (c * (Real.pi / 2)) = 0 :=
    Real.cos_eq_zero_iff.mpr ⟨(k : ℤ) - 1, by dsimp [c]; push_cast; ring⟩
  rw [hcos_top, neg_zero, zero_div, mul_zero, Real.cos_zero]
  dsimp [c]; ring

private lemma integral_sin_mul_neg_two_cos {m : ℕ} (hm : 1 ≤ m) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ * (-2 * Real.cos (2 * (m : ℝ) * φ)) =
      1 / (2 * (m : ℝ) - 1) - 1 / (2 * ((m + 1 : ℕ) : ℝ) - 1) := by
  have hrew : (fun φ : ℝ ↦ Real.sin φ * (-2 * Real.cos (2 * (m : ℝ) * φ))) =
      fun φ : ℝ ↦ Real.sin ((2 * (m : ℝ) - 1) * φ) -
        Real.sin ((2 * ((m + 1 : ℕ) : ℝ) - 1) * φ) := by
    ext φ
    have hp := sin_mul_neg_two_cos (2 * (m : ℝ) * φ) φ
    have hs1 : Real.sin ((2 * (m : ℝ) - 1) * φ) = Real.sin (2 * (m : ℝ) * φ - φ) := by
      congr 1; ring
    have hs2 : Real.sin ((2 * ((m + 1 : ℕ) : ℝ) - 1) * φ) = Real.sin (2 * (m : ℝ) * φ + φ) := by
      congr 1; push_cast; ring
    rw [hs1, hs2, hp]
  rw [hrew, integral_sub_pi_half (by fun_prop) (by fun_prop),
    integral_sin_odd_mul_zero_pi_div_two hm,
    integral_sin_odd_mul_zero_pi_div_two (by omega)]

private noncomputable def dirichletEven (K : ℕ) (φ : ℝ) : ℝ :=
  1 + 2 * ∑ j ∈ Finset.Icc 1 K, Real.cos (2 * (j : ℝ) * φ)

private noncomputable def fejerSum (M : ℕ) (φ : ℝ) : ℝ :=
  ∑ K ∈ Finset.range (M + 1), dirichletEven K φ

private noncomputable def fejerKernel (M : ℕ) (φ : ℝ) : ℝ :=
  fejerSum M φ / ((M : ℝ) + 1)

private noncomputable def shiftedFejer (L M : ℕ) (φ : ℝ) : ℝ :=
  -2 * Real.cos (2 * (L : ℝ) * φ) * fejerKernel M φ

private lemma continuous_dirichletEven (K : ℕ) : Continuous (dirichletEven K) := by
  unfold dirichletEven; fun_prop

private lemma continuous_fejerSum (M : ℕ) : Continuous (fejerSum M) :=
  continuous_finsetSum _ fun K _ ↦ continuous_dirichletEven K

private lemma continuous_fejerKernel (M : ℕ) : Continuous (fejerKernel M) :=
  (continuous_fejerSum M).div_const _

private lemma continuous_shiftedFejer (L M : ℕ) : Continuous (shiftedFejer L M) :=
  (by fun_prop : Continuous fun φ : ℝ ↦ -2 * Real.cos (2 * (L : ℝ) * φ)).mul
    (continuous_fejerKernel M)

private lemma dirichletEven_succ (K : ℕ) (φ : ℝ) :
    dirichletEven (K + 1) φ =
      dirichletEven K φ + 2 * Real.cos (2 * ((K + 1 : ℕ) : ℝ) * φ) := by
  simp only [dirichletEven]
  rw [Finset.sum_Icc_succ_top (Nat.succ_pos K), mul_add, ← add_assoc]

private lemma one_sub_cos_mul_dirichletEven (K : ℕ) (φ : ℝ) :
    (1 - Real.cos (2 * φ)) * dirichletEven K φ =
      Real.cos (2 * (K : ℝ) * φ) - Real.cos (2 * ((K + 1 : ℕ) : ℝ) * φ) := by
  induction K with
  | zero => simp [dirichletEven]
  | succ K ih =>
    rw [dirichletEven_succ, mul_add, ih]
    have hp := two_cos_mul_cos (2 * ((K + 1 : ℕ) : ℝ) * φ) (2 * φ)
    have hc1 : Real.cos (2 * (K : ℝ) * φ) =
        Real.cos (2 * ((K + 1 : ℕ) : ℝ) * φ - 2 * φ) := by
      congr 1; push_cast; ring
    have hc2 : Real.cos (2 * ((K + 1 + 1 : ℕ) : ℝ) * φ) =
        Real.cos (2 * ((K + 1 : ℕ) : ℝ) * φ + 2 * φ) := by
      congr 1; push_cast; ring
    linarith

private lemma one_sub_cos_mul_fejerSum (M : ℕ) (φ : ℝ) :
    (1 - Real.cos (2 * φ)) * fejerSum M φ =
      1 - Real.cos (2 * ((M + 1 : ℕ) : ℝ) * φ) := by
  unfold fejerSum
  rw [Finset.mul_sum, Finset.sum_congr rfl fun K _ ↦ one_sub_cos_mul_dirichletEven K φ,
    Finset.sum_range_sub' fun K : ℕ ↦ Real.cos (2 * (K : ℝ) * φ)]
  simp

private lemma fejerKernel_nonneg (M : ℕ) {φ : ℝ} (hφ : φ ∈ Set.Icc 0 (Real.pi / 2)) :
    0 ≤ fejerKernel M φ := by
  unfold fejerKernel
  refine div_nonneg ?_ (by positivity)
  rcases eq_or_lt_of_le hφ.1 with rfl | hpos
  · unfold fejerSum dirichletEven
    refine Finset.sum_nonneg fun K _ ↦ ?_
    have hsum : 0 ≤ ∑ j ∈ Finset.Icc 1 K, Real.cos (2 * (j : ℝ) * 0) :=
      Finset.sum_nonneg fun _ _ ↦ by simp
    linarith
  · have hsin_pos : 0 < Real.sin φ :=
      Real.sin_pos_of_pos_of_lt_pi hpos (hφ.2.trans_lt (by linarith [Real.pi_pos]))
    have h1mcos_pos : 0 < 1 - Real.cos (2 * φ) := by
      rw [one_sub_cos_two_mul_eq]; exact mul_pos zero_lt_two (sq_pos_of_pos hsin_pos)
    have hprod_nonneg : 0 ≤ (1 - Real.cos (2 * φ)) * fejerSum M φ := by
      rw [one_sub_cos_mul_fejerSum]
      linarith [Real.cos_le_one (2 * ((M + 1 : ℕ) : ℝ) * φ)]
    exact nonneg_of_mul_nonneg_right hprod_nonneg h1mcos_pos

private lemma cos_mul_two_cos_sub_add {K L : ℕ} (hle : K + 1 ≤ L) (φ : ℝ) :
    Real.cos (2 * (L : ℝ) * φ) * (2 * Real.cos (2 * ((K + 1 : ℕ) : ℝ) * φ)) =
      Real.cos (2 * ((L - (K + 1) : ℕ) : ℝ) * φ) +
        Real.cos (2 * ((L + (K + 1) : ℕ) : ℝ) * φ) := by
  have hp := two_cos_mul_cos (2 * (L : ℝ) * φ) (2 * ((K + 1 : ℕ) : ℝ) * φ)
  have hc1 : Real.cos (2 * ((L - (K + 1) : ℕ) : ℝ) * φ) =
      Real.cos (2 * (L : ℝ) * φ - 2 * ((K + 1 : ℕ) : ℝ) * φ) := by
    congr 1; rw [Nat.cast_sub hle]; ring
  have hc2 : Real.cos (2 * ((L + (K + 1) : ℕ) : ℝ) * φ) =
      Real.cos (2 * (L : ℝ) * φ + 2 * ((K + 1 : ℕ) : ℝ) * φ) := by
    congr 1; push_cast; ring
  linarith

private lemma integral_cos_mul_cos_mul_dirichletEven {s K L : ℕ} (hsL : s + K < L) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2),
      Real.cos (2 * (s : ℝ) * φ) * (Real.cos (2 * (L : ℝ) * φ) * dirichletEven K φ) = 0 := by
  induction K with
  | zero =>
    have hrew : (fun φ : ℝ ↦ Real.cos (2 * (s : ℝ) * φ) *
        (Real.cos (2 * (L : ℝ) * φ) * dirichletEven 0 φ)) =
        fun φ : ℝ ↦ Real.cos (2 * (s : ℝ) * φ) * Real.cos (2 * (L : ℝ) * φ) := by
      ext φ; simp [dirichletEven]
    rw [hrew]
    exact integral_cos_mul_cos_zero_pi_div_two (by omega)
  | succ K ih =>
    have hstep : (fun φ : ℝ ↦ Real.cos (2 * (s : ℝ) * φ) *
        (Real.cos (2 * (L : ℝ) * φ) * dirichletEven (K + 1) φ)) =
        fun φ : ℝ ↦ Real.cos (2 * (s : ℝ) * φ) *
            (Real.cos (2 * (L : ℝ) * φ) * dirichletEven K φ) +
          (Real.cos (2 * (s : ℝ) * φ) * Real.cos (2 * ((L - (K + 1) : ℕ) : ℝ) * φ) +
            Real.cos (2 * (s : ℝ) * φ) * Real.cos (2 * ((L + (K + 1) : ℕ) : ℝ) * φ)) := by
      ext φ
      rw [dirichletEven_succ, mul_add, mul_add, cos_mul_two_cos_sub_add (by omega) φ, mul_add]
    have hc_base : Continuous fun φ : ℝ ↦
        Real.cos (2 * (s : ℝ) * φ) * (Real.cos (2 * (L : ℝ) * φ) * dirichletEven K φ) :=
      (by fun_prop : Continuous fun φ : ℝ ↦ Real.cos (2 * (s : ℝ) * φ)).mul
        ((by fun_prop : Continuous fun φ : ℝ ↦ Real.cos (2 * (L : ℝ) * φ)).mul
          (continuous_dirichletEven K))
    rw [hstep, integral_add_pi_half hc_base (by fun_prop), ih (by omega),
      integral_add_pi_half (by fun_prop) (by fun_prop),
      integral_cos_mul_cos_zero_pi_div_two (by omega),
      integral_cos_mul_cos_zero_pi_div_two (by omega), add_zero, add_zero]

private lemma integral_cos_mul_shiftedFejer {s L M : ℕ} (hsL : s + M < L) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * (s : ℝ) * φ) * shiftedFejer L M φ = 0 := by
  have hrew : (fun φ : ℝ ↦ Real.cos (2 * (s : ℝ) * φ) * shiftedFejer L M φ) =
      fun φ : ℝ ↦ (-2 / ((M : ℝ) + 1)) * ∑ K ∈ Finset.range (M + 1),
        Real.cos (2 * (s : ℝ) * φ) * (Real.cos (2 * (L : ℝ) * φ) * dirichletEven K φ) := by
    ext φ
    simp only [shiftedFejer, fejerKernel, fejerSum]
    calc Real.cos (2 * (s : ℝ) * φ) *
          (-2 * Real.cos (2 * (L : ℝ) * φ) * ((∑ K ∈ Finset.range (M + 1), dirichletEven K φ) /
            ((M : ℝ) + 1)))
        = (-2 / ((M : ℝ) + 1)) * (Real.cos (2 * (s : ℝ) * φ) * Real.cos (2 * (L : ℝ) * φ) *
            ∑ K ∈ Finset.range (M + 1), dirichletEven K φ) := by ring
      _ = (-2 / ((M : ℝ) + 1)) * ∑ K ∈ Finset.range (M + 1),
            Real.cos (2 * (s : ℝ) * φ) * (Real.cos (2 * (L : ℝ) * φ) * dirichletEven K φ) := by
          rw [Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun K _ ↦ by ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_sum_pi_half]
  · have hzero : ∑ K ∈ Finset.range (M + 1), ∫ φ in (0 : ℝ)..(Real.pi / 2),
        Real.cos (2 * (s : ℝ) * φ) * (Real.cos (2 * (L : ℝ) * φ) * dirichletEven K φ) = 0 :=
      Finset.sum_eq_zero fun K hK ↦ by
        have hKM : K ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hK)
        exact integral_cos_mul_cos_mul_dirichletEven (by omega)
    rw [hzero, mul_zero]
  · intro K _
    exact (by fun_prop : Continuous fun φ : ℝ ↦ Real.cos (2 * (s : ℝ) * φ)).mul
      ((by fun_prop : Continuous fun φ : ℝ ↦ Real.cos (2 * (L : ℝ) * φ)).mul
        (continuous_dirichletEven K))

private noncomputable def cosSpan (r : ℕ) : Submodule ℝ (ℝ → ℝ) :=
  Submodule.span ℝ ((fun s : ℕ ↦ fun φ : ℝ ↦ Real.cos (2 * (s : ℝ) * φ)) '' Set.Iic r)

private lemma mul_cos_two_mem_cosSpan {r : ℕ} {u : ℝ → ℝ} (hu : u ∈ cosSpan r) :
    (fun φ : ℝ ↦ u φ * Real.cos (2 * φ)) ∈ cosSpan (r + 1) := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨s, hs, rfl⟩
    rw [Set.mem_Iic] at hs
    cases s with
    | zero =>
      have heq : (fun φ : ℝ ↦ Real.cos (2 * (0 : ℕ) * φ) * Real.cos (2 * φ)) =
          fun φ : ℝ ↦ Real.cos (2 * (1 : ℕ) * φ) := by ext φ; simp
      rw [heq]
      exact Submodule.subset_span ⟨1, Set.mem_Iic.mpr (by omega), rfl⟩
    | succ k =>
      have heq : (fun φ : ℝ ↦ Real.cos (2 * ((k + 1 : ℕ) : ℝ) * φ) * Real.cos (2 * φ)) =
          (1 / 2 : ℝ) • (fun φ : ℝ ↦ Real.cos (2 * (k : ℝ) * φ)) +
            (1 / 2 : ℝ) • (fun φ : ℝ ↦ Real.cos (2 * ((k + 2 : ℕ) : ℝ) * φ)) := by
        ext φ
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hp := two_cos_mul_cos (2 * ((k + 1 : ℕ) : ℝ) * φ) (2 * φ)
        have hc1 : Real.cos (2 * (k : ℝ) * φ) =
            Real.cos (2 * ((k + 1 : ℕ) : ℝ) * φ - 2 * φ) := by
          congr 1; push_cast; ring
        have hc2 : Real.cos (2 * ((k + 2 : ℕ) : ℝ) * φ) =
            Real.cos (2 * ((k + 1 : ℕ) : ℝ) * φ + 2 * φ) := by
          congr 1; push_cast; ring
        linarith
      rw [heq]
      exact add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, Set.mem_Iic.mpr (by omega), rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k + 2, Set.mem_Iic.mpr (by omega), rfl⟩))
  | zero =>
    have heq : (fun φ : ℝ ↦ (0 : ℝ → ℝ) φ * Real.cos (2 * φ)) = 0 := by ext φ; simp
    rw [heq]
    exact zero_mem (cosSpan (r + 1))
  | add u v _ _ ihu ihv =>
    have heq : (fun φ : ℝ ↦ (u + v) φ * Real.cos (2 * φ)) =
        (fun φ : ℝ ↦ u φ * Real.cos (2 * φ)) + (fun φ : ℝ ↦ v φ * Real.cos (2 * φ)) := by
      ext φ; simp [add_mul]
    rw [heq]
    exact add_mem ihu ihv
  | smul c u _ ihu =>
    have heq : (fun φ : ℝ ↦ (c • u) φ * Real.cos (2 * φ)) =
        c • (fun φ : ℝ ↦ u φ * Real.cos (2 * φ)) := by
      ext φ; simp [mul_assoc]
    rw [heq]
    exact Submodule.smul_mem _ c ihu

private lemma sin_even_pow_mem_cosSpan (r : ℕ) :
    (fun φ : ℝ ↦ Real.sin φ ^ (2 * r)) ∈ cosSpan r := by
  induction r with
  | zero =>
    have heq : (fun φ : ℝ ↦ Real.sin φ ^ (2 * 0)) =
        fun φ : ℝ ↦ Real.cos (2 * (0 : ℕ) * φ) := by ext φ; simp
    rw [heq]
    exact Submodule.subset_span ⟨0, Set.mem_Iic.mpr le_rfl, rfl⟩
  | succ r ih =>
    have heq : (fun φ : ℝ ↦ Real.sin φ ^ (2 * (r + 1))) =
        (1 / 2 : ℝ) • (fun φ : ℝ ↦ Real.sin φ ^ (2 * r)) -
          (1 / 2 : ℝ) • (fun φ : ℝ ↦ Real.sin φ ^ (2 * r) * Real.cos (2 * φ)) := by
      ext φ
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hsin2 : Real.sin φ ^ 2 = (1 - Real.cos (2 * φ)) / 2 := by
        linarith [one_sub_cos_two_mul_eq φ]
      rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add, hsin2]
      ring
    rw [heq]
    exact sub_mem
      (Submodule.smul_mem _ _
        (Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr (Nat.le_succ r))) ih))
      (Submodule.smul_mem _ _ (mul_cos_two_mem_cosSpan ih))

private lemma continuous_and_integral_mul_shiftedFejer_of_mem_cosSpan {r L M : ℕ}
    (hrL : r + M < L) {u : ℝ → ℝ} (hu : u ∈ cosSpan r) :
    Continuous u ∧ ∫ φ in (0 : ℝ)..(Real.pi / 2), u φ * shiftedFejer L M φ = 0 := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨s, hs, rfl⟩
    rw [Set.mem_Iic] at hs
    exact ⟨by fun_prop, integral_cos_mul_shiftedFejer (by omega)⟩
  | zero =>
    exact ⟨continuous_const, by simp⟩
  | add u v _ _ ihu ihv =>
    refine ⟨ihu.1.add ihv.1, ?_⟩
    have heq : (fun φ : ℝ ↦ (u + v) φ * shiftedFejer L M φ) =
        fun φ : ℝ ↦ u φ * shiftedFejer L M φ + v φ * shiftedFejer L M φ := by
      ext φ; simp [add_mul]
    rw [heq, integral_add_pi_half]
    · rw [ihu.2, ihv.2, add_zero]
    · exact ihu.1.mul (continuous_shiftedFejer L M)
    · exact ihv.1.mul (continuous_shiftedFejer L M)
  | smul c u _ ihu =>
    refine ⟨continuous_const.mul ihu.1, ?_⟩
    have heq : (fun φ : ℝ ↦ (c • u) φ * shiftedFejer L M φ) =
        fun φ : ℝ ↦ c * (u φ * shiftedFejer L M φ) := by
      ext φ; simp [mul_assoc]
    rw [heq, intervalIntegral.integral_const_mul, ihu.2, mul_zero]

private lemma integral_evenSymm_sin_mul_shiftedFejer {n M : ℕ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ (2 * n)) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2),
      (evenSymm p).eval (Real.sin φ) * shiftedFejer (n + 1 + M) M φ = 0 := by
  let L := n + 1 + M
  have hrew : (fun φ : ℝ ↦ (evenSymm p).eval (Real.sin φ) * shiftedFejer L M φ) =
      fun φ : ℝ ↦ ∑ r ∈ Finset.range (n + 1),
        (evenSymm p).coeff (2 * r) * (Real.sin φ ^ (2 * r) * shiftedFejer L M φ) := by
    ext φ
    rw [evenSymm_eval_eq_sum hp (Real.sin φ), Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ ↦ mul_assoc _ _ _
  rw [hrew, integral_sum_pi_half]
  · refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [intervalIntegral.integral_const_mul,
      (continuous_and_integral_mul_shiftedFejer_of_mem_cosSpan (L := L) (M := M) (by omega)
        (sin_even_pow_mem_cosSpan r)).2, mul_zero]
  · intro r _
    exact continuous_const.mul ((Real.continuous_sin.pow _).mul (continuous_shiftedFejer L M))

/-! #### Exact Telescoping Numerator and Weighted Cauchy–Schwarz Bound -/

private lemma integral_sin_mul_neg_two_cos_mul_dirichletEven {K L : ℕ} (hKL : K < L) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2),
      Real.sin φ * (-2 * Real.cos (2 * (L : ℝ) * φ) * dirichletEven K φ) =
      1 / (2 * ((L - K : ℕ) : ℝ) - 1) - 1 / (2 * ((L + K + 1 : ℕ) : ℝ) - 1) := by
  induction K with
  | zero =>
    have hrew : (fun φ : ℝ ↦ Real.sin φ *
        (-2 * Real.cos (2 * (L : ℝ) * φ) * dirichletEven 0 φ)) =
        fun φ : ℝ ↦ Real.sin φ * (-2 * Real.cos (2 * (L : ℝ) * φ)) := by
      ext φ; simp [dirichletEven]
    rw [hrew, Nat.sub_zero, Nat.add_zero]
    exact integral_sin_mul_neg_two_cos (by omega)
  | succ K ih =>
    have hstep : (fun φ : ℝ ↦ Real.sin φ *
        (-2 * Real.cos (2 * (L : ℝ) * φ) * dirichletEven (K + 1) φ)) =
        fun φ : ℝ ↦ Real.sin φ * (-2 * Real.cos (2 * (L : ℝ) * φ) * dirichletEven K φ) +
          (Real.sin φ * (-2 * Real.cos (2 * ((L - (K + 1) : ℕ) : ℝ) * φ)) +
            Real.sin φ * (-2 * Real.cos (2 * ((L + (K + 1) : ℕ) : ℝ) * φ))) := by
      ext φ
      rw [dirichletEven_succ]
      have hc := cos_mul_two_cos_sub_add (K := K) (L := L) (by omega) φ
      linarith [congrArg (fun t ↦ -2 * Real.sin φ * t) hc]
    have hc_base : Continuous fun φ : ℝ ↦
        Real.sin φ * (-2 * Real.cos (2 * (L : ℝ) * φ) * dirichletEven K φ) :=
      Real.continuous_sin.mul
        ((by fun_prop : Continuous fun φ : ℝ ↦ -2 * Real.cos (2 * (L : ℝ) * φ)).mul
          (continuous_dirichletEven K))
    rw [hstep, integral_add_pi_half hc_base (by fun_prop), ih (by omega),
      integral_add_pi_half (by fun_prop) (by fun_prop),
      integral_sin_mul_neg_two_cos (by omega), integral_sin_mul_neg_two_cos (by omega),
      show L - (K + 1) + 1 = L - K by omega,
      show L + (K + 1) = L + K + 1 by omega]
    ring

private lemma integral_sin_mul_shiftedFejer (n M : ℕ) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ * shiftedFejer (n + 1 + M) M φ =
      ((∑ j ∈ Finset.range (M + 1), 1 / (2 * ((n + 1 + j : ℕ) : ℝ) - 1)) -
        (∑ j ∈ Finset.range (M + 1), 1 / (2 * ((n + M + 2 + j : ℕ) : ℝ) - 1))) /
        ((M : ℝ) + 1) := by
  let L := n + 1 + M
  have hrew : (fun φ : ℝ ↦ Real.sin φ * shiftedFejer L M φ) =
      fun φ : ℝ ↦ (1 / ((M : ℝ) + 1)) * ∑ K ∈ Finset.range (M + 1),
        Real.sin φ * (-2 * Real.cos (2 * (L : ℝ) * φ) * dirichletEven K φ) := by
    ext φ
    simp only [shiftedFejer, fejerKernel, fejerSum]
    calc Real.sin φ * (-2 * Real.cos (2 * (L : ℝ) * φ) *
          ((∑ K ∈ Finset.range (M + 1), dirichletEven K φ) / ((M : ℝ) + 1)))
        = (1 / ((M : ℝ) + 1)) * ((Real.sin φ * (-2 * Real.cos (2 * (L : ℝ) * φ))) *
            ∑ K ∈ Finset.range (M + 1), dirichletEven K φ) := by ring
      _ = (1 / ((M : ℝ) + 1)) * ∑ K ∈ Finset.range (M + 1),
            Real.sin φ * (-2 * Real.cos (2 * (L : ℝ) * φ) * dirichletEven K φ) := by
          rw [Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun K _ ↦ by ring
  rw [hrew, intervalIntegral.integral_const_mul, integral_sum_pi_half]
  · have hsum : ∑ K ∈ Finset.range (M + 1), ∫ φ in (0 : ℝ)..(Real.pi / 2),
        Real.sin φ * (-2 * Real.cos (2 * (L : ℝ) * φ) * dirichletEven K φ) =
        (∑ K ∈ Finset.range (M + 1), 1 / (2 * ((L - K : ℕ) : ℝ) - 1)) -
          (∑ K ∈ Finset.range (M + 1), 1 / (2 * ((L + K + 1 : ℕ) : ℝ) - 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun K hK ↦ ?_
      have hKM : K ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hK)
      exact integral_sin_mul_neg_two_cos_mul_dirichletEven (by omega)
    have hrefl : ∑ K ∈ Finset.range (M + 1), 1 / (2 * ((L - K : ℕ) : ℝ) - 1) =
        ∑ j ∈ Finset.range (M + 1), 1 / (2 * ((n + 1 + j : ℕ) : ℝ) - 1) := by
      rw [← Finset.sum_range_reflect (fun K ↦ 1 / (2 * ((L - K : ℕ) : ℝ) - 1)) (M + 1)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show M + 1 - 1 - j = M - j by omega, show L - (M - j) = n + 1 + j by omega]
    have hshift : ∑ K ∈ Finset.range (M + 1), 1 / (2 * ((L + K + 1 : ℕ) : ℝ) - 1) =
        ∑ j ∈ Finset.range (M + 1), 1 / (2 * ((n + M + 2 + j : ℕ) : ℝ) - 1) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [show L + j + 1 = n + M + 2 + j by omega]
    rw [hsum, hrefl, hshift, one_div_mul_eq_div]
  · intro K _
    exact Real.continuous_sin.mul
      ((by fun_prop : Continuous fun φ : ℝ ↦ -2 * Real.cos (2 * (L : ℝ) * φ)).mul
        (continuous_dirichletEven K))

private lemma integral_dirichletEven (K : ℕ) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), dirichletEven K φ = Real.pi / 2 := by
  unfold dirichletEven
  rw [integral_add_pi_half]
  · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      intervalIntegral.integral_const_mul, integral_sum_pi_half]
    · have hzero : ∑ j ∈ Finset.Icc 1 K,
          ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos (2 * (j : ℝ) * φ) = 0 :=
        Finset.sum_eq_zero fun j hj ↦
          integral_cos_two_mul_zero_pi_div_two (Finset.mem_Icc.mp hj).1
      rw [hzero, mul_zero, add_zero]
    · intro j _; fun_prop
  · exact continuous_const
  · exact continuous_const.mul (continuous_finsetSum _ fun j _ ↦ by fun_prop)

private lemma integral_fejerKernel (M : ℕ) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), fejerKernel M φ = Real.pi / 2 := by
  unfold fejerKernel fejerSum
  rw [intervalIntegral.integral_div, integral_sum_pi_half]
  · have hsum : ∑ K ∈ Finset.range (M + 1),
        ∫ φ in (0 : ℝ)..(Real.pi / 2), dirichletEven K φ =
        ((M : ℝ) + 1) * (Real.pi / 2) := by
      simp [integral_dirichletEven]
    rw [hsum, mul_div_cancel_left₀ _ (by positivity)]
  · intro K _; exact continuous_dirichletEven K

private lemma integral_cos_four_mul_fejerKernel {L M : ℕ} (hML : M < 2 * L) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2),
      Real.cos (4 * (L : ℝ) * φ) * fejerKernel M φ = 0 := by
  have hrew : (fun φ : ℝ ↦ Real.cos (4 * (L : ℝ) * φ) * fejerKernel M φ) =
      fun φ : ℝ ↦ (-1 / 2 : ℝ) *
        (Real.cos (2 * (0 : ℕ) * φ) * shiftedFejer (2 * L) M φ) := by
    ext φ
    simp only [shiftedFejer, Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, one_mul,
      Nat.cast_mul, Nat.cast_ofNat]
    rw [show 2 * (2 * (L : ℝ)) * φ = 4 * (L : ℝ) * φ by ring]
    ring
  rw [hrew, intervalIntegral.integral_const_mul,
    integral_cos_mul_shiftedFejer (s := 0) (L := 2 * L) (M := M) (by omega), mul_zero]

private lemma integral_abs_shiftedFejer_le (n M : ℕ) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), |shiftedFejer (n + 1 + M) M φ| ≤ Real.pi / √2 := by
  let L := n + 1 + M
  let g : ℝ → ℝ := fun φ ↦ 2 * |Real.cos (2 * (L : ℝ) * φ)|
  have hnonneg : 0 ≤ ∫ φ in (0 : ℝ)..(Real.pi / 2),
      (g φ - √2) ^ 2 * fejerKernel M φ :=
    intervalIntegral.integral_nonneg (by positivity) fun φ hφ ↦
      mul_nonneg (sq_nonneg _) (fejerKernel_nonneg M hφ)
  have hcongr : ∫ φ in (0 : ℝ)..(Real.pi / 2), (g φ - √2) ^ 2 * fejerKernel M φ =
      ∫ φ in (0 : ℝ)..(Real.pi / 2),
        ((4 * fejerKernel M φ + 2 * (Real.cos (4 * (L : ℝ) * φ) * fejerKernel M φ)) -
          2 * √2 * |shiftedFejer L M φ|) := by
    refine intervalIntegral.integral_congr fun φ hφ ↦ ?_
    rw [Set.uIcc_of_le (by positivity)] at hφ
    have hfk : 0 ≤ fejerKernel M φ := fejerKernel_nonneg M hφ
    have habs_sf : |shiftedFejer L M φ| = g φ * fejerKernel M φ := by
      simp only [shiftedFejer, g]
      rw [abs_mul, abs_mul, abs_of_nonneg hfk]
      norm_num
    have hgsq : g φ ^ 2 = 2 + 2 * Real.cos (4 * (L : ℝ) * φ) := by
      dsimp only [g]
      have hsq : |Real.cos (2 * (L : ℝ) * φ)| ^ 2 = Real.cos (2 * (L : ℝ) * φ) ^ 2 := sq_abs _
      have hc2 := Real.cos_two_mul (2 * (L : ℝ) * φ)
      rw [show 2 * (2 * (L : ℝ) * φ) = 4 * (L : ℝ) * φ by ring] at hc2
      nlinarith
    calc (g φ - √2) ^ 2 * fejerKernel M φ
        = (g φ ^ 2 - 2 * √2 * g φ + √2 ^ 2) * fejerKernel M φ := by ring
      _ = (2 + 2 * Real.cos (4 * (L : ℝ) * φ) - 2 * √2 * g φ + 2) * fejerKernel M φ := by
          rw [hgsq, Real.sq_sqrt zero_le_two]
      _ = (4 * fejerKernel M φ + 2 * (Real.cos (4 * (L : ℝ) * φ) * fejerKernel M φ)) -
            2 * √2 * (g φ * fejerKernel M φ) := by ring
      _ = (4 * fejerKernel M φ + 2 * (Real.cos (4 * (L : ℝ) * φ) * fejerKernel M φ)) -
            2 * √2 * |shiftedFejer L M φ| := by rw [habs_sf]
  have hcfk : Continuous (fejerKernel M) := continuous_fejerKernel M
  have hccos : Continuous fun φ : ℝ ↦ Real.cos (4 * (L : ℝ) * φ) * fejerKernel M φ :=
    (by fun_prop : Continuous fun φ : ℝ ↦ Real.cos (4 * (L : ℝ) * φ)).mul hcfk
  have hcabs : Continuous fun φ : ℝ ↦ |shiftedFejer L M φ| := (continuous_shiftedFejer L M).abs
  have heval : ∫ φ in (0 : ℝ)..(Real.pi / 2),
        ((4 * fejerKernel M φ + 2 * (Real.cos (4 * (L : ℝ) * φ) * fejerKernel M φ)) -
          2 * √2 * |shiftedFejer L M φ|) =
      2 * Real.pi - 2 * √2 * ∫ φ in (0 : ℝ)..(Real.pi / 2), |shiftedFejer L M φ| := by
    rw [integral_sub_pi_half]
    · rw [integral_add_pi_half]
      · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, integral_fejerKernel,
          integral_cos_four_mul_fejerKernel (by omega)]
        ring
      · exact continuous_const.mul hcfk
      · exact continuous_const.mul hccos
    · exact (continuous_const.mul hcfk).add (continuous_const.mul hccos)
    · exact continuous_const.mul hcabs
  rw [hcongr, heval] at hnonneg
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma integral_sin_mul_shiftedFejer_le (n M : ℕ) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ * shiftedFejer (n + 1 + M) M φ ≤
      (Real.pi / √2) * bestUniformError (-1) 1 (2 * n) ContinuousMap.absIcc := by
  let L := n + 1 + M
  let E := bestUniformError (-1) 1 (2 * n) ContinuousMap.absIcc
  have hE_nonneg : 0 ≤ E := bestUniformError_nonneg (-1) 1 (2 * n) _
  obtain ⟨p, hp, hperr⟩ := exists_bestUniformApproximant (-1) 1 (2 * n) ContinuousMap.absIcc
  let q := evenSymm p
  have hq_norm : ‖ContinuousMap.absIcc - q.toContinuousMapOn (Set.Icc (-1) 1)‖ ≤ E :=
    (norm_sub_evenSymm_le (fun x ↦ by simp) p).trans hperr.le
  have horth : ∫ φ in (0 : ℝ)..(Real.pi / 2), q.eval (Real.sin φ) * shiftedFejer L M φ = 0 :=
    integral_evenSymm_sin_mul_shiftedFejer hp
  have heq_sub : ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ * shiftedFejer L M φ =
      ∫ φ in (0 : ℝ)..(Real.pi / 2),
        (Real.sin φ - q.eval (Real.sin φ)) * shiftedFejer L M φ := by
    have hsub : (fun φ : ℝ ↦ (Real.sin φ - q.eval (Real.sin φ)) * shiftedFejer L M φ) =
        fun φ : ℝ ↦ Real.sin φ * shiftedFejer L M φ - q.eval (Real.sin φ) * shiftedFejer L M φ := by
      ext φ; ring
    rw [hsub, integral_sub_pi_half]
    · rw [horth, sub_zero]
    · exact Real.continuous_sin.mul (continuous_shiftedFejer L M)
    · exact (q.continuous.comp Real.continuous_sin).mul (continuous_shiftedFejer L M)
  rw [heq_sub]
  calc ∫ φ in (0 : ℝ)..(Real.pi / 2),
        (Real.sin φ - q.eval (Real.sin φ)) * shiftedFejer L M φ
      ≤ ∫ φ in (0 : ℝ)..(Real.pi / 2), E * |shiftedFejer L M φ| := by
        refine intervalIntegral.integral_mono_on (by positivity)
          (cint ((Real.continuous_sin.sub (q.continuous.comp Real.continuous_sin)).mul
            (continuous_shiftedFejer L M)))
          (cint (continuous_const.mul (continuous_shiftedFejer L M).abs))
          fun φ hφ ↦ ?_
        have hsin_nonneg : 0 ≤ Real.sin φ :=
          Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 (hφ.2.trans (by linarith [Real.pi_pos]))
        have hsin_mem : Real.sin φ ∈ Set.Icc (-1 : ℝ) 1 :=
          ⟨Real.neg_one_le_sin φ, Real.sin_le_one φ⟩
        have hres_le : |Real.sin φ - q.eval (Real.sin φ)| ≤ E := by
          have h1 := ContinuousMap.norm_coe_le_norm
            (ContinuousMap.absIcc - q.toContinuousMapOn (Set.Icc (-1) 1))
            ⟨Real.sin φ, hsin_mem⟩
          rw [sub_apply, ContinuousMap.absIcc_apply,
            Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
            Real.norm_eq_abs, abs_of_nonneg hsin_nonneg] at h1
          exact h1.trans hq_norm
        calc (Real.sin φ - q.eval (Real.sin φ)) * shiftedFejer L M φ
            ≤ |(Real.sin φ - q.eval (Real.sin φ)) * shiftedFejer L M φ| := le_abs_self _
          _ = |Real.sin φ - q.eval (Real.sin φ)| * |shiftedFejer L M φ| := abs_mul _ _
          _ ≤ E * |shiftedFejer L M φ| :=
              mul_le_mul_of_nonneg_right hres_le (abs_nonneg _)
    _ = E * ∫ φ in (0 : ℝ)..(Real.pi / 2), |shiftedFejer L M φ| :=
        intervalIntegral.integral_const_mul _ _
    _ ≤ E * (Real.pi / √2) := mul_le_mul_of_nonneg_left (integral_abs_shiftedFejer_le n M) hE_nonneg
    _ = (Real.pi / √2) * E := mul_comm _ _

/-! #### Logarithmic Euler–Maclaurin Bounds for `n ≥ 4` -/

private lemma hasDerivAt_log_ratio_sub_two {t : ℝ} (ht1 : 0 < 1 + t) (ht2 : 0 < 1 - t) :
    HasDerivAt (fun s ↦ Real.log (1 + s) - Real.log (1 - s) - 2 * s)
      ((1 + t)⁻¹ + (1 - t)⁻¹ - 2) t := by
  have hd1 : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t :=
    ((hasDerivAt_id t).const_add 1).log (by dsimp; linarith)
  have hd2 : HasDerivAt (fun s ↦ Real.log (1 - s)) ((0 - 1) / (1 - t)) t :=
    ((hasDerivAt_const t 1).sub (hasDerivAt_id t)).log (by dsimp; linarith)
  have hd3 : HasDerivAt (fun s ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  exact ((hd1.sub hd2).sub hd3).congr_deriv (by ring)

private lemma pos_of_hasDerivAt_pos_on_Icc {u : ℝ} (hu0 : 0 < u) {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hd : ∀ t ∈ Set.Icc 0 u, HasDerivAt f (f' t) t)
    (hpos : ∀ c ∈ Set.Ioo 0 u, 0 < f' c) : 0 < f u := by
  have hcont : ContinuousOn f (Set.Icc 0 u) := fun t ht ↦
    (hd t ht).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hu0 hcont
    fun t ht ↦ hd t ⟨ht.1.le, ht.2.le⟩
  rw [hf0, sub_zero, sub_zero] at hslope
  have hdiv : 0 < f u / u := by rw [← hslope]; exact hpos c hc
  exact (div_pos_iff_of_pos_right hu0).mp hdiv

private lemma log_one_add_div_one_sub_bounds {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3) < Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) < 2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) := by
  rw [Real.log_div (by linarith) (by linarith)]
  constructor
  · have hfu := pos_of_hasDerivAt_pos_on_Icc hu0
      (f := fun t ↦ (Real.log (1 + t) - Real.log (1 - t) - 2 * t) - 2 * t ^ 3 / 3)
      (f' := fun t ↦ (1 + t)⁻¹ + (1 - t)⁻¹ - 2 - 2 * t ^ 2)
      (by simp)
      (fun t ht ↦ (hasDerivAt_log_ratio_sub_two (by linarith [ht.1]) (by linarith [ht.2])).sub
        ((((hasDerivAt_pow 3 t).const_mul (2 : ℝ)).div_const (3 : ℝ)).congr_deriv (by ring)))
      fun c hc ↦ by
        have hc1 : 0 < 1 + c := by linarith [hc.1]
        have hc2 : 0 < 1 - c := by linarith [hc.2]
        rw [show (1 + c)⁻¹ + (1 - c)⁻¹ - 2 - 2 * c ^ 2 =
            2 * c ^ 4 / ((1 + c) * (1 - c)) by field_simp [hc1.ne', hc2.ne']; ring]
        exact div_pos (mul_pos zero_lt_two (pow_pos hc.1 4)) (mul_pos hc1 hc2)
    linarith
  · have hu_sq : 0 < 1 - u ^ 2 := by nlinarith
    have hfu := pos_of_hasDerivAt_pos_on_Icc hu0
      (f := fun t ↦ 2 * t ^ 3 / (3 * (1 - u ^ 2)) -
        (Real.log (1 + t) - Real.log (1 - t) - 2 * t))
      (f' := fun t ↦ 2 * t ^ 2 / (1 - u ^ 2) - ((1 + t)⁻¹ + (1 - t)⁻¹ - 2))
      (by simp)
      (fun t ht ↦ ((((hasDerivAt_pow 3 t).const_mul (2 : ℝ)).div_const
          (3 * (1 - u ^ 2))).congr_deriv (by field_simp [hu_sq.ne']; ring)).sub
        (hasDerivAt_log_ratio_sub_two (by linarith [ht.1]) (by linarith [ht.2])))
      fun c hc ↦ by
        have hc1 : 0 < 1 + c := by linarith [hc.1]
        have hc2 : 0 < 1 - c := by linarith [hc.2]
        rw [show 2 * c ^ 2 / (1 - u ^ 2) - ((1 + c)⁻¹ + (1 - c)⁻¹ - 2) =
            2 * c ^ 2 * (u ^ 2 - c ^ 2) / ((1 - u ^ 2) * ((1 + c) * (1 - c))) by
          field_simp [hu_sq.ne', hc1.ne', hc2.ne']; ring]
        exact div_pos (mul_pos (mul_pos zero_lt_two (sq_pos_of_pos hc.1))
          (by nlinarith [hc.1, hc.2])) (mul_pos hu_sq (mul_pos hc1 hc2))
    linarith

private lemma odd_reciprocal_bounds {k : ℕ} (hk : 2 ≤ k) :
    (1 / 2 : ℝ) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) -
        (1 / 48 : ℝ) * (1 / ((k - 1 : ℕ) : ℝ) ^ 2 - 1 / (k : ℝ) ^ 2) <
      1 / (2 * (k : ℝ) - 1) ∧
      1 / (2 * (k : ℝ) - 1) <
        (1 / 2 : ℝ) * (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    rwa [Nat.cast_sub (by omega), Nat.cast_one]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have h2k1_pos : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  let u : ℝ := 1 / (2 * (k : ℝ) - 1)
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by dsimp [u]; rw [div_lt_one h2k1_pos]; linarith
  obtain ⟨hlo, hhi⟩ := log_one_add_div_one_sub_bounds hu0 hu1
  have hquo : (1 + u) / (1 - u) = (k : ℝ) / ((k - 1 : ℕ) : ℝ) := by
    dsimp [u]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h1mu : 0 < 1 - 1 / (2 * (k : ℝ) - 1) := by
      rw [sub_pos, div_lt_one h2k1_pos]; linarith
    rw [div_eq_div_iff h1mu.ne' hkm1_pos.ne']
    have hmul1 : (1 + 1 / (2 * (k : ℝ) - 1)) * (2 * (k : ℝ) - 1) = 2 * (k : ℝ) := by
      rw [add_mul, one_mul, div_mul_cancel₀ _ h2k1_pos.ne']; ring
    have hmul2 : (1 - 1 / (2 * (k : ℝ) - 1)) * (2 * (k : ℝ) - 1) = 2 * ((k : ℝ) - 1) := by
      rw [sub_mul, one_mul, div_mul_cancel₀ _ h2k1_pos.ne']; ring
    nlinarith
  rw [hquo, Real.log_div hk_pos.ne' hk1_pos.ne'] at hlo hhi
  constructor
  · have hrem : 2 * u ^ 3 / (3 * (1 - u ^ 2)) <
        (1 / 24 : ℝ) * (1 / ((k - 1 : ℕ) : ℝ) ^ 2 - 1 / (k : ℝ) ^ 2) := by
      dsimp [u]
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h1mu2 : 1 - (1 / (2 * (k : ℝ) - 1)) ^ 2 =
          4 * (k : ℝ) * ((k : ℝ) - 1) / (2 * (k : ℝ) - 1) ^ 2 := by
        field_simp [h2k1_pos.ne']; ring
      have hlhs : 2 * (1 / (2 * (k : ℝ) - 1)) ^ 3 /
          (3 * (1 - (1 / (2 * (k : ℝ) - 1)) ^ 2)) =
          1 / (6 * (2 * (k : ℝ) - 1) * (k : ℝ) * ((k : ℝ) - 1)) := by
        rw [h1mu2]; field_simp [h2k1_pos.ne', hk_pos.ne', hkm1_pos.ne']; ring
      have hrhs : (1 / 24 : ℝ) * (1 / ((k : ℝ) - 1) ^ 2 - 1 / (k : ℝ) ^ 2) =
          (2 * (k : ℝ) - 1) / (24 * (k : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2) := by
        field_simp [hk_pos.ne', hkm1_pos.ne']; ring
      rw [hlhs, hrhs, div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hk_pos, mul_pos hk_pos hkm1_pos]
    dsimp [u] at hhi
    linarith
  · dsimp [u] at hlo
    have hu3 : 0 < u ^ 3 := by positivity
    dsimp [u] at hu3
    linarith

private lemma log_sixteen_sevenths_gt : (41 / 50 : ℝ) < Real.log (16 / 7 : ℝ) := by
  have h := (log_one_add_div_one_sub_bounds (u := 9 / 23) (by norm_num) (by norm_num)).1
  rw [show ((1 : ℝ) + 9 / 23) / (1 - 9 / 23) = 16 / 7 by norm_num] at h
  linarith [show (41 / 50 : ℝ) < 2 * (9 / 23 + (9 / 23 : ℝ) ^ 3 / 3) by norm_num]

private lemma sum_odd_reciprocal_first_gt {n : ℕ} (hn : 4 ≤ n) :
    (1 / 2 : ℝ) * Real.log 4 - 1 / (48 * (n : ℝ) ^ 2) <
      ∑ j ∈ Finset.range (3 * n), 1 / (2 * ((n + 1 + j : ℕ) : ℝ) - 1) := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlt : ∑ j ∈ Finset.range (3 * n),
      ((1 / 2 : ℝ) * (Real.log ((n + 1 + j : ℕ) : ℝ) - Real.log ((n + j : ℕ) : ℝ)) -
        (1 / 48 : ℝ) * (1 / ((n + j : ℕ) : ℝ) ^ 2 - 1 / ((n + 1 + j : ℕ) : ℝ) ^ 2)) <
      ∑ j ∈ Finset.range (3 * n), 1 / (2 * ((n + 1 + j : ℕ) : ℝ) - 1) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun j _ ↦ ?_
    simpa [show n + 1 + j - 1 = n + j by omega] using
      (odd_reciprocal_bounds (k := n + 1 + j) (by omega)).1
  let g : ℕ → ℝ := fun j ↦
    (1 / 2 : ℝ) * Real.log ((n + j : ℕ) : ℝ) + (1 / 48 : ℝ) / ((n + j : ℕ) : ℝ) ^ 2
  have htele : ∑ j ∈ Finset.range (3 * n),
      ((1 / 2 : ℝ) * (Real.log ((n + 1 + j : ℕ) : ℝ) - Real.log ((n + j : ℕ) : ℝ)) -
        (1 / 48 : ℝ) * (1 / ((n + j : ℕ) : ℝ) ^ 2 - 1 / ((n + 1 + j : ℕ) : ℝ) ^ 2)) =
      (1 / 2 : ℝ) * (Real.log ((n + 3 * n : ℕ) : ℝ) - Real.log (n : ℝ)) -
        1 / (48 * (n : ℝ) ^ 2) + 1 / (48 * ((n + 3 * n : ℕ) : ℝ) ^ 2) := by
    have hterm : ∀ j, (1 / 2 : ℝ) *
          (Real.log ((n + 1 + j : ℕ) : ℝ) - Real.log ((n + j : ℕ) : ℝ)) -
        (1 / 48 : ℝ) * (1 / ((n + j : ℕ) : ℝ) ^ 2 - 1 / ((n + 1 + j : ℕ) : ℝ) ^ 2) =
        g (j + 1) - g j := fun j ↦ by
      dsimp [g]; rw [show n + (j + 1) = n + 1 + j by omega]; ring
    simp_rw [hterm, Finset.sum_range_sub g (3 * n)]
    dsimp [g]; ring
  have hlog4 : Real.log ((n + 3 * n : ℕ) : ℝ) - Real.log (n : ℝ) = Real.log 4 := by
    rw [show n + 3 * n = 4 * n by omega, Nat.cast_mul, Nat.cast_ofNat,
      ← Real.log_div (by positivity) hn_pos.ne', mul_div_cancel_right₀ _ hn_pos.ne']
  rw [htele, hlog4] at hlt
  have htail : (0 : ℝ) < 1 / (48 * ((n + 3 * n : ℕ) : ℝ) ^ 2) := by positivity
  linarith

private lemma sum_odd_reciprocal_second_lt {n : ℕ} (hn : 4 ≤ n) :
    ∑ j ∈ Finset.range (3 * n), 1 / (2 * ((4 * n + 1 + j : ℕ) : ℝ) - 1) <
      (1 / 2 : ℝ) * Real.log (7 / 4 : ℝ) := by
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlt : ∑ j ∈ Finset.range (3 * n), 1 / (2 * ((4 * n + 1 + j : ℕ) : ℝ) - 1) <
      ∑ j ∈ Finset.range (3 * n),
        (1 / 2 : ℝ) * (Real.log ((4 * n + 1 + j : ℕ) : ℝ) -
          Real.log ((4 * n + j : ℕ) : ℝ)) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) fun j _ ↦ ?_
    simpa [show 4 * n + 1 + j - 1 = 4 * n + j by omega] using
      (odd_reciprocal_bounds (k := 4 * n + 1 + j) (by omega)).2
  let g : ℕ → ℝ := fun j ↦ (1 / 2 : ℝ) * Real.log ((4 * n + j : ℕ) : ℝ)
  have htele : ∑ j ∈ Finset.range (3 * n),
      (1 / 2 : ℝ) * (Real.log ((4 * n + 1 + j : ℕ) : ℝ) -
        Real.log ((4 * n + j : ℕ) : ℝ)) =
      (1 / 2 : ℝ) * Real.log (7 / 4 : ℝ) := by
    have hterm : ∀ j, (1 / 2 : ℝ) *
        (Real.log ((4 * n + 1 + j : ℕ) : ℝ) - Real.log ((4 * n + j : ℕ) : ℝ)) =
        g (j + 1) - g j := fun j ↦ by
      dsimp [g]; rw [show 4 * n + (j + 1) = 4 * n + 1 + j by omega]; ring
    simp_rw [hterm, Finset.sum_range_sub g (3 * n)]
    dsimp [g]
    rw [show 4 * n + 3 * n = 7 * n by omega, ← mul_sub,
      ← Real.log_div (by positivity) (by positivity)]
    push_cast
    rw [mul_div_mul_right (7 : ℝ) (4 : ℝ) hn_pos.ne']
  linarith

private lemma lt_bestUniformError_absIcc_of_four_le {n : ℕ} (hn : 4 ≤ n) :
    1 / (4 * (1 + √2) * (2 * (n : ℝ) - 1)) <
      bestUniformError (-1) 1 (2 * n) ContinuousMap.absIcc := by
  let M : ℕ := 3 * n - 1
  have hM1 : M + 1 = 3 * n := by omega
  have hM1_cast : ((M : ℝ) + 1) = 3 * (n : ℝ) := by exact_mod_cast hM1
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hS1 : (1 / 2 : ℝ) * Real.log 4 - 1 / (48 * (n : ℝ) ^ 2) <
      ∑ j ∈ Finset.range (M + 1), 1 / (2 * ((n + 1 + j : ℕ) : ℝ) - 1) := by
    rw [hM1]; exact sum_odd_reciprocal_first_gt hn
  have hS2 : ∑ j ∈ Finset.range (M + 1), 1 / (2 * ((n + M + 2 + j : ℕ) : ℝ) - 1) <
      (1 / 2 : ℝ) * Real.log (7 / 4 : ℝ) := by
    rw [hM1, show n + M + 2 = 4 * n + 1 by omega]; exact sum_odd_reciprocal_second_lt hn
  have hlog_diff : Real.log 4 - Real.log (7 / 4 : ℝ) = Real.log (16 / 7 : ℝ) := by
    rw [← Real.log_div (by positivity) (by positivity)]; norm_num
  have hnum_gt : (41 / 100 - 1 / (48 * (n : ℝ) ^ 2)) / (3 * (n : ℝ)) <
      ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.sin φ * shiftedFejer (n + 1 + M) M φ := by
    rw [integral_sin_mul_shiftedFejer n M, hM1_cast]
    exact div_lt_div_of_pos_right (by linarith [log_sixteen_sevenths_gt]) (by positivity)
  have hE_gt : (√2 / Real.pi) * ((41 / 100 - 1 / (48 * (n : ℝ) ^ 2)) / (3 * (n : ℝ))) <
      bestUniformError (-1) 1 (2 * n) ContinuousMap.absIcc := by
    have h1 := mul_lt_mul_of_pos_left
      (hnum_gt.trans_le (integral_sin_mul_shiftedFejer_le n M))
      (by positivity : 0 < √2 / Real.pi)
    have hcancel : (√2 / Real.pi) *
        ((Real.pi / √2) * bestUniformError (-1) 1 (2 * n) ContinuousMap.absIcc) =
        bestUniformError (-1) 1 (2 * n) ContinuousMap.absIcc := by
      have hs2_ne : (√2 : ℝ) ≠ 0 := by positivity
      field_simp [Real.pi_ne_zero, hs2_ne]
    rwa [hcancel] at h1
  refine lt_trans ?_ hE_gt
  have hs := sqrt_two_gt_d3
  have hpi : Real.pi < 3142 / 1000 := Real.pi_lt_d4.trans (by norm_num)
  have hnum_pos : 0 < 41 / 100 - 1 / (48 * (n : ℝ) ^ 2) := by
    have hn2 : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hinv : 1 / (48 * (n : ℝ) ^ 2) ≤ 1 / (48 * 16) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hrat1 : 1 / (4 * (1 + √2) * (2 * (n : ℝ) - 1)) <
      1 / (4 * (1 + 1414 / 1000) * (2 * (n : ℝ) - 1)) :=
    one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have hrat2 : (1414 / 3142 : ℝ) * ((41 / 100 - 1 / (48 * (n : ℝ) ^ 2)) / (3 * (n : ℝ))) <
      (√2 / Real.pi) * ((41 / 100 - 1 / (48 * (n : ℝ) ^ 2)) / (3 * (n : ℝ))) := by
    refine mul_lt_mul_of_pos_right ?_ (div_pos hnum_pos (by positivity))
    rw [div_lt_div_iff₀ (by positivity) Real.pi_pos]
    nlinarith [Real.pi_pos]
  refine hrat1.trans (lt_trans ?_ hrat2)
  have halg : (1414 / 3142 : ℝ) * ((41 / 100 - 1 / (48 * (n : ℝ) ^ 2)) / (3 * (n : ℝ))) =
      (1414 * (41 / 100 * (n : ℝ) ^ 2 - 1 / 48)) / (3142 * 3 * (n : ℝ) ^ 3) := by
    field_simp [hn_pos.ne']
  rw [halg, div_lt_div_iff₀ (by positivity) (by positivity)]
  let m : ℝ := (n : ℝ) - 4
  have hm : 0 ≤ m := by dsimp [m]; linarith
  have hpoly : 4 * (1 + 1414 / 1000) * (2 * (n : ℝ) - 1) *
        (1414 * (41 / 100 * (n : ℝ) ^ 2 - 1 / 48)) -
      1 * (3142 * 3 * (n : ℝ) ^ 3) =
      (1628807221 / 75000 : ℝ) + (1485165427 / 37500 : ℝ) * m +
        (97758107 / 6250 : ℝ) * m ^ 2 + (5531059 / 3125 : ℝ) * m ^ 3 := by
    dsimp [m]; ring
  have hpos : 0 < (1628807221 / 75000 : ℝ) + (1485165427 / 37500 : ℝ) * m +
      (97758107 / 6250 : ℝ) * m ^ 2 + (5531059 / 3125 : ℝ) * m ^ 3 := by positivity
  linarith

/-- **Bernstein's quantitative lower bound on `E_{2n}(|x|; [-1, 1])`**: for every integer
`1 ≤ n`, the degree-`2 * n` best uniform polynomial approximation error of `x ↦ |x|` on
`Set.Icc (-1 : ℝ) 1` strictly exceeds `1 / (4 * (1 + √2) * (2 * n - 1))`. -/
theorem lt_bestUniformError_absIcc_two_mul {n : ℕ} (hn : 1 ≤ n) :
    1 / (4 * (1 + √2) * (2 * (n : ℝ) - 1)) <
      bestUniformError (-1) 1 (2 * n) ContinuousMap.absIcc := by
  by_cases hn4 : 4 ≤ n
  · exact lt_bestUniformError_absIcc_of_four_le hn4
  · interval_cases n
    · simpa using lt_bestUniformError_absIcc_two
    · simpa using lt_bestUniformError_absIcc_four
    · simpa using lt_bestUniformError_absIcc_six

/-- Degree-complexity corollary of Bernstein's lower bound: if `0 < ε < 1 / 2` and
`Polynomial.bestUniformError (-1) 1 (2 * n) ContinuousMap.absIcc ≤ ε`, then
`1 / (20 * ε) < (n : ℝ)`. -/
theorem one_div_twenty_mul_lt_of_bestUniformError_absIcc_le {n : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε : ε < 1 / 2)
    (herr : bestUniformError (-1) 1 (2 * n) ContinuousMap.absIcc ≤ ε) :
    1 / (20 * ε) < (n : ℝ) := by
  have hn : 1 ≤ n := by
    by_contra! hn0
    have hn_eq : n = 0 := Nat.lt_one_iff.mp hn0
    subst hn_eq
    simp only [mul_zero, bestUniformError_absIcc_zero] at herr
    linarith
  have hbern := (lt_bestUniformError_absIcc_two_mul hn).trans_le herr
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
  have hdenom_pos : 0 < 4 * (1 + √2) * (2 * (n : ℝ) - 1) := by positivity
  have hmul : 1 < ε * (4 * (1 + √2) * (2 * (n : ℝ) - 1)) := by
    linarith [(div_lt_iff₀ hdenom_pos).mp hbern]
  have hlt20 : 4 * (1 + √2) * (2 * (n : ℝ) - 1) < 20 * (n : ℝ) := by
    nlinarith [sqrt_two_lt_three_halves]
  have hmul20 : 1 < (n : ℝ) * (20 * ε) := by
    linarith [mul_lt_mul_of_pos_left hlt20 hε0]
  exact (div_lt_iff₀ (by positivity)).mpr hmul20

/-- Pointwise degree-complexity corollary of Bernstein's lower bound: if `0 < ε < 1 / 2`,
`p ∈ Polynomial.degreeLE ℝ (2 * n : ℕ)`, and `|(|x| - p.eval x)| ≤ ε` for all
`x ∈ Set.Icc (-1 : ℝ) 1`, then `1 / (20 * ε) < (n : ℝ)`. -/
theorem one_div_twenty_mul_lt_of_forall_abs_sub_le {n : ℕ} {ε : ℝ} {p : ℝ[X]}
    (hε0 : 0 < ε) (hε : ε < 1 / 2) (hp : p ∈ Polynomial.degreeLE ℝ (2 * n : ℕ))
    (herr : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |(|x| - p.eval x)| ≤ ε) :
    1 / (20 * ε) < (n : ℝ) := by
  refine one_div_twenty_mul_lt_of_bestUniformError_absIcc_le hε0 hε ?_
  refine (bestUniformError_le_of_mem_degreeLE _ hp).trans ?_
  refine (ContinuousMap.norm_le _ hε0.le).mpr fun x ↦ ?_
  simpa [Real.norm_eq_abs] using herr x.val x.property

end Polynomial
end
