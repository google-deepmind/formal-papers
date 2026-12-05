module

public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.NumberTheory.SumPrimeReciprocals

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gross–Harris Local and Global Unitary Motive Factors

This module develops the arithmetic, combinatorial, and analytic theory of the Gross–Harris
unitary motive factor of an unramified unitary group of rank `m`:

1. **Local Tate-Twisted Euler Factors and Gross's Unitary Motive Factor**:
   `IsUnramifiedSign`, `localTateFactor`, `unitaryMotiveFactor`, `shiftedLocalTateFactor`, and
   `shiftedUnitaryMotiveFactor` (`2 ≤ q`, `ε ∈ {-1, 1}`), with `[1/2, 3/2]` denominator bounds,
   strict positivity, rank recurrence, sandwich bounds, and split/inert monotonicity dichotomies.
2. **Even/Odd Weight Parity Dichotomy, Dedekind Factorization, and Base-Change Ratio**:
   `localZetaFactor`, `localQuadLFactor`, `evenZetaSubproduct`, and `oddQuadLSubproduct`, proving
   parity splitting, split and inert quadratic Dedekind factorizations, and base-change ratios.
3. **Canonical Bruhat–Tits Hyperspecial Tamagawa Volume and Finite Reductive Group Counts**:
   `reductiveResidueOrder` and `tamagawaHyperspecialVol` (`|G(𝔽_q)| / q^{m^2}`), proving the
   product formula, `(0, 1 + 1 / q] ⊂ (0, 2)` bounds, exact reciprocity with `unitaryMotiveFactor`,
   `Matrix.GeneralLinearGroup (Fin m) (ZMod p)` agreement, and concrete inert unitary group counts.
4. **Global Euler-Product Convergence Outside `S` and Gross's `j = 1` Divergence Dichotomy**:
   `higherTwistMotiveCore`, `globalShiftedPartialTateL`, `globalShiftedMotiveProduct`,
   `globalPartialTateL`, and `globalHigherTwistCore`, proving `Summable` log-series, `HasProd`
   convergence, finite-product commutation, prime-filtration limits, and split `j = 1` divergence.
5. **Closed Ground Evaluations and Sharpness Counterexamples**:
   Closed rational evaluations for `m = 1..4` and `q = 2, 3, 5`, plus `q = 1` and parity sharpness.

## References

* B. H. Gross (1997), *On the motive of a reductive group*, Invent. Math. 130, 287–313, §4.
* R. N. Harris (2014), *The refined Gross–Prasad conjecture for unitary groups*, IMRN, No. 2, §1.2.
* A. Ichino and T. Ikeda (2010), *Geom. Funct. Anal.* 19, 1387–1425, §1.
-/

@[expose] public section

namespace RepresentationTheory.PAdicGroups.UnitaryMotiveFactor

/-! ### Section 1: Local Tate-Twisted Euler Factors and Gross's Unitary Motive Factor -/

section LocalMotiveFactor

/-- Predicate characterizing an unramified local quadratic character sign `ε ∈ {1, -1}`. -/
def IsUnramifiedSign (ε : ℤ) : Prop := ε = 1 ∨ ε = -1

/-- The split Frobenius sign `ε = 1` is a valid unramified quadratic sign. -/
theorem isUnramifiedSign_one : IsUnramifiedSign 1 := Or.inl rfl

/-- The inert Frobenius sign `ε = -1` is a valid unramified quadratic sign. -/
theorem isUnramifiedSign_neg_one : IsUnramifiedSign (-1) := Or.inr rfl

/-- The ramified value `ε = 0` is not an unramified quadratic sign. -/
theorem not_isUnramifiedSign_zero : ¬ IsUnramifiedSign 0 := by
  rintro (h | h)
  · norm_num at h
  · norm_num at h

/-- Every unramified sign squares to `1` in `ℤ` and `ℝ`, and its powers have unit absolute value. -/
theorem sign_sq_and_abs_pow {ε : ℤ} (hε : IsUnramifiedSign ε) (j : ℕ) :
    ε ^ 2 = 1 ∧ (ε : ℝ) ^ 2 = 1 ∧ |(ε : ℝ) ^ j| = 1 := by
  rw [abs_pow]
  rcases hε with rfl | rfl
  · norm_num
  · norm_num

private theorem pow_bounds_of_sign {ε : ℤ} (hε : IsUnramifiedSign ε) (j : ℕ) :
    (-1 : ℝ) ≤ (ε : ℝ) ^ j ∧ (ε : ℝ) ^ j ≤ 1 :=
  abs_le.mp (le_of_eq (sign_sq_and_abs_pow hε j).2.2)

/-- Individual local Tate-twisted Euler factor `L_v(j, ω_{E_v/F_v}^j) = (1 - ε^j q^{-j})⁻¹`. -/
noncomputable def localTateFactor (q : ℕ) (ε : ℤ) (j : ℕ) : ℝ := (1 - (ε : ℝ) ^ j / (q : ℝ) ^ j)⁻¹

/-- Gross's local unitary motive factor `Δ_{U_m, v} = ∏_{j=1}^m (1 - ε^j q^{-j})⁻¹` of rank `m`. -/
noncomputable def unitaryMotiveFactor (m q : ℕ) (ε : ℤ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 m, localTateFactor q ε j

/-- Shifted local Tate-twisted Euler factor `L_v(σ + j, ω_{E_v/F_v}^j) = (1 - ε^j q^{-(σ+j)})⁻¹`. -/
noncomputable def shiftedLocalTateFactor (q : ℕ) (ε : ℤ) (j : ℕ) (σ : ℝ) : ℝ :=
  (1 - (ε : ℝ) ^ j / (q : ℝ) ^ (σ + (j : ℝ)))⁻¹

/-- Shifted Gross local unitary motive factor `Δ_{U_m, v}(σ) = ∏_{j=1}^m L_v(σ + j, ω^j)`. -/
noncomputable def shiftedUnitaryMotiveFactor (m q : ℕ) (ε : ℤ) (σ : ℝ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 m, shiftedLocalTateFactor q ε j σ

/-- In rank zero, Gross's local unitary motive factor is the empty product `1`. -/
@[scoped simp] theorem unitaryMotiveFactor_zero (q : ℕ) (ε : ℤ) :
    unitaryMotiveFactor 0 q ε = 1 := by simp [unitaryMotiveFactor]

/-- In rank zero, the shifted Gross motive factor is the empty product `1`. -/
@[scoped simp] theorem shiftedUnitaryMotiveFactor_zero_rank (q : ℕ) (ε : ℤ) (σ : ℝ) :
    shiftedUnitaryMotiveFactor 0 q ε σ = 1 := by simp [shiftedUnitaryMotiveFactor]

/-- In rank one, Gross's local unitary motive factor equals the `j = 1` local Euler factor. -/
theorem unitaryMotiveFactor_one {q : ℕ} (hq : 2 ≤ q) (ε : ℤ) :
    unitaryMotiveFactor 1 q ε = localTateFactor q ε 1 := by
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (by omega : q ≠ 0) : (q : ℝ) ≠ 0)
  simp [unitaryMotiveFactor]

/-- At shift `σ = 0`, `shiftedLocalTateFactor` specializes to `localTateFactor` (`2 ≤ q`). -/
theorem shiftedLocalTateFactor_at_zero {q j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) (ε : ℤ) :
    shiftedLocalTateFactor q ε j 0 = localTateFactor q ε j := by
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (by omega : q + j ≠ 0) : ((q + j : ℕ) : ℝ) ≠ 0)
  simp [shiftedLocalTateFactor, localTateFactor, Real.rpow_natCast]

/-- At shift `σ = 0`, `shiftedUnitaryMotiveFactor` equals `unitaryMotiveFactor` (`2 ≤ q`). -/
theorem shiftedUnitaryMotiveFactor_at_zero {m q : ℕ} (hq : 2 ≤ q) (ε : ℤ) :
    shiftedUnitaryMotiveFactor m q ε 0 = unitaryMotiveFactor m q ε :=
  Finset.prod_congr rfl fun _ hj ↦ shiftedLocalTateFactor_at_zero hq (Finset.mem_Icc.mp hj).1 ε

private theorem neg_one_cast_even (k : ℕ) : ((-1 : ℤ) : ℝ) ^ (2 * k) = 1 := by
  rw [pow_mul]
  norm_num

private theorem neg_one_cast_odd (k : ℕ) : ((-1 : ℤ) : ℝ) ^ (2 * k + 1) = -1 := by
  rw [pow_add, pow_mul]
  norm_num

private theorem icc_one_succ (n : ℕ) :
    Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) ∧ n + 1 ∉ Finset.Icc 1 n := by
  refine ⟨?_, by simp⟩
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

private theorem two_le_real_pow {q j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) : (2 : ℝ) ≤ (q : ℝ) ^ j :=
  le_trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
    (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) j)

private theorem real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a t)) (hfg a (Finset.mem_insert_self a t)))

/-- Explicit `[1/2, 3/2]` bounds and strict positivity of `1 - ε^j / q^j` (`2 ≤ q`, `1 ≤ j`). -/
theorem euler_denom_bounds {q j : ℕ} {ε : ℤ} (hq : 2 ≤ q) (hj : 1 ≤ j)
    (hε : IsUnramifiedSign ε) :
    (1 : ℝ) / 2 ≤ 1 - (ε : ℝ) ^ j / (q : ℝ) ^ j ∧ 1 - (ε : ℝ) ^ j / (q : ℝ) ^ j ≤ 3 / 2 ∧
      0 < 1 - (ε : ℝ) ^ j / (q : ℝ) ^ j ∧ 1 - (ε : ℝ) ^ j / (q : ℝ) ^ j ≠ 0 := by
  have hpow : (2 : ℝ) ≤ (q : ℝ) ^ j := two_le_real_pow hq hj
  have habs : |(ε : ℝ) ^ j / (q : ℝ) ^ j| ≤ 1 / 2 := by
    rw [abs_div, (sign_sq_and_abs_pow hε j).2.2, abs_of_pos (by linarith)]
    exact one_div_le_one_div_of_le (by norm_num) hpow
  rcases abs_le.mp habs with ⟨hlo, hhi⟩
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Strict positivity and nonvanishing of each local Tate-twisted Euler factor `L_v(j, ω^j)`. -/
theorem localTateFactor_pos {q j : ℕ} {ε : ℤ} (hq : 2 ≤ q) (hj : 1 ≤ j)
    (hε : IsUnramifiedSign ε) : 0 < localTateFactor q ε j ∧ localTateFactor q ε j ≠ 0 := by
  have hp : 0 < localTateFactor q ε j := inv_pos.mpr (euler_denom_bounds hq hj hε).2.2.1
  exact ⟨hp, ne_of_gt hp⟩

/-- Strict positivity and nonvanishing of Gross's local unitary motive factor `Δ_{U_m, v}`. -/
theorem unitaryMotiveFactor_pos {m q : ℕ} {ε : ℤ} (hq : 2 ≤ q) (hε : IsUnramifiedSign ε) :
    0 < unitaryMotiveFactor m q ε ∧ unitaryMotiveFactor m q ε ≠ 0 := by
  have hp : 0 < unitaryMotiveFactor m q ε :=
    Finset.prod_pos fun _ hj ↦ (localTateFactor_pos hq (Finset.mem_Icc.mp hj).1 hε).1
  exact ⟨hp, ne_of_gt hp⟩

/-- Exact rank-step recurrence `Δ_{U_{m+1}, v} = Δ_{U_m, v} · L_v(m + 1, ω^{m+1})` for `2 ≤ q`. -/
theorem unitaryMotiveFactor_succ (m : ℕ) {q : ℕ} (hq : 2 ≤ q) (ε : ℤ) :
    unitaryMotiveFactor (m + 1) q ε = unitaryMotiveFactor m q ε * localTateFactor q ε (m + 1) := by
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (by omega : q ≠ 0) : (q : ℝ) ≠ 0)
  unfold unitaryMotiveFactor
  obtain ⟨hsplit, hnot⟩ := icc_one_succ m
  rw [hsplit, Finset.prod_insert hnot]
  ring

/-- Pointwise sandwich `L_v^{\mathrm{inert}}(j) ≤ L_v(j, ω^j) ≤ L_v^{\mathrm{split}}(j)`. -/
theorem localTateFactor_inert_split_bounds {q j : ℕ} {ε : ℤ} (hq : 2 ≤ q) (hj : 1 ≤ j)
    (hε : IsUnramifiedSign ε) :
    localTateFactor q (-1) j ≤ localTateFactor q ε j ∧
      localTateFactor q ε j ≤ localTateFactor q 1 j := by
  have hmain : localTateFactor q (-1) j ≤ localTateFactor q 1 j := by
    unfold localTateFactor
    refine inv_anti₀ (euler_denom_bounds hq hj isUnramifiedSign_one).2.2.1 ?_
    have hqp : (0 : ℝ) ≤ (q : ℝ) ^ j := le_trans (by norm_num) (two_le_real_pow hq hj)
    have hb : ((-1 : ℤ) : ℝ) ^ j ≤ ((1 : ℤ) : ℝ) ^ j := by
      simpa using (pow_bounds_of_sign isUnramifiedSign_neg_one j).2
    linarith [div_le_div_of_nonneg_right hb hqp]
  rcases hε with rfl | rfl
  · exact ⟨hmain, le_rfl⟩
  · exact ⟨le_rfl, hmain⟩

/-- Two-sided sandwich bounding `Δ_{U_m}(q, ε)` between inert (`ε = -1`) and split (`ε = 1`). -/
theorem unitaryMotiveFactor_sandwich {m q : ℕ} {ε : ℤ} (hq : 2 ≤ q) (hε : IsUnramifiedSign ε) :
    unitaryMotiveFactor m q (-1) ≤ unitaryMotiveFactor m q ε ∧
      unitaryMotiveFactor m q ε ≤ unitaryMotiveFactor m q 1 := by
  unfold unitaryMotiveFactor
  refine ⟨real_prod_le_prod (Finset.Icc 1 m) ?_ ?_, real_prod_le_prod (Finset.Icc 1 m) ?_ ?_⟩
  · exact fun j hj ↦ le_of_lt
      (localTateFactor_pos hq (Finset.mem_Icc.mp hj).1 isUnramifiedSign_neg_one).1
  · exact fun j hj ↦ (localTateFactor_inert_split_bounds hq (Finset.mem_Icc.mp hj).1 hε).1
  · exact fun j hj ↦ le_of_lt (localTateFactor_pos hq (Finset.mem_Icc.mp hj).1 hε).1
  · exact fun j hj ↦ (localTateFactor_inert_split_bounds hq (Finset.mem_Icc.mp hj).1 hε).2

/-- At every split place (`ε = 1`), `1 < L_v(j, 1)` for `2 ≤ q` and `1 ≤ j`. -/
theorem one_lt_localTateFactor_split {q j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) :
    1 < localTateFactor q 1 j := by
  unfold localTateFactor
  have hqp : (0 : ℝ) < (q : ℝ) ^ j := lt_of_lt_of_le (by norm_num) (two_le_real_pow hq hj)
  have hdiv : 0 < ((1 : ℤ) : ℝ) ^ j / (q : ℝ) ^ j := by simpa using div_pos one_pos hqp
  exact (one_lt_inv₀ (euler_denom_bounds hq hj isUnramifiedSign_one).2.2.1).mpr (by linarith)

/-- Strict rank monotonicity `Δ_{U_{m₁}}^{\mathrm{split}}(q) < Δ_{U_{m₂}}^{\mathrm{split}}(q)`. -/
theorem unitaryMotiveFactor_split_strictMono {m₁ m₂ q : ℕ} (hq : 2 ≤ q) (hlt : m₁ < m₂) :
    unitaryMotiveFactor m₁ q 1 < unitaryMotiveFactor m₂ q 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
  clear hlt
  induction k with
  | zero =>
    simp only [Nat.add_zero, unitaryMotiveFactor_succ m₁ hq 1]
    exact lt_mul_of_one_lt_right (unitaryMotiveFactor_pos hq isUnramifiedSign_one).1
      (one_lt_localTateFactor_split hq (by omega))
  | succ k ih =>
    rw [show m₁ + (k + 1) + 1 = (m₁ + k + 1) + 1 by omega,
      unitaryMotiveFactor_succ (m₁ + k + 1) hq 1]
    exact lt_trans ih (lt_mul_of_one_lt_right (unitaryMotiveFactor_pos hq isUnramifiedSign_one).1
      (one_lt_localTateFactor_split hq (by omega)))

/-- At every split place and positive rank `1 ≤ m`, `1 < Δ_{U_m}^{\mathrm{split}}(q)`. -/
theorem one_lt_unitaryMotiveFactor_split {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) :
    1 < unitaryMotiveFactor m q 1 := by
  rw [← unitaryMotiveFactor_zero q 1]
  exact unitaryMotiveFactor_split_strictMono hq (by omega)

/-- Strict residue-cardinality anti-monotonicity of split local Euler factors (`2 ≤ q₁ < q₂`). -/
theorem localTateFactor_split_strictAnti_q {q₁ q₂ j : ℕ} (hq₁ : 2 ≤ q₁) (hj : 1 ≤ j)
    (hlt : q₁ < q₂) :
    localTateFactor q₂ 1 j < localTateFactor q₁ 1 j := by
  unfold localTateFactor
  have hpow₁_pos : (0 : ℝ) < (q₁ : ℝ) ^ j :=
    lt_of_lt_of_le (by norm_num) (two_le_real_pow hq₁ hj)
  have hdiv : ((1 : ℤ) : ℝ) ^ j / (q₂ : ℝ) ^ j < ((1 : ℤ) : ℝ) ^ j / (q₁ : ℝ) ^ j := by
    simp only [Int.cast_one, one_pow]
    exact one_div_lt_one_div_of_lt hpow₁_pos
      (pow_lt_pow_left₀ (by exact_mod_cast hlt) (by positivity) (by omega))
  exact inv_strictAnti₀ (euler_denom_bounds hq₁ hj isUnramifiedSign_one).2.2.1 (by linarith)

/-- Strict residue-cardinality anti-monotonicity at split places (`1 ≤ m`, `2 ≤ q₁ < q₂`). -/
theorem unitaryMotiveFactor_split_anti_q {m q₁ q₂ : ℕ} (hm : 1 ≤ m) (hq₁ : 2 ≤ q₁)
    (hlt : q₁ < q₂) : unitaryMotiveFactor m q₂ 1 < unitaryMotiveFactor m q₁ 1 := by
  have hq₂ : 2 ≤ q₂ := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero =>
    simp only [Nat.add_zero, unitaryMotiveFactor_one hq₂, unitaryMotiveFactor_one hq₁]
    exact localTateFactor_split_strictAnti_q hq₁ (le_refl 1) hlt
  | succ k ih =>
    rw [show 1 + (k + 1) = (1 + k) + 1 by omega,
      unitaryMotiveFactor_succ (1 + k) hq₂ 1, unitaryMotiveFactor_succ (1 + k) hq₁ 1]
    exact mul_lt_mul ih (le_of_lt (localTateFactor_split_strictAnti_q hq₁ (by omega) hlt))
      (localTateFactor_pos hq₂ (by omega) isUnramifiedSign_one).1
      (le_of_lt (unitaryMotiveFactor_pos hq₁ isUnramifiedSign_one).1)

/-- Alternating residue-cardinality monotonicity of inert Euler factors (`2 ≤ q₁ < q₂`). -/
theorem localTateFactor_inert_q_dichotomy {q₁ q₂ k : ℕ} (hq₁ : 2 ≤ q₁) (hlt : q₁ < q₂) :
    localTateFactor q₁ (-1) (2 * k + 1) < localTateFactor q₂ (-1) (2 * k + 1) ∧
      localTateFactor q₂ (-1) (2 * (k + 1)) < localTateFactor q₁ (-1) (2 * (k + 1)) := by
  have hq₂ : 2 ≤ q₂ := by omega
  constructor
  · unfold localTateFactor
    have hpow₁ : (0 : ℝ) < (q₁ : ℝ) ^ (2 * k + 1) :=
      lt_of_lt_of_le (by norm_num) (two_le_real_pow hq₁ (by omega))
    have hdiv : 1 / (q₂ : ℝ) ^ (2 * k + 1) < 1 / (q₁ : ℝ) ^ (2 * k + 1) :=
      one_div_lt_one_div_of_lt hpow₁
        (pow_lt_pow_left₀ (by exact_mod_cast hlt) (by positivity) (by omega))
    refine inv_strictAnti₀ (euler_denom_bounds hq₂ (by omega) isUnramifiedSign_neg_one).2.2.1 ?_
    rw [neg_one_cast_odd k, neg_div, neg_div, sub_neg_eq_add, sub_neg_eq_add]
    linarith
  · have h1 := localTateFactor_split_strictAnti_q hq₁ (show 1 ≤ 2 * (k + 1) by omega) hlt
    unfold localTateFactor at h1 ⊢
    simpa only [neg_one_cast_even (k + 1), Int.cast_one, one_pow] using h1

/-- Alternating rank-step oscillation of `Δ_{U_m}^{\mathrm{inert}}(q)` at inert places (`2 ≤ q`). -/
theorem unitaryMotiveFactor_inert_oscillates {q k : ℕ} (hq : 2 ≤ q) :
    unitaryMotiveFactor (2 * k + 1) q (-1) < unitaryMotiveFactor (2 * k) q (-1) ∧
      unitaryMotiveFactor (2 * k + 1) q (-1) < unitaryMotiveFactor (2 * k + 2) q (-1) := by
  constructor
  · rw [unitaryMotiveFactor_succ (2 * k) hq (-1)]
    have hpow : (0 : ℝ) < (q : ℝ) ^ (2 * k + 1) :=
      lt_of_lt_of_le (by norm_num) (two_le_real_pow hq (by omega))
    have hfac_lt : localTateFactor q (-1) (2 * k + 1) < 1 := by
      unfold localTateFactor
      rw [neg_one_cast_odd k, neg_div, sub_neg_eq_add]
      exact inv_lt_one_of_one_lt₀ (by linarith [div_pos one_pos hpow])
    exact mul_lt_of_lt_one_right (unitaryMotiveFactor_pos hq isUnramifiedSign_neg_one).1 hfac_lt
  · rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, unitaryMotiveFactor_succ (2 * k + 1) hq (-1)]
    have hfac_gt : 1 < localTateFactor q (-1) (2 * k + 1 + 1) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
      have hsp := one_lt_localTateFactor_split hq (show 1 ≤ 2 * (k + 1) by omega)
      unfold localTateFactor at hsp ⊢
      simpa only [neg_one_cast_even (k + 1), Int.cast_one, one_pow] using hsp
    exact lt_mul_of_one_lt_right (unitaryMotiveFactor_pos hq isUnramifiedSign_neg_one).1 hfac_gt

/-- Inert and split motive factors separate strictly across `1` (`1 ≤ m`, `2 ≤ q`). -/
theorem unitaryMotiveFactor_inert_lt_split {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) :
    unitaryMotiveFactor m q (-1) < 1 ∧ 1 < unitaryMotiveFactor m q 1 := by
  refine ⟨?_, one_lt_unitaryMotiveFactor_split hm hq⟩
  have hpair : ∀ k : ℕ,
      localTateFactor q (-1) (2 * k + 1) * localTateFactor q (-1) (2 * k + 2) < 1 := by
    intro k
    unfold localTateFactor
    rw [neg_one_cast_odd k, show 2 * k + 2 = 2 * (k + 1) by omega, neg_one_cast_even (k + 1),
      neg_div, sub_neg_eq_add, ← mul_inv, ← show 2 * k + 2 = 2 * (k + 1) by omega]
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hp1 : (0 : ℝ) < (q : ℝ) ^ (2 * k + 1) :=
      lt_of_lt_of_le (by norm_num) (two_le_real_pow hq (by omega))
    have hp2 : (q : ℝ) ^ (2 * k + 2) = (q : ℝ) ^ (2 * k + 1) * (q : ℝ) := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
    have hle_half : 1 / (q : ℝ) ^ (2 * k + 2) ≤ (1 / 2) * (1 / (q : ℝ) ^ (2 * k + 1)) := by
      have h2le : 2 * (q : ℝ) ^ (2 * k + 1) ≤ (q : ℝ) ^ (2 * k + 2) := by nlinarith
      simpa [one_div, mul_inv, mul_comm] using one_div_le_one_div_of_le (by positivity) h2le
    have hd2_lt : 1 / (q : ℝ) ^ (2 * k + 2) < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num)
      (by nlinarith [two_le_real_pow hq (show 1 ≤ 2 * k + 1 by omega)])
    exact inv_lt_one_of_one_lt₀ (by nlinarith [div_pos one_pos hp1])
  have hall : ∀ n : ℕ, unitaryMotiveFactor (2 * n + 1) q (-1) < 1 ∧
      unitaryMotiveFactor (2 * n + 2) q (-1) < 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simpa using (unitaryMotiveFactor_inert_oscillates (q := q) (k := 0) hq).1, ?_⟩
      simp only [Nat.mul_zero, Nat.zero_add, unitaryMotiveFactor_succ 1 hq (-1),
        unitaryMotiveFactor_one hq]
      simpa using hpair 0
    | succ n ih =>
      have h_odd : unitaryMotiveFactor (2 * (n + 1) + 1) q (-1) < 1 := by
        have hosc := (unitaryMotiveFactor_inert_oscillates (q := q) (k := n + 1) hq).1
        rw [show 2 * (n + 1) = 2 * n + 2 by omega] at hosc
        exact lt_trans hosc ih.2
      refine ⟨h_odd, ?_⟩
      rw [show 2 * (n + 1) + 2 = (2 * n + 2 + 1) + 1 by omega,
        unitaryMotiveFactor_succ (2 * n + 2 + 1) hq (-1),
        unitaryMotiveFactor_succ (2 * n + 2) hq (-1), mul_assoc]
      have hp : localTateFactor q (-1) (2 * n + 2 + 1) *
          localTateFactor q (-1) (2 * n + 2 + 1 + 1) < 1 := by
        simpa [show 2 * (n + 1) + 1 = 2 * n + 2 + 1 by omega,
          show 2 * (n + 1) + 2 = 2 * n + 2 + 1 + 1 by omega] using hpair (n + 1)
      exact lt_trans (mul_lt_of_lt_one_right
        (unitaryMotiveFactor_pos hq isUnramifiedSign_neg_one).1 hp) ih.2
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
    rw [show 1 + n + (1 + n) = 2 * n + 2 by omega]
    exact (hall n).2
  · exact (hall k).1

end LocalMotiveFactor

/-! ### Section 2: Even/Odd Weight Parity Dichotomy and Quadratic Base-Change Ratios -/

section ParityAndBaseChange

/-- Local Dedekind zeta Euler factor `ζ_{F_v}(j) = (1 - q^{-j})⁻¹` of the base local field `F_v`. -/
noncomputable def localZetaFactor (q j : ℕ) : ℝ := (1 - 1 / (q : ℝ) ^ j)⁻¹

/-- Untwisted local quadratic `L`-factor `L_v(j, ω_{E_v/F_v}) = (1 - ε q^{-j})⁻¹`. -/
noncomputable def localQuadLFactor (q : ℕ) (ε : ℤ) (j : ℕ) : ℝ := (1 - (ε : ℝ) / (q : ℝ) ^ j)⁻¹

/-- Product of local Dedekind zeta factors `∏_{j ∈ [1, m], Even j} ζ_{F_v}(j)` over even weights. -/
noncomputable def evenZetaSubproduct (m q : ℕ) : ℝ :=
  ∏ j ∈ (Finset.Icc 1 m).filter Even, localZetaFactor q j

/-- Product of local quadratic `L`-factors `∏_{j ∈ [1, m], Odd j} L_v(j, ω)` over odd weights. -/
noncomputable def oddQuadLSubproduct (m q : ℕ) (ε : ℤ) : ℝ :=
  ∏ j ∈ (Finset.Icc 1 m).filter Odd, localQuadLFactor q ε j

/-- At positive even weights `j = 2k` (`1 ≤ k`, `2 ≤ q`), `ε^{2k} = 1` gives `ζ_{F_v}(2k)`. -/
theorem localTateFactor_even_eq_zeta {q k : ℕ} {ε : ℤ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (hε : IsUnramifiedSign ε) : localTateFactor q ε (2 * k) = localZetaFactor q (2 * k) := by
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (by omega : q + k ≠ 0) : ((q + k : ℕ) : ℝ) ≠ 0)
  unfold localTateFactor localZetaFactor
  rw [pow_mul, (sign_sq_and_abs_pow hε 0).2.1, one_pow]

/-- Positive even-weight local motive factors agree at inert and split places (`2 ≤ q`, `1 ≤ k`). -/
theorem localTateFactor_even_inert_eq_split {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    localTateFactor q (-1) (2 * k) = localTateFactor q 1 (2 * k) := by
  rw [localTateFactor_even_eq_zeta hq hk isUnramifiedSign_neg_one,
    localTateFactor_even_eq_zeta hq hk isUnramifiedSign_one]

/-- At odd weights `j = 2k + 1` (`2 ≤ q`), `ε^{2k+1} = ε` gives `L_v(2k + 1, ω_{E_v/F_v})`. -/
theorem localTateFactor_odd_eq_quadL {q : ℕ} {ε : ℤ} (hq : 2 ≤ q) (hε : IsUnramifiedSign ε)
    (k : ℕ) : localTateFactor q ε (2 * k + 1) = localQuadLFactor q ε (2 * k + 1) := by
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (by omega : q ≠ 0) : (q : ℝ) ≠ 0)
  unfold localTateFactor localQuadLFactor
  rw [pow_add, pow_mul, (sign_sq_and_abs_pow hε 0).2.1, one_pow, pow_one, one_mul]

/-- Dichotomy of odd-weight Tate Euler factors (`2 ≤ q`): `< 1` at inert and `> 1` at split. -/
theorem localTateFactor_odd_dichotomy {q k : ℕ} (hq : 2 ≤ q) :
    localTateFactor q (-1) (2 * k + 1) = (1 + 1 / (q : ℝ) ^ (2 * k + 1))⁻¹ ∧
      localTateFactor q (-1) (2 * k + 1) < 1 ∧ 1 < localTateFactor q 1 (2 * k + 1) := by
  have hodd : localTateFactor q (-1) (2 * k + 1) = (1 + 1 / (q : ℝ) ^ (2 * k + 1))⁻¹ := by
    rw [localTateFactor_odd_eq_quadL hq isUnramifiedSign_neg_one k]
    unfold localQuadLFactor
    rw [Int.cast_neg, Int.cast_one, neg_div, sub_neg_eq_add]
  refine ⟨hodd, ?_, one_lt_localTateFactor_split hq (by omega)⟩
  rw [hodd]
  have hp : (0 : ℝ) < (q : ℝ) ^ (2 * k + 1) :=
    lt_of_lt_of_le (by norm_num) (two_le_real_pow hq (by omega))
  exact inv_lt_one_of_one_lt₀ (by linarith [div_pos one_pos hp])

/-- Exact `Finset` parity factorization of Gross's unitary motive factor (`2 ≤ q`):
`Δ_{U_m, v} = (∏_{2k ≤ m} ζ_{F_v}(2k)) · (∏_{2k+1 ≤ m} L_v(2k+1, ω_{E_v/F_v}))`. -/
theorem unitaryMotiveFactor_parity_split {m q : ℕ} {ε : ℤ} (hq : 2 ≤ q)
    (hε : IsUnramifiedSign ε) :
    unitaryMotiveFactor m q ε = evenZetaSubproduct m q * oddQuadLSubproduct m q ε := by
  unfold unitaryMotiveFactor evenZetaSubproduct oddQuadLSubproduct
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Icc 1 m) Even]
  congr 1
  · refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hj).2
    rw [← two_mul]
    exact localTateFactor_even_eq_zeta hq (by omega) hε
  · have hfilt : (Finset.Icc 1 m).filter (fun j ↦ ¬ Even j) = (Finset.Icc 1 m).filter Odd := by
      ext j
      simp [Nat.not_even_iff_odd]
    rw [hfilt]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hj).2
    exact localTateFactor_odd_eq_quadL hq hε k

/-- Split Dedekind zeta factorization `ζ_{E_v}(j) = ζ_{F_v}(j)^2 = ζ_{F_v}(j) · L_v(j, 1)` when
`E_v ≃ F_v × F_v` splits (`ε = 1`, `2 ≤ q`, `1 ≤ j`). -/
theorem dedekind_zeta_split {q j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) :
    localZetaFactor q j ^ 2 = localZetaFactor q j * localQuadLFactor q 1 j := by
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (by omega : q + j ≠ 0) : ((q + j : ℕ) : ℝ) ≠ 0)
  unfold localZetaFactor localQuadLFactor
  simp [sq]

/-- Inert Dedekind zeta factorization `ζ_{E_v}(j) = ζ(q^2, j) = ζ_{F_v}(j) · L_v(j, -1)` when
`E_v / F_v` is unramified quadratic with residue cardinality `q_{E_v} = q^2` (`2 ≤ q`, `1 ≤ j`). -/
theorem dedekind_zeta_inert {q j : ℕ} (hq : 2 ≤ q) (hj : 1 ≤ j) :
    localZetaFactor (q ^ 2) j = localZetaFactor q j * localQuadLFactor q (-1) j := by
  unfold localZetaFactor localQuadLFactor
  rw [← mul_inv]
  congr 1
  have hpow : ((q ^ 2 : ℕ) : ℝ) ^ j = ((q : ℝ) ^ j) ^ 2 := by
    push_cast
    ring
  have hq0 : (q : ℝ) ^ j ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (two_le_real_pow hq hj))
  rw [hpow]
  field_simp [hq0]
  ring

/-- Inert-times-split product identity for Gross's unitary motive factor (`2 ≤ q`):
`Δ_{U_m}^{\mathrm{inert}}(q) · Δ_{U_m}^{\mathrm{split}}(q)` equals the squared even-weight zeta
product times the odd-weight quadratic-extension zeta product `∏_{Odd j} ζ(q^2, j)`. -/
theorem unitaryMotiveFactor_inert_mul_split {m q : ℕ} (hq : 2 ≤ q) :
    unitaryMotiveFactor m q (-1) * unitaryMotiveFactor m q 1 =
      evenZetaSubproduct m q ^ 2 *
        ∏ j ∈ (Finset.Icc 1 m).filter Odd, localZetaFactor (q ^ 2) j := by
  rw [unitaryMotiveFactor_parity_split hq isUnramifiedSign_neg_one,
    unitaryMotiveFactor_parity_split hq isUnramifiedSign_one,
    show (evenZetaSubproduct m q * oddQuadLSubproduct m q (-1)) *
        (evenZetaSubproduct m q * oddQuadLSubproduct m q 1) =
      evenZetaSubproduct m q ^ 2 *
        (oddQuadLSubproduct m q (-1) * oddQuadLSubproduct m q 1) by ring]
  congr 1
  unfold oddQuadLSubproduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
  have h1 : localQuadLFactor q 1 j = localZetaFactor q j := by
    unfold localQuadLFactor localZetaFactor
    simp
  rw [h1, mul_comm, ← dedekind_zeta_inert hq hj1]

/-- Split-to-inert motive ratio cancellation (`2 ≤ q`): all even-weight base-field zeta factors
cancel, leaving purely the ratio of odd-weight quadratic `L`-factors. -/
theorem unitaryMotiveFactor_split_div_inert {m q : ℕ} (hq : 2 ≤ q) :
    unitaryMotiveFactor m q 1 / unitaryMotiveFactor m q (-1) =
      ∏ j ∈ (Finset.Icc 1 m).filter Odd,
        ((1 + 1 / (q : ℝ) ^ j) / (1 - 1 / (q : ℝ) ^ j)) := by
  rw [unitaryMotiveFactor_parity_split hq isUnramifiedSign_one,
    unitaryMotiveFactor_parity_split hq isUnramifiedSign_neg_one]
  have hev_ne : evenZetaSubproduct m q ≠ 0 := by
    unfold evenZetaSubproduct
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).1
    simpa [localZetaFactor, localTateFactor] using
      (localTateFactor_pos hq hj1 isUnramifiedSign_one).2
  rw [mul_div_mul_left _ _ hev_ne]
  unfold oddQuadLSubproduct
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  unfold localQuadLFactor
  rw [inv_div_inv, Int.cast_one, Int.cast_neg, Int.cast_one, neg_div, sub_neg_eq_add]

/-- Quadratic base-change motive factorization at an inert place (`q_{E_v} = q^2`, `2 ≤ q`):
`Δ_{GL_m / E_v} = Δ_{U_m}^{\mathrm{split}}(q^2)` factors as `Δ_{U_m}^{\mathrm{inert}}(q)` times
the opposite-parity product `∏_{j=1}^m (1 - (-1)^{j+1} q^{-j})⁻¹`. -/
theorem baseChange_inert_motive_factor {m q : ℕ} (hq : 2 ≤ q) :
    unitaryMotiveFactor m (q ^ 2) 1 =
      unitaryMotiveFactor m q (-1) *
        ∏ j ∈ Finset.Icc 1 m, (1 - ((-1 : ℤ) : ℝ) ^ (j + 1) / (q : ℝ) ^ j)⁻¹ := by
  unfold unitaryMotiveFactor localTateFactor
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [← mul_inv]
  congr 1
  have hpow : ((q ^ 2 : ℕ) : ℝ) ^ j = ((q : ℝ) ^ j) ^ 2 := by
    push_cast
    ring
  have hq0 : (q : ℝ) ^ j ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (by norm_num) (two_le_real_pow hq (Finset.mem_Icc.mp hj).1))
  rw [hpow, Int.cast_one, one_pow, Int.cast_neg, Int.cast_one, pow_succ (-1 : ℝ) j]
  have hs : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  generalize (-1 : ℝ) ^ j = s at hs ⊢
  field_simp [hq0]
  nlinarith [hs]

end ParityAndBaseChange

/-! ### Section 3: Canonical Bruhat–Tits Hyperspecial Tamagawa Volume and Finite Group Counts -/

section TamagawaAndFiniteGroups

/-- Exact integer order `q^{∑_{i < m} i} · ∏_{j=1}^m (q^j - ε^j)` of the finite reductive residue
group `G(𝔽_q)` attached to a hyperspecial parahoric subgroup `K_{m,v}`. -/
def reductiveResidueOrder (m q : ℕ) (ε : ℤ) : ℤ :=
  (q : ℤ) ^ (∑ i ∈ Finset.range m, i) * ∏ j ∈ Finset.Icc 1 m, ((q : ℤ) ^ j - ε ^ j)

/-- Gross's canonical Tamagawa volume `vol_ω(K_{m,v}) = |G(𝔽_q)| / q^{\dim G}`, defined
independently from the reductive residue-group order divided by `q^{m^2}`. -/
noncomputable def tamagawaHyperspecialVol (m q : ℕ) (ε : ℤ) : ℝ :=
  (reductiveResidueOrder m q ε : ℝ) / (q : ℝ) ^ (m ^ 2)

/-- Norm-one finite unitary group `U_1(𝔽_{p^2}/𝔽_p)` realized on `ZMod p × ZMod p` via the
anisotropic Gaussian norm equation `a^2 + b^2 = 1` for primes `p ≡ 3 (mod 4)`. -/
def gaussianNormOneFinset (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun z ↦ z.1 ^ 2 + z.2 ^ 2 = 1)

/-- Rank-two finite unitary group `U_2(𝔽_4/𝔽_2)` realized as pairs `(A, B)` of `2 × 2` matrices
over `ZMod 2` representing `A + ω B ∈ M_2(𝔽_2[ω]/(ω^2 + ω + 1))` with unitary Gram identity. -/
def dyadicUnitaryTwoFinset :
    Finset (Matrix (Fin 2) (Fin 2) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
  Finset.univ.filter (fun P ↦
    P.1.transpose * P.1 + P.2.transpose * P.1 + P.2.transpose * P.2 = 1 ∧
      P.1.transpose * P.2 + P.2.transpose * P.1 = 0)

/-- In rank zero, `reductiveResidueOrder 0 q ε = 1`. -/
@[scoped simp] theorem reductiveResidueOrder_zero (q : ℕ) (ε : ℤ) :
    reductiveResidueOrder 0 q ε = 1 := by simp [reductiveResidueOrder]

/-- Root-system / Iwasawa dimension partition `(∑_{i < m} i) + (∑_{j=1}^m j) = m^2` and
`2 · ∑_{i < m} i = m(m - 1)` for `1 ≤ m`. -/
theorem unipotent_and_degree_dim_identities (m : ℕ) :
    (∑ i ∈ Finset.range m, i) + (∑ j ∈ Finset.Icc 1 m, j) = m ^ 2 ∧
      (1 ≤ m → 2 * (∑ i ∈ Finset.range m, i) = m * (m - 1)) := by
  constructor
  · induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨hsplit, hnot⟩ := icc_one_succ m
      rw [Finset.sum_range_succ, hsplit, Finset.sum_insert hnot]
      linarith [ih, sq (m + 1), sq m]
  · intro hm
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm
    rw [show m = k + 1 by omega]
    clear hm hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel] at ih ⊢
      linarith

/-- Strict positivity of `reductiveResidueOrder m q ε` for `2 ≤ q` and `ε ∈ {1, -1}`. -/
theorem reductiveResidueOrder_pos {m q : ℕ} {ε : ℤ} (hq : 2 ≤ q) (hε : IsUnramifiedSign ε) :
    0 < reductiveResidueOrder m q ε := by
  unfold reductiveResidueOrder
  refine mul_pos (pow_pos (by omega) _) (Finset.prod_pos fun j hj ↦ ?_)
  have hpow : (2 : ℤ) ≤ (q : ℤ) ^ j :=
    le_trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℤ) ≤ 2) (Finset.mem_Icc.mp hj).1)
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) j)
  have hε_le : ε ^ j ≤ 1 := by
    rcases hε with rfl | rfl
    · simp
    · rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul, pow_mul]
        norm_num
      · rw [pow_add, pow_mul]
        norm_num
  omega

/-- Product formula `vol_ω(K_{m,v}) = ∏_{j=1}^m (1 - ε^j q^{-j})` for `2 ≤ q`. -/
theorem tamagawaHyperspecialVol_eq_prod {m q : ℕ} (hq : 2 ≤ q) (ε : ℤ) :
    tamagawaHyperspecialVol m q ε = ∏ j ∈ Finset.Icc 1 m, (1 - (ε : ℝ) ^ j / (q : ℝ) ^ j) := by
  unfold tamagawaHyperspecialVol reductiveResidueOrder
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← (unipotent_and_degree_dim_identities m).1, pow_add]
  push_cast
  rw [mul_div_mul_left _ _ (pow_ne_zero _ hq0), ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_div_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [sub_div, div_self (pow_ne_zero j hq0)]

/-- Exact Gross–Harris local reciprocity theorem:
`unitaryMotiveFactor m q ε * tamagawaHyperspecialVol m q ε = 1` and
`unitaryMotiveFactor m q ε = (tamagawaHyperspecialVol m q ε)⁻¹` for `2 ≤ q`. -/
theorem unitaryMotiveFactor_mul_tamagawaVol {m q : ℕ} {ε : ℤ} (hq : 2 ≤ q)
    (hε : IsUnramifiedSign ε) :
    unitaryMotiveFactor m q ε * tamagawaHyperspecialVol m q ε = 1 ∧
      unitaryMotiveFactor m q ε = (tamagawaHyperspecialVol m q ε)⁻¹ := by
  have hmul : unitaryMotiveFactor m q ε * tamagawaHyperspecialVol m q ε = 1 := by
    rw [tamagawaHyperspecialVol_eq_prod hq ε]
    unfold unitaryMotiveFactor localTateFactor
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j hj ↦
      inv_mul_cancel₀ (euler_denom_bounds hq (Finset.mem_Icc.mp hj).1 hε).2.2.2
  exact ⟨hmul, eq_inv_of_mul_eq_one_left hmul⟩

/-- Sharp upper bound `vol_ω(K_{m,v}) ≤ 1 + 1 / q` for `1 ≤ m`, `2 ≤ q`, and `ε ∈ {1, -1}`. -/
theorem tamagawaHyperspecialVol_le_one_add_inv {m q : ℕ} {ε : ℤ} (hm : 1 ≤ m) (hq : 2 ≤ q)
    (hε : IsUnramifiedSign ε) : tamagawaHyperspecialVol m q ε ≤ 1 + 1 / (q : ℝ) := by
  rcases hε with rfl | rfl
  · have hgt : 1 < unitaryMotiveFactor m q 1 := one_lt_unitaryMotiveFactor_split hm hq
    have hmul := (unitaryMotiveFactor_mul_tamagawaVol (m := m) hq isUnramifiedSign_one).1
    have hr : (0 : ℝ) < (reductiveResidueOrder m q 1 : ℝ) := by
      exact_mod_cast reductiveResidueOrder_pos hq isUnramifiedSign_one
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hv1 : 0 < tamagawaHyperspecialVol m q 1 := div_pos hr (by positivity)
    have hq_inv : (0 : ℝ) ≤ 1 / (q : ℝ) := by positivity
    nlinarith
  · rw [tamagawaHyperspecialVol_eq_prod hq (-1)]
    let f : ℕ → ℝ := fun j ↦ 1 - ((-1 : ℤ) : ℝ) ^ j / (q : ℝ) ^ j
    have hf_pos : ∀ j : ℕ, 1 ≤ j → 0 < f j :=
      fun j hj ↦ (euler_denom_bounds hq hj isUnramifiedSign_neg_one).2.2.1
    have hf_ev : ∀ k : ℕ, f (2 * (k + 1)) < 1 := by
      intro k
      dsimp [f]
      rw [neg_one_cast_even (k + 1)]
      norm_num
      exact lt_of_lt_of_le (by norm_num) (two_le_real_pow hq (by omega))
    have hpair : ∀ k : ℕ, f (2 * k + 2) * f (2 * k + 3) < 1 := by
      intro k
      dsimp [f]
      have hev_k : ((-1 : ℤ) : ℝ) ^ (2 * k + 2) = 1 := by
        rw [show 2 * k + 2 = 2 * (k + 1) by omega]
        exact neg_one_cast_even (k + 1)
      have hodd_k : ((-1 : ℤ) : ℝ) ^ (2 * k + 3) = -1 := by
        rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega]
        exact neg_one_cast_odd (k + 1)
      rw [hev_k, hodd_k, neg_div, sub_neg_eq_add]
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hplt : (q : ℝ) ^ (2 * k + 2) < (q : ℝ) ^ (2 * k + 3) :=
        pow_lt_pow_right₀ (by linarith) (by omega)
      have hp2 : (0 : ℝ) < (q : ℝ) ^ (2 * k + 2) :=
        lt_of_lt_of_le (by norm_num) (two_le_real_pow hq (by omega))
      nlinarith [one_div_lt_one_div_of_lt hp2 hplt,
        mul_pos (div_pos one_pos hp2) (div_pos one_pos (lt_trans hp2 hplt))]
    have hall : ∀ n : ℕ, (∏ j ∈ Finset.Icc 1 (2 * n + 1), f j) ≤ 1 + 1 / (q : ℝ) ∧
        (∏ j ∈ Finset.Icc 1 (2 * n + 2), f j) ≤ 1 + 1 / (q : ℝ) := by
      intro n
      induction n with
      | zero =>
        have h1 : (∏ j ∈ Finset.Icc 1 1, f j) = 1 + 1 / (q : ℝ) := by
          simp only [Finset.Icc_self, Finset.prod_singleton, f, pow_one, Int.cast_neg,
            Int.cast_one, neg_div, sub_neg_eq_add]
        obtain ⟨hs1, hn1⟩ := icc_one_succ 1
        refine ⟨le_of_eq h1, ?_⟩
        rw [hs1, Finset.prod_insert hn1, h1, mul_comm]
        exact le_of_lt (mul_lt_of_lt_one_right (by positivity) (hf_ev 0))
      | succ n ih =>
        obtain ⟨hs2, hn2⟩ := icc_one_succ (2 * n + 1)
        obtain ⟨hs3, hn3⟩ := icc_one_succ (2 * n + 2)
        have h_odd : (∏ j ∈ Finset.Icc 1 (2 * (n + 1) + 1), f j) ≤ 1 + 1 / (q : ℝ) := by
          rw [show 2 * (n + 1) + 1 = 2 * n + 3 by omega, hs3, Finset.prod_insert hn3, hs2,
            Finset.prod_insert hn2, show f (2 * n + 3) * (f (2 * n + 2) *
              ∏ j ∈ Finset.Icc 1 (2 * n + 1), f j) =
              (∏ j ∈ Finset.Icc 1 (2 * n + 1), f j) * (f (2 * n + 2) * f (2 * n + 3)) by ring]
          exact le_trans (le_of_lt (mul_lt_of_lt_one_right
            (Finset.prod_pos fun j hj ↦ hf_pos j (Finset.mem_Icc.mp hj).1) (hpair n))) ih.1
        obtain ⟨hs4, hn4⟩ := icc_one_succ (2 * (n + 1) + 1)
        refine ⟨h_odd, ?_⟩
        rw [show 2 * (n + 1) + 2 = (2 * (n + 1) + 1) + 1 by omega, hs4,
          Finset.prod_insert hn4, mul_comm]
        have hfev : f ((2 * (n + 1) + 1) + 1) < 1 := by
          simpa [show 2 * (n + 2) = (2 * (n + 1) + 1) + 1 by omega] using hf_ev (n + 1)
        exact le_trans (le_of_lt (mul_lt_of_lt_one_right
          (Finset.prod_pos fun j hj ↦ hf_pos j (Finset.mem_Icc.mp hj).1) hfev)) h_odd
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
      rw [show 1 + n + (1 + n) = 2 * n + 2 by omega]
      exact (hall n).2
    · exact (hall k).1

/-- Two-sided enclosure `vol_ω(K_{m,v}) ∈ (0, 2)` and lower bound `q / (q + 1) ≤ Δ_{U_m,v}`. -/
theorem tamagawaVol_enclosure_and_motive_lower {m q : ℕ} {ε : ℤ} (hq : 2 ≤ q)
    (hε : IsUnramifiedSign ε) : 0 < tamagawaHyperspecialVol m q ε ∧
      tamagawaHyperspecialVol m q ε < 2 ∧
      (1 ≤ m → (q : ℝ) / ((q : ℝ) + 1) ≤ unitaryMotiveFactor m q ε) := by
  have hr : (0 : ℝ) < (reductiveResidueOrder m q ε : ℝ) := by
    exact_mod_cast reductiveResidueOrder_pos hq hε
  have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hv_pos : 0 < tamagawaHyperspecialVol m q ε := div_pos hr (by positivity)
  refine ⟨hv_pos, ?_, fun hm ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [tamagawaHyperspecialVol_eq_prod hq ε]
      norm_num
    · linarith [tamagawaHyperspecialVol_le_one_add_inv hm hq hε,
        one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hq2]
  · rw [(unitaryMotiveFactor_mul_tamagawaVol hq hε).2]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    rw [← (by field_simp : (1 + 1 / (q : ℝ))⁻¹ = (q : ℝ) / ((q : ℝ) + 1))]
    exact inv_anti₀ hv_pos (tamagawaHyperspecialVol_le_one_add_inv hm hq hε)

/-- General-rank split Bruhat–Tits group-order verification: `Nat.card (GL (Fin m) (ZMod p))`
equals `reductiveResidueOrder m p 1` and yields `tamagawaHyperspecialVol m p 1` after dividing
by `p^{m^2}`. -/
theorem card_GL_zmod_eq_residueOrder (m p : ℕ) [Fact p.Prime] :
    (Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) : ℤ) =
        reductiveResidueOrder m p 1 ∧
      (Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) : ℝ) / (p : ℝ) ^ (m ^ 2) =
        tamagawaHyperspecialVol m p 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hcard : (Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) : ℤ) =
      reductiveResidueOrder m p 1 := by
    rw [Matrix.card_GL_field, ZMod.card p, ← Finset.prod_range (fun i ↦ p ^ m - p ^ i)]
    induction m with
    | zero => simp [reductiveResidueOrder]
    | succ n ih =>
      rw [Finset.prod_range_succ']
      have hpull : (∏ i ∈ Finset.range n, (p ^ (n + 1) - p ^ (i + 1))) =
          p ^ n * ∏ i ∈ Finset.range n, (p ^ n - p ^ i) := by
        have hcongr : (∏ i ∈ Finset.range n, (p ^ (n + 1) - p ^ (i + 1))) =
            ∏ i ∈ Finset.range n, (p * (p ^ n - p ^ i)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [pow_succ', pow_succ', Nat.mul_sub_left_distrib]
        rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      rw [hpull, pow_zero]
      have h1le : 1 ≤ p ^ (n + 1) := Nat.one_le_pow (n + 1) p (by omega)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, ih, Nat.cast_sub h1le, Nat.cast_pow,
        Nat.cast_one]
      unfold reductiveResidueOrder
      obtain ⟨hsplit, hnot⟩ := icc_one_succ n
      rw [Finset.sum_range_succ, pow_add, hsplit, Finset.prod_insert hnot]
      simp only [one_pow]
      ring
  refine ⟨hcard, ?_⟩
  unfold tamagawaHyperspecialVol
  have hreal : (Nat.card (Matrix.GeneralLinearGroup (Fin m) (ZMod p)) : ℝ) =
      (reductiveResidueOrder m p 1 : ℝ) := by exact_mod_cast hcard
  rw [hreal]

/-- Rank-one split unit-group cardinality `|(ZMod p)ˣ| = p - 1 = reductiveResidueOrder 1 p 1`. -/
theorem card_units_zmod_eq_residueOrder (p : ℕ) [Fact p.Prime] :
    (Fintype.card (ZMod p)ˣ : ℤ) = reductiveResidueOrder 1 p 1 := by
  rw [Fintype.card_units, ZMod.card p, Nat.cast_sub (Fact.out : p.Prime).one_le]
  simp [reductiveResidueOrder]

/-- Multiplicative and Frobenius-conjugation closure of `gaussianNormOneFinset p`. -/
theorem gaussianNormOneFinset_closure (p : ℕ) [Fact p.Prime] {z w : ZMod p × ZMod p}
    (hz : z ∈ gaussianNormOneFinset p) (hw : w ∈ gaussianNormOneFinset p) :
    (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1) ∈ gaussianNormOneFinset p ∧
      (z.1, -z.2) ∈ gaussianNormOneFinset p := by
  have hzn : z.1 ^ 2 + z.2 ^ 2 = 1 := (Finset.mem_filter.mp hz).2
  have hwn : w.1 ^ 2 + w.2 ^ 2 = 1 := (Finset.mem_filter.mp hw).2
  refine ⟨?_, by simp [gaussianNormOneFinset, hzn]⟩
  simp only [gaussianNormOneFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  linear_combination w.1 ^ 2 * hzn + w.2 ^ 2 * hzn + hwn

/-- Concrete inert rank-one unitary torus counts at `p = 3` (`4`) and `p = 7` (`8`). -/
theorem card_gaussianNormOne_three_and_seven :
    ((gaussianNormOneFinset 3).card : ℤ) = 4 ∧
      ((gaussianNormOneFinset 3).card : ℤ) = reductiveResidueOrder 1 3 (-1) ∧
      ((gaussianNormOneFinset 7).card : ℤ) = 8 ∧
      ((gaussianNormOneFinset 7).card : ℤ) = reductiveResidueOrder 1 7 (-1) := by
  have hc3 : (gaussianNormOneFinset 3).card = 4 := by decide
  have hc7 : (gaussianNormOneFinset 7).card = 8 := by decide
  simp only [hc3, hc7, reductiveResidueOrder]
  norm_num

/-- Scalar unitary matrices `I₂` and `ω I₂` (`(1, 0)` and `(0, 1)`) in `dyadicUnitaryTwoFinset`. -/
theorem dyadicUnitaryTwoFinset_closure :
    (1, 0) ∈ dyadicUnitaryTwoFinset ∧ (0, 1) ∈ dyadicUnitaryTwoFinset := by
  simp [dyadicUnitaryTwoFinset]

/-- Concrete inert rank-two finite unitary group count `|U_2(𝔽_4/𝔽_2)| = 18` matching
`reductiveResidueOrder 2 2 (-1)` and reciprocal motive factor `8 / 9`. -/
theorem card_dyadicUnitaryTwo_eq_residueOrder :
    (Finset.card dyadicUnitaryTwoFinset : ℤ) = 18 ∧
      (Finset.card dyadicUnitaryTwoFinset : ℤ) = reductiveResidueOrder 2 2 (-1) ∧
      ((Finset.card dyadicUnitaryTwoFinset : ℝ) / (2 : ℝ) ^ 4)⁻¹ =
        unitaryMotiveFactor 2 2 (-1) := by
  have hc : Finset.card dyadicUnitaryTwoFinset = 18 := by decide
  have hr : reductiveResidueOrder 2 2 (-1) = 18 := by
    unfold reductiveResidueOrder
    rw [show Finset.Icc 1 2 = {1, 2} by decide]
    norm_num
  have hm : unitaryMotiveFactor 2 2 (-1) = 8 / 9 := by
    rw [unitaryMotiveFactor_succ 1 (by decide : 2 ≤ 2) (-1),
      unitaryMotiveFactor_one (by decide : 2 ≤ 2)]
    norm_num [localTateFactor]
  refine ⟨by exact_mod_cast hc, hr ▸ by exact_mod_cast hc, ?_⟩
  rw [hc, hm]
  norm_num

end TamagawaAndFiniteGroups

/-! ### Section 4: Global Euler-Product Convergence Outside `S` and Gross's `j = 1` Dichotomy -/

section GlobalEulerProducts

/-- Semisimple higher-Tate-twist local motive core `Δ_{U_m, v}^{≥ 2} = ∏_{j=2}^m L_v(j, ω_v^j)`. -/
noncomputable def higherTwistMotiveCore (m q : ℕ) (ε : ℤ) : ℝ :=
  ∏ j ∈ Finset.Icc 2 m, localTateFactor q ε j

/-- Global shifted partial Tate `L`-value `L^S(σ + j, ω^j)` outside a finite set of primes `S`. -/
noncomputable def globalShiftedPartialTateL (S : Finset ℕ) (ε : ℕ → ℤ) (j : ℕ) (σ : ℝ) : ℝ :=
  ∏' p : {p : Nat.Primes // (p : ℕ) ∉ S}, shiftedLocalTateFactor p.1 (ε p.1) j σ

/-- Global shifted Gross unitary motive Euler product `∏'_{p ∉ S} Δ_{U_m, p}(σ)`. -/
noncomputable def globalShiftedMotiveProduct (m : ℕ) (S : Finset ℕ) (ε : ℕ → ℤ) (σ : ℝ) : ℝ :=
  ∏' p : {p : Nat.Primes // (p : ℕ) ∉ S}, shiftedUnitaryMotiveFactor m p.1 (ε p.1) σ

/-- Unshifted (`σ = 0`) global partial Tate `L`-value `L^S(j, ω^j)` outside `S` for `2 ≤ j`. -/
noncomputable def globalPartialTateL (S : Finset ℕ) (ε : ℕ → ℤ) (j : ℕ) : ℝ :=
  ∏' p : {p : Nat.Primes // (p : ℕ) ∉ S}, localTateFactor p.1 (ε p.1) j

/-- Unshifted (`σ = 0`) global higher-twist unitary motive Euler product outside `S`. -/
noncomputable def globalHigherTwistCore (m : ℕ) (S : Finset ℕ) (ε : ℕ → ℤ) : ℝ :=
  ∏' p : {p : Nat.Primes // (p : ℕ) ∉ S}, higherTwistMotiveCore m p.1 (ε p.1)

/-- In rank one, the higher-twist motive core `∏_{j=2}^1` is the empty product `1`. -/
@[scoped simp] theorem higherTwistMotiveCore_one (q : ℕ) (ε : ℤ) :
    higherTwistMotiveCore 1 q ε = 1 := by simp [higherTwistMotiveCore]

/-- Exact splitting `Δ_{U_m, v} = L_v(1, ω_v) · Δ_{U_m, v}^{≥ 2}` for `1 ≤ m` and `2 ≤ q`. -/
theorem unitaryMotiveFactor_eq_j1_mul_core {m q : ℕ} (hm : 1 ≤ m) (hq : 2 ≤ q) (ε : ℤ) :
    unitaryMotiveFactor m q ε = localTateFactor q ε 1 * higherTwistMotiveCore m q ε := by
  apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr (by omega : q ≠ 0) : (q : ℝ) ≠ 0)
  unfold unitaryMotiveFactor higherTwistMotiveCore
  have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.prod_insert (by simp)]

private theorem shiftedLocalTateFactor_pos_of_nonneg {q j : ℕ} {ε : ℤ} {σ : ℝ}
    (hq : 2 ≤ q) (hj : 1 ≤ j) (hε : IsUnramifiedSign ε) (hσ : 0 ≤ σ) :
    0 < shiftedLocalTateFactor q ε j σ := by
  unfold shiftedLocalTateFactor
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hexp : (1 : ℝ) ≤ σ + (j : ℝ) := by
    have hj_real : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hpow : (2 : ℝ) ≤ (q : ℝ) ^ (σ + (j : ℝ)) := le_trans
    (by simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp)
    (Real.rpow_le_rpow (by norm_num) hq_real (by linarith))
  have habs : |(ε : ℝ) ^ j / (q : ℝ) ^ (σ + (j : ℝ))| ≤ 1 / 2 := by
    rw [abs_div, (sign_sq_and_abs_pow hε j).2.2, abs_of_pos (by linarith)]
    exact one_div_le_one_div_of_le (by norm_num) hpow
  exact inv_pos.mpr (by linarith [(abs_le.mp habs).2])

private theorem summable_log_shiftedLocalTateFactor (S : Finset ℕ) (ε : ℕ → ℤ)
    (hε : ∀ p : Nat.Primes, (p : ℕ) ∉ S → IsUnramifiedSign (ε p))
    (j : ℕ) (σ : ℝ) (hexp : 1 < σ + (j : ℝ)) :
    Summable (fun p : {p : Nat.Primes // (p : ℕ) ∉ S} ↦
      Real.log (shiftedLocalTateFactor p.1 (ε p.1) j σ)) := by
  have hbase : Summable (fun p : {p : Nat.Primes // (p : ℕ) ∉ S} ↦
      -((ε p.1 : ℝ) ^ j / (p.1 : ℝ) ^ (σ + (j : ℝ)))) := by
    refine Summable.of_norm_bounded
      ((Nat.Primes.summable_rpow.mpr (by linarith : -(σ + (j : ℝ)) < -1)).subtype _) fun p ↦ ?_
    dsimp only [Function.comp_apply]
    have hp_pos : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_eq_abs, abs_neg, abs_div, (sign_sq_and_abs_pow (hε p.1 p.2) j).2.2,
      abs_of_nonneg (Real.rpow_nonneg hp_pos _), one_div]
    exact le_of_eq (Real.rpow_neg hp_pos (σ + (j : ℝ))).symm
  refine (Real.summable_log_one_add_of_summable hbase).neg.congr fun p ↦ ?_
  unfold shiftedLocalTateFactor
  rw [Real.log_inv, sub_eq_add_neg]

private theorem tsum_finset_sum_comm {ι : Type*} (I : Finset ℕ) (g : ℕ → ι → ℝ)
    (hg : ∀ j ∈ I, Summable (g j)) :
    (∑' i : ι, ∑ j ∈ I, g j i) = ∑ j ∈ I, ∑' i : ι, g j i := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hgs : ∀ j ∈ s, Summable (g j) := fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    simp_rw [Finset.sum_insert ha]
    rw [(hg a (Finset.mem_insert_self a s)).tsum_add (summable_sum fun j hj ↦ hgs j hj), ih hgs]

private theorem hasProd_finset_prod_of_summable_log {ι : Type*} (I : Finset ℕ) (F : ι → ℕ → ℝ)
    (hpos : ∀ j ∈ I, ∀ i : ι, 0 < F i j)
    (hlog : ∀ j ∈ I, Summable (fun i : ι ↦ Real.log (F i j))) :
    HasProd (fun i : ι ↦ ∏ j ∈ I, F i j) (∏ j ∈ I, ∏' i : ι, F i j) ∧
      (∀ j ∈ I, Multipliable fun i : ι ↦ F i j) ∧
      0 < (∏' i : ι, ∏ j ∈ I, F i j) ∧
      (∏' i : ι, ∏ j ∈ I, F i j) = ∏ j ∈ I, ∏' i : ι, F i j := by
  have hpos_m : ∀ i : ι, 0 < ∏ j ∈ I, F i j := fun i ↦ Finset.prod_pos fun j hj ↦ hpos j hj i
  have hlog_eq : ∀ i : ι, Real.log (∏ j ∈ I, F i j) = ∑ j ∈ I, Real.log (F i j) :=
    fun i ↦ Real.log_prod fun j hj ↦ ne_of_gt (hpos j hj i)
  have hlog_m : Summable (fun i : ι ↦ Real.log (∏ j ∈ I, F i j)) :=
    (summable_sum hlog).congr fun i ↦ (hlog_eq i).symm
  have heq : (∏' i : ι, ∏ j ∈ I, F i j) = ∏ j ∈ I, ∏' i : ι, F i j := by
    rw [← Real.rexp_tsum_eq_tprod hpos_m hlog_m, tsum_congr hlog_eq,
      tsum_finset_sum_comm I _ hlog, Real.exp_sum]
    exact Finset.prod_congr rfl fun j hj ↦ Real.rexp_tsum_eq_tprod (hpos j hj) (hlog j hj)
  refine ⟨heq ▸ (Real.multipliable_of_summable_log hpos_m hlog_m).hasProd,
    fun j hj ↦ Real.multipliable_of_summable_log (hpos j hj) (hlog j hj), ?_, heq⟩
  rw [← Real.rexp_tsum_eq_tprod hpos_m hlog_m]
  exact Real.exp_pos _

private theorem summable_indicator_finset_preimage {α : Type*} (S : Finset ℕ)
    (v : α → ℕ) (hv : Function.Injective v) (f : α → ℝ) :
    Summable (Set.indicator {a : α | v a ∈ S} f) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hz : Set.indicator {a : α | v a ∈ (∅ : Finset ℕ)} f = 0 := by
      ext a
      simp
    exact hz ▸ summable_zero
  | insert k s hk ih =>
    by_cases hex : ∃ a₀ : α, v a₀ = k
    · obtain ⟨a₀, rfl⟩ := hex
      refine ((hasSum_ite_eq a₀ (f a₀)).summable.add ih).congr fun a ↦ ?_
      by_cases ha : a = a₀
      · subst ha
        simp [hk]
      · have hva : v a ≠ v a₀ := fun h ↦ ha (hv h)
        by_cases has : v a ∈ s
        · simp [ha, hva, has]
        · simp [ha, hva, has]
    · refine ih.congr fun a ↦ ?_
      have hne : v a ≠ k := fun h ↦ hex ⟨a, h⟩
      by_cases has : v a ∈ s
      · simp [hne, has]
      · simp [hne, has]

private theorem summable_log_higherTwistCore (m : ℕ) (S : Finset ℕ) (ε : ℕ → ℤ)
    (hε : ∀ p : Nat.Primes, (p : ℕ) ∉ S → IsUnramifiedSign (ε p)) :
    Summable (fun p : {p : Nat.Primes // (p : ℕ) ∉ S} ↦
      Real.log (higherTwistMotiveCore m p.1 (ε p.1))) := by
  have hlog_j : ∀ j ∈ Finset.Icc 2 m, Summable (fun p : {p : Nat.Primes // (p : ℕ) ∉ S} ↦
      Real.log (localTateFactor p.1 (ε p.1) j)) := by
    intro j hj
    have hj1 : 1 ≤ j := le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hj).1
    have hj_r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    exact (summable_log_shiftedLocalTateFactor S ε hε j 0 (by linarith)).congr fun p ↦
      congrArg Real.log (shiftedLocalTateFactor_at_zero p.1.prop.two_le hj1 (ε p.1))
  refine (summable_sum hlog_j).congr fun p ↦ ?_
  unfold higherTwistMotiveCore
  exact (Real.log_prod fun j hj ↦ (localTateFactor_pos p.1.prop.two_le
    (le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hj).1) (hε p.1 p.2)).2).symm

/-- Absolute log-Euler summability, `HasProd` convergence, and strict positivity of each shifted
global Tate `L`-factor `L^S(σ + j, ω^j)` for `0 < σ` and `1 ≤ j`. -/
theorem globalShiftedPartialTateL_converges (S : Finset ℕ) (ε : ℕ → ℤ)
    (hε : ∀ p : Nat.Primes, (p : ℕ) ∉ S → IsUnramifiedSign (ε p))
    {j : ℕ} {σ : ℝ} (hj : 1 ≤ j) (hσ : 0 < σ) :
    Summable (fun p : {p : Nat.Primes // (p : ℕ) ∉ S} ↦
        |Real.log (shiftedLocalTateFactor p.1 (ε p.1) j σ)|) ∧
      HasProd (fun p : {p : Nat.Primes // (p : ℕ) ∉ S} ↦
        shiftedLocalTateFactor p.1 (ε p.1) j σ) (globalShiftedPartialTateL S ε j σ) ∧
      0 < globalShiftedPartialTateL S ε j σ := by
  have hj_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hsum := summable_log_shiftedLocalTateFactor S ε hε j σ (by linarith)
  have hpos : ∀ p : {p : Nat.Primes // (p : ℕ) ∉ S},
      0 < shiftedLocalTateFactor p.1 (ε p.1) j σ :=
    fun p ↦ shiftedLocalTateFactor_pos_of_nonneg p.1.prop.two_le hj (hε p.1 p.2) (le_of_lt hσ)
  refine ⟨hsum.abs, (Real.multipliable_of_summable_log hpos hsum).hasProd, ?_⟩
  unfold globalShiftedPartialTateL
  rw [← Real.rexp_tsum_eq_tprod hpos hsum]
  exact Real.exp_pos _

/-- Global shifted Gross motive product theorem (`σ > 0`): the infinite Euler product of
`Δ_{U_m, p}(σ)` outside `S` converges via `HasProd` to `∏_{j=1}^m L^S(σ + j, ω^j) > 0`. -/
theorem globalShiftedMotiveProduct_eq_prod (m : ℕ) (S : Finset ℕ) (ε : ℕ → ℤ)
    (hε : ∀ p : Nat.Primes, (p : ℕ) ∉ S → IsUnramifiedSign (ε p)) {σ : ℝ} (hσ : 0 < σ) :
    HasProd (fun p : {p : Nat.Primes // (p : ℕ) ∉ S} ↦
        shiftedUnitaryMotiveFactor m p.1 (ε p.1) σ)
        (∏ j ∈ Finset.Icc 1 m, globalShiftedPartialTateL S ε j σ) ∧
      0 < globalShiftedMotiveProduct m S ε σ ∧
      globalShiftedMotiveProduct m S ε σ =
        ∏ j ∈ Finset.Icc 1 m, globalShiftedPartialTateL S ε j σ := by
  have h := hasProd_finset_prod_of_summable_log (ι := {p : Nat.Primes // (p : ℕ) ∉ S})
    (Finset.Icc 1 m) (fun p j ↦ shiftedLocalTateFactor p.1 (ε p.1) j σ)
    (fun j hj p ↦ shiftedLocalTateFactor_pos_of_nonneg p.1.prop.two_le
      (Finset.mem_Icc.mp hj).1 (hε p.1 p.2) (le_of_lt hσ))
    (fun j hj ↦ summable_log_shiftedLocalTateFactor S ε hε j σ (by
      have hj_r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      linarith))
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Unconditional central (`σ = 0`) convergence (`Summable` log-series and `HasProd`) of every
higher-twist global Tate `L`-factor `L^S(j, ω^j)` for `2 ≤ j` over all primes outside `S`. -/
theorem globalPartialTateL_converges_of_two_le (S : Finset ℕ) (ε : ℕ → ℤ)
    (hε : ∀ p : Nat.Primes, (p : ℕ) ∉ S → IsUnramifiedSign (ε p)) {j : ℕ} (hj : 2 ≤ j) :
    Summable (fun p : {p : Nat.Primes // (p : ℕ) ∉ S} ↦
        |Real.log (localTateFactor p.1 (ε p.1) j)|) ∧
      HasProd (fun p : {p : Nat.Primes // (p : ℕ) ∉ S} ↦
        localTateFactor p.1 (ε p.1) j) (globalPartialTateL S ε j) ∧
      0 < globalPartialTateL S ε j := by
  have hj_r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hsum : Summable (fun p : {p : Nat.Primes // (p : ℕ) ∉ S} ↦
      Real.log (localTateFactor p.1 (ε p.1) j)) :=
    (summable_log_shiftedLocalTateFactor S ε hε j 0 (by linarith)).congr fun p ↦
      congrArg Real.log (shiftedLocalTateFactor_at_zero p.1.prop.two_le (by omega) (ε p.1))
  have hpos : ∀ p : {p : Nat.Primes // (p : ℕ) ∉ S}, 0 < localTateFactor p.1 (ε p.1) j :=
    fun p ↦ (localTateFactor_pos p.1.prop.two_le (by omega) (hε p.1 p.2)).1
  refine ⟨hsum.abs, (Real.multipliable_of_summable_log hpos hsum).hasProd, ?_⟩
  unfold globalPartialTateL
  rw [← Real.rexp_tsum_eq_tprod hpos hsum]
  exact Real.exp_pos _

/-- Unconditional central (`σ = 0`) `HasProd` convergence and finite-product commutation of the
semisimple higher-twist global motive core `∏'_{p ∉ S} Δ_{U_m, p}^{≥ 2} = ∏_{j=2}^m L^S(j, ω^j)`. -/
theorem globalHigherTwistCore_eq_prod (m : ℕ) (S : Finset ℕ) (ε : ℕ → ℤ)
    (hε : ∀ p : Nat.Primes, (p : ℕ) ∉ S → IsUnramifiedSign (ε p)) :
    HasProd (fun p : {p : Nat.Primes // (p : ℕ) ∉ S} ↦ higherTwistMotiveCore m p.1 (ε p.1))
        (∏ j ∈ Finset.Icc 2 m, globalPartialTateL S ε j) ∧
      0 < globalHigherTwistCore m S ε ∧
      globalHigherTwistCore m S ε = ∏ j ∈ Finset.Icc 2 m, globalPartialTateL S ε j := by
  have h := hasProd_finset_prod_of_summable_log (ι := {p : Nat.Primes // (p : ℕ) ∉ S})
    (Finset.Icc 2 m) (fun p j ↦ localTateFactor p.1 (ε p.1) j)
    (fun j hj p ↦ (localTateFactor_pos p.1.prop.two_le
      (le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hj).1) (hε p.1 p.2)).1)
    (fun j hj ↦ by
      have hj1 : 1 ≤ j := le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hj).1
      have hj_r : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
      exact (summable_log_shiftedLocalTateFactor S ε hε j 0 (by linarith)).congr fun p ↦
        congrArg Real.log (shiftedLocalTateFactor_at_zero p.1.prop.two_le hj1 (ε p.1)))
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-- Ordered prime-filtration convergence of the full central (`σ = 0`) Gross unitary motive
product `∏_{p ∈ primesBelow N \ S} Δ_{U_m, p}` whenever the `j = 1` quadratic partial Euler
product converges conditionally to `L₁ > 0`. -/
theorem tendsto_primesBelow_motiveFactor {m : ℕ} (hm : 1 ≤ m) (S : Finset ℕ)
    (ε : ℕ → ℤ) (hε : ∀ p : Nat.Primes, (p : ℕ) ∉ S → IsUnramifiedSign (ε p))
    {L₁ : ℝ} (hL₁_pos : 0 < L₁)
    (hL₁ : Filter.Tendsto (fun N : ℕ ↦ ∏ p ∈ Nat.primesBelow N \ S, localTateFactor p (ε p) 1)
      Filter.atTop (nhds L₁)) :
    Filter.Tendsto (fun N : ℕ ↦ ∏ p ∈ Nat.primesBelow N \ S, unitaryMotiveFactor m p (ε p))
        Filter.atTop (nhds (L₁ * ∏ j ∈ Finset.Icc 2 m, globalPartialTateL S ε j)) ∧
      0 < L₁ * ∏ j ∈ Finset.Icc 2 m, globalPartialTateL S ε j := by
  have hcore := globalHigherTwistCore_eq_prod m S ε hε
  refine ⟨?_, mul_pos hL₁_pos (hcore.2.2 ▸ hcore.2.1)⟩
  have hcore_tendsto : Filter.Tendsto
      (fun N : ℕ ↦ ∏ p ∈ Nat.primesBelow N \ S, higherTwistMotiveCore m p (ε p))
      Filter.atTop (nhds (globalHigherTwistCore m S ε)) := by
    have hlog_c := summable_log_higherTwistCore m S ε hε
    let e : {p : Nat.Primes // (p : ℕ) ∉ S} ≃ {n : ℕ // n.Prime ∧ n ∉ S} :=
      { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩, invFun := fun n ↦ ⟨⟨n.1, n.2.1⟩, n.2.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let g : ℕ → ℝ := Set.indicator {n : ℕ | n.Prime ∧ n ∉ S}
      (fun n ↦ Real.log (higherTwistMotiveCore m n (ε n)))
    have hg_sum : Summable g := summable_subtype_iff_indicator.mp ((Equiv.summable_iff e).mp hlog_c)
    have ht_exp := hg_sum.hasSum.tendsto_sum_nat.rexp
    have htsum_eq : Real.exp (∑' n : ℕ, g n) = globalHigherTwistCore m S ε := by
      have ht1 : (∑' n : ℕ, g n) =
          ∑' n : {n : ℕ // n.Prime ∧ n ∉ S}, Real.log (higherTwistMotiveCore m n.1 (ε n.1)) :=
        (tsum_subtype {n : ℕ | n.Prime ∧ n ∉ S}
          (fun n ↦ Real.log (higherTwistMotiveCore m n (ε n)))).symm
      rw [ht1, ← Equiv.tsum_eq e (fun n ↦ Real.log (higherTwistMotiveCore m n.1 (ε n.1)))]
      exact Real.rexp_tsum_eq_tprod
        (fun p ↦ Finset.prod_pos fun j hj ↦ (localTateFactor_pos p.1.prop.two_le
          (le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hj).1) (hε p.1 p.2)).1) hlog_c
    rw [← htsum_eq]
    refine ht_exp.congr fun N ↦ ?_
    change Real.exp (∑ n ∈ Finset.range N, Set.indicator {n : ℕ | n.Prime ∧ n ∉ S}
        (fun n ↦ Real.log (higherTwistMotiveCore m n (ε n))) n) =
      ∏ p ∈ Nat.primesBelow N \ S, higherTwistMotiveCore m p (ε p)
    have hfilt : (Finset.range N).filter (· ∈ {n : ℕ | n.Prime ∧ n ∉ S}) =
        Nat.primesBelow N \ S := by
      ext n
      simp [Nat.mem_primesBelow, and_assoc]
    rw [Finset.sum_indicator_eq_sum_filter, hfilt, Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp_mem := Finset.mem_sdiff.mp hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primesBelow hp_mem.1
    exact Real.exp_log (Finset.prod_pos fun j hj ↦ (localTateFactor_pos hp_prime.two_le
      (le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.mp hj).1) (hε ⟨p, hp_prime⟩ hp_mem.2)).1)
  rw [← hcore.2.2]
  refine (hL₁.mul hcore_tendsto).congr fun N ↦ ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp ↦ (unitaryMotiveFactor_eq_j1_mul_core hm
    (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1).two_le (ε p)).symm

private theorem not_summable_prime_inv_sdiff (S : Finset ℕ) :
    ¬ Summable (Set.indicator {p : ℕ | p.Prime ∧ p ∉ S} fun n : ℕ ↦ (1 : ℝ) / n) := by
  intro hsub
  have hfin_sum : Summable (Set.indicator {p : ℕ | p.Prime ∧ p ∈ S} fun n : ℕ ↦ (1 : ℝ) / n) := by
    refine Summable.of_nonneg_of_le (fun n ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n)
      (fun n ↦ ?_)
      (summable_indicator_finset_preimage S id Function.injective_id (fun n : ℕ ↦ (1 : ℝ) / n))
    by_cases hnS : n ∈ S
    · by_cases hnp : n.Prime
      · simp [hnp, hnS]
      · simp [hnp, hnS]
    · simp [hnS]
  refine not_summable_one_div_on_primes ((hsub.add hfin_sum).congr fun n ↦ ?_)
  by_cases hnp : n.Prime
  · by_cases hnS : n ∈ S
    · simp [hnp, hnS]
    · simp [hnp, hnS]
  · simp [hnp]

/-- Non-absolute summability at weight `j = 1` (`σ = 0`) over `{p : Nat.Primes // (p : ℕ) ∉ S}`. -/
theorem not_summable_abs_log_j1 (S : Finset ℕ) (ε : ℕ → ℤ)
    (hε : ∀ p : Nat.Primes, (p : ℕ) ∉ S → IsUnramifiedSign (ε p)) :
    ¬ Summable (fun p : {p : Nat.Primes // (p : ℕ) ∉ S} ↦
      |Real.log (localTateFactor p.1 (ε p.1) 1)|) := by
  intro hsum
  have hdom : Summable (fun p : {p : Nat.Primes // (p : ℕ) ∉ S} ↦ (1 : ℝ) / (2 * (p.1 : ℝ))) := by
    refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_) hsum
    have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast p.1.prop.two_le
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := by linarith
    rcases hε p.1 p.2 with hsp | hin
    · unfold localTateFactor
      rw [hsp]
      simp only [Int.cast_one, pow_one, Real.log_inv]
      have hd_pos : 0 < 1 - 1 / (p.1 : ℝ) := by
        linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2]
      have hneg_pos : 1 / (p.1 : ℝ) ≤ -Real.log (1 - 1 / (p.1 : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos hd_pos]
      rw [abs_of_nonneg (le_trans (by positivity) hneg_pos), one_div]
      exact le_trans (inv_anti₀ hp_pos (by linarith)) (by simpa [one_div] using hneg_pos)
    · unfold localTateFactor
      rw [hin]
      simp only [Int.cast_neg, Int.cast_one, pow_one, neg_div, sub_neg_eq_add, Real.log_inv,
        abs_neg]
      have hlb := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 / (p.1 : ℝ) by positivity)
      rw [abs_of_nonneg (le_trans (by positivity) hlb)]
      refine le_trans ?_ hlb
      have h1_le : 1 / (p.1 : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hp0 : ((p.1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hp_pos
      have hmul : 2 * (1 / ((p.1 : ℕ) : ℝ)) * (2 * ((p.1 : ℕ) : ℝ)) = 4 := by
        field_simp [hp0]
        ring
      linarith
  let e : {p : Nat.Primes // (p : ℕ) ∉ S} ≃ {n : ℕ // n.Prime ∧ n ∉ S} :=
    { toFun := fun p ↦ ⟨p.1.1, ⟨p.1.2, p.2⟩⟩, invFun := fun n ↦ ⟨⟨n.1, n.2.1⟩, n.2.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hdom_e : Summable ((fun n : {n : ℕ // n.Prime ∧ n ∉ S} ↦ (1 : ℝ) / n.1) ∘ e) := by
    refine (hdom.mul_left 2).congr fun p ↦ ?_
    change 2 * (1 / (2 * ((p.1 : ℕ) : ℝ))) = (1 : ℝ) / ((p.1 : ℕ) : ℝ)
    have hp0 : ((p.1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.1.prop.ne_zero
    field_simp [hp0]
  exact not_summable_prime_inv_sdiff S
    (summable_subtype_iff_indicator.mp ((Equiv.summable_iff e).mp hdom_e))

/-- **Gross's Fundamental `j = 1` Split Divergence Dichotomy**: for split `GL_m` (`ε = 1`),
every finite set `S`, and `1 ≤ m`, `∏_{p ∈ primesBelow N \ S} Δ_{U_m, p}^{\mathrm{split}} → +∞`. -/
theorem tendsto_primesBelow_split_atTop {m : ℕ} (hm : 1 ≤ m) (S : Finset ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ ∏ p ∈ Nat.primesBelow N \ S, unitaryMotiveFactor m p 1)
      Filter.atTop Filter.atTop := by
  have hnot_sum := not_summable_prime_inv_sdiff S
  have hsum_atTop : Filter.Tendsto
      (fun N : ℕ ↦ ∑ p ∈ Nat.primesBelow N \ S, (1 : ℝ) / p) Filter.atTop Filter.atTop := by
    refine ((not_summable_iff_tendsto_nat_atTop_of_nonneg
      fun n ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) n).mp hnot_sum).congr fun N ↦ ?_
    have hfilt : (Finset.range N).filter (· ∈ {p : ℕ | p.Prime ∧ p ∉ S}) =
        Nat.primesBelow N \ S := by
      ext n
      simp [Nat.mem_primesBelow, and_assoc]
    rw [Finset.sum_indicator_eq_sum_filter, hfilt]
  refine Filter.tendsto_atTop_mono (fun N ↦ ?_) (Real.tendsto_exp_atTop.comp hsum_atTop)
  dsimp only [Function.comp_apply]
  rw [Real.exp_sum]
  refine real_prod_le_prod (Nat.primesBelow N \ S) (fun p _ ↦ le_of_lt (Real.exp_pos _))
    fun p hp ↦ ?_
  have hp2 : 2 ≤ p := (Nat.prime_of_mem_primesBelow (Finset.mem_sdiff.mp hp).1).two_le
  have hexp_le_j1 : Real.exp ((1 : ℝ) / p) ≤ localTateFactor p 1 1 := by
    unfold localTateFactor
    simp only [Int.cast_one, pow_one]
    have hd_pos : 0 < 1 - 1 / (p : ℝ) := by
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
        (show (2 : ℝ) ≤ (p : ℝ) by exact_mod_cast hp2)]
    have hle : 1 - 1 / (p : ℝ) ≤ (Real.exp ((1 : ℝ) / p))⁻¹ := by
      rw [← Real.exp_neg]
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(1 / (p : ℝ)))
    exact le_trans (le_of_eq (inv_inv (Real.exp ((1 : ℝ) / p))).symm) (inv_anti₀ hd_pos hle)
  rcases eq_or_lt_of_le hm with rfl | hlt
  · simpa [unitaryMotiveFactor_one hp2] using hexp_le_j1
  · exact le_trans hexp_le_j1 (by
      rw [← unitaryMotiveFactor_one hp2 1]
      exact le_of_lt (unitaryMotiveFactor_split_strictMono hp2 hlt))

/-- Over any place family `q : ℕ → ℕ` with `2 ≤ q n` and `∑_n 1 / q_n < ∞`, the unshifted `σ = 0`
motive product `∏'_n Δ_{U_m}(q_n, ε_n)` converges via `HasProd` and commutes with `∏_{j=1}^m`. -/
theorem sparse_places_unshifted_motive_tprod (m : ℕ) (q : ℕ → ℕ) (ε : ℕ → ℤ)
    (hq : ∀ n : ℕ, 2 ≤ q n) (hε : ∀ n : ℕ, IsUnramifiedSign (ε n))
    (hrec : Summable (fun n : ℕ ↦ 1 / (q n : ℝ))) :
    HasProd (fun n : ℕ ↦ unitaryMotiveFactor m (q n) (ε n))
        (∏ j ∈ Finset.Icc 1 m, ∏' n : ℕ, localTateFactor (q n) (ε n) j) ∧
      (∀ j ∈ Finset.Icc 1 m, Multipliable fun n : ℕ ↦ localTateFactor (q n) (ε n) j) ∧
      0 < (∏' n : ℕ, unitaryMotiveFactor m (q n) (ε n)) ∧
      (∏' n : ℕ, unitaryMotiveFactor m (q n) (ε n)) =
        ∏ j ∈ Finset.Icc 1 m, ∏' n : ℕ, localTateFactor (q n) (ε n) j := by
  have h := hasProd_finset_prod_of_summable_log (ι := ℕ) (Finset.Icc 1 m)
    (fun n j ↦ localTateFactor (q n) (ε n) j)
    (fun j hj n ↦ (localTateFactor_pos (hq n) (Finset.mem_Icc.mp hj).1 (hε n)).1)
    (fun j hj ↦ by
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hbase : Summable (fun n : ℕ ↦ -((ε n : ℝ) ^ j / (q n : ℝ) ^ j)) := by
        refine Summable.of_norm_bounded hrec fun n ↦ ?_
        have hq_r : (2 : ℝ) ≤ (q n : ℝ) := by exact_mod_cast hq n
        have hpow_ge : (q n : ℝ) ≤ (q n : ℝ) ^ j := by
          simpa using pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ (q n : ℝ)) hj1
        rw [Real.norm_eq_abs, abs_neg, abs_div, (sign_sq_and_abs_pow (hε n) j).2.2,
          abs_of_pos (by positivity)]
        exact one_div_le_one_div_of_le (by linarith) hpow_ge
      refine (Real.summable_log_one_add_of_summable hbase).neg.congr fun n ↦ ?_
      unfold localTateFactor
      rw [Real.log_inv, sub_eq_add_neg])
  exact h

end GlobalEulerProducts

/-! ### Section 5: Closed Ground Evaluations and Sharpness Counterexamples -/

section GroundEvaluationsAndSharpness

private theorem eval_motive_four (q : ℕ) (hq : 2 ≤ q) (ε : ℤ) :
    unitaryMotiveFactor 1 q ε = localTateFactor q ε 1 ∧
      unitaryMotiveFactor 2 q ε = localTateFactor q ε 1 * localTateFactor q ε 2 ∧
      unitaryMotiveFactor 3 q ε =
        localTateFactor q ε 1 * localTateFactor q ε 2 * localTateFactor q ε 3 ∧
      unitaryMotiveFactor 4 q ε = localTateFactor q ε 1 * localTateFactor q ε 2 *
        localTateFactor q ε 3 * localTateFactor q ε 4 := by
  have h1 := unitaryMotiveFactor_one hq ε
  have h2 := (unitaryMotiveFactor_succ 1 hq ε).trans (congrArg (· * _) h1)
  have h3 := (unitaryMotiveFactor_succ 2 hq ε).trans (congrArg (· * _) h2)
  have h4 := (unitaryMotiveFactor_succ 3 hq ε).trans (congrArg (· * _) h3)
  exact ⟨h1, h2, h3, h4⟩

/-- Closed dyadic (`q = 2`) inert ground evaluations for ranks `m = 1, 2, 3, 4`. -/
theorem eval_dyadic_inert_motive_ranks :
    unitaryMotiveFactor 1 2 (-1) = 2 / 3 ∧ unitaryMotiveFactor 2 2 (-1) = 8 / 9 ∧
      unitaryMotiveFactor 3 2 (-1) = 64 / 81 ∧ unitaryMotiveFactor 4 2 (-1) = 1024 / 1215 := by
  obtain ⟨h1, h2, h3, h4⟩ := eval_motive_four 2 (by decide) (-1)
  norm_num [h1, h2, h3, h4, localTateFactor]

/-- Closed dyadic (`q = 2`) split ground evaluations for ranks `m = 1, 2, 3, 4`. -/
theorem eval_dyadic_split_motive_ranks :
    unitaryMotiveFactor 1 2 1 = 2 ∧ unitaryMotiveFactor 2 2 1 = 8 / 3 ∧
      unitaryMotiveFactor 3 2 1 = 64 / 21 ∧ unitaryMotiveFactor 4 2 1 = 1024 / 315 := by
  obtain ⟨h1, h2, h3, h4⟩ := eval_motive_four 2 (by decide) 1
  norm_num [h1, h2, h3, h4, localTateFactor]

/-- Closed dyadic (`q = 2`) inert Tamagawa volumes (`3/2`, `9/8`, `81/64`, `1215/1024`). -/
theorem eval_dyadic_inert_tamagawa_vols :
    tamagawaHyperspecialVol 1 2 (-1) = 3 / 2 ∧ tamagawaHyperspecialVol 2 2 (-1) = 9 / 8 ∧
      tamagawaHyperspecialVol 3 2 (-1) = 81 / 64 ∧
      tamagawaHyperspecialVol 4 2 (-1) = 1215 / 1024 := by
  obtain ⟨h1, h2, h3, h4⟩ := eval_dyadic_inert_motive_ranks
  have r : ∀ m : ℕ, tamagawaHyperspecialVol m 2 (-1) = (unitaryMotiveFactor m 2 (-1))⁻¹ :=
    fun m ↦ (inv_eq_of_mul_eq_one_right (unitaryMotiveFactor_mul_tamagawaVol (m := m)
      (by decide : 2 ≤ 2) isUnramifiedSign_neg_one).1).symm
  rw [r 1, r 2, r 3, r 4, h1, h2, h3, h4]
  norm_num

/-- Closed ternary (`q = 3`) inert ground evaluations across ranks `m = 1, 2, 3, 4`. -/
theorem eval_ternary_inert_motive_ranks :
    unitaryMotiveFactor 1 3 (-1) = 3 / 4 ∧ unitaryMotiveFactor 2 3 (-1) = 27 / 32 ∧
      unitaryMotiveFactor 3 3 (-1) = 729 / 896 ∧ unitaryMotiveFactor 4 3 (-1) = 59049 / 71680 := by
  obtain ⟨h1, h2, h3, h4⟩ := eval_motive_four 3 (by decide) (-1)
  norm_num [h1, h2, h3, h4, localTateFactor]

/-- Closed ternary (`q = 3`) split ground evaluations across ranks `m = 1, 2, 3, 4`. -/
theorem eval_ternary_split_motive_ranks :
    unitaryMotiveFactor 1 3 1 = 3 / 2 ∧ unitaryMotiveFactor 2 3 1 = 27 / 16 ∧
      unitaryMotiveFactor 3 3 1 = 729 / 416 ∧ unitaryMotiveFactor 4 3 1 = 59049 / 33280 := by
  obtain ⟨h1, h2, h3, h4⟩ := eval_motive_four 3 (by decide) 1
  norm_num [h1, h2, h3, h4, localTateFactor]

/-- Closed quinary (`q = 5`) inert ground evaluations across ranks `m = 1, 2, 3, 4`. -/
theorem eval_quinary_inert_motive_ranks :
    unitaryMotiveFactor 1 5 (-1) = 5 / 6 ∧ unitaryMotiveFactor 2 5 (-1) = 125 / 144 ∧
      unitaryMotiveFactor 3 5 (-1) = 15625 / 18144 ∧
      unitaryMotiveFactor 4 5 (-1) = 9765625 / 11321856 := by
  obtain ⟨h1, h2, h3, h4⟩ := eval_motive_four 5 (by decide) (-1)
  norm_num [h1, h2, h3, h4, localTateFactor]

/-- Closed quinary (`q = 5`) split ground evaluations across ranks `m = 1, 2, 3, 4`. -/
theorem eval_quinary_split_motive_ranks :
    unitaryMotiveFactor 1 5 1 = 5 / 4 ∧ unitaryMotiveFactor 2 5 1 = 125 / 96 ∧
      unitaryMotiveFactor 3 5 1 = 15625 / 11904 ∧
      unitaryMotiveFactor 4 5 1 = 9765625 / 7428096 := by
  obtain ⟨h1, h2, h3, h4⟩ := eval_motive_four 5 (by decide) 1
  norm_num [h1, h2, h3, h4, localTateFactor]

/-- Closed ground evaluations exercising parity subproducts, shifted motive factors at `σ = 1`,
and `HasProd` convergence of `globalShiftedMotiveProduct` at `S = {2}`. -/
theorem eval_parity_shifted_and_global :
    evenZetaSubproduct 3 2 = 4 / 3 ∧ oddQuadLSubproduct 3 2 (-1) = 16 / 27 ∧
      shiftedUnitaryMotiveFactor 2 2 (-1) 1 = 32 / 35 ∧
      HasProd (fun p : {p : Nat.Primes // (p : ℕ) ∉ ({2} : Finset ℕ)} ↦
        shiftedUnitaryMotiveFactor 2 p.1 (-1) 1)
        (globalShiftedMotiveProduct 2 {2} (fun _ ↦ -1) 1) := by
  have hev : evenZetaSubproduct 3 2 = 4 / 3 := by
    unfold evenZetaSubproduct localZetaFactor
    rw [show (Finset.Icc 1 3).filter Even = {2} by decide]
    norm_num
  have hodd : oddQuadLSubproduct 3 2 (-1) = 16 / 27 := by
    unfold oddQuadLSubproduct localQuadLFactor
    rw [show (Finset.Icc 1 3).filter Odd = {1, 3} by decide]
    norm_num
  have hsh : shiftedUnitaryMotiveFactor 2 2 (-1) 1 = 32 / 35 := by
    unfold shiftedUnitaryMotiveFactor shiftedLocalTateFactor
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.prod_insert (by decide),
      Finset.prod_singleton]
    norm_num
  have hg := globalShiftedMotiveProduct_eq_prod 2 {2} (fun _ ↦ -1)
    (fun _ _ ↦ isUnramifiedSign_neg_one) zero_lt_one
  exact ⟨hev, hodd, hsh, hg.2.2.symm ▸ hg.1⟩

/-- Closed ground evaluations of `localZetaFactor`, `localQuadLFactor`, `shiftedLocalTateFactor`,
`higherTwistMotiveCore`, and `HasProd` witnesses for `globalShiftedPartialTateL`,
`globalPartialTateL`, and `globalHigherTwistCore` at `S = {2}`. -/
theorem eval_auxiliary_defs_ground :
    localZetaFactor 2 2 * localQuadLFactor 2 (-1) 1 = 8 / 9 ∧
      shiftedLocalTateFactor 2 (-1) 1 1 * higherTwistMotiveCore 3 2 (-1) = 128 / 135 ∧
      HasProd (fun p : {p : Nat.Primes // (p : ℕ) ∉ ({2} : Finset ℕ)} ↦
        shiftedLocalTateFactor p.1 (-1) 1 1)
        (globalShiftedPartialTateL {2} (fun _ ↦ -1) 1 1) ∧
      HasProd (fun p : {p : Nat.Primes // (p : ℕ) ∉ ({2} : Finset ℕ)} ↦
        localTateFactor p.1 (-1) 2 * higherTwistMotiveCore 3 p.1 (-1))
        (globalPartialTateL {2} (fun _ ↦ -1) 2 * globalHigherTwistCore 3 {2} (fun _ ↦ -1)) := by
  have h2 : shiftedLocalTateFactor 2 (-1) 1 1 * higherTwistMotiveCore 3 2 (-1) = 128 / 135 := by
    unfold shiftedLocalTateFactor higherTwistMotiveCore localTateFactor
    rw [show Finset.Icc 2 3 = {2, 3} by decide, Finset.prod_insert (by decide),
      Finset.prod_singleton]
    norm_num
  have h3 := (globalShiftedPartialTateL_converges {2} (fun _ ↦ -1)
    (fun _ _ ↦ isUnramifiedSign_neg_one) (le_refl 1) zero_lt_one).2.1
  have h4a := (globalPartialTateL_converges_of_two_le {2} (fun _ ↦ -1)
    (fun _ _ ↦ isUnramifiedSign_neg_one) (le_refl 2)).2.1
  have h4b := globalHigherTwistCore_eq_prod 3 {2} (fun _ ↦ -1)
    (fun _ _ ↦ isUnramifiedSign_neg_one)
  exact ⟨by norm_num [localZetaFactor, localQuadLFactor], h2, h3, h4a.mul (h4b.2.2.symm ▸ h4b.1)⟩

/-- **Sharpness Counterexample 1 (Degenerate `q = 1` Collapse)**: when the strict residue-field
guard `2 ≤ q` is dropped to `q = 1` in the split regime `ε = 1`, every Euler denominator
`1 - 1^j / 1^j = 0` vanishes, `reductiveResidueOrder m 1 1 = 0` for all `1 ≤ m`, and
`tamagawaHyperspecialVol m 1 1 = 0`, admitting no real multiplicative inverse. -/
theorem sharpness_degenerate_q_one_vanishes {m j : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) - ((1 : ℤ) : ℝ) ^ j / ((1 : ℕ) : ℝ) ^ j = 0 ∧
      reductiveResidueOrder m 1 1 = 0 ∧
      tamagawaHyperspecialVol m 1 1 = 0 ∧
      ∀ x : ℝ, x * tamagawaHyperspecialVol m 1 1 ≠ 1 := by
  have hord : reductiveResidueOrder m 1 1 = 0 := by
    unfold reductiveResidueOrder
    simp only [Nat.cast_one, one_pow, one_mul, sub_self]
    exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_refl 1, hm⟩) rfl
  have hvol : tamagawaHyperspecialVol m 1 1 = 0 := by
    unfold tamagawaHyperspecialVol
    rw [hord]
    simp
  refine ⟨by norm_num, hord, hvol, fun x ↦ ?_⟩
  rw [hvol, mul_zero]
  exact zero_ne_one

/-- **Sharpness Counterexample 2 (Unpowered Inert Sign Fallacy)**: replacing the Tate-twisted
power `ε^j = (-1)^j` by the unpowered sign `ε = -1` at any positive even weight `j = 2k` (`1 ≤ k`,
`2 ≤ q`) yields `(1 + q^{-2k})⁻¹ < 1 < (1 - q^{-2k})⁻¹`, strictly violating both Dedekind parity
and Bruhat–Tits Tamagawa reciprocity `(8/15 ≠ 8/9` at `m = 2, q = 2)`. -/
theorem sharpness_unpowered_inert_even_ne {q k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k) :
    localQuadLFactor q (-1) (2 * k) < 1 ∧
      1 < localTateFactor q (-1) (2 * k) ∧
      localQuadLFactor q (-1) (2 * k) ≠ localTateFactor q (-1) (2 * k) ∧
      (∏ j ∈ Finset.Icc 1 2, localQuadLFactor 2 (-1) j) *
        tamagawaHyperspecialVol 2 2 (-1) ≠ 1 := by
  have hp : (0 : ℝ) < (q : ℝ) ^ (2 * k) :=
    lt_of_lt_of_le (by norm_num) (two_le_real_pow hq (by omega))
  have hlt1 : localQuadLFactor q (-1) (2 * k) < 1 := by
    unfold localQuadLFactor
    rw [Int.cast_neg, Int.cast_one, neg_div, sub_neg_eq_add]
    exact inv_lt_one_of_one_lt₀ (by linarith [div_pos one_pos hp])
  have hgt1 : 1 < localTateFactor q (-1) (2 * k) := by
    rw [localTateFactor_even_inert_eq_split hq hk]
    exact one_lt_localTateFactor_split hq (by omega)
  have hne_vol : (∏ j ∈ Finset.Icc 1 2, localQuadLFactor 2 (-1) j) *
      tamagawaHyperspecialVol 2 2 (-1) ≠ 1 := by
    rw [show Finset.Icc 1 2 = {1, 2} by decide, eval_dyadic_inert_tamagawa_vols.2.1]
    norm_num [localQuadLFactor]
  exact ⟨hlt1, hgt1, ne_of_lt (lt_trans hlt1 hgt1), hne_vol⟩

end GroundEvaluationsAndSharpness

end RepresentationTheory.PAdicGroups.UnitaryMotiveFactor
