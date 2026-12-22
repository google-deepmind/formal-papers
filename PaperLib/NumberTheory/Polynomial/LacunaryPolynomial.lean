module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.NumberTheory.Height.Absolute

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import PaperLib.NumberTheory.Polynomial.Voutier.LargeDegree
import TauCeti.NumberTheory.Height.FiniteOrder
import TauCeti.NumberTheory.Height.Kronecker
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.Real.GoldenRatio

/-!
# Lacunary Polynomial Splitting, Voutier's Corollary 2 Height Gap, and Effective Gap Criteria

This module formalizes height-based splitting for lacunary integer polynomials over arbitrary
fields of characteristic zero:

1. **Integer-polynomial height & degree-threshold split**: `PaperLib.Polynomial.natAbsMax`,
   `PaperLib.Polynomial.lacunaryLow`, and `PaperLib.Polynomial.lacunaryHigh`.
2. **Weil-height lacunary splitting**: for $\alpha \in F^\times$ algebraic over $\mathbb{Q}$ and
   $P = P_0 + X^r P_1$ with $P_0 = 0 \lor \deg P_0 < r$, a gap
   $\log(\#\mathrm{supp}(P) - 1) + \log H(P) < (r - \deg P_0)\, h(\alpha)$ forces
   $P(\alpha) = 0 \iff P_0(\alpha) = 0 \land P_1(\alpha) = 0$.
3. **Voutier's Corollary 2 height lower bound**:
   `PaperLib.NumberField.voutierHeightLowerBound` (exact $d \le 2$ bounds) and
   `PaperLib.NumberField.voutierSimpleLowerBound` (Voutier 1996 Corollary 2), proved for all
   $d \ge 2$ in `PaperLib.NumberField.voutier_cor2_log_mahlerMeasure_gt` via
   `PaperLib.NumberTheory.Polynomial.Voutier.LargeDegree`, and paired with sharpness theorems.
4. **Effective lacunary gap criteria**: unconditional splitting and nonvanishing corollaries for
   `PaperLib.NumberField.voutierSimpleLowerBound` plus concrete nonvanishing and counterexample
   results on $\mathbb{Q}(\sqrt{5})$ and $\mathbb{Q}(i)$.

## Main definitions

* `PaperLib.Polynomial.natAbsMax`, `PaperLib.Polynomial.lacunaryLow`,
  `PaperLib.Polynomial.lacunaryHigh`: naive coefficient height and lower/upper degree-threshold
  splittings of integer polynomials.
* `PaperLib.NumberField.voutierHeightLowerBound`,
  `PaperLib.NumberField.voutierSimpleLowerBound`: Voutier's degree-dependent and simplified
  Corollary 2 logarithmic Weil-height lower-bound functions.

## Main results

* `PaperLib.Polynomial.sub_mul_absLogHeight₁_le_of_aeval_add_X_pow_mul_eq_zero`,
  `PaperLib.Polynomial.aeval_add_X_pow_mul_eq_zero_iff_of_absLogHeight₁`,
  `PaperLib.Polynomial.aeval_add_X_pow_mul_eq_zero_iff_of_lt_mul_absLogHeight₁`,
  `PaperLib.Polynomial.aeval_eq_iff_aeval_lacunaryLow_and_lacunaryHigh` (plus `natAbsMax_*`,
  `lacunaryLow_*`, `lacunaryHigh_*` API).
* Unconditional small-degree Voutier bounds (`_ratCast`, `_of_natDegree_le_one`,
  `PaperLib.NumberField.goldenRatio_le_mahlerMeasure_of_natDegree_eq_two`, `_of_natDegree_le_two`,
  `PaperLib.NumberField.voutier_cor2_log_mahlerMeasure_gt_of_natDegree_eq_two`), the full
  unconditional theorem `PaperLib.NumberField.voutier_cor2_log_mahlerMeasure_gt`, sharpness
  theorems (`absLogHeight₁_*`, `exists_absLogHeight₁_lt_of_no_degree_bound`,
  `log_mahlerMeasure_two_lt_voutier_cor2`), and height-form corollaries.
* `PaperLib.Polynomial.aeval_add_X_pow_mul_eq_zero_iff_of_natDegree_le_two`,
  `PaperLib.Polynomial.aeval_add_X_pow_ne_zero_of_natDegree_le_two`,
  `PaperLib.Polynomial.lacunary_nonvanishing_X_pow_add_X_add_one_goldenRatio`,
  `PaperLib.Polynomial.exists_aeval_add_X_pow_mul_eq_zero_of_isOfFinOrder`, and
  effective Voutier gap criteria (`_of_voutierSimple`, `_of_voutierSimple_of_lt`,
  `_of_div_voutierSimple_lt`, `aeval_eq_iff_lacunaryLow_and_lacunaryHigh_of_voutierSimple`,
  `aeval_add_X_pow_mul_eq_zero_iff_of_numberField_voutierSimple`,
  `aeval_add_X_pow_ne_zero_of_voutierSimple`).

## References

* P. Voutier, *An effective lower bound for the height of algebraic numbers*, *Acta Arithmetica*
  **74** (1996), no. 1, 81–95, Corollary 2 (p. 83), `doi:10.4064/aa-74-1-81-95`.
* E. Dobrowolski, *On a question of Lehmer and the number of irreducible factors of a polynomial*,
  *Acta Arithmetica* **34** (1979), no. 4, 391–401, `doi:10.4064/aa-34-4-391-401`.
* M. Waldschmidt, *Diophantine Approximation on Linear Algebraic Groups*, Grundlehren math. Wiss.
  **326**, Springer, Berlin, 2000, `doi:10.1007/978-3-662-11569-5`.
* M. Hindry and J. H. Silverman, *Diophantine Geometry: An Introduction*, Grad. Texts in Math.
  **201**, Springer, New York, 2000, ISBN `0-387-98981-1`,
  `doi:10.1007/978-1-4612-1210-2`.
* Richard Mandel, Alexander Ushakov, *The Diophantine problem for systems of algebraic equations
  with exponents*, arXiv:2210.00086 (2022) (source licensed under CC BY 4.0).
-/

public section

open Polynomial NumberField Height Module
open scoped IntermediateField

namespace PaperLib

private lemma goldenRatio_pow_five_eq : Real.goldenRatio ^ 5 = 5 * Real.goldenRatio + 3 := by
  linear_combination
    (Real.goldenRatio ^ 3 + Real.goldenRatio ^ 2 + 2 * Real.goldenRatio + 3) *
      Real.goldenRatio_sq

end PaperLib

/-! ### Integer-Polynomial Coefficient Height and Canonical Lacunary Splitting -/

namespace PaperLib.Polynomial

/-- The naive integer-polynomial coefficient height $H(P) = \max_i |c_i| \in \mathbb{N}$ of an
integer polynomial $P = \sum_i c_i X^i \in \mathbb{Z}[X]$, taking the value $0$ on $P = 0$. -/
def natAbsMax (P : ℤ[X]) : ℕ := P.support.sup fun i ↦ (P.coeff i).natAbs

/-- Defining formula for `PaperLib.Polynomial.natAbsMax`. -/
theorem natAbsMax_def (P : ℤ[X]) :
    natAbsMax P = P.support.sup fun i ↦ (P.coeff i).natAbs := (rfl)

/-- The naive integer coefficient height of `0` is `0`. -/
@[simp, grind =]
theorem natAbsMax_zero : natAbsMax (0 : ℤ[X]) = 0 := by simp [natAbsMax_def]

/-- Every coefficient magnitude `(P.coeff i).natAbs` is bounded above by `natAbsMax P`. -/
theorem natAbs_coeff_le_natAbsMax (P : ℤ[X]) (i : ℕ) : (P.coeff i).natAbs ≤ natAbsMax P := by
  by_cases hi : i ∈ P.support
  · exact Finset.le_sup (f := fun j ↦ (P.coeff j).natAbs) hi
  · rw [notMem_support_iff.mp hi, Int.natAbs_zero]; exact Nat.zero_le _

/-- Every coefficient `|P.coeff i|` is bounded above by `(natAbsMax P : ℤ)`. -/
theorem abs_coeff_le_natAbsMax (P : ℤ[X]) (i : ℕ) : |P.coeff i| ≤ (natAbsMax P : ℤ) := by
  rw [Int.abs_eq_natAbs]; exact_mod_cast natAbs_coeff_le_natAbsMax P i

/-- Characterization of `natAbsMax P ≤ m` in terms of all coefficients. -/
theorem natAbsMax_le_iff {P : ℤ[X]} {m : ℕ} :
    natAbsMax P ≤ m ↔ ∀ i, (P.coeff i).natAbs ≤ m :=
  ⟨fun h i ↦ (natAbs_coeff_le_natAbsMax P i).trans h, fun h ↦ Finset.sup_le fun i _ ↦ h i⟩

/-- `natAbsMax P` vanishes if and only if `P = 0`. -/
@[simp, grind =]
theorem natAbsMax_eq_zero_iff (P : ℤ[X]) : natAbsMax P = 0 ↔ P = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, natAbsMax_zero]⟩
  ext i
  exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero (h ▸ natAbs_coeff_le_natAbsMax P i))

/-- Every nonzero integer polynomial has `1 ≤ natAbsMax P`. -/
theorem one_le_natAbsMax_of_ne_zero {P : ℤ[X]} (hP : P ≠ 0) : 1 ≤ natAbsMax P :=
  Nat.pos_of_ne_zero (mt (natAbsMax_eq_zero_iff P).mp hP)

/-- Negating an integer polynomial preserves `natAbsMax`. -/
@[simp, grind =]
theorem natAbsMax_neg (P : ℤ[X]) : natAbsMax (-P) = natAbsMax P := by simp [natAbsMax_def]

/-- The naive integer coefficient height of `C c` is `c.natAbs`. -/
@[grind =]
theorem natAbsMax_C (c : ℤ) : natAbsMax (C c) = c.natAbs := by
  refine le_antisymm (natAbsMax_le_iff.mpr fun i ↦ ?_) ?_
  · rcases eq_or_ne i 0 with rfl | hi
    · simp
    · rw [coeff_C_of_ne_zero hi, Int.natAbs_zero]; exact Nat.zero_le _
  · simpa using natAbs_coeff_le_natAbsMax (C c) 0

/-- The naive integer coefficient height of an integer cast `(c : ℤ[X])` is `c.natAbs`. -/
@[simp, grind =]
theorem natAbsMax_intCast (c : ℤ) : natAbsMax (c : ℤ[X]) = c.natAbs := by
  simpa using natAbsMax_C c

/-- The naive integer coefficient height of `1` is `1`. -/
@[simp, grind =]
theorem natAbsMax_one : natAbsMax (1 : ℤ[X]) = 1 := by simpa using natAbsMax_C 1

/-- The naive integer coefficient height of `X ^ n` is `1`. -/
@[simp, grind =]
theorem natAbsMax_X_pow (n : ℕ) : natAbsMax (X ^ n : ℤ[X]) = 1 := by
  refine le_antisymm (natAbsMax_le_iff.mpr fun i ↦ ?_) ?_
  · simp only [coeff_X_pow]; split_ifs <;> norm_num
  · simpa using natAbs_coeff_le_natAbsMax (X ^ n : ℤ[X]) n

/-- Multiplying by `X ^ n` preserves `natAbsMax`. -/
@[simp, grind =]
theorem natAbsMax_mul_X_pow (P : ℤ[X]) (n : ℕ) : natAbsMax (P * X ^ n) = natAbsMax P := by
  refine le_antisymm (natAbsMax_le_iff.mpr fun i ↦ ?_) (natAbsMax_le_iff.mpr fun i ↦ ?_)
  · rw [coeff_mul_X_pow']; split_ifs
    · exact natAbs_coeff_le_natAbsMax P _
    · simp
  · rw [← coeff_mul_X_pow P n i]; exact natAbs_coeff_le_natAbsMax (P * X ^ n) (i + n)

/-- Left-multiplying by `X ^ n` preserves `natAbsMax`. -/
@[simp, grind =]
theorem natAbsMax_X_pow_mul (n : ℕ) (P : ℤ[X]) : natAbsMax (X ^ n * P) = natAbsMax P := by
  rw [mul_comm, natAbsMax_mul_X_pow]

/-- Subadditivity of `natAbsMax`: `natAbsMax (P + Q) ≤ natAbsMax P + natAbsMax Q`. -/
theorem natAbsMax_add_le (P Q : ℤ[X]) : natAbsMax (P + Q) ≤ natAbsMax P + natAbsMax Q := by
  refine natAbsMax_le_iff.mpr fun i ↦ ?_
  rw [coeff_add]
  exact (Int.natAbs_add_le _ _).trans
    (Nat.add_le_add (natAbs_coeff_le_natAbsMax P i) (natAbs_coeff_le_natAbsMax Q i))

/-- Subadditivity of `natAbsMax` over finite sums. -/
theorem natAbsMax_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ[X]) :
    natAbsMax (∑ i ∈ s, f i) ≤ ∑ i ∈ s, natAbsMax (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (natAbsMax_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- Lower truncation of `P : ℤ[X]` at degree threshold `r`. -/
noncomputable def lacunaryLow (r : ℕ) (P : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ P.support.filter (· < r), monomial i (P.coeff i)

/-- Upper shifted quotient of `P : ℤ[X]` at degree threshold `r`. -/
noncomputable def lacunaryHigh (r : ℕ) (P : ℤ[X]) : ℤ[X] :=
  ∑ i ∈ P.support.filter (r ≤ ·), monomial (i - r) (P.coeff i)

/-- Defining formula for `PaperLib.Polynomial.lacunaryLow`. -/
theorem lacunaryLow_def (r : ℕ) (P : ℤ[X]) :
    lacunaryLow r P = ∑ i ∈ P.support.filter (· < r), monomial i (P.coeff i) := (rfl)

/-- Defining formula for `PaperLib.Polynomial.lacunaryHigh`. -/
theorem lacunaryHigh_def (r : ℕ) (P : ℤ[X]) :
    lacunaryHigh r P = ∑ i ∈ P.support.filter (r ≤ ·), monomial (i - r) (P.coeff i) := (rfl)

/-- Lower truncation of `0` is `0`. -/
@[simp, grind =]
theorem lacunaryLow_zero (r : ℕ) : lacunaryLow r (0 : ℤ[X]) = 0 := by simp [lacunaryLow_def]

/-- Upper shifted quotient of `0` is `0`. -/
@[simp, grind =]
theorem lacunaryHigh_zero (r : ℕ) : lacunaryHigh r (0 : ℤ[X]) = 0 := by simp [lacunaryHigh_def]

/-- Coefficient formula for `PaperLib.Polynomial.lacunaryLow`. -/
@[simp]
theorem coeff_lacunaryLow (r : ℕ) (P : ℤ[X]) (i : ℕ) :
    (lacunaryLow r P).coeff i = if i < r then P.coeff i else 0 := by
  rw [lacunaryLow_def, finsetSum_coeff]
  simp only [coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_filter,
    _root_.Polynomial.mem_support_iff]
  split_ifs <;> simp_all

/-- Coefficient formula for `PaperLib.Polynomial.lacunaryHigh`. -/
@[simp]
theorem coeff_lacunaryHigh (r : ℕ) (P : ℤ[X]) (i : ℕ) :
    (lacunaryHigh r P).coeff i = P.coeff (i + r) := by
  rw [lacunaryHigh_def, finsetSum_coeff]
  simp only [coeff_monomial_apply]
  by_cases hi : i + r ∈ P.support
  · refine (Finset.sum_eq_single (i + r) ?_ ?_).trans (by simp)
    · intro j hj hne
      have hjr : r ≤ j := (Finset.mem_filter.mp hj).2
      simp [show i ≠ j - r by omega]
    · exact fun hmem ↦ absurd (Finset.mem_filter.mpr ⟨hi, Nat.le_add_left r i⟩) hmem
  · rw [notMem_support_iff.mp hi]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_mem : j ∈ P.support := (Finset.mem_filter.mp hj).1
    have hjr : r ≤ j := (Finset.mem_filter.mp hj).2
    simp [show i ≠ j - r from fun hsub ↦ hi (by rwa [hsub, Nat.sub_add_cancel hjr])]

/-- Canonical decomposition `lacunaryLow r P + X ^ r * lacunaryHigh r P = P`. -/
theorem lacunaryLow_add_X_pow_mul_lacunaryHigh (r : ℕ) (P : ℤ[X]) :
    lacunaryLow r P + X ^ r * lacunaryHigh r P = P := by
  ext i
  rw [coeff_add, coeff_lacunaryLow, coeff_X_pow_mul', coeff_lacunaryHigh]
  split_ifs with h1 h2 h2
  · omega
  · ring
  · rw [show i - r + r = i by omega, zero_add]
  · omega

/-- Every lower truncation satisfies `lacunaryLow r P = 0` or `(lacunaryLow r P).natDegree < r`. -/
theorem lacunaryLow_eq_zero_or_natDegree_lt (r : ℕ) (P : ℤ[X]) :
    lacunaryLow r P = 0 ∨ (lacunaryLow r P).natDegree < r := by
  by_cases h0 : lacunaryLow r P = 0
  · exact Or.inl h0
  · right
    have hne : (lacunaryLow r P).coeff (lacunaryLow r P).natDegree ≠ 0 :=
      _root_.Polynomial.mem_support_iff.mp (natDegree_mem_support_of_ne_zero h0)
    rw [coeff_lacunaryLow] at hne
    by_contra! hge
    simp [not_lt.mpr hge] at hne

private theorem support_lacunaryLow (r : ℕ) (P : ℤ[X]) :
    (lacunaryLow r P).support = P.support.filter (· < r) := by
  ext i; simp only [_root_.Polynomial.mem_support_iff, coeff_lacunaryLow, Finset.mem_filter]
  split_ifs with hir
  · exact ⟨fun h ↦ ⟨h, hir⟩, fun h ↦ h.1⟩
  · simp [hir]

private theorem support_lacunaryHigh (r : ℕ) (P : ℤ[X]) :
    (lacunaryHigh r P).support = (P.support.filter (r ≤ ·)).image (· - r) := by
  ext i
  simp only [_root_.Polynomial.mem_support_iff, coeff_lacunaryHigh, Finset.mem_image,
    Finset.mem_filter]
  exact ⟨fun hi ↦ ⟨i + r, ⟨hi, Nat.le_add_left r i⟩, Nat.add_sub_cancel i r⟩,
    fun ⟨j, ⟨hj, hjr⟩, hsub⟩ ↦ by rwa [← hsub, Nat.sub_add_cancel hjr]⟩

/-- The support cardinalities of `lacunaryLow r P` and `lacunaryHigh r P` sum to
`P.support.card`. -/
theorem support_card_eq_add (r : ℕ) (P : ℤ[X]) :
    P.support.card = (lacunaryLow r P).support.card + (lacunaryHigh r P).support.card := by
  rw [support_lacunaryLow, support_lacunaryHigh]
  have hinj : Set.InjOn (· - r) ↑(P.support.filter (r ≤ ·)) := fun a ha b hb hab ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb; dsimp only at hab; omega
  rw [Finset.card_image_of_injOn hinj]
  have hpart := Finset.card_filter_add_card_filter_not (s := P.support) (p := (· < r))
  have hfilt : P.support.filter (fun x ↦ ¬x < r) = P.support.filter (r ≤ ·) := by
    ext x; simp [not_lt]
  rw [hfilt] at hpart; exact hpart.symm

/-- `natAbsMax` is nonincreasing under `lacunaryLow`. -/
theorem natAbsMax_lacunaryLow_le (r : ℕ) (P : ℤ[X]) :
    natAbsMax (lacunaryLow r P) ≤ natAbsMax P := by
  refine natAbsMax_le_iff.mpr fun i ↦ ?_; rw [coeff_lacunaryLow]
  split_ifs
  · exact natAbs_coeff_le_natAbsMax P i
  · simp

/-- `natAbsMax` is nonincreasing under `lacunaryHigh`. -/
theorem natAbsMax_lacunaryHigh_le (r : ℕ) (P : ℤ[X]) :
    natAbsMax (lacunaryHigh r P) ≤ natAbsMax P :=
  natAbsMax_le_iff.mpr fun i ↦ by rw [coeff_lacunaryHigh]; exact natAbs_coeff_le_natAbsMax P (i + r)

private lemma coeff_eq_zero_of_zero_or_natDegree_lt {P₀ : ℤ[X]} {r i : ℕ}
    (hdeg : P₀ = 0 ∨ P₀.natDegree < r) (hir : r ≤ i) : P₀.coeff i = 0 := by
  rcases hdeg with rfl | hlt
  · simp
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hlt hir)

/-- Uniqueness of the lower part of `P₀ + X ^ r * P₁` when `P₀ = 0 ∨ P₀.natDegree < r`. -/
theorem lacunaryLow_eq_of_add_X_pow_mul {r : ℕ} {P₀ P₁ : ℤ[X]}
    (hdeg : P₀ = 0 ∨ P₀.natDegree < r) : lacunaryLow r (P₀ + X ^ r * P₁) = P₀ := by
  ext i; rw [coeff_lacunaryLow, coeff_add, coeff_X_pow_mul']
  split_ifs with hir hri
  · omega
  · rw [add_zero]
  · exact (coeff_eq_zero_of_zero_or_natDegree_lt hdeg (not_lt.mp hir)).symm

/-- Uniqueness of the upper part of `P₀ + X ^ r * P₁` when `P₀ = 0 ∨ P₀.natDegree < r`. -/
theorem lacunaryHigh_eq_of_add_X_pow_mul {r : ℕ} {P₀ P₁ : ℤ[X]}
    (hdeg : P₀ = 0 ∨ P₀.natDegree < r) : lacunaryHigh r (P₀ + X ^ r * P₁) = P₁ := by
  ext i; rw [coeff_lacunaryHigh, coeff_add, coeff_X_pow_mul,
    coeff_eq_zero_of_zero_or_natDegree_lt hdeg (Nat.le_add_left r i), zero_add]

/-- Support cardinality additivity for `P₀ + X ^ r * P₁` when `P₀ = 0 ∨ P₀.natDegree < r`. -/
theorem support_card_add_X_pow_mul {r : ℕ} {P₀ P₁ : ℤ[X]}
    (hdeg : P₀ = 0 ∨ P₀.natDegree < r) :
    (P₀ + X ^ r * P₁).support.card = P₀.support.card + P₁.support.card := by
  rw [support_card_eq_add r, lacunaryLow_eq_of_add_X_pow_mul hdeg,
    lacunaryHigh_eq_of_add_X_pow_mul hdeg]

/-- Naive coefficient height of `P₀ + X ^ r * P₁` equals `max (natAbsMax P₀) (natAbsMax P₁)` when
`P₀ = 0 ∨ P₀.natDegree < r`. -/
theorem natAbsMax_add_X_pow_mul {r : ℕ} {P₀ P₁ : ℤ[X]}
    (hdeg : P₀ = 0 ∨ P₀.natDegree < r) :
    natAbsMax (P₀ + X ^ r * P₁) = max (natAbsMax P₀) (natAbsMax P₁) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · refine natAbsMax_le_iff.mpr fun i ↦ ?_; rw [coeff_add, coeff_X_pow_mul']
    split_ifs with hir
    · rw [coeff_eq_zero_of_zero_or_natDegree_lt hdeg hir, zero_add]
      exact (natAbs_coeff_le_natAbsMax P₁ _).trans (le_max_right _ _)
    · rw [add_zero]; exact (natAbs_coeff_le_natAbsMax P₀ _).trans (le_max_left _ _)
  · have hlow := natAbsMax_lacunaryLow_le r (P₀ + X ^ r * P₁)
    rwa [lacunaryLow_eq_of_add_X_pow_mul hdeg] at hlow
  · have hhigh := natAbsMax_lacunaryHigh_le r (P₀ + X ^ r * P₁)
    rwa [lacunaryHigh_eq_of_add_X_pow_mul hdeg] at hhigh

/-- When both `P₀` and `P₁` are nonzero and `P₀.natDegree < r`, the polynomial `P₀ + X ^ r * P₁`
has at least `2` nonzero terms. -/
theorem two_le_card_support_of_add_X_pow_mul {r : ℕ} {P₀ P₁ : ℤ[X]}
    (hP₀ : P₀ ≠ 0) (hP₁ : P₁ ≠ 0) (hdeg : P₀.natDegree < r) :
    2 ≤ (P₀ + X ^ r * P₁).support.card := by
  rw [support_card_add_X_pow_mul (Or.inr hdeg)]
  have h1 : 1 ≤ P₀.support.card := Finset.card_pos.mpr (support_nonempty.mpr hP₀)
  have h2 : 1 ≤ P₁.support.card := Finset.card_pos.mpr (support_nonempty.mpr hP₁)
  omega

/-! ### Weil-Height Lacunary Polynomial Splitting Theorem -/

section WeilHeightSplitting

private lemma aeval_eq_sum_support {K : Type*} [Field K] (Q : ℤ[X]) (β : K) :
    aeval β Q = ∑ i ∈ Q.support, (Q.coeff i : K) * β ^ i := by
  conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
  simp [map_sum, map_mul, map_pow]

private lemma finitePlace_aeval_le {K : Type*} [Field K] [NumberField K]
    (v : FinitePlace K) (Q : ℤ[X]) (β : K) :
    v (aeval β Q) ≤ if v β ≤ 1 then 1 else v β ^ Q.natDegree := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · simp only [map_zero]; split_ifs <;> simp
  · have hna : IsNonarchimedean (v ·) := FinitePlace.add_le v
    rw [aeval_eq_sum_support]
    obtain ⟨i, hi, hle⟩ := hna.finset_image_add_of_nonempty
      (fun i ↦ (Q.coeff i : K) * β ^ i) (support_nonempty.mpr hQ)
    refine hle.trans ?_
    rw [map_mul, map_pow]
    have hcoeff : v (Q.coeff i : K) ≤ 1 :=
      hna.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
    refine (mul_le_of_le_one_left (pow_nonneg (apply_nonneg v β) i) hcoeff).trans ?_
    split_ifs with hv
    · exact pow_le_one₀ (apply_nonneg v β) hv
    · exact pow_le_pow_right₀ (not_le.mp hv).le (le_natDegree_of_mem_supp i hi)

private lemma infinitePlace_aeval_le {K : Type*} [Field K] [NumberField K]
    (w : InfinitePlace K) (Q : ℤ[X]) (β : K) :
    w (aeval β Q) ≤ (Q.support.card : ℝ) * (natAbsMax Q : ℝ) *
        if w β ≤ 1 then 1 else w β ^ Q.natDegree := by
  rw [aeval_eq_sum_support, ← w.norm_embedding_eq, map_sum]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ Q.support, ‖w.embedding ((Q.coeff i : K) * β ^ i)‖ ≤
      (natAbsMax Q : ℝ) * (if w β ≤ 1 then 1 else w β ^ Q.natDegree) := by
    intro i hi
    rw [map_mul, map_pow, norm_mul, norm_pow, map_intCast, Complex.norm_intCast,
      w.norm_embedding_eq, ← Int.cast_abs, Int.abs_eq_natAbs]
    have hc : (Q.coeff i).natAbs ≤ natAbsMax Q := natAbs_coeff_le_natAbsMax Q i
    have hpow : w β ^ i ≤ if w β ≤ 1 then 1 else w β ^ Q.natDegree := by
      split_ifs with hw
      · exact pow_le_one₀ (apply_nonneg w β) hw
      · exact pow_le_pow_right₀ (not_le.mp hw).le (le_natDegree_of_mem_supp i hi)
    exact mul_le_mul (by exact_mod_cast hc) hpow (pow_nonneg (apply_nonneg w β) i)
      (Nat.cast_nonneg _)
  calc ∑ i ∈ Q.support, ‖w.embedding ((Q.coeff i : K) * β ^ i)‖
    _ ≤ ∑ _i ∈ Q.support, (natAbsMax Q : ℝ) * (if w β ≤ 1 then 1 else w β ^ Q.natDegree) :=
        Finset.sum_le_sum hterm
    _ = (Q.support.card : ℝ) * (natAbsMax Q : ℝ) *
          if w β ≤ 1 then 1 else w β ^ Q.natDegree := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **Weil-height lacunary splitting inequality**: if $\alpha \ne 0$ is algebraic over
$\mathbb{Q}$, $P = P_0 + X^r P_1$ with $P_0, P_1 \ne 0$ and $\deg P_0 < r$, $P(\alpha) = 0$, and
$P_0(\alpha) \ne 0$, then
$(r - \deg P_0) \, h(\alpha) \le \log(\#\mathrm{supp}(P) - 1) + \log H(P)$. -/
theorem sub_mul_absLogHeight₁_le_of_aeval_add_X_pow_mul_eq_zero
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    {r : ℕ} {P₀ P₁ : ℤ[X]} (hP₀ : P₀ ≠ 0) (hP₁ : P₁ ≠ 0) (hdeg : P₀.natDegree < r)
    (hP : aeval α (P₀ + X ^ r * P₁) = 0) (hy : aeval α P₀ ≠ 0) :
    ((r : ℝ) - (P₀.natDegree : ℝ)) * absLogHeight₁ α ≤
      Real.log (((P₀ + X ^ r * P₁).support.card : ℝ) - 1) +
        Real.log (natAbsMax (P₀ + X ^ r * P₁) : ℝ) := by
  set P : ℤ[X] := P₀ + X ^ r * P₁
  set D : ℕ := P₀.natDegree
  have hα_int : IsIntegral ℚ α := hα.isIntegral
  have : FiniteDimensional ℚ ℚ⟮α⟯ := IntermediateField.adjoin.finiteDimensional hα_int
  have : NumberField ℚ⟮α⟯ := {}
  let β : ℚ⟮α⟯ := IntermediateField.AdjoinSimple.gen ℚ α
  let y : ℚ⟮α⟯ := aeval β P₀
  have hβ_map : algebraMap ℚ⟮α⟯ F β = α := IntermediateField.AdjoinSimple.algebraMap_gen ℚ α
  have hinj : Function.Injective (algebraMap ℚ⟮α⟯ F) := (algebraMap ℚ⟮α⟯ F).injective
  have hβ0 : β ≠ 0 := fun h ↦ hα0 (by rw [← hβ_map, h, map_zero])
  have hy_map : algebraMap ℚ⟮α⟯ F y = aeval α P₀ := by rw [← aeval_algebraMap_apply, hβ_map]
  have hy0 : y ≠ 0 := fun h ↦ hy (by rw [← hy_map, h, map_zero])
  have hPβ : aeval β P = 0 := hinj (by rw [← aeval_algebraMap_apply, hβ_map, hP, map_zero])
  have hy_eq : y = -(β ^ r * aeval β P₁) :=
    eq_neg_of_add_eq_zero_left (by simpa [P, y, map_add, map_mul, map_pow, aeval_X] using hPβ)
  have hk_eq : P.support.card = P₀.support.card + P₁.support.card :=
    support_card_add_X_pow_mul (Or.inr hdeg)
  have hP0_pos : 1 ≤ P₀.support.card := Finset.card_pos.mpr (support_nonempty.mpr hP₀)
  have hP1_pos : 1 ≤ P₁.support.card := Finset.card_pos.mpr (support_nonempty.mpr hP₁)
  have hk2 : 2 ≤ P.support.card := by omega
  have hH_eq : natAbsMax P = max (natAbsMax P₀) (natAbsMax P₁) :=
    natAbsMax_add_X_pow_mul (Or.inr hdeg)
  have hH0 : natAbsMax P₀ ≤ natAbsMax P := hH_eq ▸ le_max_left _ _
  have hH1 : natAbsMax P₁ ≤ natAbsMax P := hH_eq ▸ le_max_right _ _
  have hP_ne : P ≠ 0 := support_nonempty.mp (Finset.card_pos.mp (by omega))
  have hH_pos : (1 : ℝ) ≤ (natAbsMax P : ℝ) := by exact_mod_cast one_le_natAbsMax_of_ne_zero hP_ne
  have hk_sub_pos : (1 : ℝ) ≤ (P.support.card : ℝ) - 1 := by
    have h2 : (2 : ℝ) ≤ (P.support.card : ℝ) := by exact_mod_cast hk2
    linarith
  set M : ℝ := ((P.support.card : ℝ) - 1) * (natAbsMax P : ℝ)
  have hM_ge : 1 ≤ M := one_le_mul_of_one_le_of_one_le hk_sub_pos hH_pos
  have hk0_le : (P₀.support.card : ℝ) ≤ (P.support.card : ℝ) - 1 := by
    have hle : (P₀.support.card : ℝ) + 1 ≤ (P.support.card : ℝ) := by
      exact_mod_cast (by omega : P₀.support.card + 1 ≤ P.support.card)
    linarith
  have hk1_le : (P₁.support.card : ℝ) ≤ (P.support.card : ℝ) - 1 := by
    have hle : (P₁.support.card : ℝ) + 1 ≤ (P.support.card : ℝ) := by
      exact_mod_cast (by omega : P₁.support.card + 1 ≤ P.support.card)
    linarith
  have hfin_pt : ∀ v : FinitePlace ℚ⟮α⟯, v y * max (v β) 1 ^ (r - D) ≤ v β ^ r := by
    intro v
    by_cases hv : v β ≤ 1
    · have hp1 : v (aeval β P₁) ≤ 1 := by simpa [hv] using finitePlace_aeval_le v P₁ β
      have hvy : v y ≤ v β ^ r := by
        rw [hy_eq, map_neg_eq_map, map_mul, map_pow]
        exact mul_le_of_le_one_right (pow_nonneg (apply_nonneg v β) r) hp1
      simpa [max_eq_right hv] using hvy
    · have hp0 : v y ≤ v β ^ D := by simpa [hv] using finitePlace_aeval_le v P₀ β
      calc v y * max (v β) 1 ^ (r - D)
        _ = v y * v β ^ (r - D) := by rw [max_eq_left (not_le.mp hv).le]
        _ ≤ v β ^ D * v β ^ (r - D) :=
            mul_le_mul_of_nonneg_right hp0 (pow_nonneg (apply_nonneg v β) _)
        _ = v β ^ r := by rw [← pow_add, Nat.add_sub_cancel' hdeg.le]
  have hfin : (∏ᶠ v : FinitePlace ℚ⟮α⟯, v y) *
        (∏ᶠ v : FinitePlace ℚ⟮α⟯, max (v β) 1) ^ (r - D) ≤
      (∏ᶠ v : FinitePlace ℚ⟮α⟯, v β) ^ r := by
    rw [finprod_pow (FinitePlace.hasFiniteMulSupport_max_one β)]
    calc (∏ᶠ v : FinitePlace ℚ⟮α⟯, v y) * ∏ᶠ v : FinitePlace ℚ⟮α⟯, max (v β) 1 ^ (r - D)
      _ = ∏ᶠ v : FinitePlace ℚ⟮α⟯, (v y * max (v β) 1 ^ (r - D)) :=
          (finprod_mul_distrib (FinitePlace.hasFiniteMulSupport hy0)
            ((FinitePlace.hasFiniteMulSupport_max_one β).pow (r - D))).symm
      _ ≤ ∏ᶠ v : FinitePlace ℚ⟮α⟯, v β ^ r := finprod_le_finprod₀
          ((FinitePlace.hasFiniteMulSupport hy0).mul
            ((FinitePlace.hasFiniteMulSupport_max_one β).pow (r - D)))
          (fun v ↦ mul_nonneg (apply_nonneg v y)
            (pow_nonneg (zero_le_one.trans (le_max_right _ (1 : ℝ))) _))
          ((FinitePlace.hasFiniteMulSupport hβ0).pow r) hfin_pt
      _ = (∏ᶠ v : FinitePlace ℚ⟮α⟯, v β) ^ r :=
          (finprod_pow (FinitePlace.hasFiniteMulSupport hβ0) r).symm
  have hinf_pt : ∀ w : InfinitePlace ℚ⟮α⟯,
      w y ^ w.mult * (max (w β) 1 ^ w.mult) ^ (r - D) ≤ M ^ w.mult * (w β ^ w.mult) ^ r := by
    intro w
    have hstep : w y * max (w β) 1 ^ (r - D) ≤ M * w β ^ r := by
      by_cases hw : w β ≤ 1
      · have hp1 : w (aeval β P₁) ≤ (P₁.support.card : ℝ) * (natAbsMax P₁ : ℝ) := by
          simpa [hw] using infinitePlace_aeval_le w P₁ β
        have hM1 : (P₁.support.card : ℝ) * (natAbsMax P₁ : ℝ) ≤ M :=
          mul_le_mul hk1_le (by exact_mod_cast hH1) (Nat.cast_nonneg _) (by positivity)
        have hwy : w y ≤ M * w β ^ r := by
          rw [hy_eq, ← w.norm_embedding_eq, map_neg, norm_neg, map_mul, norm_mul, map_pow,
            norm_pow, w.norm_embedding_eq, w.norm_embedding_eq, mul_comm M]
          exact mul_le_mul_of_nonneg_left (hp1.trans hM1) (pow_nonneg (apply_nonneg w β) r)
        simpa [max_eq_right hw] using hwy
      · have hp0 : w y ≤ (P₀.support.card : ℝ) * (natAbsMax P₀ : ℝ) * w β ^ D := by
          simpa [hw] using infinitePlace_aeval_le w P₀ β
        have hM0 : (P₀.support.card : ℝ) * (natAbsMax P₀ : ℝ) ≤ M :=
          mul_le_mul hk0_le (by exact_mod_cast hH0) (Nat.cast_nonneg _) (by positivity)
        calc w y * max (w β) 1 ^ (r - D)
          _ = w y * w β ^ (r - D) := by rw [max_eq_left (not_le.mp hw).le]
          _ ≤ ((P₀.support.card : ℝ) * (natAbsMax P₀ : ℝ) * w β ^ D) * w β ^ (r - D) :=
              mul_le_mul_of_nonneg_right hp0 (pow_nonneg (apply_nonneg w β) _)
          _ ≤ (M * w β ^ D) * w β ^ (r - D) := by gcongr
          _ = M * w β ^ r := by rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hdeg.le]
    have hpow := pow_le_pow_left₀ (mul_nonneg (apply_nonneg w y)
      (pow_nonneg (zero_le_one.trans (le_max_right _ (1 : ℝ))) _)) hstep w.mult
    simpa only [mul_pow, ← pow_mul, mul_comm (r - D) w.mult, mul_comm r w.mult] using hpow
  have hinf : (∏ w : InfinitePlace ℚ⟮α⟯, w y ^ w.mult) *
        (∏ w : InfinitePlace ℚ⟮α⟯, max (w β) 1 ^ w.mult) ^ (r - D) ≤
      M ^ finrank ℚ ℚ⟮α⟯ * (∏ w : InfinitePlace ℚ⟮α⟯, w β ^ w.mult) ^ r := by
    have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (InfinitePlace ℚ⟮α⟯)))
      (fun w _ ↦ mul_nonneg (pow_nonneg (apply_nonneg w y) _)
        (pow_nonneg (pow_nonneg (zero_le_one.trans (le_max_right _ (1 : ℝ))) _) _))
      (fun w _ ↦ hinf_pt w)
    simpa only [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq] using hprod
  have hglobal : mulHeight₁ β ^ (r - D) ≤ M ^ finrank ℚ ℚ⟮α⟯ := by
    have hmul := mul_le_mul hinf hfin
      (mul_nonneg (finprod_nonneg fun _ ↦ apply_nonneg _ _)
        (pow_nonneg (finprod_nonneg fun _ ↦ zero_le_one.trans (le_max_right _ (1 : ℝ))) _))
      (mul_nonneg (pow_nonneg (zero_le_one.trans hM_ge) _)
        (pow_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _) _))
    have hLHS :
        ((∏ w : InfinitePlace ℚ⟮α⟯, w y ^ w.mult) *
            (∏ w : InfinitePlace ℚ⟮α⟯, max (w β) 1 ^ w.mult) ^ (r - D)) *
          ((∏ᶠ v : FinitePlace ℚ⟮α⟯, v y) *
            (∏ᶠ v : FinitePlace ℚ⟮α⟯, max (v β) 1) ^ (r - D)) = mulHeight₁ β ^ (r - D) := by
      rw [NumberField.mulHeight₁_eq, mul_pow]
      calc _ = ((∏ w : InfinitePlace ℚ⟮α⟯, w y ^ w.mult) * ∏ᶠ v : FinitePlace ℚ⟮α⟯, v y) *
              ((∏ w : InfinitePlace ℚ⟮α⟯, max (w β) 1 ^ w.mult) ^ (r - D) *
                (∏ᶠ v : FinitePlace ℚ⟮α⟯, max (v β) 1) ^ (r - D)) := by ring
        _ = _ := by rw [prod_abs_eq_one hy0, one_mul]
    have hRHS : (M ^ finrank ℚ ℚ⟮α⟯ * (∏ w : InfinitePlace ℚ⟮α⟯, w β ^ w.mult) ^ r) *
        (∏ᶠ v : FinitePlace ℚ⟮α⟯, v β) ^ r = M ^ finrank ℚ ℚ⟮α⟯ := by
      rw [mul_assoc, ← mul_pow, prod_abs_eq_one hβ0, one_pow, mul_one]
    rwa [hLHS, hRHS] at hmul
  have hlog := Real.log_le_log (pow_pos (mulHeight₁_pos β) _) hglobal
  rw [Real.log_pow, Real.log_pow, Nat.cast_sub hdeg.le,
    Real.log_mul (by linarith) (by linarith)] at hlog
  have hmap : absLogHeight₁ β = absLogHeight₁ α := by
    rw [← absLogHeight₁_map (algebraMap ℚ⟮α⟯ F) β, hβ_map]
  have hα_ht : absLogHeight₁ α = Real.log (mulHeight₁ β) / (finrank ℚ ℚ⟮α⟯ : ℝ) := by
    rw [← hmap, absLogHeight₁_eq_div, logHeight₁_eq_log_mulHeight₁]
  have hd_pos : (0 : ℝ) < (finrank ℚ ℚ⟮α⟯ : ℝ) := Nat.cast_pos.mpr finrank_pos
  have hd_ne : (finrank ℚ ℚ⟮α⟯ : ℝ) ≠ 0 := hd_pos.ne'
  refine le_of_mul_le_mul_left ?_ hd_pos
  rw [hα_ht]
  calc (finrank ℚ ℚ⟮α⟯ : ℝ) *
        (((r : ℝ) - (D : ℝ)) * (Real.log (mulHeight₁ β) / (finrank ℚ ℚ⟮α⟯ : ℝ)))
    _ = ((r : ℝ) - (D : ℝ)) * Real.log (mulHeight₁ β) := by field_simp [hd_ne]
    _ ≤ _ := hlog

/-- **Weil-height lacunary polynomial splitting theorem**: over any field $F$ of
characteristic zero, if $\alpha \in F^\times$ is algebraic over $\mathbb{Q}$ and $P = P_0 + X^r P_1$
satisfies $P_0 = 0 \lor \deg P_0 < r$ together with
$\log(\#\mathrm{supp}(P) - 1) + \log H(P) < (r - \deg P_0)\, h(\alpha)$ whenever $P_0, P_1 \ne 0$,
then $P(\alpha) = 0 \iff P_0(\alpha) = 0 \land P_1(\alpha) = 0$. -/
theorem aeval_add_X_pow_mul_eq_zero_iff_of_absLogHeight₁
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    {r : ℕ} {P₀ P₁ : ℤ[X]} (hdeg : P₀ = 0 ∨ P₀.natDegree < r)
    (hgap : P₀ ≠ 0 → P₁ ≠ 0 →
      Real.log (((P₀ + X ^ r * P₁).support.card : ℝ) - 1) +
          Real.log (natAbsMax (P₀ + X ^ r * P₁) : ℝ) <
        ((r : ℝ) - (P₀.natDegree : ℝ)) * absLogHeight₁ α) :
    aeval α (P₀ + X ^ r * P₁) = 0 ↔ aeval α P₀ = 0 ∧ aeval α P₁ = 0 := by
  refine ⟨fun hP ↦ ?_, fun ⟨h0, h1⟩ ↦ by simp [map_add, map_mul, h0, h1]⟩
  by_cases hP₀ : P₀ = 0
  · subst hP₀
    have h1 : α ^ r * aeval α P₁ = 0 := by simpa [map_add, map_mul, map_pow] using hP
    exact ⟨by simp, (mul_eq_zero.mp h1).resolve_left (pow_ne_zero r hα0)⟩
  by_cases hP₁ : P₁ = 0
  · subst hP₁; exact ⟨by simpa using hP, by simp⟩
  have h0 : aeval α P₀ = 0 := by
    by_contra hy
    have hle := sub_mul_absLogHeight₁_le_of_aeval_add_X_pow_mul_eq_zero
      hα hα0 hP₀ hP₁ (hdeg.resolve_left hP₀) hP hy
    exact absurd (hle.trans_lt (hgap hP₀ hP₁)) (lt_irrefl _)
  have h1 : α ^ r * aeval α P₁ = 0 := by
    have ha : aeval α P₀ + α ^ r * aeval α P₁ = 0 := by simpa [map_add, map_mul, map_pow] using hP
    rwa [h0, zero_add] at ha
  exact ⟨h0, (mul_eq_zero.mp h1).resolve_left (pow_ne_zero r hα0)⟩

/-- **Weil-height lacunary splitting (unguarded inequality form)**: version of
`PaperLib.Polynomial.aeval_add_X_pow_mul_eq_zero_iff_of_absLogHeight₁` without the
`P₀ ≠ 0 → P₁ ≠ 0 →` guard on the gap inequality. -/
theorem aeval_add_X_pow_mul_eq_zero_iff_of_lt_mul_absLogHeight₁
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    {r : ℕ} {P₀ P₁ : ℤ[X]} (hdeg : P₀ = 0 ∨ P₀.natDegree < r)
    (hgap : Real.log (((P₀ + X ^ r * P₁).support.card : ℝ) - 1) +
        Real.log (natAbsMax (P₀ + X ^ r * P₁) : ℝ) <
      ((r : ℝ) - (P₀.natDegree : ℝ)) * absLogHeight₁ α) :
    aeval α (P₀ + X ^ r * P₁) = 0 ↔ aeval α P₀ = 0 ∧ aeval α P₁ = 0 :=
  aeval_add_X_pow_mul_eq_zero_iff_of_absLogHeight₁ hα hα0 hdeg (fun _ _ ↦ hgap)

/-- **Canonical-split Weil-height criterion**: for any integer polynomial `P : ℤ[X]` and threshold
`r : ℕ`, if the Weil-height gap inequality holds between `lacunaryLow r P` and `lacunaryHigh r P`,
then `aeval α P = 0 ↔ aeval α (lacunaryLow r P) = 0 ∧ aeval α (lacunaryHigh r P) = 0`. -/
theorem aeval_eq_iff_aeval_lacunaryLow_and_lacunaryHigh
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (r : ℕ) (P : ℤ[X])
    (hgap : lacunaryLow r P ≠ 0 → lacunaryHigh r P ≠ 0 →
      Real.log ((P.support.card : ℝ) - 1) + Real.log (natAbsMax P : ℝ) <
        ((r : ℝ) - ((lacunaryLow r P).natDegree : ℝ)) * absLogHeight₁ α) :
    aeval α P = 0 ↔ aeval α (lacunaryLow r P) = 0 ∧ aeval α (lacunaryHigh r P) = 0 := by
  have hsplit := lacunaryLow_add_X_pow_mul_lacunaryHigh r P
  conv_lhs => rw [← hsplit]
  refine aeval_add_X_pow_mul_eq_zero_iff_of_absLogHeight₁ hα hα0
    (lacunaryLow_eq_zero_or_natDegree_lt r P) ?_
  rw [hsplit]; exact hgap

end WeilHeightSplitting

end PaperLib.Polynomial

/-! ### Voutier's Height Lower Bounds, Small-Degree Cases, and Counterexamples -/

namespace PaperLib.NumberField

section
open TauCeti hiding mahlerMeasure

/-- Voutier's explicit degree-dependent lower bound on $h(\alpha)$ for a nonzero nontorsion
algebraic number of degree at most $d$: equal to $\log 2$ ($d \le 1$), $\frac{1}{2} \log \varphi$
($d = 2$), and $\frac{1}{4d} (\log\log d / \log d)^3$ ($d \ge 3$). -/
noncomputable def voutierHeightLowerBound (d : ℕ) : ℝ :=
  if d ≤ 1 then Real.log 2
  else if d = 2 then Real.log Real.goldenRatio / 2
  else (1 / (4 * (d : ℝ))) * (Real.log (Real.log d) / Real.log d) ^ 3

/-- Defining formula for `PaperLib.NumberField.voutierHeightLowerBound`. -/
theorem voutierHeightLowerBound_def (d : ℕ) :
    voutierHeightLowerBound d =
      if d ≤ 1 then Real.log 2
      else if d = 2 then Real.log Real.goldenRatio / 2
      else (1 / (4 * (d : ℝ))) * (Real.log (Real.log d) / Real.log d) ^ 3 := (rfl)

/-- At `d = 0`, `PaperLib.NumberField.voutierHeightLowerBound 0` equals `Real.log 2`. -/
@[simp, grind =]
theorem voutierHeightLowerBound_zero : voutierHeightLowerBound 0 = Real.log 2 := by
  simp [voutierHeightLowerBound_def]

/-- At `d = 1`, `PaperLib.NumberField.voutierHeightLowerBound 1` equals `Real.log 2`. -/
@[simp, grind =]
theorem voutierHeightLowerBound_one : voutierHeightLowerBound 1 = Real.log 2 := by
  simp [voutierHeightLowerBound_def]

/-- At `d = 2`, `PaperLib.NumberField.voutierHeightLowerBound 2` equals
`Real.log Real.goldenRatio / 2`. -/
@[simp, grind =]
theorem voutierHeightLowerBound_two :
    voutierHeightLowerBound 2 = Real.log Real.goldenRatio / 2 := by
  simp [voutierHeightLowerBound_def]

/-- For `3 ≤ d`, `PaperLib.NumberField.voutierHeightLowerBound d` equals
`(1 / (4 * d)) * (Real.log (Real.log d) / Real.log d) ^ 3`. -/
theorem voutierHeightLowerBound_of_three_le {d : ℕ} (hd : 3 ≤ d) :
    voutierHeightLowerBound d =
      (1 / (4 * (d : ℝ))) * (Real.log (Real.log d) / Real.log d) ^ 3 := by
  simp [voutierHeightLowerBound_def, show ¬ d ≤ 1 by omega, show d ≠ 2 by omega]

/-- Strict positivity of `PaperLib.NumberField.voutierHeightLowerBound d` for every `d : ℕ`. -/
theorem voutierHeightLowerBound_pos (d : ℕ) : 0 < voutierHeightLowerBound d := by
  by_cases h1 : d ≤ 1
  · simp [voutierHeightLowerBound_def, h1, Real.log_pos one_lt_two]
  · by_cases h2 : d = 2
    · subst h2; rw [voutierHeightLowerBound_two]
      exact div_pos (Real.log_pos Real.one_lt_goldenRatio) two_pos
    · have hd3 : 3 ≤ d := by omega
      rw [voutierHeightLowerBound_of_three_le hd3]
      have hd_gt_e : Real.exp 1 < (d : ℝ) := by
        have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
        linarith [Real.exp_one_lt_d9]
      have hlog_gt1 : 1 < Real.log (d : ℝ) := by
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hd_gt_e
      have hloglog_pos := Real.log_pos hlog_gt1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      exact mul_pos (div_pos one_pos (mul_pos (by norm_num) hd_pos))
        (pow_pos (div_pos hloglog_pos (zero_lt_one.trans hlog_gt1)) 3)

/-- Degree-$1$ lower bound: any nonzero rational $\alpha \ne \pm 1$ has
$h(\alpha) \ge \log 2 = \mathrm{voutierHeightLowerBound}(1)$. -/
theorem voutierHeightLowerBound_le_absLogHeight₁_ratCast
    {F : Type*} [Field F] [CharZero F] {q : ℚ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) :
    voutierHeightLowerBound 1 ≤ absLogHeight₁ (q : F) := by
  rw [voutierHeightLowerBound_one, absLogHeight₁_ratCast, logHeight₁_eq_log_mulHeight₁,
    Rat.mulHeight₁_eq_max, Nat.cast_max]
  apply Real.log_le_log two_pos
  by_contra! hlt
  have hmax_lt : max q.num.natAbs q.den < 2 := by exact_mod_cast hlt
  have hden : q.den = 1 := by have := q.den_pos; omega
  have hq_eq : q = (q.num : ℚ) := Rat.num_div_den q ▸ by simp [hden]
  rcases (by omega : q.num = 0 ∨ q.num = 1 ∨ q.num = -1) with h0 | h1 | hm1
  · exact hq0 (hq_eq.trans (by simp [h0]))
  · exact hq1 (hq_eq.trans (by simp [h1]))
  · exact hqm1 (hq_eq.trans (by simp [hm1]))

/-- **Voutier bound for degree $d \le 1$**: any nonzero nontorsion algebraic element of degree at
most $1$ over $\mathbb{Q}$ satisfies $\log 2 \le h(\alpha)$. -/
theorem voutierHeightLowerBound_le_absLogHeight₁_of_natDegree_le_one
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) (hdeg : (minpoly ℚ α).natDegree ≤ 1) :
    voutierHeightLowerBound 1 ≤ absLogHeight₁ α := by
  have hdeg1 : (minpoly ℚ α).natDegree = 1 :=
    le_antisymm hdeg (minpoly.natDegree_pos hα.isIntegral)
  have hpoly : minpoly ℚ α = X + C ((minpoly ℚ α).coeff 0) := by
    have heq := eq_X_add_C_of_degree_le_one (degree_le_of_natDegree_le hdeg)
    rwa [show (minpoly ℚ α).coeff 1 = 1 by
      rw [← hdeg1]; exact (minpoly.monic hα.isIntegral).leadingCoeff, C_1, one_mul] at heq
  set q : ℚ := -((minpoly ℚ α).coeff 0)
  have hq_eq : (q : F) = α := by
    have heval := minpoly.aeval ℚ α
    rw [hpoly, map_add, aeval_X, aeval_C, eq_ratCast] at heval
    simp only [q, Rat.cast_neg]; linear_combination -heval
  have hq0 : q ≠ 0 := fun h ↦ hα0 (hq_eq ▸ by simp [h])
  have hq1 : q ≠ 1 := fun h ↦
    hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, by rw [← hq_eq, h]; simp⟩)
  have hqm1 : q ≠ -1 := fun h ↦
    hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by rw [← hq_eq, h]; norm_num⟩)
  rw [← hq_eq]; exact voutierHeightLowerBound_le_absLogHeight₁_ratCast hq0 hq1 hqm1

private lemma goldenRatio_le_of_one_le_of_sqrt_five_le_add_inv {t : ℝ}
    (ht1 : 1 ≤ t) (hsum : Real.sqrt 5 ≤ t + t⁻¹) : Real.goldenRatio ≤ t := by
  have hφ_sum : Real.goldenRatio + Real.goldenRatio⁻¹ = Real.sqrt 5 := by
    rw [Real.inv_goldenRatio, ← sub_eq_add_neg, Real.goldenRatio_sub_goldenConj]
  by_contra! hlt
  have hpos : 0 < t := zero_lt_one.trans_le ht1
  have hmul_gt : 1 < t * Real.goldenRatio := by
    calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
      _ < t * Real.goldenRatio := mul_lt_mul' ht1 Real.one_lt_goldenRatio zero_le_one hpos
  have hdiff : (t + t⁻¹) - (Real.goldenRatio + Real.goldenRatio⁻¹) =
      (t - Real.goldenRatio) * (1 - (t * Real.goldenRatio)⁻¹) := by
    field_simp [hpos.ne', Real.goldenRatio_pos.ne']; ring
  have hneg : (t - Real.goldenRatio) * (1 - (t * Real.goldenRatio)⁻¹) < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr hlt) (sub_pos.mpr (inv_lt_one_of_one_lt₀ hmul_gt))
  linarith

/-- **Quadratic Mahler measure gap**: any nonzero nontorsion quadratic algebraic number $\alpha$
satisfies $M(\alpha) \ge \varphi = \frac{1 + \sqrt{5}}{2}$. -/
theorem goldenRatio_le_mahlerMeasure_of_natDegree_eq_two
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) (hdeg : (minpoly ℚ α).natDegree = 2) :
    Real.goldenRatio ≤ TauCeti.mahlerMeasure α := by
  set P : ℤ[X] := primitiveMinpoly α
  have hPdeg : P.natDegree = 2 := by rw [← natDegree_primitiveMinpoly α] at hdeg; exact hdeg
  have hPlc_pos : 0 < P.leadingCoeff := leadingCoeff_primitiveMinpoly_pos α
  by_cases hlc : 2 ≤ P.leadingCoeff
  · exact Real.goldenRatio_lt_two.le.trans
      ((by exact_mod_cast hlc : (2 : ℝ) ≤ P.leadingCoeff).trans (leadingCoeff_le_mahlerMeasure α))
  have hPlc : P.leadingCoeff = 1 := by omega
  have hP_quad : P = C (1 : ℤ) * X ^ 2 + C (P.coeff 1) * X + C (P.coeff 0) := by
    have h2 := eq_quadratic_of_degree_le_two (degree_le_of_natDegree_le hPdeg.le)
    rwa [show P.coeff 2 = 1 by rw [← hPdeg]; exact hPlc] at h2
  set b : ℤ := P.coeff 1
  set c : ℤ := P.coeff 0
  have hc0 : c ≠ 0 := coeff_zero_primitiveMinpoly_ne_zero hα0
  have haeval : α ^ 2 + (b : F) * α + (c : F) = 0 := by
    have h0 := aeval_primitiveMinpoly hα; change aeval α P = 0 at h0; rw [hP_quad] at h0
    simpa [map_add, map_mul, map_pow, aeval_C, aeval_X, C_1, one_mul] using h0
  have hP_mon : P.Monic := Monic.def.mpr hPlc
  have hM_eq : TauCeti.mahlerMeasure α = ((P.aroots ℂ).map fun z ↦ max 1 ‖z‖).prod := by
    rw [mahlerMeasure_def, Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, aroots_def,
      algebraMap_int_eq, show primitiveMinpoly α = P from rfl,
      (hP_mon.map (Int.castRingHom ℂ)).leadingCoeff, norm_one, one_mul]
  have hsplits : (P.map (Int.castRingHom ℂ)).Splits := IsAlgClosed.splits _
  have hcard : (P.aroots ℂ).card = 2 := by
    rw [aroots_def, algebraMap_int_eq, hsplits.natDegree_eq_card_roots.symm,
      hP_mon.natDegree_map, hPdeg]
  obtain ⟨z₁, z₂, hz⟩ := Multiset.card_eq_two.mp hcard
  have hvieta : z₁ + z₂ = -(b : ℂ) ∧ z₁ * z₂ = (c : ℂ) := by
    have hz' := hz; rw [hP_quad] at hz'
    simpa using (aroots_quadratic_eq_pair_iff_of_ne_zero'
      (T := ℤ) (S := ℂ) (a := 1) (b := b) (c := c) (by simp)).mp hz'
  have hM_prod : TauCeti.mahlerMeasure α = max 1 ‖z₁‖ * max 1 ‖z₂‖ := by
    rw [hM_eq, hz]; simp [Multiset.insert_eq_cons]
  by_cases hc_big : 2 ≤ c.natAbs
  · have h2 : (2 : ℝ) ≤ ‖z₁‖ * ‖z₂‖ := by
      rw [← norm_mul, hvieta.2, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hc_big
    have hprod_le : ‖z₁‖ * ‖z₂‖ ≤ max 1 ‖z₁‖ * max 1 ‖z₂‖ :=
      mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity)
    exact Real.goldenRatio_lt_two.le.trans (h2.trans (hprod_le.trans hM_prod.symm.le))
  have hc_abs : c.natAbs = 1 := by have := Int.natAbs_pos.mpr hc0; omega
  have hc_pm : c = 1 ∨ c = -1 := Int.natAbs_eq_iff.mp hc_abs
  have hnorm_prod : ‖z₁‖ * ‖z₂‖ = 1 := by
    rw [← norm_mul, hvieta.2, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, hc_abs]
    norm_num
  set t : ℝ := max ‖z₁‖ ‖z₂‖
  have ht1 : 1 ≤ t := by
    by_contra! hlt
    have hmul := mul_lt_mul'' ((le_max_left _ _).trans_lt hlt) ((le_max_right _ _).trans_lt hlt)
      (norm_nonneg _) (norm_nonneg _)
    linarith
  have hsum_eq : ‖z₁‖ + ‖z₂‖ = t + t⁻¹ := by
    rcases le_total ‖z₁‖ ‖z₂‖ with hle | hle
    · have ht_eq : t = ‖z₂‖ := max_eq_right hle
      rw [ht_eq, show ‖z₁‖ = ‖z₂‖⁻¹ from eq_inv_of_mul_eq_one_left hnorm_prod, add_comm]
    · have ht_eq : t = ‖z₁‖ := max_eq_left hle
      rw [ht_eq, show ‖z₂‖ = ‖z₁‖⁻¹ from eq_inv_of_mul_eq_one_right hnorm_prod]
  have hM_eq_t : TauCeti.mahlerMeasure α = t := by
    rw [hM_prod]
    rcases le_total ‖z₁‖ ‖z₂‖ with hle | hle
    · have ht_eq : t = ‖z₂‖ := max_eq_right hle
      have hinv1 : ‖z₁‖ ≤ 1 :=
        (eq_inv_of_mul_eq_one_left (ht_eq ▸ hnorm_prod)) ▸ inv_le_one_of_one_le₀ ht1
      rw [max_eq_left hinv1, one_mul, max_eq_right (ht_eq ▸ ht1), ht_eq]
    · have ht_eq : t = ‖z₁‖ := max_eq_left hle
      have hinv1 : ‖z₂‖ ≤ 1 :=
        (eq_inv_of_mul_eq_one_right (ht_eq ▸ hnorm_prod)) ▸ inv_le_one_of_one_le₀ ht1
      rw [max_eq_left hinv1, mul_one, max_eq_right (ht_eq ▸ ht1), ht_eq]
  rw [hM_eq_t]
  apply goldenRatio_le_of_one_le_of_sqrt_five_le_add_inv ht1
  rw [← hsum_eq]
  rcases hc_pm with hc1 | hcm1
  · have hb_not : b ≠ 0 ∧ b ≠ 1 ∧ b ≠ -1 ∧ b ≠ 2 ∧ b ≠ -2 := ⟨
      fun hb0 ↦ hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, by
        have hsq : α ^ 2 = -1 := eq_neg_of_add_eq_zero_left (by simpa [hb0, hc1] using haeval)
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq]; norm_num⟩),
      fun hb1 ↦ hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨3, by norm_num, sub_eq_zero.mp (by
        have h' : α ^ 2 + α + 1 = 0 := by simpa [hb1, hc1] using haeval
        linear_combination (α - 1) * h')⟩),
      fun hbm1 ↦ hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by norm_num, by
        have h' : α ^ 2 - α + 1 = 0 := by
          simpa [hbm1, hc1, sub_eq_add_neg, neg_one_mul] using haeval
        have h3 : α ^ 3 = -1 := eq_neg_of_add_eq_zero_left (by linear_combination (α + 1) * h')
        rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, h3]; norm_num⟩),
      fun hb2 ↦ hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by
        have h' : α ^ 2 + 2 * α + 1 = 0 := by simpa [hb2, hc1] using haeval
        have hm1 : α = -1 := eq_neg_of_add_eq_zero_left
          (sq_eq_zero_iff.mp (show (α + 1) ^ 2 = 0 by linear_combination h'))
        rw [hm1]; norm_num⟩),
      fun hbm2 ↦ hord (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, one_pos, by
        have h' : α ^ 2 - 2 * α + 1 = 0 := by simpa [hbm2, hc1, sub_eq_add_neg] using haeval
        have h1 : α = 1 := sub_eq_zero.mp
          (sq_eq_zero_iff.mp (show (α - 1) ^ 2 = 0 by linear_combination h'))
        rw [h1, pow_one]⟩)⟩
    have hb_abs : (3 : ℝ) ≤ |(b : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast (by omega : 3 ≤ b.natAbs)
    have htri : |(b : ℝ)| ≤ ‖z₁‖ + ‖z₂‖ := by
      rw [show |(b : ℝ)| = ‖z₁ + z₂‖ by rw [hvieta.1, norm_neg, Complex.norm_intCast]]
      exact norm_add_le z₁ z₂
    exact (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩).trans (hb_abs.trans htri)
  · have hb0 : b ≠ 0 := fun h0 ↦ hord (isOfFinOrder_iff_pow_eq_one.mpr
      ⟨2, two_pos, sub_eq_zero.mp (by simpa [h0, hcm1, sub_eq_add_neg] using haeval)⟩)
    have hb1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
      exact_mod_cast (by rcases (by omega : 1 ≤ b ∨ b ≤ -1) <;> nlinarith : (1 : ℤ) ≤ b ^ 2)
    have hdiff_sq : (z₁ - z₂) ^ 2 = (((b : ℝ) ^ 2 + 4 : ℝ) : ℂ) := by
      calc (z₁ - z₂) ^ 2 = (z₁ + z₂) ^ 2 - 4 * (z₁ * z₂) := by ring
        _ = (((b : ℝ) ^ 2 + 4 : ℝ) : ℂ) := by rw [hvieta.1, hvieta.2, hcm1]; push_cast; ring
    have hnorm_diff_sq : ‖z₁ - z₂‖ ^ 2 = (b : ℝ) ^ 2 + 4 := by
      rw [← norm_pow, hdiff_sq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact (Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by nlinarith⟩).trans (norm_sub_le z₁ z₂)

/-- **Voutier bound for degree $d \le 2$**: every nonzero nontorsion algebraic element of degree
at most $d \le 2$ satisfies `voutierHeightLowerBound d ≤ absLogHeight₁ α`. -/
theorem voutierHeightLowerBound_le_absLogHeight₁_of_natDegree_le_two
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) {d : ℕ} (hd2 : d ≤ 2) (hdeg : (minpoly ℚ α).natDegree ≤ d) :
    voutierHeightLowerBound d ≤ absLogHeight₁ α := by
  have h1 : 1 ≤ (minpoly ℚ α).natDegree := minpoly.natDegree_pos hα.isIntegral
  have hφ_lt_log2 : Real.log Real.goldenRatio / 2 ≤ Real.log 2 := by
    have hlogφ := Real.log_le_log Real.goldenRatio_pos Real.goldenRatio_lt_two.le
    linarith [Real.log_nonneg Real.one_lt_goldenRatio.le]
  rcases Nat.lt_or_eq_of_le hdeg with hlt | heq
  · have hbound1 : Real.log 2 ≤ absLogHeight₁ α := by
      simpa only [voutierHeightLowerBound_one] using
        voutierHeightLowerBound_le_absLogHeight₁_of_natDegree_le_one hα hα0 hord (by omega)
    rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
    · simpa only [voutierHeightLowerBound_one] using hbound1
    · rw [voutierHeightLowerBound_two]
      exact hφ_lt_log2.trans hbound1
  · rcases (by omega : (minpoly ℚ α).natDegree = 1 ∨ (minpoly ℚ α).natDegree = 2) with h1' | h2'
    · rw [← heq, h1']
      exact voutierHeightLowerBound_le_absLogHeight₁_of_natDegree_le_one hα hα0 hord h1'.le
    · rw [← heq, h2', voutierHeightLowerBound_two]
      have hlog := Real.log_le_log Real.goldenRatio_pos
        (goldenRatio_le_mahlerMeasure_of_natDegree_eq_two hα hα0 hord h2')
      rw [log_mahlerMeasure_eq_mul_absLogHeight₁, h2', Nat.cast_ofNat] at hlog
      linarith

/-- Voutier's simplified Corollary 2 height lower bound: `0` at $d = 0$, $\log 2$ at $d = 1$,
and $2 / (d (\log(3 d))^3)$ for $d \ge 2$. Strictly sharper than `voutierHeightLowerBound d`
on $3 \le d \le 1618$. -/
noncomputable def voutierSimpleLowerBound (d : ℕ) : ℝ :=
  if d = 0 then 0
  else if d = 1 then Real.log 2
  else 2 / ((d : ℝ) * (Real.log (3 * (d : ℝ))) ^ 3)

/-- Defining formula for `PaperLib.NumberField.voutierSimpleLowerBound`. -/
theorem voutierSimpleLowerBound_def (d : ℕ) :
    voutierSimpleLowerBound d =
      if d = 0 then 0
      else if d = 1 then Real.log 2
      else 2 / ((d : ℝ) * (Real.log (3 * (d : ℝ))) ^ 3) := (rfl)

/-- At `d = 0`, `PaperLib.NumberField.voutierSimpleLowerBound 0` equals `0`. -/
@[simp, grind =]
theorem voutierSimpleLowerBound_zero : voutierSimpleLowerBound 0 = 0 := by
  simp [voutierSimpleLowerBound_def]

/-- At `d = 1`, `PaperLib.NumberField.voutierSimpleLowerBound 1` equals `Real.log 2`. -/
@[simp, grind =]
theorem voutierSimpleLowerBound_one : voutierSimpleLowerBound 1 = Real.log 2 := by
  simp [voutierSimpleLowerBound_def]

/-- For `2 ≤ d`, `PaperLib.NumberField.voutierSimpleLowerBound d` equals
`2 / ((d : ℝ) * (Real.log (3 * (d : ℝ))) ^ 3)`. -/
theorem voutierSimpleLowerBound_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    voutierSimpleLowerBound d = 2 / ((d : ℝ) * (Real.log (3 * (d : ℝ))) ^ 3) := by
  simp [voutierSimpleLowerBound_def, show d ≠ 0 by omega, show d ≠ 1 by omega]

/-- Strict positivity of `PaperLib.NumberField.voutierSimpleLowerBound d` for every `1 ≤ d`. -/
theorem voutierSimpleLowerBound_pos {d : ℕ} (hd : 1 ≤ d) : 0 < voutierSimpleLowerBound d := by
  rcases (by omega : d = 1 ∨ 2 ≤ d) with rfl | hd2
  · rw [voutierSimpleLowerBound_one]; exact Real.log_pos one_lt_two
  · rw [voutierSimpleLowerBound_of_two_le hd2]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hlog := Real.log_pos (by exact_mod_cast (by omega : 1 < 3 * d) : (1 : ℝ) < 3 * d)
    exact div_pos two_pos (mul_pos hd_pos (pow_pos hlog 3))

/-- Nonnegativity of `PaperLib.NumberField.voutierSimpleLowerBound d` for every `d : ℕ`. -/
theorem voutierSimpleLowerBound_nonneg (d : ℕ) : 0 ≤ voutierSimpleLowerBound d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · exact (voutierSimpleLowerBound_pos hd).le

private lemma seven_div_four_lt_log_six : (7 / 4 : ℝ) < Real.log 6 := by
  have hlog := Real.log_lt_log (Real.exp_pos 7) (by
    have hexp : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
    rw [show (7 : ℝ) = (7 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    calc (Real.exp 1) ^ 7 < (2.72 : ℝ) ^ 7 := by gcongr
      _ < (6 : ℝ) ^ 4 := by norm_num : Real.exp (7 : ℝ) < (6 : ℝ) ^ 4)
  rw [Real.log_exp, Real.log_pow] at hlog; norm_num at hlog; linarith

/-- Monotonicity (antitonicity) of `PaperLib.NumberField.voutierSimpleLowerBound` on
`1 ≤ d₁ ≤ d₂`. -/
theorem voutierSimpleLowerBound_anti {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hle : d₁ ≤ d₂) :
    voutierSimpleLowerBound d₂ ≤ voutierSimpleLowerBound d₁ := by
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  rcases (by omega : d₁ = 1 ∨ 2 ≤ d₁) with rfl | hd1
  · rw [voutierSimpleLowerBound_one, voutierSimpleLowerBound_of_two_le (by omega)]
    have hlog_le : (7 / 4 : ℝ) ≤ Real.log (3 * (d₂ : ℝ)) := seven_div_four_lt_log_six.le.trans
      (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 6 ≤ 3 * d₂)))
    have hd2 : (2 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast (by omega : 2 ≤ d₂)
    have hden : (2 : ℝ) * (7 / 4 : ℝ) ^ 3 ≤ (d₂ : ℝ) * (Real.log (3 * (d₂ : ℝ))) ^ 3 := by gcongr
    have hdiv := div_le_div_of_nonneg_left zero_le_two (by norm_num) hden
    linarith [Real.log_two_gt_d9]
  · rw [voutierSimpleLowerBound_of_two_le hd1, voutierSimpleLowerBound_of_two_le (hd1.trans hlt.le)]
    have hd1_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
    have hlog1_pos : 0 < Real.log (3 * (d₁ : ℝ)) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < 3 * d₁))
    have hlog_le : Real.log (3 * (d₁ : ℝ)) ≤ Real.log (3 * (d₂ : ℝ)) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 3 * d₁ ≤ 3 * d₂))
    have hd_le : (d₁ : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hle
    exact div_le_div_of_nonneg_left zero_le_two (mul_pos hd1_pos (pow_pos hlog1_pos 3)) (by gcongr)

/-- **Voutier Corollary 2 bound for degree $d = 2$**: any nontorsion quadratic algebraic element
$\alpha$ satisfies $2 / (\log(3 \deg \alpha))^3 < \log M(\alpha)$. -/
theorem voutier_cor2_log_mahlerMeasure_gt_of_natDegree_eq_two
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α)
    (hd : (minpoly ℚ α).natDegree = 2) (hord : ¬IsOfFinOrder α) :
    2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 <
      Real.log (TauCeti.mahlerMeasure α) := by
  have hα0 : α ≠ 0 := by rintro rfl; simp at hd
  have hlogM := Real.log_le_log Real.goldenRatio_pos
    (goldenRatio_le_mahlerMeasure_of_natDegree_eq_two hα hα0 hord hd)
  have hsqrt5 : (2.2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hφ : (1.6 : ℝ) < Real.goldenRatio := by rw [Real.goldenRatio]; linarith
  have h11 : (11 : ℝ) < Real.goldenRatio ^ 5 := by rw [goldenRatio_pow_five_eq]; linarith
  have hexp2 : Real.exp (2 : ℝ) < Real.goldenRatio ^ 5 := by
    have h1 : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    calc (Real.exp 1) ^ 2 < (2.72 : ℝ) ^ 2 := by gcongr
      _ < 11 := by norm_num
      _ < Real.goldenRatio ^ 5 := h11
  have hlog5 := Real.log_lt_log (Real.exp_pos 2) hexp2
  rw [Real.log_exp, Real.log_pow] at hlog5
  have hlog6 := seven_div_four_lt_log_six
  have hdiv : 2 / (Real.log 6) ^ 3 < 2 / (7 / 4 : ℝ) ^ 3 :=
    div_lt_div_of_pos_left two_pos (by norm_num) (by gcongr)
  rw [hd]; norm_num at hlog5 ⊢
  linarith [show (2 : ℝ) / (7 / 4 : ℝ) ^ 3 < 2 / 5 by norm_num]

/-- **Voutier's Corollary 2 Mahler-measure lower bound (1996, p. 83)**: for every algebraic element
$\alpha$ of degree $d = [\mathbb{Q}(\alpha) : \mathbb{Q}] \ge 2$ that is not a root of unity,
$\log M(\alpha) > 2 / (\log(3 d))^3$. Proved unconditionally under standard Lean axioms from the
$d = 2$ base case (`PaperLib.NumberField.voutier_cor2_log_mahlerMeasure_gt_of_natDegree_eq_two`)
and the strong-induction reduction in `PaperLib.NumberTheory.Polynomial.Voutier.LargeDegree`.

Reference: P. Voutier (1996), "An effective lower bound for the height of algebraic numbers",
*Acta Arithmetica* **74** (1996), no. 1, 81–95, Corollary 2 (p. 83),
`doi:10.4064/aa-74-1-81-95`. -/
theorem voutier_cor2_log_mahlerMeasure_gt
    {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree)
    (hord : ¬IsOfFinOrder α) :
    2 / (Real.log (3 * ((minpoly ℚ α).natDegree : ℝ))) ^ 3 <
      Real.log (TauCeti.mahlerMeasure α) :=
  Voutier.voutier_cor2_log_mahlerMeasure_gt_of_d2
    (fun hβ h2 hβord => voutier_cor2_log_mahlerMeasure_gt_of_natDegree_eq_two hβ h2 hβord)
    hα hd hord

/-- Height form of `PaperLib.NumberField.voutier_cor2_log_mahlerMeasure_gt` at exact degree
$d = [\mathbb{Q}(\alpha) : \mathbb{Q}] \ge 2$. -/
theorem voutierSimpleLowerBound_lt_absLogHeight₁_of_two_le
    {F : Type*} [Field F] [CharZero F] {α : F}
    (hα : IsAlgebraic ℚ α) (hd : 2 ≤ (minpoly ℚ α).natDegree)
    (hord : ¬IsOfFinOrder α) :
    voutierSimpleLowerBound (minpoly ℚ α).natDegree < absLogHeight₁ α := by
  rw [voutierSimpleLowerBound_of_two_le hd]
  have hM := voutier_cor2_log_mahlerMeasure_gt hα hd hord
  rw [log_mahlerMeasure_eq_mul_absLogHeight₁] at hM
  have hk_pos : (0 : ℝ) < ((minpoly ℚ α).natDegree : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [mul_comm ((minpoly ℚ α).natDegree : ℝ), ← div_div, div_lt_iff₀ hk_pos]
  linarith

/-- Degree-monotone height lower bound using Voutier's Corollary 2 (`voutierSimpleLowerBound d`). -/
theorem voutierSimpleLowerBound_le_absLogHeight₁
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) {d : ℕ} (hdeg : (minpoly ℚ α).natDegree ≤ d) :
    voutierSimpleLowerBound d ≤ absLogHeight₁ α := by
  refine (voutierSimpleLowerBound_anti (minpoly.natDegree_pos hα.isIntegral) hdeg).trans ?_
  by_cases hk2 : 2 ≤ (minpoly ℚ α).natDegree
  · exact (voutierSimpleLowerBound_lt_absLogHeight₁_of_two_le hα hk2 hord).le
  · have hk_eq : (minpoly ℚ α).natDegree = 1 := by
      have := minpoly.natDegree_pos hα.isIntegral; omega
    rw [hk_eq, voutierSimpleLowerBound_one, ← voutierHeightLowerBound_one]
    exact voutierHeightLowerBound_le_absLogHeight₁_of_natDegree_le_one hα hα0 hord hk_eq.le

/-- Number-field specialization of
`PaperLib.NumberField.voutierSimpleLowerBound_le_absLogHeight₁`. -/
theorem voutierSimpleLowerBound_le_absLogHeight₁_of_numberField
    {K : Type*} [Field K] [NumberField K] {α : K} (hα0 : α ≠ 0) (hord : ¬IsOfFinOrder α) :
    voutierSimpleLowerBound (finrank ℚ K) ≤ absLogHeight₁ α :=
  voutierSimpleLowerBound_le_absLogHeight₁ (Algebra.IsAlgebraic.isAlgebraic α) hα0 hord
    (minpoly.natDegree_le α)

/-! ### Hypothesis-Sharpness Counterexamples and Equality Witnesses -/

/-- **Sharpness witness ($\alpha \ne 0$)**:
`absLogHeight₁ (0 : ℚ) < voutierHeightLowerBound 1`. -/
theorem absLogHeight₁_zero_lt_voutierHeightLowerBound :
    absLogHeight₁ (0 : ℚ) < voutierHeightLowerBound 1 := by
  rw [absLogHeight₁_zero, voutierHeightLowerBound_one]; exact Real.log_pos one_lt_two

/-- **Sharpness witness ($\neg\mathrm{IsOfFinOrder}$, $d = 1$)**:
`absLogHeight₁ (1 : ℚ) < voutierHeightLowerBound 1`. -/
theorem absLogHeight₁_one_lt_voutierHeightLowerBound :
    absLogHeight₁ (1 : ℚ) < voutierHeightLowerBound 1 := by
  rw [absLogHeight₁_one, voutierHeightLowerBound_one]; exact Real.log_pos one_lt_two

/-- **Sharpness witness ($\neg\mathrm{IsOfFinOrder}$, $d = 2$)**:
`absLogHeight₁ Complex.I < voutierHeightLowerBound 2`. -/
theorem absLogHeight₁_complex_I_lt_voutierHeightLowerBound :
    absLogHeight₁ Complex.I < voutierHeightLowerBound 2 := by
  have hint := IsIntegral.tower_top (R := ℤ) (A := ℚ)
    (⟨X ^ 2 + 1, by monicity!, by simp [Complex.I_sq]⟩ : IsIntegral ℤ Complex.I)
  have hord : IsOfFinOrder Complex.I :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, Complex.I_pow_four⟩
  rw [(absLogHeight₁_eq_zero_iff hint).mpr (Or.inr hord)]
  exact voutierHeightLowerBound_pos 2

/-- **Sharpness witness (degree dependence)**: no uniform positive lower bound on
`absLogHeight₁ α` holds independently of degree, witnessed by $2^{1 / N} \in \mathbb{R}$. -/
theorem exists_absLogHeight₁_lt_of_no_degree_bound {c : ℝ} (hc : 0 < c) :
    ∃ α : ℝ, IsAlgebraic ℚ α ∧ α ≠ 0 ∧ ¬IsOfFinOrder α ∧ absLogHeight₁ α < c := by
  obtain ⟨α, hα_int, hα0, hord, hlt⟩ := exists_absLogHeight₁_lt hc
  exact ⟨α, hα_int.isAlgebraic, hα0, hord, hlt⟩

/-- **Equality witness ($d = 1$)**: $\alpha = 2 \in \mathbb{Q}^\times$ attains exact
equality `absLogHeight₁ (2 : ℚ) = voutierHeightLowerBound 1`. -/
theorem absLogHeight₁_two_eq_voutierHeightLowerBound_one :
    absLogHeight₁ (2 : ℚ) = voutierHeightLowerBound 1 := by
  rw [show (2 : ℚ) = ((2 : ℕ) : ℚ) by norm_num, absLogHeight₁_natCast, voutierHeightLowerBound_one]
  norm_num

/-- **Sharpness witness for Voutier's Corollary 2 ($d = 1$ exclusion)**: at
$\alpha = 2 \in \mathbb{Q}^\times$, `natDegree = 1`, `¬IsOfFinOrder (2 : ℚ)`, and
`Real.log (TauCeti.mahlerMeasure (2 : ℚ)) < 2 / (Real.log (3 * d)) ^ 3`,
showing why Corollary 2 requires `2 ≤ d` and why `voutierSimpleLowerBound 1 = Real.log 2`. -/
theorem log_mahlerMeasure_two_lt_voutier_cor2 :
    (minpoly ℚ (2 : ℚ)).natDegree = 1 ∧
      ¬IsOfFinOrder (2 : ℚ) ∧
      Real.log (TauCeti.mahlerMeasure (2 : ℚ)) <
        2 / (Real.log (3 * ((minpoly ℚ (2 : ℚ)).natDegree : ℝ))) ^ 3 := by
  have hmin : minpoly ℚ (2 : ℚ) = X - C 2 := minpoly.eq_X_sub_C ℚ (2 : ℚ)
  have hdeg : (minpoly ℚ (2 : ℚ)).natDegree = 1 := by rw [hmin]; compute_degree!
  have hord : ¬IsOfFinOrder (2 : ℚ) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨m, hm, hpow⟩
    exact (one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) hm.ne').ne' hpow
  refine ⟨hdeg, hord, ?_⟩
  have hM : Real.log (TauCeti.mahlerMeasure (2 : ℚ)) = Real.log 2 := by
    have hlog := log_mahlerMeasure_eq_mul_absLogHeight₁ (2 : ℚ)
    rw [hdeg, Nat.cast_one, one_mul, absLogHeight₁_two_eq_voutierHeightLowerBound_one,
      voutierHeightLowerBound_one] at hlog
    exact hlog
  have hlog := Real.log_lt_log (by positivity) (by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    rw [show (5 : ℝ) = (5 : ℕ) * 1 by norm_num, Real.exp_natCast_mul]
    calc (3 : ℝ) ^ 4 < (2.7 : ℝ) ^ 5 := by norm_num
      _ < (Real.exp 1) ^ 5 := by gcongr : (3 : ℝ) ^ 4 < Real.exp (5 : ℝ))
  rw [Real.log_pow, Real.log_exp] at hlog
  have hlog3_lt : Real.log 3 < 5 / 4 := by norm_num at hlog; linarith
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hpow3 : (Real.log 3) ^ 3 < (5 / 4 : ℝ) ^ 3 := by gcongr
  have hgt : (1 : ℝ) < 2 / (Real.log 3) ^ 3 := by
    rw [lt_div_iff₀ (pow_pos hlog3_pos 3)]; linarith [show (5 / 4 : ℝ) ^ 3 < 2 by norm_num]
  have hlog2_lt : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log two_pos (by linarith [Real.exp_one_gt_d9])
  rw [hM, hdeg]; norm_num; linarith

/-- **Equality witness ($d = 2$)**: the golden ratio $\varphi = (1 + \sqrt{5}) / 2$ has
degree $2$, infinite order, and attains
`absLogHeight₁ Real.goldenRatio = voutierHeightLowerBound 2`. -/
theorem absLogHeight₁_goldenRatio_eq_voutierHeightLowerBound_two :
    (minpoly ℚ Real.goldenRatio).natDegree = 2 ∧
      ¬IsOfFinOrder Real.goldenRatio ∧
      absLogHeight₁ Real.goldenRatio = voutierHeightLowerBound 2 := by
  have hP : (X ^ 2 - X - 1 : ℤ[X]).Monic := by monicity!
  have haeval : aeval Real.goldenRatio (X ^ 2 - X - 1 : ℤ[X]) = 0 := by
    simp only [map_sub, map_pow, aeval_X, map_one]; linear_combination Real.goldenRatio_sq
  have hint_z : IsIntegral ℤ Real.goldenRatio := ⟨X ^ 2 - X - 1, hP, haeval⟩
  have hmin_z : minpoly ℤ Real.goldenRatio = X ^ 2 - X - 1 := by
    have hirr : Real.goldenRatio ∉ (algebraMap ℤ ℝ).range := fun ⟨n, hn⟩ ↦
      Real.goldenRatio_irrational.ne_int n (by simpa using hn.symm)
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint_z) hP
      (minpoly.isIntegrallyClosed_dvd hint_z haeval) ?_).symm
    rw [show (X ^ 2 - X - 1 : ℤ[X]).natDegree = 2 by compute_degree!]
    exact (minpoly.two_le_natDegree_iff hint_z).mpr hirr
  have hmin_q : minpoly ℚ Real.goldenRatio = X ^ 2 - X - 1 := by
    have hmap := (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hint_z).symm
    simpa [hmin_z] using hmap.symm
  have hdeg2 : (minpoly ℚ Real.goldenRatio).natDegree = 2 := by rw [hmin_q]; compute_degree!
  have hord : ¬IsOfFinOrder Real.goldenRatio := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact fun ⟨m, hm, hpow⟩ ↦ (one_lt_pow₀ Real.one_lt_goldenRatio hm.ne').ne' hpow
  have hM : TauCeti.mahlerMeasure Real.goldenRatio = Real.goldenRatio := by
    rw [mahlerMeasure_def, primitiveMinpoly_eq_minpoly_int hint_z, hmin_z]
    have hroots := aroots_X_sq_sub_X_sub_one
    rw [aroots_def, algebraMap_int_eq] at hroots
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, (hP.map _).leadingCoeff, hroots]
    have hψ : ‖(Real.goldenConj : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      exact ⟨Real.neg_one_lt_goldenConj.le, Real.goldenConj_neg.le.trans zero_le_one⟩
    have hφ : ‖(Real.goldenRatio : ℂ)‖ = Real.goldenRatio := by
      rw [Complex.norm_real, Real.norm_of_nonneg Real.goldenRatio_pos.le]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, hφ, max_eq_right Real.one_lt_goldenRatio.le,
      max_eq_left hψ, norm_one, one_mul, mul_one]
  refine ⟨hdeg2, hord, ?_⟩
  have hlog := log_mahlerMeasure_eq_mul_absLogHeight₁ Real.goldenRatio
  rw [hM, hdeg2, Nat.cast_ofNat] at hlog
  rw [voutierHeightLowerBound_two]; linarith

end

end PaperLib.NumberField

/-! ### Effective Lacunary Gap Criteria and Concrete Witnesses -/

namespace PaperLib.Polynomial

private lemma aeval_add_X_pow_ne_zero_of_split {F : Type*} [Field F] {α : F}
    {r : ℕ} {P₀ : ℤ[X]} (hP₀ : P₀ ≠ 0) (hdeg : P₀.natDegree < r) {B : ℝ}
    (hiff_fn : Real.log (((P₀ + X ^ r * 1).support.card : ℝ) - 1) +
        Real.log (natAbsMax (P₀ + X ^ r * 1) : ℝ) <
      ((r : ℝ) - (P₀.natDegree : ℝ)) * B →
      (aeval α (P₀ + X ^ r * 1) = 0 ↔ aeval α P₀ = 0 ∧ aeval α (1 : ℤ[X]) = 0))
    (hgap : Real.log (P₀.support.card : ℝ) + Real.log (natAbsMax P₀ : ℝ) <
      ((r : ℝ) - (P₀.natDegree : ℝ)) * B) :
    aeval α (P₀ + X ^ r) ≠ 0 := by
  rw [show P₀ + X ^ r = P₀ + X ^ r * 1 by simp]
  have h1_supp : (1 : ℤ[X]).support.card = 1 := by
    rw [← C_1, support_C one_ne_zero, Finset.card_singleton]
  have hcard : (((P₀ + X ^ r * 1).support.card : ℝ) - 1) = (P₀.support.card : ℝ) := by
    rw [support_card_add_X_pow_mul (Or.inr hdeg), h1_supp, Nat.cast_add, Nat.cast_one]
    ring
  have hmax : natAbsMax (P₀ + X ^ r * 1) = natAbsMax P₀ := by
    rw [natAbsMax_add_X_pow_mul (Or.inr hdeg), natAbsMax_one]
    exact max_eq_left (one_le_natAbsMax_of_ne_zero hP₀)
  intro h0
  have hbad := ((hiff_fn (by rw [hcard, hmax]; exact hgap)).mp h0).2
  simp at hbad

private lemma aeval_add_X_pow_mul_eq_zero_iff_of_lower_bound
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    {B : ℝ} (hB : B ≤ absLogHeight₁ α) {r : ℕ} {P₀ P₁ : ℤ[X]}
    (hdeg : P₀ = 0 ∨ P₀.natDegree < r)
    (hgap : P₀ ≠ 0 → P₁ ≠ 0 →
      Real.log (((P₀ + X ^ r * P₁).support.card : ℝ) - 1) +
          Real.log (natAbsMax (P₀ + X ^ r * P₁) : ℝ) < ((r : ℝ) - (P₀.natDegree : ℝ)) * B) :
    aeval α (P₀ + X ^ r * P₁) = 0 ↔ aeval α P₀ = 0 ∧ aeval α P₁ = 0 := by
  refine aeval_add_X_pow_mul_eq_zero_iff_of_absLogHeight₁ hα hα0 hdeg fun hP₀ hP₁ ↦ ?_
  have hr_sub : 0 ≤ (r : ℝ) - (P₀.natDegree : ℝ) := by
    have : (P₀.natDegree : ℝ) < (r : ℝ) := by exact_mod_cast hdeg.resolve_left hP₀
    linarith
  exact (hgap hP₀ hP₁).trans_le (mul_le_mul_of_nonneg_left hB hr_sub)

section UnconditionalDegreeLeTwo

/-- **Effective lacunary splitting for degree $d \le 2$ (under standard Lean axioms)**: when
$\alpha$ has degree at most $d \le 2$ over $\mathbb{Q}$, $\alpha \ne 0$, and $\alpha$ is not a root
of unity, any lacunary gap
$\log(\#\mathrm{supp}(P) - 1) + \log H(P) < (r - \deg P_0)\, \mathrm{voutierHeightLowerBound}(d)$
forces $P(\alpha) = 0 \iff P_0(\alpha) = 0 \land P_1(\alpha) = 0$. -/
theorem aeval_add_X_pow_mul_eq_zero_iff_of_natDegree_le_two
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) {d : ℕ} (hd2 : d ≤ 2) (hdegα : (minpoly ℚ α).natDegree ≤ d)
    {r : ℕ} {P₀ P₁ : ℤ[X]} (hdeg : P₀ = 0 ∨ P₀.natDegree < r)
    (hgap : P₀ ≠ 0 → P₁ ≠ 0 →
      Real.log (((P₀ + X ^ r * P₁).support.card : ℝ) - 1) +
          Real.log (natAbsMax (P₀ + X ^ r * P₁) : ℝ) <
        ((r : ℝ) - (P₀.natDegree : ℝ)) * PaperLib.NumberField.voutierHeightLowerBound d) :
    aeval α (P₀ + X ^ r * P₁) = 0 ↔ aeval α P₀ = 0 ∧ aeval α P₁ = 0 :=
  aeval_add_X_pow_mul_eq_zero_iff_of_lower_bound hα hα0
    (PaperLib.NumberField.voutierHeightLowerBound_le_absLogHeight₁_of_natDegree_le_two
      hα hα0 hord hd2 hdegα) hdeg hgap

/-- **Effective lacunary nonvanishing of $P_0 + X^r$ for degree $d \le 2$ (under standard Lean
axioms)**: when $P_0 \ne 0$, $\deg P_0 < r$, and
$\log(\#\mathrm{supp}(P_0)) + \log H(P_0) < (r - \deg P_0) \, \mathrm{voutierHeightLowerBound}(d)$
for $d \le 2$, no nonzero nontorsion algebraic element of degree at most $d$ can be a root of
$P_0 + X^r$. -/
theorem aeval_add_X_pow_ne_zero_of_natDegree_le_two
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) {d : ℕ} (hd2 : d ≤ 2) (hdegα : (minpoly ℚ α).natDegree ≤ d)
    {r : ℕ} {P₀ : ℤ[X]} (hP₀ : P₀ ≠ 0) (hdeg : P₀.natDegree < r)
    (hgap : Real.log (P₀.support.card : ℝ) + Real.log (natAbsMax P₀ : ℝ) <
      ((r : ℝ) - (P₀.natDegree : ℝ)) * PaperLib.NumberField.voutierHeightLowerBound d) :
    aeval α (P₀ + X ^ r) ≠ 0 :=
  aeval_add_X_pow_ne_zero_of_split hP₀ hdeg
    (fun h ↦ aeval_add_X_pow_mul_eq_zero_iff_of_natDegree_le_two (P₁ := 1) hα hα0 hord hd2 hdegα
      (Or.inr hdeg) fun _ _ ↦ h) hgap

end UnconditionalDegreeLeTwo

section EffectiveVoutierCorollaries

/-- **Effective Voutier Corollary 2 lacunary splitting criterion** (using
`PaperLib.NumberField.voutierSimpleLowerBound d`). -/
theorem aeval_add_X_pow_mul_eq_zero_iff_of_voutierSimple
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) {d : ℕ} (hdegα : (minpoly ℚ α).natDegree ≤ d)
    {r : ℕ} {P₀ P₁ : ℤ[X]} (hdeg : P₀ = 0 ∨ P₀.natDegree < r)
    (hgap : P₀ ≠ 0 → P₁ ≠ 0 →
      Real.log (((P₀ + X ^ r * P₁).support.card : ℝ) - 1) +
          Real.log (natAbsMax (P₀ + X ^ r * P₁) : ℝ) <
        ((r : ℝ) - (P₀.natDegree : ℝ)) * PaperLib.NumberField.voutierSimpleLowerBound d) :
    aeval α (P₀ + X ^ r * P₁) = 0 ↔ aeval α P₀ = 0 ∧ aeval α P₁ = 0 :=
  aeval_add_X_pow_mul_eq_zero_iff_of_lower_bound hα hα0
    (PaperLib.NumberField.voutierSimpleLowerBound_le_absLogHeight₁ hα hα0 hord hdegα) hdeg hgap

/-- **Effective Voutier Corollary 2 lacunary splitting criterion (unguarded inequality form)**. -/
theorem aeval_add_X_pow_mul_eq_zero_iff_of_voutierSimple_of_lt
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) {d : ℕ} (hdegα : (minpoly ℚ α).natDegree ≤ d)
    {r : ℕ} {P₀ P₁ : ℤ[X]} (hdeg : P₀ = 0 ∨ P₀.natDegree < r)
    (hgap : Real.log (((P₀ + X ^ r * P₁).support.card : ℝ) - 1) +
        Real.log (natAbsMax (P₀ + X ^ r * P₁) : ℝ) <
      ((r : ℝ) - (P₀.natDegree : ℝ)) * PaperLib.NumberField.voutierSimpleLowerBound d) :
    aeval α (P₀ + X ^ r * P₁) = 0 ↔ aeval α P₀ = 0 ∧ aeval α P₁ = 0 :=
  aeval_add_X_pow_mul_eq_zero_iff_of_voutierSimple hα hα0 hord hdegα hdeg (fun _ _ ↦ hgap)

/-- **Effective Voutier Corollary 2 lacunary gap threshold (division / Lenstra form)**: if
$(\log(\#\mathrm{supp}(P) - 1) + \log H(P)) / \mathrm{voutierSimpleLowerBound}(d) < r - \deg P_0$
when $P_0, P_1 \ne 0$, then $P(\alpha) = 0 \iff P_0(\alpha) = 0 \land P_1(\alpha) = 0$. -/
theorem aeval_add_X_pow_mul_eq_zero_iff_of_div_voutierSimple_lt
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) {d : ℕ} (hdegα : (minpoly ℚ α).natDegree ≤ d)
    {r : ℕ} {P₀ P₁ : ℤ[X]} (hdeg : P₀ = 0 ∨ P₀.natDegree < r)
    (hgap : P₀ ≠ 0 → P₁ ≠ 0 →
      (Real.log (((P₀ + X ^ r * P₁).support.card : ℝ) - 1) +
          Real.log (natAbsMax (P₀ + X ^ r * P₁) : ℝ)) /
          PaperLib.NumberField.voutierSimpleLowerBound d <
        (r : ℝ) - (P₀.natDegree : ℝ)) :
    aeval α (P₀ + X ^ r * P₁) = 0 ↔ aeval α P₀ = 0 ∧ aeval α P₁ = 0 :=
  aeval_add_X_pow_mul_eq_zero_iff_of_voutierSimple hα hα0 hord hdegα hdeg fun hP₀ hP₁ ↦
    (div_lt_iff₀ (PaperLib.NumberField.voutierSimpleLowerBound_pos
      ((minpoly.natDegree_pos hα.isIntegral).trans_le hdegα))).mp (hgap hP₀ hP₁)

/-- **Effective Voutier Corollary 2 canonical-split criterion** for `lacunaryLow r P` and
`lacunaryHigh r P`. -/
theorem aeval_eq_iff_lacunaryLow_and_lacunaryHigh_of_voutierSimple
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) {d : ℕ} (hdegα : (minpoly ℚ α).natDegree ≤ d)
    (r : ℕ) (P : ℤ[X])
    (hgap : lacunaryLow r P ≠ 0 → lacunaryHigh r P ≠ 0 →
      Real.log ((P.support.card : ℝ) - 1) + Real.log (natAbsMax P : ℝ) <
        ((r : ℝ) - ((lacunaryLow r P).natDegree : ℝ)) *
          PaperLib.NumberField.voutierSimpleLowerBound d) :
    aeval α P = 0 ↔ aeval α (lacunaryLow r P) = 0 ∧ aeval α (lacunaryHigh r P) = 0 := by
  have hsplit := lacunaryLow_add_X_pow_mul_lacunaryHigh r P
  conv_lhs => rw [← hsplit]
  refine aeval_add_X_pow_mul_eq_zero_iff_of_voutierSimple hα hα0 hord hdegα
    (lacunaryLow_eq_zero_or_natDegree_lt r P) ?_
  rw [hsplit]; exact hgap

/-- **Number-field effective Voutier Corollary 2 lacunary splitting criterion** at
$d = [K : \mathbb{Q}]$. -/
theorem aeval_add_X_pow_mul_eq_zero_iff_of_numberField_voutierSimple
    {K : Type*} [Field K] [NumberField K] {α : K} (hα0 : α ≠ 0) (hord : ¬IsOfFinOrder α)
    {r : ℕ} {P₀ P₁ : ℤ[X]} (hdeg : P₀ = 0 ∨ P₀.natDegree < r)
    (hgap : P₀ ≠ 0 → P₁ ≠ 0 →
      Real.log (((P₀ + X ^ r * P₁).support.card : ℝ) - 1) +
          Real.log (natAbsMax (P₀ + X ^ r * P₁) : ℝ) <
        ((r : ℝ) - (P₀.natDegree : ℝ)) *
          PaperLib.NumberField.voutierSimpleLowerBound (finrank ℚ K)) :
    aeval α (P₀ + X ^ r * P₁) = 0 ↔ aeval α P₀ = 0 ∧ aeval α P₁ = 0 :=
  aeval_add_X_pow_mul_eq_zero_iff_of_voutierSimple (Algebra.IsAlgebraic.isAlgebraic α) hα0 hord
    (minpoly.natDegree_le α) hdeg hgap

/-- **Effective Voutier Corollary 2 nonvanishing of $P_0 + X^r$**. -/
theorem aeval_add_X_pow_ne_zero_of_voutierSimple
    {F : Type*} [Field F] [CharZero F] {α : F} (hα : IsAlgebraic ℚ α) (hα0 : α ≠ 0)
    (hord : ¬IsOfFinOrder α) {d : ℕ} (hdegα : (minpoly ℚ α).natDegree ≤ d)
    {r : ℕ} {P₀ : ℤ[X]} (hP₀ : P₀ ≠ 0) (hdeg : P₀.natDegree < r)
    (hgap : Real.log (P₀.support.card : ℝ) + Real.log (natAbsMax P₀ : ℝ) <
      ((r : ℝ) - (P₀.natDegree : ℝ)) * PaperLib.NumberField.voutierSimpleLowerBound d) :
    aeval α (P₀ + X ^ r) ≠ 0 :=
  aeval_add_X_pow_ne_zero_of_split hP₀ hdeg
    (fun h ↦ aeval_add_X_pow_mul_eq_zero_iff_of_voutierSimple (P₁ := 1) hα hα0 hord hdegα
      (Or.inr hdeg) fun _ _ ↦ h) hgap

end EffectiveVoutierCorollaries

/-! ### Concrete Splitting and Hypothesis-Sharpness Witnesses -/

/-- **Non-trivial lacunary splitting witness (under standard Lean axioms)**: at
$\varphi = (1 + \sqrt{5}) / 2$ with $P_0 = P_1 = X^2 - X - 1$ and $r = 12$, the Voutier gap
condition and both vanishings hold. -/
private theorem lacunary_splitting_goldenRatio_witness :
    let P₀ : ℤ[X] := X ^ 2 - X - 1
    let P : ℤ[X] := P₀ + X ^ 12 * P₀
    P₀.natDegree < 12 ∧
      Real.log ((P.support.card : ℝ) - 1) + Real.log (natAbsMax P : ℝ) <
        ((12 : ℝ) - (P₀.natDegree : ℝ)) * PaperLib.NumberField.voutierHeightLowerBound 2 ∧
      aeval Real.goldenRatio P = 0 ∧
      aeval Real.goldenRatio P₀ = 0 := by
  intro P₀ P
  have hdeg0 : P₀.natDegree = 2 := by dsimp [P₀]; compute_degree!
  have hlt12 : P₀.natDegree < 12 := by omega
  have hsupp0 : P₀.support = {0, 1, 2} := by
    ext i; simp only [P₀, _root_.Polynomial.mem_support_iff, coeff_sub, coeff_X_pow, coeff_X,
      coeff_one, Finset.mem_insert, Finset.mem_singleton]
    rcases i with _ | _ | _ | i <;> simp
  have hcard : P.support.card = 6 := by
    rw [show P = P₀ + X ^ 12 * P₀ from rfl, support_card_add_X_pow_mul (Or.inr hlt12),
      show P₀.support.card = 3 by rw [hsupp0]; decide]
  have hmax0 : natAbsMax P₀ = 1 := by
    refine le_antisymm (natAbsMax_le_iff.mpr fun i ↦ ?_) ?_
    · rcases i with _ | _ | _ | i <;> simp [P₀, coeff_X_pow, coeff_X, coeff_one]
    · have h2 : P₀.coeff 2 = 1 := by simp [P₀, coeff_X, coeff_one]
      have hle := natAbs_coeff_le_natAbsMax P₀ 2; rwa [h2, Int.natAbs_one] at hle
  have hmax : natAbsMax P = 1 := by
    rw [show P = P₀ + X ^ 12 * P₀ from rfl, natAbsMax_add_X_pow_mul (Or.inr hlt12), hmax0, max_self]
  have hgap : Real.log ((P.support.card : ℝ) - 1) + Real.log (natAbsMax P : ℝ) <
      ((12 : ℝ) - (P₀.natDegree : ℝ)) * PaperLib.NumberField.voutierHeightLowerBound 2 := by
    rw [hcard, hmax, hdeg0, PaperLib.NumberField.voutierHeightLowerBound_two]; norm_num
    have hφ5 : (5 : ℝ) < Real.goldenRatio ^ 5 := by
      rw [goldenRatio_pow_five_eq]; linarith [Real.one_lt_goldenRatio]
    have hlog5 : Real.log 5 < (5 : ℕ) * Real.log Real.goldenRatio := by
      rw [← Real.log_pow]; exact Real.log_lt_log (by norm_num) hφ5
    norm_num at hlog5; linarith
  have haeval0 : aeval Real.goldenRatio P₀ = 0 := by
    simp only [P₀, map_sub, map_pow, aeval_X, map_one]; linear_combination Real.goldenRatio_sq
  exact ⟨hlt12, hgap, by simp [P, map_add, map_mul, haeval0], haeval0⟩

/-- **Nonvanishing witness (under standard Lean axioms)**: for every $r \ge 5$, $X^r + X + 1$ does
not vanish at $\varphi = (1 + \sqrt{5}) / 2$. -/
theorem lacunary_nonvanishing_X_pow_add_X_add_one_goldenRatio {r : ℕ} (hr : 5 ≤ r) :
    aeval Real.goldenRatio (X + 1 + X ^ r : ℤ[X]) ≠ 0 := by
  set P₀ : ℤ[X] := X + 1
  have hP₀ : P₀ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun q : ℤ[X] ↦ q.coeff 0) h0; simp [P₀] at this
  have hdeg0 : P₀.natDegree = 1 := by dsimp [P₀]; compute_degree!
  have hdeg : P₀.natDegree < r := by omega
  have hsupp0 : P₀.support = {0, 1} := by
    ext i; simp only [P₀, _root_.Polynomial.mem_support_iff, coeff_add, coeff_X, coeff_one,
      Finset.mem_insert, Finset.mem_singleton]
    rcases i with _ | _ | i <;> simp
  have hmax0 : natAbsMax P₀ = 1 := by
    refine le_antisymm (natAbsMax_le_iff.mpr fun i ↦ ?_) ?_
    · rcases i with _ | _ | i <;> simp [P₀, coeff_X, coeff_one]
    · have h0 : P₀.coeff 0 = 1 := by simp [P₀]
      have hle := natAbs_coeff_le_natAbsMax P₀ 0; rwa [h0, Int.natAbs_one] at hle
  have hφ_info := PaperLib.NumberField.absLogHeight₁_goldenRatio_eq_voutierHeightLowerBound_two
  have hint_φ : IsAlgebraic ℚ Real.goldenRatio :=
    (IsIntegral.tower_top (R := ℤ) (A := ℚ) ⟨X ^ 2 - X - 1, by monicity!, by
      simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
      linear_combination Real.goldenRatio_sq⟩).isAlgebraic
  have hgap : Real.log (P₀.support.card : ℝ) + Real.log (natAbsMax P₀ : ℝ) <
      ((r : ℝ) - (P₀.natDegree : ℝ)) * PaperLib.NumberField.voutierHeightLowerBound 2 := by
    rw [show P₀.support.card = 2 by rw [hsupp0]; decide, hmax0, hdeg0,
      PaperLib.NumberField.voutierHeightLowerBound_two]; norm_num
    have hlog2 := Real.log_lt_log two_pos (by
      rw [Real.goldenRatio_sq]; linarith [Real.one_lt_goldenRatio] : (2 : ℝ) < Real.goldenRatio ^ 2)
    rw [Real.log_pow] at hlog2; norm_num at hlog2
    have hr5 : (5 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hφ_pos : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
    nlinarith
  exact aeval_add_X_pow_ne_zero_of_natDegree_le_two hint_φ Real.goldenRatio_ne_zero
    hφ_info.2.1 le_rfl hφ_info.1.le hP₀ hdeg hgap

/-- **Hypothesis-sharpness counterexample ($\neg\mathrm{IsOfFinOrder}$)**: at
$\alpha = i \in \mathbb{C}^\times$, $P_0 = P_1 = 1$, and $r = 102$, the Voutier gap inequality
holds and $(1 + X^{102})(i) = 0$, yet $1(i) \ne 0$. -/
theorem exists_aeval_add_X_pow_mul_eq_zero_of_isOfFinOrder :
    ∃ (α : ℂ) (r : ℕ) (P₀ P₁ : ℤ[X]),
      IsAlgebraic ℚ α ∧ α ≠ 0 ∧ (minpoly ℚ α).natDegree ≤ 2 ∧
      (P₀ = 0 ∨ P₀.natDegree < r) ∧
      Real.log (((P₀ + X ^ r * P₁).support.card : ℝ) - 1) +
          Real.log (natAbsMax (P₀ + X ^ r * P₁) : ℝ) <
        ((r : ℝ) - (P₀.natDegree : ℝ)) * PaperLib.NumberField.voutierHeightLowerBound 2 ∧
      aeval α (P₀ + X ^ r * P₁) = 0 ∧
      aeval α P₀ ≠ 0 := by
  have hint_i : IsAlgebraic ℚ Complex.I :=
    (IsIntegral.tower_top (R := ℤ) (A := ℚ)
      ⟨X ^ 2 + 1, by monicity!, by simp [Complex.I_sq]⟩).isAlgebraic
  refine ⟨Complex.I, 102, 1, 1, hint_i, Complex.I_ne_zero, ?_, Or.inr (by simp), ?_, ?_, by simp⟩
  · have h2 : minpoly ℚ Complex.I ∣ (X ^ 2 + 1 : ℚ[X]) := minpoly.dvd ℚ _ (by simp [Complex.I_sq])
    exact (natDegree_le_of_dvd h2 (fun h0 ↦ by
      have := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h0; simp at this)).trans (by compute_degree!)
  · have h1_supp : (1 : ℤ[X]).support.card = 1 := by
      rw [← C_1, support_C one_ne_zero, Finset.card_singleton]
    rw [support_card_add_X_pow_mul (Or.inr (by simp)), h1_supp,
      natAbsMax_add_X_pow_mul (Or.inr (by simp)), natAbsMax_one, max_self, natDegree_one]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
    rw [show (1 + 1 : ℝ) - 1 = 1 by norm_num, Real.log_one, add_zero]
    exact mul_pos (by norm_num) (PaperLib.NumberField.voutierHeightLowerBound_pos 2)
  · simp only [map_add, map_one, map_pow, aeval_X, mul_one]
    rw [show (102 : ℕ) = 4 * 25 + 2 by norm_num, pow_add, pow_mul, Complex.I_pow_four,
      one_pow, one_mul, Complex.I_sq]; norm_num

end PaperLib.Polynomial

end
