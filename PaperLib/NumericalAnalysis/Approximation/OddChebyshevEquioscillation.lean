module

public import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.Positivity

/-!
# Odd Chebyshev Polynomials, Weighted Systems, and Inverse-Weighted Equioscillation

This module develops odd real polynomials and odd first-kind Chebyshev bases, proves full row rank
and minimal-norm solvability for weighted odd Chebyshev interpolation matrices on distinct positive
nodes, establishes existence, strict positivity, `(n + 1)`-point alternating equioscillation,
global uniqueness, and `(n + 2)` / `(d + 2)` equioscillation impossibility for the inverse-weighted
odd minimax problem `max_{x ∈ [a, 1]} |x p(x) - 1|` (`0 < a < 1`, `n ≥ 1`, `d = 2n - 1`),
and supplies concrete positive and negative witnesses.

## Main declarations

* Odd polynomials and subspace: `Polynomial.IsOddPoly`, `Polynomial.isOddPoly_iff_eval_neg`,
  `Polynomial.isOddPoly_iff_comp_neg`, `Polynomial.isOddPoly_chebyshevT_two_mul_add_one`,
  `Polynomial.exists_eq_X_mul_comp_sq_of_isOddPoly`, `Polynomial.oddPolySubmodule`,
  `Polynomial.linearIndependent_oddChebyshev`, `Polynomial.mem_oddPolySubmodule_iff`,
  `Polynomial.mem_oddPolySubmodule_iff_natDegree`, `Polynomial.oddChebyshevExpand`,
  `Polynomial.oddChebyshevEquiv`, `Polynomial.mem_oddPolySubmodule_iff_exists_degreeLE`.
* Weighted odd Chebyshev system: `Polynomial.oddWeightedChebyshevMatrix`,
  `Polynomial.injective_transpose_mulVec_oddWeightedChebyshevMatrix`,
  `Polynomial.posDef_oddWeightedChebyshevMatrix_mul_transpose`,
  `Polynomial.oddWeightedChebyshevPseudoinv`,
  `Polynomial.oddWeightedChebyshevMatrix_mulVec_pseudoinv`,
  `Polynomial.existsUnique_minNorm_oddWeightedChebyshevMatrix_mulVec`.
* Inverse-weighted odd minimax & witnesses: `Polynomial.invWeightedResidualMap`,
  `Polynomial.invWeightedError`, `Polynomial.invWeightedBestError`,
  `Polynomial.exists_oddInvBestApprox`, `Polynomial.invWeightedBestError_pos`,
  `Polynomial.IsWeightedEquioscillatingOn`,
  `Polynomial.invWeightedError_eq_best_iff_isWeightedEquioscillatingOn`,
  `Polynomial.eq_of_invWeightedError_eq_best`, `Polynomial.existsUnique_oddInvBestApprox`,
  `Polynomial.not_isWeightedEquioscillatingOn_of_add_two_le`,
  `Polynomial.not_isWeightedEquioscillatingOn_two_mul_add_one`,
  `Polynomial.oddInvBestApprox_one_half_one`,
  `Polynomial.posDef_oddWeightedChebyshevMatrix_half_one_witness`,
  `Polynomial.not_posDef_oddWeightedChebyshevMatrix_half_half_witness`.

## References

* Krishnan Suresh, *Spectrally Corrected Polynomial Approximation for Quantum Singular Value
  Transformation*, arXiv:2603.03998 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Polynomial

/-! ### Odd Polynomials and Odd Chebyshev Submodule -/

/-- A real polynomial `p : ℝ[X]` is odd if all of its even-indexed coefficients vanish. -/
def IsOddPoly (p : ℝ[X]) : Prop :=
  ∀ k : ℕ, Even k → p.coeff k = 0

/-- Definitional unfolding of `Polynomial.IsOddPoly`. -/
theorem isOddPoly_def (p : ℝ[X]) : IsOddPoly p ↔ ∀ k : ℕ, Even k → p.coeff k = 0 := Iff.rfl

/-- The zero polynomial is odd. -/
@[simp] theorem isOddPoly_zero : IsOddPoly 0 := fun _ _ ↦ by simp

/-- The sum of two odd polynomials is odd. -/
theorem isOddPoly_add {p q : ℝ[X]} (hp : IsOddPoly p) (hq : IsOddPoly q) :
    IsOddPoly (p + q) := fun k hk ↦ by simp [hp k hk, hq k hk]

/-- A scalar multiple of an odd polynomial is odd. -/
theorem isOddPoly_smul (c : ℝ) {p : ℝ[X]} (hp : IsOddPoly p) :
    IsOddPoly (c • p) := fun k hk ↦ by simp [hp k hk]

/-- The negation of an odd polynomial is odd. -/
theorem isOddPoly_neg {p : ℝ[X]} (hp : IsOddPoly p) :
    IsOddPoly (-p) := fun k hk ↦ by simp [hp k hk]

/-- The difference of two odd polynomials is odd. -/
theorem isOddPoly_sub {p q : ℝ[X]} (hp : IsOddPoly p) (hq : IsOddPoly q) :
    IsOddPoly (p - q) := fun k hk ↦ by simp [hp k hk, hq k hk]

private lemma coeff_X_mul_comp_sq_even (r : ℝ[X]) {k : ℕ} (hk : Even k) :
    (X * r.comp (X ^ 2)).coeff k = 0 := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, mul_add, coeff_add, hp, hq, add_zero]
  | monomial m a =>
      rw [← C_mul_X_pow_eq_monomial]; simp only [mul_comp, C_comp, X_pow_comp]
      rw [show X * (C a * (X ^ 2 : ℝ[X]) ^ m) = C a * X ^ (2 * m + 1) by rw [← pow_mul]; ring,
        coeff_C_mul_X_pow]
      split_ifs with h
      · exfalso; obtain ⟨t, ht⟩ := hk; omega
      · rfl

private lemma coeff_X_mul_comp_sq_two_mul_add_one (r : ℝ[X]) (m : ℕ) :
    (X * r.comp (X ^ 2)).coeff (2 * m + 1) = r.coeff m := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, mul_add, coeff_add, coeff_add, hp, hq]
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]; simp only [mul_comp, C_comp, X_pow_comp]
      rw [show X * (C a * (X ^ 2 : ℝ[X]) ^ n) = C a * X ^ (2 * n + 1) by rw [← pow_mul]; ring,
        coeff_C_mul_X_pow, coeff_C_mul_X_pow]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; apply h2; omega
      · exfalso; apply h1; omega
      · rfl

/-- For any polynomial `r : ℝ[X]`, `X * r.comp (X ^ 2)` is an odd polynomial. -/
theorem isOddPoly_X_mul_comp_sq (r : ℝ[X]) : IsOddPoly (X * r.comp (X ^ 2)) :=
  fun _ hk ↦ coeff_X_mul_comp_sq_even r hk

private lemma coeff_comp_neg_X (p : ℝ[X]) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : ℝ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial]; simp only [mul_comp, C_comp, X_pow_comp]
      rw [show (-X : ℝ[X]) ^ n = C ((-1 : ℝ) ^ n) * X ^ n by
          rw [neg_pow, map_pow, map_neg, map_one],
        ← mul_assoc, ← map_mul, mul_comm a ((-1 : ℝ) ^ n), coeff_C_mul_X_pow, coeff_C_mul_X_pow]
      split_ifs with h <;> simp [h]

/-- A real polynomial `p` is odd if and only if `p.comp (-X) = -p`. -/
theorem isOddPoly_iff_comp_neg {p : ℝ[X]} : IsOddPoly p ↔ p.comp (-X) = -p := by
  rw [isOddPoly_def]
  refine ⟨fun hp ↦ ?_, fun h k hk ↦ ?_⟩
  · ext k
    rw [coeff_comp_neg_X, coeff_neg]
    rcases Nat.even_or_odd k with hk | hk
    · rw [hp k hk, mul_zero, neg_zero]
    · rw [hk.neg_one_pow, neg_one_mul]
  · have hk' := congrArg (fun q : ℝ[X] ↦ q.coeff k) h
    rw [coeff_comp_neg_X, hk.neg_one_pow, one_mul, coeff_neg] at hk'; linarith

/-- A real polynomial `p` is odd if and only if `p.eval (-x) = -p.eval x` for all `x : ℝ`. -/
theorem isOddPoly_iff_eval_neg {p : ℝ[X]} :
    IsOddPoly p ↔ ∀ x : ℝ, p.eval (-x) = -p.eval x := by
  rw [isOddPoly_iff_comp_neg]
  exact ⟨fun h x ↦ by simpa [eval_comp] using congrArg (fun q : ℝ[X] ↦ q.eval x) h,
    fun h ↦ Polynomial.funext fun x ↦ by simpa [eval_comp] using h x⟩

/-- Every odd-indexed first-kind Chebyshev polynomial `T_{2j+1}` is an odd polynomial. -/
@[simp, grind =]
theorem isOddPoly_chebyshevT_two_mul_add_one (j : ℕ) :
    IsOddPoly (Chebyshev.T ℝ (2 * (j : ℤ) + 1)) := by
  rw [isOddPoly_iff_eval_neg]; intro x
  rw [Chebyshev.T_eval_neg, Int.negOnePow_odd _ ⟨j, by ring⟩]; norm_num

private lemma natDegree_X_mul_comp_sq {r : ℝ[X]} (hr : r ≠ 0) :
    (X * r.comp (X ^ 2)).natDegree = 2 * r.natDegree + 1 := by
  have hrc : r.comp (X ^ 2) ≠ 0 := by
    intro h0
    have hc := coeff_X_mul_comp_sq_two_mul_add_one r r.natDegree
    rw [h0, mul_zero, coeff_zero] at hc
    exact (leadingCoeff_ne_zero.mpr hr) hc.symm
  rw [natDegree_X_mul hrc, natDegree_comp, natDegree_X_pow]
  ring

/-- Every odd real polynomial `p` factors as `X * r.comp (X ^ 2)` for some `r : ℝ[X]`, with
`2 * r.natDegree + 1 = p.natDegree` when `p ≠ 0`, and `p.natDegree < 2 * n → r.natDegree < n`. -/
theorem exists_eq_X_mul_comp_sq_of_isOddPoly {p : ℝ[X]} (hp : IsOddPoly p) :
    ∃ r : ℝ[X], p = X * r.comp (X ^ 2) ∧
      (p ≠ 0 → 2 * r.natDegree + 1 = p.natDegree) ∧
      (∀ n : ℕ, p.natDegree < 2 * n → r.natDegree < n) := by
  let r : ℝ[X] := ∑ m ∈ Finset.range (p.natDegree + 1), C (p.coeff (2 * m + 1)) * X ^ m
  have hcoeff_r : ∀ m : ℕ, r.coeff m = p.coeff (2 * m + 1) := fun m ↦ by
    dsimp only [r]; rw [finsetSum_coeff]
    by_cases hm : m < p.natDegree + 1
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; rw [coeff_C_mul_X_pow]; split_ifs with heq
        · exact absurd heq.symm hbm
        · rfl
      · intro hnm; exact absurd (Finset.mem_range.mpr hm) hnm
    · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      have hbm : m ≠ b := fun h ↦ hm (h ▸ Finset.mem_range.mp hb)
      rw [coeff_C_mul_X_pow]; split_ifs with heq
      · exact absurd heq hbm
      · rfl
  have hpeq : p = X * r.comp (X ^ 2) := by
    ext k; rcases Nat.even_or_odd k with hk | ⟨m, rfl⟩
    · rw [hp k hk, coeff_X_mul_comp_sq_even r hk]
    · rw [coeff_X_mul_comp_sq_two_mul_add_one r m, hcoeff_r m]
  refine ⟨r, hpeq, fun hp0 ↦ ?_, fun n hn ↦ ?_⟩
  · have hr0 : r ≠ 0 := fun hr ↦ hp0 (by rwa [hr, zero_comp, mul_zero] at hpeq)
    rw [hpeq, natDegree_X_mul_comp_sq hr0]
  · by_cases hp0 : p = 0
    · rw [show r = 0 by ext m; rw [coeff_zero, hcoeff_r m, hp0, coeff_zero], natDegree_zero]; omega
    · have hr0 : r ≠ 0 := fun hr ↦ hp0 (by rwa [hr, zero_comp, mul_zero] at hpeq)
      have hdeg := natDegree_X_mul_comp_sq hr0; rw [← hpeq] at hdeg; omega

/-- The `ℝ`-subspace of odd real polynomials of degree strictly less than `2 * n`, spanned by the
first `n` odd-degree Chebyshev polynomials `T_1, T_3, …, T_{2n-1}`. -/
noncomputable def oddPolySubmodule (n : ℕ) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ (Set.range fun j : Fin n ↦ Chebyshev.T ℝ (2 * j.val + 1 : ℕ))

/-- Definitional unfolding of `Polynomial.oddPolySubmodule`. -/
theorem oddPolySubmodule_def (n : ℕ) :
    oddPolySubmodule n =
      Submodule.span ℝ (Set.range fun j : Fin n ↦ Chebyshev.T ℝ (2 * j.val + 1 : ℕ)) := rfl

/-- The first `n` odd-indexed Chebyshev polynomials `T_{2j+1}` (`j : Fin n`) are linearly
independent over `ℝ`. -/
theorem linearIndependent_oddChebyshev (n : ℕ) :
    LinearIndependent ℝ (fun j : Fin n ↦ Chebyshev.T ℝ (2 * j.val + 1 : ℕ)) :=
  (Chebyshev.chebyshevTSequence ℝ).linearIndependent.comp (fun j : Fin n ↦ 2 * j.val + 1)
    fun _ _ hij ↦ Fin.ext (by dsimp at hij; omega)

/-- Exact membership characterization for `Polynomial.oddPolySubmodule n`: `p ∈ oddPolySubmodule n`
if and only if `p` is odd and all coefficients of degree `≥ 2 * n` vanish. -/
@[simp, grind =]
theorem mem_oddPolySubmodule_iff {n : ℕ} {p : ℝ[X]} :
    p ∈ oddPolySubmodule n ↔ IsOddPoly p ∧ ∀ k : ℕ, 2 * n ≤ k → p.coeff k = 0 := by
  constructor
  · intro hp
    let W : Submodule ℝ ℝ[X] :=
      { carrier := {q : ℝ[X] | IsOddPoly q ∧ ∀ k : ℕ, 2 * n ≤ k → q.coeff k = 0}
        zero_mem' := ⟨isOddPoly_zero, fun _ _ ↦ coeff_zero _⟩
        add_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ ↦
          ⟨isOddPoly_add ha1 hb1, fun k hk ↦ by rw [coeff_add, ha2 k hk, hb2 k hk, add_zero]⟩
        smul_mem' := fun c _ ⟨ha1, ha2⟩ ↦
          ⟨isOddPoly_smul c ha1, fun k hk ↦ by
            rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ha2 k hk, mul_zero]⟩ }
    have hsub : oddPolySubmodule n ≤ W := by
      rw [oddPolySubmodule_def, Submodule.span_le]; rintro _ ⟨j, rfl⟩
      refine ⟨by simp,
        fun k hk ↦ coeff_eq_zero_of_natDegree_lt ?_⟩
      rw [Chebyshev.natDegree_T, Int.natAbs_natCast]; omega
    exact hsub hp
  · induction n generalizing p with
    | zero =>
        rintro ⟨_, hzero⟩
        rw [show p = 0 by ext k; exact hzero k (Nat.zero_le k)]; exact zero_mem _
    | succ n ih =>
        rintro ⟨hp_odd, hp_van⟩
        let t : ℝ[X] := Chebyshev.T ℝ ((2 * n + 1 : ℕ) : ℤ)
        have hint : (2 * (n : ℤ) + 1).natAbs = 2 * n + 1 := by omega
        have ht_deg : t.natDegree = 2 * n + 1 := by dsimp [t]; rw [Chebyshev.natDegree_T, hint]
        have ht_lead : t.coeff (2 * n + 1) = (2 : ℝ) ^ (2 * n) := by
          have hlc : t.leadingCoeff = (2 : ℝ) ^ (2 * n) := by
            dsimp [t]; rw [Chebyshev.leadingCoeff_T, hint, Nat.add_sub_cancel]
          rw [← coeff_natDegree, ht_deg] at hlc; exact hlc
        have h2pow_ne : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
        let α : ℝ := p.coeff (2 * n + 1) / (2 : ℝ) ^ (2 * n)
        let p' : ℝ[X] := p - α • t
        have hp'_odd : IsOddPoly p' :=
          isOddPoly_sub hp_odd
            (isOddPoly_smul α (by simp [t]))
        have hp'_van : ∀ k : ℕ, 2 * n ≤ k → p'.coeff k = 0 := fun k hk ↦ by
          rcases Nat.lt_trichotomy k (2 * n + 1) with hk_lt | rfl | hk_gt
          · rw [show k = 2 * n by omega]; exact hp'_odd (2 * n) ⟨n, by omega⟩
          · rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, ht_lead]
            dsimp [α]; field_simp [h2pow_ne]; ring
          · have ht_zero : t.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (ht_deg ▸ hk_gt)
            rw [coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, hp_van k (by omega),
              ht_zero, mul_zero, sub_zero]
        have hmono : oddPolySubmodule n ≤ oddPolySubmodule (n + 1) := by
          rw [oddPolySubmodule_def, oddPolySubmodule_def, Submodule.span_le]
          rintro _ ⟨j, rfl⟩; exact Submodule.subset_span ⟨j.castSucc, rfl⟩
        rw [show p = p' + α • t by simp [p']]
        exact add_mem (hmono (ih ⟨hp'_odd, hp'_van⟩))
          (Submodule.smul_mem _ α (Submodule.subset_span ⟨Fin.last n, by simp [t]⟩))

/-- Degree characterization of `Polynomial.oddPolySubmodule n`: `p ∈ oddPolySubmodule n` iff `p`
is odd and either `n = 0 ∧ p = 0` or `1 ≤ n ∧ p.natDegree ≤ 2 * n - 1`. -/
theorem mem_oddPolySubmodule_iff_natDegree {n : ℕ} {p : ℝ[X]} :
    p ∈ oddPolySubmodule n ↔
      IsOddPoly p ∧ (n = 0 ∧ p = 0 ∨ 1 ≤ n ∧ p.natDegree ≤ 2 * n - 1) := by
  rw [mem_oddPolySubmodule_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun ⟨ho, hv⟩ ↦ ⟨ho, Or.inl ⟨rfl, by ext k; exact hv k (Nat.zero_le k)⟩⟩,
      fun ⟨ho, h⟩ ↦ ?_⟩
    rcases h with ⟨_, rfl⟩ | ⟨h1, _⟩
    · exact ⟨ho, fun _ _ ↦ coeff_zero _⟩
    · omega
  · constructor
    · rintro ⟨hp_odd, hp_van⟩
      refine ⟨hp_odd, Or.inr ⟨hn, ?_⟩⟩
      by_cases hp0 : p = 0
      · rw [hp0, natDegree_zero]; omega
      · by_contra hgt; push Not at hgt
        exact (leadingCoeff_ne_zero.mpr hp0) (hp_van p.natDegree (by omega))
    · rintro ⟨hp_odd, ⟨rfl, _⟩ | ⟨_, hdeg⟩⟩
      · omega
      · exact ⟨hp_odd, fun k hk ↦ coeff_eq_zero_of_natDegree_lt (by omega)⟩

/-- Monotonicity of `Polynomial.oddPolySubmodule` with respect to `n`. -/
theorem oddPolySubmodule_mono {m n : ℕ} (hmn : m ≤ n) :
    oddPolySubmodule m ≤ oddPolySubmodule n := fun p hp ↦ by
  rw [mem_oddPolySubmodule_iff] at hp ⊢
  exact ⟨hp.1, fun k hk ↦ hp.2 k (by omega)⟩

/-- The `n`-term odd Chebyshev expansion `∑ j : Fin n, c j * T_{2j+1}`. -/
noncomputable def oddChebyshevExpand {n : ℕ} (c : Fin n → ℝ) : ℝ[X] :=
  ∑ j : Fin n, C (c j) * Chebyshev.T ℝ (2 * j.val + 1 : ℕ)

/-- Definitional unfolding of `Polynomial.oddChebyshevExpand`. -/
theorem oddChebyshevExpand_def {n : ℕ} (c : Fin n → ℝ) :
    oddChebyshevExpand c = ∑ j : Fin n, C (c j) * Chebyshev.T ℝ (2 * j.val + 1 : ℕ) := rfl

/-- Pointwise evaluation of `Polynomial.oddChebyshevExpand`. -/
@[simp, grind =]
theorem eval_oddChebyshevExpand {n : ℕ} (c : Fin n → ℝ) (x : ℝ) :
    (oddChebyshevExpand c).eval x =
      ∑ j : Fin n, c j * (Chebyshev.T ℝ (2 * j.val + 1 : ℕ)).eval x := by
  simp [oddChebyshevExpand_def, eval_finsetSum]

/-- `Polynomial.oddChebyshevExpand` maps `0` to `0`. -/
@[simp, grind =]
theorem oddChebyshevExpand_zero (n : ℕ) : oddChebyshevExpand (0 : Fin n → ℝ) = 0 := by
  simp [oddChebyshevExpand_def]

/-- Every `Polynomial.oddChebyshevExpand c` lies in `Polynomial.oddPolySubmodule n`. -/
theorem oddChebyshevExpand_mem {n : ℕ} (c : Fin n → ℝ) :
    oddChebyshevExpand c ∈ oddPolySubmodule n := by
  rw [oddChebyshevExpand_def]
  exact Submodule.sum_mem _ fun j _ ↦ by
    rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, rfl⟩)

/-- `Polynomial.oddChebyshevExpand` is injective over `ℝ`. -/
theorem oddChebyshevExpand_injective (n : ℕ) :
    Function.Injective (oddChebyshevExpand (n := n)) := by
  intro c₁ c₂ h
  have hdiff : ∑ j : Fin n, (c₁ j - c₂ j) • Chebyshev.T ℝ (2 * j.val + 1 : ℕ) = 0 := by
    simp_rw [sub_smul, Finset.sum_sub_distrib, smul_eq_C_mul]; exact sub_eq_zero.mpr h
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_oddChebyshev n) (c₁ - c₂)
    (by simpa [Pi.sub_apply] using hdiff)
  ext j; exact sub_eq_zero.mp (hli j)

/-- Linear equivalence `(Fin n → ℝ) ≃ₗ[ℝ] oddPolySubmodule n` mapping coefficients `c` to
`oddChebyshevExpand c`. -/
noncomputable def oddChebyshevEquiv (n : ℕ) : (Fin n → ℝ) ≃ₗ[ℝ] oddPolySubmodule n :=
  LinearEquiv.ofBijective
    { toFun := fun c ↦ ⟨oddChebyshevExpand c, oddChebyshevExpand_mem c⟩
      map_add' := fun _ _ ↦ Subtype.ext <| by
        simp [oddChebyshevExpand_def, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ Subtype.ext <| by
        simp [oddChebyshevExpand_def, smul_eq_C_mul, Finset.smul_sum, mul_assoc] }
    ⟨fun _ _ h ↦ oddChebyshevExpand_injective n (congrArg Subtype.val h), fun ⟨p, hp⟩ ↦ by
      rw [oddPolySubmodule_def, Submodule.mem_span_range_iff_exists_fun] at hp
      obtain ⟨c, rfl⟩ := hp
      exact ⟨c, Subtype.ext <| by simp [oddChebyshevExpand_def, smul_eq_C_mul]⟩⟩

/-- Applying `Polynomial.oddChebyshevEquiv` yields `Polynomial.oddChebyshevExpand`. -/
@[simp, grind =]
theorem oddChebyshevEquiv_apply (n : ℕ) (c : Fin n → ℝ) :
    (oddChebyshevEquiv n c : ℝ[X]) = oddChebyshevExpand c := rfl

/-- Applying `Polynomial.oddChebyshevExpand` to `(oddChebyshevEquiv n).symm p` recovers `p.1`. -/
@[simp, grind =]
theorem oddChebyshevExpand_symm_oddChebyshevEquiv (n : ℕ) (p : oddPolySubmodule n) :
    oddChebyshevExpand ((oddChebyshevEquiv n).symm p) = p.val :=
  congrArg Subtype.val ((oddChebyshevEquiv n).apply_symm_apply p)

/-- Equivalence between `oddPolySubmodule n` (`1 ≤ n`) and `X * q.comp (X ^ 2)` for
`q ∈ Polynomial.degreeLE ℝ ((n - 1 : ℕ) : WithBot ℕ)`. -/
theorem mem_oddPolySubmodule_iff_exists_degreeLE {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} :
    p ∈ oddPolySubmodule n ↔
      ∃ q ∈ Polynomial.degreeLE ℝ ((n - 1 : ℕ) : WithBot ℕ), p = X * q.comp (X ^ 2) := by
  constructor
  · intro hp; rw [mem_oddPolySubmodule_iff_natDegree] at hp
    rcases hp with ⟨hp_odd, ⟨rfl, _⟩ | ⟨_, hdeg⟩⟩
    · omega
    · obtain ⟨r, rfl, _, hr_lt⟩ := exists_eq_X_mul_comp_sq_of_isOddPoly hp_odd
      refine ⟨r, Polynomial.mem_degreeLE.mpr ?_, rfl⟩
      by_cases hr0 : r = 0
      · rw [hr0, degree_zero]; exact bot_le
      · rw [degree_eq_natDegree hr0]
        exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt (hr_lt n (by omega)))
  · rintro ⟨q, hq, rfl⟩; rw [mem_oddPolySubmodule_iff_natDegree]
    refine ⟨isOddPoly_X_mul_comp_sq q, Or.inr ⟨hn, ?_⟩⟩
    by_cases hq0 : q = 0
    · rw [hq0, zero_comp, mul_zero, natDegree_zero]; omega
    · have hq_deg : q.natDegree ≤ n - 1 :=
        Nat.cast_le.mp (by rw [← degree_eq_natDegree hq0]; exact Polynomial.mem_degreeLE.mp hq)
      rw [natDegree_X_mul_comp_sq hq0]; omega

/-! ### Weighted Odd Chebyshev System and Full Row Rank -/

/-- The `K × n` weighted odd Chebyshev evaluation matrix with `(k, j)` entry
`lam k * (Chebyshev.T ℝ (2 * j + 1)).eval (lam k)`. -/
noncomputable def oddWeightedChebyshevMatrix {K : ℕ} (lam : Fin K → ℝ) (n : ℕ) :
    Matrix (Fin K) (Fin n) ℝ :=
  Matrix.of fun k j ↦ lam k * (Chebyshev.T ℝ (2 * j.val + 1 : ℕ)).eval (lam k)

/-- Definitional unfolding of `Polynomial.oddWeightedChebyshevMatrix`. -/
theorem oddWeightedChebyshevMatrix_def {K : ℕ} (lam : Fin K → ℝ) (n : ℕ) :
    oddWeightedChebyshevMatrix lam n =
      Matrix.of fun k j ↦ lam k * (Chebyshev.T ℝ (2 * j.val + 1 : ℕ)).eval (lam k) := rfl

/-- Entry formula for `Polynomial.oddWeightedChebyshevMatrix`. -/
@[simp, grind =]
theorem oddWeightedChebyshevMatrix_apply {K : ℕ} (lam : Fin K → ℝ) (n : ℕ)
    (k : Fin K) (j : Fin n) :
    oddWeightedChebyshevMatrix lam n k j =
      lam k * (Chebyshev.T ℝ (2 * j.val + 1 : ℕ)).eval (lam k) := rfl

/-- Matrix-vector action of `Polynomial.oddWeightedChebyshevMatrix`:
`(oddWeightedChebyshevMatrix lam n *ᵥ c) k = lam k * (oddChebyshevExpand c).eval (lam k)`. -/
theorem oddWeightedChebyshevMatrix_mulVec {K : ℕ} (lam : Fin K → ℝ) {n : ℕ}
    (c : Fin n → ℝ) (k : Fin K) :
    (oddWeightedChebyshevMatrix lam n *ᵥ c) k = lam k * (oddChebyshevExpand c).eval (lam k) := by
  simp only [Matrix.mulVec, dotProduct, oddWeightedChebyshevMatrix_apply,
    eval_oddChebyshevExpand, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Haar / Interpolation Full Row Rank Theorem**: for `K ≤ n` and pairwise distinct strictly
positive nodes `lam : Fin K → ℝ`, the transpose `(oddWeightedChebyshevMatrix lam n)ᵀ.mulVec` is
injective. -/
theorem injective_transpose_mulVec_oddWeightedChebyshevMatrix {K n : ℕ} {lam : Fin K → ℝ}
    (hKn : K ≤ n) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k) :
    Function.Injective (oddWeightedChebyshevMatrix lam n)ᵀ.mulVec := by
  intro u₁ u₂ hu; ext i
  have hzero : (oddWeightedChebyshevMatrix lam n)ᵀ *ᵥ (u₁ - u₂) = 0 := by
    rw [Matrix.mulVec_sub, hu, sub_self]
  have hKn1 : 1 ≤ n := Nat.one_le_of_lt (Nat.lt_of_lt_of_le i.isLt hKn)
  let lamSq : Fin K → ℝ := fun k ↦ (lam k) ^ 2
  have hsq_inj : Function.Injective lamSq := fun a b hab ↦ hlam_inj <| by
    nlinarith [(hlam_pos a).le, (hlam_pos b).le, sq_nonneg (lam a - lam b)]
  let r : ℝ[X] := Lagrange.basis Finset.univ lamSq i
  have hr_deg : r ∈ Polynomial.degreeLE ℝ ((n - 1 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.mem_degreeLE]
    by_cases hr0 : r = 0
    · rw [hr0, degree_zero]; exact bot_le
    · rw [degree_eq_natDegree hr0, Lagrange.natDegree_basis hsq_inj.injOn (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin]
      exact Nat.cast_le.mpr (Nat.sub_le_sub_right hKn 1)
  let p : ℝ[X] := X * r.comp (X ^ 2)
  have hp_mem : p ∈ oddPolySubmodule n :=
    (mem_oddPolySubmodule_iff_exists_degreeLE hKn1).mpr ⟨r, hr_deg, rfl⟩
  let c : Fin n → ℝ := (oddChebyshevEquiv n).symm ⟨p, hp_mem⟩
  have hc_eval : ∀ k : Fin K,
      (oddChebyshevExpand c).eval (lam k) = lam k * r.eval (lamSq k) := fun k ↦ by
    rw [oddChebyshevExpand_symm_oddChebyshevEquiv n ⟨p, hp_mem⟩]; simp [p, lamSq, eval_comp]
  have hdot : (u₁ - u₂) ⬝ᵥ (oddWeightedChebyshevMatrix lam n *ᵥ c) = 0 := by
    rw [← Matrix.dotProduct_transpose_mulVec, hzero, dotProduct_zero]
  have hsum : (u₁ - u₂) ⬝ᵥ (oddWeightedChebyshevMatrix lam n *ᵥ c) =
      (u₁ i - u₂ i) * (lam i) ^ 2 := by
    rw [dotProduct, Finset.sum_eq_single i]
    · rw [oddWeightedChebyshevMatrix_mulVec, hc_eval,
        Lagrange.eval_basis_self hsq_inj.injOn (Finset.mem_univ i), mul_one, Pi.sub_apply]; ring
    · intro k _ hki; rw [oddWeightedChebyshevMatrix_mulVec, hc_eval,
        Lagrange.eval_basis_of_ne hki.symm (Finset.mem_univ k), mul_zero, mul_zero, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum] at hdot
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdot).resolve_right (pow_ne_zero 2 (hlam_pos i).ne'))

/-- Under `K ≤ n` and distinct positive nodes `lam : Fin K → ℝ`, the `K × K` matrix
`M * Mᵀ` (for `M = oddWeightedChebyshevMatrix lam n`) is positive definite. -/
theorem posDef_oddWeightedChebyshevMatrix_mul_transpose {K n : ℕ} {lam : Fin K → ℝ}
    (hKn : K ≤ n) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k) :
    (oddWeightedChebyshevMatrix lam n * (oddWeightedChebyshevMatrix lam n)ᵀ).PosDef := by
  have hinj_vecMul : Function.Injective (oddWeightedChebyshevMatrix lam n).vecMul := fun u₁ u₂ hu ↦
    injective_transpose_mulVec_oddWeightedChebyshevMatrix hKn hlam_inj hlam_pos
      (by simpa [Matrix.mulVec_transpose] using hu)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.mul_conjTranspose_self (oddWeightedChebyshevMatrix lam n) hinj_vecMul

/-- Under `K ≤ n` and distinct positive nodes `lam`, `M * Mᵀ` is invertible (`IsUnit`). -/
theorem isUnit_oddWeightedChebyshevMatrix_mul_transpose {K n : ℕ} {lam : Fin K → ℝ}
    (hKn : K ≤ n) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k) :
    IsUnit (oddWeightedChebyshevMatrix lam n * (oddWeightedChebyshevMatrix lam n)ᵀ) :=
  (posDef_oddWeightedChebyshevMatrix_mul_transpose hKn hlam_inj hlam_pos).isUnit

/-- The right Moore--Penrose pseudoinverse `Mᵀ * (M * Mᵀ)⁻¹` of
`M = oddWeightedChebyshevMatrix lam n`. -/
noncomputable def oddWeightedChebyshevPseudoinv {K : ℕ} (lam : Fin K → ℝ) (n : ℕ) :
    Matrix (Fin n) (Fin K) ℝ :=
  (oddWeightedChebyshevMatrix lam n)ᵀ *
    (oddWeightedChebyshevMatrix lam n * (oddWeightedChebyshevMatrix lam n)ᵀ)⁻¹

/-- Definitional unfolding of `Polynomial.oddWeightedChebyshevPseudoinv`. -/
theorem oddWeightedChebyshevPseudoinv_def {K : ℕ} (lam : Fin K → ℝ) (n : ℕ) :
    oddWeightedChebyshevPseudoinv lam n = (oddWeightedChebyshevMatrix lam n)ᵀ *
      (oddWeightedChebyshevMatrix lam n * (oddWeightedChebyshevMatrix lam n)ᵀ)⁻¹ := rfl

/-- Right-inverse property: for `K ≤ n` and distinct positive nodes `lam`,
`c* = oddWeightedChebyshevPseudoinv lam n *ᵥ y` solves `M *ᵥ c* = y` for every `y`. -/
theorem oddWeightedChebyshevMatrix_mulVec_pseudoinv {K n : ℕ} {lam : Fin K → ℝ}
    (hKn : K ≤ n) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k)
    (y : Fin K → ℝ) :
    oddWeightedChebyshevMatrix lam n *ᵥ (oddWeightedChebyshevPseudoinv lam n *ᵥ y) = y := by
  let M := oddWeightedChebyshevMatrix lam n
  have hunit : IsUnit (M * Mᵀ).det := (Matrix.isUnit_iff_isUnit_det _).mp
    (isUnit_oddWeightedChebyshevMatrix_mul_transpose hKn hlam_inj hlam_pos)
  rw [oddWeightedChebyshevPseudoinv_def, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- For every `y : Fin K → ℝ` (`K ≤ n`, distinct positive nodes `lam`), there exists `c : Fin n → ℝ`
such that `oddWeightedChebyshevMatrix lam n *ᵥ c = y`. -/
theorem exists_oddWeightedChebyshevMatrix_mulVec_eq {K n : ℕ} {lam : Fin K → ℝ}
    (hKn : K ≤ n) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k)
    (y : Fin K → ℝ) :
    ∃ c : Fin n → ℝ, oddWeightedChebyshevMatrix lam n *ᵥ c = y :=
  ⟨oddWeightedChebyshevPseudoinv lam n *ᵥ y,
    oddWeightedChebyshevMatrix_mulVec_pseudoinv hKn hlam_inj hlam_pos y⟩

private lemma pythagoras_oddWeightedChebyshev {K n : ℕ} {lam : Fin K → ℝ}
    (hKn : K ≤ n) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k)
    (y : Fin K → ℝ) {c' : Fin n → ℝ}
    (hc' : oddWeightedChebyshevMatrix lam n *ᵥ c' = y) :
    let cStar := oddWeightedChebyshevPseudoinv lam n *ᵥ y
    ‖WithLp.toLp 2 c'‖ ^ 2 = ‖WithLp.toLp 2 cStar‖ ^ 2 + ‖WithLp.toLp 2 (c' - cStar)‖ ^ 2 := by
  intro cStar
  let M := oddWeightedChebyshevMatrix lam n; let v : Fin n → ℝ := c' - cStar
  have hv_ker : M *ᵥ v = 0 := by
    rw [Matrix.mulVec_sub, hc', oddWeightedChebyshevMatrix_mulVec_pseudoinv hKn hlam_inj hlam_pos y,
      sub_self]
  have hdot_ortho : v ⬝ᵥ cStar = 0 := by
    have hcStar_u : cStar = Mᵀ *ᵥ ((M * Mᵀ)⁻¹ *ᵥ y) := by
      dsimp [cStar, oddWeightedChebyshevPseudoinv]; rw [Matrix.mulVec_mulVec]
    rw [hcStar_u, Matrix.dotProduct_transpose_mulVec, hv_ker, dotProduct_zero]
  have hsq_sum : ∀ w : Fin n → ℝ, ‖WithLp.toLp 2 w‖ ^ 2 = ∑ j : Fin n, (w j) ^ 2 := fun w ↦
    EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 w)
  rw [hsq_sum c', hsq_sum cStar, hsq_sum v]
  have hdot_sum : ∑ j : Fin n, v j * cStar j = 0 := by simpa [dotProduct] using hdot_ortho
  calc ∑ j : Fin n, (c' j) ^ 2
      = ∑ j : Fin n, ((cStar j) ^ 2 + (v j) ^ 2 + 2 * (v j * cStar j)) :=
          Finset.sum_congr rfl fun j _ ↦ by dsimp [v]; ring
    _ = ∑ j : Fin n, (cStar j) ^ 2 + ∑ j : Fin n, (v j) ^ 2 + 2 * ∑ j : Fin n, (v j * cStar j) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ j : Fin n, (cStar j) ^ 2 + ∑ j : Fin n, (v j) ^ 2 := by rw [hdot_sum, mul_zero, add_zero]

/-- **Minimal-norm property of the pseudoinverse solution**: `oddWeightedChebyshevPseudoinv lam n
*ᵥ y` achieves the minimum Euclidean norm among all solutions to
`oddWeightedChebyshevMatrix lam n *ᵥ c' = y`. -/
theorem oddWeightedChebyshevMatrix_mulVec_pseudoinv_minNorm {K n : ℕ} {lam : Fin K → ℝ}
    (hKn : K ≤ n) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k)
    (y : Fin K → ℝ) {c' : Fin n → ℝ}
    (hc' : oddWeightedChebyshevMatrix lam n *ᵥ c' = y) :
    ‖WithLp.toLp 2 (oddWeightedChebyshevPseudoinv lam n *ᵥ y)‖ ≤ ‖WithLp.toLp 2 c'‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [pythagoras_oddWeightedChebyshev hKn hlam_inj hlam_pos y hc']
  linarith [sq_nonneg ‖WithLp.toLp 2 (c' - oddWeightedChebyshevPseudoinv lam n *ᵥ y)‖]

/-- **Minimal-norm uniqueness**: under `K ≤ n` and distinct positive nodes `lam`, for every
`y : Fin K → ℝ` there exists a unique coefficient vector `c* : Fin n → ℝ` solving
`oddWeightedChebyshevMatrix lam n *ᵥ c = y` of minimal Euclidean norm `‖WithLp.toLp 2 c‖`. -/
theorem existsUnique_minNorm_oddWeightedChebyshevMatrix_mulVec {K n : ℕ} {lam : Fin K → ℝ}
    (hKn : K ≤ n) (hlam_inj : Function.Injective lam) (hlam_pos : ∀ k, 0 < lam k)
    (y : Fin K → ℝ) :
    ∃! c : Fin n → ℝ,
      oddWeightedChebyshevMatrix lam n *ᵥ c = y ∧
        ∀ c' : Fin n → ℝ, oddWeightedChebyshevMatrix lam n *ᵥ c' = y →
          ‖WithLp.toLp 2 c‖ ≤ ‖WithLp.toLp 2 c'‖ := by
  let cStar : Fin n → ℝ := oddWeightedChebyshevPseudoinv lam n *ᵥ y
  have hcStar_eq := oddWeightedChebyshevMatrix_mulVec_pseudoinv hKn hlam_inj hlam_pos y
  refine ⟨cStar, ⟨hcStar_eq, fun c' hc' ↦
    oddWeightedChebyshevMatrix_mulVec_pseudoinv_minNorm hKn hlam_inj hlam_pos y hc'⟩,
    fun c ⟨hc_eq, hc_min⟩ ↦ ?_⟩
  have heq_norm : ‖WithLp.toLp 2 c‖ = ‖WithLp.toLp 2 cStar‖ := le_antisymm (hc_min cStar hcStar_eq)
    (oddWeightedChebyshevMatrix_mulVec_pseudoinv_minNorm hKn hlam_inj hlam_pos y hc_eq)
  have hdiff_sq : ‖WithLp.toLp 2 (c - cStar)‖ ^ 2 = 0 := by
    have h := pythagoras_oddWeightedChebyshev hKn hlam_inj hlam_pos y hc_eq
    change ‖WithLp.toLp 2 c‖ ^ 2 = ‖WithLp.toLp 2 cStar‖ ^ 2 + ‖WithLp.toLp 2 (c - cStar)‖ ^ 2 at h
    rw [heq_norm] at h; linarith
  ext j; exact sub_eq_zero.mp (congrFun (congrArg WithLp.ofLp
    (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))) j)

/-! ### Inverse-Weighted Odd-Polynomial Minimax on `[a, 1]` -/

/-- The weighted residual `x ↦ x * p(x) - 1` as a continuous function on `Set.Icc a 1`. -/
noncomputable def invWeightedResidualMap (a : ℝ) (p : ℝ[X]) : C(Set.Icc a 1, ℝ) :=
  (X * p - 1).toContinuousMapOn (Set.Icc a 1)

/-- Definitional unfolding of `Polynomial.invWeightedResidualMap`. -/
theorem invWeightedResidualMap_def (a : ℝ) (p : ℝ[X]) :
    invWeightedResidualMap a p = (X * p - 1).toContinuousMapOn (Set.Icc a 1) := rfl

/-- Pointwise evaluation of `Polynomial.invWeightedResidualMap`. -/
@[simp, grind =]
theorem invWeightedResidualMap_apply (a : ℝ) (p : ℝ[X]) (x : Set.Icc a 1) :
    invWeightedResidualMap a p x = (x : ℝ) * p.eval x.val - 1 := by
        simp [invWeightedResidualMap_def]

/-- Uniform error `sup_{x ∈ [a, 1]} |x * p(x) - 1|` of `p : ℝ[X]`. -/
noncomputable def invWeightedError (a : ℝ) (p : ℝ[X]) : ℝ := ‖invWeightedResidualMap a p‖

/-- Definitional unfolding of `Polynomial.invWeightedError`. -/
theorem invWeightedError_def (a : ℝ) (p : ℝ[X]) :
    invWeightedError a p = ‖invWeightedResidualMap a p‖ := rfl

/-- `Polynomial.invWeightedError` is nonnegative. -/
theorem invWeightedError_nonneg (a : ℝ) (p : ℝ[X]) : 0 ≤ invWeightedError a p := norm_nonneg _

/-- Best uniform inverse-weighted error `inf_{p ∈ oddPolySubmodule n} ‖x p(x) - 1‖_{[a, 1]}`. -/
noncomputable def invWeightedBestError (a : ℝ) (n : ℕ) : ℝ :=
  sInf (Set.range fun p : oddPolySubmodule n ↦ invWeightedError a p.val)

/-- Definitional unfolding of `Polynomial.invWeightedBestError`. -/
theorem invWeightedBestError_def (a : ℝ) (n : ℕ) :
    invWeightedBestError a n =
      sInf (Set.range fun p : oddPolySubmodule n ↦ invWeightedError a p.val) := rfl

/-- `Polynomial.invWeightedBestError` is nonnegative. -/
theorem invWeightedBestError_nonneg (a : ℝ) (n : ℕ) : 0 ≤ invWeightedBestError a n :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨p, rfl⟩; exact invWeightedError_nonneg a p.val)

/-- Any `p ∈ oddPolySubmodule n` bounds `invWeightedBestError a n` above by `invWeightedError a p`.
-/
theorem invWeightedBestError_le_of_mem {a : ℝ} {n : ℕ} {p : ℝ[X]} (hp : p ∈ oddPolySubmodule n) :
    invWeightedBestError a n ≤ invWeightedError a p :=
  csInf_le ⟨0, by rintro _ ⟨q, rfl⟩; exact invWeightedError_nonneg a q.val⟩ ⟨⟨p, hp⟩, rfl⟩

/-- **Existence of an inverse-weighted odd minimax polynomial**: for every `a : ℝ` and `n : ℕ`,
there exists `p ∈ oddPolySubmodule n` attaining `invWeightedBestError a n`. -/
theorem exists_oddInvBestApprox (a : ℝ) (n : ℕ) :
    ∃ p ∈ oddPolySubmodule n, invWeightedError a p = invWeightedBestError a n := by
  let φ : ℝ[X] →ₗ[ℝ] C(Set.Icc a 1, ℝ) :=
    { toFun := fun p ↦ (X * p).toContinuousMapOn (Set.Icc a 1)
      map_add' := fun p q ↦ by ext x; simp [mul_add]
      map_smul' := fun c p ↦ by ext x; simp }
  let V : Submodule ℝ C(Set.Icc a 1, ℝ) := (oddPolySubmodule n).map φ
  have hfin_odd : Module.Finite ℝ (oddPolySubmodule n) := Module.Finite.equiv (oddChebyshevEquiv n)
  have hfin_V : Module.Finite ℝ V := Module.Finite.map (oddPolySubmodule n) φ
  let f₀ : C(Set.Icc a 1, ℝ) := (1 : ℝ[X]).toContinuousMapOn (Set.Icc a 1)
  have hres_eq : ∀ p : ℝ[X], invWeightedResidualMap a p = φ p - f₀ := fun p ↦ by
    ext x; simp [invWeightedResidualMap_apply, φ, f₀]
  let K : Set V := Metric.closedBall 0 (2 * ‖f₀‖)
  obtain ⟨v₀, -, hv₀_min⟩ := (isCompact_closedBall (0 : V) (2 * ‖f₀‖)).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (by positivity)⟩
    (by fun_prop : ContinuousOn (fun v : V ↦ ‖v.val - f₀‖) K)
  have hv₀_le_norm : ‖v₀.val - f₀‖ ≤ ‖f₀‖ := by
    simpa using hv₀_min (Metric.mem_closedBall_self (by positivity) : (0 : V) ∈ K)
  have hv₀_all : ∀ v : V, ‖v₀.val - f₀‖ ≤ ‖v.val - f₀‖ := fun v ↦ by
    by_cases hv : v ∈ K
    · exact hv₀_min hv
    · have hv_gt : 2 * ‖f₀‖ < ‖v.val‖ := by
        simpa [K, Metric.mem_closedBall, dist_zero_right] using hv
      linarith [norm_sub_norm_le v.val f₀]
  obtain ⟨p, hp, hpv⟩ := Submodule.mem_map.mp v₀.property
  refine ⟨p, hp, le_antisymm
    (le_csInf (Set.range_nonempty _) ?_) (invWeightedBestError_le_of_mem hp)⟩
  rintro _ ⟨q, rfl⟩
  have hle := hv₀_all ⟨φ q.val, Submodule.mem_map_of_mem q.property⟩
  dsimp only; rwa [invWeightedError_def, invWeightedError_def, hres_eq p, hres_eq q.val, hpv]

/-- **Strict positivity of best inverse-weighted error**: for `a < 1` and any `n : ℕ`,
`0 < invWeightedBestError a n`. -/
theorem invWeightedBestError_pos {a : ℝ} (ha1 : a < 1) (n : ℕ) :
    0 < invWeightedBestError a n := by
  obtain ⟨p, _, hp_err⟩ := exists_oddInvBestApprox a n; rw [← hp_err]
  refine lt_of_le_of_ne (invWeightedError_nonneg a p) fun h0 ↦ ?_
  have hzero : invWeightedResidualMap a p = 0 := norm_eq_zero.mp h0.symm
  have hinf : {x : ℝ | (X * p - 1).eval x = (0 : ℝ[X]).eval x}.Infinite :=
    (Set.Icc_infinite ha1).mono fun x hx ↦ by
      have h := DFunLike.congr_fun hzero ⟨x, hx⟩
      rw [invWeightedResidualMap_apply] at h; simpa using h
  have hev0 := congrArg (fun q : ℝ[X] ↦ q.eval 0) (eq_of_infinite_eval_eq (X * p - 1) 0 hinf)
  simp at hev0

/-- Weighted alternating equioscillation of `x ↦ x * p(x) - 1` at `m` strictly increasing nodes
in `Set.Icc a b` with amplitude `‖(X * p - 1)|_{[a, b]}‖`. -/
def IsWeightedEquioscillatingOn (a b : ℝ) (m : ℕ) (p : ℝ[X]) : Prop :=
  ∃ (t : Fin m → ℝ) (_ht : ∀ k, t k ∈ Set.Icc a b) (σ : ℝ),
    StrictMono t ∧ (σ = 1 ∨ σ = -1) ∧
      ∀ k : Fin m,
        σ * (-1) ^ (k : ℕ) * (t k * p.eval (t k) - 1) =
          ‖(X * p - 1).toContinuousMapOn (Set.Icc a b)‖

/-- Definitional unfolding of `Polynomial.IsWeightedEquioscillatingOn`. -/
theorem isWeightedEquioscillatingOn_def (a b : ℝ) (m : ℕ) (p : ℝ[X]) :
    IsWeightedEquioscillatingOn a b m p ↔
      ∃ (t : Fin m → ℝ) (_ht : ∀ k, t k ∈ Set.Icc a b) (σ : ℝ),
        StrictMono t ∧ (σ = 1 ∨ σ = -1) ∧
          ∀ k : Fin m,
            σ * (-1) ^ (k : ℕ) * (t k * p.eval (t k) - 1) =
              ‖(X * p - 1).toContinuousMapOn (Set.Icc a b)‖ := Iff.rfl

/-- Characterization of `Polynomial.IsWeightedEquioscillatingOn`. -/
@[simp, grind =]
theorem isWeightedEquioscillatingOn_iff {a b : ℝ} {m : ℕ} {p : ℝ[X]} :
    IsWeightedEquioscillatingOn a b m p ↔
      ∃ (t : Fin m → ℝ) (_ht : ∀ k, t k ∈ Set.Icc a b) (σ : ℝ),
        StrictMono t ∧ (σ = 1 ∨ σ = -1) ∧
          ∀ k : Fin m,
            σ * (-1) ^ (k : ℕ) * (t k * p.eval (t k) - 1) =
              ‖(X * p - 1).toContinuousMapOn (Set.Icc a b)‖ := Iff.rfl

private lemma abs_sign_negOnePow {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    |σ * (-1) ^ k| = 1 := by rcases hσ with rfl | rfl <;> simp

private lemma sign_negOnePow_sq {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    (σ * (-1) ^ k) ^ 2 = 1 := by rw [← sq_abs, abs_sign_negOnePow hσ k, one_pow]

private lemma sign_negOnePow_cases {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    σ * (-1) ^ k = 1 ∨ σ * (-1) ^ k = -1 := by
  rcases hσ with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h]

private lemma sign_negOnePow_ne_zero {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    σ * (-1) ^ k ≠ 0 := by rcases sign_negOnePow_cases hσ k with h | h <;> rw [h] <;> norm_num

private lemma sign_negOnePow_mul_eq_abs {σ y : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ)
    (hpos : 0 < σ * (-1) ^ k * y) : σ * (-1) ^ k * y = |y| := by
  rw [← abs_of_pos hpos, abs_mul, abs_sign_negOnePow hσ k, one_mul]

private lemma invWeightedError_eq_norm_sq_interval {a : ℝ} (ha0 : 0 < a)
    {p q : ℝ[X]} (hpq : p = X * q.comp (X ^ 2)) :
    invWeightedError a p = ‖(X * q - 1).toContinuousMapOn (Set.Icc (a ^ 2) 1)‖ := by
  have hcomp : ∀ x : ℝ, (X * p - 1).eval x = (X * q - 1).eval (x ^ 2) := fun x ↦ by
    rw [hpq]; simp [eval_comp]; ring
  refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun u ↦ ?_)
  · have hxsq : x.val ^ 2 ∈ Set.Icc (a ^ 2) 1 :=
      ⟨by nlinarith [ha0.le, x.property.1], by nlinarith [ha0.le.trans x.property.1, x.property.2]⟩
    have hle := ContinuousMap.norm_coe_le_norm
      ((X * q - 1).toContinuousMapOn (Set.Icc (a ^ 2) 1)) ⟨x.val ^ 2, hxsq⟩
    have hval : x.val * p.eval x.val - 1 = x.val ^ 2 * q.eval (x.val ^ 2) - 1 := by
      have h := hcomp x.val; simpa using h
    rw [Real.norm_eq_abs, invWeightedResidualMap_apply, hval]; simpa [Real.norm_eq_abs] using hle
  · have husqrt : Real.sqrt u.val ∈ Set.Icc a 1 :=
      ⟨(Real.sqrt_sq ha0.le).symm.trans_le (Real.sqrt_le_sqrt u.property.1),
        (Real.sqrt_le_sqrt u.property.2).trans_eq Real.sqrt_one⟩
    have hle := ContinuousMap.norm_coe_le_norm
        (invWeightedResidualMap a p) ⟨Real.sqrt u.val, husqrt⟩
    have hval : Real.sqrt u.val * p.eval (Real.sqrt u.val) - 1 = u.val * q.eval u.val - 1 := by
      have h := hcomp (Real.sqrt u.val)
      rw [Real.sq_sqrt ((sq_nonneg a).trans u.property.1)] at h; simpa using h
    rw [invWeightedResidualMap_apply, hval, Real.norm_eq_abs] at hle
    simpa [Real.norm_eq_abs, invWeightedError_def] using hle

private lemma exists_alt_blocks :
    ∀ (N : ℕ) (τ : ℕ → ℝ), (∀ j < N, τ j = 0 ∨ τ j = 1 ∨ τ j = -1) → (∃ j < N, τ j ≠ 0) →
      (∀ j, j + 1 < N → τ j ≠ 0 → τ (j + 1) ≠ 0 → τ j = τ (j + 1)) →
      ∃ (m : ℕ) (σ : ℝ) (rep : Fin (m + 1) → ℕ) (sep : Fin m → ℕ),
        (σ = 1 ∨ σ = -1) ∧ StrictMono rep ∧
        (∀ q : Fin (m + 1), rep q < N ∧ τ (rep q) = σ * (-1) ^ (q : ℕ)) ∧
        (∀ q : Fin m, sep q + 1 < N ∧ τ (sep q + 1) = 0) ∧
        (∀ j < N, τ j ≠ 0 → ∃ k : Fin (m + 1), τ j = σ * (-1) ^ (k : ℕ) ∧
          (∀ q : Fin m, (q : ℕ) < (k : ℕ) → sep q + 1 < j) ∧
          (∀ q : Fin m, (k : ℕ) ≤ (q : ℕ) → j ≤ sep q)) := by
  intro N
  induction N with
  | zero => rintro τ - ⟨j, hj, -⟩ -; exact absurd hj (Nat.not_lt_zero j)
  | succ N ih =>
      intro τ hτ hne hadj
      by_cases hprev : ∃ j < N, τ j ≠ 0
      · obtain ⟨m, σ, rep, sep, hσ, hrep_mono, hrep, hsep, hcov⟩ :=
          ih τ (fun j hj ↦ hτ j (Nat.lt_succ_of_lt hj)) hprev
            (fun j hj ↦ hadj j (Nat.lt_succ_of_lt hj))
        by_cases hkeep : τ N = 0 ∨ τ N = σ * (-1) ^ m
        · refine ⟨m, σ, rep, sep, hσ, hrep_mono,
            fun q ↦ ⟨Nat.lt_succ_of_lt (hrep q).1, (hrep q).2⟩,
            fun q ↦ ⟨Nat.lt_succ_of_lt (hsep q).1, (hsep q).2⟩, fun j hj hτj ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
          · exact hcov j hjN hτj
          · exact ⟨Fin.last m, by simpa using hkeep.resolve_left hτj, fun q _ ↦ (hsep q).1,
              fun q hle ↦ absurd (lt_of_lt_of_le q.isLt (by simpa using hle)) (lt_irrefl _)⟩
        · push Not at hkeep
          have hN_pos : 0 < N := by rcases hprev with ⟨j, hj, _⟩; exact Nat.zero_lt_of_lt hj
          have hprev_zero : τ (N - 1) = 0 := by
            by_contra hprev_ne
            obtain ⟨k, hk_sign, _, hk_le⟩ :=
              hcov (N - 1) (Nat.sub_lt hN_pos zero_lt_one) hprev_ne
            have hk_last : k = Fin.last m := by
              by_contra hk_ne
              have hk_lt : (k : ℕ) < m := lt_of_le_of_ne (Fin.is_le k) fun h ↦ hk_ne (Fin.ext h)
              have hle1 := hk_le ⟨k, hk_lt⟩ le_rfl; have hlt1 := (hsep ⟨k, hk_lt⟩).1; omega
            have heq_adj : τ (N - 1) = τ N := by
              have hN1 : τ (N - 1 + 1) ≠ 0 := by simpa [Nat.sub_add_cancel hN_pos] using hkeep.1
              simpa [Nat.sub_add_cancel hN_pos] using hadj (N - 1) (by omega) hprev_ne hN1
            rw [heq_adj, hk_last] at hk_sign; exact hkeep.2 (by simpa using hk_sign)
          have hN_opp : τ N = σ * (-1) ^ (m + 1) := by
            rcases (hτ N (Nat.lt_succ_self N)).resolve_left hkeep.1 with h1 | h1 <;>
              rcases sign_negOnePow_cases hσ m with h2 | h2
            · exact absurd (h1.trans h2.symm) hkeep.2
            · rw [pow_succ, ← mul_assoc, h2, h1]; norm_num
            · rw [pow_succ, ← mul_assoc, h2, h1]; norm_num
            · exact absurd (h1.trans h2.symm) hkeep.2
          have hN_ge2 : 2 ≤ N := by
            rcases hprev with ⟨j, hj, hτj⟩
            by_contra hlt2; exact hτj (by rwa [show j = N - 1 by omega])
          refine ⟨m + 1, σ, Fin.snoc rep N, Fin.snoc sep (N - 2), hσ, fun a b hab ↦ ?_,
            fun q ↦ ?_, fun q ↦ ?_, fun j hj hτj ↦ ?_⟩
          · rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
            · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
              · simpa using hrep_mono (Fin.castSucc_lt_castSucc_iff.mp hab)
              · simpa using (hrep a').1
            · exact absurd hab (not_lt_of_ge (Fin.le_last b))
          · rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
            · simpa [Fin.val_castSucc] using And.intro (Nat.lt_succ_of_lt (hrep q').1) (hrep q').2
            · simpa using And.intro (Nat.lt_succ_self N) hN_opp
          · rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
            · simpa using And.intro (Nat.lt_succ_of_lt (hsep q').1) (hsep q').2
            · simp only [Fin.snoc_last]; exact ⟨by omega, by rwa [show N - 2 + 1 = N - 1 by omega]⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
            · have hj_lt_N1 : j < N - 1 := by
                by_contra hge; exact hτj (by rwa [show j = N - 1 by omega])
              obtain ⟨k, hk_sign, hk_gt, hk_le⟩ := hcov j hjN hτj
              refine ⟨k.castSucc, by simpa [Fin.val_castSucc] using hk_sign,
                fun q hq ↦ ?_, fun q hq ↦ ?_⟩
              · rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
                · simpa using hk_gt q' (by simpa [Fin.val_castSucc] using hq)
                · simp only [Fin.val_last, Fin.val_castSucc] at hq
                  exact absurd (lt_of_le_of_lt (Fin.is_le k) hq) (lt_irrefl _)
              · rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
                · simpa using hk_le q' (by simpa [Fin.val_castSucc] using hq)
                · simp only [Fin.snoc_last]; omega
            · refine ⟨Fin.last (m + 1), by simpa using hN_opp, fun q _ ↦ ?_, fun q hq ↦ ?_⟩
              · rcases Fin.eq_castSucc_or_eq_last q with ⟨q', rfl⟩ | rfl
                · simpa using (hsep q').1
                · simp only [Fin.snoc_last]; omega
              · simp only [Fin.val_last] at hq
                exact absurd (lt_of_lt_of_le q.isLt hq) (lt_irrefl _)
      · push Not at hprev
        have hlast_ne : τ N ≠ 0 := by
          rcases hne with ⟨j, hj, hτj⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
          · exact absurd (hprev j hjN) hτj
          · exact hτj
        refine ⟨0, τ N, fun _ ↦ N, Fin.elim0, (hτ N (Nat.lt_succ_self N)).resolve_left hlast_ne,
          fun a b hab ↦ by omega, fun q ↦ by rw [show (q : ℕ) = 0 by omega]; simp,
          fun q ↦ q.elim0, fun j hj hτj ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
        · exact absurd (hprev j hjN) hτj
        · exact ⟨0, by simp, fun q ↦ q.elim0, fun q ↦ q.elim0⟩

private lemma sign_and_bound_prod_sep {m : ℕ} {σ δ u : ℝ} (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ)
    {z : Fin m → ℝ} {k : Fin (m + 1)}
    (hlt : ∀ q : Fin m, (q : ℕ) < (k : ℕ) → δ ≤ u - z q)
    (hgt : ∀ q : Fin m, (k : ℕ) ≤ (q : ℕ) → δ ≤ z q - u) :
    0 < σ * (-1) ^ (k : ℕ) * (σ * ∏ q : Fin m, (z q - u)) ∧
      δ ^ m ≤ |σ * ∏ q : Fin m, (z q - u)| := by
  have habs_σ : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  refine ⟨?_, ?_⟩
  · let S₁ : Finset (Fin m) := Finset.univ.filter fun q : Fin m ↦ (q : ℕ) < (k : ℕ)
    let S₂ : Finset (Fin m) := Finset.univ.filter fun q : Fin m ↦ ¬ ((q : ℕ) < (k : ℕ))
    have hcard : S₁.card = (k : ℕ) := by
      have heq : S₁ = Finset.univ.map (Fin.castLEEmb (Fin.is_le k)) := by
        ext q; simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.castLEEmb_apply]
        exact ⟨fun hq ↦ ⟨⟨q.val, hq⟩, rfl⟩, by rintro ⟨i, rfl⟩; exact i.isLt⟩
      rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hprod1 : 0 < ∏ q ∈ S₁, -(z q - u) :=
      Finset.prod_pos fun q hq ↦ by linarith [hlt q (Finset.mem_filter.mp hq).2]
    have hprod2 : 0 < ∏ q ∈ S₂, (z q - u) :=
      Finset.prod_pos fun q hq ↦ by linarith [hgt q (Nat.le_of_not_lt (Finset.mem_filter.mp hq).2)]
    have hprod_split : (∏ q : Fin m, (z q - u)) =
        (-1) ^ (k : ℕ) * ((∏ q ∈ S₁, -(z q - u)) * ∏ q ∈ S₂, (z q - u)) := by
      rw [← Finset.filter_union_filter_not_eq (fun q : Fin m ↦ (q : ℕ) < (k : ℕ)) Finset.univ,
        Finset.prod_union (Finset.disjoint_filter_filter_not _ _ _)]
      have hS1 : (∏ q ∈ S₁, (z q - u)) = (-1) ^ (k : ℕ) * ∏ q ∈ S₁, -(z q - u) := by
        have htmp : (∏ q ∈ S₁, (z q - u)) = ∏ q ∈ S₁, (-1 : ℝ) * -(z q - u) :=
          Finset.prod_congr rfl fun q _ ↦ by ring
        rw [htmp, Finset.prod_mul_distrib, Finset.prod_const, hcard]
      change (∏ q ∈ S₁, (z q - u)) * (∏ q ∈ S₂, (z q - u)) = _; rw [hS1, mul_assoc]
    rw [show σ * (-1) ^ (k : ℕ) * (σ * ∏ q : Fin m, (z q - u)) = (σ * (-1) ^ (k : ℕ)) ^ 2 *
        ((∏ q ∈ S₁, -(z q - u)) * ∏ q ∈ S₂, (z q - u)) by rw [hprod_split]; ring,
      sign_negOnePow_sq hσ k, one_mul]
    exact mul_pos hprod1 hprod2
  · rw [abs_mul, habs_σ, one_mul, Finset.abs_prod]
    calc δ ^ m = ∏ _q : Fin m, δ := by simp
      _ ≤ ∏ q : Fin m, |z q - u| := by
          gcongr with q
          by_cases hqk : (q : ℕ) < (k : ℕ)
          · rw [abs_sub_comm]; exact (hlt q hqk).trans (le_abs_self _)
          · exact (hgt q (Nat.le_of_not_lt hqk)).trans (le_abs_self _)

private lemma exists_subinterval_mem {A B : ℝ} (hAB : A < B) {N : ℕ} (hN : 0 < N)
    {u : ℝ} (hu : u ∈ Set.Icc A B) :
    ∃ j < N, u ∈ Set.Icc (A + (j : ℝ) / N * (B - A)) (A + ((j + 1 : ℕ) : ℝ) / N * (B - A)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hba : 0 < B - A := sub_pos.mpr hAB
  by_cases hub : u = B
  · refine ⟨N - 1, Nat.sub_lt hN zero_lt_one, ?_, ?_⟩
    · have hle : ((N - 1 : ℕ) : ℝ) / N ≤ 1 :=
        (div_le_one hN_pos).mpr (by exact_mod_cast Nat.sub_le N 1)
      rw [hub]; nlinarith
    · rw [hub, show N - 1 + 1 = N by omega, div_self hN_pos.ne']; linarith
  · set t : ℝ := (u - A) / (B - A) * N
    let j : ℕ := ⌊t⌋₊
    have hj_le : (j : ℝ) ≤ t := Nat.floor_le (by have := sub_nonneg.mpr hu.1; positivity)
    have ht_lt : t < (j : ℝ) + 1 := Nat.lt_floor_add_one t
    have ht_lt_N : t < N := by
      simpa [t] using mul_lt_mul_of_pos_right
        ((div_lt_one hba).mpr (by linarith [lt_of_le_of_ne hu.2 hub])) hN_pos
    refine ⟨j, by exact_mod_cast hj_le.trans_lt ht_lt_N, ?_, ?_⟩
    · have h1 : (j : ℝ) / N ≤ (u - A) / (B - A) := (div_le_iff₀ hN_pos).mpr hj_le
      linarith [(le_div_iff₀ hba).mp h1]
    · have h2 : (u - A) / (B - A) ≤ ((j + 1 : ℕ) : ℝ) / N :=
        (le_div_iff₀ hN_pos).mpr (by push_cast; exact ht_lt.le)
      linarith [(div_le_iff₀ hba).mp h2]

private lemma sq_strictMono_of_pos {m : ℕ} {t : Fin m → ℝ}
    (ht_pos : ∀ k, 0 ≤ t k) (ht_mono : StrictMono t) :
    StrictMono (fun k ↦ (t k) ^ 2) := fun i j hij ↦ by
  have hi := ht_pos i; have hj := ht_pos j; nlinarith [ht_mono hij]

private lemma isWeightedEquioscillatingOn_of_optimal {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hp : p ∈ oddPolySubmodule n)
    (hopt : invWeightedError a p = invWeightedBestError a n) :
    IsWeightedEquioscillatingOn a 1 (n + 1) p := by
  classical
  obtain ⟨q, hq_deg, hpq⟩ := (mem_oddPolySubmodule_iff_exists_degreeLE hn).mp hp
  let A : ℝ := a ^ 2
  have hA_pos : 0 < A := sq_pos_of_pos ha0
  have hA1 : A < 1 := by dsimp [A]; nlinarith
  let r : C(Set.Icc A 1, ℝ) := (X * q - 1).toContinuousMapOn (Set.Icc A 1)
  have hE_eq : invWeightedError a p = ‖r‖ := invWeightedError_eq_norm_sq_interval ha0 hpq
  have hE_pos : 0 < ‖r‖ := hE_eq ▸ hopt ▸ invWeightedBestError_pos ha1 n
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous r.continuous) (‖r‖ / 2) (half_pos hE_pos)
  let N : ℕ := ⌊(1 - A) / δ₀⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hmesh_lt : (1 - A) / N < δ₀ := (div_lt_iff₀ hN_real_pos).mpr
    (((div_lt_iff₀ hδ₀_pos).mp (by simpa [N] using Nat.lt_floor_add_one ((1 - A) / δ₀))).trans_eq
      (mul_comm _ _))
  let y : ℕ → ℝ := fun j ↦ A + (j : ℝ) / N * (1 - A)
  let I_set : ℕ → Set ℝ := fun j ↦ Set.Icc (y j) (y (j + 1))
  have hy_mono : StrictMono y := fun i j hij ↦ by
    have h1A : 0 < 1 - A := sub_pos.mpr hA1
    nlinarith [div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hN_real_pos]
  have hI_osc : ∀ {j : ℕ} {u v : Set.Icc A 1},
      u.val ∈ I_set j → v.val ∈ I_set j → |r u - r v| < ‖r‖ / 2 := fun {j u v} hu hv ↦ by
    have hdist : dist u v < δ₀ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have hlen : y (j + 1) - y j = (1 - A) / N := by
        simp only [y, Nat.cast_add, Nat.cast_one]; ring
      exact (abs_sub_le_iff.mpr ⟨by linarith [hu.1, hu.2, hv.1, hv.2],
        by linarith [hu.1, hu.2, hv.1, hv.2]⟩).trans_lt (hlen ▸ hmesh_lt)
    simpa [Real.dist_eq] using hδ₀ hdist
  let posAtt : ℕ → Prop := fun j ↦ j < N ∧ ∃ u : Set.Icc A 1, u.val ∈ I_set j ∧ r u = ‖r‖
  let negAtt : ℕ → Prop := fun j ↦ j < N ∧ ∃ u : Set.Icc A 1, u.val ∈ I_set j ∧ r u = -‖r‖
  have hnot_both : ∀ j, ¬ (posAtt j ∧ negAtt j) := fun j ⟨⟨_, u, hu, hru⟩, ⟨_, v, hv, hrv⟩⟩ ↦ by
    have hosc := hI_osc hu hv
    rw [hru, hrv, show ‖r‖ - -‖r‖ = 2 * ‖r‖ by ring, abs_of_pos (by linarith)] at hosc; linarith
  let τ : ℕ → ℝ := fun j ↦ if posAtt j then 1 else if negAtt j then -1 else 0
  have hτ_ne : ∃ j < N, τ j ≠ 0 := by
    obtain ⟨t₀, -, ht₀_max⟩ := isCompact_univ.exists_isMaxOn
      ⟨⟨A, Set.left_mem_Icc.mpr hA1.le⟩, trivial⟩ (continuous_abs.comp r.continuous).continuousOn
    have ht₀_abs : |r t₀| = ‖r‖ := le_antisymm
      (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm r t₀)
      ((ContinuousMap.norm_le r (abs_nonneg (r t₀))).mpr fun t ↦ by
        simpa [Real.norm_eq_abs] using ht₀_max (Set.mem_univ t))
    obtain ⟨j, hj, hj_mem⟩ := exists_subinterval_mem hA1 hN_pos t₀.property
    refine ⟨j, hj, ?_⟩
    rcases abs_eq hE_pos.le |>.mp ht₀_abs with hpos | hneg
    · simp [τ, show posAtt j from ⟨hj, t₀, hj_mem, hpos⟩]
    · have hnj : negAtt j := ⟨hj, t₀, hj_mem, hneg⟩
      simp [τ, show ¬ posAtt j from fun hpj ↦ hnot_both j ⟨hpj, hnj⟩, hnj]
  have hτ_adj : ∀ j, j + 1 < N → τ j ≠ 0 → τ (j + 1) ≠ 0 → τ j = τ (j + 1) := by
    intro j hj1 hne1 hne2
    have hj : j < N := Nat.lt_of_succ_lt hj1
    have hmid_mem : y (j + 1) ∈ Set.Icc A 1 := by
      have h1A : 0 ≤ 1 - A := sub_nonneg.mpr hA1.le
      have hj1_le : ((j + 1 : ℕ) : ℝ) / N ≤ 1 := by rw [div_le_one hN_real_pos]; exact_mod_cast hj
      exact ⟨by dsimp [y]; linarith [show 0 ≤ ((j + 1 : ℕ) : ℝ) / N * (1 - A) by positivity],
        by dsimp [y]; nlinarith⟩
    let mid : Set.Icc A 1 := ⟨y (j + 1), hmid_mem⟩
    have hmid_L : mid.val ∈ I_set j := ⟨(hy_mono (Nat.lt_succ_self j)).le, le_rfl⟩
    have hmid_R : mid.val ∈ I_set (j + 1) := ⟨le_rfl, (hy_mono (Nat.lt_succ_self (j + 1))).le⟩
    have hpm : ∀ {i}, mid.val ∈ I_set i → posAtt i → 0 < r mid := fun hmid ⟨_, u, hu, hru⟩ ↦ by
      have hosc := hI_osc hu hmid; rw [hru] at hosc; linarith [(abs_lt.mp hosc).2]
    have hnm : ∀ {i}, mid.val ∈ I_set i → negAtt i → r mid < 0 := fun hmid ⟨_, u, hu, hru⟩ ↦ by
      have hosc := hI_osc hu hmid; rw [hru] at hosc; linarith [(abs_lt.mp hosc).1]
    by_cases hp1 : posAtt j
    · by_cases hp2 : posAtt (j + 1); · simp [τ, hp1, hp2]
      by_cases hn2 : negAtt (j + 1); · linarith [hpm hmid_L hp1, hnm hmid_R hn2]
      exact absurd (by simp [τ, hp2, hn2]) hne2
    · by_cases hn1 : negAtt j
      · by_cases hp2 : posAtt (j + 1); · linarith [hnm hmid_L hn1, hpm hmid_R hp2]
        by_cases hn2 : negAtt (j + 1); · simp [τ, hp1, hn1, hp2, hn2]
        exact absurd (by simp [τ, hp2, hn2]) hne2
      · exact absurd (by simp [τ, hp1, hn1]) hne1
  obtain ⟨m, σ, rep, sep, hσ, hrep_mono, hrep, _, hcov⟩ := exists_alt_blocks N
    τ (fun j _ ↦ by simp only [τ]; split_ifs <;> simp) hτ_ne hτ_adj
  by_cases hmn : n ≤ m
  · have hex_pt : ∀ k : Fin (n + 1),
        ∃ u : Set.Icc A 1, u.val ∈ I_set (rep ⟨k.val, k.isLt.trans_le (Nat.succ_le_succ hmn)⟩) ∧
          r u = σ * (-1) ^ (k : ℕ) * ‖r‖ := fun k ↦ by
      let k' : Fin (m + 1) := ⟨k.val, k.isLt.trans_le (Nat.succ_le_succ hmn)⟩
      rcases sign_negOnePow_cases hσ k with h1 | hm1
      · have hτ1 : τ (rep k') = 1 := by simpa [k', h1] using (hrep k').2
        have hpj : posAtt (rep k') := by
          by_contra hnp; simp only [τ, hnp, ↓reduceIte] at hτ1; split_ifs at hτ1 <;> norm_num at hτ1
        obtain ⟨_, u, hu, hru⟩ := hpj; exact ⟨u, hu, by rw [hru, h1, one_mul]⟩
      · have hτm1 : τ (rep k') = -1 := by simpa [k', hm1] using (hrep k').2
        have hnj : negAtt (rep k') := by
          by_contra hnn; simp only [τ, hnn, ↓reduceIte] at hτm1
          split_ifs at hτm1 <;> norm_num at hτm1
        obtain ⟨_, u, hu, hru⟩ := hnj; exact ⟨u, hu, by rw [hru, hm1, neg_one_mul]⟩
    choose u hu_mem hu_val using hex_pt
    have hu_mono : StrictMono (fun k : Fin (n + 1) ↦ (u k).val) :=
      Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
        let k0 : Fin (m + 1) := ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.le_succ_of_le hmn)⟩
        let k1 : Fin (m + 1) := ⟨k.val + 1, Nat.succ_lt_succ (Nat.lt_of_lt_of_le k.isLt hmn)⟩
        have hne_succ : rep k0 + 1 ≠ rep k1 := fun heq ↦ by
          have heq_τ := hτ_adj (rep k0) (heq ▸ (hrep k1).1)
            ((hrep k0).2 ▸ sign_negOnePow_ne_zero hσ k0)
            (heq ▸ (hrep k1).2 ▸ sign_negOnePow_ne_zero hσ k1)
          rw [heq, (hrep k0).2, (hrep k1).2] at heq_τ
          change σ * (-1) ^ k.val = σ * (-1) ^ (k.val + 1) at heq_τ
          rw [pow_succ] at heq_τ; exact sign_negOnePow_ne_zero hσ k.val (by linarith)
        have hlt_rep :=
            lt_of_le_of_ne (hrep_mono (Fin.lt_def.mpr (Nat.lt_succ_self k.val))) hne_succ
        exact ((hu_mem k.castSucc).2.trans_lt (hy_mono hlt_rep)).trans_le (hu_mem k.succ).1
    let t : Fin (n + 1) → ℝ := fun k ↦ Real.sqrt (u k).val
    refine ⟨t, fun k ↦ ⟨(Real.sqrt_sq ha0.le).symm.trans_le (Real.sqrt_le_sqrt (u k).property.1),
        (Real.sqrt_le_sqrt (u k).property.2).trans_eq Real.sqrt_one⟩, σ,
      fun i j hij ↦ Real.sqrt_lt_sqrt (hA_pos.le.trans (u i).property.1)
          (hu_mono hij), hσ, fun k ↦ ?_⟩
    have hsq : t k ^ 2 = (u k).val := Real.sq_sqrt (hA_pos.le.trans (u k).property.1)
    have hval_t : t k * p.eval (t k) - 1 = r (u k) := by
      have hr_u : r (u k) = (u k).val * q.eval (u k).val - 1 := by simp [r]
      rw [hpq, hr_u, ← hsq]; simp only [eval_mul, eval_X, eval_comp, eval_pow]; ring
    change _ = invWeightedError a p
    rw [hval_t, hu_val k, hE_eq,
      show σ * (-1) ^ (k : ℕ) * (σ * (-1) ^ (k : ℕ) * ‖r‖) =
        (σ * (-1) ^ (k : ℕ)) ^ 2 * ‖r‖ by ring, sign_negOnePow_sq hσ k, one_mul]
  · push Not at hmn
    let z : Fin m → ℝ := fun j ↦ (y (sep j + 1) + y (sep j + 2)) / 2
    let δ : ℝ := (1 - A) / (2 * N)
    let K₀ : Set (Set.Icc A 1) :=
      ⋃ j ∈ Finset.filter (fun j ↦ τ j = 0) (Finset.range N), {u : Set.Icc A 1 | u.val ∈ I_set j}
    have hK₀_lt_E : ∀ u ∈ K₀, |r u| < ‖r‖ := fun u hu ↦ by
      simp only [K₀, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range] at hu
      rcases hu with ⟨j, ⟨hj, hτ0⟩, hu_mem⟩
      refine lt_of_le_of_ne (by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm r u)
        fun heq ↦ ?_
      rcases abs_eq hE_pos.le |>.mp heq with hpos | hneg
      · simp [τ, show posAtt j from ⟨hj, u, hu_mem, hpos⟩] at hτ0
      · have hnj : negAtt j := ⟨hj, u, hu_mem, hneg⟩
        simp [τ, show ¬ posAtt j from fun hpj ↦ hnot_both j ⟨hpj, hnj⟩, hnj] at hτ0
    obtain ⟨M₀, hM₀_nonneg, hM₀_lt, hM₀_bound⟩ :
        ∃ M₀ : ℝ, 0 ≤ M₀ ∧ M₀ < ‖r‖ ∧ ∀ u ∈ K₀, |r u| ≤ M₀ := by
      by_cases hK₀_ne : K₀.Nonempty
      · have hK₀_c : IsCompact K₀ :=
          (isClosed_biUnion_finset fun _ _ ↦ isClosed_Icc.preimage continuous_subtypeVal).isCompact
        obtain ⟨u_max, hu_max_mem, hu_max⟩ :=
          hK₀_c.exists_isMaxOn hK₀_ne (continuous_abs.comp r.continuous).continuousOn
        exact ⟨|r u_max|, abs_nonneg _, hK₀_lt_E u_max hu_max_mem, fun u hu ↦ hu_max hu⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hK₀_ne
        exact ⟨0, le_rfl, hE_pos, fun u hu ↦ False.elim (by simp [hK₀_ne] at hu)⟩
    let s : ℝ[X] := C σ * ∏ j : Fin m, (C (z j) - X)
    have hs_eval : ∀ u : ℝ, s.eval u = σ * ∏ j : Fin m, (z j - u) := fun u ↦ by simp [s, eval_prod]
    have hs_deg : s ∈ Polynomial.degreeLE ℝ ((n - 1 : ℕ) : WithBot ℕ) := by
      refine Polynomial.degreeLE_mono (Nat.cast_le.mpr (Nat.le_sub_one_of_lt hmn))
        (Polynomial.mem_degreeLE.mpr ?_)
      have hprod_deg : (∏ j : Fin m, (C (z j) - X)).degree ≤ (m : WithBot ℕ) :=
        (degree_prod_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ by
          rw [show C (z j) - (X : ℝ[X]) = -(X - C (z j)) by ring, degree_neg, degree_X_sub_C]
            : _ ≤ ∑ _j : Fin m, (1 : WithBot ℕ)).trans_eq (by simp))
      dsimp [s]; rw [← smul_eq_C_mul]; exact (degree_smul_le σ _).trans hprod_deg
    let S_map : C(Set.Icc A 1, ℝ) := (X * s).toContinuousMapOn (Set.Icc A 1)
    have hS_pos : 0 < ‖S_map‖ + 1 := by positivity
    let ε : ℝ := min (‖r‖ / 4) ((‖r‖ - M₀) / 4) / (‖S_map‖ + 1)
    have hε_pos : 0 < ε := div_pos (lt_min (by linarith) (by linarith)) hS_pos
    have hε_mul : ε * (‖S_map‖ + 1) = min (‖r‖ / 4) ((‖r‖ - M₀) / 4) := div_mul_cancel₀ _ hS_pos.ne'
    have hε_lt1 : ε * ‖S_map‖ < ‖r‖ / 4 := by
      nlinarith [min_le_left (‖r‖ / 4) ((‖r‖ - M₀) / 4), norm_nonneg S_map]
    have hε_lt2 : ε * ‖S_map‖ < (‖r‖ - M₀) / 4 := by
      nlinarith [min_le_right (‖r‖ / 4) ((‖r‖ - M₀) / 4), norm_nonneg S_map]
    have hδ_pos : 0 < δ := by have : 0 < 1 - A := sub_pos.mpr hA1; positivity
    let c₀ : ℝ := A * δ ^ m
    have hc₀_pos : 0 < c₀ := mul_pos hA_pos (pow_pos hδ_pos m)
    let B : ℝ := max ((‖r‖ + M₀) / 2) (‖r‖ - ε * c₀)
    have hB_lt : B < ‖r‖ := max_lt (by linarith) (by nlinarith)
    have hnew_norm : invWeightedError a (X * (q - ε • s).comp (X ^ 2)) ≤ B := by
      rw [invWeightedError_eq_norm_sq_interval ha0 rfl]
      refine (ContinuousMap.norm_le _ (le_trans (by linarith) (le_max_left _ _))).mpr fun u ↦ ?_
      have hu_eq : ((X * (q - ε • s) - 1).toContinuousMapOn (Set.Icc A 1)) u =
          r u - ε * (u.val * s.eval u.val) := by simp [r, smul_eq_C_mul]; ring
      rw [hu_eq, Real.norm_eq_abs]
      have hεS_le : ε * |u.val * s.eval u.val| ≤ ε * ‖S_map‖ := mul_le_mul_of_nonneg_left
        (by simpa [S_map, Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm S_map u) hε_pos.le
      obtain ⟨j, hj, hj_mem⟩ := exists_subinterval_mem hA1 hN_pos u.property
      by_cases hτj : τ j = 0
      · have hlow := hM₀_bound u (by
          simp only [K₀, Set.mem_iUnion, Finset.mem_filter, Finset.mem_range]
          exact ⟨j, ⟨hj, hτj⟩, hj_mem⟩)
        have htri : |r u - ε * (u.val * s.eval u.val)| ≤ |r u| + ε * |u.val * s.eval u.val| := by
          simpa [abs_mul, abs_of_pos hε_pos] using abs_sub (r u) (ε * (u.val * s.eval u.val))
        exact (by linarith : |r u - ε * (u.val * s.eval u.val)| ≤
          (‖r‖ + M₀) / 2).trans (le_max_left _ _)
      · obtain ⟨k, hk_sign, hk_gt, hk_le⟩ := hcov j hj hτj
        have hr_bounds : ‖r‖ / 2 < |r u| ∧ 0 < σ * (-1) ^ (k : ℕ) * r u := by
          by_cases hpj : posAtt j
          · simp only [τ, hpj, ↓reduceIte] at hk_sign; obtain ⟨_, v, hv, hrv⟩ := hpj
            have hosc := hI_osc hv hj_mem; rw [hrv] at hosc
            exact ⟨(by linarith [(abs_lt.mp hosc).2] : ‖r‖ / 2 < r u).trans_le (le_abs_self _),
              by rw [← hk_sign, one_mul]; linarith [(abs_lt.mp hosc).2]⟩
          · have hnj : negAtt j := by by_contra hnn; simp [τ, hpj, hnn] at hτj
            simp only [τ, hpj, hnj, ↓reduceIte] at hk_sign; obtain ⟨_, v, hv, hrv⟩ := hnj
            have hosc := hI_osc hv hj_mem; rw [hrv] at hosc
            have hru : r u < -(‖r‖ / 2) := by linarith [(abs_lt.mp hosc).1]
            exact ⟨by rw [abs_of_neg (by linarith)]; linarith,
              by rw [← hk_sign, neg_one_mul]; linarith⟩
        have hlt_z : ∀ i : Fin m, (i : ℕ) < (k : ℕ) → δ ≤ u.val - z i := fun i hik ↦ by
          have hy_le : y (sep i + 2) ≤ u.val := (hy_mono.monotone (hk_gt i hik)).trans hj_mem.1
          have hz_diff : y (sep i + 2) - z i = δ := by
            simp only [z, δ, y, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
          linarith
        have hgt_z : ∀ i : Fin m, (k : ℕ) ≤ (i : ℕ) → δ ≤ z i - u.val := fun i hki ↦ by
          have hy_ge : u.val ≤ y (sep i + 1) :=
            hj_mem.2.trans (hy_mono.monotone (Nat.succ_le_succ (hk_le i hki)))
          have hz_diff : z i - y (sep i + 1) = δ := by
            simp only [z, δ, y, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]; ring
          linarith
        obtain ⟨hs_sign, hs_low⟩ := sign_and_bound_prod_sep hσ hδ_pos hlt_z hgt_z
        rw [← hs_eval u.val] at hs_sign hs_low
        have hu_pos : 0 < u.val := hA_pos.trans_le u.property.1
        have hus_sign : 0 < σ * (-1) ^ (k : ℕ) * (u.val * s.eval u.val) := by
          rw [show σ * (-1) ^ (k : ℕ) * (u.val * s.eval u.val) =
              u.val * (σ * (-1) ^ (k : ℕ) * s.eval u.val) by ring]; exact mul_pos hu_pos hs_sign
        have hdiff_sign : σ * (-1) ^ (k : ℕ) * (r u - ε * (u.val * s.eval u.val)) =
            |r u| - ε * |u.val * s.eval u.val| := by
          rw [show σ * (-1) ^ (k : ℕ) * (r u - ε * (u.val * s.eval u.val)) =
              σ * (-1) ^ (k : ℕ) * r u - ε * (σ * (-1) ^ (k : ℕ) * (u.val * s.eval u.val)) by ring,
            sign_negOnePow_mul_eq_abs hσ k hr_bounds.2, sign_negOnePow_mul_eq_abs hσ k hus_sign]
        have hr_le_E : |r u| ≤ ‖r‖ := by
          simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm r u
        have hus_low : c₀ ≤ |u.val * s.eval u.val| := by
          rw [abs_mul, abs_of_pos hu_pos]
          exact mul_le_mul u.property.1 hs_low (pow_nonneg hδ_pos.le m) hu_pos.le
        have hεc_le : ε * c₀ ≤ ε * |u.val * s.eval u.val| :=
            mul_le_mul_of_nonneg_left hus_low hε_pos.le
        have hpos_diff : 0 < σ * (-1) ^ (k : ℕ) * (r u - ε * (u.val * s.eval u.val)) := by linarith
        have habs_eq : |r u - ε * (u.val * s.eval u.val)| = |r u| - ε * |u.val * s.eval u.val| :=
          (sign_negOnePow_mul_eq_abs hσ k hpos_diff).symm.trans hdiff_sign
        exact (by linarith : |r u - ε * (u.val * s.eval u.val)| ≤
            ‖r‖ - ε * c₀).trans (le_max_right _ _)
    have hp_new_mem : X * (q - ε • s).comp (X ^ 2) ∈ oddPolySubmodule n :=
      (mem_oddPolySubmodule_iff_exists_degreeLE hn).mpr
        ⟨q - ε • s, sub_mem hq_deg (Submodule.smul_mem _ ε hs_deg), rfl⟩
    linarith [(invWeightedBestError_le_of_mem hp_new_mem).trans hnew_norm, hopt, hE_eq, hB_lt]

private lemma sign_mul_weighted_sub_le {a σ t : ℝ} (ht : t ∈ Set.Icc a 1)
    (hσ : σ = 1 ∨ σ = -1) (k : ℕ) (p : ℝ[X]) :
    σ * (-1) ^ k * (t * p.eval t - 1) ≤ invWeightedError a p :=
  (le_abs_self _).trans <| by
    rw [abs_mul, abs_sign_negOnePow hσ k, one_mul]
    have hcoe := ContinuousMap.norm_coe_le_norm (invWeightedResidualMap a p) ⟨t, ht⟩
    rwa [invWeightedResidualMap_apply, Real.norm_eq_abs] at hcoe

private lemma deg_lt_card_fin {n m : ℕ} {q : ℝ[X]} (hlt : n - 1 < m)
    (hq : q ∈ Polynomial.degreeLE ℝ ((n - 1 : ℕ) : WithBot ℕ)) :
    q.degree < (Finset.univ : Finset (Fin m)).card := by
  rw [Finset.card_univ, Fintype.card_fin]
  exact (Polynomial.mem_degreeLE.mp hq).trans_lt (Nat.cast_lt.mpr hlt)

/-- **Odd-polynomial equioscillation characterization**: for `0 < a < 1`, `1 ≤ n`, and
`p ∈ oddPolySubmodule n`, `p` attains `invWeightedBestError a n` if and only if
`x * p(x) - 1` equioscillates at `n + 1` strictly increasing nodes in `[a, 1]`. -/
theorem invWeightedError_eq_best_iff_isWeightedEquioscillatingOn {a : ℝ} (ha0 : 0 < a)
    (ha1 : a < 1) {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hp : p ∈ oddPolySubmodule n) :
    invWeightedError a p = invWeightedBestError a n ↔
      IsWeightedEquioscillatingOn a 1 (n + 1) p := by
  refine ⟨isWeightedEquioscillatingOn_of_optimal ha0 ha1 hn hp, fun heq ↦ ?_⟩
  obtain ⟨t, ht_mem, σ, ht_mono, hσ, halt⟩ := isWeightedEquioscillatingOn_iff.mp heq
  refine le_antisymm ?_ (invWeightedBestError_le_of_mem hp)
  obtain ⟨pStar, hpStar_mem, hpStar_err⟩ := exists_oddInvBestApprox a n
  rw [← hpStar_err]; by_contra! hlt
  obtain ⟨q, hq_deg, hpq⟩ := (mem_oddPolySubmodule_iff_exists_degreeLE hn).mp hp
  obtain ⟨qStar, hqStar_deg, hpStar_q⟩ :=
    (mem_oddPolySubmodule_iff_exists_degreeLE hn).mp hpStar_mem
  let d : ℝ[X] := qStar - q
  have hd_deg : d ∈ Polynomial.degreeLE ℝ ((n - 1 : ℕ) : WithBot ℕ) := sub_mem hqStar_deg hq_deg
  let u : Fin (n + 1) → ℝ := fun k ↦ (t k) ^ 2
  have hu_mono : StrictMono u := sq_strictMono_of_pos (fun k ↦ ha0.le.trans (ht_mem k).1) ht_mono
  have hd_sign : ∀ k : Fin (n + 1), 0 < (-σ) * (-1) ^ (k : ℕ) * d.eval (u k) := fun k ↦ by
    have hres_le := sign_mul_weighted_sub_le (ht_mem k) hσ k pStar
    have hdiff_eval : t k * p.eval (t k) - t k * pStar.eval (t k) = -(u k * d.eval (u k)) := by
      have h1 : t k * p.eval (t k) = u k * q.eval (u k) := by rw [hpq]; simp [u, eval_comp]; ring
      have h2 : t k * pStar.eval (t k) = u k * qStar.eval (u k) := by
        rw [hpStar_q]; simp [u, eval_comp]; ring
      rw [h1, h2]; simp only [d, eval_sub]; ring
    have hmul_pos : 0 < (-σ) * (-1) ^ (k : ℕ) * (u k * d.eval (u k)) := by
      rw [show (-σ) * (-1) ^ (k : ℕ) * (u k * d.eval (u k)) =
          σ * (-1) ^ (k : ℕ) * (t k * p.eval (t k) - 1) -
            σ * (-1) ^ (k : ℕ) * (t k * pStar.eval (t k) - 1) by
        rw [← neg_eq_iff_eq_neg.mpr hdiff_eval]; ring]
      have hk_eq := halt k; change _ = invWeightedError a p at hk_eq; linarith
    rw [show (-σ) * (-1) ^ (k : ℕ) * (u k * d.eval (u k)) =
        u k * ((-σ) * (-1) ^ (k : ℕ) * d.eval (u k)) by ring] at hmul_pos
    exact pos_of_mul_pos_right hmul_pos (sq_nonneg (t k))
  have hroots : ∀ j : Fin n, ∃ z ∈ Set.Ioo (u j.castSucc) (u j.succ), d.eval z = 0 := fun j ↦ by
    have h0 := hd_sign j.castSucc; have h1 := hd_sign j.succ
    rw [Fin.val_castSucc] at h0; rw [Fin.val_succ, pow_succ] at h1
    have hmul : d.eval (u j.castSucc) * d.eval (u j.succ) < 0 := by
      have hprod := mul_pos h0 h1
      rw [show ((-σ) * (-1) ^ (j : ℕ) * d.eval (u j.castSucc)) *
          ((-σ) * ((-1) ^ (j : ℕ) * -1) * d.eval (u j.succ)) =
          -((σ * (-1) ^ (j : ℕ)) ^ 2 * (d.eval (u j.castSucc) * d.eval (u j.succ))) by ring,
        sign_negOnePow_sq hσ j, one_mul] at hprod
      linarith
    have hne0 : d.eval (u j.castSucc) ≠ 0 := fun hz ↦ by
      rw [hz, zero_mul] at hmul; exact lt_irrefl 0 hmul
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · exact intermediate_value_Ioo (hu_mono j.castSucc_lt_succ).le d.continuous.continuousOn
        ⟨hneg, pos_of_mul_neg_right hmul hneg.le⟩
    · exact intermediate_value_Ioo' (hu_mono j.castSucc_lt_succ).le d.continuous.continuousOn
        ⟨neg_of_mul_neg_right hmul hpos.le, hpos⟩
  choose z hz_mem hz_eval using hroots
  have hz_mono : StrictMono z := fun i j hij ↦
    ((hz_mem i).2.trans_le (hu_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))).trans (hz_mem j).1
  have hd_zero := eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hz_mono.injective.injOn
    (deg_lt_card_fin (by omega) hd_deg) fun j _ ↦ hz_eval j
  have h0 := hd_sign 0; simp [hd_zero] at h0

/-- Unbundled uniqueness of the inverse-weighted odd minimax polynomial on `[a, 1]`
(`0 < a < 1`, `1 ≤ n`). -/
theorem eq_of_invWeightedError_eq_best {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {n : ℕ}
    (hn : 1 ≤ n) {p₁ p₂ : ℝ[X]} (hp₁ : p₁ ∈ oddPolySubmodule n)
    (hp₂ : p₂ ∈ oddPolySubmodule n) (h₁ : invWeightedError a p₁ = invWeightedBestError a n)
    (h₂ : invWeightedError a p₂ = invWeightedBestError a n) : p₁ = p₂ := by
  let p_mid : ℝ[X] := (2⁻¹ : ℝ) • (p₁ + p₂)
  have hp_mid : p_mid ∈ oddPolySubmodule n := Submodule.smul_mem _ (2⁻¹ : ℝ) (add_mem hp₁ hp₂)
  have hmid_eq : invWeightedResidualMap a p_mid =
      (2⁻¹ : ℝ) • (invWeightedResidualMap a p₁ + invWeightedResidualMap a p₂) := by
    ext x; simp only [invWeightedResidualMap_apply, p_mid, eval_smul, eval_add, smul_eq_mul,
      smul_apply, add_apply]; ring
  have hp_mid_err : invWeightedError a p_mid = invWeightedBestError a n := by
    refine le_antisymm ?_ (invWeightedBestError_le_of_mem hp_mid)
    rw [invWeightedError_def, hmid_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
    have htri := norm_add_le (invWeightedResidualMap a p₁) (invWeightedResidualMap a p₂)
    change _ ≤ invWeightedError a p₁ + invWeightedError a p₂ at htri; rw [h₁, h₂] at htri; linarith
  obtain ⟨t, ht_mem, σ, ht_mono, hσ, halt⟩ := isWeightedEquioscillatingOn_iff.mp
    ((invWeightedError_eq_best_iff_isWeightedEquioscillatingOn ha0 ha1 hn hp_mid).mp hp_mid_err)
  change ∀ k : Fin (n + 1), _ = invWeightedError a p_mid at halt; rw [hp_mid_err] at halt
  have heq_nodes : ∀ k : Fin (n + 1), p₁.eval (t k) = p₂.eval (t k) := fun k ↦ by
    have hk := halt k
    rw [show p_mid.eval (t k) = 2⁻¹ * (p₁.eval (t k) + p₂.eval (t k)) by
      simp only [p_mid, eval_smul, eval_add, smul_eq_mul]] at hk
    have hle1 := h₁ ▸ sign_mul_weighted_sub_le (ht_mem k) hσ k p₁
    have hle2 := h₂ ▸ sign_mul_weighted_sub_le (ht_mem k) hσ k p₂
    have hdiff0 : σ * (-1) ^ (k : ℕ) * (t k * (p₁.eval (t k) - p₂.eval (t k))) = 0 := by
      have hid : σ * (-1) ^ (k : ℕ) * (t k * (p₁.eval (t k) - p₂.eval (t k))) =
          σ * (-1) ^ (k : ℕ) * (t k * p₁.eval (t k) - 1) -
            σ * (-1) ^ (k : ℕ) * (t k * p₂.eval (t k) - 1) := by ring
      have havg : σ * (-1) ^ (k : ℕ) * (t k * p₁.eval (t k) - 1) +
          σ * (-1) ^ (k : ℕ) * (t k * p₂.eval (t k) - 1) = 2 * invWeightedBestError a n := by
        calc _ = 2 * (σ * (-1) ^ (k : ℕ) *
                (t k * (2⁻¹ * (p₁.eval (t k) + p₂.eval (t k))) - 1)) := by ring
          _ = 2 * invWeightedBestError a n := by rw [hk]
      linarith
    exact sub_eq_zero.mp (((mul_eq_zero.mp hdiff0).resolve_left (sign_negOnePow_ne_zero hσ k)
      |> mul_eq_zero.mp).resolve_left (ha0.trans_le (ht_mem k).1).ne')
  obtain ⟨q₁, hq₁_deg, hp₁q⟩ := (mem_oddPolySubmodule_iff_exists_degreeLE hn).mp hp₁
  obtain ⟨q₂, hq₂_deg, hp₂q⟩ := (mem_oddPolySubmodule_iff_exists_degreeLE hn).mp hp₂
  have hu_inj : Function.Injective (fun k : Fin (n + 1) ↦ (t k) ^ 2) :=
    (sq_strictMono_of_pos (fun k ↦ ha0.le.trans (ht_mem k).1) ht_mono).injective
  have hq_eq_nodes : ∀ k : Fin (n + 1), q₁.eval ((t k) ^ 2) = q₂.eval ((t k) ^ 2) := fun k ↦ by
    have hk := heq_nodes k; rw [hp₁q, hp₂q] at hk
    simp only [eval_mul, eval_X, eval_comp, eval_pow] at hk
    exact mul_left_cancel₀ (ha0.trans_le (ht_mem k).1).ne' hk
  rw [hp₁q, hp₂q, eq_of_degrees_lt_of_eval_index_eq Finset.univ hu_inj.injOn
    (deg_lt_card_fin (by omega) hq₁_deg) (deg_lt_card_fin (by omega) hq₂_deg)
    fun k _ ↦ hq_eq_nodes k]

/-- **Existence and uniqueness of the inverse-weighted odd minimax polynomial**: for `0 < a < 1`
and `1 ≤ n`, there exists a unique `p : oddPolySubmodule n` attaining `invWeightedBestError a n`.
-/
theorem existsUnique_oddInvBestApprox {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {n : ℕ}
    (hn : 1 ≤ n) :
    ∃! p : oddPolySubmodule n, invWeightedError a p.val = invWeightedBestError a n := by
  obtain ⟨p, hp, hopt⟩ := exists_oddInvBestApprox a n
  exact ⟨⟨p, hp⟩, hopt, fun ⟨q, hq⟩ hq_opt ↦
    Subtype.ext (eq_of_invWeightedError_eq_best ha0 ha1 hn hq hp hq_opt hopt)⟩

/-- **Exact `n + 2` equioscillation impossibility**: for `0 < a < 1`, `1 ≤ n`,
`p ∈ oddPolySubmodule n`, and `n + 2 ≤ m`, `x * p(x) - 1` cannot equioscillate at `m` strictly
increasing nodes in `Set.Icc a 1`. -/
theorem not_isWeightedEquioscillatingOn_of_add_two_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {n m : ℕ} (hn : 1 ≤ n) (hm : n + 2 ≤ m) {p : ℝ[X]} (hp : p ∈ oddPolySubmodule n) :
    ¬ IsWeightedEquioscillatingOn a 1 m p := by
  intro heq
  obtain ⟨t, ht_mem, σ, ht_mono, hσ, halt⟩ := isWeightedEquioscillatingOn_iff.mp heq
  obtain ⟨q, hq_deg, hpq⟩ := (mem_oddPolySubmodule_iff_exists_degreeLE hn).mp hp
  let r : ℝ[X] := X * q - 1; let A : ℝ := a ^ 2
  have hA1 : A < 1 := by dsimp [A]; nlinarith
  have hnorm_eq : ‖(X * p - 1).toContinuousMapOn (Set.Icc a 1)‖ =
      ‖r.toContinuousMapOn (Set.Icc A 1)‖ := by
    simpa [invWeightedError_def, invWeightedResidualMap_def, r, A] using
      invWeightedError_eq_norm_sq_interval ha0 hpq
  set E : ℝ := ‖r.toContinuousMapOn (Set.Icc A 1)‖
  let u : Fin m → ℝ := fun k ↦ (t k) ^ 2
  have hu_mono : StrictMono u := sq_strictMono_of_pos (fun k ↦ ha0.le.trans (ht_mem k).1) ht_mono
  have hu_mem : ∀ k : Fin m, u k ∈ Set.Icc A 1 := fun k ↦
    ⟨by dsimp [u, A]; nlinarith [ha0.le, (ht_mem k).1],
      by dsimp [u]; nlinarith [ha0.le.trans (ht_mem k).1, (ht_mem k).2]⟩
  have hr_alt : ∀ k : Fin m, σ * (-1) ^ (k : ℕ) * r.eval (u k) = E := fun k ↦ by
    have hev : r.eval (u k) = t k * p.eval (t k) - 1 := by rw [hpq]; simp [r, u, eval_comp]; ring
    rw [hev, ← hnorm_eq]; exact halt k
  have hr_deriv_ne0 : r.derivative ≠ 0 := fun hd0 ↦ by
    have heq_eval : r.eval (u ⟨0, by omega⟩) = r.eval (u ⟨1, by omega⟩) := by
      rw [eq_C_of_derivative_eq_zero hd0]; simp
    have he0 := hr_alt ⟨0, by omega⟩; have he1 := hr_alt ⟨1, by omega⟩
    simp only [pow_zero, pow_one, mul_one, mul_neg, heq_eval] at he0 he1
    have hE_pos : 0 < E := lt_of_le_of_ne (norm_nonneg _) fun h0 ↦ by
      have hr0 := eq_of_infinite_eval_eq r 0 ((Set.Icc_infinite hA1).mono fun v hv ↦ by
        simpa using DFunLike.congr_fun (norm_eq_zero.mp h0.symm) ⟨v, hv⟩)
      have hev0 := congrArg (fun f : ℝ[X] ↦ f.eval 0) hr0; simp [r] at hev0
    linarith
  have hderiv_roots : ∀ j : Fin (m - 2), r.derivative.eval (u ⟨j.val + 1, by omega⟩) = 0 :=
      fun j ↦ by
    let k : Fin m := ⟨j.val + 1, by omega⟩
    let k0 : Fin m := ⟨0, by omega⟩; let km1 : Fin m := ⟨m - 1, by omega⟩
    have hnhds : Set.Ioo (u k0) (u km1) ∈ nhds (u k) := isOpen_Ioo.mem_nhds
      ⟨hu_mono (Fin.lt_def.mpr (by simp [k, k0])),
        hu_mono (Fin.lt_def.mpr (by simp [k, km1]; omega))⟩
    have hbound : ∀ v ∈ Set.Ioo (u k0) (u km1), |r.eval v| ≤ E := fun v hv ↦ by
      simpa [Real.norm_eq_abs, E] using ContinuousMap.norm_coe_le_norm
        (r.toContinuousMapOn (Set.Icc A 1))
        ⟨v, ⟨(hu_mem k0).1.trans hv.1.le, hv.2.le.trans (hu_mem km1).2⟩⟩
    rcases sign_negOnePow_cases hσ k with h1 | hm1
    · have hval : r.eval (u k) = E := by simpa [h1] using hr_alt k
      exact IsLocalMax.hasDerivAt_eq_zero (Filter.eventually_of_mem hnhds fun v hv ↦ by
        rw [hval]; exact (abs_le.mp (hbound v hv)).2) (r.hasDerivAt (u k))
    · have hval : r.eval (u k) = -E := by have hk := hr_alt k; rw [hm1] at hk; linarith
      exact IsLocalMin.hasDerivAt_eq_zero (Filter.eventually_of_mem hnhds fun v hv ↦ by
        rw [hval]; exact (abs_le.mp (hbound v hv)).1) (r.hasDerivAt (u k))
  have hr_deg_le : r.natDegree ≤ n := by
    have hXq_nat : (X * q).natDegree ≤ n := by
      by_cases hq0 : q = 0
      · rw [hq0, mul_zero, natDegree_zero]; omega
      · have hq_nat : q.natDegree ≤ n - 1 := Nat.cast_le.mp <| by
          rw [← degree_eq_natDegree hq0]; exact Polynomial.mem_degreeLE.mp hq_deg
        rw [natDegree_X_mul hq0]; omega
    exact (natDegree_sub_le (X * q) 1).trans <| by
      rw [natDegree_one]; exact max_le hXq_nat (Nat.zero_le _)
  have hderiv_deg_lt : r.derivative.degree < (Finset.univ : Finset (Fin (m - 2))).card := by
    rw [Finset.card_univ, Fintype.card_fin, degree_eq_natDegree hr_deriv_ne0]
    exact_mod_cast ((natDegree_derivative_le r).trans (by omega) :
      r.derivative.natDegree ≤ n - 1).trans_lt (by omega)
  have hw_inj : Function.Injective (fun j : Fin (m - 2) ↦ u ⟨j.val + 1, by omega⟩) :=
    fun _ _ hij ↦ Fin.ext <| by simpa using congrArg Fin.val (hu_mono.injective hij)
  exact hr_deriv_ne0 (eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hw_inj.injOn
    hderiv_deg_lt fun j _ ↦ hderiv_roots j)

/-- **Impossibility of `(d + 2)`-point equioscillation for `d = 2n - 1`**: for `0 < a < 1`,
`1 ≤ n`, and `p ∈ oddPolySubmodule n`, `x * p(x) - 1` cannot equioscillate at `(2 * n - 1) + 2`
strictly increasing nodes in `Set.Icc a 1`. -/
theorem not_isWeightedEquioscillatingOn_two_mul_add_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ[X]} (hp : p ∈ oddPolySubmodule n) :
    ¬ IsWeightedEquioscillatingOn a 1 ((2 * n - 1) + 2) p :=
  not_isWeightedEquioscillatingOn_of_add_two_le ha0 ha1 hn (by omega) hp

/-! ### Concrete Odd Minimax and Interpolation Witnesses -/

/-- **Concrete `n = 1` (`d = 1`) odd minimax witness on `[1 / 2, 1]`**: the odd linear polynomial
`p*(x) = (8 / 5) * x` lies in `oddPolySubmodule 1`, attains uniform error `3 / 5`, achieves
`invWeightedBestError (1 / 2) 1 = 3 / 5`, equioscillates at `1 + 1 = 2` points `1 / 2 < 1`, is
the unique minimizer in `oddPolySubmodule 1`, and cannot equioscillate at `d + 2 = 3` points. -/
theorem oddInvBestApprox_one_half_one :
    C (8 / 5 : ℝ) * X ∈ oddPolySubmodule 1 ∧
      invWeightedError (1 / 2) (C (8 / 5 : ℝ) * X) = 3 / 5 ∧
      invWeightedBestError (1 / 2) 1 = 3 / 5 ∧
      IsWeightedEquioscillatingOn (1 / 2) 1 2 (C (8 / 5 : ℝ) * X) ∧
      (∀ p ∈ oddPolySubmodule 1,
        invWeightedError (1 / 2) p = invWeightedBestError (1 / 2) 1 →
          p = C (8 / 5 : ℝ) * X) ∧
      ¬ IsWeightedEquioscillatingOn (1 / 2) 1 3 (C (8 / 5 : ℝ) * X) := by
  let pStar : ℝ[X] := C (8 / 5 : ℝ) * X
  have hpStar_mem : pStar ∈ oddPolySubmodule 1 :=
    (mem_oddPolySubmodule_iff_exists_degreeLE le_rfl).mpr
      ⟨C (8 / 5 : ℝ), Polynomial.mem_degreeLE.mpr degree_C_le, by simp [pStar]⟩
  have hpStar_err : invWeightedError (1 / 2) pStar = 3 / 5 := by
    refine le_antisymm ((ContinuousMap.norm_le _ (by norm_num)).mpr fun x ↦ ?_) ?_
    · have hsq1 : (1 / 4 : ℝ) ≤ x.val ^ 2 := by nlinarith [x.property.1]
      have hsq2 : x.val ^ 2 ≤ 1 := by nlinarith [x.property.1, x.property.2]
      rw [Real.norm_eq_abs, invWeightedResidualMap_apply, show x.val * pStar.eval x.val - 1 =
        (8 / 5 : ℝ) * x.val ^ 2 - 1 by simp [pStar]; ring, abs_le]; constructor <;> linarith
    · have hle := ContinuousMap.norm_coe_le_norm
        (invWeightedResidualMap (1 / 2) pStar) ⟨1, by norm_num⟩
      rwa [Real.norm_eq_abs, invWeightedResidualMap_apply,
        show (1 : ℝ) * pStar.eval 1 - 1 = 3 / 5 by simp [pStar]; norm_num,
        abs_of_pos (by norm_num)] at hle
  have hpStar_eq : IsWeightedEquioscillatingOn (1 / 2) 1 2 pStar := by
    refine isWeightedEquioscillatingOn_iff.mpr ⟨![1 / 2, 1], fun k ↦ by fin_cases k <;> norm_num,
      -1, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num,
      Or.inr rfl, fun k ↦ ?_⟩
    have hnorm : ‖(X * pStar - 1).toContinuousMapOn (Set.Icc (1 / 2 : ℝ) 1)‖ = 3 / 5 := hpStar_err
    rw [hnorm]; fin_cases k <;> simp [pStar] <;> norm_num
  have hbest_eq : invWeightedBestError (1 / 2) 1 = 3 / 5 := by
    have hopt := (invWeightedError_eq_best_iff_isWeightedEquioscillatingOn (by norm_num)
      (by norm_num) le_rfl hpStar_mem).mpr hpStar_eq
    linarith
  exact ⟨hpStar_mem, hpStar_err, hbest_eq, hpStar_eq,
    fun p hp hperr ↦ eq_of_invWeightedError_eq_best (by norm_num) (by norm_num) le_rfl
      hp hpStar_mem hperr (hpStar_err.trans hbest_eq.symm),
    not_isWeightedEquioscillatingOn_two_mul_add_one (by norm_num) (by norm_num) le_rfl hpStar_mem⟩

/-- **Positive witness**: for distinct positive nodes `![1 / 2, 1]` and `n = 2`, the weighted odd
Chebyshev Gram matrix `M * Mᵀ` is positive definite. -/
theorem posDef_oddWeightedChebyshevMatrix_half_one_witness :
    (oddWeightedChebyshevMatrix ![1 / 2, 1] 2 *
      (oddWeightedChebyshevMatrix ![1 / 2, 1] 2)ᵀ).PosDef :=
  posDef_oddWeightedChebyshevMatrix_mul_transpose le_rfl
    (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢)
    (fun k ↦ by fin_cases k <;> norm_num)

/-- **Negative witness**: when two nodes coincide (`![1 / 2, 1 / 2]`), the weighted odd Chebyshev
Gram matrix `M * Mᵀ` fails to be positive definite. -/
theorem not_posDef_oddWeightedChebyshevMatrix_half_half_witness :
    ¬ (oddWeightedChebyshevMatrix ![1 / 2, 1 / 2] 2 *
      (oddWeightedChebyshevMatrix ![1 / 2, 1 / 2] 2)ᵀ).PosDef := by
  intro hpd
  let M := oddWeightedChebyshevMatrix ![1 / 2, 1 / 2] 2; let v : Fin 2 → ℝ := ![1, -1]
  have hv_ne : v ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [v] at h0
  have hMt_v : Mᵀ *ᵥ v = 0 := by
    ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_two, v,
      Matrix.cons_val_zero, Matrix.cons_val_one, M, oddWeightedChebyshevMatrix_apply,
      Pi.zero_apply]; ring
  have hpos := hpd.dotProduct_mulVec_pos hv_ne
  rw [star_trivial, ← Matrix.mulVec_mulVec] at hpos
  change 0 < v ⬝ᵥ (M *ᵥ (Mᵀ *ᵥ v)) at hpos; rw [hMt_v, Matrix.mulVec_zero, dotProduct_zero] at hpos
  exact lt_irrefl (0 : ℝ) hpos

end Polynomial

end
