module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Discrete Orthogonal Polynomial Cone Theorem and Positive Chebyshev Cone

This module develops two general polynomial-positivity tools on `Polynomial ℝ`:

1. **Positive Chebyshev cone (`Polynomial.Chebyshev.HasNonnegChebyshevLe`)**: real polynomials of
   the form `∑ k : Fin (d + 1), C (c k) * T ℝ k` with `0 ≤ c k`, closure under addition,
   nonnegative scaling, and multiplication (via `T_mul_T`), together with membership of Chebyshev
   polynomials of the second kind `U ℝ k` and the Dirichlet–Chebyshev polynomials (Chebyshev
   polynomials of the fourth kind) `dirichletPoly k`.
2. **Discrete orthogonal polynomial cone theorem
   (`Polynomial.Chebyshev.partialProd_mem_nonnegSpan_of_discreteOrtho`)**: for any strictly
   increasing sequence `s 0 < ⋯ < s (d - 1)`, positive weights `w r > 0`, and discrete orthogonal
   polynomials `p 0, …, p (d - 1)` with `(p i).natDegree = i` and `0 < (p i).leadingCoeff`, every
   partial product `∏ r : Fin k, (X - C (s r))` (`k < d`) is a nonnegative linear combination of
   `p 0, …, p k`.

## Main declarations

* `Polynomial.Chebyshev.HasNonnegChebyshevLe`,
  `Polynomial.Chebyshev.hasNonnegChebyshevLe_def`,
  `Polynomial.Chebyshev.hasNonnegChebyshevLe_zero`,
  `Polynomial.Chebyshev.hasNonnegChebyshevLe_T`,
  `Polynomial.Chebyshev.hasNonnegChebyshevLe_mono`,
  `Polynomial.Chebyshev.hasNonnegChebyshevLe_add`,
  `Polynomial.Chebyshev.hasNonnegChebyshevLe_smul`,
  `Polynomial.Chebyshev.hasNonnegChebyshevLe_sum`,
  `Polynomial.Chebyshev.hasNonnegChebyshevLe_mul`,
  `Polynomial.Chebyshev.hasNonnegChebyshevLe_one`,
  `Polynomial.Chebyshev.hasNonnegChebyshevLe_X_add_one`,
  `Polynomial.Chebyshev.hasNonnegChebyshevLe_U`.
* `Polynomial.Chebyshev.dirichletPoly`,
  `Polynomial.Chebyshev.dirichletPoly_def`,
  `Polynomial.Chebyshev.dirichletPoly_zero`,
  `Polynomial.Chebyshev.dirichletPoly_succ`,
  `Polynomial.Chebyshev.hasNonnegChebyshevLe_dirichletPoly`,
  `Polynomial.Chebyshev.natDegree_dirichletPoly`,
  `Polynomial.Chebyshev.leadingCoeff_dirichletPoly`,
  `Polynomial.Chebyshev.eval_dirichletPoly_cos`.
* `Polynomial.Chebyshev.partialProd_mem_nonnegSpan_of_discreteOrtho`.

## References

* Markus Faulhuber, Stefan Steinerberger, *Maximal Polarization for Periodic Configurations on
  the Real Line*, arXiv:2305.01532 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial
open scoped BigOperators

namespace Polynomial.Chebyshev

/-! ### 1. Positive Chebyshev Cone and Dirichlet–Chebyshev Polynomials -/

/-- A real polynomial `p` belongs to the degree-`d` nonnegative Chebyshev cone if it is a
nonnegative linear combination of `T ℝ 0, …, T ℝ d`. -/
def HasNonnegChebyshevLe (d : ℕ) (p : Polynomial ℝ) : Prop :=
  ∃ c : Fin (d + 1) → ℝ, (∀ k, 0 ≤ c k) ∧
    p = ∑ k : Fin (d + 1), Polynomial.C (c k) * T ℝ (k : ℤ)

/-- Definitional unfolding of `HasNonnegChebyshevLe`. -/
theorem hasNonnegChebyshevLe_def (d : ℕ) (p : Polynomial ℝ) :
    HasNonnegChebyshevLe d p =
      (∃ c : Fin (d + 1) → ℝ, (∀ k, 0 ≤ c k) ∧
        p = ∑ k : Fin (d + 1), Polynomial.C (c k) * T ℝ (k : ℤ)) := by rfl

/-- The zero polynomial lies in every nonnegative Chebyshev cone. -/
theorem hasNonnegChebyshevLe_zero (d : ℕ) : HasNonnegChebyshevLe d 0 :=
  ⟨fun _ ↦ 0, fun _ ↦ le_rfl, by simp⟩

/-- Each basis polynomial `T ℝ k` (`k ≤ d`) lies in `HasNonnegChebyshevLe d`. -/
theorem hasNonnegChebyshevLe_T {d k : ℕ} (hk : k ≤ d) :
    HasNonnegChebyshevLe d (T ℝ (k : ℤ)) := by
  refine ⟨fun j ↦ if (j : ℕ) = k then 1 else 0,
    fun j ↦ by dsimp only; split_ifs <;> norm_num, ?_⟩
  let k' : Fin (d + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  rw [Finset.sum_eq_single k']
  · simp [k']
  · intro j _ hne
    have hval : (j : ℕ) ≠ k := fun h ↦ hne (Fin.ext h)
    simp [hval]
  · intro h; exact absurd (Finset.mem_univ k') h

/-- Monotonicity of `HasNonnegChebyshevLe` in the degree bound `d`. -/
theorem hasNonnegChebyshevLe_mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {p : Polynomial ℝ}
    (hp : HasNonnegChebyshevLe d₁ p) : HasNonnegChebyshevLe d₂ p := by
  rcases hp with ⟨c, hc, rfl⟩
  let c' : Fin (d₂ + 1) → ℝ := fun k ↦ if h : (k : ℕ) < d₁ + 1 then c ⟨k, h⟩ else 0
  refine ⟨c', fun k ↦ by dsimp only [c']; split_ifs with h <;> [exact hc _; exact le_rfl], ?_⟩
  symm
  let emb : Fin (d₁ + 1) ↪ Fin (d₂ + 1) :=
    ⟨fun k ↦ ⟨k, lt_of_lt_of_le k.isLt (Nat.add_le_add_right hd 1)⟩,
      fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hsum :
      ∑ k : Fin (d₂ + 1), Polynomial.C (c' k) * T ℝ (k : ℤ) =
        ∑ k ∈ Finset.univ.map emb, Polynomial.C (c' k) * T ℝ (k : ℤ) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_).symm
    have hge : ¬ (k : ℕ) < d₁ + 1 := by
      intro hlt
      exact hk (Finset.mem_map.mpr ⟨⟨k, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    simp only [c', hge, ↓reduceDIte, map_zero, zero_mul]
  rw [hsum, Finset.sum_map]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hemb : (emb k : ℕ) = (k : ℕ) := rfl
  simp only [c', hemb, k.isLt, ↓reduceDIte]

/-- Closure of `HasNonnegChebyshevLe d` under addition. -/
theorem hasNonnegChebyshevLe_add {d : ℕ} {p q : Polynomial ℝ}
    (hp : HasNonnegChebyshevLe d p) (hq : HasNonnegChebyshevLe d q) :
    HasNonnegChebyshevLe d (p + q) := by
  rcases hp with ⟨c₁, hc₁, rfl⟩
  rcases hq with ⟨c₂, hc₂, rfl⟩
  refine ⟨fun k ↦ c₁ k + c₂ k, fun k ↦ add_nonneg (hc₁ k) (hc₂ k), ?_⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_add, add_mul]

/-- Closure of `HasNonnegChebyshevLe d` under nonnegative scalar multiplication. -/
theorem hasNonnegChebyshevLe_smul {d : ℕ} {a : ℝ} (ha : 0 ≤ a) {p : Polynomial ℝ}
    (hp : HasNonnegChebyshevLe d p) :
    HasNonnegChebyshevLe d (Polynomial.C a * p) := by
  rcases hp with ⟨c, hc, rfl⟩
  refine ⟨fun k ↦ a * c k, fun k ↦ mul_nonneg ha (hc k), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, mul_assoc]

/-- Closure of `HasNonnegChebyshevLe d` under finite sums. -/
theorem hasNonnegChebyshevLe_sum {ι : Type*} (s : Finset ι) {d : ℕ} {f : ι → Polynomial ℝ}
    (hf : ∀ i ∈ s, HasNonnegChebyshevLe d (f i)) :
    HasNonnegChebyshevLe d (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasNonnegChebyshevLe_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasNonnegChebyshevLe_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Closure of `HasNonnegChebyshevLe` under polynomial multiplication (adding degree bounds),
via the Chebyshev product identity `2 * T a * T b = T (a + b) + T (a - b)`. -/
theorem hasNonnegChebyshevLe_mul {d₁ d₂ : ℕ} {p q : Polynomial ℝ}
    (hp : HasNonnegChebyshevLe d₁ p) (hq : HasNonnegChebyshevLe d₂ q) :
    HasNonnegChebyshevLe (d₁ + d₂) (p * q) := by
  rcases hp with ⟨c₁, hc₁, rfl⟩
  rcases hq with ⟨c₂, hc₂, rfl⟩
  rw [Finset.sum_mul]
  refine hasNonnegChebyshevLe_sum Finset.univ fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine hasNonnegChebyshevLe_sum Finset.univ fun j _ ↦ ?_
  have hprod :
      (Polynomial.C (c₁ i) * T ℝ (i : ℤ)) * (Polynomial.C (c₂ j) * T ℝ (j : ℤ)) =
        Polynomial.C (c₁ i * c₂ j / 2) *
          (T ℝ (((i : ℕ) + (j : ℕ) : ℕ) : ℤ) +
            T ℝ ((((i : ℤ) - (j : ℤ)).natAbs : ℕ) : ℤ)) := by
    have hmul := T_mul_T (R := ℝ) (i : ℤ) (j : ℤ)
    have hcast : ((i : ℤ) + (j : ℤ)) = (((i : ℕ) + (j : ℕ) : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, ← T_natAbs (R := ℝ) ((i : ℤ) - (j : ℤ))] at hmul
    have h2 : T ℝ (i : ℤ) * T ℝ (j : ℤ) =
        Polynomial.C (1 / 2 : ℝ) *
          (T ℝ (((i : ℕ) + (j : ℕ) : ℕ) : ℤ) +
            T ℝ ((((i : ℤ) - (j : ℤ)).natAbs : ℕ) : ℤ)) := by
      have h2' : (2 : Polynomial ℝ) = Polynomial.C (2 : ℝ) := (map_ofNat Polynomial.C 2).symm
      have hmul' : Polynomial.C (2 : ℝ) * (T ℝ (i : ℤ) * T ℝ (j : ℤ)) =
          T ℝ (((i : ℕ) + (j : ℕ) : ℕ) : ℤ) +
            T ℝ ((((i : ℤ) - (j : ℤ)).natAbs : ℕ) : ℤ) := by
        simpa [h2', mul_assoc] using hmul
      calc T ℝ (i : ℤ) * T ℝ (j : ℤ)
          = Polynomial.C (1 / 2 : ℝ) *
              (Polynomial.C (2 : ℝ) * (T ℝ (i : ℤ) * T ℝ (j : ℤ))) := by
            rw [← mul_assoc, ← map_mul]; norm_num
        _ = _ := by rw [hmul']
    calc (Polynomial.C (c₁ i) * T ℝ (i : ℤ)) * (Polynomial.C (c₂ j) * T ℝ (j : ℤ))
        = Polynomial.C (c₁ i * c₂ j) * (T ℝ (i : ℤ) * T ℝ (j : ℤ)) := by
          rw [map_mul]; ring
      _ = Polynomial.C (c₁ i * c₂ j) * (Polynomial.C (1 / 2 : ℝ) *
            (T ℝ (((i : ℕ) + (j : ℕ) : ℕ) : ℤ) +
              T ℝ ((((i : ℤ) - (j : ℤ)).natAbs : ℕ) : ℤ))) := by rw [h2]
      _ = Polynomial.C (c₁ i * c₂ j / 2) *
            (T ℝ (((i : ℕ) + (j : ℕ) : ℕ) : ℤ) +
              T ℝ ((((i : ℤ) - (j : ℤ)).natAbs : ℕ) : ℤ)) := by
          rw [← mul_assoc, ← map_mul]; congr 2; ring
  rw [hprod]
  refine hasNonnegChebyshevLe_smul (div_nonneg (mul_nonneg (hc₁ i) (hc₂ j)) (by norm_num)) ?_
  have h1 : (i : ℕ) + (j : ℕ) ≤ d₁ + d₂ := by omega
  have h2 : ((i : ℤ) - (j : ℤ)).natAbs ≤ d₁ + d₂ := by omega
  exact hasNonnegChebyshevLe_add (hasNonnegChebyshevLe_T h1) (hasNonnegChebyshevLe_T h2)

/-- `1` lies in `HasNonnegChebyshevLe 0`. -/
theorem hasNonnegChebyshevLe_one : HasNonnegChebyshevLe 0 1 := by
  simpa [T_zero] using hasNonnegChebyshevLe_T (d := 0) (k := 0) le_rfl

/-- `X + 1` lies in `HasNonnegChebyshevLe 1`. -/
theorem hasNonnegChebyshevLe_X_add_one : HasNonnegChebyshevLe 1 (Polynomial.X + 1) := by
  have h : (Polynomial.X + 1 : Polynomial ℝ) = T ℝ (1 : ℤ) + T ℝ (0 : ℤ) := by
    rw [T_one, T_zero]
  rw [h]
  exact hasNonnegChebyshevLe_add (hasNonnegChebyshevLe_T le_rfl)
    (hasNonnegChebyshevLe_T (Nat.zero_le 1))

/-- Every Chebyshev polynomial of the second kind `U ℝ k` (`k : ℕ`) lies in
`HasNonnegChebyshevLe k`. -/
theorem hasNonnegChebyshevLe_U (k : ℕ) : HasNonnegChebyshevLe k (U ℝ (k : ℤ)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => simpa [U_zero] using hasNonnegChebyshevLe_one
    | 1 =>
      have h : U ℝ ((1 : ℕ) : ℤ) = Polynomial.C (2 : ℝ) * T ℝ ((1 : ℕ) : ℤ) := by
        rw [Nat.cast_one, U_one, T_one, map_ofNat]
      rw [h]
      exact hasNonnegChebyshevLe_smul (by norm_num) (hasNonnegChebyshevLe_T le_rfl)
    | m + 2 =>
      have hrec : U ℝ ((m + 2 : ℕ) : ℤ) =
          Polynomial.C (2 : ℝ) * T ℝ ((m + 2 : ℕ) : ℤ) + U ℝ (m : ℤ) := by
        have h := U_eq_two_mul_T_add_U (R := ℝ) (m : ℤ)
        have hm : (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) := by push_cast; rfl
        rw [hm] at h
        rw [map_ofNat]
        exact h
      rw [hrec]
      exact hasNonnegChebyshevLe_add
        (hasNonnegChebyshevLe_smul (by norm_num) (hasNonnegChebyshevLe_T le_rfl))
        (hasNonnegChebyshevLe_mono (by omega) (ih m (by omega)))

/-- The degree-`k` Dirichlet–Chebyshev polynomial (Chebyshev polynomial of the fourth kind):
`dirichletPoly k = T ℝ 0 + ∑ j ∈ Icc 1 k, 2 * T ℝ j`, satisfying
`(dirichletPoly k).eval (cos θ) * sin (θ / 2) = sin ((k + 1 / 2) * θ)`. -/
def dirichletPoly (k : ℕ) : Polynomial ℝ :=
  T ℝ 0 + ∑ j ∈ Finset.Icc 1 k, Polynomial.C 2 * T ℝ (j : ℤ)

/-- Definitional unfolding of `dirichletPoly`. -/
theorem dirichletPoly_def (k : ℕ) :
    dirichletPoly k = T ℝ 0 + ∑ j ∈ Finset.Icc 1 k, Polynomial.C 2 * T ℝ (j : ℤ) := by rfl

@[simp]
theorem dirichletPoly_zero : dirichletPoly 0 = 1 := by
  simp [dirichletPoly_def, T_zero]

theorem dirichletPoly_succ (k : ℕ) :
    dirichletPoly (k + 1) = dirichletPoly k + Polynomial.C 2 * T ℝ ((k + 1 : ℕ) : ℤ) := by
  rw [dirichletPoly_def, dirichletPoly_def]
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
  rw [hIcc, Finset.sum_insert hnotmem]
  ring

/-- Every `dirichletPoly k` lies in `HasNonnegChebyshevLe k`. -/
theorem hasNonnegChebyshevLe_dirichletPoly (k : ℕ) :
    HasNonnegChebyshevLe k (dirichletPoly k) := by
  rw [dirichletPoly_def]
  refine hasNonnegChebyshevLe_add (hasNonnegChebyshevLe_T (Nat.zero_le k)) ?_
  refine hasNonnegChebyshevLe_sum (Finset.Icc 1 k) fun j hj ↦ ?_
  rw [Finset.mem_Icc] at hj
  exact hasNonnegChebyshevLe_smul (by norm_num) (hasNonnegChebyshevLe_T hj.2)

/-- Exact degree of `dirichletPoly k`. -/
theorem natDegree_dirichletPoly (k : ℕ) : (dirichletPoly k).natDegree = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dirichletPoly_succ]
    have hdeg2 : (Polynomial.C (2 : ℝ) * T ℝ ((k + 1 : ℕ) : ℤ)).natDegree = k + 1 := by
      rw [natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), natDegree_T, Int.natAbs_natCast]
    rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]
    exact hdeg2

/-- Exact leading coefficient of `dirichletPoly k` (`2 ^ k`). -/
theorem leadingCoeff_dirichletPoly (k : ℕ) : (dirichletPoly k).leadingCoeff = (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k _ =>
    rw [dirichletPoly_succ]
    have hdeg1 : (dirichletPoly k).natDegree = k := natDegree_dirichletPoly k
    have hdeg2 : (Polynomial.C (2 : ℝ) * T ℝ ((k + 1 : ℕ) : ℤ)).natDegree = k + 1 := by
      rw [natDegree_C_mul (by norm_num : (2 : ℝ) ≠ 0), natDegree_T, Int.natAbs_natCast]
    have hne1 : dirichletPoly k ≠ 0 := by
      cases k with
      | zero => simp
      | succ m =>
        intro h0; have := congrArg natDegree h0; rw [hdeg1, natDegree_zero] at this; omega
    have hne2 : Polynomial.C (2 : ℝ) * T ℝ ((k + 1 : ℕ) : ℤ) ≠ 0 := by
      intro h0; have := congrArg natDegree h0; rw [hdeg2, natDegree_zero] at this; omega
    rw [leadingCoeff_add_of_degree_lt]
    · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_T, Int.natAbs_natCast]
      simp [pow_succ']
    · rw [degree_eq_natDegree hne1, degree_eq_natDegree hne2, hdeg1, hdeg2]
      exact_mod_cast (by omega : k < k + 1)

/-- Trigonometric identity for `dirichletPoly k`:
`(dirichletPoly k).eval (cos θ) * sin (θ / 2) = sin ((k + 1 / 2) * θ)`. -/
theorem eval_dirichletPoly_cos (k : ℕ) (θ : ℝ) :
    (dirichletPoly k).eval (Real.cos θ) * Real.sin (θ / 2) =
      Real.sin (((k : ℝ) + 1 / 2) * θ) := by
  induction k with
  | zero =>
    simp only [dirichletPoly_zero, eval_one, one_mul, Nat.cast_zero, zero_add]
    congr 1; ring
  | succ k ih =>
    rw [dirichletPoly_succ, eval_add, eval_mul, eval_C, T_real_cos, add_mul, ih]
    have h1 : (((k + 1 : ℕ) : ℝ) + 1 / 2) * θ = ((k + 1 : ℕ) : ℝ) * θ + θ / 2 := by
      push_cast; ring
    have h2 : ((k : ℝ) + 1 / 2) * θ = ((k + 1 : ℕ) : ℝ) * θ - θ / 2 := by
      push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    push_cast
    ring

/-! ### 2. Cohn–Kumar Cone Theorem for Finite Discrete Orthogonal Polynomials -/

private def discInner {d : ℕ} (w s : Fin d → ℝ) (f g : Polynomial ℝ) : ℝ :=
  ∑ r : Fin d, w r * f.eval (s r) * g.eval (s r)

private lemma discInner_symm {d : ℕ} (w s : Fin d → ℝ) (f g : Polynomial ℝ) :
    discInner w s f g = discInner w s g f :=
  Finset.sum_congr rfl fun r _ ↦ by ring

private lemma discInner_C_mul_left {d : ℕ} (w s : Fin d → ℝ) (a : ℝ) (f g : Polynomial ℝ) :
    discInner w s (Polynomial.C a * f) g = a * discInner w s f g := by
  simp only [discInner, eval_mul, eval_C, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

private lemma discInner_sum_left {d : ℕ} {ι : Type*} (t : Finset ι) (w s : Fin d → ℝ)
    (f : ι → Polynomial ℝ) (g : Polynomial ℝ) :
    discInner w s (∑ i ∈ t, f i) g = ∑ i ∈ t, discInner w s (f i) g := by
  have hev (r : Fin d) : (∑ i ∈ t, f i).eval (s r) = ∑ i ∈ t, (f i).eval (s r) :=
    map_sum (Polynomial.evalRingHom (s r)) f t
  simp only [discInner, hev]
  calc ∑ r : Fin d, w r * (∑ i ∈ t, (f i).eval (s r)) * g.eval (s r)
      = ∑ r : Fin d, ∑ i ∈ t, w r * (f i).eval (s r) * g.eval (s r) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ i ∈ t, ∑ r : Fin d, w r * (f i).eval (s r) * g.eval (s r) := Finset.sum_comm

private lemma discInner_self_pos {d : ℕ} {w s : Fin d → ℝ}
    (hw : ∀ r, 0 < w r) (hs : StrictMono s)
    {f : Polynomial ℝ} (hf_ne : f ≠ 0) (hf_deg : f.natDegree < d) :
    0 < discInner w s f f := by
  have hnn : ∀ r : Fin d, 0 ≤ w r * f.eval (s r) * f.eval (s r) := fun r ↦ by
    have : w r * f.eval (s r) * f.eval (s r) = w r * f.eval (s r) ^ 2 := by ring
    rw [this]; exact mul_nonneg (hw r).le (sq_nonneg _)
  have hge : 0 ≤ discInner w s f f := Finset.sum_nonneg fun r _ ↦ hnn r
  refine lt_of_le_of_ne hge fun h0 ↦ ?_
  have hzero : ∀ r : Fin d, f.eval (s r) = 0 := by
    intro r
    have hr := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp h0.symm r (Finset.mem_univ r)
    have hsq : w r * f.eval (s r) ^ 2 = 0 := by linarith
    have hf2 : f.eval (s r) ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left (hw r).ne'
    exact sq_eq_zero_iff.mp hf2
  have hsub : Finset.univ.image s ⊆ f.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hf_ne, IsRoot.def]
    exact hzero r
  have hcard : d ≤ f.natDegree := by
    calc d = (Finset.univ : Finset (Fin d)).card := by simp
      _ = (Finset.univ.image s).card := (Finset.card_image_of_injective _ hs.injective).symm
      _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
  omega

private lemma natDegree_sum_lt_of_forall_lt {ι : Type*} (t : Finset ι) {f : ι → Polynomial ℝ}
    {m : ℕ} (hm : 0 < m) (hf : ∀ i ∈ t, (f i).natDegree < m) :
    (∑ i ∈ t, f i).natDegree < m := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hm
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact hf a (Finset.mem_insert_self a t)
    · exact ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)

private lemma exists_span_of_deg {d : ℕ} (p : Fin d → Polynomial ℝ)
    (hp_deg : ∀ i : Fin d, (p i).natDegree = i) (hp_lc : ∀ i : Fin d, 0 < (p i).leadingCoeff)
    (k : ℕ) (hk : k < d) :
    ∀ g : Polynomial ℝ, g.natDegree ≤ k →
      ∃ a : Fin (k + 1) → ℝ, g = ∑ i : Fin (k + 1), Polynomial.C (a i) * p ⟨i, by omega⟩ := by
  induction k with
  | zero =>
    intro g hg
    set L : ℝ := (p ⟨0, hk⟩).leadingCoeff
    have hp0_ne : L ≠ 0 := (hp_lc ⟨0, hk⟩).ne'
    have hlc : L = (p ⟨0, hk⟩).coeff 0 := by
      change (p ⟨0, hk⟩).leadingCoeff = (p ⟨0, hk⟩).coeff 0
      rw [leadingCoeff, hp_deg ⟨0, hk⟩]
    have hp0_eq : p ⟨0, hk⟩ = Polynomial.C L := by
      rw [hlc]; exact eq_C_of_natDegree_eq_zero (hp_deg ⟨0, hk⟩)
    have hg_eq : g = Polynomial.C (g.coeff 0) :=
      eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hg)
    refine ⟨fun _ ↦ g.coeff 0 / L, ?_⟩
    rw [Fin.sum_univ_one]
    change g = Polynomial.C (g.coeff 0 / L) * p ⟨0, hk⟩
    rw [hp0_eq, ← map_mul, div_mul_cancel₀ _ hp0_ne, ← hg_eq]
  | succ k ih =>
    intro g hg
    by_cases hlt : g.natDegree ≤ k
    · obtain ⟨a, ha⟩ := ih (by omega) g hlt
      refine ⟨fun i ↦ if h : (i : ℕ) < k + 1 then a ⟨i, h⟩ else 0, ?_⟩
      rw [Fin.sum_univ_castSucc]
      have hlast : Polynomial.C
          (if h : ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) < k + 1
            then a ⟨(Fin.last (k + 1) : Fin (k + 2)), h⟩ else 0) *
          p ⟨(Fin.last (k + 1) : Fin (k + 2)), by omega⟩ = 0 := by
        simp
      rw [hlast, add_zero, ha]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.val_castSucc, i.isLt]
    · have hdeg_g : g.natDegree = k + 1 := by omega
      let c : ℝ := g.leadingCoeff / (p ⟨k + 1, hk⟩).leadingCoeff
      let g' : Polynomial ℝ := g - Polynomial.C c * p ⟨k + 1, hk⟩
      have hdeg_p : (p ⟨k + 1, hk⟩).natDegree = k + 1 := hp_deg ⟨k + 1, hk⟩
      have hlc_p : (p ⟨k + 1, hk⟩).leadingCoeff ≠ 0 := (hp_lc ⟨k + 1, hk⟩).ne'
      have hdeg_g' : g'.natDegree ≤ k := by
        have hle : g'.natDegree ≤ k + 1 :=
          (natDegree_sub_le g _).trans (max_le hg ((natDegree_C_mul_le c _).trans hdeg_p.le))
        by_contra hgt
        have heq : g'.natDegree = k + 1 := by omega
        have hcoeff0 : g'.coeff (k + 1) = 0 := by
          simp only [g', coeff_sub, coeff_C_mul, c]
          have hg_lc : g.coeff (k + 1) = g.leadingCoeff := by rw [leadingCoeff, hdeg_g]
          have hp_lc' : (p ⟨k + 1, hk⟩).coeff (k + 1) = (p ⟨k + 1, hk⟩).leadingCoeff := by
            rw [leadingCoeff, hdeg_p]
          rw [hg_lc, hp_lc', div_mul_cancel₀ _ hlc_p, sub_self]
        have hlc_g' : g'.leadingCoeff = 0 := by rw [leadingCoeff, heq, hcoeff0]
        have hg'0 : g' = 0 := leadingCoeff_eq_zero.mp hlc_g'
        rw [hg'0, natDegree_zero] at heq
        omega
      obtain ⟨a, ha⟩ := ih (by omega) g' hdeg_g'
      refine ⟨fun i ↦ if h : (i : ℕ) < k + 1 then a ⟨i, h⟩ else c, ?_⟩
      rw [Fin.sum_univ_castSucc]
      have hbody :
          (∑ x : Fin (k + 1),
            Polynomial.C (if h : (x.castSucc : ℕ) < k + 1 then a ⟨x.castSucc, h⟩ else c) *
              p ⟨x.castSucc, by omega⟩) = g' := by
        rw [ha]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp [Fin.val_castSucc, x.isLt]
      have hlast :
          Polynomial.C (if h : ((Fin.last (k + 1) : Fin (k + 2)) : ℕ) < k + 1
            then a ⟨(Fin.last (k + 1) : Fin (k + 2)), h⟩ else c) *
          p ⟨(Fin.last (k + 1) : Fin (k + 2)), by omega⟩ =
          Polynomial.C c * p ⟨k + 1, hk⟩ := by
        simp [Fin.val_last]
      rw [hbody, hlast]
      dsimp only [g']
      ring

private lemma discrete_expand {d : ℕ} {w s : Fin d → ℝ}
    (hw : ∀ r, 0 < w r) (hs : StrictMono s)
    {p : Fin d → Polynomial ℝ}
    (hp_deg : ∀ i : Fin d, (p i).natDegree = i)
    (hp_lc : ∀ i : Fin d, 0 < (p i).leadingCoeff)
    (hp_ortho : ∀ i j : Fin d, i ≠ j → discInner w s (p i) (p j) = 0)
    {k : ℕ} (hk : k < d) {g : Polynomial ℝ} (hg : g.natDegree ≤ k) :
    g = ∑ i : Fin (k + 1),
      Polynomial.C (discInner w s g (p ⟨i, by omega⟩) /
        discInner w s (p ⟨i, by omega⟩) (p ⟨i, by omega⟩)) * p ⟨i, by omega⟩ := by
  obtain ⟨a, ha⟩ := exists_span_of_deg p hp_deg hp_lc k hk g hg
  conv_lhs => rw [ha]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  have hinner : discInner w s g (p ⟨j, by omega⟩) =
      a j * discInner w s (p ⟨j, by omega⟩) (p ⟨j, by omega⟩) := by
    rw [ha, discInner_sum_left, Finset.sum_eq_single j]
    · rw [discInner_C_mul_left]
    · intro i _ hij
      rw [discInner_C_mul_left, hp_ortho ⟨i, by omega⟩ ⟨j, by omega⟩
        (fun h ↦ hij (Fin.ext (by simpa using congrArg Fin.val h))), mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hpos : 0 < discInner w s (p ⟨j, by omega⟩) (p ⟨j, by omega⟩) :=
    discInner_self_pos hw hs (leadingCoeff_ne_zero.mp (hp_lc ⟨j, by omega⟩).ne')
      (by rw [hp_deg]; omega)
  rw [hinner, mul_div_cancel_right₀ _ hpos.ne']

private lemma discrete_ortho_of_natDegree_lt {d : ℕ} {w s : Fin d → ℝ}
    {p : Fin d → Polynomial ℝ}
    (hp_deg : ∀ i : Fin d, (p i).natDegree = i)
    (hp_lc : ∀ i : Fin d, 0 < (p i).leadingCoeff)
    (hp_ortho : ∀ i j : Fin d, i ≠ j → discInner w s (p i) (p j) = 0)
    {i : Fin d} {q : Polynomial ℝ} (hq : q.natDegree < (i : ℕ)) :
    discInner w s (p i) q = 0 := by
  have hi_pos : 0 < (i : ℕ) := by omega
  obtain ⟨a, ha⟩ := exists_span_of_deg p hp_deg hp_lc ((i : ℕ) - 1) (by omega) q (by omega)
  rw [discInner_symm, ha, discInner_sum_left]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj_lt : (j : ℕ) < (i : ℕ) := by omega
  rw [discInner_C_mul_left, hp_ortho ⟨j, by omega⟩ i (fun h ↦ by
    have hv : (j : ℕ) = (i : ℕ) := by simpa using congrArg Fin.val h
    omega), mul_zero]

private lemma factor_no_real_roots (f : Polynomial ℝ) (hf_lc : 0 < f.leadingCoeff) :
    ∃ r : Polynomial ℝ,
      f = r * (f.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod ∧
      (∀ t : ℝ, 0 < r.eval t) ∧ r.leadingCoeff = f.leadingCoeff := by
  have hf_ne : f ≠ 0 := leadingCoeff_ne_zero.mp hf_lc.ne'
  obtain ⟨r, hr⟩ := Polynomial.prod_multiset_X_sub_C_dvd f
  have hprod_monic : (f.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod.Monic :=
    Polynomial.monic_multiset_prod_of_monic _ _ fun a _ ↦ Polynomial.monic_X_sub_C a
  have hr_eq : f = r * (f.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
    rw [mul_comm]; exact hr
  have hr_lc : r.leadingCoeff = f.leadingCoeff := by
    have hlc := congrArg leadingCoeff hr_eq
    rw [leadingCoeff_mul, hprod_monic.leadingCoeff, mul_one] at hlc
    exact hlc.symm
  have hr_ne : r ≠ 0 := leadingCoeff_ne_zero.mp (hr_lc ▸ hf_lc.ne')
  have hr_no_root : ∀ t : ℝ, r.eval t ≠ 0 := by
    intro t ht
    obtain ⟨r', hr'⟩ := Polynomial.dvd_iff_isRoot.mpr ht
    have hpow : (Polynomial.X - Polynomial.C t) ^ (f.roots.count t + 1) ∣ f := by
      have h1 : (Polynomial.X - Polynomial.C t) ^ f.roots.count t ∣
          (f.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
        have hsub : Multiset.replicate (f.roots.count t) t ≤ f.roots :=
          Multiset.le_iff_count.mpr fun a ↦ by
            by_cases ha : a = t
            · subst ha; simp
            · simp [Multiset.count_replicate, Ne.symm ha]
        obtain ⟨m, hm⟩ := Multiset.le_iff_exists_add.mp hsub
        have hprod_eq : (f.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
            (Polynomial.X - Polynomial.C t) ^ f.roots.count t *
              (m.map fun a ↦ Polynomial.X - Polynomial.C a).prod := by
          conv_lhs => rw [hm]
          rw [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
            Multiset.prod_replicate]
        exact ⟨_, hprod_eq⟩
      obtain ⟨u, hu⟩ := h1
      refine ⟨r' * u, ?_⟩
      calc f = r * (f.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod := hr_eq
        _ = ((Polynomial.X - Polynomial.C t) * r') *
              ((Polynomial.X - Polynomial.C t) ^ f.roots.count t * u) := by rw [hr', hu]
        _ = (Polynomial.X - Polynomial.C t) ^ (f.roots.count t + 1) * (r' * u) := by
              rw [pow_succ]; ring
    have hle := (Polynomial.le_rootMultiplicity_iff hf_ne).mpr hpow
    rw [← Polynomial.count_roots] at hle
    omega
  have hr_pos_large : ∃ M : ℝ, 0 < r.eval M := by
    by_cases hdeg : r.natDegree = 0
    · refine ⟨0, ?_⟩
      have h0 := eq_C_of_natDegree_eq_zero hdeg
      have hcoeff : r.coeff 0 = r.leadingCoeff := by rw [leadingCoeff, hdeg]
      conv_rhs => rw [h0]
      rw [eval_C, hcoeff, hr_lc]
      exact hf_lc
    · have hpos_deg : (0 : WithBot ℕ) < r.degree := by
        rw [degree_eq_natDegree hr_ne]
        exact_mod_cast Nat.pos_of_ne_zero hdeg
      have htend : Filter.Tendsto (fun x : ℝ ↦ r.eval x) Filter.atTop Filter.atTop :=
        r.tendsto_atTop_of_leadingCoeff_nonneg hpos_deg (by linarith)
      rcases (Filter.tendsto_atTop.mp htend 1).exists with ⟨M, hM⟩
      exact ⟨M, by linarith⟩
  obtain ⟨M, hM⟩ := hr_pos_large
  have hr_cont : Continuous fun x : ℝ ↦ r.eval x := by
    have heq : (fun x : ℝ ↦ r.eval x) = fun x : ℝ ↦ ∑ i ∈ r.support, r.coeff i * x ^ i := by
      ext x; rw [Polynomial.eval_eq_sum]; rfl
    rw [heq]
    fun_prop
  refine ⟨r, hr_eq, fun t ↦ ?_, hr_lc⟩
  by_contra hle
  push Not at hle
  have hlt : r.eval t < 0 := lt_of_le_of_ne hle (hr_no_root t)
  rcases le_total t M with htM | hMt
  · have h0_mem : (0 : ℝ) ∈ Set.Icc (r.eval t) (r.eval M) := ⟨hlt.le, hM.le⟩
    obtain ⟨c, _, hc⟩ := intermediate_value_Icc htM hr_cont.continuousOn h0_mem
    exact hr_no_root c hc
  · have h0_mem : (0 : ℝ) ∈ Set.Icc (r.eval t) (r.eval M) := ⟨hlt.le, hM.le⟩
    obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hMt hr_cont.continuousOn h0_mem
    exact hr_no_root c hc

private lemma eval_last_pos_of_discreteOrtho {d : ℕ} (hd : 0 < d) {w s : Fin d → ℝ}
    (hw : ∀ r, 0 < w r) (hs : StrictMono s)
    {p : Fin d → Polynomial ℝ}
    (hp_deg : ∀ i : Fin d, (p i).natDegree = i)
    (hp_lc : ∀ i : Fin d, 0 < (p i).leadingCoeff)
    (hp_ortho : ∀ i j : Fin d, i ≠ j → discInner w s (p i) (p j) = 0)
    (i : Fin d) :
    0 < (p i).eval (s ⟨d - 1, by omega⟩) := by
  let sFirst : ℝ := s ⟨0, hd⟩
  let sLast : ℝ := s ⟨d - 1, by omega⟩
  let f : Polynomial ℝ := p i
  have hf_lc : 0 < f.leadingCoeff := hp_lc i
  have hf_ne : f ≠ 0 := leadingCoeff_ne_zero.mp hf_lc.ne'
  obtain ⟨r, hr_eq, hr_pos, _⟩ := factor_no_real_roots f hf_lc
  let oddIn : Finset ℝ :=
    f.roots.toFinset.filter fun a ↦ sFirst < a ∧ a < sLast ∧ Odd (f.roots.count a)
  let q : Polynomial ℝ := ∏ a ∈ oddIn, (Polynomial.X - Polynomial.C a)
  have hq_deg : q.natDegree = oddIn.card := by
    rw [natDegree_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a]; simp
  have hodd_card_le : oddIn.card ≤ (i : ℕ) := by
    calc oddIn.card ≤ f.roots.toFinset.card := Finset.card_filter_le _ _
      _ ≤ f.roots.card := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = (i : ℕ) := hp_deg i
  have hodd_card_eq : oddIn.card = (i : ℕ) := by
    by_contra hne
    have hlt : oddIn.card < (i : ℕ) := lt_of_le_of_ne hodd_card_le hne
    have hortho : discInner w s f q = 0 :=
      discrete_ortho_of_natDegree_lt hp_deg hp_lc hp_ortho (by omega)
    let K : ℕ := ∑ a ∈ f.roots.toFinset.filter (fun a ↦ sLast ≤ a), f.roots.count a
    have hsign (t : ℝ) (ht1 : sFirst ≤ t) (ht2 : t ≤ sLast) :
        0 ≤ (-1 : ℝ) ^ K * (f.eval t * q.eval t) := by
      have hprod_eval :
          (f.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod.eval t =
            ∏ a ∈ f.roots.toFinset, (t - a) ^ f.roots.count a := by
        rw [eval_multiset_prod, Multiset.map_map]
        have hcomp :
            (Multiset.map (eval t ∘ fun a ↦ Polynomial.X - Polynomial.C a) f.roots) =
              f.roots.map (fun a ↦ t - a) := by
          congr 1; ext a; simp
        rw [hcomp, Finset.prod_multiset_map_count]
      have hq_eval : q.eval t = ∏ a ∈ f.roots.toFinset,
          (t - a) ^ (if a ∈ oddIn then 1 else 0) := by
        rw [eval_prod]
        simp_rw [eval_sub, eval_X, eval_C]
        have hsub : oddIn ⊆ f.roots.toFinset := Finset.filter_subset _ _
        rw [← Finset.prod_subset hsub]
        · refine Finset.prod_congr rfl fun a ha ↦ by simp [ha]
        · intro a _ ha; simp [ha]
      have hpow_neg : (-1 : ℝ) ^ K =
          ∏ a ∈ f.roots.toFinset, (-1 : ℝ) ^ (if sLast ≤ a then f.roots.count a else 0) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        symm
        rw [← Finset.prod_subset (Finset.filter_subset (fun a ↦ sLast ≤ a) f.roots.toFinset)]
        · refine Finset.prod_congr rfl fun a ha ↦ ?_
          rw [Finset.mem_filter] at ha
          simp [ha.2]
        · intro a ha hnot
          have : ¬ sLast ≤ a := fun hle ↦ hnot (Finset.mem_filter.mpr ⟨ha, hle⟩)
          simp [this]
      have hrewrite :
          (-1 : ℝ) ^ K * (f.eval t * q.eval t) =
            r.eval t * ∏ a ∈ f.roots.toFinset,
              ((-1 : ℝ) ^ (if sLast ≤ a then f.roots.count a else 0) *
                (t - a) ^ (f.roots.count a + if a ∈ oddIn then 1 else 0)) := by
        have hmerge :
            (∏ a ∈ f.roots.toFinset, (-1 : ℝ) ^ (if sLast ≤ a then f.roots.count a else 0)) *
              ((∏ a ∈ f.roots.toFinset, (t - a) ^ f.roots.count a) *
                ∏ a ∈ f.roots.toFinset, (t - a) ^ (if a ∈ oddIn then 1 else 0)) =
            ∏ a ∈ f.roots.toFinset,
              ((-1 : ℝ) ^ (if sLast ≤ a then f.roots.count a else 0) *
                (t - a) ^ (f.roots.count a + if a ∈ oddIn then 1 else 0)) := by
          rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun a _ ↦ by rw [pow_add]
        calc (-1 : ℝ) ^ K * (f.eval t * q.eval t)
            = (-1 : ℝ) ^ K * ((r.eval t * ∏ a ∈ f.roots.toFinset, (t - a) ^ f.roots.count a) *
                ∏ a ∈ f.roots.toFinset, (t - a) ^ (if a ∈ oddIn then 1 else 0)) := by
              conv_lhs => rw [hr_eq, eval_mul, hprod_eval, hq_eval]
          _ = r.eval t *
                ((∏ a ∈ f.roots.toFinset, (-1 : ℝ) ^ (if sLast ≤ a then f.roots.count a else 0)) *
                  ((∏ a ∈ f.roots.toFinset, (t - a) ^ f.roots.count a) *
                    ∏ a ∈ f.roots.toFinset, (t - a) ^ (if a ∈ oddIn then 1 else 0))) := by
              rw [hpow_neg]; ring
          _ = _ := by rw [hmerge]
      rw [hrewrite]
      refine mul_nonneg (hr_pos t).le (Finset.prod_nonneg fun a ha ↦ ?_)
      by_cases hge : sLast ≤ a
      · have hnot_odd : a ∉ oddIn := by
          simp only [oddIn, Finset.mem_filter]; intro h; linarith [h.2.2.1]
        simp only [hge, ↓reduceIte, hnot_odd, add_zero]
        rw [← mul_pow]
        exact pow_nonneg (by linarith) _
      · simp only [hge, ↓reduceIte, pow_zero, one_mul]
        by_cases hle : a ≤ sFirst
        · exact pow_nonneg (by linarith) _
        · have hgt : sFirst < a := lt_of_not_ge hle
          have hlt' : a < sLast := lt_of_not_ge hge
          by_cases hodd : Odd (f.roots.count a)
          · have hmem : a ∈ oddIn := Finset.mem_filter.mpr ⟨ha, hgt, hlt', hodd⟩
            simp only [hmem, ↓reduceIte]
            exact Even.pow_nonneg (Odd.add_one hodd) _
          · have hnot : a ∉ oddIn := by
              simp only [oddIn, Finset.mem_filter]; intro h; exact hodd h.2.2.2
            simp only [hnot, ↓reduceIte, add_zero]
            exact Even.pow_nonneg (Nat.not_odd_iff_even.mp hodd) _
    have hsum_zero :
        ∑ j : Fin d, w j * ((-1 : ℝ) ^ K * (f.eval (s j) * q.eval (s j))) = 0 := by
      have : ∑ j : Fin d, w j * ((-1 : ℝ) ^ K * (f.eval (s j) * q.eval (s j))) =
          (-1 : ℝ) ^ K * discInner w s f q := by
        rw [discInner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this, hortho, mul_zero]
    have hterm_nn : ∀ j : Fin d,
        0 ≤ w j * ((-1 : ℝ) ^ K * (f.eval (s j) * q.eval (s j))) := fun j ↦
      mul_nonneg (hw j).le
        (hsign (s j) (hs.monotone (Nat.zero_le _))
          (hs.monotone (Nat.le_sub_one_of_lt j.isLt)))
    have hf_vanish : ∀ j : Fin d, f.eval (s j) = 0 := by
      intro j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hterm_nn m).mp
        hsum_zero j (Finset.mem_univ j)
      have hfq : f.eval (s j) * q.eval (s j) = 0 := by
        have h1 : (-1 : ℝ) ^ K * (f.eval (s j) * q.eval (s j)) = 0 :=
          (mul_eq_zero.mp hj).resolve_left (hw j).ne'
        exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero K (by norm_num))
      rcases mul_eq_zero.mp hfq with hfj | hqj
      · exact hfj
      · rw [eval_prod, Finset.prod_eq_zero_iff] at hqj
        rcases hqj with ⟨a, ha, hsub0⟩
        have hsj_eq : s j = a := by
          simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hsub0
          exact hsub0
        have ha_root : a ∈ f.roots.toFinset := (Finset.mem_filter.mp ha).1
        rw [Multiset.mem_toFinset, mem_roots hf_ne, IsRoot.def] at ha_root
        rwa [hsj_eq]
    have hsub : Finset.univ.image s ⊆ f.roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hf_ne, IsRoot.def]
      exact hf_vanish j
    have hcard : d ≤ (i : ℕ) := by
      calc d = (Finset.univ : Finset (Fin d)).card := by simp
        _ = (Finset.univ.image s).card := (Finset.card_image_of_injective _ hs.injective).symm
        _ ≤ f.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ f.roots.card := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' f
        _ = (i : ℕ) := hp_deg i
    omega
  have hprod_pos : 0 < ((f.roots.map fun a ↦ Polynomial.X - Polynomial.C a).prod).eval sLast := by
    have hsub : oddIn ⊆ f.roots.toFinset := Finset.filter_subset _ _
    have htoFinset_eq : oddIn = f.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by
        have h1 : f.roots.card ≤ (i : ℕ) := (Polynomial.card_roots' f).trans (hp_deg i).le
        have h2 : f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
        omega)
    rw [eval_multiset_prod, Multiset.map_map]
    refine Multiset.prod_pos fun x hx ↦ ?_
    rcases Multiset.mem_map.mp hx with ⟨a, ha, rfl⟩
    have ha_odd : a ∈ oddIn := htoFinset_eq ▸ Multiset.mem_toFinset.mpr ha
    have ha_lt : a < sLast := (Finset.mem_filter.mp ha_odd).2.2.1
    simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
    linarith
  conv_rhs => rw [show (p i).eval sLast = f.eval sLast from rfl, hr_eq, eval_mul]
  exact mul_pos (hr_pos sLast) hprod_pos

/-- **Cohn–Kumar discrete orthogonal polynomial cone theorem**: for any `d` strictly increasing
points `s 0 < ⋯ < s (d - 1)`, positive weights `w r > 0`, and discrete orthogonal polynomials
`p 0, …, p (d - 1)` with `(p i).natDegree = i` and `0 < (p i).leadingCoeff`, every partial
product `∏ r : Fin k, (X - C (s r))` (`k < d`) is a nonnegative linear combination of
`p 0, …, p k`. -/
theorem partialProd_mem_nonnegSpan_of_discreteOrtho :
    ∀ (d : ℕ) {w s : Fin d → ℝ}
      (_hw : ∀ r, 0 < w r) (_hs : StrictMono s)
      {p : Fin d → Polynomial ℝ}
      (_hp_deg : ∀ i : Fin d, (p i).natDegree = i)
      (_hp_lc : ∀ i : Fin d, 0 < (p i).leadingCoeff)
      (_hp_ortho : ∀ i j : Fin d, i ≠ j →
        ∑ r : Fin d, w r * (p i).eval (s r) * (p j).eval (s r) = 0)
      {k : ℕ} (_hk : k < d),
      ∃ c : Fin (k + 1) → ℝ, (∀ j, 0 ≤ c j) ∧
        (∏ r : Fin k, (Polynomial.X - Polynomial.C (s ⟨r, by omega⟩))) =
          ∑ j : Fin (k + 1), Polynomial.C (c j) * p ⟨j, by omega⟩ := by
  intro d
  induction d with
  | zero => intro _ _ _ _ _ _ _ _ _ hk; omega
  | succ d ih =>
    intro w s hw hs p hp_deg hp_lc hp_ortho k hk
    cases d with
    | zero =>
      have hk0 : k = 0 := by omega
      subst hk0
      set L₀ : ℝ := (p ⟨0, hk⟩).leadingCoeff
      have hlc : L₀ = (p ⟨0, hk⟩).coeff 0 := by
        change (p ⟨0, hk⟩).leadingCoeff = (p ⟨0, hk⟩).coeff 0
        rw [leadingCoeff, hp_deg ⟨0, hk⟩]
      have hp0 : p ⟨0, hk⟩ = Polynomial.C L₀ := by
        rw [hlc]; exact eq_C_of_natDegree_eq_zero (hp_deg ⟨0, hk⟩)
      refine ⟨fun _ ↦ L₀⁻¹, fun _ ↦ inv_nonneg.mpr (hp_lc ⟨0, hk⟩).le, ?_⟩
      rw [Finset.univ_eq_empty, Finset.prod_empty, Fin.sum_univ_one]
      change (1 : Polynomial ℝ) = Polynomial.C L₀⁻¹ * p ⟨0, hk⟩
      rw [hp0, ← map_mul, inv_mul_cancel₀ (hp_lc ⟨0, hk⟩).ne', map_one]
    | succ d' =>
      let m : ℕ := d' + 1
      let sLast : ℝ := s ⟨m, Nat.lt_succ_self m⟩
      let β : Fin (m + 1) → ℝ := fun i ↦
        (p i).eval sLast / discInner w s (p i) (p i)
      have hβ_pos : ∀ i : Fin (m + 1), 0 < β i := fun i ↦
        div_pos
          (eval_last_pos_of_discreteOrtho (Nat.succ_pos m) hw hs hp_deg hp_lc hp_ortho i)
          (discInner_self_pos hw hs (leadingCoeff_ne_zero.mp (hp_lc i).ne')
            (by rw [hp_deg]; exact i.isLt))
      let p' : Fin (m + 1) → Polynomial ℝ := fun j ↦
        ∑ i : Fin ((j : ℕ) + 1), Polynomial.C (β ⟨i, by omega⟩) * p ⟨i, by omega⟩
      have hp'_deg_lc : ∀ j : Fin (m + 1),
          (p' j).natDegree = (j : ℕ) ∧ 0 < (p' j).leadingCoeff := by
        intro j
        have hsplit : p' j =
            (∑ i : Fin (j : ℕ),
              Polynomial.C (β ⟨i, by omega⟩) * p ⟨i, by omega⟩) +
            Polynomial.C (β j) * p j := by
          dsimp only [p']
          rw [Fin.sum_univ_castSucc]
          rfl
        have htop_deg : (Polynomial.C (β j) * p j).natDegree = (j : ℕ) := by
          rw [natDegree_C_mul (hβ_pos j).ne', hp_deg j]
        have htop_lc : 0 < (Polynomial.C (β j) * p j).leadingCoeff := by
          rw [leadingCoeff_mul, leadingCoeff_C]; exact mul_pos (hβ_pos j) (hp_lc j)
        by_cases hj0 : (j : ℕ) = 0
        · have hj_eq : j = ⟨0, Nat.succ_pos m⟩ := Fin.ext hj0
          subst hj_eq
          have hp'0 : p' ⟨0, Nat.succ_pos m⟩ =
              Polynomial.C (β ⟨0, Nat.succ_pos m⟩) * p ⟨0, Nat.succ_pos m⟩ := by
            dsimp only [p']; rw [Fin.sum_univ_one]; rfl
          rw [hp'0]
          exact ⟨htop_deg, htop_lc⟩
        · have hrest_lt :
              (∑ i : Fin (j : ℕ),
                Polynomial.C (β ⟨i, by omega⟩) * p ⟨i, by omega⟩).natDegree < (j : ℕ) := by
            refine natDegree_sum_lt_of_forall_lt Finset.univ (Nat.pos_of_ne_zero hj0) fun i _ ↦ ?_
            exact (natDegree_C_mul_le _ _).trans_lt (by rw [hp_deg]; exact i.isLt)
          have hdeg_lt :
              (∑ i : Fin (j : ℕ),
                Polynomial.C (β ⟨i, by omega⟩) * p ⟨i, by omega⟩).degree <
              (Polynomial.C (β j) * p j).degree := by
            by_cases hsum0 : (∑ i : Fin (j : ℕ),
                Polynomial.C (β ⟨i, by omega⟩) * p ⟨i, by omega⟩) = 0
            · rw [hsum0, degree_zero, degree_eq_natDegree (leadingCoeff_ne_zero.mp htop_lc.ne')]
              exact WithBot.bot_lt_coe _
            · rw [degree_eq_natDegree hsum0,
                degree_eq_natDegree (leadingCoeff_ne_zero.mp htop_lc.ne')]
              exact_mod_cast (by omega : _ < _)
          rw [hsplit]
          exact ⟨by rw [natDegree_add_eq_right_of_natDegree_lt (by omega), htop_deg],
            by rw [leadingCoeff_add_of_degree_lt hdeg_lt]; exact htop_lc⟩
      have hrepro : ∀ (j : Fin (m + 1)) (g : Polynomial ℝ), g.natDegree ≤ (j : ℕ) →
          discInner w s (p' j) g = g.eval sLast := by
        intro j g hg
        have hexp := discrete_expand hw hs hp_deg hp_lc hp_ortho j.isLt hg
        have heval : g.eval sLast =
            ∑ i : Fin ((j : ℕ) + 1),
              (Polynomial.C (discInner w s g (p ⟨i, by omega⟩) /
                discInner w s (p ⟨i, by omega⟩) (p ⟨i, by omega⟩)) *
                p ⟨i, by omega⟩).eval sLast := by
          have h1 := congrArg (Polynomial.evalRingHom sLast) hexp
          rw [map_sum] at h1
          exact h1
        rw [heval]
        dsimp only [p']
        rw [discInner_sum_left]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [discInner_C_mul_left, discInner_symm, eval_mul, eval_C]
        dsimp only [β]
        ring
      let s' : Fin m → ℝ := fun r ↦ s r.castSucc
      let w' : Fin m → ℝ := fun r ↦ w r.castSucc * (sLast - s r.castSucc)
      have hw' : ∀ r : Fin m, 0 < w' r := fun r ↦
        mul_pos (hw r.castSucc)
          (sub_pos.mpr (hs (show (r.castSucc : Fin (m + 1)) < ⟨m, Nat.lt_succ_self m⟩ from r.isLt)))
      have hs' : StrictMono s' := fun a b hab ↦ hs hab
      have hinner_shift : ∀ f g : Polynomial ℝ,
          discInner w' s' f g = discInner w s f ((Polynomial.C sLast - Polynomial.X) * g) := by
        intro f g
        symm
        dsimp only [discInner, w', s']
        rw [Fin.sum_univ_castSucc]
        have hlast : w (Fin.last m) * f.eval (s (Fin.last m)) *
            ((Polynomial.C sLast - Polynomial.X) * g).eval (s (Fin.last m)) = 0 := by
          simp [sLast, Fin.last]
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp only [eval_mul, eval_sub, eval_C, eval_X]
        ring
      by_cases hkm : k = m
      · subst hkm
        have hroot : ∀ r : Fin m, (p' ⟨m, Nat.lt_succ_self m⟩).eval (s' r) = 0 := by
          intro r
          let L : Polynomial ℝ := ∏ j ∈ Finset.univ.erase r.castSucc,
            (Polynomial.X - Polynomial.C (s j))
          have hL_deg : L.natDegree = m := by
            rw [natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_sub_C (s j)]
            simp [m]
          have hL_last : L.eval sLast = 0 := by
            rw [eval_prod]
            have hne_last : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ≠ r.castSucc :=
              (Fin.ne_of_lt (show r.castSucc < ⟨m, Nat.lt_succ_self m⟩ from r.isLt)).symm
            refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne_last, Finset.mem_univ _⟩) ?_
            simp [sLast]
          have hL_ne : L.eval (s r.castSucc) ≠ 0 := by
            rw [eval_prod]
            refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
            simp only [eval_sub, eval_X, eval_C, sub_ne_zero]
            exact hs.injective.ne (Finset.ne_of_mem_erase hj).symm
          have hreproL := hrepro ⟨m, Nat.lt_succ_self m⟩ L hL_deg.le
          rw [hL_last, discInner, Finset.sum_eq_single r.castSucc] at hreproL
          · have h1 := (mul_eq_zero.mp hreproL).resolve_right hL_ne
            exact (mul_eq_zero.mp h1).resolve_left (hw r.castSucc).ne'
          · intro j _ hjne
            have hLj : L.eval (s j) = 0 := by
              rw [eval_prod]
              exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hjne, Finset.mem_univ _⟩)
                (by simp)
            rw [hLj, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        let prodM : Polynomial ℝ := ∏ r : Fin m, (Polynomial.X - Polynomial.C (s' r))
        have hprod_dvd : prodM ∣ p' ⟨m, Nat.lt_succ_self m⟩ := by
          refine Finset.prod_dvd_of_coprime ?_ fun r _ ↦
            Polynomial.dvd_iff_isRoot.mpr (hroot r)
          intro a _ b _ hab
          exact Polynomial.pairwise_coprime_X_sub_C hs'.injective hab
        obtain ⟨u, hu⟩ := hprod_dvd
        have hprod_monic : prodM.Monic :=
          Polynomial.monic_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C (s' r)
        have hprod_deg : prodM.natDegree = m := by
          rw [natDegree_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C (s' r)]; simp
        set Lm : ℝ := (p' ⟨m, Nat.lt_succ_self m⟩).leadingCoeff
        have hp'm_deg := (hp'_deg_lc ⟨m, Nat.lt_succ_self m⟩).1
        have hp'm_lc : 0 < Lm := (hp'_deg_lc ⟨m, Nat.lt_succ_self m⟩).2
        have hu_ne : u ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hu
          exact (leadingCoeff_ne_zero.mp hp'm_lc.ne') hu
        have hu_deg : u.natDegree = 0 := by
          have hdeg := congrArg natDegree hu
          rw [hp'm_deg, natDegree_mul hprod_monic.ne_zero hu_ne, hprod_deg] at hdeg
          omega
        have hu_eq : u = Polynomial.C Lm := by
          have hlc := congrArg leadingCoeff hu
          rw [leadingCoeff_mul, hprod_monic.leadingCoeff, one_mul] at hlc
          have hcoeff : u.coeff 0 = u.leadingCoeff := by rw [leadingCoeff, hu_deg]
          rw [eq_C_of_natDegree_eq_zero hu_deg, hcoeff, ← hlc]
        have hprod_eq : prodM = Polynomial.C Lm⁻¹ * p' ⟨m, Nat.lt_succ_self m⟩ := by
          rw [hu, hu_eq, ← mul_assoc, mul_comm (Polynomial.C Lm⁻¹), mul_assoc, ← map_mul,
            inv_mul_cancel₀ hp'm_lc.ne', map_one, mul_one]
        refine ⟨fun j ↦ Lm⁻¹ * β j,
          fun j ↦ mul_nonneg (inv_nonneg.mpr hp'm_lc.le) (hβ_pos j).le, ?_⟩
        change prodM = _
        rw [hprod_eq]
        dsimp only [p']
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc, ← map_mul]
      · have hkm' : k < m := by omega
        let q' : Fin m → Polynomial ℝ := fun j ↦ p' j.castSucc
        have hq'_deg : ∀ j : Fin m, (q' j).natDegree = (j : ℕ) :=
          fun j ↦ (hp'_deg_lc j.castSucc).1
        have hq'_lc : ∀ j : Fin m, 0 < (q' j).leadingCoeff :=
          fun j ↦ (hp'_deg_lc j.castSucc).2
        have hq'_ortho : ∀ a b : Fin m, a ≠ b →
            ∑ r : Fin m, w' r * (q' a).eval (s' r) * (q' b).eval (s' r) = 0 := by
          intro a b hab
          wlog hlt : (b : ℕ) < (a : ℕ) generalizing a b
          · rw [show (∑ r : Fin m, w' r * (q' a).eval (s' r) * (q' b).eval (s' r)) =
                ∑ r : Fin m, w' r * (q' b).eval (s' r) * (q' a).eval (s' r) from
              Finset.sum_congr rfl fun r _ ↦ by ring]
            exact this b a hab.symm (by omega)
          change discInner w' s' (p' a.castSucc) (p' b.castSucc) = 0
          rw [hinner_shift]
          have hdeg_mul : ((Polynomial.C sLast - Polynomial.X) * p' b.castSucc).natDegree ≤
              (a : ℕ) := by
            have h1 : (Polynomial.C sLast - Polynomial.X).natDegree ≤ 1 :=
              (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
            have h2 : (p' b.castSucc).natDegree = (b : ℕ) := (hp'_deg_lc b.castSucc).1
            exact (natDegree_mul_le).trans (by omega)
          rw [hrepro a.castSucc _ hdeg_mul]
          simp
        obtain ⟨c', hc'_nn, hc'_eq⟩ := ih hw' hs' hq'_deg hq'_lc hq'_ortho hkm'
        let c : Fin (k + 1) → ℝ := fun i ↦
          ∑ j : Fin (k + 1), if (i : ℕ) ≤ (j : ℕ) then c' j * β ⟨i, by omega⟩ else 0
        refine ⟨c, fun i ↦ Finset.sum_nonneg fun j _ ↦ ?_, ?_⟩
        · split_ifs
          · exact mul_nonneg (hc'_nn j) (hβ_pos _).le
          · exact le_rfl
        · have hprod_cast :
              (∏ r : Fin k, (Polynomial.X - Polynomial.C (s ⟨r, by omega⟩))) =
                ∏ r : Fin k, (Polynomial.X - Polynomial.C (s' ⟨r, by omega⟩)) := rfl
          rw [hprod_cast, hc'_eq]
          simp_rw [q', p', Finset.mul_sum]
          have hswap :
              (∑ j : Fin (k + 1), ∑ i : Fin ((j : ℕ) + 1),
                Polynomial.C (c' j) *
                  (Polynomial.C (β ⟨i, by omega⟩) * p ⟨i, by omega⟩)) =
              ∑ j : Fin (k + 1), ∑ i : Fin (k + 1),
                if (i : ℕ) ≤ (j : ℕ) then
                  Polynomial.C (c' j * β ⟨i, by omega⟩) * p ⟨i, by omega⟩
                else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            symm
            let emb : Fin ((j : ℕ) + 1) ↪ Fin (k + 1) :=
              ⟨fun i ↦ ⟨i, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
            rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
            · rw [Finset.sum_map]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hle : (i : ℕ) ≤ (j : ℕ) := Nat.lt_succ_iff.mp i.isLt
              have hemb : (emb i : ℕ) = (i : ℕ) := rfl
              simp only [hemb, hle, ↓reduceIte, ← mul_assoc, ← map_mul]
            · intro i _ hi
              have hgt : ¬ (i : ℕ) ≤ (j : ℕ) := by
                intro hle
                exact hi (Finset.mem_map.mpr
                  ⟨⟨i, Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, Fin.ext rfl⟩)
              simp only [hgt, ↓reduceIte]
          calc (∑ j : Fin (k + 1), ∑ i : Fin ((j : ℕ) + 1),
                Polynomial.C (c' j) *
                  (Polynomial.C (β ⟨i, by omega⟩) * p ⟨i, by omega⟩))
              = ∑ j : Fin (k + 1), ∑ i : Fin (k + 1),
                  if (i : ℕ) ≤ (j : ℕ) then
                    Polynomial.C (c' j * β ⟨i, by omega⟩) * p ⟨i, by omega⟩
                  else 0 := hswap
            _ = ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
                  if (i : ℕ) ≤ (j : ℕ) then
                    Polynomial.C (c' j * β ⟨i, by omega⟩) * p ⟨i, by omega⟩
                  else 0 := Finset.sum_comm
            _ = ∑ i : Fin (k + 1), Polynomial.C (c i) * p ⟨i, by omega⟩ := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                dsimp only [c]
                rw [map_sum, Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                split_ifs <;> simp

end Polynomial.Chebyshev

end
