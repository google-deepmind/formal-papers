module

public import PaperLib.Analysis.SpecialFunctions.Racah

import PaperLib.Analysis.SpecialFunctions.GammaRatioAsymp
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexSummation
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Slater's Reversal Formula, Rising-Factorial Polynomial Moments, and Karp–Prilepkina Summation

This module establishes three connected results in algebraic and complex-analytic generalized
hypergeometric theory:

1. **Slater's reversal formula for terminating generalized hypergeometric series**
   (`Hypergeometric.terminatingGeneralized_reversal`,
   `Hypergeometric.terminatingGeneralized_reversal_one`, `Hypergeometric.generalized_reversal`,
   `Hypergeometric.generalized_reversal_one`): reversing the finite sum of
   `ₚ₊₁F_q(-n, a₁, …, aₚ; b₁, …, b_q; z)` over any characteristic-zero field expresses it in terms
   of the dual terminating series `_{q+1}F_p(-n, 1 - b₁ - n, …, 1 - b_q - n; 1 - a₁ - n, …,
   1 - aₚ - n; (-1)^(p + q) / z)`.
2. **Partial-fraction decomposition and rising-factorial polynomial moment vanishing**
   (`Hypergeometric.exists_poly_partialFraction`,
   `Complex.hasSum_ascPochhammer_div_factorial_mul_descFactorial_zero`,
   `Complex.hasSum_ascPochhammer_div_factorial_mul_poly_eval_zero`): every rational function
   `P(x) / ∏ i, (x + β i)` with distinct poles `-β i` splits into a degree-bounded polynomial
   quotient `S(x)` plus simple pole residues, and `∑ n, ((a)_n / n!) * S(n) = 0` whenever
   `S = 0` or `S.natDegree < (-a).re`.
3. **Karp–Prilepkina summation theorem for unit-argument generalized hypergeometric series with
   integral parameter differences** (`Complex.kpUpper`, `Complex.kpLower`, `Complex.kpBeta`,
   `Complex.kpCoeff_eq_mul_div`, `Complex.summable_norm_kpCoeff`,
   `Complex.karpPrilepkina_regularized`, `Complex.karpPrilepkina_summation`,
   `Complex.hasSum_karpPrilepkina`): for upper parameters `(a, f₁ + m₁, …, fᵣ + mᵣ, b₁, …, bₗ)`
   and lower parameters `(f₁, …, fᵣ, b₁ + k₁, …, bₗ + kₗ)` with distinct shifts `b_q + s`
   (`0 ≤ s < k_q`), the regularized series `(Γ(1 - a))⁻¹ * _{r+l+1}F_{r+l}(1)` evaluates as a
   finite Gamma-ratio residue sum on the entire convergence half-plane
   `Re(∑ k_q - a - ∑ m_j) > 0`, proved via partial fractions, polynomial-moment vanishing, complex
   Gauss summation on the left sub-half-plane, and analytic continuation in `a`. Concrete
   terminating, non-terminating (with `Re(1 - a) < 0`), and sharpness (`a = 1`) witnesses confirm
   non-vacuity and sharpness of the pole hypothesis `1 - a ∉ -ℕ₀`.

## Main declarations

* `Hypergeometric.terminatingGeneralized_reversal`,
  `Hypergeometric.terminatingGeneralized_reversal_one`,
  `Hypergeometric.generalized_reversal`,
  `Hypergeometric.generalized_reversal_one`.
* `Hypergeometric.exists_poly_partialFraction`.
* `Complex.hasSum_ascPochhammer_div_factorial_mul_descFactorial_zero`,
  `Complex.hasSum_ascPochhammer_div_factorial_mul_poly_eval_zero`.
* `Complex.kpUpper`, `Complex.kpLower`, `Complex.kpBeta`, `Complex.kpCoeff_eq_mul_div`,
  `Complex.summable_norm_kpCoeff`, `Complex.karpPrilepkina_regularized`,
  `Complex.karpPrilepkina_summation`, `Complex.hasSum_karpPrilepkina`.
* `Complex.karpPrilepkina_witness_terminating`,
  `Complex.karpPrilepkina_witness_nonterminating`,
  `Complex.karpPrilepkina_sharpness_pos_nat`.

## References

* Amílcar Branquinho, Juan EF Díaz, Ana Foulquié Moreno, Manuel Mañas, *Hypergeometric
  Expressions for Type I Jacobi-Pi\~neiro Orthogonal Polynomials with Arbitrary Number of
  Weights*, arXiv:2310.18294 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Topology

/-! ### 1. Slater's Reversal Formula -/

namespace Hypergeometric

private lemma ascPochhammer_eval_reflect_split {R : Type*} [CommRing R] {k n : ℕ}
    (hkn : k ≤ n) (u : R) :
    (ascPochhammer R k).eval (1 - u - n) * (ascPochhammer R (n - k)).eval u =
      (-1 : R) ^ k * (ascPochhammer R n).eval u := by
  have h1 := TauCeti.ascPochhammer_eval_neg_sub_add_one (u + ((n - k : ℕ) : R)) k
  rw [show -(u + ((n - k : ℕ) : R)) - (k : R) + 1 = 1 - u - n by rw [Nat.cast_sub hkn]; ring] at h1
  rw [h1, mul_comm _ ((ascPochhammer R (n - k)).eval u), ← mul_assoc, mul_comm _ ((-1 : R) ^ k),
    mul_assoc, ← TauCeti.ascPochhammer_add_eval u (n - k) k, Nat.sub_add_cancel hkn]

private lemma ascPochhammer_eval_reflect_ne_zero {K : Type*} [Field K] {k n : ℕ} {u : K}
    (hkn : k ≤ n) (hu : (ascPochhammer K n).eval u ≠ 0) :
    (ascPochhammer K k).eval (1 - u - n) ≠ 0 :=
  left_ne_zero_of_mul
    ((ascPochhammer_eval_reflect_split hkn u).symm ▸
      mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)) hu)

/-- **Slater's reversal formula** for terminating generalized hypergeometric series over any
characteristic-zero field `K`: reversing the `n + 1` terms of `ₚ₊₁F_q(-n, a; b; z)` yields
`(-z)^n * ((∏ i, (a i)_n) / (∏ j, (b j)_n)) * _{q+1}F_p(-n, 1 - b - n; 1 - a - n; (-1)^(p+q)/z)`
whenever `z ≠ 0` and the Pochhammer factors `(a i)_n` and `(b j)_n` are nonzero. -/
theorem terminatingGeneralized_reversal {K : Type*} [Field K] [CharZero K] {p q : ℕ}
    (n : ℕ) (a : Fin p → K) (b : Fin q → K) {z : K} (hz : z ≠ 0)
    (ha : ∀ i, (ascPochhammer K n).eval (a i) ≠ 0)
    (hb : ∀ j, (ascPochhammer K n).eval (b j) ≠ 0) :
    terminatingGeneralized n (Fin.cons (-(n : K)) a) b z =
      (-z) ^ n *
        ((∏ i, (ascPochhammer K n).eval (a i)) / (∏ j, (ascPochhammer K n).eval (b j))) *
        terminatingGeneralized n (Fin.cons (-(n : K)) (fun j ↦ 1 - b j - n))
          (fun i ↦ 1 - a i - n) ((-1 : K) ^ (p + q) / z) := by
  rw [terminatingGeneralized_def, terminatingGeneralized_def, mul_sum,
    ← sum_range_reflect (fun k ↦ generalizedCoeff (Fin.cons (-(n : K)) a) b z k) (n + 1)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  rw [hsub]
  simp only [generalizedCoeff_def, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  have hfk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hfnk_ne : ((n - k)! : K) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hbn_ne : (∏ j : Fin q, (ascPochhammer K n).eval (b j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ hb j
  have hbnk_ne : (∏ j : Fin q, (ascPochhammer K (n - k)).eval (b j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦
      TauCeti.ascPochhammer_eval_ne_zero_of_le (Nat.sub_le n k) (hb j)
  have haref_ne : (∏ i : Fin p, (ascPochhammer K k).eval (1 - a i - n)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ ascPochhammer_eval_reflect_ne_zero hkn (ha i)
  have hneg_nk :
      (ascPochhammer K (n - k)).eval (-(n : K)) / ((n - k)! : K) =
        (-1 : K) ^ n * ((ascPochhammer K k).eval (-(n : K)) / (k ! : K)) := by
    rw [ascPochhammer_eval_neg_natCast_div_factorial, ascPochhammer_eval_neg_natCast_div_factorial,
      Nat.choose_symm hkn, ← mul_assoc, ← pow_add]
    congr 1
    rw [show n + k = (n - k) + 2 * k by omega, pow_add, pow_mul]
    norm_num
  have ha_prod :
      (∏ i : Fin p, (ascPochhammer K k).eval (1 - a i - n)) *
          (∏ i : Fin p, (ascPochhammer K (n - k)).eval (a i)) =
        ((-1 : K) ^ k) ^ p * ∏ i : Fin p, (ascPochhammer K n).eval (a i) := by
    rw [← prod_mul_distrib]
    simp_rw [ascPochhammer_eval_reflect_split hkn, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin]
  have hb_prod :
      (∏ j : Fin q, (ascPochhammer K k).eval (1 - b j - n)) *
          (∏ j : Fin q, (ascPochhammer K (n - k)).eval (b j)) =
        ((-1 : K) ^ k) ^ q * ∏ j : Fin q, (ascPochhammer K n).eval (b j) := by
    rw [← prod_mul_distrib]
    simp_rw [ascPochhammer_eval_reflect_split hkn, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin]
  have ha_div :
      (∏ i : Fin p, (ascPochhammer K (n - k)).eval (a i)) =
        ((-1 : K) ^ k) ^ p * (∏ i : Fin p, (ascPochhammer K n).eval (a i)) /
          (∏ i : Fin p, (ascPochhammer K k).eval (1 - a i - n)) :=
    eq_div_of_mul_eq haref_ne (by rw [mul_comm]; exact ha_prod)
  have hb_div :
      (∏ j : Fin q, (ascPochhammer K k).eval (1 - b j - n)) =
        ((-1 : K) ^ k) ^ q * (∏ j : Fin q, (ascPochhammer K n).eval (b j)) /
          (∏ j : Fin q, (ascPochhammer K (n - k)).eval (b j)) :=
    eq_div_of_mul_eq hbnk_ne hb_prod
  have hz_pow : z ^ (n - k) = z ^ n / z ^ k := by
    rw [eq_div_iff (pow_ne_zero k hz), ← pow_add, Nat.sub_add_cancel hkn]
  have hneg_z : (-z) ^ n = (-1 : K) ^ n * z ^ n := by rw [neg_eq_neg_one_mul, mul_pow]
  have hsign_pq : ((-1 : K) ^ (p + q)) ^ k = ((-1 : K) ^ k) ^ p * ((-1 : K) ^ k) ^ q := by
    rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm p k, mul_comm q k, pow_mul, pow_mul]
  have hsign_sq : (((-1 : K) ^ k) ^ q) ^ 2 = 1 := by
    rw [← pow_mul, ← pow_mul, show k * (q * 2) = 2 * (k * q) by ring, pow_mul]; norm_num
  rw [div_pow, hsign_pq, hneg_z, hz_pow, ha_div, hb_div]
  have hneg_nk' :
      (ascPochhammer K (n - k)).eval (-(n : K)) =
        (-1 : K) ^ n * ((ascPochhammer K k).eval (-(n : K)) * ((n - k)! : K) / (k ! : K)) := by
    have := (div_eq_iff hfnk_ne).mp hneg_nk
    rw [this]; ring
  rw [hneg_nk']
  have hzk_ne : z ^ k ≠ 0 := pow_ne_zero k hz
  field_simp [hfk_ne, hfnk_ne, hbn_ne, hbnk_ne, haref_ne, hzk_ne]
  have hpow_q : ((-1 : K) ^ k) ^ q * ((-1 : K) ^ k) ^ q = 1 := by
    simpa [sq] using hsign_sq
  have hpow_2 : (-1 : K) ^ (k * q * 2) = 1 := by
    rw [mul_comm (k * q) 2, pow_mul]; norm_num
  have h1 : (((-1 : K) ^ k) ^ q) ^ 2 = 1 := hsign_sq
  rw [show ((-1 : K) ^ k) ^ q = (-1 : K) ^ (k * q) by rw [pow_mul]] at hpow_q
  ring_nf at *
  rw [hpow_2]
  ring

/-- **Slater's reversal formula** for `Hypergeometric.generalized` at `z ≠ 0` over any
topological characteristic-zero field `K`. -/
theorem generalized_reversal {K : Type*} [Field K] [CharZero K] [TopologicalSpace K] {p q : ℕ}
    (n : ℕ) (a : Fin p → K) (b : Fin q → K) {z : K} (hz : z ≠ 0)
    (ha : ∀ i, (ascPochhammer K n).eval (a i) ≠ 0)
    (hb : ∀ j, (ascPochhammer K n).eval (b j) ≠ 0) :
    generalized (Fin.cons (-(n : K)) a) b z =
      (-z) ^ n *
        ((∏ i, (ascPochhammer K n).eval (a i)) / (∏ j, (ascPochhammer K n).eval (b j))) *
        generalized (Fin.cons (-(n : K)) (fun j ↦ 1 - b j - n))
          (fun i ↦ 1 - a i - n) ((-1 : K) ^ (p + q) / z) := by
  rw [← terminatingGeneralized_eq_generalized (m := n) (i₀ := 0) b z (by simp),
    ← terminatingGeneralized_eq_generalized (m := n) (i₀ := 0) (fun i ↦ 1 - a i - n)
      ((-1 : K) ^ (p + q) / z) (by simp)]
  exact terminatingGeneralized_reversal n a b hz ha hb

/-- **Unit-argument Slater reversal formula** for terminating `ₚ₊₁F_p(-n, a; b; 1)` over any
characteristic-zero field `K`. -/
theorem terminatingGeneralized_reversal_one {K : Type*} [Field K] [CharZero K] {p : ℕ}
    (n : ℕ) (a b : Fin p → K)
    (ha : ∀ i, (ascPochhammer K n).eval (a i) ≠ 0)
    (hb : ∀ j, (ascPochhammer K n).eval (b j) ≠ 0) :
    terminatingGeneralized n (Fin.cons (-(n : K)) a) b 1 =
      (-1 : K) ^ n *
        ((∏ i, (ascPochhammer K n).eval (a i)) / (∏ j, (ascPochhammer K n).eval (b j))) *
        terminatingGeneralized n (Fin.cons (-(n : K)) (fun j ↦ 1 - b j - n))
          (fun i ↦ 1 - a i - n) 1 := by
  have h := terminatingGeneralized_reversal n a b (one_ne_zero (α := K)) ha hb
  have hsign : (-1 : K) ^ (p + p) / 1 = 1 := by
    rw [div_one, ← two_mul, pow_mul]; norm_num
  simpa only [hsign] using h

/-- **Unit-argument Slater reversal formula** for `Hypergeometric.generalized` of type
`ₚ₊₁F_p(-n, a; b; 1)` over any topological characteristic-zero field `K`. -/
theorem generalized_reversal_one {K : Type*} [Field K] [CharZero K] [TopologicalSpace K] {p : ℕ}
    (n : ℕ) (a b : Fin p → K)
    (ha : ∀ i, (ascPochhammer K n).eval (a i) ≠ 0)
    (hb : ∀ j, (ascPochhammer K n).eval (b j) ≠ 0) :
    generalized (Fin.cons (-(n : K)) a) b 1 =
      (-1 : K) ^ n *
        ((∏ i, (ascPochhammer K n).eval (a i)) / (∏ j, (ascPochhammer K n).eval (b j))) *
        generalized (Fin.cons (-(n : K)) (fun j ↦ 1 - b j - n))
          (fun i ↦ 1 - a i - n) 1 := by
  rw [← terminatingGeneralized_eq_generalized (m := n) (i₀ := 0) b 1 (by simp),
    ← terminatingGeneralized_eq_generalized (m := n) (i₀ := 0) (fun i ↦ 1 - a i - n) 1 (by simp)]
  exact terminatingGeneralized_reversal_one n a b ha hb

/-! ### 2. Partial Fractions and Rising-Factorial Polynomial Moments -/

/-- **Partial-fraction decomposition** of `P(x) / ∏ i, (x + β i)` over any field `K` when
`β : ι → K` is injective: there exists a polynomial quotient `S : K[X]` vanishing whenever
`P.natDegree < Fintype.card ι` and satisfying `S.natDegree + Fintype.card ι ≤ P.natDegree` when
`S ≠ 0`, such that `P(x) / ∏ i, (x + β i) = S(x) + ∑ i, (P(-β i) / ∏ j ≠ i, (β j - β i)) /
(x + β i)` away from the poles `-β i`. -/
theorem exists_poly_partialFraction {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : K[X]) {β : ι → K} (hβ : Function.Injective β) :
    ∃ S : K[X], (P.natDegree < Fintype.card ι → S = 0) ∧
      (S ≠ 0 → S.natDegree + Fintype.card ι ≤ P.natDegree) ∧
      ∀ x : K, (∀ i, x + β i ≠ 0) →
        P.eval x / (∏ i, (x + β i)) =
          S.eval x + ∑ i, (P.eval (-β i) / ∏ j ∈ univ.erase i, (β j - β i)) / (x + β i) := by
  let Q : K[X] := ∏ i : ι, (X + C (β i))
  have hQ_monic : Q.Monic := monic_prod_of_monic univ _ fun i _ ↦ monic_X_add_C (β i)
  have hQ_natDeg : Q.natDegree = Fintype.card ι := by
    rw [natDegree_prod_of_monic _ _ (fun i _ ↦ monic_X_add_C (β i))]
    simp
  have hQ_deg : Q.degree = (Fintype.card ι : WithBot ℕ) := by
    rw [degree_eq_natDegree hQ_monic.ne_zero, hQ_natDeg]
  have hQ_eval : ∀ x : K, Q.eval x = ∏ i : ι, (x + β i) := fun x ↦ by
    simp [Q, eval_prod]
  let S : K[X] := P /ₘ Q
  let R : K[X] := P %ₘ Q
  have hdiv : R + Q * S = P := modByMonic_add_div P Q
  have hR_deg : R.degree < (Fintype.card ι : WithBot ℕ) :=
    hQ_deg ▸ degree_modByMonic_lt P hQ_monic
  have hS_deg : S ≠ 0 → S.natDegree + Fintype.card ι ≤ P.natDegree := by
    intro hS0
    have hQS_deg : (Q * S).degree = (Fintype.card ι : WithBot ℕ) + S.degree := by
      rw [degree_mul, hQ_deg]
    have hlt : R.degree < (Q * S).degree := by
      rw [hQS_deg, degree_eq_natDegree hS0]
      exact lt_of_lt_of_le hR_deg (by exact_mod_cast Nat.le_add_right _ _)
    have hP_deg : P.degree = (Q * S).degree := by
      rw [← hdiv, add_comm, degree_add_eq_left_of_degree_lt hlt]
    have hP_nat : P.natDegree = (Q * S).natDegree := by
      rw [natDegree, natDegree, hP_deg]
    rw [hP_nat, natDegree_mul hQ_monic.ne_zero hS0, hQ_natDeg]
    omega
  have hS_zero : P.natDegree < Fintype.card ι → S = 0 := by
    intro hlt
    by_contra hS0
    have := hS_deg hS0
    omega
  refine ⟨S, hS_zero, hS_deg, ?_⟩
  let L : K[X] := ∑ i : ι,
    C (P.eval (-β i) / ∏ j ∈ univ.erase i, (β j - β i)) *
      ∏ j ∈ univ.erase i, (X + C (β j))
  have hR_eq_L : R = L := by
    have hL_deg : L.degree < (Fintype.card ι : WithBot ℕ) := by
      refine lt_of_le_of_lt (degree_sum_le univ _) ?_
      rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
      intro i _
      have hprod_monic : (∏ j ∈ univ.erase i, (X + C (β j))).Monic :=
        monic_prod_of_monic _ _ fun j _ ↦ monic_X_add_C (β j)
      have hprod_deg : (∏ j ∈ univ.erase i, (X + C (β j))).degree =
          ((univ.erase i).card : WithBot ℕ) := by
        rw [degree_eq_natDegree hprod_monic.ne_zero,
          natDegree_prod_of_monic _ _ fun j _ ↦ monic_X_add_C (β j)]
        simp
      have hcard_lt : (univ.erase i).card < Fintype.card ι := by
        have hcard_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
        rw [card_erase_of_mem (mem_univ i), card_univ]
        omega
      set ci : K := P.eval (-β i) / ∏ j ∈ univ.erase i, (β j - β i)
      set Pi : K[X] := ∏ j ∈ univ.erase i, (X + C (β j))
      have hmul_le : (C ci * Pi).degree ≤ (0 : WithBot ℕ) + Pi.degree :=
        (degree_mul_le (C ci) Pi).trans (add_le_add_left degree_C_le Pi.degree)
      rw [zero_add, hprod_deg] at hmul_le
      exact lt_of_le_of_lt hmul_le (WithBot.coe_lt_coe.mpr hcard_lt)
    have hdiff_deg : (R - L).degree < (Fintype.card ι : WithBot ℕ) :=
      lt_of_le_of_lt (degree_sub_le R L) (max_lt hR_deg hL_deg)
    have hdiff_eval : ∀ k : ι, (R - L).eval (-β k) = 0 := by
      intro k
      have hQk : Q.eval (-β k) = 0 := by
        rw [hQ_eval]
        exact prod_eq_zero (mem_univ k) (neg_add_cancel (β k))
      have hRk : R.eval (-β k) = P.eval (-β k) := by
        have := congrArg (eval (-β k)) hdiv
        simp only [eval_add, eval_mul, hQk, zero_mul, add_zero] at this
        exact this
      have hLk : L.eval (-β k) = P.eval (-β k) := by
        have hsum_eval : L.eval (-β k) = ∑ i : ι,
            (P.eval (-β i) / ∏ j ∈ univ.erase i, (β j - β i)) *
              ∏ j ∈ univ.erase i, (-β k + β j) := by
          rw [show L.eval (-β k) = evalRingHom (-β k) L from rfl, map_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          simp [eval_mul, eval_C, eval_prod]
        rw [hsum_eval, sum_eq_single k]
        · have hden : (∏ j ∈ univ.erase k, (β j - β k)) ≠ 0 :=
            prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (fun h ↦ (mem_erase.mp hj).1 (hβ h))
          have hprod_eq : (∏ j ∈ univ.erase k, (-β k + β j)) =
              ∏ j ∈ univ.erase k, (β j - β k) :=
            prod_congr rfl fun j _ ↦ by ring
          rw [hprod_eq, div_mul_cancel₀ _ hden]
        · intro i _ hik
          have hk_mem : k ∈ univ.erase i := mem_erase.mpr ⟨hik.symm, mem_univ k⟩
          have hz0 : ∏ j ∈ univ.erase i, (-β k + β j) = 0 :=
            prod_eq_zero hk_mem (neg_add_cancel (β k))
          rw [hz0, mul_zero]
        · intro hk_abs; exact (hk_abs (mem_univ k)).elim
      rw [eval_sub, hRk, hLk, sub_self]
    classical
    by_contra hne
    have hdiff_ne : R - L ≠ 0 := sub_ne_zero.mpr hne
    have hinj : Function.Injective (fun k : ι ↦ -β k) := neg_injective.comp hβ
    have hsub : univ.image (fun k : ι ↦ -β k) ⊆ (R - L).roots.toFinset := by
      intro y hy
      rcases mem_image.mp hy with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hdiff_ne]
      exact hdiff_eval k
    have hcard_le : Fintype.card ι ≤ (R - L).natDegree :=
      calc Fintype.card ι = (univ.image (fun k : ι ↦ -β k)).card := by
            rw [card_image_of_injective _ hinj, card_univ]
        _ ≤ (R - L).roots.toFinset.card := card_le_card hsub
        _ ≤ (R - L).roots.card := Multiset.toFinset_card_le _
        _ ≤ (R - L).natDegree := card_roots' _
    have hnat_lt : (R - L).natDegree < Fintype.card ι := by
      rw [degree_eq_natDegree hdiff_ne] at hdiff_deg
      exact WithBot.coe_lt_coe.mp hdiff_deg
    omega
  intro x hx
  have hQx_ne : Q.eval x ≠ 0 := by
    rw [hQ_eval]
    exact prod_ne_zero_iff.mpr fun i _ ↦ hx i
  have hP_eval : P.eval x = Q.eval x * S.eval x + L.eval x := by
    have := congrArg (eval x) hdiv
    simp only [eval_add, eval_mul, hR_eq_L] at this
    linear_combination -this
  have hL_eval : L.eval x = ∑ i : ι,
      (P.eval (-β i) / ∏ j ∈ univ.erase i, (β j - β i)) *
        ∏ j ∈ univ.erase i, (x + β j) := by
    rw [show L.eval x = evalRingHom x L from rfl, map_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp [eval_mul, eval_C, eval_prod]
  rw [← hQ_eval x, hP_eval, add_div, mul_div_cancel_left₀ _ hQx_ne, hL_eval, sum_div]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  have hsplit : Q.eval x = (x + β i) * ∏ j ∈ univ.erase i, (x + β j) := by
    rw [hQ_eval, mul_prod_erase univ (fun j ↦ x + β j) (mem_univ i)]
  have hprod_ne : (∏ j ∈ univ.erase i, (x + β j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ hx j
  rw [hsplit]
  field_simp [hx i, hprod_ne]

end Hypergeometric

namespace Complex

private lemma sum_range_ascPochhammer_div_factorial (c : ℂ) (N : ℕ) :
    ∑ m ∈ range (N + 1), (ascPochhammer ℂ m).eval c / (m ! : ℂ) =
      (ascPochhammer ℂ N).eval (c + 1) / (N ! : ℂ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, TauCeti.ascPochhammer_succ_eval_left, ascPochhammer_succ_eval,
      Nat.factorial_succ]
    have hN : (N ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.factorial_ne_zero
    have hN1 : ((N : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    push_cast
    field_simp [hN, hN1]
    ring

private lemma ascPochhammer_eval_eq_inv_Gamma_mul_Gamma {a : ℂ} {n : ℕ} (hn : ‖a‖ < (n : ℝ)) :
    (ascPochhammer ℂ n).eval a = (Gamma a)⁻¹ * Gamma ((n : ℂ) + a) := by
  by_cases ha : ∃ m : ℕ, a = -(m : ℂ)
  · rcases ha with ⟨m, rfl⟩
    have hmn : m < n := by
      have h1 : (m : ℝ) < (n : ℝ) := by simpa using hn
      exact_mod_cast h1
    rw [ascPochhammer_eval_neg_natCast_of_lt hmn, Gamma_neg_nat_eq_zero, inv_zero, zero_mul]
  · push Not at ha
    have hGa : Gamma a ≠ 0 := Gamma_ne_zero ha
    have h := Gamma_add_nat_div_Gamma_eq (n := n) a ha
    rw [add_comm a (n : ℂ)] at h
    rw [← h, div_eq_inv_mul]

private lemma norm_ascPochhammer_div_factorial_bound {R : ℝ} :
    ∃ B ≥ 0, ∃ N : ℕ, ∀ a : ℂ, ‖a‖ ≤ R → ∀ n : ℕ, N ≤ n →
      ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ)‖ ≤ B * (n : ℝ) ^ (a.re - 1) := by
  let R' : ℝ := max R 1
  have hR' : 0 ≤ R' := le_trans zero_le_one (le_max_right R 1)
  have hcompact : IsCompact (Metric.closedBall (0 : ℂ) R) := isCompact_closedBall 0 R
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
    differentiable_one_div_Gamma.continuous.continuousOn
  let B : ℝ := 3 * max C 0
  let N : ℕ := max (⌈R⌉₊ + 1) (⌈8 + 6 * R' ^ 2 + 2 * R'⌉₊ + 1)
  refine ⟨B, by positivity, N, fun a ha n hn ↦ ?_⟩
  have hRn : ‖a‖ < (n : ℝ) := by
    have h1 : (⌈R⌉₊ + 1 : ℕ) ≤ n := le_trans (le_max_left _ _) hn
    have h2 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have h3 : (⌈R⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hst : 8 + 6 * R' ^ 2 + 2 * R' ≤ (n : ℝ) := by
    have h1 : (⌈8 + 6 * R' ^ 2 + 2 * R'⌉₊ + 1 : ℕ) ≤ n := le_trans (le_max_right _ _) hn
    have h2 : 8 + 6 * R' ^ 2 + 2 * R' ≤ (⌈8 + 6 * R' ^ 2 + 2 * R'⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : (⌈8 + 6 * R' ^ 2 + 2 * R'⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
    intro h0; rw [h0, Nat.cast_zero] at hn_pos; exact lt_irrefl 0 hn_pos)
  have ha' : ‖a‖ ≤ R' := ha.trans (le_max_left R 1)
  have h1' : ‖(1 : ℂ)‖ ≤ R' := by rw [norm_one]; exact le_max_right R 1
  have hratio := PaperLib.Complex.norm_gamma_ratio_div_cpow_sub_one_le hR' hst ha' h1'
  have hratio_le_two :
      ‖Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + 1) / ((n : ℂ) ^ (a - 1)) - 1‖ ≤ 2 := by
    refine hratio.trans ?_
    rw [div_le_iff₀ hn_pos]
    linarith
  have hdiv_le_three :
      ‖Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + 1) / ((n : ℂ) ^ (a - 1))‖ ≤ 3 := by
    have htri := norm_add_le
      (Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + 1) / ((n : ℂ) ^ (a - 1)) - 1) 1
    rw [sub_add_cancel, norm_one] at htri
    linarith
  have hcpow_ne : (n : ℂ) ^ (a - 1) ≠ 0 := by
    rw [cpow_def_of_ne_zero hn_ne]; exact exp_ne_zero _
  have hcpow_norm : ‖(n : ℂ) ^ (a - 1)‖ = (n : ℝ) ^ (a.re - 1) := by
    rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn_pos, sub_re, one_re]
  have hG_le : ‖Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + 1)‖ ≤ 3 * (n : ℝ) ^ (a.re - 1) := by
    have hmul : Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + 1) =
        (Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + 1) / ((n : ℂ) ^ (a - 1))) *
          ((n : ℂ) ^ (a - 1)) :=
      (div_mul_cancel₀ _ hcpow_ne).symm
    rw [hmul, norm_mul, hcpow_norm]
    exact mul_le_mul_of_nonneg_right hdiv_le_three (Real.rpow_nonneg hn_pos.le _)
  have hinvG : ‖(Gamma a)⁻¹‖ ≤ max C 0 :=
    (hC a (by simpa [Metric.mem_closedBall, dist_zero_right] using ha)).trans (le_max_left C 0)
  rw [ascPochhammer_eval_eq_inv_Gamma_mul_Gamma hRn, ← Gamma_nat_eq_factorial n, mul_div_assoc,
    norm_mul]
  calc ‖(Gamma a)⁻¹‖ * ‖Gamma ((n : ℂ) + a) / Gamma ((n : ℂ) + 1)‖
      ≤ max C 0 * (3 * (n : ℝ) ^ (a.re - 1)) :=
        mul_le_mul hinvG hG_le (norm_nonneg _) (le_max_right C 0)
    _ = B * (n : ℝ) ^ (a.re - 1) := by ring

private lemma tendsto_ascPochhammer_add_one_div_factorial_zero {c : ℂ} (hc : c.re < 0) :
    Tendsto (fun N : ℕ ↦ (ascPochhammer ℂ N).eval (c + 1) / (N ! : ℂ)) atTop (𝓝 0) := by
  obtain ⟨B, _, N₀, hbound⟩ := norm_ascPochhammer_div_factorial_bound (R := ‖c + 1‖)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun N : ℕ ↦ B * (N : ℝ) ^ c.re) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (neg_pos.mpr hc)).comp
      tendsto_natCast_atTop_atTop).const_mul B
    simpa [mul_zero] using h1
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have h := hbound (c + 1) le_rfl N hN
  simpa [add_re, one_re] using h

private lemma summable_norm_ascPochhammer_div_factorial {c : ℂ} (hc : c.re < 0) :
    Summable (fun m : ℕ ↦ ‖(ascPochhammer ℂ m).eval c / (m ! : ℂ)‖) := by
  obtain ⟨B, _, N₀, hbound⟩ := norm_ascPochhammer_div_factorial_bound (R := ‖c‖)
  have hmaj : Summable (fun m : ℕ ↦ B * (m : ℝ) ^ (c.re - 1)) :=
    (Real.summable_nat_rpow.mpr (by linarith)).mul_left B
  refine (summable_nat_add_iff N₀).mp ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_nat_add_iff N₀).mpr hmaj)
  exact hbound c le_rfl (m + N₀) (Nat.le_add_left N₀ m)

private lemma hasSum_ascPochhammer_div_factorial_zero {c : ℂ} (hc : c.re < 0) :
    HasSum (fun m : ℕ ↦ (ascPochhammer ℂ m).eval c / (m ! : ℂ)) 0 := by
  have hs : Summable (fun m : ℕ ↦ (ascPochhammer ℂ m).eval c / (m ! : ℂ)) :=
    (summable_norm_ascPochhammer_div_factorial hc).of_norm
  have h1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ range (N + 1), (ascPochhammer ℂ m).eval c / (m ! : ℂ))
      atTop (𝓝 (∑' m : ℕ, (ascPochhammer ℂ m).eval c / (m ! : ℂ))) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N : ℕ ↦ ∑ m ∈ range (N + 1), (ascPochhammer ℂ m).eval c / (m ! : ℂ))
      atTop (𝓝 0) :=
    (tendsto_ascPochhammer_add_one_div_factorial_zero hc).congr
      (fun N ↦ (sum_range_ascPochhammer_div_factorial c N).symm)
  rw [← tendsto_nhds_unique h1 h2]
  exact hs.hasSum

/-- **Vanishing of rising-factorial falling-factorial moments**: for any `a : ℂ` and `d : ℕ` with
`(d : ℝ) < (-a).re`, `∑ n, ((a)_n / n!) * n.descFactorial d = 0` unconditionally in `ℂ`. -/
theorem hasSum_ascPochhammer_div_factorial_mul_descFactorial_zero {a : ℂ} {d : ℕ}
    (ha : (d : ℝ) < (-a).re) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (n ! : ℂ) * (n.descFactorial d : ℂ)) 0 := by
  have hre : (a + (d : ℂ)).re < 0 := by
    rw [neg_re] at ha
    rw [add_re, natCast_re]
    linarith
  have hshift :
      ∀ m : ℕ,
        (ascPochhammer ℂ (m + d)).eval a / ((m + d)! : ℂ) * ((m + d).descFactorial d : ℂ) =
          (ascPochhammer ℂ d).eval a * ((ascPochhammer ℂ m).eval (a + d) / (m ! : ℂ)) := by
    intro m
    have hpoch : (ascPochhammer ℂ (m + d)).eval a =
        (ascPochhammer ℂ d).eval a * (ascPochhammer ℂ m).eval (a + d) := by
      rw [Nat.add_comm m d, TauCeti.ascPochhammer_add_eval]
    have hdesc : ((m + d).descFactorial d : ℂ) * (m ! : ℂ) = ((m + d)! : ℂ) := by
      have hnat : (m + d).descFactorial d * m ! = (m + d)! := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
        have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left d m)
        rw [Nat.add_sub_cancel] at hch
        linarith
      exact_mod_cast hnat
    have hm_ne : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hmd_ne : ((m + d)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m + d).factorial_ne_zero
    rw [hpoch, ← hdesc]
    field_simp [hm_ne, hmd_ne]
  have hzero_init :
      ∑ n ∈ range d, (ascPochhammer ℂ n).eval a / (n ! : ℂ) * (n.descFactorial d : ℂ) = 0 := by
    refine sum_eq_zero fun n hn ↦ ?_
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hn), Nat.cast_zero, mul_zero]
  have hsum := (hasSum_ascPochhammer_div_factorial_zero hre).mul_left ((ascPochhammer ℂ d).eval a)
  rw [mul_zero] at hsum
  have hshift_sum :
      HasSum (fun m : ℕ ↦ (ascPochhammer ℂ (m + d)).eval a / ((m + d)! : ℂ) *
        ((m + d).descFactorial d : ℂ)) 0 :=
    hsum.congr_fun fun m ↦ hshift m
  have hfull := (hasSum_nat_add_iff (f := fun n : ℕ ↦
      (ascPochhammer ℂ n).eval a / (n ! : ℂ) * (n.descFactorial d : ℂ)) d).mp hshift_sum
  rwa [hzero_init, zero_add] at hfull

/-- **Vanishing of rising-factorial polynomial moments**: for any `a : ℂ` and `S : ℂ[X]` such that
`S = 0` or `(S.natDegree : ℝ) < (-a).re`, `∑ n, ((a)_n / n!) * S.eval n = 0` unconditionally in
`ℂ`. -/
theorem hasSum_ascPochhammer_div_factorial_mul_poly_eval_zero {a : ℂ} (S : ℂ[X])
    (hS : S = 0 ∨ (S.natDegree : ℝ) < (-a).re) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (n ! : ℂ) * S.eval (n : ℂ)) 0 := by
  suffices h : ∀ k : ℕ, ∀ P : ℂ[X], P.natDegree ≤ k → (P = 0 ∨ (P.natDegree : ℝ) < (-a).re) →
      HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (n ! : ℂ) * P.eval (n : ℂ)) 0 from
    h S.natDegree S le_rfl hS
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro P hPk hP
    rcases hP with rfl | hPdeg
    · simp
    · let d : ℕ := P.natDegree
      let c : ℂ := P.leadingCoeff
      let T : ℂ[X] := P - C c * descPochhammer ℂ d
      have hdesc_monic : (descPochhammer ℂ d).Monic := monic_descPochhammer ℂ d
      have hdesc_deg : (descPochhammer ℂ d).natDegree = d := descPochhammer_natDegree ℂ d
      have hdesc_sum :
          HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (n ! : ℂ) *
            (C c * descPochhammer ℂ d).eval (n : ℂ)) 0 := by
        have h1 := (hasSum_ascPochhammer_div_factorial_mul_descFactorial_zero hPdeg).mul_left c
        rw [mul_zero] at h1
        refine h1.congr_fun fun n ↦ ?_
        rw [eval_mul, eval_C, descPochhammer_eval_eq_descFactorial]
        ring
      have hT_sum :
          HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (n ! : ℂ) * T.eval (n : ℂ)) 0 := by
        by_cases hT0 : T = 0
        · rw [hT0]; simp
        · have hP0 : P ≠ 0 := by
            intro h0; apply hT0; simp [T, c, d, h0]
          have hc0 : c ≠ 0 := leadingCoeff_ne_zero.mpr hP0
          have hQ_deg : (C c * descPochhammer ℂ d).natDegree = d := by
            rw [natDegree_C_mul hc0, hdesc_deg]
          have hQ_coeff : (C c * descPochhammer ℂ d).coeff d = c := by
            rw [coeff_C_mul, show (descPochhammer ℂ d).coeff d = (descPochhammer ℂ d).leadingCoeff
              from by rw [leadingCoeff, hdesc_deg], hdesc_monic.leadingCoeff, mul_one]
          have hT_lt : T.natDegree < d := by
            have hle : T.natDegree ≤ d :=
              (natDegree_sub_le P _).trans (max_le le_rfl hQ_deg.le)
            refine lt_of_le_of_ne hle fun heq ↦ ?_
            have hcoeff : T.coeff d = 0 := by
              rw [coeff_sub, show P.coeff d = c from rfl, hQ_coeff, sub_self]
            exact leadingCoeff_ne_zero.mpr hT0 (by rwa [leadingCoeff, heq])
          have hT_real : (T.natDegree : ℝ) < (-a).re :=
            lt_trans (Nat.cast_lt.mpr hT_lt) hPdeg
          exact ih T.natDegree (lt_of_lt_of_le hT_lt hPk) T le_rfl (Or.inr hT_real)
      have hadd := hT_sum.add hdesc_sum
      rw [add_zero] at hadd
      refine hadd.congr_fun fun n ↦ ?_
      have heval : P.eval (n : ℂ) = T.eval (n : ℂ) + (C c * descPochhammer ℂ d).eval (n : ℂ) := by
        simp [T]
      rw [heval, mul_add]

/-! ### 3. Karp–Prilepkina Summation Theorem -/

/-- Upper parameter vector `(a, f₁ + m₁, …, fᵣ + mᵣ, b₁, …, bₗ)` of length `r + l + 1` for the
Karp–Prilepkina generalized hypergeometric series `_{r+l+1}F_{r+l}`. -/
def kpUpper {r l : ℕ} (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ) (b : Fin l → ℂ) :
    Fin (r + l + 1) → ℂ :=
  Fin.cons a (Fin.append (fun j ↦ f j + m j) b)

/-- Definitional expansion of `Complex.kpUpper`. -/
theorem kpUpper_def {r l : ℕ} (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ) (b : Fin l → ℂ) :
    kpUpper a f m b = Fin.cons a (Fin.append (fun j ↦ f j + m j) b) := by rfl

@[simp, grind =]
theorem kpUpper_zero {r l : ℕ} (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ) (b : Fin l → ℂ) :
    kpUpper a f m b 0 = a := by rfl

@[simp, grind =]
theorem kpUpper_succ {r l : ℕ} (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ) (b : Fin l → ℂ)
    (i : Fin (r + l)) :
    kpUpper a f m b i.succ = Fin.append (fun j ↦ f j + m j) b i := by rfl

/-- Lower parameter vector `(f₁, …, fᵣ, b₁ + k₁, …, bₗ + kₗ)` of length `r + l` for the
Karp–Prilepkina generalized hypergeometric series `_{r+l+1}F_{r+l}`. -/
def kpLower {r l : ℕ} (f : Fin r → ℂ) (b : Fin l → ℂ) (k : Fin l → ℕ) : Fin (r + l) → ℂ :=
  Fin.append f (fun q ↦ b q + k q)

/-- Definitional expansion of `Complex.kpLower`. -/
theorem kpLower_def {r l : ℕ} (f : Fin r → ℂ) (b : Fin l → ℂ) (k : Fin l → ℕ) :
    kpLower f b k = Fin.append f (fun q ↦ b q + k q) := by rfl

@[simp, grind =]
theorem kpLower_castAdd {r l : ℕ} (f : Fin r → ℂ) (b : Fin l → ℂ) (k : Fin l → ℕ) (j : Fin r) :
    kpLower f b k (Fin.castAdd l j) = f j := by
  exact Fin.append_left f (fun q ↦ b q + k q) j

@[simp, grind =]
theorem kpLower_natAdd {r l : ℕ} (f : Fin r → ℂ) (b : Fin l → ℂ) (k : Fin l → ℕ) (q : Fin l) :
    kpLower f b k (Fin.natAdd r q) = b q + k q := by
  exact Fin.append_right f (fun q ↦ b q + k q) q

/-- Pole shift `β_{q, s} = b_q + s` indexed by `Σ q : Fin l, Fin (k q)` in the Karp–Prilepkina
partial-fraction expansion. -/
def kpBeta {l : ℕ} (b : Fin l → ℂ) (k : Fin l → ℕ) (i : Σ q : Fin l, Fin (k q)) : ℂ :=
  b i.1 + (i.2 : ℕ)

/-- Definitional expansion of `Complex.kpBeta`. -/
theorem kpBeta_def {l : ℕ} (b : Fin l → ℂ) (k : Fin l → ℕ) :
    kpBeta b k = fun i ↦ b i.1 + (i.2 : ℕ) := by rfl

@[simp, grind =]
theorem kpBeta_apply {l : ℕ} (b : Fin l → ℂ) (k : Fin l → ℕ) (i : Σ q : Fin l, Fin (k q)) :
    kpBeta b k i = b i.1 + (i.2 : ℕ) := by rfl

private lemma ascPochhammer_eval_eq_prod_fin {R : Type*} [CommSemiring R] (k : ℕ) (w : R) :
    (ascPochhammer R k).eval w = ∏ s : Fin k, (w + (s : ℕ)) := by
  rw [Fin.prod_univ_eq_prod_range (fun s : ℕ ↦ w + (s : R)) k]
  induction k with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, prod_range_succ, ih]

private lemma ascPochhammer_eval_ne_zero_of_forall {K : Type*} [Field K] {w : K} (d : ℕ)
    (hw : ∀ t : ℕ, w + (t : K) ≠ 0) : (ascPochhammer K d).eval w ≠ 0 := by
  rw [ascPochhammer_eval_eq_prod_fin]
  exact prod_ne_zero_iff.mpr fun s _ ↦ hw s

/-- Algebraic factorization of the `n`-th term of the Karp–Prilepkina unit-argument hypergeometric
series into a constant Pochhammer ratio, the binomial factor `(a)_n / n!`, and a rational function
of `n` with numerator `∏ j, (f j + n)_{m j}` and simple denominator `∏ i, (n + kpBeta b k i)`. -/
theorem kpCoeff_eq_mul_div {r l : ℕ} (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ)
    (b : Fin l → ℂ) (k : Fin l → ℕ) (n : ℕ)
    (hf : ∀ j : Fin r, ∀ t : ℕ, f j + t ≠ 0)
    (hb : ∀ q : Fin l, ∀ t : ℕ, b q + t ≠ 0) :
    Hypergeometric.generalizedCoeff (kpUpper a f m b) (kpLower f b k) 1 n =
      ((∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q)) /
        (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))) *
      ((ascPochhammer ℂ n).eval a / (n ! : ℂ)) *
      ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j + n)) /
        ∏ i : Σ q : Fin l, Fin (k q), ((n : ℂ) + kpBeta b k i)) := by
  have hfm_ne : (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ ascPochhammer_eval_ne_zero_of_forall (m j) (hf j)
  have hfn_ne : (∏ j : Fin r, (ascPochhammer ℂ n).eval (f j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ ↦ ascPochhammer_eval_ne_zero_of_forall n (hf j)
  have hbk_ne : (∏ q : Fin l, (ascPochhammer ℂ n).eval (b q + k q)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun q _ ↦ ascPochhammer_eval_ne_zero_of_forall n fun t ↦ by
      simpa [add_assoc, Nat.cast_add] using hb q (k q + t)
  have hbn_ne : (∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q + n)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun q _ ↦ ascPochhammer_eval_ne_zero_of_forall (k q) fun t ↦ by
      simpa [add_assoc, Nat.cast_add] using hb q (n + t)
  have hfac_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hbeta_prod :
      (∏ i : Σ q : Fin l, Fin (k q), ((n : ℂ) + kpBeta b k i)) =
        ∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q + n) := by
    rw [Fintype.prod_sigma]
    refine prod_congr rfl fun q _ ↦ ?_
    rw [ascPochhammer_eval_eq_prod_fin]
    refine prod_congr rfl fun s _ ↦ by simp only [kpBeta_apply]; ring
  have hf_id :
      (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j)) *
          (∏ j : Fin r, (ascPochhammer ℂ n).eval (f j + m j)) =
        (∏ j : Fin r, (ascPochhammer ℂ n).eval (f j)) *
          (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j + n)) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [← TauCeti.ascPochhammer_add_eval, ← TauCeti.ascPochhammer_add_eval,
      Nat.add_comm]
  have hb_id :
      (∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q)) *
          (∏ q : Fin l, (ascPochhammer ℂ n).eval (b q + k q)) =
        (∏ q : Fin l, (ascPochhammer ℂ n).eval (b q)) *
          (∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q + n)) := by
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun q _ ↦ ?_
    rw [← TauCeti.ascPochhammer_add_eval, ← TauCeti.ascPochhammer_add_eval,
      Nat.add_comm]
  rw [Hypergeometric.generalizedCoeff_def, one_pow, mul_one, Fin.prod_univ_succ, kpUpper_zero]
  simp_rw [kpUpper_succ, kpLower_def]
  rw [Fin.prod_univ_add, Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, hbeta_prod]
  field_simp [hfm_ne, hfn_ne, hbk_ne, hbn_ne, hfac_ne]
  linear_combination
    (ascPochhammer ℂ n).eval a * (∏ q, (ascPochhammer ℂ n).eval (b q)) *
        (∏ q, (ascPochhammer ℂ (k q)).eval (b q + n)) * hf_id -
      (ascPochhammer ℂ n).eval a * (∏ j, (ascPochhammer ℂ n).eval (f j)) *
        (∏ j, (ascPochhammer ℂ (m j)).eval (f j + n)) * hb_id

private lemma norm_kpRational_le {r l : ℕ} (f : Fin r → ℂ) (m : Fin r → ℕ)
    (b : Fin l → ℂ) (k : Fin l → ℕ) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      ‖(∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j + n)) /
          ∏ i : Σ q : Fin l, Fin (k q), ((n : ℂ) + kpBeta b k i)‖ ≤
        (2 : ℝ) ^ ((∑ j, m j) + (∑ q, k q)) *
          (n : ℝ) ^ (((∑ j, m j : ℕ) : ℝ) - ((∑ q, k q : ℕ) : ℝ)) := by
  let Mf : ℝ := univ.sup' (by exact ⟨(), mem_univ ()⟩) (fun _ : Unit ↦ 0) +
    ∑ j : Fin r, (‖f j‖ + (m j : ℝ))
  let Mb : ℝ := ∑ i : Σ q : Fin l, Fin (k q), ‖kpBeta b k i‖
  let N₁ : ℕ := max 1 (max (⌈Mf⌉₊ + 1) (⌈2 * Mb⌉₊ + 1))
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_Mf : Mf ≤ (n : ℝ) := by
    have h1 : (⌈Mf⌉₊ + 1 : ℕ) ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have h2 : (⌈Mf⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil Mf]
  have hn_Mb : 2 * Mb ≤ (n : ℝ) := by
    have h1 : (⌈2 * Mb⌉₊ + 1 : ℕ) ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have h2 : (⌈2 * Mb⌉₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (2 * Mb)]
  have hnum : ‖∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j + n)‖ ≤
      (2 * (n : ℝ)) ^ (∑ j : Fin r, m j) := by
    rw [norm_prod, ← prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ ?_
    rw [ascPochhammer_eval_eq_prod_fin, norm_prod]
    calc ∏ s : Fin (m j), ‖f j + (n : ℂ) + (s : ℕ)‖
        ≤ ∏ _s : Fin (m j), (2 * (n : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦ ?_
          have hfj : ‖f j‖ + (m j : ℝ) ≤ Mf := by
            have hsingle : ‖f j‖ + (m j : ℝ) ≤ ∑ i : Fin r, (‖f i‖ + (m i : ℝ)) :=
              single_le_sum (f := fun i : Fin r ↦ ‖f i‖ + (m i : ℝ))
                (fun i _ ↦ add_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) (mem_univ j)
            dsimp only [Mf]
            linarith [show univ.sup' ⟨(), mem_univ ()⟩ (fun _ : Unit ↦ (0 : ℝ)) = 0 by simp]
          have hs_le : ((s : ℕ) : ℝ) ≤ (m j : ℝ) := by exact_mod_cast s.isLt.le
          have htri1 : ‖f j + (n : ℂ) + (s : ℕ)‖ ≤ ‖f j + (n : ℂ)‖ + ‖((s : ℕ) : ℂ)‖ :=
            norm_add_le (f j + (n : ℂ)) ((s : ℕ) : ℂ)
          have htri2 : ‖f j + (n : ℂ)‖ ≤ ‖f j‖ + ‖(n : ℂ)‖ := norm_add_le (f j) (n : ℂ)
          rw [Complex.norm_natCast] at htri1 htri2
          linarith
      _ = (2 * (n : ℝ)) ^ (m j) := by rw [prod_const, card_univ, Fintype.card_fin]
  have hden : ((n : ℝ) / 2) ^ (∑ q : Fin l, k q) ≤
      ‖∏ i : Σ q : Fin l, Fin (k q), ((n : ℂ) + kpBeta b k i)‖ := by
    have hcard : Fintype.card (Σ q : Fin l, Fin (k q)) = ∑ q : Fin l, k q := by
      simp [Fintype.card_sigma]
    rw [norm_prod, ← hcard, ← card_univ, ← prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_
    have hi_le : ‖kpBeta b k i‖ ≤ Mb :=
      single_le_sum (fun _ _ ↦ norm_nonneg _) (mem_univ i)
    have hrev' : (n : ℝ) - ‖kpBeta b k i‖ ≤ ‖(n : ℂ) + kpBeta b k i‖ := by
      have := norm_sub_le ((n : ℂ) + kpBeta b k i) (kpBeta b k i)
      rw [add_sub_cancel_right, Complex.norm_natCast] at this
      linarith
    linarith
  have hden_pos : (0 : ℝ) < ((n : ℝ) / 2) ^ (∑ q : Fin l, k q) := by positivity
  rw [norm_div]
  calc ‖∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j + n)‖ /
          ‖∏ i : Σ q : Fin l, Fin (k q), ((n : ℂ) + kpBeta b k i)‖
      ≤ (2 * (n : ℝ)) ^ (∑ j, m j) / ((n : ℝ) / 2) ^ (∑ q, k q) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ = (2 : ℝ) ^ ((∑ j, m j) + (∑ q, k q)) *
          ((n : ℝ) ^ (∑ j, m j) / (n : ℝ) ^ (∑ q, k q)) := by
        rw [mul_pow, div_pow, pow_add]; field_simp
    _ = (2 : ℝ) ^ ((∑ j, m j) + (∑ q, k q)) *
          (n : ℝ) ^ (((∑ j, m j : ℕ) : ℝ) - ((∑ q, k q : ℕ) : ℝ)) := by
        rw [Real.rpow_sub hn_pos, Real.rpow_natCast, Real.rpow_natCast]

private lemma norm_kpCoeff_uniform_bound {r l : ℕ} (f : Fin r → ℂ) (m : Fin r → ℕ)
    (b : Fin l → ℂ) (k : Fin l → ℕ)
    (hf : ∀ j : Fin r, ∀ t : ℕ, f j + t ≠ 0)
    (hb : ∀ q : Fin l, ∀ t : ℕ, b q + t ≠ 0)
    {R ε : ℝ} :
    ∃ C ≥ 0, ∃ N : ℕ, ∀ a : ℂ, ‖a‖ ≤ R →
      ε ≤ ((∑ q, (k q : ℂ)) - a - (∑ j, (m j : ℂ))).re →
      ∀ n : ℕ, N ≤ n →
        ‖Hypergeometric.generalizedCoeff (kpUpper a f m b) (kpLower f b k) 1 n‖ ≤
          C * (n : ℝ) ^ (-(1 + ε)) := by
  obtain ⟨B, hB, N₀, hPoch⟩ := norm_ascPochhammer_div_factorial_bound (R := R)
  obtain ⟨N₁, hRat⟩ := norm_kpRational_le f m b k
  let C₀ : ℝ := ‖(∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q)) /
      (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))‖
  let C : ℝ := C₀ * B * (2 : ℝ) ^ ((∑ j, m j) + (∑ q, k q))
  refine ⟨C, by positivity, max 1 (max N₀ N₁), fun a ha hε n hn ↦ ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn0 : N₀ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1' : N₁ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  rw [kpCoeff_eq_mul_div a f m b k n hf hb, norm_mul, norm_mul]
  have h1 := hPoch a ha n hn0
  have h2 := hRat n hn1'
  have hexp : a.re - 1 + (((∑ j, m j : ℕ) : ℝ) - ((∑ q, k q : ℕ) : ℝ)) ≤ -(1 + ε) := by
    have hre : ((∑ q, (k q : ℂ)) - a - (∑ j, (m j : ℂ))).re =
        ((∑ q, k q : ℕ) : ℝ) - a.re - ((∑ j, m j : ℕ) : ℝ) := by
      simp [sub_re, re_sum]
    linarith
  calc C₀ * ‖(ascPochhammer ℂ n).eval a / (n ! : ℂ)‖ *
          ‖(∏ j, (ascPochhammer ℂ (m j)).eval (f j + n)) /
            ∏ i : Σ q : Fin l, Fin (k q), ((n : ℂ) + kpBeta b k i)‖
      ≤ C₀ * (B * (n : ℝ) ^ (a.re - 1)) *
          ((2 : ℝ) ^ ((∑ j, m j) + (∑ q, k q)) *
            (n : ℝ) ^ (((∑ j, m j : ℕ) : ℝ) - ((∑ q, k q : ℕ) : ℝ))) := by
        gcongr
    _ = C * ((n : ℝ) ^ (a.re - 1) *
          (n : ℝ) ^ (((∑ j, m j : ℕ) : ℝ) - ((∑ q, k q : ℕ) : ℝ))) := by
        dsimp only [C]; ring
    _ = C * (n : ℝ) ^ (a.re - 1 + (((∑ j, m j : ℕ) : ℝ) - ((∑ q, k q : ℕ) : ℝ))) := by
        rw [← Real.rpow_add hn_pos]
    _ ≤ C * (n : ℝ) ^ (-(1 + ε)) := by
        gcongr

/-- **Absolute summability** of the Karp–Prilepkina generalized hypergeometric series at `z = 1`
under the non-pole condition `f j + n ≠ 0` and the convergence condition
`0 < ((∑ q, (k q : ℂ)) - a - (∑ j, (m j : ℂ))).re`. -/
theorem summable_norm_kpCoeff {r l : ℕ} (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ)
    (b : Fin l → ℂ) (k : Fin l → ℕ)
    (hf : ∀ j : Fin r, ∀ n : ℕ, f j + n ≠ 0)
    (hconv : 0 < ((∑ q, (k q : ℂ)) - a - (∑ j, (m j : ℂ))).re) :
    Summable (fun n : ℕ ↦
      ‖Hypergeometric.generalizedCoeff (kpUpper a f m b) (kpLower f b k) 1 n‖) := by
  by_cases hball : ∀ q : Fin l, ∀ t : ℕ, b q + t ≠ 0
  · let ε : ℝ := ((∑ q, (k q : ℂ)) - a - (∑ j, (m j : ℂ))).re
    obtain ⟨C, _, N, hbound⟩ := norm_kpCoeff_uniform_bound f m b k hf hball (R := ‖a‖) (ε := ε)
    have hmaj : Summable (fun n : ℕ ↦ C * (n : ℝ) ^ (-(1 + ε))) :=
      (Real.summable_nat_rpow.mpr (by dsimp only [ε]; linarith)).mul_left C
    refine (summable_nat_add_iff N).mp ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ hbound a le_rfl le_rfl (n + N) (Nat.le_add_left N n))
      ((summable_nat_add_iff N).mpr hmaj)
  · push Not at hball
    rcases hball with ⟨q₀, t₀, hqt⟩
    have hbq : b q₀ = -(t₀ : ℂ) := eq_neg_of_add_eq_zero_left hqt
    refine summable_of_ne_finset_zero (s := range (t₀ + 1)) fun n hn ↦ ?_
    have hlt : t₀ < n := Nat.lt_of_not_ge fun hle ↦ hn (mem_range.mpr (Nat.lt_succ_of_le hle))
    have hup : kpUpper a f m b (Fin.natAdd r q₀).succ = -(t₀ : ℂ) := by
      simp [kpUpper_succ, hbq]
    rw [Hypergeometric.generalizedCoeff_neg_natCast_eq_zero_of_lt _ 1 hup hlt, norm_zero]

private lemma differentiable_ascPochhammer_eval (n : ℕ) :
    Differentiable ℂ (fun w : ℂ ↦ (ascPochhammer ℂ n).eval w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmul : Differentiable ℂ (fun w : ℂ ↦ (ascPochhammer ℂ n).eval w * (w + (n : ℂ))) :=
      ih.mul (differentiable_id.add (differentiable_const (n : ℂ)))
    simpa only [ascPochhammer_succ_eval] using hmul

private lemma analyticOnNhd_kpSeries {r l : ℕ} (f : Fin r → ℂ) (m : Fin r → ℕ)
    (b : Fin l → ℂ) (k : Fin l → ℕ)
    (hf : ∀ j : Fin r, ∀ n : ℕ, f j + n ≠ 0)
    (hb : ∀ q : Fin l, ∀ n : ℕ, b q + n ≠ 0) :
    AnalyticOnNhd ℂ
      (fun a : ℂ ↦ Hypergeometric.generalized (kpUpper a f m b) (kpLower f b k) 1)
      {a : ℂ | a.re < ((∑ q, k q : ℕ) : ℝ) - ((∑ j, m j : ℕ) : ℝ)} := by
  set M : ℝ := ((∑ q, k q : ℕ) : ℝ) - ((∑ j, m j : ℕ) : ℝ)
  have hopen : IsOpen {a : ℂ | a.re < M} := isOpen_lt continuous_re continuous_const
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro a₀ ha₀
  have hgap : 0 < M - a₀.re := sub_pos.mpr ha₀
  let δ : ℝ := (M - a₀.re) / 2
  have hδ : 0 < δ := half_pos hgap
  let R : ℝ := ‖a₀‖ + δ
  obtain ⟨C, _, N, hbound⟩ := norm_kpCoeff_uniform_bound f m b k hf hb (R := R) (ε := δ)
  let C₀ : ℝ := ‖(∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q)) /
      (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))‖
  let u : ℕ → ℝ := fun n ↦
    if N ≤ n then C * (n : ℝ) ^ (-(1 + δ))
    else C₀ * ((∏ s ∈ range n, (R + (s : ℝ))) / (n ! : ℝ)) *
      ‖(∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j + n)) /
        ∏ i : Σ q : Fin l, Fin (k q), ((n : ℂ) + kpBeta b k i)‖
  have hu : Summable u := by
    have hmaj : Summable (fun n : ℕ ↦ C * (n : ℝ) ^ (-(1 + δ))) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left C
    refine (summable_nat_add_iff N).mp ?_
    exact ((summable_nat_add_iff N).mpr hmaj).congr fun n ↦ by
      simp [u, Nat.le_add_left N n]
  have hF_diff : ∀ n : ℕ, DifferentiableOn ℂ
      (fun a : ℂ ↦ Hypergeometric.generalizedCoeff (kpUpper a f m b) (kpLower f b k) 1 n)
      (Metric.ball a₀ δ) := by
    intro n
    have hfn : (fun a : ℂ ↦ Hypergeometric.generalizedCoeff (kpUpper a f m b) (kpLower f b k) 1 n) =
        fun a : ℂ ↦
          ((∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q)) /
            (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))) *
          ((ascPochhammer ℂ n).eval a / (n ! : ℂ)) *
          ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j + n)) /
            ∏ i : Σ q : Fin l, Fin (k q), ((n : ℂ) + kpBeta b k i)) :=
      funext fun a ↦ kpCoeff_eq_mul_div a f m b k n hf hb
    rw [hfn]
    exact (((differentiable_const _).mul ((differentiable_ascPochhammer_eval n).div_const _)).mul
      (differentiable_const _)).differentiableOn
  have hF_le : ∀ n : ℕ, ∀ w ∈ Metric.ball a₀ δ,
      ‖Hypergeometric.generalizedCoeff (kpUpper w f m b) (kpLower f b k) 1 n‖ ≤ u n := by
    intro n w hw
    have hw_dist : ‖w - a₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hw_norm : ‖w‖ ≤ R := by
      have h1 := norm_add_le (w - a₀) a₀
      rw [sub_add_cancel] at h1
      dsimp only [R]
      linarith
    have hw_re : δ ≤ ((∑ q, (k q : ℂ)) - w - (∑ j, (m j : ℂ))).re := by
      have hsub : w.re - a₀.re ≤ ‖w - a₀‖ := by
        simpa [sub_re] using re_le_norm (w - a₀)
      have hre : ((∑ q, (k q : ℂ)) - w - (∑ j, (m j : ℂ))).re = M - w.re := by
        simp only [M, sub_re, re_sum, natCast_re, Nat.cast_sum]
        ring
      rw [hre]
      have hδ_def : δ = (M - a₀.re) / 2 := rfl
      linarith
    dsimp only [u]
    split_ifs with hn
    · exact hbound w hw_norm hw_re n hn
    · rw [kpCoeff_eq_mul_div w f m b k n hf hb, norm_mul, norm_mul]
      have hpoch_le : ‖(ascPochhammer ℂ n).eval w / (n ! : ℂ)‖ ≤
          (∏ s ∈ range n, (R + (s : ℝ))) / (n ! : ℝ) := by
        rw [norm_div, Complex.norm_natCast]
        gcongr
        rw [ascPochhammer_eval_eq_prod_fin, norm_prod,
          ← Fin.prod_univ_eq_prod_range (fun s : ℕ ↦ R + (s : ℝ)) n]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun s _ ↦ ?_
        have htri := norm_add_le w ((s : ℕ) : ℂ)
        rw [Complex.norm_natCast] at htri
        linarith
      gcongr
  have hdiff_ball := differentiableOn_tsum_of_summable_norm hu hF_diff Metric.isOpen_ball hF_le
  have hdiff_at : DifferentiableAt ℂ
      (fun a : ℂ ↦ Hypergeometric.generalized (kpUpper a f m b) (kpLower f b k) 1) a₀ :=
    hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
  exact hdiff_at.differentiableWithinAt

private lemma kp_base_regime {r l : ℕ} (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ)
    (b : Fin l → ℂ) (k : Fin l → ℕ)
    (hβ : Function.Injective (kpBeta b k))
    (hf : ∀ j : Fin r, ∀ n : ℕ, f j + n ≠ 0)
    (hb : ∀ q : Fin l, ∀ n : ℕ, b q + n ≠ 0)
    (ha_re : a.re < 0)
    (hconv : 0 < ((∑ q, (k q : ℂ)) - a - (∑ j, (m j : ℂ))).re) :
    (Gamma (1 - a))⁻¹ * Hypergeometric.generalized (kpUpper a f m b) (kpLower f b k) 1 =
      ((∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q)) /
        (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))) *
      ∑ i : Σ q : Fin l, Fin (k q),
        (Gamma (kpBeta b k i) / Gamma (kpBeta b k i - a + 1)) *
        ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - kpBeta b k i)) /
          ∏ j ∈ univ.erase i, (kpBeta b k j - kpBeta b k i)) := by
  let P : ℂ[X] := ∏ j : Fin r, (ascPochhammer ℂ (m j)).comp (X + C (f j))
  have hP_eval : ∀ x : ℂ, P.eval x = ∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j + x) := by
    intro x
    simp only [P, eval_prod, eval_comp, eval_add, eval_X, eval_C]
    refine prod_congr rfl fun j _ ↦ by rw [add_comm]
  have hP_deg : P.natDegree ≤ ∑ j : Fin r, m j := by
    refine (natDegree_prod_le univ _).trans ?_
    refine sum_le_sum fun j _ ↦ ?_
    have hcomp := natDegree_comp_le (p := ascPochhammer ℂ (m j)) (q := X + C (f j))
    rw [ascPochhammer_natDegree, natDegree_X_add_C, mul_one] at hcomp
    exact hcomp
  obtain ⟨S, _, hSdeg, hPF⟩ := Hypergeometric.exists_poly_partialFraction P hβ
  have hS_cond : S = 0 ∨ (S.natDegree : ℝ) < (-a).re := by
    by_cases hS0 : S = 0
    · exact Or.inl hS0
    · right
      have hcard : Fintype.card (Σ q : Fin l, Fin (k q)) = ∑ q : Fin l, k q := by
        simp [Fintype.card_sigma]
      have hnat : S.natDegree + ∑ q : Fin l, k q ≤ ∑ j : Fin r, m j :=
        (hcard ▸ hSdeg hS0).trans hP_deg
      have hreal : (S.natDegree : ℝ) + ((∑ q, k q : ℕ) : ℝ) ≤ ((∑ j, m j : ℕ) : ℝ) := by
        exact_mod_cast hnat
      have hre : ((∑ q, (k q : ℂ)) - a - (∑ j, (m j : ℂ))).re =
          ((∑ q, k q : ℕ) : ℝ) - a.re - ((∑ j, m j : ℕ) : ℝ) := by
        simp [sub_re, re_sum]
      rw [neg_re]
      linarith
  have hS_sum : HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (n ! : ℂ) * S.eval (n : ℂ)) 0 :=
    hasSum_ascPochhammer_div_factorial_mul_poly_eval_zero S hS_cond
  have hterm_gauss : ∀ i : Σ q : Fin l, Fin (k q),
      HasSum (fun n : ℕ ↦ (ascPochhammer ℂ n).eval a / (n ! : ℂ) * (1 / ((n : ℂ) + kpBeta b k i)))
        (Gamma (kpBeta b k i) * Gamma (1 - a) / Gamma (kpBeta b k i - a + 1)) := by
    intro i
    have hβ_ne : ∀ t : ℕ, kpBeta b k i + (t : ℂ) ≠ 0 := fun t ↦ by
      simp only [kpBeta_apply]
      simpa [add_assoc, Nat.cast_add] using hb i.1 ((i.2 : ℕ) + t)
    have hβ0 : kpBeta b k i ≠ 0 := by simpa using hβ_ne 0
    have hc1 : ∀ n : ℕ, (kpBeta b k i + 1) + (n : ℂ) ≠ 0 := fun n ↦ by
      simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hβ_ne (n + 1)
    have hcab : 0 < ((kpBeta b k i + 1) - a - kpBeta b k i).re := by
      rw [show kpBeta b k i + 1 - a - kpBeta b k i = 1 - a by ring, sub_re, one_re]
      linarith
    have hG := (hasSum_ordinaryHypergeometricCoefficient (a := a) (b := kpBeta b k i)
      (c := kpBeta b k i + 1) hc1 hcab).mul_left (kpBeta b k i)⁻¹
    have hval : (kpBeta b k i)⁻¹ *
        (Gamma (kpBeta b k i + 1) * Gamma (kpBeta b k i + 1 - a - kpBeta b k i) /
          (Gamma (kpBeta b k i + 1 - a) * Gamma (kpBeta b k i + 1 - kpBeta b k i))) =
        Gamma (kpBeta b k i) * Gamma (1 - a) / Gamma (kpBeta b k i - a + 1) := by
      rw [Gamma_add_one _ hβ0,
        show kpBeta b k i + 1 - a - kpBeta b k i = 1 - a by ring,
        show kpBeta b k i + 1 - a = kpBeta b k i - a + 1 by ring,
        show kpBeta b k i + 1 - kpBeta b k i = 1 by ring, Gamma_one, mul_one]
      field_simp [hβ0]
    rw [hval] at hG
    refine hG.congr_fun fun n ↦ ?_
    have hβn_ne : (n : ℂ) + kpBeta b k i ≠ 0 := by
      rw [add_comm]; exact hβ_ne n
    have hp1_ne : (ascPochhammer ℂ n).eval (kpBeta b k i + 1) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_forall n hc1
    have hstep : (ascPochhammer ℂ n).eval (kpBeta b k i) * (kpBeta b k i + (n : ℂ)) =
        kpBeta b k i * (ascPochhammer ℂ n).eval (kpBeta b k i + 1) := by
      rw [← ascPochhammer_succ_eval, TauCeti.ascPochhammer_succ_eval_left]
    have hrat : (kpBeta b k i)⁻¹ * ((ascPochhammer ℂ n).eval (kpBeta b k i) *
        ((ascPochhammer ℂ n).eval (kpBeta b k i + 1))⁻¹) = 1 / ((n : ℂ) + kpBeta b k i) := by
      field_simp [hβ0, hp1_ne, hβn_ne]
      linear_combination hstep
    simp only [ordinaryHypergeometricCoefficient]
    rw [← hrat]
    ring
  let res : (Σ q : Fin l, Fin (k q)) → ℂ := fun i ↦
    (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - kpBeta b k i)) /
      ∏ j ∈ univ.erase i, (kpBeta b k j - kpBeta b k i)
  have hsum_res :
      HasSum (fun n : ℕ ↦ ∑ i : Σ q : Fin l, Fin (k q),
        res i * ((ascPochhammer ℂ n).eval a / (n ! : ℂ) * (1 / ((n : ℂ) + kpBeta b k i))))
        (∑ i : Σ q : Fin l, Fin (k q),
          res i * (Gamma (kpBeta b k i) * Gamma (1 - a) / Gamma (kpBeta b k i - a + 1))) :=
    hasSum_sum fun i _ ↦ (hterm_gauss i).mul_left (res i)
  have hsum_comb := (hS_sum.add hsum_res).mul_left
    ((∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q)) /
      (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j)))
  rw [zero_add] at hsum_comb
  have hsum_kp :
      HasSum (Hypergeometric.generalizedCoeff (kpUpper a f m b) (kpLower f b k) 1)
        (((∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q)) /
          (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))) *
        ∑ i : Σ q : Fin l, Fin (k q),
          res i * (Gamma (kpBeta b k i) * Gamma (1 - a) / Gamma (kpBeta b k i - a + 1))) := by
    refine hsum_comb.congr_fun fun n ↦ ?_
    rw [kpCoeff_eq_mul_div a f m b k n hf hb, mul_assoc]
    congr 1
    have hxn : ∀ i : Σ q : Fin l, Fin (k q), (n : ℂ) + kpBeta b k i ≠ 0 := fun i ↦ by
      simp only [kpBeta_apply]
      simpa [add_assoc, Nat.cast_add, add_comm (n : ℂ)] using hb i.1 ((i.2 : ℕ) + n)
    have hpf := hPF (n : ℂ) hxn
    rw [hP_eval (n : ℂ)] at hpf
    rw [hpf, mul_add, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ ↦ ?_
    have hPneg : P.eval (-kpBeta b k i) =
        ∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - kpBeta b k i) := by
      rw [hP_eval (-kpBeta b k i)]
      refine prod_congr rfl fun j _ ↦ by rw [sub_eq_add_neg]
    dsimp only [res]
    rw [hPneg]; ring
  have h1a_re : 0 < (1 - a).re := by rw [sub_re, one_re]; linarith
  have hG1a_ne : Gamma (1 - a) ≠ 0 := Gamma_ne_zero fun n hn ↦ by
    have := congrArg Complex.re hn
    rw [neg_re, natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Hypergeometric.generalized_def, hsum_kp.tsum_eq, ← mul_assoc,
    mul_comm (Gamma (1 - a))⁻¹, mul_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  dsimp only [res]
  field_simp [hG1a_ne]

/-- **Regularized Karp–Prilepkina summation theorem**: for any parameters `a : ℂ`, `f : Fin r → ℂ`,
`m : Fin r → ℕ`, `b : Fin l → ℂ`, `k : Fin l → ℕ` with injective pole shifts `kpBeta b k`,
non-pole lower shifts `f j + n ≠ 0` and `b q + n ≠ 0`, and `0 < ((∑ q, k q) - a - (∑ j, m j)).re`,
the regularized series `(Γ(1 - a))⁻¹ * _{r+l+1}F_{r+l}(1)` equals the finite Gamma-ratio residue
sum throughout the entire convergence half-plane (including at poles `1 - a ∈ -ℕ₀`, where both sides
vanish). -/
theorem karpPrilepkina_regularized {r l : ℕ} (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ)
    (b : Fin l → ℂ) (k : Fin l → ℕ)
    (hβ : Function.Injective (kpBeta b k))
    (hf : ∀ j : Fin r, ∀ n : ℕ, f j + n ≠ 0)
    (hb : ∀ q : Fin l, ∀ n : ℕ, b q + n ≠ 0)
    (hconv : 0 < ((∑ q, (k q : ℂ)) - a - (∑ j, (m j : ℂ))).re) :
    (Gamma (1 - a))⁻¹ * Hypergeometric.generalized (kpUpper a f m b) (kpLower f b k) 1 =
      ((∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q)) /
        (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))) *
      ∑ i : Σ q : Fin l, Fin (k q),
        (Gamma (kpBeta b k i) / Gamma (kpBeta b k i - a + 1)) *
        ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - kpBeta b k i)) /
          ∏ j ∈ univ.erase i, (kpBeta b k j - kpBeta b k i)) := by
  set M : ℝ := ((∑ q, k q : ℕ) : ℝ) - ((∑ j, m j : ℕ) : ℝ)
  set U : Set ℂ := {w : ℂ | w.re < M}
  have hU_open : IsOpen U := isOpen_lt continuous_re continuous_const
  have hU_preconn : IsPreconnected U := (convex_halfSpace_re_lt M).isPreconnected
  let lhs : ℂ → ℂ := fun w ↦
    (Gamma (1 - w))⁻¹ * Hypergeometric.generalized (kpUpper w f m b) (kpLower f b k) 1
  let rhs : ℂ → ℂ := fun w ↦
    ((∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q)) /
      (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))) *
    ∑ i : Σ q : Fin l, Fin (k q),
      (Gamma (kpBeta b k i) / Gamma (kpBeta b k i - w + 1)) *
      ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - kpBeta b k i)) /
        ∏ j ∈ univ.erase i, (kpBeta b k j - kpBeta b k i))
  have hlhs_an : AnalyticOnNhd ℂ lhs U := by
    have hinv : AnalyticOnNhd ℂ (fun w : ℂ ↦ (Gamma (1 - w))⁻¹) U :=
      (differentiable_one_div_Gamma.comp
        ((differentiable_const (1 : ℂ)).sub differentiable_id)).differentiableOn.analyticOnNhd
          hU_open
    exact hinv.mul (analyticOnNhd_kpSeries f m b k hf hb)
  have hrhs_an : AnalyticOnNhd ℂ rhs U := by
    refine DifferentiableOn.analyticOnNhd ?_ hU_open
    refine (Differentiable.differentiableOn ?_)
    refine (differentiable_const _).mul (Differentiable.fun_sum fun i _ ↦ ?_)
    have h1 : Differentiable ℂ
        (fun w : ℂ ↦ Gamma (kpBeta b k i) / Gamma (kpBeta b k i - w + 1)) := by
      simp_rw [div_eq_mul_inv]
      exact (differentiable_const _).mul
        (differentiable_one_div_Gamma.comp
          (((differentiable_const _).sub differentiable_id).add (differentiable_const _)))
    exact h1.mul (differentiable_const _)
  let t₀ : ℝ := min 0 M
  let a₀ : ℂ := ((t₀ - 1 : ℝ) : ℂ)
  have ha₀_U : a₀ ∈ U := by
    simp only [U, Set.mem_ofPred_eq, a₀, ofReal_re]
    linarith [min_le_right 0 M]
  have ha_U : a ∈ U := by
    have hre : ((∑ q, (k q : ℂ)) - a - (∑ j, (m j : ℂ))).re = M - a.re := by
      simp only [M, sub_re, re_sum, natCast_re, Nat.cast_sum]
      ring
    simp only [U, Set.mem_ofPred_eq]
    linarith
  have hev : lhs =ᶠ[𝓝 a₀] rhs := by
    have hmem : {w : ℂ | w.re < t₀} ∈ 𝓝 a₀ :=
      (isOpen_lt continuous_re continuous_const).mem_nhds (by simp [a₀])
    refine Eventually.mono hmem fun w hw ↦ ?_
    have hw0 : w.re < 0 := lt_of_lt_of_le hw (min_le_left 0 M)
    have hwM : w.re < M := lt_of_lt_of_le hw (min_le_right 0 M)
    have hwconv : 0 < ((∑ q, (k q : ℂ)) - w - (∑ j, (m j : ℂ))).re := by
      have hre : ((∑ q, (k q : ℂ)) - w - (∑ j, (m j : ℂ))).re = M - w.re := by
        simp only [M, sub_re, re_sum, natCast_re, Nat.cast_sum]
        ring
      linarith
    exact kp_base_regime w f m b k hβ hf hb hw0 hwconv
  exact hlhs_an.eqOn_of_preconnected_of_eventuallyEq hrhs_an hU_preconn ha₀_U hev ha_U

/-- **Karp–Prilepkina summation theorem** for unit-argument generalized hypergeometric series with
integral parameter differences: under injective shifts `kpBeta b k`, non-pole conditions
`f j + n ≠ 0`, `b q + n ≠ 0`, `1 - a ≠ -n`, and `0 < ((∑ q, k q) - a - (∑ j, m j)).re`,
`_{r+l+1}F_{r+l}(a, f + m, b; f, b + k; 1)` evaluates as an explicit finite Gamma-ratio sum. -/
theorem karpPrilepkina_summation {r l : ℕ} (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ)
    (b : Fin l → ℂ) (k : Fin l → ℕ)
    (hβ : Function.Injective (kpBeta b k))
    (hf : ∀ j : Fin r, ∀ n : ℕ, f j + n ≠ 0)
    (hb : ∀ q : Fin l, ∀ n : ℕ, b q + n ≠ 0)
    (ha : ∀ n : ℕ, 1 - a ≠ -(n : ℂ))
    (hconv : 0 < ((∑ q, (k q : ℂ)) - a - (∑ j, (m j : ℂ))).re) :
    Hypergeometric.generalized (kpUpper a f m b) (kpLower f b k) 1 =
      Gamma (1 - a) *
        ((∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q)) /
          (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))) *
        ∑ i : Σ q : Fin l, Fin (k q),
          (Gamma (kpBeta b k i) / Gamma (kpBeta b k i - a + 1)) *
          ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - kpBeta b k i)) /
            ∏ j ∈ univ.erase i, (kpBeta b k j - kpBeta b k i)) := by
  have hG : Gamma (1 - a) ≠ 0 := Gamma_ne_zero ha
  have hreg := karpPrilepkina_regularized a f m b k hβ hf hb hconv
  have hmul := congrArg (fun z : ℂ ↦ Gamma (1 - a) * z) hreg
  rw [← mul_assoc, mul_inv_cancel₀ hG, one_mul] at hmul
  rw [hmul, mul_assoc]

/-- **`HasSum` form of the Karp–Prilepkina summation theorem** for unit-argument generalized
hypergeometric series with integral parameter differences. -/
theorem hasSum_karpPrilepkina {r l : ℕ} (a : ℂ) (f : Fin r → ℂ) (m : Fin r → ℕ)
    (b : Fin l → ℂ) (k : Fin l → ℕ)
    (hβ : Function.Injective (kpBeta b k))
    (hf : ∀ j : Fin r, ∀ n : ℕ, f j + n ≠ 0)
    (hb : ∀ q : Fin l, ∀ n : ℕ, b q + n ≠ 0)
    (ha : ∀ n : ℕ, 1 - a ≠ -(n : ℂ))
    (hconv : 0 < ((∑ q, (k q : ℂ)) - a - (∑ j, (m j : ℂ))).re) :
    HasSum (Hypergeometric.generalizedCoeff (kpUpper a f m b) (kpLower f b k) 1)
      (Gamma (1 - a) *
        ((∏ q : Fin l, (ascPochhammer ℂ (k q)).eval (b q)) /
          (∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j))) *
        ∑ i : Σ q : Fin l, Fin (k q),
          (Gamma (kpBeta b k i) / Gamma (kpBeta b k i - a + 1)) *
          ((∏ j : Fin r, (ascPochhammer ℂ (m j)).eval (f j - kpBeta b k i)) /
            ∏ j ∈ univ.erase i, (kpBeta b k j - kpBeta b k i))) := by
  have hs := (summable_norm_kpCoeff a f m b k hf hconv).of_norm
  rw [← karpPrilepkina_summation a f m b k hβ hf hb ha hconv, Hypergeometric.generalized_def]
  exact hs.hasSum

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

/-- Terminating non-vacuity witness for `Complex.karpPrilepkina_summation`: at `r = 1`, `l = 1`,
`a = -1`, `f = ![2]`, `m = ![1]`, `b = ![1]`, `k = ![2]`, the `₃F₂(-1, 3, 1; 2, 3; 1)` sum equals
`1 / 2`. -/
theorem karpPrilepkina_witness_terminating :
    Hypergeometric.generalized (kpUpper (-1 : ℂ) ![2] ![1] ![1])
      (kpLower ![2] ![1] ![2]) 1 = 1 / 2 := by
  have hβ : Function.Injective (kpBeta ![(1 : ℂ)] ![2]) := by
    rintro ⟨q₁, s₁⟩ ⟨q₂, s₂⟩ h
    fin_cases q₁; fin_cases q₂; fin_cases s₁ <;> fin_cases s₂ <;> simp_all [kpBeta_apply]
  have hf : ∀ j : Fin 1, ∀ n : ℕ, (![(2 : ℂ)] j) + n ≠ 0 := fun j n h ↦ by
    fin_cases j
    have := congrArg Complex.re h
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb : ∀ q : Fin 1, ∀ n : ℕ, (![(1 : ℂ)] q) + n ≠ 0 := fun q n h ↦ by
    fin_cases q
    have := congrArg Complex.re h
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha : ∀ n : ℕ, (1 : ℂ) - (-1 : ℂ) ≠ -(n : ℂ) := fun n h ↦ by
    have := congrArg Complex.re h
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hconv : 0 < ((∑ q : Fin 1, ((![2] q : ℕ) : ℂ)) - (-1 : ℂ) -
      (∑ j : Fin 1, ((![1] j : ℕ) : ℂ))).re := by
    norm_num
  rw [karpPrilepkina_summation (-1 : ℂ) ![2] ![1] ![1] ![2] hβ hf hb ha hconv]
  rw [Fintype.sum_sigma, Fin.sum_univ_one, Fin.prod_univ_one, Fin.prod_univ_one]
  change Gamma (1 - -1) *
      ((ascPochhammer ℂ 2).eval 1 / (ascPochhammer ℂ 1).eval 2) *
      ∑ s : Fin 2,
        (Gamma (kpBeta ![(1 : ℂ)] ![2] ⟨0, s⟩) /
          Gamma (kpBeta ![(1 : ℂ)] ![2] ⟨0, s⟩ - (-1 : ℂ) + 1)) *
        ((∏ j : Fin 1, (ascPochhammer ℂ (![1] j)).eval
            (![(2 : ℂ)] j - kpBeta ![(1 : ℂ)] ![2] ⟨0, s⟩)) /
          ∏ j ∈ univ.erase (⟨0, s⟩ : Σ q : Fin 1, Fin (![2] q)),
            (kpBeta ![(1 : ℂ)] ![2] j - kpBeta ![(1 : ℂ)] ![2] ⟨0, s⟩)) = 1 / 2
  rw [Fin.sum_univ_two]
  have he0 : (univ.erase (⟨0, (0 : Fin 2)⟩ : Σ q : Fin 1, Fin (![2] q))) =
      {⟨0, (1 : Fin 2)⟩} := by decide
  have he1 : (univ.erase (⟨0, (1 : Fin 2)⟩ : Σ q : Fin 1, Fin (![2] q))) =
      {⟨0, (0 : Fin 2)⟩} := by decide
  have hG2 : Gamma (2 : ℂ) = 1 := by simp
  have hG3 : Gamma (3 : ℂ) = 2 := by
    rw [show (3 : ℂ) = (2 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  have hG4 : Gamma (4 : ℂ) = 6 := by
    rw [show (4 : ℂ) = (3 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]; norm_num [Nat.factorial]
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero, kpBeta_apply, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, add_zero, he0, he1, prod_singleton, ascPochhammer_one, eval_X,
    ascPochhammer_succ_eval]
  norm_num [hG2, hG3, hG4, Gamma_one]

/-- Non-terminating witness for `Complex.karpPrilepkina_summation` in the analytic-continuation
regime `Re(1 - a) = -1 / 2 < 0`: at `r = 0`, `l = 1`, `a = 3 / 2`, `b = ![1 / 2]`, `k = ![3]`,
`₂F₁(3 / 2, 1 / 2; 7 / 2; 1) = 15 * π / 32`. -/
theorem karpPrilepkina_witness_nonterminating :
    Hypergeometric.generalized (kpUpper (3 / 2 : ℂ) ![] ![] ![1 / 2])
      (kpLower ![] ![1 / 2] ![3]) 1 = 15 * (Real.pi : ℂ) / 32 := by
  have hβ : Function.Injective (kpBeta ![(1 / 2 : ℂ)] ![3]) := by
    rintro ⟨q₁, s₁⟩ ⟨q₂, s₂⟩ h
    fin_cases q₁; fin_cases q₂; fin_cases s₁ <;> fin_cases s₂ <;> simp_all [kpBeta_apply]
  have hf : ∀ j : Fin 0, ∀ n : ℕ, (![] j : ℂ) + n ≠ 0 := fun j ↦ Fin.elim0 j
  have hb : ∀ q : Fin 1, ∀ n : ℕ, (![(1 / 2 : ℂ)] q) + n ≠ 0 := fun q n h ↦ by
    fin_cases q
    have := congrArg Complex.re h
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha : ∀ n : ℕ, (1 : ℂ) - (3 / 2 : ℂ) ≠ -(n : ℂ) := fun n h ↦ by
    have hre := congrArg Complex.re h
    norm_num at hre
    have h2 : (2 * n : ℕ) = 1 := by
      exact_mod_cast (by push_cast; linarith : ((2 * n : ℕ) : ℝ) = (1 : ℝ))
    omega
  have hconv : 0 < ((∑ q : Fin 1, ((![3] q : ℕ) : ℂ)) - (3 / 2 : ℂ) -
      (∑ j : Fin 0, ((![] j : ℕ) : ℂ))).re := by
    norm_num
  rw [karpPrilepkina_summation (3 / 2 : ℂ) ![] ![] ![1 / 2] ![3] hβ hf hb ha hconv]
  rw [Fintype.sum_sigma, Fin.sum_univ_one, Fin.prod_univ_one, Fin.prod_univ_zero]
  change Gamma (1 - 3 / 2) *
      ((ascPochhammer ℂ 3).eval (1 / 2) / 1) *
      ∑ s : Fin 3,
        (Gamma (kpBeta ![(1 / 2 : ℂ)] ![3] ⟨0, s⟩) /
          Gamma (kpBeta ![(1 / 2 : ℂ)] ![3] ⟨0, s⟩ - (3 / 2 : ℂ) + 1)) *
        ((∏ j : Fin 0, (ascPochhammer ℂ (![] j)).eval (![] j - kpBeta ![(1 / 2 : ℂ)] ![3] ⟨0, s⟩)) /
          ∏ j ∈ univ.erase (⟨0, s⟩ : Σ q : Fin 1, Fin (![3] q)),
            (kpBeta ![(1 / 2 : ℂ)] ![3] j - kpBeta ![(1 / 2 : ℂ)] ![3] ⟨0, s⟩)) =
      15 * (Real.pi : ℂ) / 32
  rw [Fin.sum_univ_three]
  have he0 : (univ.erase (⟨0, (0 : Fin 3)⟩ : Σ q : Fin 1, Fin (![3] q))) =
      {⟨0, (1 : Fin 3)⟩, ⟨0, (2 : Fin 3)⟩} := by decide
  have he1 : (univ.erase (⟨0, (1 : Fin 3)⟩ : Σ q : Fin 1, Fin (![3] q))) =
      {⟨0, (0 : Fin 3)⟩, ⟨0, (2 : Fin 3)⟩} := by decide
  have he2 : (univ.erase (⟨0, (2 : Fin 3)⟩ : Σ q : Fin 1, Fin (![3] q))) =
      {⟨0, (0 : Fin 3)⟩, ⟨0, (1 : Fin 3)⟩} := by decide
  have hGm : Gamma (-1 / 2 : ℂ) = -2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    have h := Gamma_add_one (-1 / 2 : ℂ) (by norm_num)
    rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by norm_num, Gamma_one_half_eq] at h
    linear_combination 2 * h
  have hG32 : Gamma (3 / 2 : ℂ) = 1 / 2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num, Gamma_add_one _ (by norm_num),
      Gamma_one_half_eq]
  have hG52 : Gamma (5 / 2 : ℂ) = 3 / 4 * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [show (5 / 2 : ℂ) = (3 / 2 : ℂ) + 1 by norm_num, Gamma_add_one _ (by norm_num), hG32]
    ring
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt_sq : ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) ^ 2 = (Real.pi : ℂ) := by
    rw [sq, ← cpow_add _ _ hpi_ne, show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, cpow_one]
  have hG2 : Gamma (2 : ℂ) = 1 := by simp
  simp only [Fin.prod_univ_zero, div_one, kpBeta_apply, Matrix.cons_val_zero, Fin.val_zero,
    Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, he0, he1, he2]
  rw [prod_pair (by decide), prod_pair (by decide), prod_pair (by decide)]
  simp only [Matrix.cons_val_zero, Fin.val_zero, Fin.val_one, Fin.val_two,
    Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero, ascPochhammer_succ_eval,
    ascPochhammer_zero, eval_one]
  rw [show (1 : ℂ) - 3 / 2 = -1 / 2 by norm_num,
    show (1 / 2 : ℂ) - 3 / 2 + 1 = 0 by norm_num,
    show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num,
    show (3 / 2 : ℂ) - 3 / 2 + 1 = 1 by norm_num,
    show (1 / 2 : ℂ) + 2 = 5 / 2 by norm_num,
    show (5 / 2 : ℂ) - 3 / 2 + 1 = 2 by norm_num,
    Gamma_zero, Gamma_one, hG2, hGm, hG32, hG52]
  have hsimp :
      (-2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ)) *
          (1 * (1 / 2) * (3 / 2) * (5 / 2)) *
          (Gamma (1 / 2) / 0 * (1 / ((3 / 2 - 1 / 2) * (5 / 2 - 1 / 2))) +
            1 / 2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ) / 1 *
              (1 / ((1 / 2 - 3 / 2) * (5 / 2 - 3 / 2))) +
            3 / 4 * (Real.pi : ℂ) ^ (1 / 2 : ℂ) / 1 *
              (1 / ((1 / 2 - 5 / 2) * (3 / 2 - 5 / 2)))) =
        15 / 32 * ((Real.pi : ℂ) ^ (1 / 2 : ℂ)) ^ 2 := by
    rw [div_zero, zero_mul, zero_add]
    ring
  rw [hsimp, hsqrt_sq]
  ring

/-- Sharpness witness for the pole hypothesis `∀ n : ℕ, 1 - a ≠ -n` in
`Complex.karpPrilepkina_summation`: at `r = 0`, `l = 1`, `a = 1`, `b = ![1]`, `k = ![2]`, all
other hypotheses hold and `₂F₁(1, 1; 3; 1) = 2 ≠ 0`, while `Γ(1 - 1) = 0`. -/
theorem karpPrilepkina_sharpness_pos_nat :
    Hypergeometric.generalized (kpUpper (1 : ℂ) ![] ![] ![1])
      (kpLower ![] ![1] ![2]) 1 = 2 ∧ Gamma (1 - (1 : ℂ)) = 0 := by
  refine ⟨?_, by simp⟩
  have hup : kpUpper (1 : ℂ) ![] ![] ![1] = ![1, 1] := by
    funext i
    fin_cases i
    · simp [kpUpper_zero]
    · change kpUpper (1 : ℂ) ![] ![] ![1] (Fin.succ 0) = 1
      rw [kpUpper_succ]
      change Fin.append (fun j : Fin 0 ↦ ![] j + ((![] j : ℕ) : ℂ)) ![(1 : ℂ)] (Fin.natAdd 0 0) = 1
      rw [Fin.append_right]
      simp
  have hlo : kpLower ![] ![(1 : ℂ)] ![2] = ![3] := by
    funext i
    fin_cases i
    change kpLower ![] ![(1 : ℂ)] ![2] (Fin.natAdd 0 0) = 3
    rw [kpLower_natAdd]
    norm_num
  rw [hup, hlo, Hypergeometric.generalized_def]
  have hterm :
      (fun n : ℕ ↦ Hypergeometric.generalizedCoeff ![(1 : ℂ), 1] ![3] 1 n) =
        ordinaryHypergeometricCoefficient (1 : ℂ) 1 3 := by
    funext n
    rw [Hypergeometric.generalizedCoeff_two_one_eq_ordinaryHypergeometricCoefficient, one_pow,
      mul_one]
  rw [hterm]
  exact tsum_ordinaryHypergeometricCoefficient_one_one_three

end Complex

end
