module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Separable

import PaperLib.Analysis.Polynomial.KurtzRealRoots
import Mathlib.Topology.Algebra.Polynomial

/-!
# Binomial Deformed Polynomials and Root Separation

Defines the binomial deformed polynomials
$F_{N, p}(X) = \sum_{j=0}^{N} \binom{N}{j} p^{\binom{j}{2}} X^j \in \mathbb{R}[X]$, establishes
their two-scale polynomial recurrence $F_{N+1, p}(X) = F_{N, p}(X) + X F_{N, p}(p X)$, and proves
by induction on $N$ that for all $0 < p < 1$ and $N \ge 1$ the polynomial $F_{N, p}$ splits into
$N$ simple negative real roots satisfying the strict ratio separation $r_{N, i+1} < r_{N, i} / p$,
inducing rescaled reciprocal roots $c_{N, i} = -1 / (N r_{N, i})$ with $c_{N, i} \le p^i$ and
unit sum $\sum_i c_{N, i} = 1$.

## Main declarations

- `Pantograph.binomDeformedPoly`, `Pantograph.binomDeformedPoly_def`,
  `Pantograph.coeff_binomDeformedPoly`, `Pantograph.eval_binomDeformedPoly`,
  `Pantograph.aeval_binomDeformedPoly`, `Pantograph.binomDeformedPoly_zero`,
  `Pantograph.binomDeformedPoly_one`, `Pantograph.eval_binomDeformedPoly_zero`,
  `Pantograph.binomDeformedPoly_ne_zero`, `Pantograph.natDegree_binomDeformedPoly`,
  `Pantograph.leadingCoeff_binomDeformedPoly`: definition, coefficients, evaluations, and degree of
  `F_{N, p}`.
- `Pantograph.binomDeformedPoly_succ`, `Pantograph.eval_binomDeformedPoly_succ`: two-scale
  polynomial and evaluation recurrences.
- `Pantograph.exists_binomDeformedPoly_roots`, `Pantograph.splits_binomDeformedPoly`,
  `Pantograph.separable_binomDeformedPoly`, `Pantograph.binomDeformedPolyRoots`,
  `Pantograph.strictAnti_binomDeformedPolyRoots`, `Pantograph.binomDeformedPolyRoots_neg`,
  `Pantograph.binomDeformedPolyRoots_succ_lt_div`,
  `Pantograph.binomDeformedPoly_eq_prod_one_sub_div_roots`,
  `Pantograph.binomDeformedPoly_eq_C_mul_prod_X_sub_roots`,
  `Pantograph.eval_binomDeformedPoly_eq_zero_iff`,
  `Pantograph.binomDeformedPolyReciprocals`, `Pantograph.binomDeformedPolyReciprocals_def`,
  `Pantograph.binomDeformedPolyReciprocals_pos`,
  `Pantograph.strictAnti_binomDeformedPolyReciprocals`,
  `Pantograph.aeval_div_natCast_binomDeformedPoly`, `Pantograph.sum_binomDeformedPolyReciprocals`,
  `Pantograph.binomDeformedPolyReciprocals_succ_lt`,
  `Pantograph.binomDeformedPolyReciprocals_le_pow`: real-rootedness, `1 / p` separation, and
  rescaled reciprocal roots for `0 < p < 1` and `1 ≤ N`.

## References

* Asaf Shapira, Mykhaylo Tyomkyn, *Quasirandom Graphs and the Pantograph Equation*,
  arXiv:2101.08173 (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Metric Polynomial Set Topology
open scoped BigOperators Nat

namespace Pantograph

/-! ### 1. Binomial deformed polynomials and their two-scale recurrence -/

section BinomDeformedPoly

/-- The `N`-th binomial deformed polynomial
`∑_{j=0}^N (N.choose j) p ^ (j.choose 2) X ^ j` over `ℝ`. -/
noncomputable def binomDeformedPoly (p : ℝ) (N : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range (N + 1), C ((N.choose j : ℝ) * p ^ j.choose 2) * X ^ j

/-- Definitional unfolding of `Pantograph.binomDeformedPoly`. -/
theorem binomDeformedPoly_def (p : ℝ) (N : ℕ) :
    binomDeformedPoly p N =
      ∑ j ∈ Finset.range (N + 1), C ((N.choose j : ℝ) * p ^ j.choose 2) * X ^ j := by rfl

/-- Unconditional degree-`j` coefficient of `binomDeformedPoly p N`. -/
@[simp, grind =]
theorem coeff_binomDeformedPoly (p : ℝ) (N j : ℕ) :
    (binomDeformedPoly p N).coeff j = (N.choose j : ℝ) * p ^ j.choose 2 := by
  rw [binomDeformedPoly_def, finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hj : j ≤ N
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [Nat.choose_eq_zero_of_lt (by omega : N < j), Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [show j ≠ i by have := Finset.mem_range.mp hi; omega]

/-- Real evaluation of `binomDeformedPoly p N` at `x : ℝ`. -/
@[simp]
theorem eval_binomDeformedPoly (p : ℝ) (N : ℕ) (x : ℝ) :
    (binomDeformedPoly p N).eval x =
      ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * p ^ j.choose 2 * x ^ j := by
  rw [binomDeformedPoly_def, eval_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-- Complex evaluation (`Polynomial.aeval`) of `binomDeformedPoly p N` at `z : ℂ`. -/
theorem aeval_binomDeformedPoly (p : ℝ) (N : ℕ) (z : ℂ) :
    Polynomial.aeval z (binomDeformedPoly p N) =
      ∑ j ∈ Finset.range (N + 1), (N.choose j : ℂ) * (p : ℂ) ^ j.choose 2 * z ^ j := by
  rw [binomDeformedPoly_def, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [Algebra.algebraMap_eq_smul_one]

/-- The `0`-th binomial deformed polynomial equals `1`. -/
@[simp]
theorem binomDeformedPoly_zero (p : ℝ) : binomDeformedPoly p 0 = 1 := by
  ext j
  rw [coeff_binomDeformedPoly, coeff_one]
  rcases j with _ | j <;> simp

/-- The `1`-st binomial deformed polynomial equals `1 + X`. -/
theorem binomDeformedPoly_one (p : ℝ) : binomDeformedPoly p 1 = 1 + X := by
  ext j
  rw [coeff_binomDeformedPoly, coeff_add, coeff_one, coeff_X]
  rcases j with _ | _ | j
  · simp
  · simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : 1 < j + 2)]; simp

/-- Every binomial deformed polynomial evaluates to `1` at `x = 0`. -/
theorem eval_binomDeformedPoly_zero (p : ℝ) (N : ℕ) : (binomDeformedPoly p N).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_binomDeformedPoly]; simp

/-- Every binomial deformed polynomial is nonzero. -/
theorem binomDeformedPoly_ne_zero (p : ℝ) (N : ℕ) : binomDeformedPoly p N ≠ 0 := fun h0 ↦ by
  have h1 := eval_binomDeformedPoly_zero p N; rw [h0, eval_zero] at h1; exact zero_ne_one h1

/-- For `p ≠ 0`, `binomDeformedPoly p N` has exact `natDegree` equal to `N`. -/
theorem natDegree_binomDeformedPoly {p : ℝ} (hp : p ≠ 0) (N : ℕ) :
    (binomDeformedPoly p N).natDegree = N := by
  refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_)
    (le_natDegree_of_ne_zero (n := N) ?_)
  · rw [coeff_binomDeformedPoly, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero, zero_mul]
  · rw [coeff_binomDeformedPoly, Nat.choose_self, Nat.cast_one, one_mul]; exact pow_ne_zero _ hp

/-- For `p ≠ 0`, the leading coefficient of `binomDeformedPoly p N` is `p ^ N.choose 2`. -/
theorem leadingCoeff_binomDeformedPoly {p : ℝ} (hp : p ≠ 0) (N : ℕ) :
    (binomDeformedPoly p N).leadingCoeff = p ^ N.choose 2 := by
  rw [leadingCoeff, natDegree_binomDeformedPoly hp N, coeff_binomDeformedPoly, Nat.choose_self,
    Nat.cast_one, one_mul]

private lemma choose_succ_two (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private lemma coeff_comp_C_mul_X (P : ℝ[X]) (a : ℝ) (m : ℕ) :
    (P.comp (C a * X)).coeff m = P.coeff m * a ^ m := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => rw [add_comp, coeff_add, coeff_add, ihP, ihQ, add_mul]
  | monomial k b =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul, coeff_X_pow,
      coeff_monomial]
    by_cases hkm : k = m
    · subst hkm; simp [mul_comm b (a ^ k)]
    · simp [Ne.symm hkm]

/-- **Two-scale polynomial recurrence for `binomDeformedPoly`**:
`F_{N+1, p}(X) = F_{N, p}(X) + X * F_{N, p}(p X)`. -/
theorem binomDeformedPoly_succ (p : ℝ) (N : ℕ) :
    binomDeformedPoly p (N + 1) =
      binomDeformedPoly p N + X * (binomDeformedPoly p N).comp (C p * X) := by
  ext (_ | m)
  · simp
  · rw [coeff_add, coeff_X_mul, coeff_comp_C_mul_X, coeff_binomDeformedPoly,
      coeff_binomDeformedPoly, coeff_binomDeformedPoly, Nat.choose_succ_succ, Nat.cast_add,
      choose_succ_two, pow_add]
    ring

/-- **Two-scale evaluation recurrence for `binomDeformedPoly`**:
`F_{N+1, p}(x) = F_{N, p}(x) + x * F_{N, p}(p x)`. -/
theorem eval_binomDeformedPoly_succ (p : ℝ) (N : ℕ) (x : ℝ) :
    (binomDeformedPoly p (N + 1)).eval x =
      (binomDeformedPoly p N).eval x + x * (binomDeformedPoly p N).eval (p * x) := by
  rw [binomDeformedPoly_succ]; simp [eval_comp]

end BinomDeformedPoly

/-! ### 2. Real-rootedness and `1 / p`-separation of `binomDeformedPoly` -/

section BinomRoots

private lemma sign_prod_one_sub_div_pos {N : ℕ} {r : Fin N → ℝ} (hr_neg : ∀ j : Fin N, r j < 0)
    {x : ℝ} {m : ℕ} (hm : m ≤ N) (hlt : ∀ j : Fin N, j.val < m → x < r j)
    (hgt : ∀ j : Fin N, m ≤ j.val → r j < x) :
    0 < (-1 : ℝ) ^ m * ∏ j : Fin N, (1 - x / r j) := by
  classical
  set s₁ : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ j.val < m
  set s₂ : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ m ≤ j.val
  have hunion : (Finset.univ : Finset (Fin N)) = s₁ ∪ s₂ := by
    ext j; simp [s₁, s₂, lt_or_ge]
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
    simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
  have hs₁_card : s₁.card = m := by
    have himg : s₁ = Finset.univ.image (Fin.castLE hm) := by
      ext j; simp only [s₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hj ↦ ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
    rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hm), Finset.card_fin]
  rw [hunion, Finset.prod_union hdisj, ← mul_assoc]
  refine mul_pos ?_ (Finset.prod_pos fun j hj ↦ ?_)
  · rw [← hs₁_card, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_pos fun j hj ↦ ?_
    have hdiv : 1 < x / r j :=
      (lt_div_iff_of_neg (hr_neg j)).mpr (by linarith [hlt j (Finset.mem_filter.mp hj).2])
    linarith
  · have hdiv : x / r j < 1 :=
      (div_lt_iff_of_neg (hr_neg j)).mpr (by linarith [hgt j (Finset.mem_filter.mp hj).2])
    linarith

private lemma exists_lt_neg_one_pow_mul_eval_pos_binom {P : ℝ[X]} {n : ℕ}
    (hdeg : P.natDegree = n) (hn : 1 ≤ n) (hlead : 0 < P.coeff n) (B : ℝ) :
    ∃ y : ℝ, y < B ∧ 0 < (-1 : ℝ) ^ n * P.eval y := by
  set S : ℝ := ∑ j ∈ Finset.range n, |P.coeff j|
  set R : ℝ := max (max 1 (1 - B)) ((S + 1) / P.coeff n)
  have hR1 : 1 ≤ R := (le_max_left 1 (1 - B)).trans (le_max_left _ _)
  have hRB : 1 - B ≤ R := (le_max_right 1 (1 - B)).trans (le_max_left _ _)
  have hRS : (S + 1) / P.coeff n ≤ R := le_max_right _ _
  have hR_pos : 0 < R := by linarith
  refine ⟨-R, by linarith, ?_⟩
  rw [eval_eq_sum_range, hdeg, Finset.sum_range_succ, mul_add]
  have htop : (-1 : ℝ) ^ n * (P.coeff n * (-R) ^ n) = P.coeff n * R ^ n := by
    rw [show (-R : ℝ) = (-1 : ℝ) * R by ring, mul_pow,
      show (-1 : ℝ) ^ n * (P.coeff n * ((-1 : ℝ) ^ n * R ^ n)) =
        ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (P.coeff n * R ^ n) by ring,
      ← pow_add, ← two_mul, pow_mul]
    norm_num
  have hrem_abs : |(-1 : ℝ) ^ n * ∑ j ∈ Finset.range n, P.coeff j * (-R) ^ j| ≤
      S * R ^ (n - 1) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc |∑ j ∈ Finset.range n, P.coeff j * (-R) ^ j|
        ≤ ∑ j ∈ Finset.range n, |P.coeff j * (-R) ^ j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.range n, |P.coeff j| * R ^ j := Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_pow, abs_neg, abs_of_pos hR_pos]
      _ ≤ ∑ j ∈ Finset.range n, |P.coeff j| * R ^ (n - 1) := Finset.sum_le_sum fun j hj ↦
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hR1 (by have := Finset.mem_range.mp hj; omega)) (abs_nonneg _)
      _ = S * R ^ (n - 1) := by rw [← Finset.sum_mul]
  have hrem_ge := (abs_le.mp hrem_abs).1
  have hRn_pos : 1 ≤ R ^ (n - 1) := one_le_pow₀ hR1
  have hSn : S + 1 ≤ P.coeff n * R := by rwa [div_le_iff₀ hlead, mul_comm] at hRS
  have hRn_eq : R ^ n = R * R ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  have htop_ge : (S + 1) * R ^ (n - 1) ≤ P.coeff n * R ^ n := by
    rw [hRn_eq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hSn (by linarith)
  rw [htop]; linarith

private lemma prod_X_sub_C_dvd {n : ℕ} {P : ℝ[X]} {r : Fin n → ℝ}
    (hinj : Function.Injective r) (hroot : ∀ i : Fin n, P.eval (r i) = 0) :
    (∏ i : Fin n, (X - C (r i))) ∣ P := by
  have haux : ∀ s : Finset (Fin n), (∏ i ∈ s, (X - C (r i))) ∣ P := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih =>
      rw [Finset.prod_insert hx]
      have hcop : IsCoprime (X - C (r x)) (∏ i ∈ t, (X - C (r i))) :=
        IsCoprime.prod_right fun y hy ↦ isCoprime_X_sub_C_of_isUnit_sub <|
          Ne.isUnit (sub_ne_zero.mpr fun heq ↦ hx (hinj heq ▸ hy))
      exact hcop.mul_dvd (dvd_iff_isRoot.mpr (hroot x)) ih
  exact haux Finset.univ

private lemma poly_factorizations_of_roots {p : ℝ} (hp0 : 0 < p) {n : ℕ} {r : Fin n → ℝ}
    (hr_anti : StrictAnti r) (hr_neg : ∀ i : Fin n, r i < 0)
    (hroot : ∀ i : Fin n, (binomDeformedPoly p n).eval (r i) = 0) :
    binomDeformedPoly p n = ∏ i : Fin n, (1 - C (1 / r i) * X) ∧
      binomDeformedPoly p n = C (p ^ n.choose 2) * ∏ i : Fin n, (X - C (r i)) ∧
      (∀ x : ℝ, (binomDeformedPoly p n).eval x = 0 ↔ ∃ i : Fin n, x = r i) := by
  set P : ℝ[X] := binomDeformedPoly p n
  set Q : ℝ[X] := ∏ i : Fin n, (X - C (r i))
  have hP_deg : P.natDegree = n := natDegree_binomDeformedPoly hp0.ne' n
  have hP_ne : P ≠ 0 := binomDeformedPoly_ne_zero p n
  have hQ_monic : Q.Monic :=
    monic_prod_of_monic Finset.univ (fun i ↦ X - C (r i)) fun i _ ↦ monic_X_sub_C (r i)
  have hQ_deg : Q.natDegree = n := by
    rw [natDegree_prod_of_monic Finset.univ (fun i ↦ X - C (r i)) fun i _ ↦ monic_X_sub_C (r i)]
    simp
  obtain ⟨R, hPQR⟩ := prod_X_sub_C_dvd hr_anti.injective hroot
  have hR_ne : R ≠ 0 := fun h0 ↦ hP_ne (by rw [hPQR, h0, mul_zero])
  have hR_deg : R.natDegree = 0 := by
    have hd := congrArg natDegree hPQR
    rw [natDegree_mul hQ_monic.ne_zero hR_ne, hQ_deg, hP_deg] at hd; omega
  have hlead_eq : R.coeff 0 = p ^ n.choose 2 := by
    have h1 : R.leadingCoeff = R.coeff 0 := by rw [leadingCoeff, hR_deg]
    have h2 : P.leadingCoeff = R.leadingCoeff := by
      rw [hPQR, leadingCoeff_mul, hQ_monic.leadingCoeff, one_mul]
    rw [← h1, ← h2, leadingCoeff_binomDeformedPoly hp0.ne' n]
  have hfac_X : P = C (p ^ n.choose 2) * Q := by
    rw [hPQR, show R = C (p ^ n.choose 2) from hlead_eq ▸ eq_C_of_natDegree_eq_zero hR_deg,
      mul_comm]
  have hlin : ∀ i : Fin n, 1 - C (1 / r i) * X = C (-1 / r i) * (X - C (r i)) := fun i ↦ by
    have hri : r i ≠ 0 := (hr_neg i).ne
    have hmul : (-1 / r i) * r i = -1 := by field_simp
    rw [mul_sub, ← map_mul, hmul]; simp only [map_neg, map_one, neg_div]; ring
  have hprod_rel : ∏ i : Fin n, (1 - C (1 / r i) * X) = C (∏ i : Fin n, (-1 / r i)) * Q := by
    simp_rw [hlin]; rw [Finset.prod_mul_distrib]; congr 1
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, map_mul, ih]
  have hconst_eq : ∏ i : Fin n, (-1 / r i) = p ^ n.choose 2 := by
    have hev0 : P.eval 0 = 1 := eval_binomDeformedPoly_zero p n
    rw [hfac_X, eval_mul, eval_C, show Q.eval 0 = ∏ i : Fin n, (-r i) by simp [Q, eval_prod]]
      at hev0
    calc ∏ i : Fin n, (-1 / r i)
        = (p ^ n.choose 2 * ∏ i : Fin n, (-r i)) * ∏ i : Fin n, (-1 / r i) := by
          rw [hev0, one_mul]
      _ = p ^ n.choose 2 * ∏ i : Fin n, (-r i * (-1 / r i)) := by
          rw [mul_assoc, ← Finset.prod_mul_distrib]
      _ = p ^ n.choose 2 := by
          have h1 : (∏ i : Fin n, (-r i * (-1 / r i))) = 1 :=
            Finset.prod_eq_one fun i _ ↦ by have := (hr_neg i).ne; field_simp
          rw [h1, mul_one]
  refine ⟨by rw [hprod_rel, hconst_eq, hfac_X], hfac_X, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · rw [hfac_X, eval_mul, eval_C, mul_eq_zero] at hx
    have hQ_zero := hx.resolve_left (pow_ne_zero _ hp0.ne')
    rw [eval_prod, Finset.prod_eq_zero_iff] at hQ_zero
    rcases hQ_zero with ⟨i, _, hi⟩
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hi
    exact ⟨i, hi⟩
  · rintro ⟨i, rfl⟩; exact hroot i

private lemma ivt_root_Ioo {P : ℝ[X]} {a b : ℝ} (hab : a < b) {m : ℕ}
    (ha : (-1 : ℝ) ^ m * P.eval a < 0) (hb : 0 < (-1 : ℝ) ^ m * P.eval b) :
    ∃ r : ℝ, a < r ∧ r < b ∧ P.eval r = 0 := by
  let f : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ m * P.eval t
  have hcont : ContinuousOn f (Set.Icc a b) := (continuous_const.mul P.continuous).continuousOn
  rcases intermediate_value_Ioo hab.le hcont ⟨ha, hb⟩ with ⟨r, ⟨hr1, hr2⟩, hfr⟩
  exact ⟨r, hr1, hr2, (mul_eq_zero.mp hfr).resolve_left (pow_ne_zero _ (by norm_num))⟩

/-- **Real-rootedness and `1 / p`-separation of `binomDeformedPoly`**: for `0 < p < 1` and `1 ≤ N`,
`binomDeformedPoly p N` possesses `N` strictly decreasing negative real roots
`r ⟨N - 1, _⟩ < ⋯ < r ⟨0, _⟩ < 0` satisfying `r ⟨i + 1, _⟩ < r ⟨i, _⟩ / p` and both product
factorizations. -/
theorem exists_binomDeformedPoly_roots {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {N : ℕ} (hN : 1 ≤ N) :
    ∃ r : Fin N → ℝ,
      StrictAnti r ∧
      (∀ i : Fin N, r i < 0) ∧
      (∀ (i : ℕ) (hi : i + 1 < N), r ⟨i + 1, hi⟩ < r ⟨i, by omega⟩ / p) ∧
      binomDeformedPoly p N = ∏ i : Fin N, (1 - C (1 / r i) * X) ∧
      binomDeformedPoly p N = C (p ^ N.choose 2) * ∏ i : Fin N, (X - C (r i)) ∧
      (∀ x : ℝ, (binomDeformedPoly p N).eval x = 0 ↔ ∃ i : Fin N, x = r i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction k with
  | zero =>
    let r : Fin 1 → ℝ := fun _ ↦ -1
    have hr_anti : StrictAnti r := fun i j hij ↦ by omega
    have hr_neg : ∀ i : Fin 1, r i < 0 := fun _ ↦ by norm_num [r]
    have hroot : ∀ i : Fin 1, (binomDeformedPoly p 1).eval (r i) = 0 := fun _ ↦ by
      rw [binomDeformedPoly_one]; simp [r]
    obtain ⟨hf1, hf2, hev⟩ := poly_factorizations_of_roots hp0 hr_anti hr_neg hroot
    exact ⟨r, hr_anti, hr_neg, fun i hi ↦ by omega, hf1, hf2, hev⟩
  | succ k ih =>
    set n := k + 1
    have hn : 1 ≤ n := by omega
    obtain ⟨r, hr_anti, hr_neg, hr_sep, hfac_one, _, _⟩ := ih hn
    set P : ℝ[X] := binomDeformedPoly p n
    set Q : ℝ[X] := binomDeformedPoly p (n + 1)
    have hP_eval : ∀ x : ℝ, P.eval x = ∏ j : Fin n, (1 - x / r j) := fun x ↦ by
      rw [hfac_one, eval_prod]
      exact Finset.prod_congr rfl fun j _ ↦ by simp [div_eq_inv_mul]
    have hP_root : ∀ j : Fin n, P.eval (r j) = 0 := fun j ↦ by
      rw [hP_eval]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [(hr_neg j).ne])
    have hQ_rec : ∀ x : ℝ, Q.eval x = P.eval x + x * P.eval (p * x) :=
      eval_binomDeformedPoly_succ p n
    have hex0 : ∃ y : ℝ, r ⟨0, hn⟩ < y ∧ y < 0 ∧ Q.eval y = 0 := by
      set r0 := r ⟨0, hn⟩
      have hr0_neg : r0 < 0 := hr_neg ⟨0, hn⟩
      have hP_pr0 : 0 < P.eval (p * r0) := by
        have hs := sign_prod_one_sub_div_pos hr_neg (Nat.zero_le n) (fun j hj ↦ by omega)
          fun j _ ↦ (hr_anti.antitone (Fin.mk_le_mk.mpr (Nat.zero_le j.val))).trans_lt
            (by nlinarith : r0 < p * r0)
        simpa [hP_eval] using hs
      have hQ_r0 : (-1 : ℝ) ^ 0 * Q.eval r0 < 0 := by
        rw [pow_zero, one_mul, hQ_rec, hP_root ⟨0, hn⟩, zero_add]
        exact mul_neg_of_neg_of_pos hr0_neg hP_pr0
      have hQ_0 : 0 < (-1 : ℝ) ^ 0 * Q.eval 0 := by
        rw [pow_zero, one_mul]; exact eval_binomDeformedPoly_zero p (n + 1) ▸ zero_lt_one
      exact ivt_root_Ioo hr0_neg hQ_r0 hQ_0
    have hex_mid : ∀ (j : ℕ) (hj0 : 0 < j) (hjn : j < n),
        ∃ y : ℝ, r ⟨j, hjn⟩ < y ∧ y < r ⟨j - 1, by omega⟩ / p ∧ Q.eval y = 0 :=
      fun j hj0 hjn ↦ by
        set xL := r ⟨j, hjn⟩
        set xR := r ⟨j - 1, by omega⟩ / p
        have hLR : xL < xR := by
          have hs := hr_sep (j - 1) (by omega)
          have heq1 : r ⟨j - 1 + 1, by omega⟩ = xL := congrArg r (Fin.ext (by dsimp; omega))
          rwa [heq1] at hs
        have hri_neg : r ⟨j - 1, by omega⟩ < 0 := hr_neg ⟨j - 1, by omega⟩
        have hxL_neg : xL < 0 := hr_neg ⟨j, hjn⟩
        have hxR_lt_ri : xR < r ⟨j - 1, by omega⟩ := by
          dsimp [xR]; rw [div_lt_iff₀ hp0]; nlinarith
        have hpxL_gt : xL < p * xL := by nlinarith
        have hpxL_lt : p * xL < r ⟨j - 1, by omega⟩ := by
          have := (lt_div_iff₀ hp0).mp hLR; linarith
        have hP_pxL : 0 < (-1 : ℝ) ^ j * P.eval (p * xL) := by
          rw [hP_eval]
          refine sign_prod_one_sub_div_pos hr_neg hjn.le (fun l hl ↦ ?_) fun l hl ↦ ?_
          · exact hpxL_lt.trans_le (hr_anti.antitone (Fin.mk_le_mk.mpr (by omega)))
          · exact (hr_anti.antitone (Fin.mk_le_mk.mpr hl)).trans_lt hpxL_gt
        have hQ_xL : (-1 : ℝ) ^ j * Q.eval xL < 0 := by
          rw [hQ_rec, show P.eval xL = 0 from hP_root ⟨j, hjn⟩, zero_add,
            show (-1 : ℝ) ^ j * (xL * P.eval (p * xL)) =
              xL * ((-1 : ℝ) ^ j * P.eval (p * xL)) by ring]
          exact mul_neg_of_neg_of_pos hxL_neg hP_pxL
        have hpxR : p * xR = r ⟨j - 1, by omega⟩ := mul_div_cancel₀ _ hp0.ne'
        have hQ_xR : 0 < (-1 : ℝ) ^ j * Q.eval xR := by
          rw [hQ_rec, hpxR, hP_root ⟨j - 1, by omega⟩, mul_zero, add_zero, hP_eval]
          refine sign_prod_one_sub_div_pos hr_neg hjn.le (fun l hl ↦ ?_) fun l hl ↦ ?_
          · exact hxR_lt_ri.trans_le (hr_anti.antitone (Fin.mk_le_mk.mpr (by omega)))
          · exact (hr_anti.antitone (Fin.mk_le_mk.mpr hl)).trans_lt hLR
        exact ivt_root_Ioo hLR hQ_xL hQ_xR
    have hex_last : ∃ y : ℝ, y < r ⟨n - 1, by omega⟩ / p ∧ Q.eval y = 0 := by
      set xR := r ⟨n - 1, by omega⟩ / p
      have hrn_neg : r ⟨n - 1, by omega⟩ < 0 := hr_neg ⟨n - 1, by omega⟩
      have hxR_lt : xR < r ⟨n - 1, by omega⟩ := by dsimp [xR]; rw [div_lt_iff₀ hp0]; nlinarith
      have hQ_xR_n : 0 < (-1 : ℝ) ^ n * Q.eval xR := by
        rw [hQ_rec, show p * xR = r ⟨n - 1, by omega⟩ from mul_div_cancel₀ _ hp0.ne',
          hP_root ⟨n - 1, by omega⟩, mul_zero, add_zero, hP_eval]
        refine sign_prod_one_sub_div_pos hr_neg le_rfl (fun l _ ↦ ?_) fun l hl ↦
          absurd hl (not_le_of_gt l.isLt)
        exact hxR_lt.trans_le (hr_anti.antitone (Fin.mk_le_mk.mpr (by omega)))
      have hQ_deg : Q.natDegree = n + 1 := natDegree_binomDeformedPoly hp0.ne' (n + 1)
      have hQ_lead : 0 < Q.coeff (n + 1) := by
        change 0 < (binomDeformedPoly p (n + 1)).coeff (n + 1)
        rw [coeff_binomDeformedPoly, Nat.choose_self, Nat.cast_one, one_mul]; exact pow_pos hp0 _
      obtain ⟨yL, hyL_lt, hyL_pos⟩ :=
        exists_lt_neg_one_pow_mul_eval_pos_binom hQ_deg (by omega) hQ_lead xR
      have hQ_yL_n : (-1 : ℝ) ^ n * Q.eval yL < 0 := by
        rw [pow_succ', neg_one_mul] at hyL_pos; linarith
      obtain ⟨y, _, hy2, hy_root⟩ := ivt_root_Ioo hyL_lt hQ_yL_n hQ_xR_n
      exact ⟨y, hy2, hy_root⟩
    let r' : Fin (n + 1) → ℝ := fun j ↦
      if hj0 : j.val = 0 then Classical.choose hex0
      else if hjn : j.val < n then Classical.choose (hex_mid j.val (Nat.pos_of_ne_zero hj0) hjn)
      else Classical.choose hex_last
    have hr'_root : ∀ j : Fin (n + 1), Q.eval (r' j) = 0 := fun j ↦ by
      dsimp [r']
      split_ifs with hj0 hjn
      · exact (Classical.choose_spec hex0).2.2
      · exact (Classical.choose_spec (hex_mid j.val (Nat.pos_of_ne_zero hj0) hjn)).2.2
      · exact (Classical.choose_spec hex_last).2
    have hr'_gt_old : ∀ (j : ℕ) (hj : j < n), r ⟨j, hj⟩ < r' ⟨j, by omega⟩ := fun j hj ↦ by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · simpa [r'] using (Classical.choose_spec hex0).1
      · simpa [r', hjpos.ne', hj] using (Classical.choose_spec (hex_mid j hjpos hj)).1
    have hr'_lt_div_old : ∀ (j : ℕ) (hj : j < n),
        r' ⟨j + 1, by omega⟩ < r ⟨j, hj⟩ / p := fun j hj ↦ by
      by_cases hj1 : j + 1 < n
      · have hspec : r' ⟨j + 1, by omega⟩ < r ⟨j + 1 - 1, by omega⟩ / p := by
          simpa [r', Nat.succ_ne_zero j, hj1] using
            (Classical.choose_spec (hex_mid (j + 1) (Nat.succ_pos j) hj1)).2.1
        have heq_r : r ⟨j + 1 - 1, by omega⟩ = r ⟨j, hj⟩ := congrArg r (Fin.ext rfl)
        exact hspec.trans_eq (by rw [heq_r])
      · have hspec : r' ⟨j + 1, by omega⟩ < r ⟨n - 1, by omega⟩ / p := by
          simpa [r', Nat.succ_ne_zero j, hj1] using (Classical.choose_spec hex_last).1
        have heq_r : r ⟨n - 1, by omega⟩ = r ⟨j, hj⟩ :=
          congrArg r (Fin.ext (by dsimp; omega))
        exact hspec.trans_eq (by rw [heq_r])
    have hr'_sep : ∀ (j : ℕ) (hj : j + 1 < n + 1),
        r' ⟨j + 1, hj⟩ < r' ⟨j, by omega⟩ / p := fun j hj ↦
      (hr'_lt_div_old j (by omega)).trans (div_lt_div_of_pos_right (hr'_gt_old j (by omega)) hp0)
    have hr'_neg_nat : ∀ (j : ℕ) (hj : j < n + 1), r' ⟨j, hj⟩ < 0 := by
      intro j; induction j with
      | zero => intro _; simpa [r'] using (Classical.choose_spec hex0).2.1
      | succ j ihj =>
        intro hj
        exact (hr'_sep j hj).trans (div_neg_of_neg_of_pos (ihj (by omega)) hp0)
    have hr'_neg : ∀ j : Fin (n + 1), r' j < 0 := fun j ↦ hr'_neg_nat j.val j.isLt
    have hr'_step : ∀ (j : ℕ) (hj : j + 1 < n + 1), r' ⟨j + 1, hj⟩ < r' ⟨j, by omega⟩ :=
      fun j hj ↦ (hr'_sep j hj).trans <| by
        have hneg : r' ⟨j, by omega⟩ < 0 := hr'_neg ⟨j, by omega⟩
        rw [div_lt_iff₀ hp0]; nlinarith
    have hr'_anti : StrictAnti r' := fun a b hab ↦ by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
      have haux : ∀ m : ℕ, (hm : a.val + 1 + m < n + 1) → r' ⟨a.val + 1 + m, hm⟩ < r' a := by
        intro m; induction m with
        | zero => intro hm; simpa using hr'_step a.val hm
        | succ m ihm => intro hm; exact (hr'_step (a.val + 1 + m) hm).trans (ihm (by omega))
      rw [show b = ⟨a.val + 1 + d, by omega⟩ from Fin.ext (by omega)]
      exact haux d (by omega)
    obtain ⟨hf1, hf2, hev⟩ := poly_factorizations_of_roots hp0 hr'_anti hr'_neg hr'_root
    exact ⟨r', hr'_anti, hr'_neg, hr'_sep, hf1, hf2, hev⟩

/-- For `0 < p < 1` and every `N : ℕ`, `binomDeformedPoly p N` splits completely over `ℝ`. -/
theorem splits_binomDeformedPoly {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ) :
    (binomDeformedPoly p N).Splits := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [binomDeformedPoly_zero]; exact Splits.one
  · obtain ⟨r, _, _, _, _, hfac, _⟩ := exists_binomDeformedPoly_roots hp0 hp1 hN
    rw [hfac]
    refine (Splits.C _).mul ?_
    classical
    have haux : ∀ s : Finset (Fin N), (∏ i ∈ s, (X - C (r i))).Splits := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [Splits.one]
      | insert i t hi ih => rw [Finset.prod_insert hi]; exact (Splits.X_sub_C (r i)).mul ih
    exact haux Finset.univ

/-- For `0 < p < 1` and every `N : ℕ`, `binomDeformedPoly p N` is separable. -/
theorem separable_binomDeformedPoly {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ) :
    (binomDeformedPoly p N).Separable := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [binomDeformedPoly_zero]; exact separable_one
  · obtain ⟨r, hr_anti, _, _, _, hfac, _⟩ := exists_binomDeformedPoly_roots hp0 hp1 hN
    rw [hfac]
    refine Separable.unit_mul (isUnit_C.mpr (Ne.isUnit (pow_ne_zero _ hp0.ne'))) ?_
    classical
    have haux : ∀ s : Finset (Fin N), (∏ i ∈ s, (X - C (r i))).Separable := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp [separable_one]
      | insert x t hx ih =>
        rw [Finset.prod_insert hx]
        have hcop : IsCoprime (X - C (r x)) (∏ i ∈ t, (X - C (r i))) :=
          IsCoprime.prod_right fun y hy ↦ isCoprime_X_sub_C_of_isUnit_sub <|
            Ne.isUnit (sub_ne_zero.mpr fun heq ↦ hx (hr_anti.injective heq ▸ hy))
        exact separable_X_sub_C.mul ih hcop
    exact haux Finset.univ

/-- The strictly decreasing tuple `r : Fin N → ℝ` of negative real roots of `binomDeformedPoly p N`
for `0 < p < 1` and `1 ≤ N`. -/
noncomputable def binomDeformedPolyRoots (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (hN : 1 ≤ N) : Fin N → ℝ :=
  Classical.choose (exists_binomDeformedPoly_roots hp0 hp1 hN)

/-- `binomDeformedPolyRoots` is strictly decreasing. -/
theorem strictAnti_binomDeformedPolyRoots (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (hN : 1 ≤ N) : StrictAnti (binomDeformedPolyRoots p hp0 hp1 N hN) :=
  (Classical.choose_spec (exists_binomDeformedPoly_roots hp0 hp1 hN)).1

/-- Every entry of `binomDeformedPolyRoots` is strictly negative. -/
theorem binomDeformedPolyRoots_neg (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ) (hN : 1 ≤ N)
    (i : Fin N) : binomDeformedPolyRoots p hp0 hp1 N hN i < 0 :=
  (Classical.choose_spec (exists_binomDeformedPoly_roots hp0 hp1 hN)).2.1 i

/-- Consecutive roots of `binomDeformedPoly p N` satisfy the strict `1 / p`-separation
`r ⟨i + 1, hi⟩ < r ⟨i, _⟩ / p`. -/
theorem binomDeformedPolyRoots_succ_lt_div (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (hN : 1 ≤ N) (i : ℕ) (hi : i + 1 < N) :
    binomDeformedPolyRoots p hp0 hp1 N hN ⟨i + 1, hi⟩ <
      binomDeformedPolyRoots p hp0 hp1 N hN ⟨i, by omega⟩ / p :=
  (Classical.choose_spec (exists_binomDeformedPoly_roots hp0 hp1 hN)).2.2.1 i hi

/-- Constant-one product factorization `F_{N, p}(X) = ∏ i, (1 - (1 / r_i) X)`. -/
theorem binomDeformedPoly_eq_prod_one_sub_div_roots (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (hN : 1 ≤ N) :
    binomDeformedPoly p N =
      ∏ i : Fin N, (1 - C (1 / binomDeformedPolyRoots p hp0 hp1 N hN i) * X) :=
  (Classical.choose_spec (exists_binomDeformedPoly_roots hp0 hp1 hN)).2.2.2.1

/-- Monic-factor product factorization `F_{N, p}(X) = p ^ N.choose 2 * ∏ i, (X - r_i)`. -/
theorem binomDeformedPoly_eq_C_mul_prod_X_sub_roots (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (hN : 1 ≤ N) :
    binomDeformedPoly p N =
      C (p ^ N.choose 2) * ∏ i : Fin N, (X - C (binomDeformedPolyRoots p hp0 hp1 N hN i)) :=
  (Classical.choose_spec (exists_binomDeformedPoly_roots hp0 hp1 hN)).2.2.2.2.1

/-- Real zeros of `binomDeformedPoly p N` are precisely the entries of `binomDeformedPolyRoots`. -/
theorem eval_binomDeformedPoly_eq_zero_iff (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (hN : 1 ≤ N) (x : ℝ) :
    (binomDeformedPoly p N).eval x = 0 ↔
      ∃ i : Fin N, x = binomDeformedPolyRoots p hp0 hp1 N hN i :=
  (Classical.choose_spec (exists_binomDeformedPoly_roots hp0 hp1 hN)).2.2.2.2.2 x

/-- Rescaled reciprocal roots `c_{N, i} := -(1 / (N * r_{N, i})) > 0` of
`F_{N, p}(z / N) = ∏_{i=0}^{N-1} (1 + c_{N, i} z)`. -/
noncomputable def binomDeformedPolyReciprocals (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (hN : 1 ≤ N) (i : Fin N) : ℝ :=
  -(1 / ((N : ℝ) * binomDeformedPolyRoots p hp0 hp1 N hN i))

/-- Definitional unfolding of `Pantograph.binomDeformedPolyReciprocals`. -/
theorem binomDeformedPolyReciprocals_def (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (hN : 1 ≤ N) (i : Fin N) :
    binomDeformedPolyReciprocals p hp0 hp1 N hN i =
      -(1 / ((N : ℝ) * binomDeformedPolyRoots p hp0 hp1 N hN i)) := by rfl

/-- Every rescaled reciprocal root `c_{N, i}` is strictly positive. -/
theorem binomDeformedPolyReciprocals_pos (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (hN : 1 ≤ N) (i : Fin N) : 0 < binomDeformedPolyReciprocals p hp0 hp1 N hN i := by
  rw [binomDeformedPolyReciprocals_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_neg := binomDeformedPolyRoots_neg p hp0 hp1 N hN i
  linarith [div_neg_of_pos_of_neg zero_lt_one (mul_neg_of_pos_of_neg hN_pos hr_neg)]

/-- `binomDeformedPolyReciprocals` is strictly decreasing. -/
theorem strictAnti_binomDeformedPolyReciprocals (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (hN : 1 ≤ N) : StrictAnti (binomDeformedPolyReciprocals p hp0 hp1 N hN) := fun i j hij ↦ by
  simp only [binomDeformedPolyReciprocals_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hri := binomDeformedPolyRoots_neg p hp0 hp1 N hN i
  have hr_lt := strictAnti_binomDeformedPolyRoots p hp0 hp1 N hN hij
  have hinv := one_div_lt_one_div_of_lt
    (by nlinarith : 0 < -((N : ℝ) * binomDeformedPolyRoots p hp0 hp1 N hN i))
    (by nlinarith : -((N : ℝ) * binomDeformedPolyRoots p hp0 hp1 N hN i) <
      -((N : ℝ) * binomDeformedPolyRoots p hp0 hp1 N hN j))
  simpa [div_neg] using hinv

/-- Complex product factorization `F_{N, p}(z / N) = ∏ i : Fin N, (1 + c_{N, i} z)` for all
`z : ℂ`. -/
theorem aeval_div_natCast_binomDeformedPoly (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (hN : 1 ≤ N) (z : ℂ) :
    Polynomial.aeval (z / (N : ℂ)) (binomDeformedPoly p N) =
      ∏ i : Fin N, (1 + (binomDeformedPolyReciprocals p hp0 hp1 N hN i : ℂ) * z) := by
  conv_lhs => rw [binomDeformedPoly_eq_prod_one_sub_div_roots p hp0 hp1 N hN]
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [map_sub, map_one, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    Complex.real_smul, mul_one, binomDeformedPolyReciprocals_def]
  have hr_ne : (binomDeformedPolyRoots p hp0 hp1 N hN i : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (binomDeformedPolyRoots_neg p hp0 hp1 N hN i).ne
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hr_ne, hN_ne]
  ring

/-- The rescaled reciprocal roots of `binomDeformedPoly p N` sum to `1`. -/
theorem sum_binomDeformedPolyReciprocals (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (hN : 1 ≤ N) : ∑ i : Fin N, binomDeformedPolyReciprocals p hp0 hp1 N hN i = 1 := by
  set c := binomDeformedPolyReciprocals p hp0 hp1 N hN
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpoly_eq : (binomDeformedPoly p N).comp (C (1 / (N : ℝ)) * X) =
      ∏ i : Fin N, (1 + C (c i) * X) := by
    conv_lhs => rw [binomDeformedPoly_eq_prod_one_sub_div_roots p hp0 hp1 N hN]
    rw [prod_comp]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [sub_comp, one_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, sub_eq_add_neg,
      ← neg_mul, ← map_neg]
    have hsc : -(1 / binomDeformedPolyRoots p hp0 hp1 N hN i * (1 / (N : ℝ))) = c i := by
      dsimp [c]; rw [binomDeformedPolyReciprocals_def, one_div_mul_one_div_rev]
    rw [hsc]
  have hc1 := congrArg (fun P : ℝ[X] ↦ P.coeff 1) hpoly_eq
  rw [coeff_comp_C_mul_X, coeff_binomDeformedPoly, coeff_prod_one_add_C_mul_X,
    Finset.powersetCard_one, Finset.sum_map] at hc1
  have hc12 : Nat.choose 1 2 = 0 := by decide
  rw [Nat.choose_one_right, hc12, pow_zero, mul_one, pow_one, mul_one_div_cancel hN_ne] at hc1
  simpa using hc1.symm

/-- Strict geometric decay `c_{N, i+1} < p * c_{N, i}` of the rescaled reciprocal roots. -/
theorem binomDeformedPolyReciprocals_succ_lt (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (hN : 1 ≤ N) (i : ℕ) (hi : i + 1 < N) :
    binomDeformedPolyReciprocals p hp0 hp1 N hN ⟨i + 1, hi⟩ <
      p * binomDeformedPolyReciprocals p hp0 hp1 N hN ⟨i, by omega⟩ := by
  simp only [binomDeformedPolyReciprocals_def]
  set r0 := binomDeformedPolyRoots p hp0 hp1 N hN ⟨i, by omega⟩
  set r1 := binomDeformedPolyRoots p hp0 hp1 N hN ⟨i + 1, hi⟩
  have hsep : r1 < r0 / p := binomDeformedPolyRoots_succ_lt_div p hp0 hp1 N hN i hi
  have hr0_neg : r0 < 0 := binomDeformedPolyRoots_neg p hp0 hp1 N hN ⟨i, by omega⟩
  have hr1_neg : r1 < 0 := binomDeformedPolyRoots_neg p hp0 hp1 N hN ⟨i + 1, hi⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx_pos : 0 < -(N : ℝ) * r0 / p := div_pos (by nlinarith) hp0
  have hxy : -(N : ℝ) * r0 / p < -(N : ℝ) * r1 := by
    have hmul := mul_lt_mul_of_pos_left (neg_lt_neg hsep) hN_pos
    linarith [show (N : ℝ) * -(r0 / p) = -(N : ℝ) * r0 / p by ring,
      show (N : ℝ) * -r1 = -(N : ℝ) * r1 by ring]
  have hinv := one_div_lt_one_div_of_lt hx_pos hxy
  have hp_ne : p ≠ 0 := hp0.ne'
  have hr0_ne : r0 ≠ 0 := hr0_neg.ne
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  rw [show -(1 / ((N : ℝ) * r1)) = 1 / (-(N : ℝ) * r1) by ring,
    show p * -(1 / ((N : ℝ) * r0)) = 1 / (-(N : ℝ) * r0 / p) by field_simp]
  exact hinv

/-- Geometric upper bound `c_{N, i} ≤ p ^ i.val` for every `i : Fin N`. -/
theorem binomDeformedPolyReciprocals_le_pow (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (N : ℕ)
    (hN : 1 ≤ N) (i : Fin N) :
    binomDeformedPolyReciprocals p hp0 hp1 N hN i ≤ p ^ i.val := by
  set c := binomDeformedPolyReciprocals p hp0 hp1 N hN
  have hc0_le : c ⟨0, by omega⟩ ≤ 1 := by
    rw [← sum_binomDeformedPolyReciprocals p hp0 hp1 N hN]
    exact Finset.single_le_sum (fun j _ ↦ (binomDeformedPolyReciprocals_pos p hp0 hp1 N hN j).le)
      (Finset.mem_univ _)
  have haux : ∀ (m : ℕ) (hm : m < N), c ⟨m, hm⟩ ≤ p ^ m := by
    intro m; induction m with
    | zero => intro _; simpa using hc0_le
    | succ m ihm =>
      intro hm
      exact (binomDeformedPolyReciprocals_succ_lt p hp0 hp1 N hN m hm).le.trans <|
        (mul_le_mul_of_nonneg_left (ihm (by omega)) hp0.le).trans_eq (pow_succ' p m).symm
  exact haux i.val i.isLt

end BinomRoots

end Pantograph
