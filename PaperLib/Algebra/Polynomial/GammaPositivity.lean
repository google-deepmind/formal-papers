module

public import PaperLib.Algebra.Polynomial.SelfReciprocal
public import PaperLib.Algebra.Polynomial.LefschetzPolynomial

/-!
# The Gamma-Basis, Gamma-Expansions, and Gamma-Positive Polynomials

This module develops the algebraic theory of the degree-indexed $\gamma$-basis
$b_{n, j}(X) = X^j (1 + X)^{n - 2j}$, the $\gamma$-expansion operator $\Gamma_n(\gamma)$,
unitriangular uniqueness of $\gamma$-coefficients over additively cancellative semirings, the
bridge between centered degree-indexed palindromicity (`PaperLib.Polynomial.IsPalindromicAt`, from
`PaperLib.Algebra.Polynomial.LefschetzPolynomial`), self-reciprocal
 polynomials (`Polynomial.IsSelfReciprocal`), and $\gamma$-basis spanning over commutative rings,
and $\gamma$-positivity (`Polynomial.IsGammaPositiveAt`) together with its functorial and
algebraic closure properties.

## Main declarations

* `Polynomial.gammaBasis`: degree-indexed $\gamma$-basis polynomial
  `X ^ j * (1 + X) ^ (n - 2 * j) : R[X]`, with coefficient formulas
  (`Polynomial.coeff_gammaBasis`, `Polynomial.coeff_gammaBasis_of_lt`,
  `Polynomial.coeff_gammaBasis_self`, `Polynomial.coeff_gammaBasis_of_gt`), degree bounds and
  exact degree (`Polynomial.natDegree_gammaBasis_le_sub`, `Polynomial.natDegree_gammaBasis_le`,
  `Polynomial.natDegree_gammaBasis`), point evaluations (`Polynomial.eval_zero_gammaBasis`,
  `Polynomial.eval_one_gammaBasis`), and shift/product laws (`Polynomial.X_mul_gammaBasis`,
  `Polynomial.gammaBasis_mul_gammaBasis`).
* `Polynomial.gammaExpand`: degree-`n` $\gamma$-expansion
  `∑ j ∈ Finset.range (n / 2 + 1), C (γ j) * gammaBasis R n j`, with linearity, functoriality,
  lower-half unitriangular coefficient formula (`Polynomial.coeff_gammaExpand_of_le_half`),
  boundary evaluations (`Polynomial.coeff_zero_gammaExpand`, `Polynomial.coeff_self_gammaExpand`),
  and uniqueness over additively cancellative semirings (`Polynomial.eq_of_gammaExpand_eq`).
* `PaperLib.Polynomial.IsPalindromicAt` (imported from `LefschetzPolynomial`): coefficient-vanishing
  equivalence (`Polynomial.isPalindromicAt_iff_coeff_eq_zero`), bridge to
  `Polynomial.IsSelfReciprocal` (`Polynomial.IsPalindromicAt.natDegree_eq_of_coeff_ne_zero`,
  `Polynomial.IsPalindromicAt.isSelfReciprocal_of_natDegree_eq`,
  `Polynomial.IsPalindromicAt.isSelfReciprocal_of_coeff_ne_zero`), palindromicity of $\gamma$-basis
  elements and expansions (`Polynomial.isPalindromicAt_gammaBasis`,
  `Polynomial.isPalindromicAt_gammaExpand`), and unique spanning over commutative rings
  (`Polynomial.IsPalindromicAt.exists_gammaExpand`,
  `Polynomial.IsPalindromicAt.existsUnique_gammaExpand`).
* `Polynomial.IsGammaPositiveAt`: predicate asserting existence of nonnegative
  $\gamma$-coefficients on `{0, ..., n / 2}`, with monotone ring-homomorphism transfer
  (`Polynomial.IsGammaPositiveAt.map`, `Polynomial.IsGammaPositiveAt.map_cast_nat`) and closure
  under powers of `1 + X`, addition, multiplication, and centered `X`-shifts
  (`Polynomial.isGammaPositiveAt_one_add_X_pow`, `Polynomial.IsGammaPositiveAt.add`,
  `Polynomial.IsGammaPositiveAt.mul`, `Polynomial.IsGammaPositiveAt.X_mul`).

## References

* Krishna Menon, *Gamma-positivity for octopuses: a bijective proof*, arXiv:2608.13247 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

open PaperLib.Polynomial

section GammaBasisSemiring

/-- The $(n, j)$-th degree-indexed $\gamma$-basis polynomial $X^j (1 + X)^{n - 2j} \in R[X]$
over a semiring $R$ (using truncated natural subtraction $n - 2j$, which agrees with integer
subtraction throughout the active index range $2j \le n$). -/
noncomputable def gammaBasis (R : Type*) [Semiring R] (n j : ℕ) : R[X] :=
  X ^ j * (1 + X) ^ (n - 2 * j)

/-- Definitional equality for `Polynomial.gammaBasis`. -/
theorem gammaBasis_def (R : Type*) [Semiring R] (n j : ℕ) :
    gammaBasis R n j = X ^ j * (1 + X) ^ (n - 2 * j) :=
  rfl

/-- At $j = 0$, the $\gamma$-basis polynomial `gammaBasis R n 0` equals $(1 + X)^n$. -/
@[simp]
theorem gammaBasis_zero_right (R : Type*) [Semiring R] (n : ℕ) :
    gammaBasis R n 0 = (1 + X) ^ n := by
  simp [gammaBasis_def]

/-- Coefficientwise application of any semiring homomorphism maps `gammaBasis R n j` to
`gammaBasis S n j`. -/
@[simp]
theorem gammaBasis_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n j : ℕ) :
    (gammaBasis R n j).map f = gammaBasis S n j := by
  simp [gammaBasis_def]

/-- Exact binomial coefficient formula for `gammaBasis R n j`. -/
theorem coeff_gammaBasis (R : Type*) [Semiring R] (n j i : ℕ) :
    (gammaBasis R n j).coeff i = if j ≤ i then ((n - 2 * j).choose (i - j) : R) else 0 := by
  rw [gammaBasis_def, coeff_X_pow_mul', coeff_one_add_X_pow]

/-- Every coefficient of `gammaBasis R n j` strictly below degree $j$ vanishes. -/
theorem coeff_gammaBasis_of_lt {R : Type*} [Semiring R] {n j i : ℕ} (hij : i < j) :
    (gammaBasis R n j).coeff i = 0 := by
  rw [coeff_gammaBasis, ite_eq_right (not_le.mpr hij)]

/-- The $j$-th coefficient of `gammaBasis R n j` equals $1$. -/
@[simp]
theorem coeff_gammaBasis_self (R : Type*) [Semiring R] (n j : ℕ) :
    (gammaBasis R n j).coeff j = 1 := by
  rw [coeff_gammaBasis, ite_eq_left le_rfl, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]

/-- When $2 j \le n$, the top coefficient of `gammaBasis R n j` at degree $n - j$ equals $1$. -/
theorem coeff_gammaBasis_sub_self {R : Type*} [Semiring R] {n j : ℕ} (hj : 2 * j ≤ n) :
    (gammaBasis R n j).coeff (n - j) = 1 := by
  have hle : j ≤ n - j := by omega
  have hsub : n - j - j = n - 2 * j := by omega
  rw [coeff_gammaBasis, ite_eq_left hle, hsub, Nat.choose_self, Nat.cast_one]

/-- When $2 j \le n$, every coefficient of `gammaBasis R n j` strictly above degree $n - j$
vanishes. -/
theorem coeff_gammaBasis_of_gt {R : Type*} [Semiring R] {n j i : ℕ} (hj : 2 * j ≤ n)
    (hi : n - j < i) :
    (gammaBasis R n j).coeff i = 0 := by
  rw [coeff_gammaBasis]
  split_ifs with hji
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · rfl

/-- When $2 j \le n$, `gammaBasis R n j` has `natDegree` at most $n - j$. -/
theorem natDegree_gammaBasis_le_sub {R : Type*} [Semiring R] {n j : ℕ} (hj : 2 * j ≤ n) :
    (gammaBasis R n j).natDegree ≤ n - j := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  exact coeff_gammaBasis_of_gt hj hi

/-- When $2 j \le n$, `gammaBasis R n j` has `natDegree` at most $n$. -/
theorem natDegree_gammaBasis_le {R : Type*} [Semiring R] {n j : ℕ} (hj : 2 * j ≤ n) :
    (gammaBasis R n j).natDegree ≤ n :=
  (natDegree_gammaBasis_le_sub hj).trans (Nat.sub_le n j)

/-- Over a nontrivial semiring $R$, when $2 j \le n$, `gammaBasis R n j` has exact `natDegree`
equal to $n - j$. -/
theorem natDegree_gammaBasis {R : Type*} [Semiring R] [Nontrivial R] {n j : ℕ}
    (hj : 2 * j ≤ n) :
    (gammaBasis R n j).natDegree = n - j := by
  refine le_antisymm (natDegree_gammaBasis_le_sub hj) ?_
  refine le_natDegree_of_ne_zero ?_
  rw [coeff_gammaBasis_sub_self hj]
  exact one_ne_zero

/-- Evaluating `gammaBasis R n j` at $0$ yields $1$ when $j = 0$ and $0$ otherwise. -/
theorem eval_zero_gammaBasis (R : Type*) [Semiring R] (n j : ℕ) :
    (gammaBasis R n j).eval 0 = if j = 0 then 1 else 0 := by
  rw [← coeff_zero_eq_eval_zero, coeff_gammaBasis]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right hj]

/-- Evaluating `gammaBasis R n j` at $1$ yields $2^{n - 2j}$. -/
theorem eval_one_gammaBasis (R : Type*) [Semiring R] (n j : ℕ) :
    (gammaBasis R n j).eval 1 = (2 : R) ^ (n - 2 * j) := by
  have hnat : (gammaBasis ℕ n j).eval 1 = 2 ^ (n - 2 * j) := by
    simp [gammaBasis_def, one_add_one_eq_two]
  rw [← gammaBasis_map (Nat.castRingHom R), eval_one_map, hnat, map_pow, map_ofNat]

/-- Multiplying `gammaBasis R n j` by $X$ shifts $(n, j)$ to $(n + 2, j + 1)$. -/
theorem X_mul_gammaBasis (R : Type*) [Semiring R] (n j : ℕ) :
    X * gammaBasis R n j = gammaBasis R (n + 2) (j + 1) := by
  have hsub : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
  rw [gammaBasis_def, gammaBasis_def, ← mul_assoc, ← pow_succ', hsub]

/-- Multiplicative law for the $\gamma$-basis: whenever $2 i \le m$ and $2 j \le n$,
`gammaBasis R m i * gammaBasis R n j = gammaBasis R (m + n) (i + j)`. -/
theorem gammaBasis_mul_gammaBasis {R : Type*} [Semiring R] {m n i j : ℕ}
    (hi : 2 * i ≤ m) (hj : 2 * j ≤ n) :
    gammaBasis R m i * gammaBasis R n j = gammaBasis R (m + n) (i + j) := by
  have hnat : gammaBasis ℕ m i * gammaBasis ℕ n j = gammaBasis ℕ (m + n) (i + j) := by
    have hsub : (m - 2 * i) + (n - 2 * j) = m + n - 2 * (i + j) := by omega
    calc
      gammaBasis ℕ m i * gammaBasis ℕ n j
          = (X ^ i * X ^ j) * ((1 + X) ^ (m - 2 * i) * (1 + X) ^ (n - 2 * j)) := by
            simp only [gammaBasis_def]
            ring
      _ = X ^ (i + j) * (1 + X) ^ (m + n - 2 * (i + j)) := by
            rw [← pow_add, ← pow_add, hsub]
      _ = gammaBasis ℕ (m + n) (i + j) := rfl
  simpa only [Polynomial.map_mul, gammaBasis_map] using
    congr_arg (Polynomial.map (Nat.castRingHom R)) hnat

end GammaBasisSemiring

section GammaExpandSemiring

/-- The degree-$n$ $\gamma$-expansion $\sum_{j = 0}^{\lfloor n / 2 \rfloor} \gamma_j X^j
(1 + X)^{n - 2j} \in R[X]$ associated to a coefficient sequence $\gamma : \mathbb{N} \to R$. -/
noncomputable def gammaExpand {R : Type*} [Semiring R] (n : ℕ) (γ : ℕ → R) : R[X] :=
  ∑ j ∈ Finset.range (n / 2 + 1), C (γ j) * gammaBasis R n j

/-- Definitional equality for `Polynomial.gammaExpand`. -/
theorem gammaExpand_def {R : Type*} [Semiring R] (n : ℕ) (γ : ℕ → R) :
    gammaExpand n γ = ∑ j ∈ Finset.range (n / 2 + 1), C (γ j) * gammaBasis R n j :=
  rfl

/-- `gammaExpand n γ` depends only on the values of $\gamma$ on
$\{0, \dots, \lfloor n / 2 \rfloor\}$. -/
theorem gammaExpand_congr {R : Type*} [Semiring R] {n : ℕ} {γ₁ γ₂ : ℕ → R}
    (h : ∀ j ≤ n / 2, γ₁ j = γ₂ j) :
    gammaExpand n γ₁ = gammaExpand n γ₂ := by
  rw [gammaExpand_def, gammaExpand_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- The $\gamma$-expansion of the zero sequence `0 : ℕ → R` is the zero polynomial. -/
@[simp]
theorem gammaExpand_zero_fun (R : Type*) [Semiring R] (n : ℕ) :
    gammaExpand n (0 : ℕ → R) = 0 := by
  simp [gammaExpand_def]

/-- `gammaExpand n` is additive in the $\gamma$-coefficient sequence. -/
theorem gammaExpand_add {R : Type*} [Semiring R] (n : ℕ) (γ₁ γ₂ : ℕ → R) :
    gammaExpand n (γ₁ + γ₂) = gammaExpand n γ₁ + gammaExpand n γ₂ := by
  simp only [gammaExpand_def, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- Applying a semiring homomorphism coefficientwise commutes with `gammaExpand n`. -/
theorem gammaExpand_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (n : ℕ)
    (γ : ℕ → R) :
    (gammaExpand n γ).map f = gammaExpand n (f ∘ γ) := by
  simp only [gammaExpand_def, Polynomial.map_sum, Polynomial.map_mul, map_C, gammaBasis_map,
    Function.comp_apply]

/-- Lower-half unitriangular coefficient formula: for $m \le \lfloor n / 2 \rfloor$, the $m$-th
coefficient of `gammaExpand n γ` equals $\sum_{j = 0}^m \gamma_j \binom{n - 2j}{m - j}$. -/
theorem coeff_gammaExpand_of_le_half {R : Type*} [Semiring R] {n m : ℕ} (hm : m ≤ n / 2)
    (γ : ℕ → R) :
    (gammaExpand n γ).coeff m =
      ∑ j ∈ Finset.range (m + 1), γ j * ((n - 2 * j).choose (m - j) : R) := by
  rw [gammaExpand_def, finsetSum_coeff]
  have hsub : Finset.range (m + 1) ⊆ Finset.range (n / 2 + 1) :=
    Finset.range_mono (Nat.succ_le_succ hm)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_C_mul, coeff_gammaBasis, ite_eq_left hjm]
  · intro j _ hnot
    have hmj : m < j := not_le.mp fun hle ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
    rw [coeff_C_mul, coeff_gammaBasis_of_lt hmj, mul_zero]

/-- The constant coefficient of `gammaExpand n γ` equals $\gamma_0$. -/
@[simp]
theorem coeff_zero_gammaExpand {R : Type*} [Semiring R] (n : ℕ) (γ : ℕ → R) :
    (gammaExpand n γ).coeff 0 = γ 0 := by
  rw [coeff_gammaExpand_of_le_half (Nat.zero_le _) γ, Finset.sum_range_one, Nat.sub_zero,
    Nat.choose_zero_right, Nat.cast_one, mul_one]

/-- The degree-$n$ coefficient of `gammaExpand n γ` equals $\gamma_0$. -/
@[simp]
theorem coeff_self_gammaExpand {R : Type*} [Semiring R] (n : ℕ) (γ : ℕ → R) :
    (gammaExpand n γ).coeff n = γ 0 := by
  rw [gammaExpand_def, finsetSum_coeff, Finset.sum_eq_single 0]
  · rw [coeff_C_mul, gammaBasis_zero_right, coeff_one_add_X_pow, Nat.choose_self, Nat.cast_one,
      mul_one]
  · intro j hj hj0
    have hj_le : 2 * j ≤ n := by
      have := Finset.mem_range.mp hj
      omega
    rw [coeff_C_mul, coeff_gammaBasis_of_gt hj_le (by omega), mul_zero]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0

/-- Every degree-$n$ $\gamma$-expansion has `natDegree` at most $n$. -/
theorem natDegree_gammaExpand_le {R : Type*} [Semiring R] (n : ℕ) (γ : ℕ → R) :
    (gammaExpand n γ).natDegree ≤ n := by
  rw [gammaExpand_def]
  refine natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hj_le : 2 * j ≤ n := by
    have := Finset.mem_range.mp hj
    omega
  exact (natDegree_C_mul_le _ _).trans (natDegree_gammaBasis_le hj_le)

/-- **Uniqueness of $\gamma$-coefficients**: over any additively cancellative semiring $R$, if
`gammaExpand n γ₁ = gammaExpand n γ₂`, then `γ₁ j = γ₂ j` for every
$j \le \lfloor n / 2 \rfloor$. -/
theorem eq_of_gammaExpand_eq {R : Type*} [Semiring R] [IsCancelAdd R] {n : ℕ}
    {γ₁ γ₂ : ℕ → R} (h : gammaExpand n γ₁ = gammaExpand n γ₂) :
    ∀ j ≤ n / 2, γ₁ j = γ₂ j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind m ih =>
    intro hm
    have hc : (gammaExpand n γ₁).coeff m = (gammaExpand n γ₂).coeff m :=
      congr_arg (fun p ↦ p.coeff m) h
    rw [coeff_gammaExpand_of_le_half hm γ₁, coeff_gammaExpand_of_le_half hm γ₂,
      Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, Nat.choose_zero_right,
      Nat.cast_one, mul_one, mul_one] at hc
    have hpre :
        (∑ k ∈ Finset.range m, γ₁ k * ((n - 2 * k).choose (m - k) : R)) =
          ∑ k ∈ Finset.range m, γ₂ k * ((n - 2 * k).choose (m - k) : R) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkm : k < m := Finset.mem_range.mp hk
      rw [ih k hkm (hkm.le.trans hm)]
    rw [hpre] at hc
    exact add_left_cancel hc

end GammaExpandSemiring

section PalindromicBridge

/-- Coefficient-vanishing and symmetry characterization of `PaperLib.Polynomial.IsPalindromicAt`:
`p` is palindromic at formal degree $n$ if and only if all coefficients above $n$ vanish and
$p_i = p_{n - i}$ for all $i \le n$. -/
theorem isPalindromicAt_iff_coeff_eq_zero {R : Type*} [Semiring R] {n : ℕ} {p : R[X]} :
    IsPalindromicAt n p ↔
      (∀ i > n, p.coeff i = 0) ∧ ∀ i ≤ n, p.coeff i = p.coeff (n - i) := by
  rw [isPalindromicAt_iff_coeff, natDegree_le_iff_coeff_eq_zero]
  exact and_congr_right' (forall_congr' fun i ↦ imp_congr_right fun _ ↦ eq_comm)

/-- If $p$ is palindromic at formal degree $n$ and $p_n \neq 0$, then `p.natDegree = n`. -/
theorem IsPalindromicAt.natDegree_eq_of_coeff_ne_zero {R : Type*} [Semiring R] {n : ℕ}
    {p : R[X]} (hp : IsPalindromicAt n p) (hc : p.coeff n ≠ 0) :
    p.natDegree = n :=
  le_antisymm hp.natDegree_le (le_natDegree_of_ne_zero hc)

/-- Any polynomial palindromic at formal degree $n$ whose natural degree equals $n$ is
self-reciprocal. -/
theorem IsPalindromicAt.isSelfReciprocal_of_natDegree_eq {R : Type*} [Semiring R] {n : ℕ}
    {p : R[X]} (hp : IsPalindromicAt n p) (hd : p.natDegree = n) :
    p.IsSelfReciprocal := by
  rw [isSelfReciprocal_iff, reverse, hd, hp.reflect_eq]

/-- Any polynomial palindromic at formal degree $n$ with $p_n \neq 0$ is self-reciprocal. -/
theorem IsPalindromicAt.isSelfReciprocal_of_coeff_ne_zero {R : Type*} [Semiring R] {n : ℕ}
    {p : R[X]} (hp : IsPalindromicAt n p) (hc : p.coeff n ≠ 0) :
    p.IsSelfReciprocal :=
  IsPalindromicAt.isSelfReciprocal_of_natDegree_eq hp
    (IsPalindromicAt.natDegree_eq_of_coeff_ne_zero hp hc)

/-- Whenever $2 j \le n$, `gammaBasis R n j` is palindromic at formal degree $n$. -/
theorem isPalindromicAt_gammaBasis {R : Type*} [Semiring R] {n j : ℕ} (hj : 2 * j ≤ n) :
    IsPalindromicAt n (gammaBasis R n j) := by
  rw [isPalindromicAt_iff_coeff]
  refine ⟨natDegree_gammaBasis_le hj, fun i hi ↦ ?_⟩
  rcases lt_or_ge i j with hij | hji
  · rw [coeff_gammaBasis_of_lt hij, coeff_gammaBasis_of_gt hj (by omega)]
  · rcases lt_or_ge (n - j) i with hgt | hle
    · rw [coeff_gammaBasis_of_gt hj hgt, coeff_gammaBasis_of_lt (by omega)]
    · have hji' : j ≤ n - i := by omega
      have hsub : n - i - j = n - 2 * j - (i - j) := by omega
      have hchoose : i - j ≤ n - 2 * j := by omega
      rw [coeff_gammaBasis, coeff_gammaBasis, ite_eq_left hji', ite_eq_left hji, hsub,
        Nat.choose_symm hchoose]

/-- Every degree-$n$ $\gamma$-expansion `gammaExpand n γ` is palindromic at formal degree $n$. -/
theorem isPalindromicAt_gammaExpand {R : Type*} [Semiring R] (n : ℕ) (γ : ℕ → R) :
    IsPalindromicAt n (gammaExpand n γ) := by
  rw [gammaExpand_def]
  refine PaperLib.Polynomial.IsPalindromicAt.sum fun j hj ↦ ?_
  have hj_le : 2 * j ≤ n := by
    have := Finset.mem_range.mp hj
    omega
  exact (isPalindromicAt_gammaBasis hj_le).C_mul (γ j)

end PalindromicBridge

section PalindromicSpanCommRing

private noncomputable def extractGammaSeq {R : Type*} [CommRing R] (n : ℕ) (p : R[X]) : ℕ → R
  | k =>
    if k ≤ n / 2 then
      p.coeff k -
        ∑ j ∈ (Finset.range k).attach,
          extractGammaSeq n p j.val * ((n - 2 * j.val).choose (k - j.val) : R)
    else 0
termination_by k => k
decreasing_by exact Finset.mem_range.mp j.property

private lemma extractGammaSeq_of_le {R : Type*} [CommRing R] {n k : ℕ} (hk : k ≤ n / 2)
    (p : R[X]) :
    extractGammaSeq n p k =
      p.coeff k -
        ∑ j ∈ Finset.range k, extractGammaSeq n p j * ((n - 2 * j).choose (k - j) : R) := by
  rw [extractGammaSeq, ite_eq_left hk,
    Finset.sum_attach (Finset.range k)
      (fun j ↦ extractGammaSeq n p j * ((n - 2 * j).choose (k - j) : R))]

private lemma extractGammaSeq_of_gt {R : Type*} [CommRing R] {n k : ℕ} (hk : k > n / 2)
    (p : R[X]) :
    extractGammaSeq n p k = 0 := by
  rw [extractGammaSeq, ite_eq_right (not_le.mpr hk)]

/-- Over any commutative ring $R$, every polynomial $p \in R[X]$ palindromic at formal degree $n$
admits a $\gamma$-expansion `p = gammaExpand n γ` with $\gamma_j = 0$ for all
$j > \lfloor n / 2 \rfloor$. -/
theorem IsPalindromicAt.exists_gammaExpand {R : Type*} [CommRing R] {n : ℕ} {p : R[X]}
    (hp : IsPalindromicAt n p) :
    ∃ γ : ℕ → R, (∀ j > n / 2, γ j = 0) ∧ p = gammaExpand n γ := by
  let γ := extractGammaSeq n p
  refine ⟨γ, fun j hj ↦ extractGammaSeq_of_gt hj p, ?_⟩
  have hq : IsPalindromicAt n (gammaExpand n γ) := isPalindromicAt_gammaExpand n γ
  have hlow : ∀ m ≤ n / 2, (gammaExpand n γ).coeff m = p.coeff m := by
    intro m hm
    rw [coeff_gammaExpand_of_le_half hm γ, Finset.sum_range_succ, Nat.sub_self,
      Nat.choose_zero_right, Nat.cast_one, mul_one]
    dsimp only [γ]
    rw [extractGammaSeq_of_le hm p, add_sub_cancel]
  ext m
  rcases le_or_gt m (n / 2) with hm | hm
  · exact (hlow m hm).symm
  · rcases le_or_gt m n with hmn | hmn
    · calc
        p.coeff m = p.coeff (n - m) := (hp.coeff_sub hmn).symm
        _ = (gammaExpand n γ).coeff (n - m) := (hlow (n - m) (by omega)).symm
        _ = (gammaExpand n γ).coeff m := hq.coeff_sub hmn
    · rw [coeff_eq_zero_of_natDegree_lt (hp.natDegree_le.trans_lt hmn),
        coeff_eq_zero_of_natDegree_lt (hq.natDegree_le.trans_lt hmn)]

/-- Over any commutative ring $R$, every polynomial $p \in R[X]$ palindromic at formal degree $n$
admits a unique sequence $\gamma : \mathbb{N} \to R$ vanishing above $\lfloor n / 2 \rfloor$ such
that `p = gammaExpand n γ`. -/
theorem IsPalindromicAt.existsUnique_gammaExpand {R : Type*} [CommRing R] {n : ℕ} {p : R[X]}
    (hp : IsPalindromicAt n p) :
    ∃! γ : ℕ → R, (∀ j > n / 2, γ j = 0) ∧ p = gammaExpand n γ := by
  obtain ⟨γ, hγ0, hγeq⟩ := IsPalindromicAt.exists_gammaExpand hp
  refine ⟨γ, ⟨hγ0, hγeq⟩, ?_⟩
  rintro γ' ⟨hγ'0, hγ'eq⟩
  have hlow := eq_of_gammaExpand_eq (hγ'eq.symm.trans hγeq)
  ext j
  rcases le_or_gt j (n / 2) with hj | hj
  · exact hlow j hj
  · rw [hγ'0 j hj, hγ0 j hj]

end PalindromicSpanCommRing

section GammaPositivityPartialOrder

/-- A polynomial $p \in R[X]$ over a partially ordered semiring $R$ is $\gamma$-positive at formal
degree $n$ if there exists a sequence $\gamma : \mathbb{N} \to R$ with $\gamma_j \ge 0$ for all
$j \le \lfloor n / 2 \rfloor$ such that `p = gammaExpand n γ`. -/
def IsGammaPositiveAt {R : Type*} [Semiring R] [PartialOrder R] (n : ℕ) (p : R[X]) : Prop :=
  ∃ γ : ℕ → R, (∀ j ≤ n / 2, 0 ≤ γ j) ∧ p = gammaExpand n γ

/-- Definitional equality for `Polynomial.IsGammaPositiveAt`. -/
theorem isGammaPositiveAt_def {R : Type*} [Semiring R] [PartialOrder R] (n : ℕ) (p : R[X]) :
    IsGammaPositiveAt n p = (∃ γ : ℕ → R, (∀ j ≤ n / 2, 0 ≤ γ j) ∧ p = gammaExpand n γ) :=
  rfl

/-- Unfolding equivalence characterizing `Polynomial.IsGammaPositiveAt`. -/
@[simp, grind =]
theorem isGammaPositiveAt_iff {R : Type*} [Semiring R] [PartialOrder R] {n : ℕ} {p : R[X]} :
    IsGammaPositiveAt n p ↔ ∃ γ : ℕ → R, (∀ j ≤ n / 2, 0 ≤ γ j) ∧ p = gammaExpand n γ :=
  Iff.rfl

/-- Any $\gamma$-expansion whose coefficients are nonnegative on
$\{0, \dots, \lfloor n / 2 \rfloor\}$ is $\gamma$-positive at formal degree $n$. -/
theorem isGammaPositiveAt_gammaExpand_of_nonneg {R : Type*} [Semiring R] [PartialOrder R]
    {n : ℕ} {γ : ℕ → R} (hγ : ∀ j ≤ n / 2, 0 ≤ γ j) :
    IsGammaPositiveAt n (gammaExpand n γ) :=
  ⟨γ, hγ, rfl⟩

/-- Every $\gamma$-expansion in $\mathbb{N}[X]$ is automatically $\gamma$-positive at formal
degree $n$. -/
theorem isGammaPositiveAt_gammaExpand_nat (n : ℕ) (γ : ℕ → ℕ) :
    IsGammaPositiveAt n (gammaExpand n γ) :=
  isGammaPositiveAt_gammaExpand_of_nonneg fun _ _ ↦ Nat.zero_le _

/-- Monotone semiring homomorphisms preserve $\gamma$-positivity under `Polynomial.map`. -/
theorem IsGammaPositiveAt.map {R S : Type*} [Semiring R] [PartialOrder R] [Semiring S]
    [PartialOrder S] {n : ℕ} {p : R[X]} (hp : p.IsGammaPositiveAt n) {f : R →+* S}
    (hf : Monotone f) :
    (p.map f).IsGammaPositiveAt n := by
  obtain ⟨γ, hγ, rfl⟩ := hp
  refine ⟨f ∘ γ, fun j hj ↦ ?_, gammaExpand_map f n γ⟩
  rw [Function.comp_apply, ← map_zero f]
  exact hf (hγ j hj)

/-- Centered $X$-shift closure: if $p \in R[X]$ is $\gamma$-positive at formal degree $n$, then
$X p$ is $\gamma$-positive at formal degree $n + 2$. -/
theorem IsGammaPositiveAt.X_mul {R : Type*} [Semiring R] [PartialOrder R] {n : ℕ} {p : R[X]}
    (hp : p.IsGammaPositiveAt n) :
    (X * p).IsGammaPositiveAt (n + 2) := by
  obtain ⟨γ, hγ, rfl⟩ := hp
  let γ' : ℕ → R := fun k ↦ match k with | 0 => 0 | j + 1 => γ j
  refine ⟨γ', fun k hk ↦ ?_, ?_⟩
  · cases k with
    | zero => exact le_rfl
    | succ j => exact hγ j (by omega)
  · have hdiv : (n + 2) / 2 + 1 = (n / 2 + 1) + 1 := by omega
    symm
    rw [gammaExpand_def, hdiv, Finset.sum_range_succ']
    dsimp only [γ']
    rw [map_zero, zero_mul, add_zero, gammaExpand_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← X_mul_gammaBasis, ← mul_assoc, ← (commute_X (C (γ j))).eq, mul_assoc]

end GammaPositivityPartialOrder

section GammaPositivityOrderedSemiring

/-- Mapping a polynomial $p \in \mathbb{N}[X]$ that is $\gamma$-positive at formal degree $n$ into
any ordered semiring $R$ via `Nat.castRingHom R` preserves $\gamma$-positivity at $n$. -/
theorem IsGammaPositiveAt.map_cast_nat (R : Type*) [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {n : ℕ} {p : ℕ[X]} (hp : p.IsGammaPositiveAt n) :
    (p.map (Nat.castRingHom R)).IsGammaPositiveAt n :=
  hp.map Nat.mono_cast

/-- Over any ordered semiring $R$, the binomial power $(1 + X)^n \in R[X]$ is $\gamma$-positive at
formal degree $n$. -/
theorem isGammaPositiveAt_one_add_X_pow (R : Type*) [Semiring R] [PartialOrder R]
    [IsOrderedRing R] (n : ℕ) :
    ((1 + X : R[X]) ^ n).IsGammaPositiveAt n := by
  let δ : ℕ → ℕ := fun j ↦ if j = 0 then 1 else 0
  have hnat : gammaExpand n δ = (1 + X : ℕ[X]) ^ n := by
    rw [gammaExpand_def, Finset.sum_eq_single 0]
    · simp [δ]
    · intro j _ hj0
      simp [δ, hj0]
    · intro h0
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
  have hp_nat : ((1 + X : ℕ[X]) ^ n).IsGammaPositiveAt n :=
    hnat ▸ isGammaPositiveAt_gammaExpand_nat n δ
  simpa using hp_nat.map_cast_nat R

/-- Additive closure: over any ordered semiring $R$, the sum of two polynomials $\gamma$-positive
at formal degree $n$ is $\gamma$-positive at formal degree $n$. -/
theorem IsGammaPositiveAt.add {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    {n : ℕ} {p q : R[X]} (hp : p.IsGammaPositiveAt n) (hq : q.IsGammaPositiveAt n) :
    (p + q).IsGammaPositiveAt n := by
  obtain ⟨γ₁, hγ₁, rfl⟩ := hp
  obtain ⟨γ₂, hγ₂, rfl⟩ := hq
  exact ⟨γ₁ + γ₂, fun j hj ↦ add_nonneg (hγ₁ j hj) (hγ₂ j hj), (gammaExpand_add n γ₁ γ₂).symm⟩

end GammaPositivityOrderedSemiring

section GammaPositivityOrderedCommSemiring

/-- Multiplicative closure (Gal; Athanasiadis): over any commutative ordered semiring $R$, if
$p \in R[X]$ is $\gamma$-positive at formal degree $m$ and $q \in R[X]$ is $\gamma$-positive at
formal degree $n$, then $p * q$ is $\gamma$-positive at formal degree $m + n$. -/
theorem IsGammaPositiveAt.mul {R : Type*} [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    {m n : ℕ} {p q : R[X]} (hp : p.IsGammaPositiveAt m) (hq : q.IsGammaPositiveAt n) :
    (p * q).IsGammaPositiveAt (m + n) := by
  obtain ⟨γ₁, hγ₁, rfl⟩ := hp
  obtain ⟨γ₂, hγ₂, rfl⟩ := hq
  let α : ℕ → R := fun i ↦ if i ≤ m / 2 then γ₁ i else 0
  let β : ℕ → R := fun j ↦ if j ≤ n / 2 then γ₂ j else 0
  have hα_nn : ∀ i, 0 ≤ α i := fun i ↦ by
    dsimp only [α]; split_ifs with hi; exacts [hγ₁ i hi, le_rfl]
  have hβ_nn : ∀ j, 0 ≤ β j := fun j ↦ by
    dsimp only [β]; split_ifs with hj; exacts [hγ₂ j hj, le_rfl]
  have hp_eq : gammaExpand m γ₁ = gammaExpand m α :=
    gammaExpand_congr fun i hi ↦ by dsimp only [α]; rw [ite_eq_left hi]
  have hq_eq : gammaExpand n γ₂ = gammaExpand n β :=
    gammaExpand_congr fun j hj ↦ by dsimp only [β]; rw [ite_eq_left hj]
  let γ : ℕ → R := fun k ↦ ∑ x ∈ Finset.antidiagonal k, α x.1 * β x.2
  refine ⟨γ, fun k _ ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hα_nn x.1) (hβ_nn x.2), ?_⟩
  rw [hp_eq, hq_eq, gammaExpand_def, gammaExpand_def, gammaExpand_def, Finset.sum_mul_sum,
    ← Finset.sum_product']
  have hprod_eq :
      (∑ x ∈ Finset.range (m / 2 + 1) ×ˢ Finset.range (n / 2 + 1),
          (C (α x.1) * gammaBasis R m x.1) * (C (β x.2) * gammaBasis R n x.2)) =
        ∑ x ∈ Finset.range (m / 2 + 1) ×ˢ Finset.range (n / 2 + 1),
          C (α x.1 * β x.2) * gammaBasis R (m + n) (x.1 + x.2) := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have hx1 : 2 * x.1 ≤ m := by omega
    have hx2 : 2 * x.2 ≤ n := by omega
    calc
      (C (α x.1) * gammaBasis R m x.1) * (C (β x.2) * gammaBasis R n x.2)
          = (C (α x.1) * C (β x.2)) * (gammaBasis R m x.1 * gammaBasis R n x.2) := by ring
      _ = C (α x.1 * β x.2) * gammaBasis R (m + n) (x.1 + x.2) := by
          rw [← C_mul, gammaBasis_mul_gammaBasis hx1 hx2]
  rw [hprod_eq]
  have hsigma :
      (∑ k ∈ Finset.range ((m + n) / 2 + 1), C (γ k) * gammaBasis R (m + n) k) =
        ∑ s ∈ (Finset.range ((m + n) / 2 + 1)).sigma Finset.antidiagonal,
          C (α s.2.1 * β s.2.2) * gammaBasis R (m + n) (s.2.1 + s.2.2) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [γ]
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal.mp hx]
  rw [hsigma]
  let S := Finset.range (m / 2 + 1) ×ˢ Finset.range (n / 2 + 1)
  let T := (Finset.range ((m + n) / 2 + 1)).sigma Finset.antidiagonal
  have hsub :
      (∑ s ∈ T.filter (fun s ↦ s.2 ∈ S),
          C (α s.2.1 * β s.2.2) * gammaBasis R (m + n) (s.2.1 + s.2.2)) =
        ∑ s ∈ T, C (α s.2.1 * β s.2.2) * gammaBasis R (m + n) (s.2.1 + s.2.2) := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun s hs hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    have hnotS : s.2 ∉ S := fun hmem ↦ hnot ⟨hs, hmem⟩
    simp only [S, Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hnotS
    rcases hnotS with h1 | h2
    · have h0 : α s.2.1 = 0 := by dsimp only [α]; rw [ite_eq_right (by omega)]
      simp [h0]
    · have h0 : β s.2.2 = 0 := by dsimp only [β]; rw [ite_eq_right (by omega)]
      simp [h0]
  rw [← hsub]
  refine Finset.sum_bij (fun x _ ↦ ⟨x.1 + x.2, x⟩) ?_ ?_ ?_ ?_
  · intro x hx
    have hx' : x.1 < m / 2 + 1 ∧ x.2 < n / 2 + 1 := by
      simpa only [Finset.mem_product, Finset.mem_range] using hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_,
      Finset.mem_antidiagonal.mpr rfl⟩, hx⟩
    dsimp only
    omega
  · intro x₁ _ x₂ _ hEq
    exact eq_of_heq (Sigma.mk.inj hEq).2
  · intro s hs
    obtain ⟨hsT, hsS⟩ := Finset.mem_filter.mp hs
    obtain ⟨_, hanti⟩ := Finset.mem_sigma.mp hsT
    exact ⟨s.2, hsS, Sigma.ext (Finset.mem_antidiagonal.mp hanti) (heq_of_eq rfl)⟩
  · intro _ _
    rfl

end GammaPositivityOrderedCommSemiring

end Polynomial
