module

public import PaperLib.LinearAlgebra.Eigenspace.Fitting
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import TauCeti.Algebra.Polynomial.Taylor
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Hermite Polynomial Interpolation and the Lagrange–Hermite Unity Formula

This module develops algebraic and analytic univariate Hermite polynomial interpolation over
characteristic-zero fields together with the explicit Lagrange–Hermite partition-of-unity
identity and Bézout primary spectral idempotent divisibility:

1. **Bézout divisibility of primary spectral projector polynomials**: over any commutative ring `R`,
   `Module.End.primarySpectralProjPoly` satisfies `(X - C μ) ^ k μ ∣ 1 - P μ`,
   `(X - C ν) ^ k ν ∣ P μ` for `ν ≠ μ`, idempotency modulo `∏ ν ∈ s, (X - C ν) ^ k ν`,
   pairwise orthogonality modulo the product, and partition of unity modulo the product.
2. **Hermite interpolating polynomial `PaperLib.Polynomial.hermiteInterpolant`**: for any polynomial
   `m : K[X]` and derivative-jet data `d : K → ℕ → K` over a field `K` of characteristic zero,
   recombines the local Taylor polynomials of order `m.rootMultiplicity μ` at each root `μ` of
   `m` modulo `m` via `Module.End.primarySpectralProjPoly` (defaulting to `0` when
   `m.natDegree = 0`). Establishes the degree bound `< m.degree`, exact matching of both
   formal iterated derivatives `(derivative^[j] q).eval μ = d μ j` and analytic iterated
   derivatives `iteratedDeriv j (fun x ↦ q.eval x) μ = d μ j` for `j < m.rootMultiplicity μ`,
   uniqueness in degree `< m.degree`, and the Chinese-remainder reduction formula
   `p %ₘ m = hermiteInterpolant m (fun μ j ↦ (derivative^[j] p).eval μ)`.
3. **Explicit Lagrange–Hermite unity formula**: over any nontrivially normed field of
   characteristic zero (in particular `ℂ`, `ℝ`, and `ℚ`), defines
   `PaperLib.Polynomial.lagrangeHermiteFactor` via `iteratedDeriv` of
   `z ↦ (∏ j ∈ s.erase i, (z - j) ^ n j)⁻¹` and proves the exact polynomial identity
   `∑ i ∈ s, lagrangeHermiteFactor s n i * ∏ j ∈ s.erase i, (X - C j) ^ n j = 1`,
   along with the induced Bézout-type idempotency, orthogonality, complementary factorizations,
   and identification with `PaperLib.Polynomial.hermiteInterpolant`.

## Main definitions

* `PaperLib.Polynomial.hermiteInterpolant`: Hermite interpolating polynomial of `m : K[X]` with
  prescribed derivative jets `d : K → ℕ → K`.
* `PaperLib.Polynomial.lagrangeHermiteFactor`: explicit Lagrange–Hermite Taylor factor at a node
  `i ∈ s` with multiplicities `n : K → ℕ`.

## Main results

* `PaperLib.Module.End.pow_dvd_one_sub_primarySpectralProjPoly`,
  `PaperLib.Module.End.pow_dvd_primarySpectralProjPoly_of_ne`,
  `PaperLib.Module.End.prod_dvd_sq_sub_primarySpectralProjPoly`,
  `PaperLib.Module.End.prod_dvd_primarySpectralProjPoly_mul_of_ne`,
  `PaperLib.Module.End.prod_dvd_one_sub_sum_primarySpectralProjPoly`: Bézout ideal congruences for
  `Module.End.primarySpectralProjPoly` over commutative rings.
* `PaperLib.Polynomial.hermiteInterpolant_def`,
  `PaperLib.Polynomial.hermiteInterpolant_eq`,
  `PaperLib.Polynomial.degree_hermiteInterpolant_lt`,
  `PaperLib.Polynomial.natDegree_hermiteInterpolant_lt`,
  `PaperLib.Polynomial.eval_iterate_derivative_hermiteInterpolant`,
  `PaperLib.Polynomial.iteratedDeriv_eval_hermiteInterpolant`,
  `PaperLib.Polynomial.eq_hermiteInterpolant_of_degree_lt`,
  `PaperLib.Polynomial.existsUnique_hermiteInterpolant`,
  `PaperLib.Polynomial.modByMonic_eq_hermiteInterpolant`: construction, existence, uniqueness, and
  modulo reduction for Hermite polynomial interpolation.
* `PaperLib.Polynomial.lagrangeHermiteFactor_def`,
  `PaperLib.Polynomial.degree_lagrangeHermiteFactor_lt`,
  `PaperLib.Polynomial.pow_dvd_one_sub_lagrangeHermiteFactor_mul`,
  `PaperLib.Polynomial.sum_lagrangeHermiteFactor_mul_prod_erase`,
  `PaperLib.Polynomial.lagrangeHermiteFactor_mul_prod_erase_eq_hermiteInterpolant`: explicit
  Lagrange–Hermite polynomial partition of unity and spectral projector polynomials.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008,
  ISBN 978-0-89871-646-7, DOI 10.1137/1.9780898717778.
* M. Crouzeix, *Bounds for Analytical Functions of Matrices*, Integral Equations and Operator
  Theory 48(4) (2004), 461–477, DOI 10.1007/s00020-002-1188-6.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  DOI 10.1017/cbo9780511840371.
* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, SIAM, 2002,
  DOI 10.1137/1.9780898718027.
* Akram Aldroubi, Rocio Diaz Martin, Ivan Medri, *Dynamical Sampling for the Recovery of
  Spatially Constant Source Terms in Dynamical Systems*, arXiv:2308.01462 (2023) (source
  licensed under CC0 1.0).
-/

public section

open scoped Nat
open Polynomial Module.End

namespace PaperLib.Module.End

section PrimarySpectralProjPolyDiv

variable {R : Type*} [CommRing R]

/-- For every $\mu \in s$, the Bézout primary spectral projector polynomial
`primarySpectralProjPoly s hs k μ` satisfies $(X - \mu)^{k(\mu)} \mid 1 - P_\mu(X)$ in $R[X]$. -/
theorem pow_dvd_one_sub_primarySpectralProjPoly {s : Finset R}
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) (k : R → ℕ) {μ : R} (hμ : μ ∈ s) :
    (X - C μ) ^ k μ ∣ 1 - primarySpectralProjPoly s hs k μ := by
  classical
  obtain ⟨u, _, huv, hP⟩ := exists_bezout_primarySpectralProjPoly s hs k hμ
  rw [hP]
  exact ⟨u, by rw [← huv]; ring⟩

/-- For distinct $\mu, \nu \in s$, $(X - \nu)^{k(\nu)}$ divides
`primarySpectralProjPoly s hs k μ` in $R[X]$. -/
theorem pow_dvd_primarySpectralProjPoly_of_ne {s : Finset R}
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) (k : R → ℕ)
    {μ ν : R} (hμ : μ ∈ s) (hν : ν ∈ s) (hne : ν ≠ μ) :
    (X - C ν) ^ k ν ∣ primarySpectralProjPoly s hs k μ := by
  classical
  obtain ⟨_, v, _, hP⟩ := exists_bezout_primarySpectralProjPoly s hs k hμ
  rw [hP]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hne, hν⟩)) v

/-- For every $\mu \in s$, `primarySpectralProjPoly s hs k μ` is idempotent modulo
$\prod_{\nu \in s} (X - \nu)^{k(\nu)}$ in $R[X]$. -/
theorem prod_dvd_sq_sub_primarySpectralProjPoly (s : Finset R)
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) (k : R → ℕ) (μ : R) :
    (∏ ν ∈ s, (X - C ν) ^ k ν) ∣
      primarySpectralProjPoly s hs k μ ^ 2 - primarySpectralProjPoly s hs k μ := by
  classical
  by_cases hμ : μ ∈ s
  · have hcop : Set.Pairwise (s : Set R) fun a b ↦
        IsCoprime ((X - C a) ^ k a) ((X - C b) ^ k b) := fun a ha b hb hab ↦
      isCoprime_X_sub_C_pow_of_isUnit_sub (hs b hb a ha hab.symm) (k a) (k b)
    refine Finset.prod_dvd_of_coprime hcop fun ν hν ↦ ?_
    rw [show primarySpectralProjPoly s hs k μ ^ 2 - primarySpectralProjPoly s hs k μ =
        -(primarySpectralProjPoly s hs k μ * (1 - primarySpectralProjPoly s hs k μ)) by ring,
      dvd_neg]
    by_cases hνμ : ν = μ
    · subst hνμ; exact dvd_mul_of_dvd_right (pow_dvd_one_sub_primarySpectralProjPoly hs k hν) _
    · exact dvd_mul_of_dvd_left (pow_dvd_primarySpectralProjPoly_of_ne hs k hμ hν hνμ) _
  · simp [hμ]

/-- For distinct $\mu \neq \nu$, the product
`primarySpectralProjPoly s hs k μ * primarySpectralProjPoly s hs k ν` is divisible by
$\prod_{\tau \in s} (X - \tau)^{k(\tau)}$ in $R[X]$. -/
theorem prod_dvd_primarySpectralProjPoly_mul_of_ne (s : Finset R)
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) (k : R → ℕ) {μ ν : R} (hμν : μ ≠ ν) :
    (∏ τ ∈ s, (X - C τ) ^ k τ) ∣
      primarySpectralProjPoly s hs k μ * primarySpectralProjPoly s hs k ν := by
  classical
  by_cases hμ : μ ∈ s
  · by_cases hν : ν ∈ s
    · have hcop : Set.Pairwise (s : Set R) fun a b ↦
          IsCoprime ((X - C a) ^ k a) ((X - C b) ^ k b) := fun a ha b hb hab ↦
        isCoprime_X_sub_C_pow_of_isUnit_sub (hs b hb a ha hab.symm) (k a) (k b)
      refine Finset.prod_dvd_of_coprime hcop fun τ hτ ↦ ?_
      by_cases hτμ : τ = μ
      · subst hτμ
        exact dvd_mul_of_dvd_right (pow_dvd_primarySpectralProjPoly_of_ne hs k hν hτ hμν) _
      · exact dvd_mul_of_dvd_left (pow_dvd_primarySpectralProjPoly_of_ne hs k hμ hτ hτμ) _
    · simp [hν]
  · simp [hμ]

/-- The Bézout primary spectral projector polynomials over $s$ sum to $1$ modulo
$\prod_{\nu \in s} (X - \nu)^{k(\nu)}$ in $R[X]$. -/
theorem prod_dvd_one_sub_sum_primarySpectralProjPoly (s : Finset R)
    (hs : ∀ μ ∈ s, ∀ ν ∈ s, μ ≠ ν → IsUnit (μ - ν)) (k : R → ℕ) :
    (∏ ν ∈ s, (X - C ν) ^ k ν) ∣ 1 - ∑ μ ∈ s, primarySpectralProjPoly s hs k μ := by
  classical
  have hcop : Set.Pairwise (s : Set R) fun a b ↦
      IsCoprime ((X - C a) ^ k a) ((X - C b) ^ k b) := fun a ha b hb hab ↦
    isCoprime_X_sub_C_pow_of_isUnit_sub (hs b hb a ha hab.symm) (k a) (k b)
  refine Finset.prod_dvd_of_coprime hcop fun ν hν ↦ ?_
  rw [show 1 - ∑ μ ∈ s, primarySpectralProjPoly s hs k μ =
      (1 - primarySpectralProjPoly s hs k ν) -
        ∑ μ ∈ s.erase ν, primarySpectralProjPoly s hs k μ by
      rw [← Finset.add_sum_erase s _ hν]; ring]
  refine dvd_sub (pow_dvd_one_sub_primarySpectralProjPoly hs k hν) (Finset.dvd_sum fun μ hμ ↦ ?_)
  exact pow_dvd_primarySpectralProjPoly_of_ne hs k (Finset.mem_of_mem_erase hμ) hν
    (Finset.ne_of_mem_erase hμ).symm

end PrimarySpectralProjPolyDiv

end PaperLib.Module.End

namespace PaperLib.Polynomial

section HermiteInterpolant

section FieldDef

variable {K : Type*} [Field K]

private lemma pairwise_isCoprime_X_sub_C_pow (s : Finset K) (n : K → ℕ) :
    Set.Pairwise (s : Set K) fun a b ↦ IsCoprime ((X - C a) ^ n a) ((X - C b) ^ n b) :=
  fun _ _ _ _ hab ↦ (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).pow

/-- The Hermite interpolating polynomial of a polynomial `m : K[X]` with prescribed derivative jets
`d μ j` (`0 ≤ j < m.rootMultiplicity μ`) at every root `μ` of `m`. When `m.natDegree = 0` it
defaults to `0`; otherwise it recombines the local Taylor polynomials
`∑ j ∈ Finset.range (m.rootMultiplicity μ), C (d μ j / (j ! : K)) * (X - C μ) ^ j`
modulo `m` via `Module.End.primarySpectralProjPoly`. -/
noncomputable def hermiteInterpolant (m : K[X]) (d : K → ℕ → K) : K[X] := by
  classical
  exact if m.natDegree = 0 then 0 else
    (∑ μ ∈ m.roots.toFinset,
      (∑ j ∈ Finset.range (m.rootMultiplicity μ),
        C (d μ j / (j ! : K)) * (X - C μ) ^ j) *
      _root_.Module.End.primarySpectralProjPoly m.roots.toFinset
        (fun _ _ _ _ hne ↦ (sub_ne_zero.mpr hne).isUnit) m.rootMultiplicity μ) %ₘ m

/-- Definitional unfolding of `PaperLib.Polynomial.hermiteInterpolant`. -/
theorem hermiteInterpolant_def (m : K[X]) (d : K → ℕ → K) :
    hermiteInterpolant m d =
      (let dec := Classical.decEq K
      if m.natDegree = 0 then 0 else
        (∑ μ ∈ @Multiset.toFinset K dec m.roots,
          (∑ j ∈ Finset.range (m.rootMultiplicity μ),
            C (d μ j / (j ! : K)) * (X - C μ) ^ j) *
          _root_.Module.End.primarySpectralProjPoly (@Multiset.toFinset K dec m.roots)
            (fun _ _ _ _ hne ↦ (sub_ne_zero.mpr hne).isUnit) m.rootMultiplicity μ) %ₘ m) := by
  rfl

/-- Unfolding of `PaperLib.Polynomial.hermiteInterpolant` using any `[DecidableEq K]` instance. -/
theorem hermiteInterpolant_eq [DecidableEq K] (m : K[X]) (d : K → ℕ → K) :
    hermiteInterpolant m d =
      if m.natDegree = 0 then 0 else
        (∑ μ ∈ m.roots.toFinset,
          (∑ j ∈ Finset.range (m.rootMultiplicity μ),
            C (d μ j / (j ! : K)) * (X - C μ) ^ j) *
          _root_.Module.End.primarySpectralProjPoly m.roots.toFinset
            (fun _ _ _ _ hne ↦ (sub_ne_zero.mpr hne).isUnit) m.rootMultiplicity μ) %ₘ m := by
  have htoFinset : @Multiset.toFinset K (Classical.decEq K) m.roots = m.roots.toFinset := by
    ext x
    simp only [Multiset.mem_toFinset]
  rw [hermiteInterpolant_def]
  simp only [htoFinset]

/-- When `m.natDegree = 0`, `hermiteInterpolant m d` vanishes. -/
theorem hermiteInterpolant_of_natDegree_eq_zero {m : K[X]} (hm : m.natDegree = 0)
    (d : K → ℕ → K) : hermiteInterpolant m d = 0 := by
  rw [hermiteInterpolant_def]
  simp [hm]

@[simp, grind =]
theorem hermiteInterpolant_zero (d : K → ℕ → K) : hermiteInterpolant (0 : K[X]) d = 0 :=
  hermiteInterpolant_of_natDegree_eq_zero natDegree_zero d

@[simp, grind =]
theorem hermiteInterpolant_one (d : K → ℕ → K) : hermiteInterpolant (1 : K[X]) d = 0 :=
  hermiteInterpolant_of_natDegree_eq_zero natDegree_one d

@[simp, grind =]
theorem hermiteInterpolant_C (c : K) (d : K → ℕ → K) : hermiteInterpolant (C c) d = 0 :=
  hermiteInterpolant_of_natDegree_eq_zero (natDegree_C c) d

@[simp, grind =]
theorem hermiteInterpolant_zero_data (m : K[X]) : hermiteInterpolant m 0 = 0 := by
  rw [hermiteInterpolant_def]; split_ifs <;> simp

/-- Congruence of `hermiteInterpolant` with respect to the derivative data on the jets of `m`. -/
theorem hermiteInterpolant_congr {m : K[X]} {d₁ d₂ : K → ℕ → K}
    (h : ∀ μ j, j < m.rootMultiplicity μ → d₁ μ j = d₂ μ j) :
    hermiteInterpolant m d₁ = hermiteInterpolant m d₂ := by
  classical
  rw [hermiteInterpolant_eq, hermiteInterpolant_eq]
  split_ifs with hdeg
  · rfl
  · refine congrArg (· %ₘ m) (Finset.sum_congr rfl fun μ _ ↦ congrArg (· * _)
      (Finset.sum_congr rfl fun j hj ↦ by rw [h μ j (Finset.mem_range.mp hj)]))

/-- Additivity of `hermiteInterpolant` in the interpolation data `d`. -/
theorem hermiteInterpolant_add (m : K[X]) (d₁ d₂ : K → ℕ → K) :
    hermiteInterpolant m (d₁ + d₂) = hermiteInterpolant m d₁ + hermiteInterpolant m d₂ := by
  classical
  by_cases hdeg : m.natDegree = 0
  · simp [hermiteInterpolant_of_natDegree_eq_zero hdeg]
  · simp only [hermiteInterpolant_eq, hdeg, ↓reduceIte, Pi.add_apply, add_div, map_add,
      add_mul, Finset.sum_add_distrib, add_modByMonic]

/-- Scalar homogeneity of `hermiteInterpolant` in the interpolation data `d`. -/
theorem hermiteInterpolant_smul (m : K[X]) (c : K) (d : K → ℕ → K) :
    hermiteInterpolant m (c • d) = C c * hermiteInterpolant m d := by
  classical
  by_cases hdeg : m.natDegree = 0
  · simp [hermiteInterpolant_of_natDegree_eq_zero hdeg]
  · simp only [hermiteInterpolant_eq, hdeg, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
      mul_div_assoc, map_mul]
    simp_rw [mul_assoc, ← Finset.mul_sum, ← smul_eq_C_mul, smul_mul_assoc, ← Finset.smul_sum]
    rw [smul_modByMonic, smul_eq_C_mul]

/-- Subtractivity of `hermiteInterpolant` in the interpolation data `d`. -/
theorem hermiteInterpolant_sub (m : K[X]) (d₁ d₂ : K → ℕ → K) :
    hermiteInterpolant m (d₁ - d₂) = hermiteInterpolant m d₁ - hermiteInterpolant m d₂ := by
  classical
  by_cases hdeg : m.natDegree = 0
  · simp [hermiteInterpolant_of_natDegree_eq_zero hdeg]
  · simp only [hermiteInterpolant_eq, hdeg, ↓reduceIte, Pi.sub_apply, sub_div, map_sub,
      sub_mul, Finset.sum_sub_distrib, sub_modByMonic]

/-- For every monic polynomial `m : K[X]`, `hermiteInterpolant m d` has degree strictly less than
`m.degree`. -/
theorem degree_hermiteInterpolant_lt {m : K[X]} (hm : m.Monic) (d : K → ℕ → K) :
    (hermiteInterpolant m d).degree < m.degree := by
  rw [hermiteInterpolant_def]
  split_ifs with hdeg
  · rw [degree_zero, degree_eq_natDegree hm.ne_zero, hdeg]
    exact WithBot.bot_lt_coe 0
  · exact degree_modByMonic_lt _ hm

/-- For every monic polynomial `m : K[X]` of positive degree, `hermiteInterpolant m d` has
`natDegree` strictly less than `m.natDegree`. -/
theorem natDegree_hermiteInterpolant_lt {m : K[X]} (hm : m.Monic) (hdeg : 0 < m.natDegree)
    (d : K → ℕ → K) : (hermiteInterpolant m d).natDegree < m.natDegree := by
  rcases eq_or_ne (hermiteInterpolant m d) 0 with h0 | h0
  · rwa [h0, natDegree_zero]
  · have hlt := degree_hermiteInterpolant_lt hm d
    rwa [degree_eq_natDegree h0, degree_eq_natDegree hm.ne_zero, Nat.cast_lt] at hlt

private lemma eval_hasseDeriv_localTaylor {μ : K} {n : ℕ} (d : ℕ → K) {k : ℕ} (hk : k < n) :
    (hasseDeriv k
      (∑ j ∈ Finset.range n, C (d j / (j ! : K)) * (X - C μ) ^ j)).eval μ =
      d k / (k ! : K) := by
  simp only [map_sum, ← smul_eq_C_mul, LinearMap.map_smul, eval_finsetSum, eval_smul,
    eval_hasseDeriv_X_sub_C_pow, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    simp [Ne.symm hjk]
  · intro hmem
    exact (hmem (Finset.mem_range.mpr hk)).elim

private lemma prod_roots_toFinset_eq_of_monic_of_splits [DecidableEq K] {m : K[X]}
    (hm : m.Monic) (hs : m.Splits) :
    ∏ μ ∈ m.roots.toFinset, (X - C μ) ^ m.rootMultiplicity μ = m := by
  conv_rhs => rw [hs.eq_prod_roots_of_monic hm]
  rw [Finset.prod_multiset_map_count]
  exact Finset.prod_congr rfl fun μ _ ↦ by rw [count_roots]

private lemma eq_of_pow_dvd_sub_of_lt_rootMultiplicity {m p q : K[X]} {μ : K}
    (hdvd : (X - C μ) ^ m.rootMultiplicity μ ∣ p - q) {j : ℕ}
    (hj : j < m.rootMultiplicity μ) :
    (derivative^[j] p).eval μ = (derivative^[j] q).eval μ := by
  have hder : (X - C μ) ^ (m.rootMultiplicity μ - j) ∣ derivative^[j] (p - q) :=
    pow_sub_dvd_iterate_derivative_of_pow_dvd j hdvd
  have hlin : (X - C μ) ∣ derivative^[j] p - derivative^[j] q := by
    rw [← iterate_derivative_sub]
    exact (dvd_pow_self _ (Nat.sub_ne_zero_of_lt hj)).trans hder
  have hev := eval_eq_zero_of_dvd_of_eval_eq_zero hlin (by rw [eval_sub, eval_X, eval_C, sub_self])
  rw [eval_sub, sub_eq_zero] at hev
  exact hev

end FieldDef

section CharZeroField

variable {K : Type*} [Field K] [CharZero K]

private lemma eval_iterate_derivative_localTaylor {μ : K} {n : ℕ} (d : ℕ → K) {k : ℕ}
    (hk : k < n) :
    (derivative^[k]
      (∑ j ∈ Finset.range n, C (d j / (j ! : K)) * (X - C μ) ^ j)).eval μ = d k := by
  have hk_ne : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfac := congrArg (fun p : K[X] ↦ p.eval μ)
    (congrFun (factorial_smul_hasseDeriv (R := K) k)
      (∑ j ∈ Finset.range n, C (d j / (j ! : K)) * (X - C μ) ^ j))
  rw [LinearMap.smul_apply, nsmul_eq_mul, eval_mul, eval_natCast,
    eval_hasseDeriv_localTaylor d hk, mul_div_cancel₀ _ hk_ne] at hfac
  exact hfac.symm

/-- At every root `μ` of a monic polynomial `m : K[X]` and every derivative order
`j < m.rootMultiplicity μ`, the `j`-th formal derivative of `hermiteInterpolant m d` evaluates
to `d μ j` at `μ`. -/
theorem eval_iterate_derivative_hermiteInterpolant {m : K[X]} (hm : m.Monic) (d : K → ℕ → K)
    {μ : K} {j : ℕ} (hj : j < m.rootMultiplicity μ) :
    (derivative^[j] (hermiteInterpolant m d)).eval μ = d μ j := by
  classical
  have hpos : 0 < m.rootMultiplicity μ := Nat.zero_le j |>.trans_lt hj
  have hμ_mem : μ ∈ m.roots.toFinset :=
    Multiset.mem_toFinset.mpr ((mem_roots hm.ne_zero).mpr
      ((rootMultiplicity_pos hm.ne_zero).mp hpos))
  have hm_deg : m.natDegree ≠ 0 := by
    intro h0
    have h1 : m = 1 := by
      rw [eq_C_of_natDegree_eq_zero h0]
      have hlc := hm.coeff_natDegree
      rw [h0] at hlc
      rw [hlc, C_1]
    simp [h1] at hpos
  let s := m.roots.toFinset
  let hs_sep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → IsUnit (a - b) :=
    fun _ _ _ _ hne ↦ (sub_ne_zero.mpr hne).isUnit
  let T : K → K[X] := fun ν ↦ ∑ k ∈ Finset.range (m.rootMultiplicity ν),
    C (d ν k / (k ! : K)) * (X - C ν) ^ k
  let H₀ : K[X] :=
    ∑ ν ∈ s, T ν * _root_.Module.End.primarySpectralProjPoly s hs_sep m.rootMultiplicity ν
  have hH_eq : hermiteInterpolant m d = H₀ %ₘ m := by
    rw [hermiteInterpolant_eq]
    simp [hm_deg, H₀, T, s]
  have hdvd_rem : (X - C μ) ^ m.rootMultiplicity μ ∣ H₀ - hermiteInterpolant m d := by
    have hdiv := modByMonic_add_div H₀ m
    rw [← hH_eq] at hdiv
    exact (pow_rootMultiplicity_dvd m μ).trans ⟨H₀ /ₘ m, sub_eq_iff_eq_add'.mpr hdiv.symm⟩
  have hdvd_loc : (X - C μ) ^ m.rootMultiplicity μ ∣ H₀ - T μ := by
    have hsplit : H₀ - T μ =
        -(T μ * (1 - _root_.Module.End.primarySpectralProjPoly s hs_sep m.rootMultiplicity μ)) +
          ∑ ν ∈ s.erase μ,
            T ν * _root_.Module.End.primarySpectralProjPoly s hs_sep m.rootMultiplicity ν := by
      dsimp only [H₀]; rw [← Finset.add_sum_erase s _ hμ_mem]; ring
    rw [hsplit]
    refine dvd_add ?_ (Finset.dvd_sum fun ν hν ↦ ?_)
    · rw [dvd_neg]
      exact dvd_mul_of_dvd_right (PaperLib.Module.End.pow_dvd_one_sub_primarySpectralProjPoly hs_sep
        m.rootMultiplicity hμ_mem) _
    · exact dvd_mul_of_dvd_right (PaperLib.Module.End.pow_dvd_primarySpectralProjPoly_of_ne hs_sep
        m.rootMultiplicity (Finset.mem_of_mem_erase hν) hμ_mem
        (Finset.ne_of_mem_erase hν).symm) _
  have hdvd : (X - C μ) ^ m.rootMultiplicity μ ∣ hermiteInterpolant m d - T μ := by
    rw [show hermiteInterpolant m d - T μ = (H₀ - T μ) - (H₀ - hermiteInterpolant m d) by ring]
    exact dvd_sub hdvd_loc hdvd_rem
  rw [eq_of_pow_dvd_sub_of_lt_rootMultiplicity hdvd hj]
  exact eval_iterate_derivative_localTaylor (d μ) hj

/-- **Uniqueness of Hermite interpolation.** If `m : K[X]` is monic and splits over `K` (of
characteristic zero), and `q : K[X]` satisfies `q.degree < m.degree` and matches all derivative
jets `d μ j` (`j < m.rootMultiplicity μ`), then `q = hermiteInterpolant m d`. -/
theorem eq_hermiteInterpolant_of_degree_lt {m q : K[X]} (hm : m.Monic) (hs : m.Splits)
    {d : K → ℕ → K} (hdeg : q.degree < m.degree)
    (hq : ∀ μ j, j < m.rootMultiplicity μ → (derivative^[j] q).eval μ = d μ j) :
    q = hermiteInterpolant m d := by
  classical
  have hdvd_root : ∀ μ ∈ m.roots.toFinset, (X - C μ) ^ m.rootMultiplicity μ ∣
      q - hermiteInterpolant m d := fun μ _ ↦ by
    rw [X_sub_C_pow_dvd_iff_forall_eval_hasseDeriv_eq_zero]
    intro j hj
    have hj_ne : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hfac := congrArg (fun p : K[X] ↦ p.eval μ)
      (congrFun (factorial_smul_hasseDeriv (R := K) j) (q - hermiteInterpolant m d))
    rw [LinearMap.smul_apply, nsmul_eq_mul, eval_mul, eval_natCast, iterate_derivative_sub,
      eval_sub, hq μ j hj, eval_iterate_derivative_hermiteInterpolant hm d hj, sub_self] at hfac
    exact (mul_eq_zero.mp hfac).resolve_left hj_ne
  have hdvd_m : m ∣ q - hermiteInterpolant m d := by
    conv_lhs => rw [← prod_roots_toFinset_eq_of_monic_of_splits hm hs]
    exact Finset.prod_dvd_of_coprime (pairwise_isCoprime_X_sub_C_pow _ _) hdvd_root
  have hdeg_sub : (q - hermiteInterpolant m d).degree < m.degree :=
    (degree_sub_le q (hermiteInterpolant m d)).trans_lt
      (max_lt hdeg (degree_hermiteInterpolant_lt hm d))
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdvd_m hdeg_sub)

/-- **Existence and uniqueness of the Hermite interpolating polynomial.** For a monic split
polynomial `m : K[X]` over a characteristic-zero field `K` and arbitrary derivative-jet data
`d : K → ℕ → K`, there exists a unique polynomial `q : K[X]` of degree `< m.degree` satisfying
`(derivative^[j] q).eval μ = d μ j` for every `μ : K` and every `j < m.rootMultiplicity μ`. -/
theorem existsUnique_hermiteInterpolant {m : K[X]} (hm : m.Monic) (hs : m.Splits)
    (d : K → ℕ → K) :
    ∃! q : K[X], q.degree < m.degree ∧
      ∀ μ j, j < m.rootMultiplicity μ → (derivative^[j] q).eval μ = d μ j :=
  ⟨hermiteInterpolant m d,
    ⟨degree_hermiteInterpolant_lt hm d,
      fun _ _ hj ↦ eval_iterate_derivative_hermiteInterpolant hm d hj⟩,
    fun _ ⟨hdeg, hq⟩ ↦ eq_hermiteInterpolant_of_degree_lt hm hs hdeg hq⟩

/-- **Remainder modulo a monic split polynomial as a Hermite interpolant.** For any `p : K[X]`
and monic split `m : K[X]` over a characteristic-zero field `K`,
`p %ₘ m = hermiteInterpolant m (fun μ j ↦ (derivative^[j] p).eval μ)`. -/
theorem modByMonic_eq_hermiteInterpolant {m : K[X]} (hm : m.Monic) (hs : m.Splits) (p : K[X]) :
    p %ₘ m = hermiteInterpolant m (fun μ j ↦ (derivative^[j] p).eval μ) := by
  refine eq_hermiteInterpolant_of_degree_lt hm hs (degree_modByMonic_lt p hm) fun μ j hj ↦ ?_
  have hdvd : (X - C μ) ^ m.rootMultiplicity μ ∣ p - p %ₘ m :=
    (pow_rootMultiplicity_dvd m μ).trans ⟨p /ₘ m, by linear_combination -(modByMonic_add_div p m)⟩
  exact (eq_of_pow_dvd_sub_of_lt_rootMultiplicity hdvd hj).symm

/-- A monic split polynomial `m : K[X]` divides `p - q` if and only if `p` and `q` share all
formal derivatives of order `< m.rootMultiplicity μ` at every `μ : K`. -/
theorem dvd_sub_iff_forall_eval_iterate_derivative_eq {m p q : K[X]} (hm : m.Monic)
    (hs : m.Splits) :
    m ∣ p - q ↔ ∀ μ j, j < m.rootMultiplicity μ →
      (derivative^[j] p).eval μ = (derivative^[j] q).eval μ := by
  constructor
  · intro hdvd μ j hj
    exact eq_of_pow_dvd_sub_of_lt_rootMultiplicity ((pow_rootMultiplicity_dvd m μ).trans hdvd) hj
  · intro heq
    have hrem : p %ₘ m = q %ₘ m := by
      rw [modByMonic_eq_hermiteInterpolant hm hs p, modByMonic_eq_hermiteInterpolant hm hs q]
      exact hermiteInterpolant_congr heq
    have hp := modByMonic_add_div p m
    have hq := modByMonic_add_div q m
    rw [hrem] at hp
    exact ⟨p /ₘ m - q /ₘ m, by linear_combination hp.symm - hq.symm⟩

/-- If `a` in a `K`-algebra `A` is annihilated by a monic split polynomial `m : K[X]`, then
evaluating any polynomial `p : K[X]` at `a` equals evaluating the Hermite interpolant of `p`
modulo `m` at `a`. -/
theorem aeval_eq_hermiteInterpolant_of_aeval_eq_zero {A : Type*} [Ring A] [Algebra K A]
    {m : K[X]} (hm : m.Monic) (hs : m.Splits) {a : A} (ha : aeval a m = 0) (p : K[X]) :
    aeval a p = aeval a (hermiteInterpolant m (fun μ j ↦ (derivative^[j] p).eval μ)) := by
  rw [← modByMonic_eq_hermiteInterpolant hm hs p, aeval_modByMonic_eq_self_of_root ha]

/-- Hermite interpolation for a linear factor `X - C a` recovers the constant polynomial
`C (d a 0)`. -/
@[simp]
theorem hermiteInterpolant_X_sub_C (a : K) (d : K → ℕ → K) :
    hermiteInterpolant (X - C a) d = C (d a 0) := by
  refine (eq_hermiteInterpolant_of_degree_lt (monic_X_sub_C a) (Splits.X_sub_C a) ?_ ?_).symm
  · exact (degree_C_le).trans_lt (by simp)
  · intro μ j hj
    have hμ : μ = a := by
      by_contra hne
      have h0 : (X - C a).rootMultiplicity μ = 0 :=
        rootMultiplicity_eq_zero (by simp [sub_eq_zero, hne])
      omega
    subst hμ
    rw [rootMultiplicity_X_sub_C_self] at hj
    have hj0 : j = 0 := by omega
    subst hj0
    simp

/-- When `m` is monic, splits, and has positive degree, the Hermite interpolant of the constant
`1` jet `(μ, j) ↦ if j = 0 then 1 else 0` equals `1`. -/
theorem hermiteInterpolant_const_one {m : K[X]} (hm : m.Monic) (hs : m.Splits)
    (hdeg : 0 < m.natDegree) :
    hermiteInterpolant m (fun _ j ↦ if j = 0 then 1 else 0) = 1 := by
  refine (eq_hermiteInterpolant_of_degree_lt hm hs ?_ ?_).symm
  · rw [degree_one, degree_eq_natDegree hm.ne_zero]
    exact Nat.cast_lt.mpr hdeg
  · intro μ j _
    cases j <;> simp

end CharZeroField

section NormedFieldHermite

variable {K : Type*} [NontriviallyNormedField K] [CharZero K]

/-- Analytic iterated-derivative interpolation property: at every `μ : K` and every derivative
order `j < m.rootMultiplicity μ`, the `j`-th iterated derivative `iteratedDeriv j` of
`x ↦ (hermiteInterpolant m d).eval x` at `μ` equals `d μ j`. In particular, this holds at every
root `μ ∈ m.roots.toFinset` (while outside the roots of `m`, `m.rootMultiplicity μ = 0`). -/
theorem iteratedDeriv_eval_hermiteInterpolant {m : K[X]} (hm : m.Monic) (d : K → ℕ → K)
    {μ : K} {j : ℕ} (hj : j < m.rootMultiplicity μ) :
    iteratedDeriv j (fun x ↦ (hermiteInterpolant m d).eval x) μ = d μ j := by
  rw [congrFun ((hermiteInterpolant m d).iteratedDeriv j) μ]
  exact eval_iterate_derivative_hermiteInterpolant hm d hj

/-- Analytic uniqueness of Hermite interpolation: if `m : K[X]` is monic and splits over a
characteristic-zero nontrivially normed field `K`, and `q : K[X]` has `q.degree < m.degree` with
`iteratedDeriv j (fun x ↦ q.eval x) μ = d μ j` for `j < m.rootMultiplicity μ`, then
`q = hermiteInterpolant m d`. -/
theorem eq_hermiteInterpolant_of_degree_lt_iteratedDeriv {m q : K[X]} (hm : m.Monic)
    (hs : m.Splits) {d : K → ℕ → K} (hdeg : q.degree < m.degree)
    (hq : ∀ μ j, j < m.rootMultiplicity μ → iteratedDeriv j (fun x ↦ q.eval x) μ = d μ j) :
    q = hermiteInterpolant m d :=
  eq_hermiteInterpolant_of_degree_lt hm hs hdeg fun μ j hj ↦
    (congrFun (q.iteratedDeriv j) μ).symm.trans (hq μ j hj)

/-- Analytic existence and uniqueness of the Hermite interpolating polynomial over a
characteristic-zero nontrivially normed field `K`. -/
theorem existsUnique_hermiteInterpolant_iteratedDeriv {m : K[X]} (hm : m.Monic) (hs : m.Splits)
    (d : K → ℕ → K) :
    ∃! q : K[X], q.degree < m.degree ∧
      ∀ μ j, j < m.rootMultiplicity μ → iteratedDeriv j (fun x ↦ q.eval x) μ = d μ j :=
  ⟨hermiteInterpolant m d,
    ⟨degree_hermiteInterpolant_lt hm d, fun _ _ hj ↦ iteratedDeriv_eval_hermiteInterpolant hm d hj⟩,
    fun _ ⟨hdeg, hq⟩ ↦ eq_hermiteInterpolant_of_degree_lt_iteratedDeriv hm hs hdeg hq⟩

/-- Remainder modulo a monic split polynomial expressed via analytic `iteratedDeriv`. -/
theorem modByMonic_eq_hermiteInterpolant_iteratedDeriv {m : K[X]} (hm : m.Monic) (hs : m.Splits)
    (p : K[X]) :
    p %ₘ m = hermiteInterpolant m (fun μ j ↦ iteratedDeriv j (fun x ↦ p.eval x) μ) := by
  rw [modByMonic_eq_hermiteInterpolant hm hs p]
  exact hermiteInterpolant_congr fun μ j _ ↦ (congrFun (p.iteratedDeriv j) μ).symm

end NormedFieldHermite

end HermiteInterpolant

section LagrangeHermite

section Defs

variable {K : Type*} [NontriviallyNormedField K] [DecidableEq K]

/-- The explicit Lagrange–Hermite Taylor factor $h_i(X) = \sum_{k=0}^{n_i - 1}
\frac{1}{k!} \phi_i^{(k)}(\lambda_i) (X - \lambda_i)^k$ of degree $< n_i$, where
$\phi_i(z) = \bigl(\prod_{j \in s \setminus \{i\}} (z - j)^{n_j}\bigr)^{-1}$. -/
noncomputable def lagrangeHermiteFactor (s : Finset K) (n : K → ℕ) (i : K) : K[X] :=
  ∑ k ∈ Finset.range (n i),
    C (iteratedDeriv k (fun z : K ↦ (∏ j ∈ s.erase i, (z - j) ^ n j)⁻¹) i / (k ! : K)) *
      (X - C i) ^ k

/-- Definitional unfolding of `PaperLib.Polynomial.lagrangeHermiteFactor`. -/
theorem lagrangeHermiteFactor_def (s : Finset K) (n : K → ℕ) (i : K) :
    lagrangeHermiteFactor s n i =
      ∑ k ∈ Finset.range (n i),
        C (iteratedDeriv k (fun z : K ↦ (∏ j ∈ s.erase i, (z - j) ^ n j)⁻¹) i / (k ! : K)) *
          (X - C i) ^ k := by
  rfl

@[simp, grind =]
theorem lagrangeHermiteFactor_of_eq_zero (s : Finset K) {n : K → ℕ} {i : K} (hn : n i = 0) :
    lagrangeHermiteFactor s n i = 0 := by
  simp [lagrangeHermiteFactor_def, hn]

@[simp, grind =]
theorem lagrangeHermiteFactor_singleton (n : K → ℕ) (i : K) :
    lagrangeHermiteFactor ({i} : Finset K) n i = if n i = 0 then 0 else 1 := by
  by_cases hn : n i = 0
  · simp [hn]
  · simp only [lagrangeHermiteFactor_def, Finset.erase_singleton, Finset.prod_empty, inv_one,
      hn, ↓reduceIte]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0; simp [iteratedDeriv_const, hk0]
    · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.pos_of_ne_zero hn))).elim

/-- `lagrangeHermiteFactor s n i` has degree strictly less than `n i`. -/
theorem degree_lagrangeHermiteFactor_lt (s : Finset K) (n : K → ℕ) (i : K) :
    (lagrangeHermiteFactor s n i).degree < (n i : WithBot ℕ) := by
  by_cases hn : n i = 0
  · simp [hn]
  · rw [lagrangeHermiteFactor_def]
    refine (degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (n i))).mpr fun k hk ↦ ?_
    refine (degree_mul_le _ _).trans_lt ?_
    refine (add_le_add degree_C_le (degree_pow_le _ _)).trans_lt ?_
    rw [degree_X_sub_C, zero_add, nsmul_eq_mul, mul_one]
    exact WithBot.coe_lt_coe.mpr (Finset.mem_range.mp hk)

/-- When `0 < n i`, `lagrangeHermiteFactor s n i` has `natDegree` strictly less than `n i`. -/
theorem natDegree_lagrangeHermiteFactor_lt (s : Finset K) {n : K → ℕ} {i : K} (hi : 0 < n i) :
    (lagrangeHermiteFactor s n i).natDegree < n i := by
  rcases eq_or_ne (lagrangeHermiteFactor s n i) 0 with h0 | h0
  · rwa [h0, natDegree_zero]
  · have hlt := degree_lagrangeHermiteFactor_lt s n i
    rwa [degree_eq_natDegree h0, Nat.cast_lt] at hlt

end Defs

section Unity

private lemma eval_prod_X_sub_C_pow {K : Type*} [CommRing K] (s : Finset K) (n : K → ℕ) (z : K) :
    (∏ j ∈ s, (X - C j) ^ n j).eval z = ∏ j ∈ s, (z - j) ^ n j := by
  rw [← coe_evalRingHom, map_prod]
  exact Finset.prod_congr rfl fun j _ ↦ by simp

private lemma monic_prod_X_sub_C_pow {K : Type*} [CommRing K] (s : Finset K) (n : K → ℕ) :
    (∏ j ∈ s, (X - C j) ^ n j).Monic :=
  monic_prod_of_monic s _ fun i _ ↦ (monic_X_sub_C i).pow (n i)

private lemma splits_prod_X_sub_C_pow {K : Type*} [CommRing K] (s : Finset K) (n : K → ℕ) :
    (∏ j ∈ s, (X - C j) ^ n j).Splits :=
  Splits.prod fun i _ ↦ (Splits.X_sub_C i).pow (n i)

private lemma degree_prod_X_sub_C_pow {K : Type*} [Field K] (s : Finset K) (n : K → ℕ) :
    (∏ j ∈ s, (X - C j) ^ n j).degree = ((∑ j ∈ s, n j : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (monic_prod_X_sub_C_pow s n).ne_zero]
  congr 1
  rw [natDegree_prod_of_monic _ _ (fun j _ ↦ (monic_X_sub_C j).pow (n j))]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

private lemma rootMultiplicity_prod_X_sub_C_pow {K : Type*} [Field K] [DecidableEq K]
    (s : Finset K) (n : K → ℕ) (μ : K) :
    (∏ j ∈ s, (X - C j) ^ n j).rootMultiplicity μ = if μ ∈ s then n μ else 0 := by
  by_cases hμ : μ ∈ s
  · simp only [hμ, ↓reduceIte]
    have hq_ne : (∏ j ∈ s.erase μ, (X - C j) ^ n j) ≠ 0 :=
      (monic_prod_X_sub_C_pow (s.erase μ) n).ne_zero
    have hev_ne : (∏ j ∈ s.erase μ, (X - C j) ^ n j).eval μ ≠ 0 := by
      rw [eval_prod_X_sub_C_pow]
      exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
        pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hj).symm)
    rw [← Finset.mul_prod_erase s (fun j ↦ (X - C j) ^ n j) hμ, mul_comm,
      rootMultiplicity_mul_X_sub_C_pow hq_ne, rootMultiplicity_eq_zero hev_ne, zero_add]
  · simp only [hμ, ↓reduceIte]
    refine rootMultiplicity_eq_zero ?_
    rw [IsRoot.def, eval_prod_X_sub_C_pow]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
      pow_ne_zero _ (sub_ne_zero.mpr fun heq ↦ hμ (heq ▸ hj))

variable {K : Type*} [NontriviallyNormedField K] [DecidableEq K]

/-- Orthogonality of the explicit Lagrange–Hermite projector polynomials modulo
`∏ j ∈ s, (X - C j) ^ n j`. -/
theorem prod_dvd_lagrangeHermiteFactor_mul_prod_erase_mul (s : Finset K) (n : K → ℕ)
    {i k : K} (hik : i ≠ k) :
    (∏ j ∈ s, (X - C j) ^ n j) ∣
      (lagrangeHermiteFactor s n i * ∏ j ∈ s.erase i, (X - C j) ^ n j) *
        (lagrangeHermiteFactor s n k * ∏ j ∈ s.erase k, (X - C j) ^ n j) := by
  refine Finset.prod_dvd_of_coprime (pairwise_isCoprime_X_sub_C_pow s n) fun m hm ↦ ?_
  by_cases hmi : m = i
  · subst hmi
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hik, hm⟩)) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hmi, hm⟩)) _) _

variable [CharZero K]

/-- At each node `i`, `(X - C i) ^ n i` divides
`1 - lagrangeHermiteFactor s n i * ∏ j ∈ s.erase i, (X - C j) ^ n j`. -/
theorem pow_dvd_one_sub_lagrangeHermiteFactor_mul (s : Finset K) (n : K → ℕ) (i : K) :
    (X - C i) ^ n i ∣
      1 - lagrangeHermiteFactor s n i * ∏ j ∈ s.erase i, (X - C j) ^ n j := by
  let Q : K[X] := ∏ j ∈ s.erase i, (X - C j) ^ n j
  have hQ_ne : Q.eval i ≠ 0 := by
    rw [eval_prod_X_sub_C_pow]
    exact Finset.prod_ne_zero_iff.mpr fun j hj ↦
      pow_ne_zero _ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hj).symm)
  have hdvd := X_sub_C_pow_dvd_sub_sum_iteratedDeriv_mul (P := (1 : K[X])) (Q := Q) hQ_ne (n i)
  have hfun : (fun x : K ↦ (1 : K[X]).eval x / Q.eval x) =
      fun x : K ↦ (∏ j ∈ s.erase i, (x - j) ^ n j)⁻¹ := by
    ext x
    rw [eval_one, one_div, eval_prod_X_sub_C_pow]
  simpa only [lagrangeHermiteFactor_def, hfun, Q] using hdvd

/-- **Lagrange–Hermite Polynomial Partition of Unity.** For any nonempty finite set `s` of
distinct nodes in a characteristic-zero nontrivially normed field `K` (such as `ℂ`, `ℝ`, or `ℚ`)
and any positive multiplicities `n i > 0` (`i ∈ s`),
`∑ i ∈ s, lagrangeHermiteFactor s n i * ∏ j ∈ s.erase i, (X - C j) ^ n j = 1`. -/
theorem sum_lagrangeHermiteFactor_mul_prod_erase {s : Finset K} {n : K → ℕ}
    (hs_pos : ∀ i ∈ s, 0 < n i) (hs_ne : s.Nonempty) :
    ∑ i ∈ s, lagrangeHermiteFactor s n i * ∏ j ∈ s.erase i, (X - C j) ^ n j = 1 := by
  let M : K[X] := ∏ j ∈ s, (X - C j) ^ n j
  let S : K[X] := ∑ i ∈ s, lagrangeHermiteFactor s n i * ∏ j ∈ s.erase i, (X - C j) ^ n j
  have hM_deg : M.degree = ((∑ j ∈ s, n j : ℕ) : WithBot ℕ) := degree_prod_X_sub_C_pow s n
  have hdvd_one_sub : M ∣ 1 - S := by
    refine Finset.prod_dvd_of_coprime (pairwise_isCoprime_X_sub_C_pow s n) fun k hk ↦ ?_
    have hsplit : 1 - S =
        (1 - lagrangeHermiteFactor s n k * ∏ j ∈ s.erase k, (X - C j) ^ n j) -
          ∑ i ∈ s.erase k, lagrangeHermiteFactor s n i * ∏ j ∈ s.erase i, (X - C j) ^ n j := by
      dsimp only [S]
      rw [← Finset.add_sum_erase s _ hk]
      ring
    rw [hsplit]
    refine dvd_sub (pow_dvd_one_sub_lagrangeHermiteFactor_mul s n k)
      (Finset.dvd_sum fun i hi ↦ ?_)
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, hk⟩)) _
  have hS_deg_lt : S.degree < M.degree := by
    rw [hM_deg]
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
    intro i hi
    refine (degree_mul_le _ _).trans_lt ?_
    rw [degree_prod_X_sub_C_pow, ← Finset.add_sum_erase s n hi, Nat.cast_add]
    exact WithBot.add_lt_add_of_lt_of_le (WithBot.natCast_ne_bot _)
      (degree_lagrangeHermiteFactor_lt s n i) le_rfl
  have h1_deg_lt : (1 : K[X]).degree < M.degree := by
    rw [degree_one, hM_deg]
    obtain ⟨i₀, hi₀⟩ := hs_ne
    exact WithBot.coe_lt_coe.mpr
      ((hs_pos i₀ hi₀).trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀))
  exact (sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hdvd_one_sub
    ((degree_sub_le 1 S).trans_lt (max_lt h1_deg_lt hS_deg_lt)))).symm

/-- Idempotency of the explicit Lagrange–Hermite projector polynomial modulo
`∏ j ∈ s, (X - C j) ^ n j`. -/
theorem prod_dvd_sq_sub_lagrangeHermiteFactor_mul_prod_erase (s : Finset K) (n : K → ℕ)
    {i : K} (hi : i ∈ s) :
    (∏ j ∈ s, (X - C j) ^ n j) ∣
      (lagrangeHermiteFactor s n i * ∏ j ∈ s.erase i, (X - C j) ^ n j) ^ 2 -
        lagrangeHermiteFactor s n i * ∏ j ∈ s.erase i, (X - C j) ^ n j := by
  refine Finset.prod_dvd_of_coprime (pairwise_isCoprime_X_sub_C_pow s n) fun m hm ↦ ?_
  let p := lagrangeHermiteFactor s n i * ∏ j ∈ s.erase i, (X - C j) ^ n j
  rw [show p ^ 2 - p = -(p * (1 - p)) by ring, dvd_neg]
  by_cases hmi : m = i
  · subst hmi
    exact dvd_mul_of_dvd_right (pow_dvd_one_sub_lagrangeHermiteFactor_mul s n m) _
  · exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hmi, hm⟩)) _) _

/-- Complementary factorization of `1 - p_i` by `(X - C i) ^ n i`:
`1 - h_i ∏_{j ≠ i} (X - j)^{n_j} = (X - i)^{n_i} ∑_{k ≠ i} h_k ∏_{j ∉ {i, k}} (X - j)^{n_j}`. -/
theorem one_sub_lagrangeHermiteFactor_mul_prod_erase_eq {s : Finset K} {n : K → ℕ}
    (hs_pos : ∀ j ∈ s, 0 < n j) {i : K} (hi : i ∈ s) :
    1 - lagrangeHermiteFactor s n i * ∏ j ∈ s.erase i, (X - C j) ^ n j =
      (X - C i) ^ n i *
        ∑ k ∈ s.erase i, lagrangeHermiteFactor s n k *
          ∏ j ∈ (s.erase i).erase k, (X - C j) ^ n j := by
  have h1 := sum_lagrangeHermiteFactor_mul_prod_erase hs_pos ⟨i, hi⟩
  conv_lhs => rw [← h1, ← Finset.add_sum_erase s _ hi, add_sub_cancel_left]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hi_erase : i ∈ s.erase k := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hk).symm, hi⟩
  have herase_comm : (s.erase k).erase i = (s.erase i).erase k := by
    ext j; simp only [Finset.mem_erase]; tauto
  calc
    lagrangeHermiteFactor s n k * ∏ j ∈ s.erase k, (X - C j) ^ n j
      = lagrangeHermiteFactor s n k *
          ((X - C i) ^ n i * ∏ j ∈ (s.erase k).erase i, (X - C j) ^ n j) := by
          rw [Finset.mul_prod_erase (s.erase k) (fun j ↦ (X - C j) ^ n j) hi_erase]
    _ = (X - C i) ^ n i *
          (lagrangeHermiteFactor s n k * ∏ j ∈ (s.erase i).erase k, (X - C j) ^ n j) := by
          rw [herase_comm]; ring

/-- The explicit Lagrange–Hermite projector polynomial
`lagrangeHermiteFactor s n i * ∏ j ∈ s.erase i, (X - C j) ^ n j` coincides with the Hermite
interpolant modulo `m = ∏ j ∈ s, (X - C j) ^ n j` that takes value `1` at `i`, value `0` at all
other nodes in `s`, and `0` for all derivatives of order `≥ 1`. -/
theorem lagrangeHermiteFactor_mul_prod_erase_eq_hermiteInterpolant (s : Finset K) (n : K → ℕ)
    {i : K} (hi : i ∈ s) :
    lagrangeHermiteFactor s n i * ∏ j ∈ s.erase i, (X - C j) ^ n j =
      hermiteInterpolant (∏ j ∈ s, (X - C j) ^ n j)
        (fun μ k ↦ if μ = i ∧ k = 0 then 1 else 0) := by
  let m : K[X] := ∏ j ∈ s, (X - C j) ^ n j
  let p : K[X] := lagrangeHermiteFactor s n i * ∏ j ∈ s.erase i, (X - C j) ^ n j
  have hp_deg : p.degree < m.degree := by
    refine (degree_mul_le _ _).trans_lt ?_
    rw [degree_prod_X_sub_C_pow, degree_prod_X_sub_C_pow, ← Finset.add_sum_erase s n hi,
      Nat.cast_add]
    exact WithBot.add_lt_add_of_lt_of_le (WithBot.natCast_ne_bot _)
      (degree_lagrangeHermiteFactor_lt s n i) le_rfl
  refine eq_hermiteInterpolant_of_degree_lt (monic_prod_X_sub_C_pow s n)
    (splits_prod_X_sub_C_pow s n) hp_deg fun μ k hk ↦ ?_
  rw [rootMultiplicity_prod_X_sub_C_pow] at hk
  by_cases hμs : μ ∈ s
  · simp only [hμs, ↓reduceIte] at hk
    have hk' : k < m.rootMultiplicity μ := by
      simpa [m, rootMultiplicity_prod_X_sub_C_pow, hμs] using hk
    by_cases hμi : μ = i
    · subst hμi
      have hdvd' : (X - C μ) ^ m.rootMultiplicity μ ∣ 1 - p := by
        simpa [m, rootMultiplicity_prod_X_sub_C_pow, hμs] using
          pow_dvd_one_sub_lagrangeHermiteFactor_mul s n μ
      rw [(eq_of_pow_dvd_sub_of_lt_rootMultiplicity hdvd' hk').symm]
      cases k <;> simp
    · have hdvd' : (X - C μ) ^ m.rootMultiplicity μ ∣ p - 0 := by
        simpa [m, rootMultiplicity_prod_X_sub_C_pow, hμs, sub_zero] using
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hμi, hμs⟩))
            (lagrangeHermiteFactor s n i)
      rw [eq_of_pow_dvd_sub_of_lt_rootMultiplicity hdvd' hk']
      simp [hμi]
  · simp only [hμs, ↓reduceIte] at hk
    exact (Nat.not_lt_zero k hk).elim

/-- Explicit representation of `hermiteInterpolant` for `m = ∏ j ∈ s, (X - C j) ^ n j` in terms
of the Lagrange–Hermite factors `lagrangeHermiteFactor s n i`. -/
theorem hermiteInterpolant_prod_eq_sum_lagrangeHermiteFactor (s : Finset K) (n : K → ℕ)
    (d : K → ℕ → K) :
    hermiteInterpolant (∏ j ∈ s, (X - C j) ^ n j) d =
      (∑ i ∈ s,
        ((∑ j ∈ Finset.range (n i), C (d i j / (j ! : K)) * (X - C i) ^ j) *
          lagrangeHermiteFactor s n i %ₘ (X - C i) ^ n i) *
        ∏ j ∈ s.erase i, (X - C j) ^ n j) := by
  let m : K[X] := ∏ j ∈ s, (X - C j) ^ n j
  let T : K → K[X] := fun i ↦ ∑ j ∈ Finset.range (n i), C (d i j / (j ! : K)) * (X - C i) ^ j
  let q : K[X] := ∑ i ∈ s, (T i * lagrangeHermiteFactor s n i %ₘ (X - C i) ^ n i) *
    ∏ j ∈ s.erase i, (X - C j) ^ n j
  have hdeg_q : q.degree < m.degree := by
    by_cases hs_ne : s.Nonempty
    · rw [degree_prod_X_sub_C_pow]
      refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).mpr ?_)
      intro i hi
      have hrem_lt : (T i * lagrangeHermiteFactor s n i %ₘ (X - C i) ^ n i).degree <
          (n i : WithBot ℕ) := by
        refine (degree_modByMonic_lt _ ((monic_X_sub_C i).pow (n i))).trans_le ?_
        rw [degree_eq_natDegree ((monic_X_sub_C i).pow (n i)).ne_zero]
        simp
      refine (degree_mul_le _ _).trans_lt ?_
      rw [degree_prod_X_sub_C_pow, ← Finset.add_sum_erase s n hi, Nat.cast_add]
      exact WithBot.add_lt_add_of_lt_of_le (WithBot.natCast_ne_bot _) hrem_lt le_rfl
    · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
      subst hs_ne
      simp [q, m]
  refine (eq_hermiteInterpolant_of_degree_lt (monic_prod_X_sub_C_pow s n)
    (splits_prod_X_sub_C_pow s n) hdeg_q fun μ k hk ↦ ?_).symm
  rw [rootMultiplicity_prod_X_sub_C_pow] at hk
  by_cases hμs : μ ∈ s
  · simp only [hμs, ↓reduceIte] at hk
    have hdvd_rem : (X - C μ) ^ n μ ∣ q - T μ := by
      have hsplit : q - T μ =
          ((T μ * lagrangeHermiteFactor s n μ %ₘ (X - C μ) ^ n μ) *
            ∏ j ∈ s.erase μ, (X - C j) ^ n j - T μ) +
            ∑ i ∈ s.erase μ,
              (T i * lagrangeHermiteFactor s n i %ₘ (X - C i) ^ n i) *
                ∏ j ∈ s.erase i, (X - C j) ^ n j := by
        dsimp only [q]; rw [← Finset.add_sum_erase s _ hμs]; ring
      rw [hsplit]
      refine dvd_add ?_ (Finset.dvd_sum fun i hi ↦ ?_)
      · have hdiv := modByMonic_add_div (T μ * lagrangeHermiteFactor s n μ) ((X - C μ) ^ n μ)
        have hmod : (X - C μ) ^ n μ ∣
            (T μ * lagrangeHermiteFactor s n μ %ₘ (X - C μ) ^ n μ) -
              T μ * lagrangeHermiteFactor s n μ :=
          ⟨-((T μ * lagrangeHermiteFactor s n μ) /ₘ (X - C μ) ^ n μ), by
            rw [mul_neg, eq_neg_iff_add_eq_zero, sub_add_eq_add_sub, hdiv, sub_self]⟩
        have h1 := dvd_mul_of_dvd_left hmod (∏ j ∈ s.erase μ, (X - C j) ^ n j)
        have h2 : (X - C μ) ^ n μ ∣
            -(T μ * (1 - lagrangeHermiteFactor s n μ * ∏ j ∈ s.erase μ, (X - C j) ^ n j)) :=
          dvd_neg.mpr (dvd_mul_of_dvd_right (pow_dvd_one_sub_lagrangeHermiteFactor_mul s n μ) _)
        convert dvd_add h1 h2 using 1; ring
      · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
          (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hi).symm, hμs⟩)) _
    have hdvd' : (X - C μ) ^ m.rootMultiplicity μ ∣ q - T μ := by
      simpa [m, rootMultiplicity_prod_X_sub_C_pow, hμs] using hdvd_rem
    have hk' : k < m.rootMultiplicity μ := by
      simpa [m, rootMultiplicity_prod_X_sub_C_pow, hμs] using hk
    rw [eq_of_pow_dvd_sub_of_lt_rootMultiplicity hdvd' hk']
    exact eval_iterate_derivative_localTaylor (d μ) hk
  · simp only [hμs, ↓reduceIte] at hk
    exact (Nat.not_lt_zero k hk).elim

end Unity

end LagrangeHermite

section Witnesses

/-- Concrete `ℚ[X]` witness for Hermite interpolation and degree-bound sharpness: for
`m = (X - 1) ^ 2 * (X - 2)` and jet data `(q(1), q'(1), q(2)) = (1, 2, 4)`, the unique
Hermite interpolant of degree `< 3` is `q₁ = X ^ 2`, whereas weakening `q.degree < m.degree` to
`q.natDegree ≤ m.natDegree` loses uniqueness since `q₂ = X ^ 2 + m` satisfies the identical
value and derivative conditions (both algebraically via `derivative^[j]` and analytically via
`iteratedDeriv j`) while `q₂ ≠ q₁`. -/
example :
    let m : ℚ[X] := (X - C 1) ^ 2 * (X - C 2)
    let d : ℚ → ℕ → ℚ := fun μ j ↦ if μ = 1 then (if j = 0 then 1 else 2) else 4
    let q₁ : ℚ[X] := X ^ 2
    let q₂ : ℚ[X] := X ^ 2 + m
    m.Monic ∧ m.Splits ∧ m.natDegree = 3 ∧
      m.rootMultiplicity 1 = 2 ∧ m.rootMultiplicity 2 = 1 ∧
      hermiteInterpolant m d = q₁ ∧
      q₁.degree < m.degree ∧
      (∀ q : ℚ[X], q.degree < m.degree →
        (∀ μ j, j < m.rootMultiplicity μ → (derivative^[j] q).eval μ = d μ j) → q = q₁) ∧
      q₂ ≠ q₁ ∧ q₂.natDegree ≤ m.natDegree ∧
      (∀ μ j, j < m.rootMultiplicity μ → (derivative^[j] q₂).eval μ = d μ j) ∧
      (∀ μ j, j < m.rootMultiplicity μ →
        iteratedDeriv j (fun x ↦ q₂.eval x) μ = d μ j) := by
  intro m d q₁ q₂
  have hm_monic : m.Monic := ((monic_X_sub_C (1 : ℚ)).pow 2).mul (monic_X_sub_C 2)
  have hm_splits : m.Splits := ((Splits.X_sub_C (1 : ℚ)).pow 2).mul (Splits.X_sub_C 2)
  have hm_deg : m.natDegree = 3 := by
    rw [show m = (X - C 1) ^ 2 * (X - C 2) from rfl,
      natDegree_mul ((monic_X_sub_C (1 : ℚ)).pow 2).ne_zero (monic_X_sub_C (2 : ℚ)).ne_zero,
      natDegree_pow, natDegree_X_sub_C, natDegree_X_sub_C]
  have hm_r1 : m.rootMultiplicity 1 = 2 := by
    rw [show m = (X - C 2) * (X - C 1) ^ 2 by ring,
      rootMultiplicity_mul_X_sub_C_pow (monic_X_sub_C (2 : ℚ)).ne_zero,
      rootMultiplicity_eq_zero (by norm_num [IsRoot] : ¬ (X - C (2 : ℚ)).IsRoot 1), zero_add]
  have hm_r2 : m.rootMultiplicity 2 = 1 := by
    rw [show m = (X - C 1) ^ 2 * (X - C 2) ^ 1 by ring,
      rootMultiplicity_mul_X_sub_C_pow ((monic_X_sub_C (1 : ℚ)).pow 2).ne_zero,
      rootMultiplicity_eq_zero (by norm_num [IsRoot] : ¬ ((X - C (1 : ℚ)) ^ 2).IsRoot 2),
      zero_add]
  have hm_root_cases : ∀ {μ : ℚ} {j : ℕ}, j < m.rootMultiplicity μ →
      (μ = 1 ∧ (j = 0 ∨ j = 1)) ∨ (μ = 2 ∧ j = 0) := by
    intro μ j hj
    have hroot : m.eval μ = 0 :=
      (rootMultiplicity_pos hm_monic.ne_zero).mp ((Nat.zero_le j).trans_lt hj)
    simp only [m, eval_mul, eval_pow, eval_sub, eval_X, eval_C, mul_eq_zero,
      sq_eq_zero_iff, sub_eq_zero] at hroot
    rcases hroot with rfl | rfl
    · rw [hm_r1] at hj; exact Or.inl ⟨rfl, by omega⟩
    · rw [hm_r2] at hj; exact Or.inr ⟨rfl, by omega⟩
  have hq₁_deg : q₁.degree < m.degree := by
    rw [degree_eq_natDegree (by simp [q₁] : q₁ ≠ 0), degree_eq_natDegree hm_monic.ne_zero, hm_deg,
      Nat.cast_lt]
    simp [q₁]
  have hq₁_match : ∀ μ j, j < m.rootMultiplicity μ → (derivative^[j] q₁).eval μ = d μ j := by
    intro μ j hj
    rcases hm_root_cases hj with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simp [q₁, d] <;> norm_num
  have hinterp : hermiteInterpolant m d = q₁ :=
    (eq_hermiteInterpolant_of_degree_lt hm_monic hm_splits hq₁_deg hq₁_match).symm
  have hq₂_ne : q₂ ≠ q₁ := fun h ↦ hm_monic.ne_zero (by linear_combination h)
  have hq₂_deg : q₂.natDegree ≤ m.natDegree := by
    refine (natDegree_add_le q₁ m).trans ?_
    rw [hm_deg]; simp [q₁]
  have hq₂_match : ∀ μ j, j < m.rootMultiplicity μ → (derivative^[j] q₂).eval μ = d μ j := by
    intro μ j hj
    have hm_zero : (derivative^[j] m).eval μ = 0 :=
      (isRoot_iterate_derivative_of_lt_rootMultiplicity hj).eq_zero
    rw [show q₂ = q₁ + m from rfl, iterate_map_add derivative j q₁ m, eval_add, hm_zero, add_zero]
    exact hq₁_match μ j hj
  have hq₂_anal : ∀ μ j, j < m.rootMultiplicity μ →
      iteratedDeriv j (fun x ↦ q₂.eval x) μ = d μ j := fun μ j hj ↦ by
    rw [congrFun (q₂.iteratedDeriv j) μ]
    exact hq₂_match μ j hj
  refine ⟨hm_monic, hm_splits, hm_deg, hm_r1, hm_r2, hinterp, hq₁_deg, fun q hdeg hq ↦ ?_,
    hq₂_ne, hq₂_deg, hq₂_match, hq₂_anal⟩
  rw [eq_hermiteInterpolant_of_degree_lt hm_monic hm_splits hdeg hq, hinterp]

end Witnesses

end PaperLib.Polynomial
