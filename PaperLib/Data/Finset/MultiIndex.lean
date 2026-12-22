module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Multi-Indices, Factorials, Monomials, and the Vector Binomial Formula

This module develops domain-agnostic multi-index combinatorics and smoothness results on finite
coordinate and Euclidean spaces:
- $d$-dimensional multi-indices (`MultiIndex`, $\mathbb{N}_0^d = \mathrm{Fin}\, d \to \mathbb{N}$),
  total degree `MultiIndex.degree` ($|\alpha|$), multi-index factorial `MultiIndex.factorial`
  ($\alpha!$), coordinate monomial evaluation `MultiIndex.monomial` ($x^\alpha$) over arbitrary
  commutative monoids, compatibility with `Finsupp.equivFunOnFinite`, and $C^n$-smoothness of
  coordinate and shifted monomials over any nontrivially normed field on both product coordinate
  spaces and Euclidean spaces.
- Multi-index binomial coefficients `MultiIndex.choose` ($\binom{\sigma}{\rho}$), coordinatewise
  order intervals `MultiIndex.iicFinset` of cardinality $\prod_i (\sigma_i + 1)$ and complement
  involution `MultiIndex.subIicFinsetEquiv`, factorial product and quotient identities, the vector
  binomial formula `MultiIndex.monomial_add` over arbitrary commutative semirings, and the total
  binomial sum identity `MultiIndex.sum_iicFinset_choose`.

## Main declarations

- `MultiIndex`, `MultiIndex.equivFinsupp`, `MultiIndex.degree`, `MultiIndex.factorial`,
  `MultiIndex.monomial`, `MultiIndex.degree_equivFunOnFinite`,
  `MultiIndex.factorial_equivFunOnFinite`, `MultiIndex.monomial_equivFunOnFinite`
- `MultiIndex.contDiff_monomial`, `MultiIndex.contDiff_shiftedMonomial`,
  `MultiIndex.contDiff_monomial_euclideanSpace`,
  `MultiIndex.contDiff_shiftedMonomial_euclideanSpace`
- `MultiIndex.choose`, `MultiIndex.iicFinset`, `MultiIndex.card_iicFinset`,
  `MultiIndex.subIicFinsetEquiv`, `MultiIndex.choose_mul_factorial_mul_factorial`,
  `MultiIndex.choose_eq_factorial_div`, `MultiIndex.cast_choose_eq_div`,
  `MultiIndex.monomial_add`, `MultiIndex.sum_iicFinset_choose`
-/

@[expose] public section

open Finset

/-- A $d$-dimensional multi-index $\alpha = (\alpha_0, \dots, \alpha_{d-1}) \in \mathbb{N}_0^d :=
(\mathrm{Fin}\, d \to \mathbb{N})$. -/
abbrev MultiIndex (d : ℕ) : Type :=
  Fin d → ℕ

namespace MultiIndex

section DegreeAndFactorial

variable {d : ℕ}

/-- The total degree $|\alpha| := \sum_{i=0}^{d-1} \alpha_i$ of a multi-index
$\alpha \in \mathbb{N}_0^d$. -/
def degree (α : MultiIndex d) : ℕ :=
  ∑ i : Fin d, α i

/-- Defining sum formula $|\alpha| = \sum_{i=0}^{d-1} \alpha_i$ for `MultiIndex.degree`. -/
theorem degree_def (α : MultiIndex d) : α.degree = ∑ i : Fin d, α i :=
  rfl

/-- The total degree of the zero multi-index $0 \in \mathbb{N}_0^d$ is $0$. -/
@[simp, grind =]
theorem degree_zero : degree (0 : MultiIndex d) = 0 := by
  simp [degree]

/-- Total degree on $\mathbb{N}_0^d$ is additive: $|\alpha + \beta| = |\alpha| + |\beta|$. -/
@[simp, grind =]
theorem degree_add (α β : MultiIndex d) :
    degree (α + β) = degree α + degree β := by
  simp [degree, sum_add_distrib]

/-- The total degree of the single-coordinate multi-index $k e_i$ is $k$. -/
@[simp, grind =]
theorem degree_single (i : Fin d) (k : ℕ) :
    degree (Pi.single i k : MultiIndex d) = k := by
  simp [degree]

/-- Every coordinate $\alpha_i$ of a multi-index $\alpha \in \mathbb{N}_0^d$ is bounded above by
its total degree $|\alpha|$. -/
theorem apply_le_degree (α : MultiIndex d) (i : Fin d) :
    α i ≤ α.degree :=
  single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)

/-- A multi-index $\alpha \in \mathbb{N}_0^d$ with total degree $|\alpha| = 0$ equals $0$. -/
theorem eq_zero_of_degree_eq_zero {α : MultiIndex d} (h : α.degree = 0) :
    α = 0 := by
  ext i
  exact Nat.eq_zero_of_le_zero ((apply_le_degree α i).trans h.le)

/-- The total degree $|\alpha|$ of a multi-index $\alpha \in \mathbb{N}_0^d$ vanishes if and only
if $\alpha = 0$. -/
@[simp, grind =]
theorem degree_eq_zero_iff {α : MultiIndex d} :
    α.degree = 0 ↔ α = 0 :=
  ⟨eq_zero_of_degree_eq_zero, fun h ↦ by subst h; exact degree_zero⟩

/-- Coordinatewise partial order characterization on $\mathbb{N}_0^d$:
$\rho \le \sigma \iff \forall i, \rho_i \le \sigma_i$. -/
theorem le_iff (ρ σ : MultiIndex d) :
    ρ ≤ σ ↔ ∀ i : Fin d, ρ i ≤ σ i :=
  Iff.rfl

/-- For $\rho \le \sigma$ in $\mathbb{N}_0^d$, the total degree of the difference satisfies
$|\sigma - \rho| = |\sigma| - |\rho|$. -/
theorem degree_sub {ρ σ : MultiIndex d} (h : ρ ≤ σ) :
    (σ - ρ).degree = σ.degree - ρ.degree := by
  have hadd : (σ - ρ) + ρ = σ := by
    ext i
    exact Nat.sub_add_cancel (h i)
  have hdeg := congrArg degree hadd
  rw [degree_add] at hdeg
  omega

/-- The multi-index factorial $\alpha! := \prod_{i=0}^{d-1} (\alpha_i!)$. -/
def factorial (α : MultiIndex d) : ℕ :=
  ∏ i : Fin d, (α i).factorial

/-- Defining product formula $\alpha! = \prod_{i=0}^{d-1} (\alpha_i!)$ for
`MultiIndex.factorial`. -/
theorem factorial_def (α : MultiIndex d) : α.factorial = ∏ i : Fin d, (α i).factorial :=
  rfl

/-- Isolating coordinate $\delta \in \mathrm{Fin}\, d$ in `MultiIndex.factorial` splits off
$(\alpha_\delta)!$. -/
theorem factorial_eq_mul_prod_erase (α : MultiIndex d) (δ : Fin d) :
    α.factorial = (α δ).factorial * ∏ i ∈ univ.erase δ, (α i).factorial :=
  (mul_prod_erase univ _ (mem_univ δ)).symm

/-- The multi-index factorial of the zero multi-index is $0! = 1$. -/
@[simp, grind =]
theorem factorial_zero : factorial (0 : MultiIndex d) = 1 := by
  simp [factorial]

/-- The multi-index factorial of $k e_i$ equals $k!$. -/
@[simp, grind =]
theorem factorial_single (i : Fin d) (k : ℕ) :
    factorial (Pi.single i k : MultiIndex d) = k.factorial := by
  rw [factorial, prod_eq_single i (fun _ _ hji ↦ by simp [hji]) (fun hi ↦ absurd (mem_univ i) hi)]
  simp

/-- Incrementing coordinate $\delta$ of $\alpha \in \mathbb{N}_0^d$ by $e_\delta$ multiplies
`MultiIndex.factorial` by $\alpha_\delta + 1$:
$(e_\delta + \alpha)! = (\alpha_\delta + 1)\alpha!$. -/
@[simp, grind =]
theorem factorial_single_one_add (δ : Fin d) (α : MultiIndex d) :
    factorial (Pi.single δ 1 + α) = (α δ + 1) * α.factorial := by
  rw [factorial_eq_mul_prod_erase _ δ, factorial_eq_mul_prod_erase α δ]
  simp only [Pi.add_apply, Pi.single_eq_same, add_comm 1 (α δ), Nat.factorial_succ, mul_assoc]
  congr 2
  exact prod_congr rfl fun j hj ↦ by simp [ne_of_mem_erase hj]

/-- Every multi-index factorial $\alpha!$ is strictly positive. -/
theorem factorial_pos (α : MultiIndex d) : 0 < factorial α :=
  prod_pos fun i _ ↦ Nat.factorial_pos (α i)

/-- Every multi-index factorial $\alpha!$ is nonzero. -/
theorem factorial_ne_zero (α : MultiIndex d) : factorial α ≠ 0 :=
  (factorial_pos α).ne'

/-- Cast to any strictly ordered semiring $R$, every multi-index factorial $\alpha!$ is strictly
positive. -/
theorem cast_factorial_pos {R : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
    (α : MultiIndex d) : (0 : R) < (factorial α : R) :=
  Nat.cast_pos.mpr (factorial_pos α)

/-- Cast to any additive monoid with one of characteristic zero, every multi-index factorial
$\alpha!$ is nonzero. -/
theorem cast_factorial_ne_zero {R : Type*} [AddMonoidWithOne R] [CharZero R]
    (α : MultiIndex d) : (factorial α : R) ≠ 0 :=
  Nat.cast_ne_zero.mpr (factorial_ne_zero α)

end DegreeAndFactorial

section MonomialAndFinsupp

variable {d : ℕ}

/-- The coordinate monomial $x^\alpha := \prod_{i=0}^{d-1} x_i^{\alpha_i} \in R$ for a coordinate
tuple $x : \mathrm{Fin}\, d \to R$ in a commutative monoid $R$ and $\alpha \in \mathbb{N}_0^d$. -/
def monomial {R : Type*} [CommMonoid R] (x : Fin d → R) (α : MultiIndex d) : R :=
  ∏ i : Fin d, (x i) ^ (α i)

/-- Defining product formula $x^\alpha = \prod_{i=0}^{d-1} x_i^{\alpha_i}$ for
`MultiIndex.monomial`. -/
theorem monomial_def {R : Type*} [CommMonoid R] (x : Fin d → R) (α : MultiIndex d) :
    monomial x α = ∏ i : Fin d, (x i) ^ (α i) :=
  rfl

/-- Isolating coordinate $\delta \in \mathrm{Fin}\, d$ in `MultiIndex.monomial` splits off
$x_\delta^{\alpha_\delta}$. -/
theorem monomial_eq_mul_prod_erase {R : Type*} [CommMonoid R] (x : Fin d → R)
    (α : MultiIndex d) (δ : Fin d) :
    monomial x α = (x δ) ^ (α δ) * ∏ i ∈ univ.erase δ, (x i) ^ (α i) :=
  (mul_prod_erase univ _ (mem_univ δ)).symm

/-- Canonical equivalence between $d$-dimensional multi-indices $\mathbb{N}_0^d$ and finitely
supported functions $\mathrm{Fin}\, d \to_0 \mathbb{N}$. -/
noncomputable def equivFinsupp : MultiIndex d ≃ (Fin d →₀ ℕ) :=
  Finsupp.equivFunOnFinite.symm

/-- Definitional characterization of `MultiIndex.equivFinsupp` as the inverse of
`Finsupp.equivFunOnFinite`. -/
theorem equivFinsupp_def :
    equivFinsupp (d := d) = Finsupp.equivFunOnFinite.symm :=
  rfl

/-- Forward coordinate evaluation $\Phi(\alpha)(i) = \alpha(i)$ of `MultiIndex.equivFinsupp`
$\Phi$. -/
@[simp, grind =]
theorem equivFinsupp_apply (α : MultiIndex d) (i : Fin d) :
    equivFinsupp α i = α i :=
  rfl

/-- Inverse coordinate evaluation $\Phi^{-1}(f)(i) = f(i)$ of `MultiIndex.equivFinsupp` $\Phi$. -/
@[simp, grind =]
theorem equivFinsupp_symm_apply (f : Fin d →₀ ℕ) (i : Fin d) :
    equivFinsupp.symm f i = f i :=
  rfl

/-- Under `Finsupp.equivFunOnFinite`, the total degree of a finitely supported multi-index equals
its `Finsupp.sum` of exponents. -/
@[simp, grind =]
theorem degree_equivFunOnFinite (f : Fin d →₀ ℕ) :
    degree (Finsupp.equivFunOnFinite f) = f.sum fun _ k ↦ k := by
  simp_rw [degree, Finsupp.equivFunOnFinite_apply,
    ← Finsupp.sum_fintype f (fun _ k ↦ k) (fun _ ↦ rfl)]

/-- Under `Finsupp.equivFunOnFinite`, the multi-index factorial of a finitely supported multi-index
equals its `Finsupp.prod` of coordinate factorials. -/
@[simp, grind =]
theorem factorial_equivFunOnFinite (f : Fin d →₀ ℕ) :
    factorial (Finsupp.equivFunOnFinite f) = f.prod fun _ k ↦ k.factorial := by
  simp_rw [factorial, Finsupp.equivFunOnFinite_apply,
    ← Finsupp.prod_fintype f (fun _ k ↦ k.factorial) (fun _ ↦ rfl)]

/-- Under `Finsupp.equivFunOnFinite`, the coordinate monomial of a finitely supported multi-index
over a commutative monoid $R$ equals its `Finsupp.prod` of coordinate powers. -/
@[simp, grind =]
theorem monomial_equivFunOnFinite {R : Type*} [CommMonoid R] (x : Fin d → R) (f : Fin d →₀ ℕ) :
    monomial x (Finsupp.equivFunOnFinite f) = f.prod fun i k ↦ (x i) ^ k := by
  simp_rw [monomial, Finsupp.equivFunOnFinite_apply,
    ← Finsupp.prod_fintype f (fun i k ↦ (x i) ^ k) (fun i ↦ pow_zero (x i))]

/-- For every coordinate tuple $x : \mathrm{Fin}\, d \to R$ in a commutative monoid $R$, the
degree-$0$ coordinate monomial is $x^0 = 1$. -/
@[simp, grind =]
theorem monomial_zero_right {R : Type*} [CommMonoid R] (x : Fin d → R) :
    monomial x 0 = 1 := by
  simp [monomial]

/-- Evaluating the coordinate monomial $0^\alpha$ at the zero tuple $0 : \mathrm{Fin}\, d \to R$ in
a commutative monoid with zero $R$ gives $1$ when $\alpha = 0$ and $0$ when $\alpha \neq 0$. -/
@[simp, grind =]
theorem monomial_zero_left {R : Type*} [CommMonoidWithZero R] (α : MultiIndex d) :
    monomial (0 : Fin d → R) α = if α = 0 then 1 else 0 := by
  by_cases hα : α = 0
  · subst hα
    simp
  · simp only [hα, ↓reduceIte, monomial, Pi.zero_apply]
    have hex : ∃ i : Fin d, α i ≠ 0 := by
      by_contra! h
      exact hα (funext h)
    rcases hex with ⟨i, hi⟩
    exact prod_eq_zero (mem_univ i) (zero_pow hi)

/-- Evaluating any coordinate monomial $1^\alpha$ at the all-ones tuple $1 : \mathrm{Fin}\, d \to R$
in a commutative monoid $R$ gives $1$. -/
@[simp, grind =]
theorem monomial_one_left {R : Type*} [CommMonoid R] (α : MultiIndex d) :
    monomial (1 : Fin d → R) α = 1 := by
  simp [monomial]

/-- Coordinate monomials over a commutative monoid $R$ convert multi-index addition into
multiplication: $x^{\alpha + \beta} = x^\alpha x^\beta$. -/
@[simp, grind =]
theorem monomial_add_right {R : Type*} [CommMonoid R] (x : Fin d → R) (α β : MultiIndex d) :
    monomial x (α + β) = monomial x α * monomial x β := by
  simp only [monomial, Pi.add_apply, pow_add, prod_mul_distrib]

/-- Coordinate monomials over a commutative monoid $R$ are multiplicative in the base tuple:
$(x y)^\alpha = x^\alpha y^\alpha$. -/
@[simp, grind =]
theorem monomial_mul_left {R : Type*} [CommMonoid R] (x y : Fin d → R) (α : MultiIndex d) :
    monomial (x * y) α = monomial x α * monomial y α := by
  simp only [monomial, Pi.mul_apply, mul_pow, prod_mul_distrib]

/-- Evaluating a single-coordinate multi-index monomial $x^{k e_i}$ over a commutative monoid $R$
gives the $i$-th coordinate power $x_i^k$. -/
@[simp, grind =]
theorem monomial_single {R : Type*} [CommMonoid R] (x : Fin d → R) (i : Fin d) (k : ℕ) :
    monomial x (Pi.single i k) = (x i) ^ k := by
  rw [monomial, prod_eq_single i (fun _ _ hji ↦ by simp [hji]) (fun hi ↦ absurd (mem_univ i) hi)]
  simp

/-- Homogeneity of coordinate monomials over a commutative monoid $R$ under scalar multiplication:
$(c \cdot x)^\alpha = c^{|\alpha|} x^\alpha$. -/
@[simp, grind =]
theorem monomial_smul {R : Type*} [CommMonoid R] (c : R) (x : Fin d → R) (α : MultiIndex d) :
    monomial (c • x) α = c ^ degree α * monomial x α := by
  simp only [monomial, degree, Pi.smul_apply, smul_eq_mul, mul_pow, prod_mul_distrib,
    prod_pow_eq_pow_sum]

/-- Concrete evaluation of total degree on $\mathbb{N}_0^2$: $|(2, 3)| = 5$. -/
theorem degree_two_three : degree (![2, 3] : MultiIndex 2) = 5 := by
  rw [degree_def, Fin.sum_univ_two]
  rfl

/-- Concrete evaluation of the multi-index factorial on $\mathbb{N}_0^2$:
$(2, 3)! = 2! \, 3! = 12$. -/
theorem factorial_two_three : factorial (![2, 3] : MultiIndex 2) = 12 := by
  rw [factorial_def, Fin.prod_univ_two]
  rfl

/-- Concrete witness on $\mathbb{N}_0^2$ exhibiting a multi-index of total degree $5$ and factorial
$12$. -/
theorem exists_degree_and_factorial_two :
    ∃ α : MultiIndex 2, α.degree = 5 ∧ α.factorial = 12 :=
  ⟨![2, 3], degree_two_three, factorial_two_three⟩

end MonomialAndFinsupp

section Smoothness

variable {d : ℕ} {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : WithTop ℕ∞}

/-- $C^n$-smoothness of the coordinate monomial map $x \mapsto x^\alpha$ on the product coordinate
space $\mathbb{K}^d = (\mathrm{Fin}\, d \to \mathbb{K})$ over any nontrivially normed field
$\mathbb{K}$. -/
theorem contDiff_monomial (α : MultiIndex d) :
    ContDiff 𝕜 n (fun x : Fin d → 𝕜 ↦ monomial x α) := by
  simp only [monomial_def]
  exact contDiff_prod fun i _ ↦ (contDiff_apply 𝕜 (fun _ : Fin d ↦ 𝕜) i).pow (α i)

/-- $C^n$-smoothness of the shifted monomial map $w \mapsto (w - x)^\alpha$ on the product
coordinate space $\mathbb{K}^d = (\mathrm{Fin}\, d \to \mathbb{K})$ over any nontrivially normed
field $\mathbb{K}$. -/
theorem contDiff_shiftedMonomial (x : Fin d → 𝕜) (α : MultiIndex d) :
    ContDiff 𝕜 n (fun w : Fin d → 𝕜 ↦ monomial (w - x) α) :=
  (contDiff_monomial α).comp (contDiff_id.sub contDiff_const)

/-- $C^n$-smoothness of the coordinate monomial map $x \mapsto x^\alpha$ on the Euclidean space
`EuclideanSpace 𝕜 (Fin d)` over any nontrivially normed field $\mathbb{K}$. -/
theorem contDiff_monomial_euclideanSpace (α : MultiIndex d) :
    ContDiff 𝕜 n (fun x : EuclideanSpace 𝕜 (Fin d) ↦ monomial x.ofLp α) :=
  (contDiff_monomial α).comp (PiLp.continuousLinearEquiv 2 𝕜 (fun _ : Fin d ↦ 𝕜)).contDiff

/-- $C^n$-smoothness of the shifted monomial map $w \mapsto (w - x)^\alpha$ on the Euclidean space
`EuclideanSpace 𝕜 (Fin d)` over any nontrivially normed field $\mathbb{K}$. -/
theorem contDiff_shiftedMonomial_euclideanSpace (x : EuclideanSpace 𝕜 (Fin d))
    (α : MultiIndex d) :
    ContDiff 𝕜 n (fun w : EuclideanSpace 𝕜 (Fin d) ↦ monomial (w - x).ofLp α) :=
  (contDiff_monomial_euclideanSpace α).comp (contDiff_id.sub contDiff_const)

end Smoothness

section ChooseAndVectorBinomial

variable {d : ℕ}

/-- The multi-index binomial coefficient
$\binom{\sigma}{\rho} := \prod_{i=0}^{d-1} \binom{\sigma_i}{\rho_i}$. -/
def choose (σ ρ : MultiIndex d) : ℕ :=
  ∏ i : Fin d, (σ i).choose (ρ i)

/-- Defining product formula $\binom{\sigma}{\rho} = \prod_{i=0}^{d-1} \binom{\sigma_i}{\rho_i}$
for `MultiIndex.choose`. -/
theorem choose_def (σ ρ : MultiIndex d) :
    σ.choose ρ = ∏ i : Fin d, (σ i).choose (ρ i) :=
  rfl

/-- Isolating coordinate $\delta \in \mathrm{Fin}\, d$ in `MultiIndex.choose` splits off
$\binom{\sigma_\delta}{\rho_\delta}$. -/
theorem choose_eq_mul_prod_erase (σ ρ : MultiIndex d) (δ : Fin d) :
    σ.choose ρ = (σ δ).choose (ρ δ) * ∏ i ∈ univ.erase δ, (σ i).choose (ρ i) :=
  (mul_prod_erase univ _ (mem_univ δ)).symm

/-- For any multi-index $\sigma \in \mathbb{N}_0^d$, the multi-index binomial coefficient at $0$ is
$\binom{\sigma}{0} = 1$. -/
@[simp, grind =]
theorem choose_zero_right (σ : MultiIndex d) :
    choose σ 0 = 1 := by
  simp [choose]

/-- Evaluating the multi-index binomial coefficient $\binom{0}{\rho}$ gives $1$ when $\rho = 0$
and $0$ when $\rho \neq 0$. -/
@[simp, grind =]
theorem choose_zero_left (ρ : MultiIndex d) :
    choose 0 ρ = if ρ = 0 then 1 else 0 := by
  by_cases hρ : ρ = 0
  · subst hρ; simp
  · simp only [hρ, ↓reduceIte, choose, Pi.zero_apply]
    have ⟨i, hi⟩ : ∃ i : Fin d, ρ i ≠ 0 := by
      by_contra! h
      exact hρ (funext h)
    exact prod_eq_zero (mem_univ i) (Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi))

/-- For any multi-index $\sigma \in \mathbb{N}_0^d$, the self binomial coefficient is
$\binom{\sigma}{\sigma} = 1$. -/
@[simp, grind =]
theorem choose_self (σ : MultiIndex d) :
    choose σ σ = 1 := by
  simp [choose]

/-- If $\rho \not\le \sigma$ in the coordinatewise order on $\mathbb{N}_0^d$, then the multi-index
binomial coefficient $\binom{\sigma}{\rho}$ vanishes. -/
theorem choose_eq_zero_of_not_le {σ ρ : MultiIndex d} (h : ¬ ρ ≤ σ) :
    σ.choose ρ = 0 := by
  rw [le_iff] at h
  push Not at h
  rcases h with ⟨i, hi⟩
  exact prod_eq_zero (mem_univ i) (Nat.choose_eq_zero_of_lt hi)

/-- Positivity of the multi-index binomial coefficient $\binom{\sigma}{\rho} > 0$ when
$\rho \le \sigma$. -/
theorem choose_pos {σ ρ : MultiIndex d} (h : ρ ≤ σ) :
    0 < σ.choose ρ :=
  prod_pos fun i _ ↦ Nat.choose_pos (h i)

/-- Nonvanishing of the multi-index binomial coefficient $\binom{\sigma}{\rho} \neq 0$ when
$\rho \le \sigma$. -/
theorem choose_ne_zero {σ ρ : MultiIndex d} (h : ρ ≤ σ) :
    σ.choose ρ ≠ 0 :=
  (choose_pos h).ne'

/-- A multi-index binomial coefficient $\binom{\sigma}{\rho}$ vanishes if and only if
$\rho \not\le \sigma$. -/
@[simp, grind =]
theorem choose_eq_zero_iff {σ ρ : MultiIndex d} :
    σ.choose ρ = 0 ↔ ¬ ρ ≤ σ :=
  ⟨fun h hle ↦ choose_ne_zero hle h, choose_eq_zero_of_not_le⟩

/-- A multi-index binomial coefficient $\binom{\sigma}{\rho}$ is strictly positive if and only if
$\rho \le \sigma$. -/
@[simp, grind =]
theorem choose_pos_iff {σ ρ : MultiIndex d} :
    0 < σ.choose ρ ↔ ρ ≤ σ :=
  ⟨fun h ↦ Classical.byContradiction fun hn ↦ h.ne' (choose_eq_zero_of_not_le hn), choose_pos⟩

/-- Factorial product identity $\binom{\sigma}{\rho} \, \rho! \, (\sigma - \rho)! = \sigma!$ for
$\rho \le \sigma$. -/
theorem choose_mul_factorial_mul_factorial {σ ρ : MultiIndex d} (h : ρ ≤ σ) :
    σ.choose ρ * ρ.factorial * (σ - ρ).factorial = σ.factorial := by
  simp only [choose, factorial, Pi.sub_apply, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ ↦ ?_
  exact Nat.choose_mul_factorial_mul_factorial (h i)

/-- Explicit factorial quotient formula $\binom{\sigma}{\rho} =
\frac{\sigma!}{\rho! (\sigma - \rho)!}$ in $\mathbb{N}$ for $\rho \le \sigma$. -/
theorem choose_eq_factorial_div {σ ρ : MultiIndex d} (h : ρ ≤ σ) :
    σ.choose ρ = σ.factorial / (ρ.factorial * (σ - ρ).factorial) := by
  have hmul := choose_mul_factorial_mul_factorial h
  have hpos : 0 < ρ.factorial * (σ - ρ).factorial :=
    Nat.mul_pos (factorial_pos ρ) (factorial_pos (σ - ρ))
  rw [← hmul, mul_assoc, Nat.mul_div_cancel _ hpos]

/-- Exact factorial quotient formula $\binom{\sigma}{\rho} =
\frac{\sigma!}{\rho! (\sigma - \rho)!}$ in any characteristic-zero division semiring $\mathbb{K}$
for $\rho \le \sigma$. -/
theorem cast_choose_eq_div {𝕜 : Type*} [DivisionSemiring 𝕜] [CharZero 𝕜]
    {σ ρ : MultiIndex d} (h : ρ ≤ σ) :
    (σ.choose ρ : 𝕜) =
      (σ.factorial : 𝕜) / ((ρ.factorial : 𝕜) * ((σ - ρ).factorial : 𝕜)) := by
  have hmul : (σ.choose ρ : 𝕜) * ((ρ.factorial : 𝕜) * ((σ - ρ).factorial : 𝕜)) =
      (σ.factorial : 𝕜) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, ← mul_assoc, choose_mul_factorial_mul_factorial h]
  have hne : (ρ.factorial : 𝕜) * ((σ - ρ).factorial : 𝕜) ≠ 0 :=
    mul_ne_zero (cast_factorial_ne_zero ρ) (cast_factorial_ne_zero (σ - ρ))
  exact eq_div_of_mul_eq hne hmul

/-- The finite set $R_\sigma := \{\rho \in \mathbb{N}_0^d \mid \rho \le \sigma\}$ of multi-indices
bounded coordinatewise by $\sigma$. -/
def iicFinset (σ : MultiIndex d) : Finset (MultiIndex d) :=
  Fintype.piFinset fun i ↦ range (σ i + 1)

/-- Defining product-finset formula for `MultiIndex.iicFinset`. -/
theorem iicFinset_def (σ : MultiIndex d) :
    iicFinset σ = Fintype.piFinset fun i ↦ range (σ i + 1) :=
  rfl

/-- A multi-index $\rho \in \mathbb{N}_0^d$ belongs to the order interval $R_\sigma$ if and only if
$\rho \le \sigma$. -/
@[simp, grind =]
theorem mem_iicFinset_iff {σ ρ : MultiIndex d} :
    ρ ∈ iicFinset σ ↔ ρ ≤ σ := by
  simp [iicFinset, Fintype.mem_piFinset, le_iff]

/-- The cardinality of the coordinatewise order interval $R_\sigma$ equals
$\prod_{i=0}^{d-1} (\sigma_i + 1)$. -/
@[simp, grind =]
theorem card_iicFinset (σ : MultiIndex d) :
    (iicFinset σ).card = ∏ i : Fin d, (σ i + 1) := by
  simp [iicFinset]

/-- The order interval $R_0$ below $0 \in \mathbb{N}_0^d$ is the singleton $\{0\}$. -/
@[simp, grind =]
theorem iicFinset_zero : iicFinset (0 : MultiIndex d) = {0} := by
  ext ρ
  simp [funext_iff]

/-- The zero multi-index $0 \in \mathbb{N}_0^d$ belongs to the order interval $R_\sigma$ for every
$\sigma \in \mathbb{N}_0^d$. -/
theorem zero_mem_iicFinset (σ : MultiIndex d) :
    0 ∈ iicFinset σ := by
  simp

/-- Every multi-index $\sigma \in \mathbb{N}_0^d$ belongs to its own order interval $R_\sigma$. -/
theorem self_mem_iicFinset (σ : MultiIndex d) :
    σ ∈ iicFinset σ := by
  simp

/-- For $\rho \le \sigma$ in $\mathbb{N}_0^d$, coordinatewise subtraction cancels addition on the
right: $(\sigma - \rho) + \rho = \sigma$. -/
theorem sub_add_cancel {σ ρ : MultiIndex d} (h : ρ ≤ σ) :
    σ - ρ + ρ = σ := by
  ext i
  exact Nat.sub_add_cancel (h i)

/-- For $\rho \le \sigma$ in $\mathbb{N}_0^d$, coordinatewise subtraction from $\sigma$ is
involutive: $\sigma - (\sigma - \rho) = \rho$. -/
theorem sub_sub_self {σ ρ : MultiIndex d} (h : ρ ≤ σ) :
    σ - (σ - ρ) = ρ := by
  ext i
  exact Nat.sub_sub_self (h i)

/-- The coordinatewise complement involution $\rho \mapsto \sigma - \rho$ on the order interval
$R_\sigma = \{\rho \in \mathbb{N}_0^d \mid \rho \le \sigma\}$. -/
def subIicFinsetEquiv (σ : MultiIndex d) :
    {ρ : MultiIndex d // ρ ∈ iicFinset σ} ≃ {ρ : MultiIndex d // ρ ∈ iicFinset σ} where
  toFun ρ := ⟨σ - ρ.val, mem_iicFinset_iff.mpr fun i ↦ Nat.sub_le (σ i) (ρ.val i)⟩
  invFun ρ := ⟨σ - ρ.val, mem_iicFinset_iff.mpr fun i ↦ Nat.sub_le (σ i) (ρ.val i)⟩
  left_inv ρ := Subtype.ext (sub_sub_self (mem_iicFinset_iff.mp ρ.property))
  right_inv ρ := Subtype.ext (sub_sub_self (mem_iicFinset_iff.mp ρ.property))

/-- Forward evaluation of `MultiIndex.subIicFinsetEquiv` maps $\rho \in R_\sigma$ to
$\sigma - \rho$. -/
@[simp, grind =]
theorem subIicFinsetEquiv_apply (σ : MultiIndex d)
    (ρ : {ρ : MultiIndex d // ρ ∈ iicFinset σ}) :
    (subIicFinsetEquiv σ ρ : MultiIndex d) = σ - ρ.val :=
  rfl

/-- Inverse evaluation of `MultiIndex.subIicFinsetEquiv` maps $\rho \in R_\sigma$ to
$\sigma - \rho$. -/
@[simp, grind =]
theorem subIicFinsetEquiv_symm_apply (σ : MultiIndex d)
    (ρ : {ρ : MultiIndex d // ρ ∈ iicFinset σ}) :
    ((subIicFinsetEquiv σ).symm ρ : MultiIndex d) = σ - ρ.val :=
  rfl

/-- `MultiIndex.subIicFinsetEquiv` is a self-inverse equivalence on $R_\sigma$. -/
theorem subIicFinsetEquiv_symm (σ : MultiIndex d) :
    (subIicFinsetEquiv σ).symm = subIicFinsetEquiv σ :=
  rfl

/-- Concrete evaluation of a nonvanishing multi-index binomial coefficient on $\mathbb{N}_0^2$:
$\binom{(2, 3)}{(1, 2)} = \binom{2}{1}\binom{3}{2} = 6$. -/
theorem choose_two_three_one_two :
    choose (![2, 3] : MultiIndex 2) ![1, 2] = 6 := by
  rw [choose_def, Fin.prod_univ_two]
  rfl

/-- Concrete evaluation of a vanishing multi-index binomial coefficient on $\mathbb{N}_0^2$ when
coordinatewise dominance fails: $\binom{(2, 3)}{(3, 0)} = \binom{2}{3}\binom{3}{0} = 0$. -/
theorem choose_two_three_three_zero :
    choose (![2, 3] : MultiIndex 2) ![3, 0] = 0 := by
  rw [choose_def, Fin.prod_univ_two]
  rfl

/-- Separation witness on $\mathbb{N}_0^2$ exhibiting multi-indices $\sigma, \rho, \tau$ with
$\binom{\sigma}{\rho} = 6$ and $\binom{\sigma}{\tau} = 0$. -/
theorem exists_choose_pos_and_choose_eq_zero_two :
    ∃ σ ρ τ : MultiIndex 2, σ.choose ρ = 6 ∧ σ.choose τ = 0 :=
  ⟨![2, 3], ![1, 2], ![3, 0], choose_two_three_one_two, choose_two_three_three_zero⟩

/-- **Vector Binomial Formula**: over any commutative semiring $R$, for all coordinate tuples
$x, y : \mathrm{Fin}\, d \to R$ and $\sigma \in \mathbb{N}_0^d$,
$(x + y)^\sigma = \sum_{\rho \in R_\sigma} \binom{\sigma}{\rho} x^\rho y^{\sigma - \rho}$. -/
theorem monomial_add {R : Type*} [CommSemiring R] (x y : Fin d → R) (σ : MultiIndex d) :
    monomial (x + y) σ =
      ∑ ρ ∈ iicFinset σ, (σ.choose ρ : R) * monomial x ρ * monomial y (σ - ρ) := by
  simp only [monomial_def, iicFinset_def, choose_def, Pi.add_apply, add_pow]
  rw [prod_univ_sum]
  refine sum_congr rfl fun ρ _ ↦ ?_
  simp only [prod_mul_distrib, Nat.cast_prod, Pi.sub_apply]
  rw [mul_comm, ← mul_assoc]

/-- Summing the multi-index binomial coefficients $\binom{\sigma}{\rho}$ over the coordinatewise
order interval $R_\sigma$ yields $2^{|\sigma|}$. -/
theorem sum_iicFinset_choose (σ : MultiIndex d) :
    ∑ ρ ∈ iicFinset σ, σ.choose ρ = 2 ^ σ.degree := by
  have h := monomial_add (1 : Fin d → ℕ) 1 σ
  rw [← two_smul ℕ (1 : Fin d → ℕ), monomial_smul, monomial_one_left, mul_one] at h
  simpa using h.symm

end ChooseAndVectorBinomial

end MultiIndex
