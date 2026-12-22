/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.DarbouxPolynomial.Defs

import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Algebraic Closure, Rational Cofactor Finiteness, and Linearity for Discrete Darboux Polynomials

This module develops the algebraic and linear-algebraic structure of discrete Darboux functions
and polynomials on coordinate spaces `ι → ℝ`. It establishes closure and monotonicity under
restriction, constants, scalar multiplication, shared-cofactor addition, products, integer and
natural-number powers, finite products, and quotients; proves rationality, nonvanishing, and
degree-bounded finiteness (together with sharpness of the positive-degree hypothesis) for rational
cofactor ansatzes; and shows that degree-bounded discrete Darboux search reduces to a
denominator-cleared finite-dimensional real linear kernel problem. All results are proved
unconditionally under standard Lean axioms.

## Main results

- `ODE.isDiscreteDarbouxOn_iff_fun`, `ODE.IsDiscreteDarbouxFunOn.mono`,
  `ODE.IsDiscreteDarbouxOn.mono`, `ODE.isDiscreteDarbouxFunOn_const`, `ODE.isDiscreteDarbouxOn_C`,
  `ODE.IsDiscreteDarbouxFunOn.smul`, `ODE.IsDiscreteDarbouxOn.smul`,
  `ODE.IsDiscreteDarbouxFunOn.add`, `ODE.IsDiscreteDarbouxOn.add`:
  evaluation bridge, domain monotonicity, constants, and linearity at a fixed cofactor.
- `ODE.IsDiscreteDarbouxFunOn.mul`, `ODE.IsDiscreteDarbouxFunOn.pow`,
  `ODE.IsDiscreteDarbouxFunOn.finset_prod`, `ODE.IsDiscreteDarbouxOn.mul`,
  `ODE.IsDiscreteDarbouxOn.pow`, `ODE.IsDiscreteDarbouxOn.finset_prod`,
  `ODE.IsDiscreteDarbouxFunOn.zpow`, `ODE.IsDiscreteDarbouxFunOn.div`,
  `ODE.IsDiscreteDarbouxFunOn.div_eq`, `ODE.IsDiscreteDarbouxOn.div_eval`,
  `ODE.IsDiscreteDarbouxOn.div_eval_eq`, `ODE.IsDiscreteDarbouxOn.ansatzCofactor`:
  multiplicative, power, quotient, and rational cofactor ansatz closure properties.
- `ODE.isRationalFunOn_ansatzCofactor`, `ODE.ansatzCofactor_ne_zero`,
  `ODE.le_of_mem_ansatzExponents`, `ODE.finite_ansatzExponents`,
  `ODE.finite_image_ansatzCofactor`, `ODE.finite_ansatzExponents_sum_le`,
  `ODE.infinite_ansatzExponents_of_totalDegree_eq_zero`:
  rationality, nonvanishing, finiteness of degree-bounded cofactor exponent search sets and images,
  and sharpness when a factor has total degree zero.
- `ODE.mem_discreteDarbouxSubmodule_iff_mul_eq`, `ODE.discreteDarbouxSubmodule_anti`,
  `ODE.finite_restrictTotalDegree`, `ODE.instFiniteDiscreteDarbouxSubmodule`:
  denominator-cleared characterization, domain antitonicity, and finite-dimensionality of
  degree-bounded discrete Darboux submodules.

## References

- E. Celledoni, C. Evripidou, D. I. McLaren, B. Owren, G. R. W. Quispel, B. K. Tapley, and
  P. H. van der Kamp, *Using discrete Darboux polynomials to detect and determine preserved
  measures and integrals of rational maps*, J. Phys. A: Math. Theor. **52** (2019), 31LT01.
- J. Hietarinta, N. Joshi, and F. W. Nijhoff, *Discrete Systems and Integrability*,
  Cambridge University Press, 2016.
- C. Christopher, J. Llibre, C. Pantazi, and X. Zhang, *Darboux integrability and invariant
  algebraic curves for planar polynomial systems*, J. Phys. A: Math. Gen. **35** (2002), no. 10,
  2457–2476, `doi:10.1088/0305-4470/35/10/310`.
- J. Chavarriga, H. Giacomini, J. Giné, and J. Llibre, *Darboux integrability and the inverse
  integrating factor*, J. Differential Equations **194** (2003), no. 1, 116–139,
  `doi:10.1016/s0022-0396(03)00190-6`.
- J. Llibre and X. Zhang, *Darboux theory of integrability in $\mathbb{C}^n$ taking into account
  the multiplicity*, J. Differential Equations **246** (2008), no. 2, 541–551,
  `doi:10.1016/j.jde.2008.07.020`.
- M. Han and P. Yu, *Normal Forms, Melnikov Functions and Bifurcations of Limit Cycles*,
  Springer, 2012, `doi:10.1007/978-1-4471-2918-9`, ISBN `978-1-4471-2917-2`.
- V. I. Arnold, *Geometrical Methods in the Theory of Ordinary Differential Equations*,
  Springer, 1988, `doi:10.1007/978-1-4612-1037-5`, ISBN `978-1-4612-6994-6`.
* G. R. W. Quispel, D. I. McLaren, C. Evripidou, *Deducing properties of ODEs from their
  discretization*, arXiv:2104.05951 (2021) (source licensed under CC BY 4.0).

## Tags

discrete Darboux polynomial, cofactor ansatz, rational cofactor, finite-dimensional kernel
-/

public section

namespace ODE

open scoped BigOperators

/-! ## 1. Closure and Monotonicity of Discrete Darboux Functions and Polynomials -/

/-- A multivariate polynomial `P : MvPolynomial ι ℝ` is discrete Darboux along `ϕ` on `U` with
cofactor `C` if and only if its evaluation function `fun x ↦ MvPolynomial.eval x P` is a discrete
Darboux function along `ϕ` on `U` with cofactor `C`. -/
theorem isDiscreteDarbouxOn_iff_fun {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {P : MvPolynomial ι ℝ} {C : (ι → ℝ) → ℝ} :
    IsDiscreteDarbouxOn ϕ U P C ↔
      IsDiscreteDarbouxFunOn ϕ U (fun x ↦ MvPolynomial.eval x P) C := by
  rw [isDiscreteDarbouxOn_iff, isDiscreteDarbouxFunOn_iff]

/-- Restriction of a discrete Darboux function along `ϕ` from `U` to a subset `V ⊆ U`. -/
theorem IsDiscreteDarbouxFunOn.mono {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)} {U V : Set (ι → ℝ)}
    {p C : (ι → ℝ) → ℝ} (hp : IsDiscreteDarbouxFunOn ϕ U p C) (hVU : V ⊆ U) :
    IsDiscreteDarbouxFunOn ϕ V p C := by
  rw [isDiscreteDarbouxFunOn_iff] at hp ⊢
  exact fun x hx ↦ hp x (hVU hx)

/-- Restriction of a discrete Darboux polynomial along `ϕ` from `U` to a subset `V ⊆ U`. -/
theorem IsDiscreteDarbouxOn.mono {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)} {U V : Set (ι → ℝ)}
    {P : MvPolynomial ι ℝ} {C : (ι → ℝ) → ℝ}
    (hP : IsDiscreteDarbouxOn ϕ U P C) (hVU : V ⊆ U) :
    IsDiscreteDarbouxOn ϕ V P C := by
  rw [isDiscreteDarbouxOn_iff] at hP ⊢
  exact fun x hx ↦ hP x (hVU hx)

/-- Every constant function `fun _ ↦ c` is discrete Darboux along `ϕ` on `U` with unit cofactor
`fun _ ↦ 1`. -/
theorem isDiscreteDarbouxFunOn_const {ι : Type*} (ϕ : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ))
    (c : ℝ) :
    IsDiscreteDarbouxFunOn ϕ U (fun _ ↦ c) (fun _ ↦ 1) := by
  rw [isDiscreteDarbouxFunOn_iff]
  intro x _
  ring

/-- Every constant polynomial `MvPolynomial.C c` is discrete Darboux along `ϕ` on `U` with unit
cofactor `fun _ ↦ 1`. -/
theorem isDiscreteDarbouxOn_C {ι : Type*} (ϕ : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ)) (c : ℝ) :
    IsDiscreteDarbouxOn ϕ U (MvPolynomial.C c) (fun _ ↦ 1) := by
  rw [isDiscreteDarbouxOn_iff]
  intro x _
  simp only [MvPolynomial.eval_C, one_mul]

/-- Scalar multiple of a discrete Darboux function is discrete Darboux with the same cofactor. -/
theorem IsDiscreteDarbouxFunOn.smul {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {p C : (ι → ℝ) → ℝ} (hp : IsDiscreteDarbouxFunOn ϕ U p C) (a : ℝ) :
    IsDiscreteDarbouxFunOn ϕ U (fun x ↦ a * p x) C := by
  rw [isDiscreteDarbouxFunOn_iff] at hp ⊢
  intro x hx
  rw [hp x hx]
  ring

/-- Scalar multiple of a discrete Darboux polynomial is discrete Darboux with the same cofactor. -/
theorem IsDiscreteDarbouxOn.smul {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {P : MvPolynomial ι ℝ} {C : (ι → ℝ) → ℝ} (hP : IsDiscreteDarbouxOn ϕ U P C) (a : ℝ) :
    IsDiscreteDarbouxOn ϕ U (a • P) C := by
  rw [isDiscreteDarbouxOn_iff] at hP ⊢
  intro x hx
  simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C]
  rw [hP x hx]
  ring

/-- Sum of two discrete Darboux functions with a common cofactor `C` is discrete Darboux with
cofactor `C`. -/
theorem IsDiscreteDarbouxFunOn.add {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {p₁ p₂ C : (ι → ℝ) → ℝ}
    (hp₁ : IsDiscreteDarbouxFunOn ϕ U p₁ C) (hp₂ : IsDiscreteDarbouxFunOn ϕ U p₂ C) :
    IsDiscreteDarbouxFunOn ϕ U (fun x ↦ p₁ x + p₂ x) C := by
  rw [isDiscreteDarbouxFunOn_iff] at hp₁ hp₂ ⊢
  intro x hx
  rw [hp₁ x hx, hp₂ x hx]
  ring

/-- Sum of two discrete Darboux polynomials with a common cofactor `C` is discrete Darboux with
cofactor `C`. -/
theorem IsDiscreteDarbouxOn.add {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {P₁ P₂ : MvPolynomial ι ℝ} {C : (ι → ℝ) → ℝ}
    (hP₁ : IsDiscreteDarbouxOn ϕ U P₁ C) (hP₂ : IsDiscreteDarbouxOn ϕ U P₂ C) :
    IsDiscreteDarbouxOn ϕ U (P₁ + P₂) C := by
  rw [isDiscreteDarbouxOn_iff] at hP₁ hP₂ ⊢
  intro x hx
  simp only [MvPolynomial.eval_add]
  rw [hP₁ x hx, hP₂ x hx]
  ring

/-- Pointwise product of two discrete Darboux functions is discrete Darboux with the product
cofactor. -/
theorem IsDiscreteDarbouxFunOn.mul {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {p₁ p₂ C₁ C₂ : (ι → ℝ) → ℝ}
    (hp₁ : IsDiscreteDarbouxFunOn ϕ U p₁ C₁) (hp₂ : IsDiscreteDarbouxFunOn ϕ U p₂ C₂) :
    IsDiscreteDarbouxFunOn ϕ U (fun x ↦ p₁ x * p₂ x) (fun x ↦ C₁ x * C₂ x) := by
  rw [isDiscreteDarbouxFunOn_iff] at hp₁ hp₂ ⊢
  intro x hx
  rw [hp₁ x hx, hp₂ x hx]
  ring

/-- Natural-number power of a discrete Darboux function is discrete Darboux with the power
cofactor. -/
theorem IsDiscreteDarbouxFunOn.pow {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {p C : (ι → ℝ) → ℝ} (hp : IsDiscreteDarbouxFunOn ϕ U p C) (n : ℕ) :
    IsDiscreteDarbouxFunOn ϕ U (fun x ↦ p x ^ n) (fun x ↦ C x ^ n) := by
  rw [isDiscreteDarbouxFunOn_iff] at hp ⊢
  intro x hx
  rw [hp x hx, mul_pow]

/-- Finite product of discrete Darboux functions is discrete Darboux with the product of their
cofactors. -/
theorem IsDiscreteDarbouxFunOn.finset_prod {ι κ : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)}
    {U : Set (ι → ℝ)} (s : Finset κ) {p C : κ → (ι → ℝ) → ℝ}
    (hp : ∀ i ∈ s, IsDiscreteDarbouxFunOn ϕ U (p i) (C i)) :
    IsDiscreteDarbouxFunOn ϕ U (fun x ↦ ∏ i ∈ s, p i x) (fun x ↦ ∏ i ∈ s, C i x) := by
  simp_rw [isDiscreteDarbouxFunOn_iff] at hp ⊢
  intro x hx
  calc
    ∏ i ∈ s, p i (ϕ x) = ∏ i ∈ s, (C i x * p i x) :=
      Finset.prod_congr rfl fun i hi ↦ hp i hi x hx
    _ = (∏ i ∈ s, C i x) * ∏ i ∈ s, p i x := Finset.prod_mul_distrib

/-- Product of two discrete Darboux polynomials is discrete Darboux with the product cofactor. -/
theorem IsDiscreteDarbouxOn.mul {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {P₁ P₂ : MvPolynomial ι ℝ} {C₁ C₂ : (ι → ℝ) → ℝ}
    (hP₁ : IsDiscreteDarbouxOn ϕ U P₁ C₁) (hP₂ : IsDiscreteDarbouxOn ϕ U P₂ C₂) :
    IsDiscreteDarbouxOn ϕ U (P₁ * P₂) (fun x ↦ C₁ x * C₂ x) := by
  rw [isDiscreteDarbouxOn_iff] at hP₁ hP₂ ⊢
  intro x hx
  simp only [MvPolynomial.eval_mul]
  rw [hP₁ x hx, hP₂ x hx]
  ring

/-- Natural-number power of a discrete Darboux polynomial is discrete Darboux with the power
cofactor. -/
theorem IsDiscreteDarbouxOn.pow {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {P : MvPolynomial ι ℝ} {C : (ι → ℝ) → ℝ} (hP : IsDiscreteDarbouxOn ϕ U P C) (n : ℕ) :
    IsDiscreteDarbouxOn ϕ U (P ^ n) (fun x ↦ C x ^ n) := by
  rw [isDiscreteDarbouxOn_iff] at hP ⊢
  intro x hx
  simp only [MvPolynomial.eval_pow]
  rw [hP x hx, mul_pow]

/-- Finite product of discrete Darboux polynomials is discrete Darboux with the product of their
cofactors. -/
theorem IsDiscreteDarbouxOn.finset_prod {ι κ : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)}
    {U : Set (ι → ℝ)} (s : Finset κ) {P : κ → MvPolynomial ι ℝ} {C : κ → (ι → ℝ) → ℝ}
    (hP : ∀ i ∈ s, IsDiscreteDarbouxOn ϕ U (P i) (C i)) :
    IsDiscreteDarbouxOn ϕ U (∏ i ∈ s, P i) (fun x ↦ ∏ i ∈ s, C i x) := by
  simp_rw [isDiscreteDarbouxOn_iff] at hP ⊢
  intro x hx
  simp only [MvPolynomial.eval_prod]
  calc
    ∏ i ∈ s, MvPolynomial.eval (ϕ x) (P i) =
        ∏ i ∈ s, (C i x * MvPolynomial.eval x (P i)) :=
      Finset.prod_congr rfl fun i hi ↦ hP i hi x hx
    _ = (∏ i ∈ s, C i x) * ∏ i ∈ s, MvPolynomial.eval x (P i) := Finset.prod_mul_distrib

/-- Integer power of a discrete Darboux function is discrete Darboux with the corresponding
integer-power cofactor. Note that for `n < 0`, this relies on Lean's convention `0⁻¹ = 0`
(so `0 ^ n = 0`) at points where `p` or `C` vanishes. -/
theorem IsDiscreteDarbouxFunOn.zpow {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {p C : (ι → ℝ) → ℝ} (hp : IsDiscreteDarbouxFunOn ϕ U p C) (n : ℤ) :
    IsDiscreteDarbouxFunOn ϕ U (fun x ↦ p x ^ n) (fun x ↦ C x ^ n) := by
  rw [isDiscreteDarbouxFunOn_iff] at hp ⊢
  intro x hx
  rw [hp x hx, mul_zpow]

/-- Pointwise quotient of two discrete Darboux functions is discrete Darboux with the quotient
cofactor. This holds unconditionally on `U` using Lean's division-by-zero convention `a / 0 = 0`;
in applications one typically restricts `U` to a locus where `p₂` and `C₂` are nonvanishing. -/
theorem IsDiscreteDarbouxFunOn.div {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {p₁ p₂ C₁ C₂ : (ι → ℝ) → ℝ}
    (hp₁ : IsDiscreteDarbouxFunOn ϕ U p₁ C₁) (hp₂ : IsDiscreteDarbouxFunOn ϕ U p₂ C₂) :
    IsDiscreteDarbouxFunOn ϕ U (fun x ↦ p₁ x / p₂ x) (fun x ↦ C₁ x / C₂ x) := by
  rw [isDiscreteDarbouxFunOn_iff] at hp₁ hp₂ ⊢
  intro x hx
  rw [hp₁ x hx, hp₂ x hx, mul_div_mul_comm]

/-- Pointwise quotient identity for two discrete Darboux functions on `U` (using Lean's
`a / 0 = 0` convention where `p₂` or `C₂` vanishes). -/
theorem IsDiscreteDarbouxFunOn.div_eq {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {p₁ p₂ C₁ C₂ : (ι → ℝ) → ℝ}
    (hp₁ : IsDiscreteDarbouxFunOn ϕ U p₁ C₁) (hp₂ : IsDiscreteDarbouxFunOn ϕ U p₂ C₂) :
    ∀ x ∈ U, p₁ (ϕ x) / p₂ (ϕ x) = (C₁ x / C₂ x) * (p₁ x / p₂ x) := by
  intro x hx
  rw [isDiscreteDarbouxFunOn_iff] at hp₁ hp₂
  rw [hp₁ x hx, hp₂ x hx, mul_div_mul_comm]

/-- Pointwise quotient of evaluations of two discrete Darboux polynomials is a discrete Darboux
function with the quotient cofactor (using Lean's `a / 0 = 0` convention where `P₂` or `C₂`
vanishes). -/
theorem IsDiscreteDarbouxOn.div_eval {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {P₁ P₂ : MvPolynomial ι ℝ} {C₁ C₂ : (ι → ℝ) → ℝ}
    (hP₁ : IsDiscreteDarbouxOn ϕ U P₁ C₁) (hP₂ : IsDiscreteDarbouxOn ϕ U P₂ C₂) :
    IsDiscreteDarbouxFunOn ϕ U
      (fun x ↦ MvPolynomial.eval x P₁ / MvPolynomial.eval x P₂) (fun x ↦ C₁ x / C₂ x) := by
  exact (isDiscreteDarbouxOn_iff_fun.mp hP₁).div (isDiscreteDarbouxOn_iff_fun.mp hP₂)

/-- Pointwise quotient evaluation identity for two discrete Darboux polynomials on `U` (using
Lean's `a / 0 = 0` convention where `P₂` or `C₂` vanishes). -/
theorem IsDiscreteDarbouxOn.div_eval_eq {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {P₁ P₂ : MvPolynomial ι ℝ} {C₁ C₂ : (ι → ℝ) → ℝ}
    (hP₁ : IsDiscreteDarbouxOn ϕ U P₁ C₁) (hP₂ : IsDiscreteDarbouxOn ϕ U P₂ C₂) :
    ∀ x ∈ U,
      MvPolynomial.eval (ϕ x) P₁ / MvPolynomial.eval (ϕ x) P₂ =
        (C₁ x / C₂ x) * (MvPolynomial.eval x P₁ / MvPolynomial.eval x P₂) := by
  exact isDiscreteDarbouxFunOn_iff.mp (hP₁.div_eval hP₂)

/-- If every factor `K i` and `D j` is a discrete Darboux polynomial along `ϕ` on `U`, then
`ODE.ansatzCofactor K D ε f g` is a discrete Darboux function along `ϕ` on `U` with cofactor
`(∏ i, CK i x ^ f i) / (∏ j, CD j x ^ g j)` (using Lean's `a / 0 = 0` convention at points
where a denominator factor or cofactor vanishes). -/
theorem IsDiscreteDarbouxOn.ansatzCofactor {ι : Type*} {l m : ℕ}
    {ϕ : (ι → ℝ) → (ι → ℝ)} {U : Set (ι → ℝ)}
    {K : Fin l → MvPolynomial ι ℝ} {D : Fin m → MvPolynomial ι ℝ}
    {CK : Fin l → (ι → ℝ) → ℝ} {CD : Fin m → (ι → ℝ) → ℝ}
    (hK : ∀ i, IsDiscreteDarbouxOn ϕ U (K i) (CK i))
    (hD : ∀ j, IsDiscreteDarbouxOn ϕ U (D j) (CD j))
    (ε : Bool) (f : Fin l → ℕ) (g : Fin m → ℕ) :
    IsDiscreteDarbouxFunOn ϕ U (ODE.ansatzCofactor K D ε f g)
      (fun x ↦ (∏ i, CK i x ^ f i) / (∏ j, CD j x ^ g j)) := by
  have hnum :
      IsDiscreteDarbouxFunOn ϕ U
        (fun x ↦ (if ε then 1 else -1) * ∏ i, MvPolynomial.eval x (K i) ^ f i)
        (fun x ↦ ∏ i, CK i x ^ f i) :=
    (IsDiscreteDarbouxFunOn.finset_prod Finset.univ
      fun i _ ↦ (isDiscreteDarbouxOn_iff_fun.mp (hK i)).pow (f i)).smul (if ε then 1 else -1)
  have hden :
      IsDiscreteDarbouxFunOn ϕ U
        (fun x ↦ ∏ j, MvPolynomial.eval x (D j) ^ g j)
        (fun x ↦ ∏ j, CD j x ^ g j) :=
    IsDiscreteDarbouxFunOn.finset_prod Finset.univ
      fun j _ ↦ (isDiscreteDarbouxOn_iff_fun.mp (hD j)).pow (g j)
  rw [ansatzCofactor_def]
  exact hnum.div hden

/-! ## 2. Rationality and Finiteness of the Cofactor Ansatz -/

/-- Every cofactor ansatz `ODE.ansatzCofactor K D ε f g` is a rational function on the locus
where all denominator factors `D j` are nonvanishing. -/
theorem isRationalFunOn_ansatzCofactor {ι : Type*} {l m : ℕ}
    (K : Fin l → MvPolynomial ι ℝ) (D : Fin m → MvPolynomial ι ℝ)
    (ε : Bool) (f : Fin l → ℕ) (g : Fin m → ℕ) :
    IsRationalFunOn { x | ∀ j, MvPolynomial.eval x (D j) ≠ 0 } (ansatzCofactor K D ε f g) := by
  rw [isRationalFunOn_iff]
  refine ⟨MvPolynomial.C (if ε then 1 else -1) * ∏ i : Fin l, K i ^ f i,
    ∏ j : Fin m, D j ^ g j, ?_, ?_⟩
  · intro x hx
    simp only [MvPolynomial.eval_prod, MvPolynomial.eval_pow, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_const]
    exact fun j ↦ pow_ne_zero (g j) (hx j)
  · intro x _
    simp only [ansatzCofactor_apply, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_prod, MvPolynomial.eval_pow]

/-- At any point `x` where all numerator factors `K i` and denominator factors `D j` are
nonvanishing, the cofactor ansatz `ODE.ansatzCofactor K D ε f g x` is nonzero. -/
theorem ansatzCofactor_ne_zero {ι : Type*} {l m : ℕ}
    (K : Fin l → MvPolynomial ι ℝ) (D : Fin m → MvPolynomial ι ℝ)
    (ε : Bool) (f : Fin l → ℕ) (g : Fin m → ℕ) {x : ι → ℝ}
    (hK : ∀ i, MvPolynomial.eval x (K i) ≠ 0) (hD : ∀ j, MvPolynomial.eval x (D j) ≠ 0) :
    ansatzCofactor K D ε f g x ≠ 0 := by
  rw [ansatzCofactor_apply]
  refine div_ne_zero (mul_ne_zero ?_ ?_) ?_
  · split_ifs <;> norm_num
  · exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (f i) (hK i)
  · exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero (g j) (hD j)

private lemma le_of_weighted_sum_le {n : ℕ} {w v : Fin n → ℕ} {d : ℕ}
    (hsum : ∑ i, v i * w i ≤ d) (hw : ∀ i, w i ≠ 0) (i : Fin n) : v i ≤ d :=
  calc
    v i = v i * 1 := (Nat.mul_one _).symm
    _ ≤ v i * w i := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr (hw i))
    _ ≤ ∑ i', v i' * w i' :=
      Finset.single_le_sum (f := fun i' ↦ v i' * w i') (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ d := hsum

/-- Coordinatewise exponent upper bounds `f i ≤ d` and `g j ≤ d` for any element
`(ε, f, g) ∈ ODE.ansatzExponents K D d` when all factors `K i` and `D j` have positive total
degree. -/
theorem le_of_mem_ansatzExponents {ι : Type*} {l m : ℕ}
    {K : Fin l → MvPolynomial ι ℝ} {D : Fin m → MvPolynomial ι ℝ} {d : ℕ}
    {q : Bool × (Fin l → ℕ) × (Fin m → ℕ)} (hq : q ∈ ansatzExponents K D d)
    (hK : ∀ i, (K i).totalDegree ≠ 0) (hD : ∀ j, (D j).totalDegree ≠ 0) :
    (∀ i, q.2.1 i ≤ d) ∧ (∀ j, q.2.2 j ≤ d) := by
  rw [mem_ansatzExponents_iff] at hq
  exact ⟨le_of_weighted_sum_le hq.1 hK, le_of_weighted_sum_le hq.2 hD⟩

/-- If every numerator factor `K i` and denominator factor `D j` has positive total degree, then
the degree-`d` exponent search set `ODE.ansatzExponents K D d` is finite for every `d : ℕ`. -/
theorem finite_ansatzExponents {ι : Type*} {l m : ℕ}
    (K : Fin l → MvPolynomial ι ℝ) (D : Fin m → MvPolynomial ι ℝ) (d : ℕ)
    (hK : ∀ i, (K i).totalDegree ≠ 0) (hD : ∀ j, (D j).totalDegree ≠ 0) :
    (ansatzExponents K D d).Finite := by
  refine ((Set.finite_univ (α := Bool)).prod
    ((Set.Finite.pi' fun _ : Fin l ↦ Set.finite_le_nat d).prod
      (Set.Finite.pi' fun _ : Fin m ↦ Set.finite_le_nat d))).subset ?_
  intro q hq
  obtain ⟨hf, hg⟩ := le_of_mem_ansatzExponents hq hK hD
  exact ⟨Set.mem_univ _, hf, hg⟩

/-- When every factor `K i` and `D j` has positive total degree, there are only finitely many
candidate cofactor functions `ODE.ansatzCofactor K D q.1 q.2.1 q.2.2` arising from
`q ∈ ODE.ansatzExponents K D d`. -/
theorem finite_image_ansatzCofactor {ι : Type*} {l m : ℕ}
    (K : Fin l → MvPolynomial ι ℝ) (D : Fin m → MvPolynomial ι ℝ) (d : ℕ)
    (hK : ∀ i, (K i).totalDegree ≠ 0) (hD : ∀ j, (D j).totalDegree ≠ 0) :
    ((fun q : Bool × (Fin l → ℕ) × (Fin m → ℕ) ↦
      ansatzCofactor K D q.1 q.2.1 q.2.2) '' ansatzExponents K D d).Finite :=
  (finite_ansatzExponents K D d hK hD).image _

/-- The combined-degree exponent search set where the sum of weighted numerator and denominator
degrees is at most `d` is contained in `ODE.ansatzExponents K D d`, hence finite whenever every
factor `K i` and `D j` has positive total degree. -/
theorem finite_ansatzExponents_sum_le {ι : Type*} {l m : ℕ}
    (K : Fin l → MvPolynomial ι ℝ) (D : Fin m → MvPolynomial ι ℝ) (d : ℕ)
    (hK : ∀ i, (K i).totalDegree ≠ 0) (hD : ∀ j, (D j).totalDegree ≠ 0) :
    { q : Bool × (Fin l → ℕ) × (Fin m → ℕ) |
      (∑ i, q.2.1 i * (K i).totalDegree) + (∑ j, q.2.2 j * (D j).totalDegree) ≤ d }.Finite := by
  refine (finite_ansatzExponents K D d hK hD).subset ?_
  intro q hq
  rw [mem_ansatzExponents_iff]
  exact ⟨le_trans (Nat.le_add_right _ _) hq, le_trans (Nat.le_add_left _ _) hq⟩

private lemma sum_pi_single_mul_eq_zero {n : ℕ}
    {w : Fin n → ℕ} {i₀ : Fin n} (hi₀ : w i₀ = 0) (k : ℕ) :
    ∑ i : Fin n, (Pi.single i₀ k : Fin n → ℕ) i * w i = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : i = i₀
  · subst hi
    simp only [hi₀, mul_zero]
  · simp only [Pi.single_eq_of_ne hi, zero_mul]

/-- Sharpness of the positive-degree hypothesis in `ODE.finite_ansatzExponents`: if at least one
numerator factor `K i` or denominator factor `D j` has total degree zero, then
`ODE.ansatzExponents K D d` is infinite for every `d : ℕ`. -/
theorem infinite_ansatzExponents_of_totalDegree_eq_zero {ι : Type*} {l m : ℕ}
    (K : Fin l → MvPolynomial ι ℝ) (D : Fin m → MvPolynomial ι ℝ) (d : ℕ)
    (hzero : (∃ i, (K i).totalDegree = 0) ∨ (∃ j, (D j).totalDegree = 0)) :
    (ansatzExponents K D d).Infinite := by
  rcases hzero with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
  · let f : ℕ → Bool × (Fin l → ℕ) × (Fin m → ℕ) := fun n ↦ (true, Pi.single i₀ n, 0)
    have hf : Function.Injective f := fun n₁ n₂ h ↦ by
      have h' : (Pi.single i₀ n₁ : Fin l → ℕ) i₀ = (Pi.single i₀ n₂ : Fin l → ℕ) i₀ :=
        congrFun (Prod.mk.inj (Prod.mk.inj h).2).1 i₀
      simpa only [Pi.single_eq_same] using h'
    refine (Set.infinite_range_of_injective hf).mono ?_
    rintro _ ⟨n, rfl⟩
    rw [mem_ansatzExponents_iff]
    dsimp only [f]
    refine ⟨?_, by simp only [Pi.zero_apply, zero_mul, Finset.sum_const, smul_zero, Nat.zero_le]⟩
    rw [sum_pi_single_mul_eq_zero (w := fun i ↦ (K i).totalDegree) hi₀ n]
    exact Nat.zero_le d
  · let f : ℕ → Bool × (Fin l → ℕ) × (Fin m → ℕ) := fun n ↦ (true, 0, Pi.single j₀ n)
    have hf : Function.Injective f := fun n₁ n₂ h ↦ by
      have h' : (Pi.single j₀ n₁ : Fin m → ℕ) j₀ = (Pi.single j₀ n₂ : Fin m → ℕ) j₀ :=
        congrFun (Prod.mk.inj (Prod.mk.inj h).2).2 j₀
      simpa only [Pi.single_eq_same] using h'
    refine (Set.infinite_range_of_injective hf).mono ?_
    rintro _ ⟨n, rfl⟩
    rw [mem_ansatzExponents_iff]
    dsimp only [f]
    refine ⟨by simp only [Pi.zero_apply, zero_mul, Finset.sum_const, smul_zero, Nat.zero_le], ?_⟩
    rw [sum_pi_single_mul_eq_zero (w := fun j ↦ (D j).totalDegree) hj₀ n]
    exact Nat.zero_le d

/-! ## 3. Degree-Bounded Linearity of the Discrete Darboux Search Problem -/

/-- Clearing denominators when `C x = N(x) / D(x)` is rational on `U` with `D` nonvanishing on `U`:
membership in `ODE.discreteDarbouxSubmodule` is equivalent to the polynomial relation
`D(x) P(ϕ x) = N(x) P(x)` for all `x ∈ U`. -/
theorem mem_discreteDarbouxSubmodule_iff_mul_eq {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)}
    {U : Set (ι → ℝ)} {C : (ι → ℝ) → ℝ} {N D : MvPolynomial ι ℝ} {d : ℕ}
    (hD : ∀ x ∈ U, MvPolynomial.eval x D ≠ 0)
    (hC : ∀ x ∈ U, C x = MvPolynomial.eval x N / MvPolynomial.eval x D)
    (P : MvPolynomial.restrictTotalDegree ι ℝ d) :
    P ∈ discreteDarbouxSubmodule ϕ U C d ↔
      ∀ x ∈ U,
        MvPolynomial.eval x D * MvPolynomial.eval (ϕ x) P.val =
          MvPolynomial.eval x N * MvPolynomial.eval x P.val := by
  rw [mem_discreteDarbouxSubmodule_iff]
  refine forall₂_congr fun x hx ↦ ?_
  rw [hC x hx, div_mul_eq_mul_div, eq_div_iff (hD x hx), mul_comm]

/-- Enlarging the domain `U` shrinks the discrete Darboux submodule
`ODE.discreteDarbouxSubmodule ϕ U C d`. -/
theorem discreteDarbouxSubmodule_anti {ι : Type*} {ϕ : (ι → ℝ) → (ι → ℝ)}
    {U V : Set (ι → ℝ)} {C : (ι → ℝ) → ℝ} {d : ℕ} (hVU : V ⊆ U) :
    discreteDarbouxSubmodule ϕ U C d ≤ discreteDarbouxSubmodule ϕ V C d := by
  intro P hP
  rw [mem_discreteDarbouxSubmodule_iff] at hP ⊢
  exact fun x hx ↦ hP x (hVU hx)

/-- For a finite index type `ι`, the `ℝ`-submodule `MvPolynomial.restrictTotalDegree ι ℝ d` of
polynomials of total degree at most `d` is finite-dimensional over `ℝ`. -/
theorem finite_restrictTotalDegree {ι : Type*} [Finite ι] (d : ℕ) :
    Module.Finite ℝ (MvPolynomial.restrictTotalDegree ι ℝ d) :=
  Module.Finite.of_basis (MvPolynomial.basisRestrictTotalDegree ι ℝ d)

/-- For a finite index type `ι`, the degree-`d` discrete Darboux submodule
`ODE.discreteDarbouxSubmodule ϕ U C d` is finite-dimensional over `ℝ`. -/
instance instFiniteDiscreteDarbouxSubmodule {ι : Type*} [Finite ι]
    (ϕ : (ι → ℝ) → (ι → ℝ)) (U : Set (ι → ℝ)) (C : (ι → ℝ) → ℝ) (d : ℕ) :
    Module.Finite ℝ (discreteDarbouxSubmodule ϕ U C d) := by
  let : Module.Finite ℝ (MvPolynomial.restrictTotalDegree ι ℝ d) :=
    finite_restrictTotalDegree d
  exact inferInstance

end ODE
