/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal Fourier Bases and Uniform Moments on Finite Product Spaces

This module develops uniform expectation, inner products, variance, Popoviciu's sharp variance
bound, coordinate orthonormal Fourier bases, and product Fourier bases (with Fourier inversion,
Parseval's identity, Plancherel's identity, and the spectral variance formula) for real-valued
functions on finite product spaces $\prod_{i \in \iota} \Omega_i$, following Ryan O'Donnell,
*Analysis of Boolean Functions*, Chapter 8, Section 8.1.

## Main definitions

* `PaperLib.ProductFourier.uniformExpect`: uniform expectation on a finite type.
* `PaperLib.ProductFourier.uniformInner`: uniform $L^2$ inner product on $S \to \mathbb{R}$.
* `PaperLib.ProductFourier.uniformVar`: uniform variance on a finite type.
* `PaperLib.ProductFourier.CoordFourierBasis`, `PaperLib.ProductFourier.coordFourierBasis`:
  coordinate orthonormal Fourier bases on finite nonempty types.
* `PaperLib.ProductFourier.FreqIdx`, `PaperLib.ProductFourier.zeroFreq`,
  `PaperLib.ProductFourier.ProductFourierBasis`,
  `PaperLib.ProductFourier.defaultProductFourierBasis`,
  `PaperLib.ProductFourier.ProductFourierBasis.char`,
  `PaperLib.ProductFourier.ProductFourierBasis.coeff`: frequency multi-indices, product Fourier
  characters, and Fourier coefficients.

## Main results

* `PaperLib.ProductFourier.uniformExpect_prod`: multiplicative factorization of uniform expectation
  over finite Cartesian products.
* `PaperLib.ProductFourier.uniformInner_self_eq_zero_iff`: nondegeneracy of the uniform $L^2$ inner
  product on nonempty finite types.
* `PaperLib.ProductFourier.uniformVar_le_sub_sq_div_four`,
  `PaperLib.ProductFourier.uniformVar_le_sq_div_four`,
  `PaperLib.ProductFourier.uniformVar_bool_ite`: Popoviciu's variance inequality on $[m, M]$ and
  $[0, M]$, and balanced-Boolean attainment.
* `PaperLib.ProductFourier.nonempty_coordFourierBasis`,
  `PaperLib.ProductFourier.exists_ne_coordFourierBasis`: existence of coordinate orthonormal Fourier
  bases in general cardinality and non-uniqueness when $|\Omega| \ge 2$.
* `PaperLib.ProductFourier.ProductFourierBasis.sum_coeff_smul_char`,
  `PaperLib.ProductFourier.ProductFourierBasis.fourier_inversion`,
  `PaperLib.ProductFourier.ProductFourierBasis.parseval`,
  `PaperLib.ProductFourier.ProductFourierBasis.plancherel`,
  `PaperLib.ProductFourier.ProductFourierBasis.uniformVar_eq_sum_coeff_sq`: Fourier inversion,
  Parseval's and Plancherel's identities, and the spectral variance identity.

## References

* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014,
  DOI `10.1017/cbo9781139814782`.
* B. Efron and C. Stein, *The Jackknife Estimate of Variance*, Ann. Stat. (1981),
  DOI `10.1214/aos/1176345462`.
* E. Mossel, R. O'Donnell, and K. Oleszkiewicz, *Noise stability of functions with low influences:
  Invariance and optimality*, Ann. of Math. 171 (2010), 295–341,
  DOI `10.4007/annals.2010.171.295`.
* R. Bhatia and C. Davis, *A Better Bound on the Variance*, Amer. Math. Monthly (2000),
  DOI `10.1080/00029890.2000.12005203`.
* Élisabeth Remy, Paul Ruet, *Average sensitivity of nested canalizing multivalued functions*,
  arXiv:2211.14649 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PaperLib.ProductFourier

/-! ### 1. Uniform Moments and Popoviciu's Inequality -/

section UniformExpect
variable {S : Type*} [Fintype S]

/-- Uniform expectation $\mathbb{E}_{x \sim S}[g(x)] = \frac{1}{|S|} \sum_{x \in S} g(x)$ of a
real-valued function on a finite type $S$. -/
def uniformExpect (g : S → ℝ) : ℝ := (∑ x : S, g x) / (Fintype.card S : ℝ)

/-- Explicit unfolding formula for `PaperLib.ProductFourier.uniformExpect`. -/
@[grind =]
theorem uniformExpect_def (g : S → ℝ) :
    uniformExpect g = (∑ x : S, g x) / (Fintype.card S : ℝ) := by rfl

/-- The uniform expectation of the zero function is zero. -/
@[simp, grind =]
theorem uniformExpect_zero : uniformExpect (0 : S → ℝ) = 0 := by simp [uniformExpect_def]

/-- On a nonempty finite type, the uniform expectation of a constant function equals that
constant. -/
@[simp]
theorem uniformExpect_const [Nonempty S] (c : ℝ) : uniformExpect (fun _ : S ↦ c) = c := by
  have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [uniformExpect_def, hcard]

/-- Pointwise congruence for `PaperLib.ProductFourier.uniformExpect`. -/
theorem uniformExpect_congr {f g : S → ℝ} (h : ∀ x, f x = g x) :
    uniformExpect f = uniformExpect g := by rw [funext h]

/-- Linearity of `PaperLib.ProductFourier.uniformExpect` under addition of functions. -/
theorem uniformExpect_add (f g : S → ℝ) :
    uniformExpect (f + g) = uniformExpect f + uniformExpect g := by
  simp [uniformExpect_def, Finset.sum_add_distrib, add_div]

/-- Pointwise addition form of `PaperLib.ProductFourier.uniformExpect_add`. -/
theorem uniformExpect_fun_add (f g : S → ℝ) :
    uniformExpect (fun x ↦ f x + g x) = uniformExpect f + uniformExpect g := uniformExpect_add f g

/-- Linearity of `PaperLib.ProductFourier.uniformExpect` under subtraction of functions. -/
theorem uniformExpect_sub (f g : S → ℝ) :
    uniformExpect (f - g) = uniformExpect f - uniformExpect g := by
  simp [uniformExpect_def, Finset.sum_sub_distrib, sub_div]

/-- Pointwise subtraction form of `PaperLib.ProductFourier.uniformExpect_sub`. -/
theorem uniformExpect_fun_sub (f g : S → ℝ) :
    uniformExpect (fun x ↦ f x - g x) = uniformExpect f - uniformExpect g := uniformExpect_sub f g

/-- Linearity of `PaperLib.ProductFourier.uniformExpect` under negation of functions. -/
theorem uniformExpect_neg (g : S → ℝ) : uniformExpect (-g) = -uniformExpect g := by
  simp [uniformExpect_def, neg_div]

/-- Pointwise negation form of `PaperLib.ProductFourier.uniformExpect_neg`. -/
theorem uniformExpect_fun_neg (g : S → ℝ) :
    uniformExpect (fun x ↦ -g x) = -uniformExpect g := uniformExpect_neg g

/-- Scalar homogeneity of `PaperLib.ProductFourier.uniformExpect` for `•` on functions. -/
theorem uniformExpect_smul (c : ℝ) (g : S → ℝ) :
    uniformExpect (c • g) = c * uniformExpect g := by
  simp [uniformExpect_def, ← Finset.mul_sum, mul_div_assoc]

/-- Left-multiplication homogeneity of `PaperLib.ProductFourier.uniformExpect`. -/
theorem uniformExpect_const_mul (c : ℝ) (g : S → ℝ) :
    uniformExpect (fun x ↦ c * g x) = c * uniformExpect g := uniformExpect_smul c g

/-- Right-multiplication homogeneity of `PaperLib.ProductFourier.uniformExpect`. -/
theorem uniformExpect_mul_const (g : S → ℝ) (c : ℝ) :
    uniformExpect (fun x ↦ g x * c) = uniformExpect g * c := by
  simp [uniformExpect_def, ← Finset.sum_mul, mul_div_right_comm]

/-- Finite-sum linearity of `PaperLib.ProductFourier.uniformExpect`. -/
theorem uniformExpect_sum {ι : Type*} (s : Finset ι) (f : ι → S → ℝ) :
    uniformExpect (∑ i ∈ s, f i) = ∑ i ∈ s, uniformExpect (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, uniformExpect_add, ih]

/-- Pointwise finite-sum linearity of `PaperLib.ProductFourier.uniformExpect`. -/
theorem uniformExpect_fun_sum {ι : Type*} (s : Finset ι) (f : ι → S → ℝ) :
    uniformExpect (fun x ↦ ∑ i ∈ s, f i x) = ∑ i ∈ s, uniformExpect (f i) := by
  simpa only [Finset.sum_fn] using uniformExpect_sum s f

/-- Nonnegativity preservation for `PaperLib.ProductFourier.uniformExpect`. -/
theorem uniformExpect_nonneg {g : S → ℝ} (hg : ∀ x, 0 ≤ g x) : 0 ≤ uniformExpect g :=
  div_nonneg (Finset.sum_nonneg fun x _ ↦ hg x) (Nat.cast_nonneg _)

/-- Monotonicity of `PaperLib.ProductFourier.uniformExpect` with respect to pointwise order. -/
theorem uniformExpect_mono {f g : S → ℝ} (h : ∀ x, f x ≤ g x) :
    uniformExpect f ≤ uniformExpect g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ ↦ h x) (Nat.cast_nonneg _)

/-- Multiplying `uniformExpect g` by $|S|$ recovers $\sum_{x \in S} g(x)$ when $S$ is nonempty. -/
theorem uniformExpect_mul_card [Nonempty S] (g : S → ℝ) :
    uniformExpect g * (Fintype.card S : ℝ) = ∑ x : S, g x :=
  div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- Invariance of `PaperLib.ProductFourier.uniformExpect` under equivalence of finite domains. -/
theorem uniformExpect_equiv {T : Type*} [Fintype T] (e : S ≃ T) (g : T → ℝ) :
    uniformExpect (g ∘ e) = uniformExpect g := by
  simp only [uniformExpect_def, Function.comp_apply, e.sum_comp, Fintype.card_congr e]

end UniformExpect

/-- Multiplicative factorization of `PaperLib.ProductFourier.uniformExpect` for product functions
on a finite Cartesian product $\prod_{i \in \iota} \Omega_i$. -/
theorem uniformExpect_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (g : ∀ i, Ω i → ℝ) :
    uniformExpect (fun x : ∀ i, Ω i ↦ ∏ i, g i (x i)) = ∏ i, uniformExpect (g i) := by
  simp only [uniformExpect_def, ← Fintype.prod_sum, Fintype.card_pi, Nat.cast_prod,
    Finset.prod_div_distrib]

section UniformInner
variable {S : Type*} [Fintype S]

/-- Uniform inner product $\langle f, g \rangle = \mathbb{E}_{x \sim S}[f(x) g(x)]$ on
$S \to \mathbb{R}$. -/
def uniformInner (f g : S → ℝ) : ℝ :=
  uniformExpect (fun x ↦ f x * g x)

/-- Explicit unfolding formula for `PaperLib.ProductFourier.uniformInner`. -/
@[grind =]
theorem uniformInner_def (f g : S → ℝ) :
    uniformInner f g = uniformExpect (fun x ↦ f x * g x) := by rfl

/-- Symmetry of `PaperLib.ProductFourier.uniformInner`. -/
theorem uniformInner_comm (f g : S → ℝ) : uniformInner f g = uniformInner g f :=
  uniformExpect_congr fun x ↦ mul_comm (f x) (g x)

/-- Left zero law for `PaperLib.ProductFourier.uniformInner`. -/
@[simp, grind =]
theorem uniformInner_zero_left (g : S → ℝ) : uniformInner 0 g = 0 := by
  simp [uniformInner_def, uniformExpect_def]

/-- Right zero law for `PaperLib.ProductFourier.uniformInner`. -/
@[simp, grind =]
theorem uniformInner_zero_right (f : S → ℝ) : uniformInner f 0 = 0 := by
  rw [uniformInner_comm, uniformInner_zero_left]

/-- Additivity of `PaperLib.ProductFourier.uniformInner` in the first argument. -/
theorem uniformInner_add_left (f₁ f₂ g : S → ℝ) :
    uniformInner (f₁ + f₂) g = uniformInner f₁ g + uniformInner f₂ g := by
  simpa only [uniformInner_def, Pi.add_apply, add_mul] using
    uniformExpect_fun_add (fun x ↦ f₁ x * g x) (fun x ↦ f₂ x * g x)

/-- Additivity of `PaperLib.ProductFourier.uniformInner` in the second argument. -/
theorem uniformInner_add_right (f g₁ g₂ : S → ℝ) :
    uniformInner f (g₁ + g₂) = uniformInner f g₁ + uniformInner f g₂ := by
  rw [uniformInner_comm, uniformInner_add_left, uniformInner_comm g₁, uniformInner_comm g₂]

/-- Subtraction linearity of `PaperLib.ProductFourier.uniformInner` in the first argument. -/
theorem uniformInner_sub_left (f₁ f₂ g : S → ℝ) :
    uniformInner (f₁ - f₂) g = uniformInner f₁ g - uniformInner f₂ g := by
  simpa only [uniformInner_def, Pi.sub_apply, sub_mul] using
    uniformExpect_fun_sub (fun x ↦ f₁ x * g x) (fun x ↦ f₂ x * g x)

/-- Subtraction linearity of `PaperLib.ProductFourier.uniformInner` in the second argument. -/
theorem uniformInner_sub_right (f g₁ g₂ : S → ℝ) :
    uniformInner f (g₁ - g₂) = uniformInner f g₁ - uniformInner f g₂ := by
  rw [uniformInner_comm, uniformInner_sub_left, uniformInner_comm g₁, uniformInner_comm g₂]

/-- Scalar homogeneity of `PaperLib.ProductFourier.uniformInner` in the first argument for `•`. -/
theorem uniformInner_smul_left (c : ℝ) (f g : S → ℝ) :
    uniformInner (c • f) g = c * uniformInner f g := by
  simpa only [uniformInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc] using
    uniformExpect_const_mul c (fun x ↦ f x * g x)

/-- Pointwise scalar homogeneity of `PaperLib.ProductFourier.uniformInner` in the first argument. -/
theorem uniformInner_mul_left (c : ℝ) (f g : S → ℝ) :
    uniformInner (fun x ↦ c * f x) g = c * uniformInner f g :=
  uniformInner_smul_left c f g

/-- Scalar homogeneity of `PaperLib.ProductFourier.uniformInner` in the second argument for `•`. -/
theorem uniformInner_smul_right (c : ℝ) (f g : S → ℝ) :
    uniformInner f (c • g) = c * uniformInner f g := by
  rw [uniformInner_comm, uniformInner_smul_left, uniformInner_comm]

/-- Pointwise scalar homogeneity of `PaperLib.ProductFourier.uniformInner` in the second
argument. -/
theorem uniformInner_mul_right (c : ℝ) (f g : S → ℝ) :
    uniformInner f (fun x ↦ c * g x) = c * uniformInner f g :=
  uniformInner_smul_right c f g

/-- Finite-sum linearity of `PaperLib.ProductFourier.uniformInner` in the first argument. -/
theorem uniformInner_sum_left {ι : Type*} (s : Finset ι) (f : ι → S → ℝ) (g : S → ℝ) :
    uniformInner (∑ i ∈ s, f i) g = ∑ i ∈ s, uniformInner (f i) g := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, uniformInner_add_left, ih]

/-- Finite-sum linearity of `PaperLib.ProductFourier.uniformInner` in the second argument. -/
theorem uniformInner_sum_right {ι : Type*} (s : Finset ι) (f : S → ℝ) (g : ι → S → ℝ) :
    uniformInner f (∑ i ∈ s, g i) = ∑ i ∈ s, uniformInner f (g i) := by
  simp_rw [uniformInner_comm f, uniformInner_sum_left]

/-- Nonnegativity of the self-inner product $\langle f, f \rangle \ge 0$. -/
theorem uniformInner_self_nonneg (f : S → ℝ) : 0 ≤ uniformInner f f :=
  uniformExpect_nonneg fun x ↦ mul_self_nonneg (f x)

/-- Nondegeneracy of `PaperLib.ProductFourier.uniformInner` on a nonempty finite type:
$\langle f, f \rangle = 0$ if and only if $f = 0$. -/
theorem uniformInner_self_eq_zero_iff [Nonempty S] {f : S → ℝ} :
    uniformInner f f = 0 ↔ f = 0 := by
  constructor
  · intro h
    have hsum : ∑ x : S, f x * f x = 0 := by
      have hm := uniformExpect_mul_card (fun x ↦ f x * f x)
      rw [← uniformInner_def, h, zero_mul] at hm
      exact hm.symm
    have hall : ∀ x ∈ Finset.univ, f x * f x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ mul_self_nonneg (f x)).mp hsum
    ext x
    exact mul_self_eq_zero.mp (hall x (Finset.mem_univ x))
  · rintro rfl
    exact uniformInner_zero_left 0

end UniformInner

section UniformVar
variable {S : Type*} [Fintype S]

/-- Uniform variance $\mathrm{Var}[g] = \mathbb{E}[g^2] - (\mathbb{E}[g])^2$ of a real-valued
function on a finite type $S$. -/
def uniformVar (g : S → ℝ) : ℝ :=
  uniformExpect (fun x ↦ (g x) ^ 2) - (uniformExpect g) ^ 2

/-- Explicit unfolding formula for `PaperLib.ProductFourier.uniformVar`. -/
@[grind =]
theorem uniformVar_def (g : S → ℝ) :
    uniformVar g = uniformExpect (fun x ↦ (g x) ^ 2) - (uniformExpect g) ^ 2 := by rfl

/-- Centered second-moment identity around an arbitrary scalar $c \in \mathbb{R}$:
$\mathrm{Var}[g] = \mathbb{E}[(g - c)^2] - (\mathbb{E}[g] - c)^2$. -/
theorem uniformVar_eq_sub_sq_of_center [Nonempty S] (g : S → ℝ) (c : ℝ) :
    uniformVar g = uniformExpect (fun x ↦ (g x - c) ^ 2) - (uniformExpect g - c) ^ 2 := by
  have hexp : (fun x ↦ (g x - c) ^ 2) = fun x ↦ (g x) ^ 2 - (2 * c) * g x + c ^ 2 := by
    ext x; ring
  rw [hexp, uniformExpect_fun_add, uniformExpect_fun_sub, uniformExpect_const_mul,
    uniformExpect_const, uniformVar_def]
  ring

/-- Centered variance formula $\mathrm{Var}[g] = \mathbb{E}[(g - \mathbb{E}[g])^2]$ on a nonempty
finite type. -/
theorem uniformVar_eq_uniformExpect_sub_sq [Nonempty S] (g : S → ℝ) :
    uniformVar g = uniformExpect (fun x ↦ (g x - uniformExpect g) ^ 2) := by
  rw [uniformVar_eq_sub_sq_of_center g (uniformExpect g), sub_self, sq, mul_zero, sub_zero]

/-- Nonnegativity of `PaperLib.ProductFourier.uniformVar` on a nonempty finite type. -/
theorem uniformVar_nonneg [Nonempty S] (g : S → ℝ) : 0 ≤ uniformVar g := by
  rw [uniformVar_eq_uniformExpect_sub_sq]
  exact uniformExpect_nonneg fun x ↦ sq_nonneg _

/-- The uniform variance of a constant function on a nonempty finite type is zero. -/
@[simp]
theorem uniformVar_const [Nonempty S] (c : ℝ) : uniformVar (fun _ : S ↦ c) = 0 := by
  simp [uniformVar_def]

/-- On a subsingleton finite type (empty or singleton), every function has zero uniform variance. -/
@[simp]
theorem uniformVar_of_subsingleton [Subsingleton S] (g : S → ℝ) : uniformVar g = 0 := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨x₀⟩⟩
  · simp [uniformVar_def, uniformExpect_def]
  · have hne : Nonempty S := ⟨x₀⟩
    rw [show g = fun _ ↦ g x₀ from funext fun x ↦ congrArg g (Subsingleton.elim x x₀)]
    exact uniformVar_const (g x₀)

/-- Invariance of `PaperLib.ProductFourier.uniformVar` under equivalence of finite domains. -/
theorem uniformVar_equiv {T : Type*} [Fintype T] (e : S ≃ T) (g : T → ℝ) :
    uniformVar (g ∘ e) = uniformVar g := by
  simp only [uniformVar_def, uniformExpect_equiv e g]
  congr 1
  exact uniformExpect_equiv e (fun y ↦ (g y) ^ 2)

/-- Popoviciu's variance inequality on $[m, M]$: if $g(x) \in [m, M]$ for all $x \in S$ on a
nonempty finite type $S$, then $\mathrm{Var}[g] \le (M - m)^2 / 4$. -/
theorem uniformVar_le_sub_sq_div_four [Nonempty S] {g : S → ℝ} {m M : ℝ}
    (hg : ∀ x, g x ∈ Set.Icc m M) :
    uniformVar g ≤ (M - m) ^ 2 / 4 := by
  rw [uniformVar_eq_sub_sq_of_center g ((m + M) / 2)]
  have hpt : ∀ x, (g x - (m + M) / 2) ^ 2 ≤ (M - m) ^ 2 / 4 := fun x ↦ by
    nlinarith [(hg x).1, (hg x).2]
  have hexp : uniformExpect (fun x ↦ (g x - (m + M) / 2) ^ 2) ≤ (M - m) ^ 2 / 4 :=
    (uniformExpect_mono hpt).trans_eq (uniformExpect_const _)
  linarith [sq_nonneg (uniformExpect g - (m + M) / 2)]

/-- Popoviciu's variance inequality on $[0, M]$: if $0 \le g(x) \le M$ for all $x \in S$ on a
nonempty finite type $S$, then $\mathrm{Var}[g] \le M^2 / 4$. -/
theorem uniformVar_le_sq_div_four [Nonempty S] {g : S → ℝ} {M : ℝ}
    (hg : ∀ x, g x ∈ Set.Icc 0 M) :
    uniformVar g ≤ M ^ 2 / 4 := by
  simpa only [sub_zero] using uniformVar_le_sub_sq_div_four hg

end UniformVar

/-- Sharpness witness for Popoviciu's inequality: the balanced indicator on `Bool` taking values
$M$ and $0$ achieves variance $M^2 / 4$. -/
theorem uniformVar_bool_ite (M : ℝ) :
    uniformVar (fun b : Bool ↦ if b then M else 0) = M ^ 2 / 4 := by
  simp only [uniformVar_def, uniformExpect_def, Fintype.sum_bool, Fintype.card_bool,
    Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]
  ring

/-! ### 2. Coordinate Orthonormal Fourier Bases -/

/-- A coordinate orthonormal Fourier basis on a finite nonempty type $\Omega$, consisting of
$|\Omega|$ real-valued functions $\phi_0, \dots, \phi_{|\Omega|-1}$ with $\phi_0 \equiv 1$ and
$\langle \phi_r, \phi_s \rangle = \delta_{r,s}$ under `uniformInner`. -/
@[ext]
structure CoordFourierBasis (Ω : Type*) [Fintype Ω] [Nonempty Ω] where
  /-- Underlying indexed family of real-valued coordinate basis functions. -/
  toFun : Fin (Fintype.card Ω) → Ω → ℝ
  /-- The zeroth coordinate basis function is identically $1$. -/
  apply_zero : ∀ x : Ω, toFun ⟨0, Fintype.card_pos⟩ x = 1
  /-- Orthonormality of the coordinate basis functions under `uniformInner`. -/
  orthonormal : ∀ r s : Fin (Fintype.card Ω),
    uniformInner (toFun r) (toFun s) = if r = s then 1 else 0

attribute [coe] CoordFourierBasis.toFun

/-- Function coercion for `PaperLib.ProductFourier.CoordFourierBasis`. -/
instance instCoeFunCoordFourierBasis {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    CoeFun (CoordFourierBasis Ω) (fun _ ↦ Fin (Fintype.card Ω) → Ω → ℝ) where
  coe := CoordFourierBasis.toFun

section CoordFourierBasisAPI
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- The zeroth function in a `CoordFourierBasis` evaluates identically to $1$. -/
@[simp, grind =]
theorem CoordFourierBasis.zero_apply (B : CoordFourierBasis Ω) (x : Ω) :
    B 0 x = 1 :=
  B.apply_zero x

/-- Every function in a `CoordFourierBasis` has unit self-inner product under `uniformInner`. -/
@[simp, grind =]
theorem CoordFourierBasis.uniformInner_self (B : CoordFourierBasis Ω)
    (r : Fin (Fintype.card Ω)) :
    uniformInner (B r) (B r) = 1 := by
  simpa using B.orthonormal r r

/-- Distinct functions in a `CoordFourierBasis` are orthogonal under `uniformInner`. -/
@[simp]
theorem CoordFourierBasis.uniformInner_of_ne (B : CoordFourierBasis Ω)
    {r s : Fin (Fintype.card Ω)} (h : r ≠ s) :
    uniformInner (B r) (B s) = 0 := by
  simpa [h] using B.orthonormal r s

/-- Every non-constant basis element ($r \ne 0$) in a `CoordFourierBasis` has mean zero. -/
@[simp]
theorem CoordFourierBasis.uniformExpect_of_ne_zero (B : CoordFourierBasis Ω)
    {r : Fin (Fintype.card Ω)} (hr : r ≠ 0) :
    uniformExpect (B r) = 0 := by
  have h1 : uniformExpect (B r) = uniformInner (B r) (B 0) := by
    simp [uniformInner_def]
  rw [h1, B.uniformInner_of_ne hr]

end CoordFourierBasisAPI

/-- Every finite nonempty type $\Omega$ admits a coordinate orthonormal Fourier basis. -/
theorem nonempty_coordFourierBasis (Ω : Type*) [Fintype Ω] [Nonempty Ω] :
    Nonempty (CoordFourierBasis Ω) := by
  classical
  let k : ℕ := Fintype.card Ω
  have hk : 0 < k := Fintype.card_pos
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_ne : (k : ℝ) ≠ 0 := hkR.ne'
  have hsqrt_ne : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hkR).ne'
  let u₀ : EuclideanSpace ℝ Ω := WithLp.toLp 2 (fun _ : Ω ↦ 1 / Real.sqrt k)
  have hu₀_ne : u₀ ≠ 0 := by
    obtain ⟨x₀⟩ := ‹Nonempty Ω›
    intro h0
    have hx := congr_fun (congrArg WithLp.ofLp h0) x₀
    exact one_div_ne_zero hsqrt_ne hx
  let K : Submodule ℝ (EuclideanSpace ℝ Ω) := Submodule.span ℝ {u₀}
  have hK_dim : Module.finrank ℝ K = 1 := finrank_span_singleton hu₀_ne
  have hW_dim : Module.finrank ℝ (Kᗮ) = k - 1 := by
    have horth := K.finrank_add_finrank_orthogonal
    rw [hK_dim, finrank_euclideanSpace] at horth
    omega
  let bW := stdOrthonormalBasis ℝ (Kᗮ)
  let φ : Fin k → Ω → ℝ := fun r ↦
    if hr : r.val = 0 then
      fun _ ↦ 1
    else
      let idx : Fin (Module.finrank ℝ (Kᗮ)) := ⟨r.val - 1, by omega⟩
      fun x ↦ Real.sqrt k * ((bW idx : Kᗮ) : EuclideanSpace ℝ Ω).ofLp x
  have hmean_zero : ∀ w : Kᗮ, ∑ x : Ω, (w : EuclideanSpace ℝ Ω).ofLp x = 0 := by
    intro w
    have horth : inner ℝ (w : EuclideanSpace ℝ Ω) u₀ = 0 :=
      (Submodule.mem_orthogonal' K (w : EuclideanSpace ℝ Ω)).mp w.property u₀
        (Submodule.mem_span_singleton_self u₀)
    rw [PiLp.inner_apply] at horth
    simp only [u₀, RCLike.inner_apply, conj_trivial, ← Finset.mul_sum] at horth
    exact (mul_eq_zero.mp horth).resolve_left (one_div_ne_zero hsqrt_ne)
  refine ⟨⟨φ, ?_, ?_⟩⟩
  · intro x
    simp [φ]
  · intro r s
    by_cases hr : r.val = 0 <;> by_cases hs : s.val = 0
    · have hr0 : r = 0 := Fin.ext hr
      have hs0 : s = 0 := Fin.ext hs
      subst hr0; subst hs0
      simp [φ, uniformInner_def]
    · have hrs : r ≠ s := fun h ↦ hs (h ▸ hr)
      simp only [φ, hr, hs, ↓reduceDIte, hrs, ↓reduceIte, uniformInner_def, uniformExpect_def,
        one_mul, ← Finset.mul_sum, hmean_zero, mul_zero, zero_div]
    · have hrs : r ≠ s := fun h ↦ hr (h ▸ hs)
      simp only [φ, hr, hs, ↓reduceDIte, hrs, ↓reduceIte, uniformInner_def, uniformExpect_def,
        mul_one, ← Finset.mul_sum, hmean_zero, mul_zero, zero_div]
    · let ir : Fin (Module.finrank ℝ (Kᗮ)) := ⟨r.val - 1, by omega⟩
      let is : Fin (Module.finrank ℝ (Kᗮ)) := ⟨s.val - 1, by omega⟩
      have hirs : (ir = is) ↔ (r = s) := by
        simp only [ir, is, Fin.ext_iff]
        omega
      have hprod : ∀ x : Ω,
          (Real.sqrt k * ((bW ir : Kᗮ) : EuclideanSpace ℝ Ω).ofLp x) *
            (Real.sqrt k * ((bW is : Kᗮ) : EuclideanSpace ℝ Ω).ofLp x) =
            (k : ℝ) * (((bW is : Kᗮ) : EuclideanSpace ℝ Ω).ofLp x *
              ((bW ir : Kᗮ) : EuclideanSpace ℝ Ω).ofLp x) := fun x ↦ by
        calc (Real.sqrt k * ((bW ir : Kᗮ) : EuclideanSpace ℝ Ω).ofLp x) *
              (Real.sqrt k * ((bW is : Kᗮ) : EuclideanSpace ℝ Ω).ofLp x)
            = (Real.sqrt k * Real.sqrt k) *
                (((bW is : Kᗮ) : EuclideanSpace ℝ Ω).ofLp x *
                  ((bW ir : Kᗮ) : EuclideanSpace ℝ Ω).ofLp x) := by ring
          _ = (k : ℝ) * (((bW is : Kᗮ) : EuclideanSpace ℝ Ω).ofLp x *
                ((bW ir : Kᗮ) : EuclideanSpace ℝ Ω).ofLp x) := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg k)]
      have hinner : ∑ x : Ω, ((bW is : Kᗮ) : EuclideanSpace ℝ Ω).ofLp x *
          ((bW ir : Kᗮ) : EuclideanSpace ℝ Ω).ofLp x = if ir = is then 1 else 0 := by
        have hb : inner ℝ ((bW ir : Kᗮ) : EuclideanSpace ℝ Ω)
            ((bW is : Kᗮ) : EuclideanSpace ℝ Ω) = if ir = is then 1 else 0 :=
          (Kᗮ.coe_inner (bW ir) (bW is)).trans (orthonormal_iff_ite.mp bW.orthonormal ir is)
        rw [PiLp.inner_apply] at hb
        simpa only [RCLike.inner_apply, conj_trivial] using hb
      simp only [φ, hr, hs, ↓reduceDIte, uniformInner_def, uniformExpect_def]
      change (∑ x : Ω, (Real.sqrt k * ((bW ir : Kᗮ) : EuclideanSpace ℝ Ω).ofLp x) *
          (Real.sqrt k * ((bW is : Kᗮ) : EuclideanSpace ℝ Ω).ofLp x)) / (k : ℝ) =
          if r = s then 1 else 0
      simp_rw [hprod, ← Finset.mul_sum, hinner, hirs, mul_div_cancel_left₀ _ hk_ne]

/-- Arbitrary canonical choice of a coordinate orthonormal Fourier basis on a finite nonempty type
$\Omega$. -/
@[expose] def coordFourierBasis (Ω : Type*) [Fintype Ω] [Nonempty Ω] : CoordFourierBasis Ω :=
  Classical.choice (nonempty_coordFourierBasis Ω)

/-- Inhabited instance for `PaperLib.ProductFourier.CoordFourierBasis`. -/
instance instInhabitedCoordFourierBasis {Ω : Type*} [Fintype Ω] [Nonempty Ω] :
    Inhabited (CoordFourierBasis Ω) :=
  ⟨coordFourierBasis Ω⟩

/-- Non-uniqueness of coordinate Fourier bases: whenever $|\Omega| \ge 2$, there exist at least two
distinct coordinate orthonormal Fourier bases on $\Omega$ (obtained by negating $\phi_1$). -/
theorem exists_ne_coordFourierBasis {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (h : 2 ≤ Fintype.card Ω) :
    ∃ B₁ B₂ : CoordFourierBasis Ω, B₁ ≠ B₂ := by
  let B₁ : CoordFourierBasis Ω := coordFourierBasis Ω
  let r₁ : Fin (Fintype.card Ω) := ⟨1, h⟩
  let B₂ : CoordFourierBasis Ω :=
    { toFun := fun r x ↦ if r = r₁ then -B₁ r x else B₁ r x
      apply_zero := fun x ↦ by
        have h01 : (0 : Fin (Fintype.card Ω)) ≠ r₁ := by
          simp [r₁, Fin.ext_iff]
        simp [h01]
      orthonormal := fun r s ↦ by
        by_cases hr : r = r₁ <;> by_cases hs : s = r₁
        · subst hr; subst hs
          simpa [uniformInner_def] using B₁.uniformInner_self r₁
        · have hrs : r ≠ s := fun h_eq ↦ hs (h_eq ▸ hr)
          have hrs' : r₁ ≠ s := hr ▸ hrs
          simp only [hr, hs, hrs', ↓reduceIte]
          have hneg : (fun x ↦ -B₁ r₁ x) = fun x ↦ (-1 : ℝ) * B₁ r₁ x := by ext x; ring
          rw [hneg, uniformInner_mul_left, B₁.uniformInner_of_ne hrs', mul_zero]
        · have hrs : r ≠ s := fun h_eq ↦ hr (h_eq ▸ hs)
          have hrs' : r ≠ r₁ := hs ▸ hrs
          simp only [hr, hs, ↓reduceIte]
          have hneg : (fun x ↦ -B₁ r₁ x) = fun x ↦ (-1 : ℝ) * B₁ r₁ x := by ext x; ring
          rw [hneg, uniformInner_mul_right, B₁.uniformInner_of_ne hrs', mul_zero]
        · simp only [hr, hs, ↓reduceIte]
          exact B₁.orthonormal r s }
  refine ⟨B₁, B₂, fun hEq ↦ ?_⟩
  have hzero : B₁ r₁ = 0 := by
    ext x
    have hx : B₁ r₁ x = B₂ r₁ x :=
      congr_fun (congr_fun (congrArg CoordFourierBasis.toFun hEq) r₁) x
    change B₁ r₁ x = if r₁ = r₁ then -B₁ r₁ x else B₁ r₁ x at hx
    simp only [↓reduceIte] at hx
    simp only [Pi.zero_apply]
    linarith
  have h1 : uniformInner (B₁ r₁) (B₁ r₁) = 1 := B₁.uniformInner_self r₁
  rw [hzero, uniformInner_zero_left] at h1
  norm_num at h1

/-! ### 3. Product Fourier Bases and Parseval–Plancherel -/

/-- Frequency multi-index type $\prod_{i \in \iota} \{0, \dots, |\Omega_i| - 1\}$ for product
Fourier expansions on $\prod_{i \in \iota} \Omega_i$. -/
abbrev FreqIdx {ι : Type*} (Ω : ι → Type*) [∀ i, Fintype (Ω i)] : Type _ :=
  ∀ i, Fin (Fintype.card (Ω i))

/-- The zero frequency multi-index $(0, \dots, 0) \in \mathrm{FreqIdx}(\Omega)$. -/
def zeroFreq {ι : Type*} (Ω : ι → Type*) [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] :
    FreqIdx Ω :=
  fun _ ↦ ⟨0, Fintype.card_pos⟩

/-- Coordinate evaluation of `PaperLib.ProductFourier.zeroFreq`. -/
@[simp, grind =]
theorem zeroFreq_apply {ι : Type*} {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]
    (i : ι) :
    zeroFreq Ω i = 0 := by rfl

/-- A product orthonormal Fourier basis on $\prod_{i \in \iota} \Omega_i$, specified by a
coordinate orthonormal Fourier basis on each factor $\Omega_i$. -/
@[ext]
structure ProductFourierBasis {ι : Type*} [Fintype ι] (Ω : ι → Type*) [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] where
  /-- Coordinate orthonormal Fourier basis on each factor $\Omega_i$. -/
  coordBasis : ∀ i, CoordFourierBasis (Ω i)

/-- Default product Fourier basis obtained by selecting `coordFourierBasis (Ω i)` on each
coordinate. -/
@[expose]
def defaultProductFourierBasis {ι : Type*} [Fintype ι] (Ω : ι → Type*) [∀ i, Fintype (Ω i)]
    [∀ i, Nonempty (Ω i)] : ProductFourierBasis Ω :=
  ⟨fun i ↦ coordFourierBasis (Ω i)⟩

/-- Inhabited instance for `PaperLib.ProductFourier.ProductFourierBasis`. -/
instance instInhabitedProductFourierBasis {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] : Inhabited (ProductFourierBasis Ω) :=
  ⟨defaultProductFourierBasis Ω⟩

section ProductFourierChar
variable {ι : Type*} [Fintype ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)]

/-- Product Fourier basis character $\phi_\alpha(x) = \prod_{i \in \iota} \phi_{i, \alpha_i}(x_i)$
associated to a frequency multi-index $\alpha \in \mathrm{FreqIdx}(\Omega)$. -/
def ProductFourierBasis.char (B : ProductFourierBasis Ω) (α : FreqIdx Ω) (x : ∀ i, Ω i) : ℝ :=
  ∏ i, B.coordBasis i (α i) (x i)

/-- Explicit unfolding formula for `PaperLib.ProductFourier.ProductFourierBasis.char`. -/
@[grind =]
theorem ProductFourierBasis.char_def (B : ProductFourierBasis Ω) (α : FreqIdx Ω)
    (x : ∀ i, Ω i) :
    B.char α x = ∏ i, B.coordBasis i (α i) (x i) := by rfl

/-- The product character at the zero frequency `zeroFreq Ω` is identically $1$. -/
@[simp, grind =]
theorem ProductFourierBasis.char_zeroFreq (B : ProductFourierBasis Ω) (x : ∀ i, Ω i) :
    B.char (zeroFreq Ω) x = 1 := by
  simp [char_def]

end ProductFourierChar

section ProductFourierBasisAPI
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, Nonempty (Ω i)]

/-- Fourier coefficient $\widehat{f}(\alpha) = \langle f, \phi_\alpha \rangle$ of
$f : (\prod_i \Omega_i) \to \mathbb{R}$ with respect to a product Fourier basis $B$. -/
def ProductFourierBasis.coeff (B : ProductFourierBasis Ω) (f : (∀ i, Ω i) → ℝ)
    (α : FreqIdx Ω) : ℝ :=
  uniformInner f (B.char α)

/-- Explicit unfolding formula for `PaperLib.ProductFourier.ProductFourierBasis.coeff`. -/
@[grind =]
theorem ProductFourierBasis.coeff_def (B : ProductFourierBasis Ω) (f : (∀ i, Ω i) → ℝ)
    (α : FreqIdx Ω) :
    B.coeff f α = uniformInner f (B.char α) := by rfl

/-- Every Fourier coefficient of the zero function is zero. -/
@[simp, grind =]
theorem ProductFourierBasis.coeff_zero (B : ProductFourierBasis Ω) (α : FreqIdx Ω) :
    B.coeff 0 α = 0 := uniformInner_zero_left _

/-- Additivity of Fourier coefficients. -/
theorem ProductFourierBasis.coeff_add (B : ProductFourierBasis Ω) (f g : (∀ i, Ω i) → ℝ)
    (α : FreqIdx Ω) : B.coeff (f + g) α = B.coeff f α + B.coeff g α :=
  uniformInner_add_left f g (B.char α)

/-- Subtraction linearity of Fourier coefficients. -/
theorem ProductFourierBasis.coeff_sub (B : ProductFourierBasis Ω) (f g : (∀ i, Ω i) → ℝ)
    (α : FreqIdx Ω) : B.coeff (f - g) α = B.coeff f α - B.coeff g α :=
  uniformInner_sub_left f g (B.char α)

/-- Negation linearity of Fourier coefficients. -/
theorem ProductFourierBasis.coeff_neg (B : ProductFourierBasis Ω) (f : (∀ i, Ω i) → ℝ)
    (α : FreqIdx Ω) : B.coeff (-f) α = -B.coeff f α := by
  simpa using B.coeff_sub 0 f α

/-- Scalar homogeneity of Fourier coefficients under `•`. -/
theorem ProductFourierBasis.coeff_smul (B : ProductFourierBasis Ω) (c : ℝ)
    (f : (∀ i, Ω i) → ℝ) (α : FreqIdx Ω) : B.coeff (c • f) α = c * B.coeff f α :=
  uniformInner_smul_left c f (B.char α)

/-- Left scalar multiplication homogeneity of Fourier coefficients. -/
theorem ProductFourierBasis.coeff_const_mul (B : ProductFourierBasis Ω) (c : ℝ)
    (f : (∀ i, Ω i) → ℝ) (α : FreqIdx Ω) :
    B.coeff (fun x ↦ c * f x) α = c * B.coeff f α := B.coeff_smul c f α

/-- Right scalar multiplication homogeneity of Fourier coefficients. -/
theorem ProductFourierBasis.coeff_mul_const (B : ProductFourierBasis Ω)
    (f : (∀ i, Ω i) → ℝ) (c : ℝ) (α : FreqIdx Ω) :
    B.coeff (fun x ↦ f x * c) α = B.coeff f α * c := by
  rw [show (fun x ↦ f x * c) = c • f by ext x; exact mul_comm (f x) c, B.coeff_smul, mul_comm]

/-- Finite-sum linearity of Fourier coefficients. -/
theorem ProductFourierBasis.coeff_sum {κ : Type*} (B : ProductFourierBasis Ω) (s : Finset κ)
    (f : κ → (∀ i, Ω i) → ℝ) (α : FreqIdx Ω) :
    B.coeff (∑ k ∈ s, f k) α = ∑ k ∈ s, B.coeff (f k) α :=
  uniformInner_sum_left s f (B.char α)

/-- Orthonormality of the product Fourier characters:
$\langle \phi_\alpha, \phi_\beta \rangle = \delta_{\alpha, \beta}$. -/
theorem ProductFourierBasis.uniformInner_char (B : ProductFourierBasis Ω) (α β : FreqIdx Ω) :
    uniformInner (B.char α) (B.char β) = if α = β then 1 else 0 := by
  have hmul : (fun x : ∀ i, Ω i ↦ B.char α x * B.char β x) =
      fun x ↦ ∏ i, (B.coordBasis i (α i) (x i) * B.coordBasis i (β i) (x i)) := by
    ext x
    simp only [char_def, Finset.prod_mul_distrib]
  rw [uniformInner_def, hmul,
    uniformExpect_prod (fun i y ↦ B.coordBasis i (α i) y * B.coordBasis i (β i) y)]
  simp only [← uniformInner_def, (B.coordBasis _).orthonormal]
  split_ifs with hαβ
  · subst hαβ
    simp
  · obtain ⟨i, hi⟩ : ∃ i, α i ≠ β i := by
      by_contra! h
      exact hαβ (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Fourier coefficients of a product basis character:
$\widehat{\phi_\alpha}(\beta) = \delta_{\alpha, \beta}$. -/
@[simp, grind =]
theorem ProductFourierBasis.coeff_char (B : ProductFourierBasis Ω) (α β : FreqIdx Ω) :
    B.coeff (B.char α) β = if α = β then 1 else 0 :=
  B.uniformInner_char α β

end ProductFourierBasisAPI

/-- Linear independence over $\mathbb{R}$ of the product Fourier characters `B.char`. -/
theorem ProductFourierBasis.linearIndependent_char {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] [∀ i, Nonempty (Ω i)] (B : ProductFourierBasis Ω) :
    LinearIndependent ℝ B.char := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg β
  have h0 : B.coeff (∑ α : FreqIdx Ω, g α • B.char α) β = 0 := by
    rw [hg, B.coeff_zero]
  rw [B.coeff_sum] at h0
  simpa only [B.coeff_smul, B.coeff_char, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] using h0

section ProductFourierExpansion
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
  [∀ i, Nonempty (Ω i)]

/-- Vector-level Fourier expansion identity $f = \sum_\alpha \widehat{f}(\alpha) \, \phi_\alpha$
in $(\prod_i \Omega_i) \to \mathbb{R}$. -/
theorem ProductFourierBasis.sum_coeff_smul_char (B : ProductFourierBasis Ω)
    (f : (∀ i, Ω i) → ℝ) :
    ∑ α : FreqIdx Ω, B.coeff f α • B.char α = f := by
  have hne : Nonempty (FreqIdx Ω) := ⟨zeroFreq Ω⟩
  have hcard : Fintype.card (FreqIdx Ω) = Module.finrank ℝ ((∀ i, Ω i) → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_pi, Fintype.card_pi]
    exact Finset.prod_congr rfl fun i _ ↦ Fintype.card_fin _
  let b := basisOfLinearIndependentOfCardEqFinrank B.linearIndependent_char hcard
  have hb : ∀ α, b α = B.char α :=
    congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank B.linearIndependent_char hcard)
  have hsum : ∑ α : FreqIdx Ω, b.equivFun f α • B.char α = f := by
    simpa only [hb] using b.sum_equivFun f
  have hcoeff : ∀ β : FreqIdx Ω, b.equivFun f β = B.coeff f β := fun β ↦ by
    have hβ := congrArg (fun h ↦ B.coeff h β) hsum
    rw [B.coeff_sum] at hβ
    simpa only [B.coeff_smul, B.coeff_char, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] using hβ
  simpa only [hcoeff] using hsum

/-- Pointwise Fourier inversion formula
$f(x) = \sum_\alpha \widehat{f}(\alpha) \, \phi_\alpha(x)$. -/
theorem ProductFourierBasis.fourier_inversion (B : ProductFourierBasis Ω)
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) :
    ∑ α : FreqIdx Ω, B.coeff f α * B.char α x = f x := by
  have hx := congr_fun (B.sum_coeff_smul_char f) x
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hx

/-- Parseval's identity on a finite product space:
$\langle f, g \rangle = \sum_\alpha \widehat{f}(\alpha) \, \widehat{g}(\alpha)$. -/
theorem ProductFourierBasis.parseval (B : ProductFourierBasis Ω) (f g : (∀ i, Ω i) → ℝ) :
    uniformInner f g = ∑ α : FreqIdx Ω, B.coeff f α * B.coeff g α := by
  conv_lhs => rw [← B.sum_coeff_smul_char f]
  rw [uniformInner_sum_left]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [uniformInner_smul_left, uniformInner_comm, ← coeff_def]

/-- Plancherel's identity on a finite product space:
$\mathbb{E}[f^2] = \sum_\alpha \widehat{f}(\alpha)^2$. -/
theorem ProductFourierBasis.plancherel (B : ProductFourierBasis Ω) (f : (∀ i, Ω i) → ℝ) :
    uniformExpect (fun x ↦ (f x) ^ 2) = ∑ α : FreqIdx Ω, (B.coeff f α) ^ 2 := by
  have hsq : (fun x : ∀ i, Ω i ↦ (f x) ^ 2) = fun x ↦ f x * f x := by
    ext x; exact sq (f x)
  rw [hsq, ← uniformInner_def, B.parseval f f]
  exact Finset.sum_congr rfl fun α _ ↦ (sq (B.coeff f α)).symm

/-- The zero-frequency Fourier coefficient $\widehat{f}(0)$ equals $\mathbb{E}[f]$. -/
@[simp, grind =]
theorem ProductFourierBasis.coeff_zeroFreq (B : ProductFourierBasis Ω) (f : (∀ i, Ω i) → ℝ) :
    B.coeff f (zeroFreq Ω) = uniformExpect f := by
  simp [coeff_def, uniformInner_def]

/-- Decomposition of the second moment into variance plus $\widehat{f}(0)^2$:
$\mathrm{Var}[f] + \widehat{f}(0)^2 = \sum_\alpha \widehat{f}(\alpha)^2$. -/
theorem ProductFourierBasis.uniformVar_add_sq_coeff_zeroFreq (B : ProductFourierBasis Ω)
    (f : (∀ i, Ω i) → ℝ) :
    uniformVar f + (B.coeff f (zeroFreq Ω)) ^ 2 = ∑ α : FreqIdx Ω, (B.coeff f α) ^ 2 := by
  rw [uniformVar_def, B.coeff_zeroFreq, sub_add_cancel, B.plancherel f]

/-- Spectral variance formula on a finite product space:
$\mathrm{Var}[f] = \sum_{\alpha \ne 0} \widehat{f}(\alpha)^2$. -/
theorem ProductFourierBasis.uniformVar_eq_sum_coeff_sq (B : ProductFourierBasis Ω)
    (f : (∀ i, Ω i) → ℝ) :
    uniformVar f = ∑ α ∈ Finset.univ.filter (· ≠ zeroFreq Ω), (B.coeff f α) ^ 2 := by
  have hsplit : (B.coeff f (zeroFreq Ω)) ^ 2 +
      ∑ α ∈ Finset.univ.filter (· ≠ zeroFreq Ω), (B.coeff f α) ^ 2 =
      ∑ α : FreqIdx Ω, (B.coeff f α) ^ 2 := by
    rw [Finset.filter_ne']
    exact Finset.add_sum_erase Finset.univ (fun α ↦ (B.coeff f α) ^ 2)
      (Finset.mem_univ (zeroFreq Ω))
  have hvar := B.uniformVar_add_sq_coeff_zeroFreq f
  linarith

end ProductFourierExpansion

end PaperLib.ProductFourier

end
