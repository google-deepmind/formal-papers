module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.Bernoulli
public import PaperLib.NumberTheory.BernoulliPolynomial.DoubleBernoulli
public import PaperLib.NumberTheory.ZetaValue.ShintaniBernoulli

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.SpecialFunctions.Exp.DividedDifference

/-!
# Two-Variable Shintani Cone Kernel, Arbitrary-Order Bernoulli Expansions, and Uniform Bounds

For positive real parameters $\alpha, \beta > 0$, this module defines the two-variable Shintani
cone kernel
$$K_{\alpha,\beta}(t, x) =
  \frac{\phi_-(t(1+x))\,\phi_+(t(\alpha + \beta x))}{(1+x)(\alpha + \beta x)}$$
together with its arbitrary-order $(N, M)$ bivariate Taylor expansion at $(t, x) = (0, 0)$ in
terms of Bernoulli numbers and iterated derivatives, and establishes uniform small-$t$ remainder
bounds and large-$t$ exponential decay bounds on $[0, 1]$ and $[1, \infty)$.

## Main definitions

- `PaperLib.NumberTheory.coneKernel`: the two-variable Shintani cone kernel
  $K_{\alpha,\beta}(t, x)$.
- `PaperLib.NumberTheory.coneCoeff`, `PaperLib.NumberTheory.coneCoeffZero`,
  `PaperLib.NumberTheory.coneCoeffDerivZero`, `PaperLib.NumberTheory.coneCoeffRem`:
  arbitrary-order $t$-Taylor coefficients $c_k(\alpha, \beta; x)$ via Bernoulli convolutions,
  their $x = 0$ values and $m$-th $x$-derivatives, and their order-$M$ $x$-Taylor remainders.
- `PaperLib.NumberTheory.coneKernelZero`, `PaperLib.NumberTheory.coneKernelDerivZero`,
  `PaperLib.NumberTheory.coneKernelRemX`, `PaperLib.NumberTheory.coneRemZero`,
  `PaperLib.NumberTheory.coneRemDerivZero`, `PaperLib.NumberTheory.coneRemBoth`:
  boundary slices at $x = 0$, $m$-th $x$-derivatives, and arbitrary-order $(N, M)$ Taylor
  remainders in $t$ and $x$.

## Main results

- `PaperLib.NumberTheory.iteratedDeriv_coneKernel_t_zero`,
  `PaperLib.NumberTheory.iteratedDeriv_coneKernelDerivZero_zero`:
  exact identification of the $t$-Taylor derivatives at $t = 0$ with `coneCoeff` and
  `coneCoeffDerivZero`.
- `PaperLib.NumberTheory.abs_coneCoeffRem_le`: uniform $O(x^M)$ remainder bounds for
  `coneCoeffRem`.
- `PaperLib.NumberTheory.abs_coneRem_bounds`: uniform $O(t^N)$ and $O(t^N x^M)$ small-$t$
  bounds for `coneRemZero`, `coneRemDerivZero`, and `coneRemBoth`.
- `PaperLib.NumberTheory.abs_coneKernel_expDecay`: uniform $O(t^{M + 2} e^{-t})$ and
  $O(t^{M + 2} e^{-t} x^M)$ large-$t$ exponential decay bounds for `coneKernelZero`,
  `coneKernelDerivZero`, and `coneKernelRemX`.

## References

- T. Shintani, *On evaluation of zeta functions of totally real algebraic number fields at
  non-positive integers*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. **23** (1976), 393–417,
  DOI `10.15083/00039702`, zbMATH `0349.12007`.
- D. Zagier, *On the values at negative integers of the zeta-function of a real quadratic field*,
  L'Enseignement Mathématique (2) **22** (1976), 55–95, DOI `10.5169/seals-48175`,
  zbMATH `0327.12008`.
-/

public section

open Real Set Filter
open scoped ContDiff Nat Topology

namespace PaperLib.NumberTheory

/-! ### 1. Definitions and Arbitrary-Order Taylor Remainders -/

/-- Two-variable Shintani cone kernel
$K_{\alpha,\beta}(t, x) = \phi_-(t(1+x))\,\phi_+(t(\alpha+\beta x)) / ((1+x)(\alpha+\beta x))$. -/
@[expose] noncomputable def coneKernel (α β t x : ℝ) : ℝ :=
  phiMinus (t * (1 + x)) * phiPlus (t * (α + β * x)) / ((1 + x) * (α + β * x))

/-- Coefficient $c_k(\alpha, \beta; x)$ of $t^k$ in the $t$-Taylor expansion of
`coneKernel α β t x` at $t = 0$, expressed as a Cauchy convolution of Bernoulli numbers:
$$c_k(\alpha, \beta; x) = \sum_{j=0}^{k}
  \frac{(-1)^{k - j} B_j B_{k - j}}{j!\,(k - j)!}
  (1 + x)^{j - 1} (\alpha + \beta x)^{k - j - 1}.$$ -/
@[expose] noncomputable def coneCoeff (α β : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    ((-1 : ℝ) ^ (k - j) * (bernoulli j : ℝ) * (bernoulli (k - j) : ℝ) /
      ((j ! : ℝ) * ((k - j)! : ℝ))) *
      (1 + x) ^ ((j : ℤ) - 1) * (α + β * x) ^ ((k - j : ℤ) - 1)

/-- Value at $x = 0$ of the $k$-th $t$-Taylor coefficient `coneCoeff`. -/
@[expose] noncomputable def coneCoeffZero (α : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    ((-1 : ℝ) ^ (k - j) * (bernoulli j : ℝ) * (bernoulli (k - j) : ℝ) /
      ((j ! : ℝ) * ((k - j)! : ℝ))) *
      α ^ ((k - j : ℤ) - 1)

/-- The $m$-th $x$-derivative at $x = 0$ of the $k$-th $t$-Taylor coefficient `coneCoeff`. -/
@[expose] noncomputable def coneCoeffDerivZero (α β : ℝ) (k m : ℕ) : ℝ :=
  iteratedDeriv m (coneCoeff α β k) 0

/-- Order-$M$ $x$-Taylor remainder of `coneCoeff α β k` at $x = 0$. -/
@[expose] noncomputable def coneCoeffRem (α β : ℝ) (k M : ℕ) (x : ℝ) : ℝ :=
  coneCoeff α β k x -
    ∑ m ∈ Finset.range M, coneCoeffDerivZero α β k m / (m ! : ℝ) * x ^ m

/-- Boundary slice $x = 0$ of `coneKernel`:
$K_{\alpha}(t, 0) = \phi_-(t)\,\phi_+(t\alpha)/\alpha$. -/
@[expose] noncomputable def coneKernelZero (α t : ℝ) : ℝ :=
  phiMinus t * phiPlus (t * α) / α

/-- The $m$-th $x$-derivative at $x = 0$ of `coneKernel α β t`. -/
@[expose] noncomputable def coneKernelDerivZero (α β : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  iteratedDeriv m (fun x ↦ coneKernel α β t x) 0

/-- Order-$M$ $x$-Taylor remainder of `coneKernel α β t` at $x = 0$. -/
@[expose] noncomputable def coneKernelRemX (α β : ℝ) (M : ℕ) (t x : ℝ) : ℝ :=
  coneKernel α β t x -
    ∑ m ∈ Finset.range M, coneKernelDerivZero α β m t / (m ! : ℝ) * x ^ m

/-- Order-$N$ $t$-Taylor remainder of `coneKernelZero α` at $t = 0$. -/
@[expose] noncomputable def coneRemZero (α : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  coneKernelZero α t - ∑ k ∈ Finset.range N, coneCoeffZero α k * t ^ k

/-- Order-$N$ $t$-Taylor remainder of `coneKernelDerivZero α β m` at $t = 0$. -/
@[expose] noncomputable def coneRemDerivZero (α β : ℝ) (N m : ℕ) (t : ℝ) : ℝ :=
  coneKernelDerivZero α β m t -
    ∑ k ∈ Finset.range N, coneCoeffDerivZero α β k m * t ^ k

/-- Combined order-$(N, M)$ $(t, x)$-Taylor remainder of `coneKernel` at $(0, 0)$. -/
@[expose] noncomputable def coneRemBoth (α β : ℝ) (N M : ℕ) (t x : ℝ) : ℝ :=
  coneKernelRemX α β M t x - ∑ k ∈ Finset.range N, coneCoeffRem α β k M x * t ^ k

/-- Value of `coneCoeff` at $x = 0$. -/
@[simp] theorem coneCoeff_eval_zero (α β : ℝ) (k : ℕ) :
    coneCoeff α β k 0 = coneCoeffZero α k := by simp [coneCoeff, coneCoeffZero]

/-- The $0$-th $x$-derivative of `coneCoeff` at $x = 0$ is `coneCoeffZero`. -/
@[simp] theorem coneCoeffDerivZero_zero (α β : ℝ) (k : ℕ) :
    coneCoeffDerivZero α β k 0 = coneCoeffZero α k := by simp [coneCoeffDerivZero]

/-- Order-$0$ $x$-Taylor remainder of `coneCoeff` equals `coneCoeff`. -/
@[simp] theorem coneCoeffRem_zero_order (α β : ℝ) (k : ℕ) (x : ℝ) :
    coneCoeffRem α β k 0 x = coneCoeff α β k x := by simp [coneCoeffRem]

/-- Value of `coneCoeffRem` at $x = 0$ for positive truncation order $M + 1$. -/
@[simp] theorem coneCoeffRem_succ_zero (α β : ℝ) (k M : ℕ) :
    coneCoeffRem α β k (M + 1) 0 = 0 := by simp [coneCoeffRem, Finset.sum_range_succ']

/-- Boundary evaluation `coneKernel α β t 0 = coneKernelZero α t`. -/
@[simp] theorem coneKernel_eval_zero (α β t : ℝ) :
    coneKernel α β t 0 = coneKernelZero α t := by simp [coneKernel, coneKernelZero]

/-- The $0$-th $x$-derivative of `coneKernel` at $x = 0$ is `coneKernelZero`. -/
@[simp] theorem coneKernelDerivZero_zero (α β t : ℝ) :
    coneKernelDerivZero α β 0 t = coneKernelZero α t := by simp [coneKernelDerivZero]

/-- Order-$0$ $x$-Taylor remainder of `coneKernel` equals `coneKernel`. -/
@[simp] theorem coneKernelRemX_zero_order (α β t x : ℝ) :
    coneKernelRemX α β 0 t x = coneKernel α β t x := by simp [coneKernelRemX]

/-- Value of `coneKernelRemX` at $x = 0$ for positive truncation order $M + 1$. -/
@[simp] theorem coneKernelRemX_succ_zero (α β : ℝ) (M : ℕ) (t : ℝ) :
    coneKernelRemX α β (M + 1) t 0 = 0 := by simp [coneKernelRemX, Finset.sum_range_succ']

/-- For $m = 0$, `coneRemDerivZero` reduces to `coneRemZero`. -/
@[simp] theorem coneRemDerivZero_zero (α β : ℝ) (N : ℕ) (t : ℝ) :
    coneRemDerivZero α β N 0 t = coneRemZero α N t := by simp [coneRemDerivZero, coneRemZero]

/-! ### 2. Divided-Difference Factorization, Smoothness, and Mixed Derivatives -/

private lemma phiMinus_eq_inv_dslope (u : ℝ) : phiMinus u = (dslope Real.exp 0 u)⁻¹ := by
  by_cases hu : u = 0
  · subst hu; simp [(Real.hasDerivAt_exp 0).deriv]
  · rw [phiMinus_of_ne_zero hu, dslope_of_ne Real.exp hu, slope_def_field, Real.exp_zero,
      sub_zero, inv_div]

private lemma phiPlus_eq_inv_dslope (v : ℝ) : phiPlus v = (dslope Real.exp 0 (-v))⁻¹ := by
  by_cases hv : v = 0
  · subst hv; simp [(Real.hasDerivAt_exp 0).deriv]
  · have hnv : -v ≠ 0 := neg_ne_zero.mpr hv
    have hexp_ne : Real.exp v - 1 ≠ 0 := fun h ↦
      hv (Real.exp_injective (by linarith [Real.exp_zero]))
    have h1v : 1 - Real.exp v ≠ 0 := fun h ↦ hexp_ne (by linarith)
    rw [phiPlus_def, phiMinus_of_ne_zero hv, dslope_of_ne Real.exp hnv, slope_def_field,
      Real.exp_zero, sub_zero, inv_div, Real.exp_neg]
    field_simp [hexp_ne, h1v, (Real.exp_pos v).ne']; ring

private lemma contDiff_phiMinus (m : ℕ∞ω) : ContDiff ℝ m phiMinus := by
  rw [show phiMinus = fun u : ℝ ↦ (dslope Real.exp 0 u)⁻¹ from funext phiMinus_eq_inv_dslope]
  exact ((contDiff_dslope_exp m).comp (contDiff_const.prodMk contDiff_id)).inv
    fun u ↦ (dslope_exp_pos 0 u).ne'

private lemma contDiff_phiPlus (m : ℕ∞ω) : ContDiff ℝ m phiPlus := by
  rw [show phiPlus = fun v : ℝ ↦ (dslope Real.exp 0 (-v))⁻¹ from funext phiPlus_eq_inv_dslope]
  exact (((contDiff_dslope_exp m).comp (contDiff_const.prodMk contDiff_id)).comp
    contDiff_neg).inv fun v ↦ (dslope_exp_pos 0 (-v)).ne'

private noncomputable def coneDomain (α β : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < 1 + p.2 ∧ 0 < α + β * p.2}

private lemma isOpen_coneDomain (α β : ℝ) : IsOpen (coneDomain α β) :=
  (isOpen_lt continuous_const (continuous_const.add continuous_snd)).inter
    (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_snd)))

private noncomputable def coneCoeffDomain (α β : ℝ) : Set ℝ :=
  {x : ℝ | 0 < 1 + x ∧ 0 < α + β * x}

private lemma isOpen_coneCoeffDomain (α β : ℝ) : IsOpen (coneCoeffDomain α β) :=
  (isOpen_lt continuous_const (continuous_const.add continuous_id)).inter
    (isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id)))

private lemma mem_coneDomain_zero {α : ℝ} (hα : 0 < α) (β t : ℝ) :
    (t, (0 : ℝ)) ∈ coneDomain α β := by simp [coneDomain, hα]

private lemma Icc_subset_coneCoeffDomain {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Icc (0 : ℝ) 1 ⊆ coneCoeffDomain α β := fun _ hx ↦ ⟨by linarith [hx.1], by nlinarith [hx.1]⟩

private lemma prod_Icc_subset_coneDomain {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ coneDomain α β :=
  fun _ hp ↦ Icc_subset_coneCoeffDomain hα hβ hp.2

private lemma contDiffAt_linear_zpow {a b x : ℝ} (hab : a + b * x ≠ 0) (r : ℤ) (m : ℕ∞ω) :
    ContDiffAt ℝ m (fun y : ℝ ↦ (a + b * y) ^ r) x := by
  have hlin : ContDiff ℝ m (fun y : ℝ ↦ a + b * y) :=
    contDiff_const.add (contDiff_const.mul contDiff_id)
  cases r with
  | ofNat n =>
    have hz : (fun y : ℝ ↦ (a + b * y) ^ Int.ofNat n) = fun y ↦ (a + b * y) ^ n :=
      funext fun _ ↦ zpow_natCast _ _
    rw [hz]
    exact (hlin.pow n).contDiffAt
  | negSucc n =>
    have hz : (fun y : ℝ ↦ (a + b * y) ^ Int.negSucc n) = fun y ↦ ((a + b * y) ^ (n + 1))⁻¹ :=
      funext fun _ ↦ zpow_negSucc _ _
    rw [hz]
    exact (hlin.pow (n + 1)).contDiffAt.inv (pow_ne_zero (n + 1) hab)

/-- Identification of `coneKernel` with `Real.barnesGeneratingKernel` when $1 + x > 0$ and
$\alpha + \beta x > 0$. -/
theorem coneKernel_eq_barnesGeneratingKernel {α β t x : ℝ} (hx1 : 0 < 1 + x)
    (hx2 : 0 < α + β * x) :
    coneKernel α β t x = Real.barnesGeneratingKernel (1 + x) (1 + x) (α + β * x) t := by
  rw [coneKernel, Real.barnesGeneratingKernel_of_pos _ hx1 hx2]
  have h1 : phiMinus (t * (1 + x)) =
      Real.exp (-(1 + x) * t) / dslope Real.exp 0 (-(1 + x) * t) := by
    by_cases ht : t = 0
    · subst ht; simp [(Real.hasDerivAt_exp 0).deriv]
    · set u := t * (1 + x)
      set E := Real.exp u
      have hu : u ≠ 0 := mul_ne_zero ht hx1.ne'
      have hnu : -(1 + x) * t ≠ 0 := by rw [neg_mul]; exact neg_ne_zero.mpr (mul_ne_zero hx1.ne' ht)
      have hE_pos : 0 < E := Real.exp_pos u
      have he : E - 1 ≠ 0 := fun h ↦ hu (Real.exp_injective (by linarith [Real.exp_zero]))
      have he' : 1 - E ≠ 0 := fun h ↦ he (by linarith)
      have hne : E⁻¹ - 1 ≠ 0 := fun h ↦ by
        have h1 : Real.exp (-u) = 1 := by simpa only [Real.exp_neg] using sub_eq_zero.mp h
        exact hu (neg_eq_zero.mp (Real.exp_injective (by linarith [Real.exp_zero])))
      rw [phiMinus_of_ne_zero hu, dslope_of_ne Real.exp hnu, slope_def_field, Real.exp_zero,
        sub_zero, show -(1 + x) * t = -u by ring, Real.exp_neg]
      change u / (E - 1) = E⁻¹ / ((E⁻¹ - 1) / (-u))
      field_simp [hu, hE_pos.ne', he, he', hne]
      ring
  have h2 : phiPlus (t * (α + β * x)) = (dslope Real.exp 0 (-(α + β * x) * t))⁻¹ := by
    rw [phiPlus_eq_inv_dslope]; congr 2; ring
  rw [h1, h2]
  field_simp [(dslope_exp_pos 0 (-(1 + x) * t)).ne',
    (dslope_exp_pos 0 (-(α + β * x) * t)).ne', hx1.ne', hx2.ne']

/-- Joint $C^\infty$ regularity of `(t, x) ↦ coneKernel α β t x` on
$\{(t, x) : 1 + x > 0 \land \alpha + \beta x > 0\}$. -/
theorem contDiffOn_coneKernel_domain (α β : ℝ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ coneKernel α β p.1 p.2)
      {p : ℝ × ℝ | 0 < 1 + p.2 ∧ 0 < α + β * p.2} := by
  have hnum : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦
      phiMinus (p.1 * (1 + p.2)) * phiPlus (p.1 * (α + β * p.2))) :=
    ((contDiff_phiMinus ⊤).comp (contDiff_fst.mul (contDiff_const.add contDiff_snd))).mul
      ((contDiff_phiPlus ⊤).comp
        (contDiff_fst.mul (contDiff_const.add (contDiff_const.mul contDiff_snd))))
  have hden : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ (1 + p.2) * (α + β * p.2)) :=
    (contDiff_const.add contDiff_snd).mul (contDiff_const.add (contDiff_const.mul contDiff_snd))
  exact hnum.contDiffOn.div hden.contDiffOn fun p hp ↦ mul_ne_zero hp.1.ne' hp.2.ne'

/-- Joint $C^\infty$ regularity of `(t, x) ↦ coneKernel α β t x` on $\mathbb{R} \times [0, 1]$
for $\alpha, \beta > 0$. -/
theorem contDiffOn_coneKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ coneKernel α β p.1 p.2) (Set.univ ×ˢ Icc (0 : ℝ) 1) :=
  (contDiffOn_coneKernel_domain α β).mono fun _ hp ↦ Icc_subset_coneCoeffDomain hα hβ hp.2

/-- Smoothness of `x ↦ coneCoeff α β k x` on $\{x : 1 + x > 0 \land \alpha + \beta x > 0\}$. -/
theorem contDiffOn_coneCoeff_domain (α β : ℝ) (k : ℕ) :
    ContDiffOn ℝ ⊤ (coneCoeff α β k) {x : ℝ | 0 < 1 + x ∧ 0 < α + β * x} := by
  refine ContDiffOn.sum fun j _ ↦ ?_
  have hA : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ (1 + x) ^ ((j : ℤ) - 1))
      {x : ℝ | 0 < 1 + x ∧ 0 < α + β * x} := fun x hx ↦ by
    simpa only [one_mul] using (contDiffAt_linear_zpow (a := 1) (b := 1)
      (by simpa using hx.1.ne') ((j : ℤ) - 1) ⊤).contDiffWithinAt
  have hB : ContDiffOn ℝ ⊤ (fun x : ℝ ↦ (α + β * x) ^ ((k - j : ℤ) - 1))
      {x : ℝ | 0 < 1 + x ∧ 0 < α + β * x} := fun x hx ↦
    (contDiffAt_linear_zpow hx.2.ne' ((k - j : ℤ) - 1) ⊤).contDiffWithinAt
  exact (contDiffOn_const.mul hA).mul hB

/-- Smoothness of `x ↦ coneCoeff α β k x` on $[0, 1]$ for $\alpha, \beta > 0$. -/
theorem contDiffOn_coneCoeff {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k : ℕ) :
    ContDiffOn ℝ ⊤ (coneCoeff α β k) (Icc (0 : ℝ) 1) :=
  (contDiffOn_coneCoeff_domain α β k).mono (Icc_subset_coneCoeffDomain hα hβ)

/-- Smoothness of `coneKernelZero α` on $\mathbb{R}$. -/
theorem contDiff_coneKernelZero (α : ℝ) :
    ContDiff ℝ ⊤ (coneKernelZero α) :=
  ((contDiff_phiMinus ⊤).mul ((contDiff_phiPlus ⊤).comp
    (contDiff_id.mul contDiff_const))).div_const α

private lemma iteratedDeriv_partial_fst_eq_iteratedFDeriv
    {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hF : ContDiffOn ℝ ⊤ F U)
    (k : ℕ) {p : ℝ × ℝ} (hp : p ∈ U) :
    iteratedDeriv k (fun s ↦ F (s, p.2)) p.1 = iteratedFDeriv ℝ k F p (fun _ ↦ (1, 0)) := by
  induction k generalizing p with
  | zero => simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hev : (fun s ↦ iteratedDeriv k (fun u ↦ F (u, p.2)) s) =ᶠ[𝓝 p.1]
        fun s ↦ iteratedFDeriv ℝ k F (s, p.2) (fun _ ↦ (1, 0)) :=
      Filter.Eventually.mono
        ((continuous_id.prodMk continuous_const).continuousAt.eventually (hU.mem_nhds hp))
        fun _ hs ↦ ih hs
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k F) p :=
      (((hF p hp).contDiffAt (hU.mem_nhds hp)).iteratedFDeriv_right le_top).differentiableAt
        one_ne_zero
    let evalCLM : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ (fun _ ↦ (1, 0))
    have hcomp : HasDerivAt (fun s : ℝ ↦ iteratedFDeriv ℝ k F (s, p.2) (fun _ ↦ (1, 0)))
        ((evalCLM.comp ((fderiv ℝ (iteratedFDeriv ℝ k F) p).comp
          (ContinuousLinearMap.inl ℝ ℝ ℝ))) 1) p.1 :=
      (evalCLM.hasFDerivAt.comp p.1
        (hdiff.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2))).hasDerivAt
    rw [hcomp.deriv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inl_apply,
      evalCLM, ContinuousMultilinearMap.apply_apply]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

private lemma iteratedDeriv_partial_snd_eq_iteratedFDeriv
    {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hF : ContDiffOn ℝ ⊤ F U)
    (m : ℕ) {p : ℝ × ℝ} (hp : p ∈ U) :
    iteratedDeriv m (fun t ↦ F (p.1, t)) p.2 = iteratedFDeriv ℝ m F p (fun _ ↦ (0, 1)) := by
  induction m generalizing p with
  | zero => simp [iteratedDeriv_zero, iteratedFDeriv_zero_apply]
  | succ m ih =>
    have hev : (fun t ↦ iteratedDeriv m (fun s ↦ F (p.1, s)) t) =ᶠ[𝓝 p.2]
        fun t ↦ iteratedFDeriv ℝ m F (p.1, t) (fun _ ↦ (0, 1)) :=
      Filter.Eventually.mono
        ((continuous_const.prodMk continuous_id).continuousAt.eventually (hU.mem_nhds hp))
        fun _ ht ↦ ih ht
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m F) p :=
      (((hF p hp).contDiffAt (hU.mem_nhds hp)).iteratedFDeriv_right le_top).differentiableAt
        one_ne_zero
    let evalCLM : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℝ (fun _ ↦ (0, 1))
    have hcomp : HasDerivAt (fun t : ℝ ↦ iteratedFDeriv ℝ m F (p.1, t) (fun _ ↦ (0, 1)))
        ((evalCLM.comp ((fderiv ℝ (iteratedFDeriv ℝ m F) p).comp
          (ContinuousLinearMap.inr ℝ ℝ ℝ))) 1) p.2 :=
      (evalCLM.hasFDerivAt.comp p.2
        (hdiff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2))).hasDerivAt
    rw [hcomp.deriv]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.inr_apply,
      evalCLM, ContinuousMultilinearMap.apply_apply]
    rw [iteratedFDeriv_succ_apply_left]
    rfl

private lemma contDiffOn_partial_fst {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ⊤ F U) (k : ℕ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun s ↦ F (s, p.2)) p.1) U := by
  let evalCLM : ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k ↦ ℝ × ℝ) ℝ (fun _ ↦ (1, 0))
  have h1 : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ k F p (fun _ ↦ (1, 0))) U := by
    intro p hp
    have hfd : ContDiffAt ℝ ⊤ (iteratedFDeriv ℝ k F) p :=
      ((hF p hp).contDiffAt (hU.mem_nhds hp)).iteratedFDeriv_right (m := ⊤) (i := k) (by simp)
    exact (evalCLM.contDiff.contDiffAt.comp p hfd).contDiffWithinAt
  exact h1.congr fun p hp ↦ iteratedDeriv_partial_fst_eq_iteratedFDeriv hU hF k hp

private lemma contDiffOn_partial_snd {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ⊤ F U) (m : ℕ) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ iteratedDeriv m (fun y ↦ F (p.1, y)) p.2) U := by
  let evalCLM : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ ℝ × ℝ) ℝ (fun _ ↦ (0, 1))
  have h1 : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ iteratedFDeriv ℝ m F p (fun _ ↦ (0, 1))) U := by
    intro p hp
    have hfd : ContDiffAt ℝ ⊤ (iteratedFDeriv ℝ m F) p :=
      ((hF p hp).contDiffAt (hU.mem_nhds hp)).iteratedFDeriv_right (m := ⊤) (i := m) (by simp)
    exact (evalCLM.contDiff.contDiffAt.comp p hfd).contDiffWithinAt
  exact h1.congr fun p hp ↦ iteratedDeriv_partial_snd_eq_iteratedFDeriv hU hF m hp

private lemma deriv_comm_of_contDiffAt_two
    {G : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hG : ContDiffAt ℝ 2 G p) :
    deriv (fun u ↦ deriv (fun y ↦ G (u, y)) p.2) p.1 =
      deriv (fun y ↦ deriv (fun u ↦ G (u, y)) p.1) p.2 := by
  obtain ⟨U, hpU, hGU⟩ := hG.contDiffOn (m := (2 : ℕ∞)) le_rfl (by simp)
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hpU
  have hG_on : ContDiffOn ℝ 2 G V := hGU.mono hVU
  have h1 : (fun u ↦ deriv (fun y ↦ G (u, y)) p.2) =ᶠ[𝓝 p.1]
      fun u ↦ fderiv ℝ G (u, p.2) (0, 1) :=
    Filter.Eventually.mono
      ((continuous_id.prodMk continuous_const).continuousAt.eventually (hV.mem_nhds hpV))
      fun u hu ↦ by
        have hdiff := ((hG_on (u, p.2) hu).contDiffAt (hV.mem_nhds hu)).differentiableAt
          two_ne_zero
        simpa [Function.comp_def] using
          (hdiff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right u p.2)).hasDerivAt.deriv
  have h2 : (fun y ↦ deriv (fun u ↦ G (u, y)) p.1) =ᶠ[𝓝 p.2]
      fun y ↦ fderiv ℝ G (p.1, y) (1, 0) :=
    Filter.Eventually.mono
      ((continuous_const.prodMk continuous_id).continuousAt.eventually (hV.mem_nhds hpV))
      fun y hy ↦ by
        have hdiff := ((hG_on (p.1, y) hy).contDiffAt (hV.mem_nhds hy)).differentiableAt
          two_ne_zero
        simpa [Function.comp_def] using
          (hdiff.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 y)).hasDerivAt.deriv
  have hfdiff : DifferentiableAt ℝ (fderiv ℝ G) p :=
    (hG.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let eval01 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (0, 1)
  let eval10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hd1 : HasDerivAt (fun u ↦ fderiv ℝ G (u, p.2) (0, 1))
      (fderiv ℝ (fderiv ℝ G) p (1, 0) (0, 1)) p.1 := by
    simpa [Function.comp_def, eval01] using (eval01.hasFDerivAt.comp p.1
      (hfdiff.hasFDerivAt.comp p.1 (hasFDerivAt_prodMk_left p.1 p.2))).hasDerivAt
  have hd2 : HasDerivAt (fun y ↦ fderiv ℝ G (p.1, y) (1, 0))
      (fderiv ℝ (fderiv ℝ G) p (0, 1) (1, 0)) p.2 := by
    simpa [Function.comp_def, eval10] using (eval10.hasFDerivAt.comp p.2
      (hfdiff.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2))).hasDerivAt
  rw [h1.deriv_eq, h2.deriv_eq, hd1.deriv, hd2.deriv]
  exact (hG.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

private lemma deriv_iteratedDeriv_snd_comm {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ⊤ F U) (m : ℕ) {p : ℝ × ℝ} (hp : p ∈ U) :
    iteratedDeriv m (fun y ↦ deriv (fun s ↦ F (s, y)) p.1) p.2 =
      deriv (fun s ↦ iteratedDeriv m (fun y ↦ F (s, y)) p.2) p.1 := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    let G : ℝ × ℝ → ℝ := fun q ↦ iteratedDeriv m (fun y ↦ F (q.1, y)) q.2
    have hG_smooth : ContDiffAt ℝ 2 G p :=
      ((contDiffOn_partial_snd hU hF m).contDiffAt (hU.mem_nhds hp)).of_le (by simp)
    have h_lhs : (fun y ↦ deriv (fun s ↦ G (s, y)) p.1) =ᶠ[𝓝 p.2]
        fun y ↦ iteratedDeriv m (fun z ↦ deriv (fun s ↦ F (s, z)) p.1) y :=
      Filter.Eventually.mono
        ((continuous_const.prodMk continuous_id).continuousAt.eventually (hU.mem_nhds hp))
        fun y hy ↦ (ih hy).symm
    have h_rhs : (fun s ↦ deriv (fun y ↦ G (s, y)) p.2) =ᶠ[𝓝 p.1]
        fun s ↦ iteratedDeriv (m + 1) (fun y ↦ F (s, y)) p.2 :=
      Filter.Eventually.mono
        ((continuous_id.prodMk continuous_const).continuousAt.eventually (hU.mem_nhds hp))
        fun s _ ↦ by dsimp only [G]; rw [iteratedDeriv_succ]
    rw [iteratedDeriv_succ, ← h_lhs.deriv_eq, ← h_rhs.deriv_eq,
      deriv_comm_of_contDiffAt_two hG_smooth]

private lemma iteratedDeriv_comm_of_contDiffOn {F : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ⊤ F U) (k m : ℕ) {p : ℝ × ℝ} (hp : p ∈ U) :
    iteratedDeriv k (fun s ↦ iteratedDeriv m (fun y ↦ F (s, y)) p.2) p.1 =
      iteratedDeriv m (fun y ↦ iteratedDeriv k (fun s ↦ F (s, y)) p.1) p.2 := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    let F' : ℝ × ℝ → ℝ := fun q ↦ deriv (fun u ↦ F (u, q.2)) q.1
    have hF' : ContDiffOn ℝ ⊤ F' U := by
      simpa only [F', iteratedDeriv_one] using contDiffOn_partial_fst hU hF 1
    have h_lhs : (fun s ↦ deriv (fun u ↦ iteratedDeriv m (fun y ↦ F (u, y)) p.2) s) =ᶠ[𝓝 p.1]
        fun s ↦ iteratedDeriv m (fun y ↦ F' (s, y)) p.2 :=
      Filter.Eventually.mono
        ((continuous_id.prodMk continuous_const).continuousAt.eventually (hU.mem_nhds hp))
        fun s hs ↦ (deriv_iteratedDeriv_snd_comm hU hF m hs).symm
    have h_rhs : (fun y ↦ iteratedDeriv (k + 1) (fun u ↦ F (u, y)) p.1) =ᶠ[𝓝 p.2]
        fun y ↦ iteratedDeriv k (fun s ↦ F' (s, y)) p.1 :=
      Filter.Eventually.mono
        ((continuous_const.prodMk continuous_id).continuousAt.eventually (hU.mem_nhds hp))
        fun y _ ↦ by dsimp only; rw [iteratedDeriv_succ']
    rw [iteratedDeriv_succ', h_lhs.iteratedDeriv_eq k, h_rhs.iteratedDeriv_eq m]
    exact ih hF'

/-- Smoothness of `t ↦ coneKernelDerivZero α β m t` on $\mathbb{R}$ for $\alpha > 0$. -/
theorem contDiff_coneKernelDerivZero {α : ℝ} (hα : 0 < α) (β : ℝ) (m : ℕ) :
    ContDiff ℝ ⊤ (coneKernelDerivZero α β m) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  have hF : ContDiffOn ℝ ⊤ (fun q : ℝ × ℝ ↦ coneKernel α β q.1 q.2) (coneDomain α β) :=
    contDiffOn_coneKernel_domain α β
  have h1 : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦
      iteratedDeriv m (fun x ↦ coneKernel α β p.1 x) p.2) (coneDomain α β) :=
    contDiffOn_partial_snd (F := fun q : ℝ × ℝ ↦ coneKernel α β q.1 q.2)
      (isOpen_coneDomain α β) hF m
  exact ((h1.contDiffAt ((isOpen_coneDomain α β).mem_nhds (mem_coneDomain_zero hα β t))).comp
    t (contDiff_id.prodMk contDiff_const).contDiffAt)

/-! ### 3. Exact $t$-Taylor Derivatives and Small-Degree Evaluations -/

private lemma iteratedDeriv_phiMinus_zero (j : ℕ) :
    iteratedDeriv j phiMinus 0 = (bernoulli j : ℝ) := by
  rw [show phiMinus = fun u : ℝ ↦ (dslope Real.exp 0 u)⁻¹ from funext phiMinus_eq_inv_dslope]
  exact Real.iteratedDeriv_inv_dslope_exp_zero j

private lemma iteratedDeriv_phiPlus_zero (m : ℕ) :
    iteratedDeriv m phiPlus 0 = (-1 : ℝ) ^ m * (bernoulli m : ℝ) := by
  have h1 : phiPlus = fun v : ℝ ↦ phiMinus ((-1 : ℝ) * v) := by
    ext v; rw [phiMinus_eq_inv_dslope, phiPlus_eq_inv_dslope, neg_one_mul]
  rw [h1]
  have h2 := congr_fun (iteratedDeriv_comp_const_mul (contDiff_phiMinus m) (-1)) 0
  rw [h2]
  simp only [mul_zero, iteratedDeriv_phiMinus_zero]

/-- Exact $k$-th $t$-derivative of `coneKernel α β · x` at $t = 0$, matching `k ! * coneCoeff`. -/
theorem iteratedDeriv_coneKernel_t_zero (α β : ℝ) (k : ℕ) {x : ℝ}
    (hx1 : 0 < 1 + x) (hx2 : 0 < α + β * x) :
    iteratedDeriv k (fun t ↦ coneKernel α β t x) 0 = (k ! : ℝ) * coneCoeff α β k x := by
  set A : ℝ := 1 + x
  set B : ℝ := α + β * x
  have hA0 : A ≠ 0 := hx1.ne'
  have hB0 : B ≠ 0 := hx2.ne'
  have hfun : (fun t ↦ coneKernel α β t x) =
      fun t ↦ (A * B)⁻¹ * (phiMinus (A * t) * phiPlus (B * t)) := by
    ext t; simp only [coneKernel, A, B, mul_comm t A, mul_comm t B, div_eq_mul_inv]; ring
  rw [hfun, iteratedDeriv_const_mul_field]
  have hcd1 : ContDiffAt ℝ (k : ℕ∞ω) (fun t : ℝ ↦ phiMinus (A * t)) 0 :=
    ((contDiff_phiMinus k).comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hcd2 : ContDiffAt ℝ (k : ℕ∞ω) (fun t : ℝ ↦ phiPlus (B * t)) 0 :=
    ((contDiff_phiPlus k).comp (contDiff_const.mul contDiff_id)).contDiffAt
  rw [iteratedDeriv_fun_mul hcd1 hcd2]
  have hd1 : ∀ j : ℕ, iteratedDeriv j (fun t : ℝ ↦ phiMinus (A * t)) 0 =
      (bernoulli j : ℝ) * A ^ j := fun j ↦ by
    have h := congr_fun (iteratedDeriv_comp_const_mul (contDiff_phiMinus j) A) 0
    simpa [mul_zero, iteratedDeriv_phiMinus_zero, mul_comm] using h
  have hd2 : ∀ m : ℕ, iteratedDeriv m (fun t : ℝ ↦ phiPlus (B * t)) 0 =
      (-1 : ℝ) ^ m * (bernoulli m : ℝ) * B ^ m := fun m ↦ by
    have h := congr_fun (iteratedDeriv_comp_const_mul (contDiff_phiPlus m) B) 0
    rw [mul_zero, iteratedDeriv_phiPlus_zero] at h
    rw [h]; ring
  rw [Finset.mul_sum, coneCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range_succ_iff] at hj
  rw [hd1 j, hd2 (k - j)]
  have hchoose : (k.choose j : ℝ) = (k ! : ℝ) / ((j ! : ℝ) * ((k - j)! : ℝ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hj
    have hmul : ((k.choose j : ℕ) : ℝ) * ((j ! : ℝ) * ((k - j)! : ℝ)) = (k ! : ℝ) := by
      rw [mul_assoc] at hnat; exact_mod_cast hnat
    exact eq_div_of_mul_eq (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - j)))) hmul
  have hAz : A ^ j * A⁻¹ = A ^ ((j : ℤ) - 1) := by
    rw [← zpow_natCast, ← zpow_neg_one, ← zpow_add₀ hA0, sub_eq_add_neg]
  have hBz : B ^ (k - j) * B⁻¹ = B ^ ((k - j : ℤ) - 1) := by
    rw [← zpow_natCast, ← zpow_neg_one, ← zpow_add₀ hB0, Int.ofNat_sub hj]; congr 1
  rw [hchoose]
  calc (A * B)⁻¹ * ((k ! : ℝ) / ((j ! : ℝ) * ((k - j)! : ℝ)) *
        ((bernoulli j : ℝ) * A ^ j) *
        ((-1 : ℝ) ^ (k - j) * (bernoulli (k - j) : ℝ) * B ^ (k - j)))
      = (k ! : ℝ) * (((-1 : ℝ) ^ (k - j) * (bernoulli j : ℝ) * (bernoulli (k - j) : ℝ) /
          ((j ! : ℝ) * ((k - j)! : ℝ))) * (A ^ j * A⁻¹) * (B ^ (k - j) * B⁻¹)) := by
        simp only [div_eq_mul_inv, mul_inv]; ring
    _ = (k ! : ℝ) * (((-1 : ℝ) ^ (k - j) * (bernoulli j : ℝ) * (bernoulli (k - j) : ℝ) /
          ((j ! : ℝ) * ((k - j)! : ℝ))) * A ^ ((j : ℤ) - 1) * B ^ ((k - j : ℤ) - 1)) := by
        rw [hAz, hBz]

/-- Exact $k$-th $t$-derivative of `coneKernelDerivZero α β m` at $t = 0$, matching
`k ! * coneCoeffDerivZero α β k m`. -/
theorem iteratedDeriv_coneKernelDerivZero_zero {α : ℝ} (hα : 0 < α) (β : ℝ) (k m : ℕ) :
    iteratedDeriv k (coneKernelDerivZero α β m) 0 =
      (k ! : ℝ) * coneCoeffDerivZero α β k m := by
  have hU := isOpen_coneDomain α β
  have hF : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ coneKernel α β p.1 p.2) (coneDomain α β) :=
    contDiffOn_coneKernel_domain α β
  have hp0 : ((0 : ℝ), (0 : ℝ)) ∈ coneDomain α β := mem_coneDomain_zero hα β 0
  have hcomm := iteratedDeriv_comm_of_contDiffOn hU hF k m hp0
  have hev : (fun x ↦ iteratedDeriv k (fun t ↦ coneKernel α β t x) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun x ↦ (k ! : ℝ) * coneCoeff α β k x := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
      (hU.mem_nhds hp0)] with x hx
    exact iteratedDeriv_coneKernel_t_zero α β k hx.1 hx.2
  change iteratedDeriv k (fun t ↦ iteratedDeriv m (fun x ↦ coneKernel α β t x) 0) 0 = _
  rw [hcomm, hev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, coneCoeffDerivZero]

/-- Identification of `coneCoeff` with `Real.doubleBernoulli` for $1 + x > 0$ and
$\alpha + \beta x > 0$. -/
theorem coneCoeff_eq_doubleBernoulli (α β : ℝ) (k : ℕ) {x : ℝ}
    (hx1 : 0 < 1 + x) (hx2 : 0 < α + β * x) :
    coneCoeff α β k x =
      (-1 : ℝ) ^ k * Real.doubleBernoulli k (1 + x) (1 + x) (α + β * x) /
        ((1 + x) * (α + β * x) * (k ! : ℝ)) := by
  have h1 := iteratedDeriv_coneKernel_t_zero α β k hx1 hx2
  have hfun : (fun t ↦ coneKernel α β t x) =
      fun t ↦ Real.barnesGeneratingKernel (1 + x) (1 + x) (α + β * x) t :=
    funext fun t ↦ coneKernel_eq_barnesGeneratingKernel hx1 hx2
  rw [hfun, Real.iteratedDeriv_barnesGeneratingKernel_zero (1 + x) hx1 hx2 k] at h1
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hAB : (1 + x) * (α + β * x) ≠ 0 := mul_ne_zero hx1.ne' hx2.ne'
  field_simp [hAB, hk] at h1 ⊢
  linarith

/-- Explicit value of `coneCoeff` at $k = 0$. -/
theorem coneCoeff_zero (α β x : ℝ) :
    coneCoeff α β 0 x = 1 / ((1 + x) * (α + β * x)) := by
  rw [coneCoeff, Finset.sum_range_one]; norm_num [bernoulli_zero]; ring

/-- Explicit value of `coneCoeff` at $k = 1$. -/
theorem coneCoeff_one (α β x : ℝ) :
    coneCoeff α β 1 x = 1 / (2 * (1 + x)) - 1 / (2 * (α + β * x)) := by
  rw [coneCoeff, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [bernoulli_zero, bernoulli_one]; simp only [div_eq_mul_inv]; ring

/-- Explicit value of `coneCoeff` at $k = 2$. -/
theorem coneCoeff_two (α β x : ℝ) :
    coneCoeff α β 2 x =
      (1 + x) / (12 * (α + β * x)) - 1 / 4 + (α + β * x) / (12 * (1 + x)) := by
  rw [coneCoeff, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, Nat.factorial]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Explicit value of `coneCoeff` at $k = 3$. -/
theorem coneCoeff_three (α β x : ℝ) :
    coneCoeff α β 3 x = (1 + x - (α + β * x)) / 24 := by
  rw [coneCoeff, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three, Nat.factorial]; ring

/-- Explicit value of `coneCoeff` at $k = 4$. -/
theorem coneCoeff_four (α β x : ℝ) :
    coneCoeff α β 4 x =
      -((1 + x) ^ 3 / (720 * (α + β * x))) + (1 + x) * (α + β * x) / 144 -
        (α + β * x) ^ 3 / (720 * (1 + x)) := by
  rw [coneCoeff, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [bernoulli_zero, bernoulli_one, bernoulli_two, bernoulli_three, bernoulli_four,
    Nat.factorial]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Explicit value of `coneCoeffZero α 0`. -/
theorem coneCoeffZero_zero (α : ℝ) : coneCoeffZero α 0 = 1 / α := by
  simpa using coneCoeff_zero α 0 0

/-- Explicit value of `coneCoeffZero α 1`. -/
theorem coneCoeffZero_one (α : ℝ) : coneCoeffZero α 1 = 1 / 2 - 1 / (2 * α) := by
  simpa using coneCoeff_one α 0 0

/-- Explicit value of `coneCoeffZero α 2`. -/
theorem coneCoeffZero_two (α : ℝ) : coneCoeffZero α 2 = 1 / (12 * α) - 1 / 4 + α / 12 := by
  have h := coneCoeff_two α 0 0; simp only [coneCoeff_eval_zero, add_zero, mul_zero] at h; linarith

/-- Explicit value of `coneCoeffZero α 3`. -/
theorem coneCoeffZero_three (α : ℝ) : coneCoeffZero α 3 = (1 - α) / 24 := by
  simpa using coneCoeff_three α 0 0

/-- Explicit value of `coneCoeffZero α 4`. -/
theorem coneCoeffZero_four (α : ℝ) :
    coneCoeffZero α 4 = -(1 / (720 * α)) + α / 144 - α ^ 3 / 720 := by
  have h := coneCoeff_four α 0 0
  simp only [coneCoeff_eval_zero, add_zero, mul_zero, one_pow, one_mul] at h; linarith

private lemma hasDerivAt_linear_zpow {a b x : ℝ} (hab : a + b * x ≠ 0) (r : ℤ) :
    HasDerivAt (fun y : ℝ ↦ (a + b * y) ^ r) (b * (r : ℝ) * (a + b * x) ^ (r - 1)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ a + b * y) b x := by
    simpa [id] using (hasDerivAt_const x a).fun_add ((hasDerivAt_id x).const_mul b)
  have hpow := (hasDerivAt_zpow r (a + b * x) (Or.inl hab)).comp x hlin
  change HasDerivAt (fun y : ℝ ↦ (a + b * y) ^ r) ((r : ℝ) * (a + b * x) ^ (r - 1) * b) x at hpow
  convert hpow using 1; ring

private lemma iteratedDeriv_linear_zpow (a b : ℝ) (r : ℤ) (m : ℕ) {x : ℝ} (hab : a + b * x ≠ 0) :
    iteratedDeriv m (fun y : ℝ ↦ (a + b * y) ^ r) x =
      b ^ m * (∏ i ∈ Finset.range m, ((r : ℝ) - (i : ℝ))) *
        (a + b * x) ^ (r - (m : ℤ)) := by
  induction m generalizing r x with
  | zero => simp
  | succ m ih =>
    have hev : deriv (fun y : ℝ ↦ (a + b * y) ^ r) =ᶠ[𝓝 x]
        fun y : ℝ ↦ (b * (r : ℝ)) * (a + b * y) ^ (r - 1) := by
      have hopen : IsOpen {y : ℝ | a + b * y ≠ 0} :=
        isOpen_ne.preimage (continuous_const.add (continuous_const.mul continuous_id))
      filter_upwards [hopen.mem_nhds hab] with y hy
      exact (hasDerivAt_linear_zpow hy r).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, ih (r - 1) hab]
    have hprod : (r : ℝ) * ∏ i ∈ Finset.range m, (((r - 1 : ℤ) : ℝ) - (i : ℝ)) =
        ∏ i ∈ Finset.range (m + 1), ((r : ℝ) - (i : ℝ)) := by
      rw [Finset.prod_range_succ', mul_comm]
      simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one, Int.cast_sub, Int.cast_one]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ by ring
    have hexp : (r : ℤ) - 1 - (m : ℤ) = r - ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hexp]
    calc (b * (r : ℝ)) *
          (b ^ m * (∏ i ∈ Finset.range m, (((r - 1 : ℤ) : ℝ) - (i : ℝ))) *
            (a + b * x) ^ (r - ((m + 1 : ℕ) : ℤ)))
        = b ^ (m + 1) * ((r : ℝ) * ∏ i ∈ Finset.range m, (((r - 1 : ℤ) : ℝ) - (i : ℝ))) *
            (a + b * x) ^ (r - ((m + 1 : ℕ) : ℤ)) := by ring
      _ = b ^ (m + 1) * (∏ i ∈ Finset.range (m + 1), ((r : ℝ) - (i : ℝ))) *
            (a + b * x) ^ (r - ((m + 1 : ℕ) : ℤ)) := by rw [hprod]

/-- General closed-form evaluation of `coneCoeffDerivZero α β k m` for all $k, m \in \mathbb{N}$
and $\alpha > 0$. -/
theorem coneCoeffDerivZero_eq_sum {α : ℝ} (hα : 0 < α) (β : ℝ) (k m : ℕ) :
    coneCoeffDerivZero α β k m =
      ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℝ) ^ (k - j) * (bernoulli j : ℝ) * (bernoulli (k - j) : ℝ) /
          ((j ! : ℝ) * ((k - j)! : ℝ))) *
          ∑ r ∈ Finset.range (m + 1), (m.choose r : ℝ) *
            (∏ i ∈ Finset.range r, (((j : ℤ) - 1 : ℝ) - (i : ℝ))) *
            (β ^ (m - r) * (∏ i ∈ Finset.range (m - r), (((k - j : ℤ) - 1 : ℝ) - (i : ℝ))) *
              α ^ ((k - j : ℤ) - 1 - ((m - r : ℕ) : ℤ))) := by
  have h1 : ∀ j, ContDiffAt ℝ (m : ℕ∞ω) (fun x : ℝ ↦ (1 + x) ^ ((j : ℤ) - 1)) 0 := fun j ↦ by
    simpa only [one_mul] using
      contDiffAt_linear_zpow (a := 1) (b := 1) (x := 0) (by norm_num) ((j : ℤ) - 1) m
  have h2 : ∀ j, ContDiffAt ℝ (m : ℕ∞ω) (fun x : ℝ ↦ (α + β * x) ^ ((k - j : ℤ) - 1)) 0 :=
    fun j ↦ contDiffAt_linear_zpow (a := α) (b := β) (x := 0) (by simpa using hα.ne')
      ((k - j : ℤ) - 1) m
  let term : ℕ → ℝ → ℝ := fun j x ↦
    ((-1 : ℝ) ^ (k - j) * (bernoulli j : ℝ) * (bernoulli (k - j) : ℝ) /
      ((j ! : ℝ) * ((k - j)! : ℝ))) *
      ((1 + x) ^ ((j : ℤ) - 1) * (α + β * x) ^ ((k - j : ℤ) - 1))
  have hsum : coneCoeff α β k = fun x ↦ ∑ j ∈ Finset.range (k + 1), term j x := by
    ext x; simp only [coneCoeff, term]; refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [coneCoeffDerivZero, hsum, iteratedDeriv_fun_sum (I := Finset.range (k + 1))
    fun j _ ↦ contDiffAt_const.mul ((h1 j).mul (h2 j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul (h1 j) (h2 j)]
  congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hdA := iteratedDeriv_linear_zpow 1 1 ((j : ℤ) - 1) r (x := 0) (by norm_num)
  have hdB := iteratedDeriv_linear_zpow α β ((k - j : ℤ) - 1) (m - r) (x := 0)
    (by simpa using hα.ne')
  simp only [one_pow, one_mul, mul_zero, add_zero, one_zpow, mul_one] at hdA
  simp only [mul_zero, add_zero] at hdB
  rw [hdA, hdB]; push_cast [Int.cast_sub, Int.cast_natCast, Int.cast_one]; ring

/-- Explicit first $x$-derivative at $x = 0$ of `coneCoeff α β 0`. -/
theorem coneCoeffDerivZero_one_zero {α : ℝ} (hα : 0 < α) (β : ℝ) :
    coneCoeffDerivZero α β 0 1 = -((α + β) / α ^ 2) := by
  have hev : coneCoeff α β 0 = fun x ↦ 1 / ((1 + x) * (α + β * x)) := funext (coneCoeff_zero α β)
  rw [coneCoeffDerivZero, iteratedDeriv_one, hev]
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  have h2 : HasDerivAt (fun x : ℝ ↦ α + β * x) β 0 := by
    simpa [id] using (hasDerivAt_const (0 : ℝ) α).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul β)
  have hd := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div (h1.fun_mul h2) (by simp [hα.ne'])
  rw [hd.deriv]; field_simp [hα.ne']; ring

/-- Explicit first $x$-derivative at $x = 0$ of `coneCoeff α β 1`. -/
theorem coneCoeffDerivZero_one_one {α : ℝ} (hα : 0 < α) (β : ℝ) :
    coneCoeffDerivZero α β 1 1 = -(1 / 2) + β / (2 * α ^ 2) := by
  have hev : coneCoeff α β 1 = fun x ↦ 1 / (2 * (1 + x)) - 1 / (2 * (α + β * x)) :=
    funext (coneCoeff_one α β)
  rw [coneCoeffDerivZero, iteratedDeriv_one, hev]
  have h1 : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x)) 2 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).const_mul 2
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * (α + β * x)) (2 * β) 0 := by
    simpa [id] using ((hasDerivAt_const (0 : ℝ) α).fun_add
      ((hasDerivAt_id (0 : ℝ)).const_mul β)).const_mul 2
  have hd := ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div h1 (by norm_num)).fun_sub
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div h2 (by simp [hα.ne']))
  rw [hd.deriv]; field_simp [hα.ne']; ring

/-- Explicit first $x$-derivative at $x = 0$ of `coneCoeff α β 2`. -/
theorem coneCoeffDerivZero_one_two {α : ℝ} (hα : 0 < α) (β : ℝ) :
    coneCoeffDerivZero α β 2 1 = (α - β) / (12 * α ^ 2) + (β - α) / 12 := by
  have hev : coneCoeff α β 2 =
      fun x ↦ (1 + x) / (12 * (α + β * x)) - 1 / 4 + (α + β * x) / (12 * (1 + x)) :=
    funext (coneCoeff_two α β)
  rw [coneCoeffDerivZero, iteratedDeriv_one, hev]
  have hA : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hB : HasDerivAt (fun x : ℝ ↦ α + β * x) β 0 := by
    simpa [id] using (hasDerivAt_const (0 : ℝ) α).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul β)
  have hd : HasDerivAt (fun x ↦
        (1 + x) / (12 * (α + β * x)) - 1 / 4 + (α + β * x) / (12 * (1 + x)))
      ((1 * (12 * (α + β * 0)) - (1 + 0) * (12 * β)) / (12 * (α + β * 0)) ^ 2 +
        (β * (12 * (1 + 0)) - (α + β * 0) * (12 * 1)) / (12 * (1 + 0)) ^ 2) 0 :=
    ((hA.fun_div (hB.const_mul 12) (by simp [hα.ne'])).sub_const (1 / 4 : ℝ)).fun_add
      (hB.fun_div (hA.const_mul 12) (by norm_num))
  rw [hd.deriv]; field_simp [hα.ne']; ring

/-- Explicit first $x$-derivative at $x = 0$ of `coneCoeff α β 3`. -/
theorem coneCoeffDerivZero_one_three (α β : ℝ) :
    coneCoeffDerivZero α β 3 1 = (1 - β) / 24 := by
  have hev : coneCoeff α β 3 = fun x ↦ (1 + x - (α + β * x)) / 24 := funext (coneCoeff_three α β)
  rw [coneCoeffDerivZero, iteratedDeriv_one, hev]
  have hA : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hB : HasDerivAt (fun x : ℝ ↦ α + β * x) β 0 := by
    simpa [id] using (hasDerivAt_const (0 : ℝ) α).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul β)
  rw [((hA.fun_sub hB).div_const 24).deriv]

/-- Explicit first $x$-derivative at $x = 0$ of `coneCoeff α β 4`. -/
theorem coneCoeffDerivZero_one_four {α : ℝ} (hα : 0 < α) (β : ℝ) :
    coneCoeffDerivZero α β 4 1 =
      (β - 3 * α) / (720 * α ^ 2) + (α + β) / 144 + (α ^ 3 - 3 * α ^ 2 * β) / 720 := by
  have hev : coneCoeff α β 4 = fun x ↦
      -((1 + x) ^ 3 / (720 * (α + β * x))) + (1 + x) * (α + β * x) / 144 -
        (α + β * x) ^ 3 / (720 * (1 + x)) := funext (coneCoeff_four α β)
  rw [coneCoeffDerivZero, iteratedDeriv_one, hev]
  have hA : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hB : HasDerivAt (fun x : ℝ ↦ α + β * x) β 0 := by
    simpa [id] using (hasDerivAt_const (0 : ℝ) α).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul β)
  have hA3 : HasDerivAt (fun x : ℝ ↦ (1 + x) ^ 3) 3 0 := by simpa using hA.fun_pow 3
  have hB3 : HasDerivAt (fun x : ℝ ↦ (α + β * x) ^ 3) (3 * α ^ 2 * β) 0 := by
    simpa [mul_comm] using hB.fun_pow 3
  have hd1 : HasDerivAt (fun x : ℝ ↦ -((1 + x) ^ 3 / (720 * (α + β * x))))
      (-((3 * (720 * (α + β * 0)) - (1 + 0) ^ 3 * (720 * β)) / (720 * (α + β * 0)) ^ 2)) 0 :=
    (hA3.fun_div (hB.const_mul 720) (by simp [hα.ne'])).neg
  have hd : HasDerivAt (fun x ↦
        -((1 + x) ^ 3 / (720 * (α + β * x))) + (1 + x) * (α + β * x) / 144 -
          (α + β * x) ^ 3 / (720 * (1 + x)))
      (-((3 * (720 * (α + β * 0)) - (1 + 0) ^ 3 * (720 * β)) / (720 * (α + β * 0)) ^ 2) +
          (1 * (α + β * 0) + (1 + 0) * β) / 144 -
        (3 * α ^ 2 * β * (720 * (1 + 0)) - (α + β * 0) ^ 3 * (720 * 1)) /
          (720 * (1 + 0)) ^ 2) 0 :=
    (hd1.fun_add ((hA.fun_mul hB).div_const 144)).fun_sub
      (hB3.fun_div (hA.const_mul 720) (by norm_num))
  rw [hd.deriv]; field_simp [hα.ne']; ring

/-- Vanishing of `coneCoeffRem α β 3 M x` for all $M \ge 2$, since `coneCoeff α β 3` is affine
in $x$. -/
theorem coneCoeffRem_three_eq_zero (α β : ℝ) {M : ℕ} (hM : 2 ≤ M) (x : ℝ) :
    coneCoeffRem α β 3 M x = 0 := by
  have hev : coneCoeff α β 3 = fun y ↦ (1 + y - (α + β * y)) / 24 :=
    funext (coneCoeff_three α β)
  have hd2 : ∀ m : ℕ, 2 ≤ m → coneCoeffDerivZero α β 3 m = 0 := fun m hm ↦ by
    rcases Nat.exists_eq_add_of_le' hm with ⟨r, rfl⟩
    have hderiv1 : deriv (coneCoeff α β 3) = fun _ : ℝ ↦ (1 - β) / 24 := by
      ext y; rw [hev]
      have hA : HasDerivAt (fun z : ℝ ↦ 1 + z) 1 y := by
        simpa using (hasDerivAt_id y).const_add 1
      have hB : HasDerivAt (fun z : ℝ ↦ α + β * z) β y := by
        simpa [id] using (hasDerivAt_const y α).fun_add ((hasDerivAt_id y).const_mul β)
      exact ((hA.fun_sub hB).div_const 24).deriv
    have hderiv2 : deriv (fun _ : ℝ ↦ (1 - β) / 24) = fun _ : ℝ ↦ 0 := by
      ext y; exact deriv_const y _
    rw [coneCoeffDerivZero, show r + 2 = (r + 1) + 1 by omega, iteratedDeriv_succ', hderiv1,
      iteratedDeriv_succ', hderiv2]
    simp
  have hsum : ∑ m ∈ Finset.range M, coneCoeffDerivZero α β 3 m / (m ! : ℝ) * x ^ m =
      ∑ m ∈ Finset.range 2, coneCoeffDerivZero α β 3 m / (m ! : ℝ) * x ^ m := by
    rw [← Finset.sum_range_add_sum_Ico _ hM]
    refine add_eq_left.mpr (Finset.sum_eq_zero fun m hm ↦ ?_)
    rw [hd2 m (Finset.mem_Ico.mp hm).1]; simp
  rw [coneCoeffRem, hsum, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
    coneCoeffDerivZero_zero, coneCoeffZero_three, Nat.factorial_one, pow_one,
    coneCoeffDerivZero_one_three, coneCoeff_three]; ring

/-- Explicit formula for the first $x$-derivative `coneKernelDerivZero α β 1 t` for $\alpha > 0$
and $t > 0$. -/
theorem coneKernelDerivZero_one {α β t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    coneKernelDerivZero α β 1 t =
      let f := phiMinus t
      let fp := phiMinusDeriv t
      let g := phiPlus (t * α)
      let gp := phiMinusDeriv (t * α) + 1
      ((t * fp - f) * g) / α + (f * (t * β * gp - (β / α) * g)) / α := by
  have hA : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
  have hB : HasDerivAt (fun x : ℝ ↦ α + β * x) β 0 := by
    simpa [id] using (hasDerivAt_const (0 : ℝ) α).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul β)
  have hf : HasDerivAt (fun x : ℝ ↦ phiMinus (t * (1 + x)) / (1 + x))
      (t * phiMinusDeriv t - phiMinus t) 0 := by
    have hphi : HasDerivAt phiMinus (phiMinusDeriv t) (t * (1 + 0)) := by
      simpa using hasDerivAt_phiMinus ht
    have hcomp := hphi.comp 0 (hA.const_mul t)
    change HasDerivAt (fun x ↦ phiMinus (t * (1 + x))) (phiMinusDeriv t * (t * 1)) 0 at hcomp
    convert hcomp.fun_div hA (by norm_num) using 1
    simp; ring
  have hg : HasDerivAt (fun x : ℝ ↦ phiPlus (t * (α + β * x)) / (α + β * x))
      ((t * β * (phiMinusDeriv (t * α) + 1) - (β / α) * phiPlus (t * α)) / α) 0 := by
    have hphi : HasDerivAt phiPlus (phiMinusDeriv (t * α) + 1) (t * (α + β * 0)) := by
      simpa using hasDerivAt_phiPlus (mul_pos ht hα)
    have hcomp := hphi.comp 0 (hB.const_mul t)
    change HasDerivAt (fun x ↦ phiPlus (t * (α + β * x)))
      ((phiMinusDeriv (t * α) + 1) * (t * β)) 0 at hcomp
    convert hcomp.fun_div hB (by simpa using hα.ne') using 1
    simp only [mul_zero, add_zero]; field_simp [hα.ne']
  have heq : (fun x ↦ coneKernel α β t x) =
      fun x ↦ (phiMinus (t * (1 + x)) / (1 + x)) *
        (phiPlus (t * (α + β * x)) / (α + β * x)) := by
    ext x; simp only [coneKernel, div_mul_div_comm]
  rw [coneKernelDerivZero, iteratedDeriv_one, heq, (hf.fun_mul hg).deriv]
  simp only [mul_zero, add_zero, div_one, mul_one]; ring

/-! ### 4. Small-$t$ Uniform Taylor Remainder Bounds -/

private lemma contDiff_iteratedDeriv_top {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (n : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv n f) := by
  rw [show iteratedDeriv n f = fun t ↦ iteratedFDeriv ℝ n f t (fun _ ↦ 1) from
    funext fun _ ↦ iteratedDeriv_eq_iteratedFDeriv]
  let evalCLM : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ ℝ) ℝ (fun _ ↦ 1)
  exact evalCLM.contDiff.comp (hf.iteratedFDeriv_right (m := ⊤) (i := n) (by simp))

private lemma taylorWithinEval_eq_sum {f : ℝ → ℝ} (M : ℕ)
    (hcd : ∀ y ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ M f y) (x : ℝ) :
    taylorWithinEval f M (Icc (0 : ℝ) 1) 0 x =
      ∑ m ∈ Finset.range (M + 1), iteratedDeriv m f 0 / (m ! : ℝ) * x ^ m := by
  rw [taylor_within_apply]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_le : (m : ℕ∞ω) ≤ M := by exact_mod_cast Finset.mem_range_succ_iff.mp hm
  have hcd_m : ContDiffAt ℝ m f 0 := (hcd 0 (left_mem_Icc.mpr zero_le_one)).of_le hm_le
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one) hcd_m
    (left_mem_Icc.mpr zero_le_one), sub_zero, smul_eq_mul]
  ring

private lemma abs_sub_sum_le_of_iteratedDeriv_bound {f : ℝ → ℝ} (N : ℕ)
    (hcd : ∀ y ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ N f y) {B : ℝ} (hB : 0 ≤ B)
    (hder : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv N f t| ≤ B) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      |f t - ∑ k ∈ Finset.range N, iteratedDeriv k f 0 / (k ! : ℝ) * t ^ k| ≤ B * t ^ N := by
  cases N with
  | zero =>
    intro t ht
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, mul_one,
      iteratedDeriv_zero] using hder t ht
  | succ m =>
    intro t ht
    have hcd_on : ContDiffOn ℝ ((m : ℕ∞ω) + 1) f (Icc 0 1) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        show ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) f (Icc 0 1) from
          fun y hy ↦ (hcd y hy).contDiffWithinAt
    have hder_w : ∀ y ∈ Icc (0 : ℝ) 1,
        ‖iteratedDerivWithin (m + 1) f (Icc (0 : ℝ) 1) y‖ ≤ B := fun y hy ↦ by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
        (hcd y hy) hy, Real.norm_eq_abs]
      exact hder y hy
    have htm := taylor_mean_remainder_bound (f := f) (a := 0) (b := 1) (n := m) hcd_on ht hder_w
    rw [taylorWithinEval_eq_sum m (fun y hy ↦ (hcd y hy).of_le (by norm_cast; omega)) t, sub_zero,
      Real.norm_eq_abs] at htm
    have hfac : (1 : ℝ) ≤ (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
    exact htm.trans (div_le_self (mul_nonneg hB (pow_nonneg ht.1 _)) hfac)

/-- Order-$M$ uniform $x$-Taylor remainder bound for `coneCoeffRem` on $[0, 1]$. -/
theorem abs_coneCoeffRem_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (k M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0 : ℝ) 1, |coneCoeffRem α β k M x| ≤ C * x ^ M := by
  have hcd_open : ContDiffOn ℝ ⊤ (coneCoeff α β k) (coneCoeffDomain α β) :=
    contDiffOn_coneCoeff_domain α β k
  have hU := isOpen_coneCoeffDomain α β
  have hsub := Icc_subset_coneCoeffDomain hα hβ
  have hcont : ContinuousOn (fun x ↦ |iteratedDeriv M (coneCoeff α β k) x|) (Icc 0 1) := by
    have hM : ContinuousOn (iteratedDeriv M (coneCoeff α β k)) (coneCoeffDomain α β) := by
      have hcdM : ContDiffOn ℝ ⊤ (iteratedDeriv M (coneCoeff α β k)) (coneCoeffDomain α β) := by
        intro x hx
        have hfd : ContDiffAt ℝ ⊤ (iteratedFDeriv ℝ M (coneCoeff α β k)) x :=
          ((hcd_open.contDiffAt (hU.mem_nhds hx)).iteratedFDeriv_right
            (m := ⊤) (i := M) (by simp))
        let evalCLM : ContinuousMultilinearMap ℝ (fun _ : Fin M ↦ ℝ) ℝ →L[ℝ] ℝ :=
          ContinuousMultilinearMap.apply ℝ (fun _ : Fin M ↦ ℝ) ℝ (fun _ ↦ 1)
        have hcomp := (evalCLM.contDiff.contDiffAt.comp x hfd).contDiffWithinAt
          (s := coneCoeffDomain α β)
        exact hcomp.congr (fun y _ ↦ iteratedDeriv_eq_iteratedFDeriv)
          iteratedDeriv_eq_iteratedFDeriv
      exact hcdM.continuousOn
    exact hM.abs.mono hsub
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcont
  refine ⟨|iteratedDeriv M (coneCoeff α β k) x₀|, abs_nonneg _, fun x hx ↦ ?_⟩
  have hcd_M : ∀ y ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (M : ℕ∞ω) (coneCoeff α β k) y := fun y hy ↦
    (hcd_open.contDiffAt (hU.mem_nhds (hsub hy))).of_le le_top
  exact abs_sub_sum_le_of_iteratedDeriv_bound M hcd_M (abs_nonneg _)
    (fun y hy ↦ hmax hy) x hx

/-- Uniform small-$t$ Taylor remainder bounds for `coneRemZero`, `coneRemDerivZero`, and
`coneRemBoth` on $[0, 1] \times [0, 1]$ for arbitrary truncation orders $N, M \in \mathbb{N}$. -/
theorem abs_coneRem_bounds {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (N M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (0 : ℝ) 1,
      |coneRemZero α N t| ≤ C * t ^ N ∧
      (∀ m ≤ M, |coneRemDerivZero α β N m t| ≤ C * t ^ N) ∧
      |coneRemBoth α β N M t x| ≤ C * t ^ N * x ^ M := by
  have hU := isOpen_coneDomain α β
  have hF : ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ coneKernel α β p.1 p.2) (coneDomain α β) :=
    contDiffOn_coneKernel_domain α β
  have hrect := prod_Icc_subset_coneDomain hα hβ
  have hderiv_each : ∀ m : ℕ, ∃ Cm : ℝ, 0 ≤ Cm ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |coneRemDerivZero α β N m t| ≤ Cm * t ^ N := by
    intro m
    let gm := coneKernelDerivZero α β m
    have hgm : ContDiff ℝ ⊤ gm := contDiff_coneKernelDerivZero hα β m
    have hcont : ContinuousOn (fun t ↦ |iteratedDeriv N gm t|) (Icc 0 1) :=
      ((contDiff_iteratedDeriv_top hgm N).continuous.abs).continuousOn
    obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hcont
    refine ⟨|iteratedDeriv N gm t₀|, abs_nonneg _, fun t ht ↦ ?_⟩
    have hsum : ∑ k ∈ Finset.range N, coneCoeffDerivZero α β k m * t ^ k =
        ∑ k ∈ Finset.range N, iteratedDeriv k gm 0 / (k ! : ℝ) * t ^ k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDeriv_coneKernelDerivZero_zero hα β k m]
      have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk]
    rw [coneRemDerivZero, hsum]
    exact abs_sub_sum_le_of_iteratedDeriv_bound N (fun s _ ↦ (hgm.contDiffAt.of_le le_top))
      (abs_nonneg _) (fun s hs ↦ hmax hs) t ht
  choose Cfun hCfun_nn hCfun_bd using hderiv_each
  let C_deriv := ∑ m ∈ Finset.range (M + 1), Cfun m
  have hC_deriv_nn : 0 ≤ C_deriv := Finset.sum_nonneg fun m _ ↦ hCfun_nn m
  let K_NM : ℝ × ℝ → ℝ := fun p ↦
    iteratedDeriv N (fun s ↦ iteratedDeriv M (fun y ↦ coneKernel α β s y) p.2) p.1
  have hK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ |K_NM p|) (Icc 0 1 ×ˢ Icc 0 1) := by
    have hM_cd : ContDiffOn ℝ ⊤
        (fun p : ℝ × ℝ ↦ iteratedDeriv M (fun y ↦ coneKernel α β p.1 y) p.2) (coneDomain α β) :=
      contDiffOn_partial_snd (F := fun q : ℝ × ℝ ↦ coneKernel α β q.1 q.2) hU hF M
    exact ((contDiffOn_partial_fst hU hM_cd N).continuousOn.abs).mono hrect
  obtain ⟨p₀, _, hK_max⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ((nonempty_Icc.mpr zero_le_one).prod (nonempty_Icc.mpr zero_le_one)) hK_cont
  let B_max := |K_NM p₀|
  have hB_nn : 0 ≤ B_max := abs_nonneg _
  refine ⟨C_deriv + B_max, add_nonneg hC_deriv_nn hB_nn, fun t ht x hx ↦ ?_⟩
  have h_deriv_bd : ∀ m ≤ M, |coneRemDerivZero α β N m t| ≤ (C_deriv + B_max) * t ^ N := by
    intro m hm
    have hCm_le : Cfun m ≤ C_deriv :=
      Finset.single_le_sum (fun r _ ↦ hCfun_nn r) (Finset.mem_range_succ_iff.mpr hm)
    calc |coneRemDerivZero α β N m t| ≤ Cfun m * t ^ N := hCfun_bd m t ht
      _ ≤ (C_deriv + B_max) * t ^ N :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht.1 N)
  have h_zero_bd : |coneRemZero α N t| ≤ (C_deriv + B_max) * t ^ N := by
    simpa using h_deriv_bd 0 (Nat.zero_le M)
  let R : ℝ → ℝ := fun y ↦ coneKernel α β t y - ∑ k ∈ Finset.range N, coneCoeff α β k y * t ^ k
  have hR_cd_dom : ContDiffOn ℝ ⊤ R (coneCoeffDomain α β) := by
    have hK_y : ContDiffOn ℝ ⊤ (fun y ↦ coneKernel α β t y) (coneCoeffDomain α β) :=
      hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy ↦ hy
    exact hK_y.sub (ContDiffOn.sum fun k _ ↦
      (contDiffOn_coneCoeff_domain α β k).mul contDiffOn_const)
  have hR_cd_Icc : ∀ y ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ (M : ℕ∞ω) R y := fun y hy ↦
    (hR_cd_dom.contDiffAt ((isOpen_coneCoeffDomain α β).mem_nhds
      (Icc_subset_coneCoeffDomain hα hβ hy))).of_le le_top
  have h0_nhds : coneCoeffDomain α β ∈ 𝓝 (0 : ℝ) :=
    (isOpen_coneCoeffDomain α β).mem_nhds (Icc_subset_coneCoeffDomain hα hβ
      (left_mem_Icc.mpr zero_le_one))
  have hR_0 : ∀ m : ℕ, iteratedDeriv m R 0 =
      coneKernelDerivZero α β m t -
        ∑ k ∈ Finset.range N, coneCoeffDerivZero α β k m * t ^ k := by
    intro m
    have hK_at : ContDiffAt ℝ ⊤ (fun y ↦ coneKernel α β t y) 0 :=
      (hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hy ↦ hy).contDiffAt h0_nhds
    have hc_at : ∀ k : ℕ, ContDiffAt ℝ ⊤ (coneCoeff α β k) 0 := fun k ↦
      (contDiffOn_coneCoeff_domain α β k).contDiffAt h0_nhds
    have hsum_at : ContDiffAt ℝ (m : ℕ∞ω)
        (fun y ↦ ∑ k ∈ Finset.range N, coneCoeff α β k y * t ^ k) 0 :=
      ContDiffAt.sum fun k _ ↦ ((hc_at k).of_le le_top).mul contDiffAt_const
    rw [show R = fun y ↦ coneKernel α β t y -
        ∑ k ∈ Finset.range N, coneCoeff α β k y * t ^ k from rfl,
      iteratedDeriv_fun_sub (hK_at.of_le le_top) hsum_at,
      iteratedDeriv_fun_sum fun k _ ↦ ((hc_at k).of_le le_top).mul contDiffAt_const]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [iteratedDeriv_mul_const_field, coneCoeffDerivZero]
  have hR_eq : coneRemBoth α β N M t x =
      R x - ∑ m ∈ Finset.range M, iteratedDeriv m R 0 / (m ! : ℝ) * x ^ m := by
    have hsum_comm :
        ∑ k ∈ Finset.range N,
          (∑ m ∈ Finset.range M, coneCoeffDerivZero α β k m / (m ! : ℝ) * x ^ m) * t ^ k =
        ∑ m ∈ Finset.range M,
          (∑ k ∈ Finset.range N, coneCoeffDerivZero α β k m * t ^ k) / (m ! : ℝ) * x ^ m := by
      calc ∑ k ∈ Finset.range N,
            (∑ m ∈ Finset.range M, coneCoeffDerivZero α β k m / (m ! : ℝ) * x ^ m) * t ^ k
          = ∑ k ∈ Finset.range N, ∑ m ∈ Finset.range M,
              coneCoeffDerivZero α β k m * t ^ k / (m ! : ℝ) * x ^ m := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ = ∑ m ∈ Finset.range M, ∑ k ∈ Finset.range N,
              coneCoeffDerivZero α β k m * t ^ k / (m ! : ℝ) * x ^ m := Finset.sum_comm
        _ = ∑ m ∈ Finset.range M,
              (∑ k ∈ Finset.range N, coneCoeffDerivZero α β k m * t ^ k) / (m ! : ℝ) * x ^ m := by
            refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [← Finset.sum_mul, ← Finset.sum_div]
    simp only [coneRemBoth, coneKernelRemX, coneCoeffRem]
    simp_rw [hR_0, sub_div, sub_mul, Finset.sum_sub_distrib]
    dsimp only [R]; linarith [hsum_comm]
  have hR_y_bd : ∀ y ∈ Icc (0 : ℝ) 1, |iteratedDeriv M R y| ≤ B_max * t ^ N := by
    intro y hy
    have hcd_Ky : ContDiffOn ℝ ⊤ (fun s ↦ iteratedDeriv M (fun z ↦ coneKernel α β s z) y)
        Set.univ := by
      have hM_cd : ContDiffOn ℝ ⊤
          (fun p : ℝ × ℝ ↦ iteratedDeriv M (fun z ↦ coneKernel α β p.1 z) p.2) (coneDomain α β) :=
        contDiffOn_partial_snd (F := fun q : ℝ × ℝ ↦ coneKernel α β q.1 q.2) hU hF M
      exact hM_cd.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ _ ↦
        Icc_subset_coneCoeffDomain hα hβ hy
    have hHy_deriv : ∀ k : ℕ,
        iteratedDeriv k (fun s ↦ iteratedDeriv M (fun z ↦ coneKernel α β s z) y) 0 =
          (k ! : ℝ) * iteratedDeriv M (coneCoeff α β k) y := fun k ↦ by
      have hp0 : ((0 : ℝ), y) ∈ coneDomain α β := Icc_subset_coneCoeffDomain hα hβ hy
      have hcomm := iteratedDeriv_comm_of_contDiffOn hU hF k M hp0
      have hev : (fun z ↦ iteratedDeriv k (fun s ↦ coneKernel α β s z) 0) =ᶠ[𝓝 y]
          fun z ↦ (k ! : ℝ) * coneCoeff α β k z := by
        filter_upwards [(isOpen_coneCoeffDomain α β).mem_nhds
          (Icc_subset_coneCoeffDomain hα hβ hy)] with z hz
        exact iteratedDeriv_coneKernel_t_zero α β k hz.1 hz.2
      rw [hcomm, hev.iteratedDeriv_eq M, iteratedDeriv_const_mul_field]
    have hy_nhds : coneCoeffDomain α β ∈ 𝓝 y :=
      (isOpen_coneCoeffDomain α β).mem_nhds (Icc_subset_coneCoeffDomain hα hβ hy)
    have hK_at_y : ContDiffAt ℝ (M : ℕ∞ω) (fun z ↦ coneKernel α β t z) y :=
      ((hF.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun _ hz ↦ hz).contDiffAt
        hy_nhds).of_le le_top
    have hc_at_y : ∀ k : ℕ, ContDiffAt ℝ (M : ℕ∞ω) (coneCoeff α β k) y := fun k ↦
      ((contDiffOn_coneCoeff_domain α β k).contDiffAt hy_nhds).of_le le_top
    have hRy_eq : iteratedDeriv M R y =
        iteratedDeriv M (fun z ↦ coneKernel α β t z) y -
          ∑ k ∈ Finset.range N,
            iteratedDeriv k (fun s ↦ iteratedDeriv M (fun z ↦ coneKernel α β s z) y) 0 /
              (k ! : ℝ) * t ^ k := by
      rw [show R = fun z ↦ coneKernel α β t z -
          ∑ k ∈ Finset.range N, coneCoeff α β k z * t ^ k from rfl,
        iteratedDeriv_fun_sub hK_at_y
          (ContDiffAt.sum fun k _ ↦ (hc_at_y k).mul contDiffAt_const),
        iteratedDeriv_fun_sum fun k _ ↦ (hc_at_y k).mul contDiffAt_const]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDeriv_mul_const_field, hHy_deriv k]
      have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk]
    rw [hRy_eq]
    exact abs_sub_sum_le_of_iteratedDeriv_bound N
      (fun s _ ↦ (hcd_Ky.contDiffAt Filter.univ_mem).of_le le_top) hB_nn
      (fun s hs ↦ by
        have hle : |K_NM (s, y)| ≤ B_max := hK_max ⟨hs, hy⟩
        exact hle) t ht
  have hboth_bd : |coneRemBoth α β N M t x| ≤ B_max * t ^ N * x ^ M := by
    rw [hR_eq]
    exact abs_sub_sum_le_of_iteratedDeriv_bound M hR_cd_Icc
      (mul_nonneg hB_nn (pow_nonneg ht.1 N)) hR_y_bd x hx
  have hB_le : B_max * t ^ N * x ^ M ≤ (C_deriv + B_max) * t ^ N * x ^ M :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht.1 N)) (pow_nonneg hx.1 M)
  exact ⟨h_zero_bd, h_deriv_bd, hboth_bd.trans hB_le⟩

/-! ### 5. Large-$t$ Exponential Decay Bounds -/

private noncomputable def invOneSubExp (a b t x : ℝ) : ℝ :=
  (1 - Real.exp (-(t * (a + b * x))))⁻¹

private noncomputable def expRatioExp (a b t x : ℝ) : ℝ :=
  Real.exp (-(t * (a + b * x))) * (1 - Real.exp (-(t * (a + b * x))))⁻¹

private lemma invOneSubExp_pos {a b t x : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 1 ≤ t)
    (hx : 0 ≤ x) : 0 < 1 - Real.exp (-(t * (a + b * x))) := by
  have hu : 0 < t * (a + b * x) := mul_pos (lt_of_lt_of_le zero_lt_one ht)
    (add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le hx))
  linarith [Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)]

private lemma eventuallyEq_expRatioExp_invOneSubExp {a b t x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 1 ≤ t) (hx : x ∈ Icc (0 : ℝ) 1) :
    expRatioExp a b t =ᶠ[𝓝 x] fun y ↦ invOneSubExp a b t y - 1 := by
  let U : Set ℝ := {y : ℝ | -(a / (2 * b)) < y}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_id
  have hxU : x ∈ U := by
    have : 0 < a / (2 * b) := by positivity
    change -(a / (2 * b)) < x
    linarith [hx.1]
  refine Filter.Eventually.mono (hU_open.mem_nhds hxU) fun y hy ↦ ?_
  have hy' : -(a / (2 * b)) < y := hy
  have h1 : -(a / 2) < b * y := by
    have hmul := mul_lt_mul_of_pos_left hy' hb
    linarith [show b * (-(a / (2 * b))) = -(a / 2) by field_simp [hb.ne']]
  have hu : 0 < t * (a + b * y) := mul_pos (lt_of_lt_of_le zero_lt_one ht) (by linarith)
  have hne : 1 - Real.exp (-(t * (a + b * y))) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))).ne'
  simp only [expRatioExp, invOneSubExp]
  field_simp [hne]
  ring

private lemma deriv_invOneSubExp_eq {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 1 ≤ t) :
    ∀ᶠ y in 𝓝ˢ (Icc (0 : ℝ) 1),
      deriv (invOneSubExp a b t) y =
        -(b * t) * (invOneSubExp a b t y * expRatioExp a b t y) := by
  let U : Set ℝ := {y : ℝ | -(a / (2 * b)) < y}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_id
  have hU_sub : Icc (0 : ℝ) 1 ⊆ U := fun y hy ↦ by
    have : 0 < a / (2 * b) := by positivity
    change -(a / (2 * b)) < y
    linarith [hy.1]
  refine Filter.Eventually.mono (hU_open.mem_nhdsSet.mpr hU_sub) fun y hy ↦ ?_
  have hy' : -(a / (2 * b)) < y := hy
  have hy_pos : 0 < a + b * y := by
    have hmul := mul_lt_mul_of_pos_left hy' hb
    linarith [show b * (-(a / (2 * b))) = -(a / 2) by field_simp [hb.ne']]
  have hu : 0 < t * (a + b * y) := mul_pos (lt_of_lt_of_le zero_lt_one ht) hy_pos
  have hne : 1 - Real.exp (-(t * (a + b * y))) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))).ne'
  have hlin : HasDerivAt (fun z : ℝ ↦ -(t * (a + b * z))) (-(b * t)) y := by
    have h0 : HasDerivAt (fun z : ℝ ↦ a + b * z) b y := by
      simpa [id] using (hasDerivAt_const y a).fun_add ((hasDerivAt_id y).const_mul b)
    convert (h0.const_mul t).neg using 1
    ring
  have hexp := (Real.hasDerivAt_exp (-(t * (a + b * y)))).comp y hlin
  change HasDerivAt (fun z : ℝ ↦ Real.exp (-(t * (a + b * z))))
    (Real.exp (-(t * (a + b * y))) * -(b * t)) y at hexp
  have hden := (hasDerivAt_const y (1 : ℝ)).fun_sub hexp
  change deriv (fun z : ℝ ↦ (1 - Real.exp (-(t * (a + b * z))))⁻¹) y = _
  rw [(hden.fun_inv hne).deriv]
  dsimp only [invOneSubExp, expRatioExp]
  field_simp [hne]; ring

private lemma contDiffAt_invOneSubExp_of_mem_Icc {a b t x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 1 ≤ t) (hx : x ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ⊤ (invOneSubExp a b t) x := by
  let U : Set ℝ := {y : ℝ | -(a / (2 * b)) < y}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_id
  have hU_sub : Icc (0 : ℝ) 1 ⊆ U := fun y hy ↦ by
    have : 0 < a / (2 * b) := by positivity
    change -(a / (2 * b)) < y; linarith [hy.1]
  have hden : ContDiff ℝ ⊤ (fun y : ℝ ↦ 1 - Real.exp (-(t * (a + b * y)))) :=
    contDiff_const.sub (contDiff_exp.comp
      (contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_id))).neg)
  refine (hden.contDiffOn.inv fun y hy ↦ ?_).contDiffAt (hU_open.mem_nhds (hU_sub hx))
  have hy' : -(a / (2 * b)) < y := hy
  have h1 : -(a / 2) < b * y := by
    have hmul := mul_lt_mul_of_pos_left hy' hb
    linarith [show b * (-(a / (2 * b))) = -(a / 2) by field_simp [hb.ne']]
  have hu : 0 < t * (a + b * y) := mul_pos (lt_of_lt_of_le zero_lt_one ht) (by linarith)
  exact (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hu))).ne'

private lemma contDiffAt_expRatioExp_of_mem_Icc {a b t x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ht : 1 ≤ t) (hx : x ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ⊤ (expRatioExp a b t) x :=
  ((contDiffAt_invOneSubExp_of_mem_Icc ha hb ht hx).sub
    contDiffAt_const).congr_of_eventuallyEq (eventuallyEq_expRatioExp_invOneSubExp ha hb ht hx)

private lemma abs_leibniz_binom_sum_le {f g : ℕ → ℝ} {A B t : ℝ} (hA : 0 ≤ A) (ht : 0 ≤ t)
    (j : ℕ) (hf : ∀ r ≤ j, |f r| ≤ A * t ^ r) (hg : ∀ r ≤ j, |g r| ≤ B * t ^ r) :
    |∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * f r * g (j - r)| ≤
      (2 : ℝ) ^ j * (A * B) * t ^ j := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ r ∈ Finset.range (j + 1), |(j.choose r : ℝ) * f r * g (j - r)|
      = ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * |f r| * |g (j - r)| := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    _ ≤ ∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) * (A * t ^ r) * (B * t ^ (j - r)) := by
        refine Finset.sum_le_sum fun r hr ↦ ?_
        have hr_le : r ≤ j := Finset.mem_range_succ_iff.mp hr
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hf r hr_le) (Nat.cast_nonneg _))
          (hg (j - r) (Nat.sub_le j r)) (abs_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hA (pow_nonneg ht r)))
    _ = (∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ)) * (A * B * t ^ j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hr_le : r ≤ j := Finset.mem_range_succ_iff.mp hr
        have hp : t ^ r * t ^ (j - r) = t ^ j := by rw [← pow_add, Nat.add_sub_of_le hr_le]
        calc (j.choose r : ℝ) * (A * t ^ r) * (B * t ^ (j - r))
            = (j.choose r : ℝ) * (A * B * (t ^ r * t ^ (j - r))) := by ring
          _ = (j.choose r : ℝ) * (A * B * t ^ j) := by rw [hp]
    _ = (2 : ℝ) ^ j * (A * B) * t ^ j := by
        have hch : (∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ)) = (2 : ℝ) ^ j := by
          exact_mod_cast Nat.sum_range_choose j
        rw [hch]; ring

private lemma abs_iteratedDeriv_invOneSubExp_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ j, ∀ t : ℝ, 1 ≤ t → ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv i (invOneSubExp a b t) x| ≤ C * t ^ i := by
  intro j
  induction j with
  | zero =>
    have hd0 : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
    refine ⟨(1 - Real.exp (-a))⁻¹, by positivity, fun i hi t ht x hx ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    have hpos := invOneSubExp_pos ha hb ht hx.1
    have hbx : 0 ≤ b * x := mul_nonneg hb.le hx.1
    have hle : 1 - Real.exp (-a) ≤ 1 - Real.exp (-(t * (a + b * x))) := by
      have : a ≤ t * (a + b * x) := by nlinarith
      linarith [Real.exp_le_exp.mpr (neg_le_neg this)]
    rw [iteratedDeriv_zero, pow_zero, mul_one, invOneSubExp, abs_of_pos (inv_pos.mpr hpos)]
    exact inv_anti₀ hd0 hle
  | succ j ih =>
    obtain ⟨Cj, hCj_nn, hCj_bd⟩ := ih
    refine ⟨max Cj (b * (2 : ℝ) ^ j * Cj ^ 2), le_max_of_le_left hCj_nn,
      fun i hi t ht x hx ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (Nat.lt_succ_of_le hi)) with hlt | rfl
    · exact (hCj_bd i (Nat.lt_succ_iff.mp hlt) t ht x hx).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) i))
    · have hev : deriv (invOneSubExp a b t) =ᶠ[𝓝 x]
          fun y ↦ -(b * t) * (invOneSubExp a b t y * expRatioExp a b t y) :=
        mem_nhdsSet_iff_forall.mp (deriv_invOneSubExp_eq ha hb ht) x hx
      have hcd1 : ContDiffAt ℝ (j : ℕ∞ω) (invOneSubExp a b t) x :=
        (contDiffAt_invOneSubExp_of_mem_Icc ha hb ht hx).of_le le_top
      have hcd2 : ContDiffAt ℝ (j : ℕ∞ω) (expRatioExp a b t) x :=
        (contDiffAt_expRatioExp_of_mem_Icc ha hb ht hx).of_le le_top
      rw [iteratedDeriv_succ', hev.iteratedDeriv_eq j, iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_mul hcd1 hcd2, abs_mul, abs_neg,
        abs_of_nonneg (mul_nonneg hb.le (by linarith : 0 ≤ t))]
      have hexp_bd : ∀ k ≤ j, |iteratedDeriv k (expRatioExp a b t) x| ≤ Cj * t ^ k := by
        intro k hk
        cases k with
        | zero =>
          have hpos := invOneSubExp_pos ha hb ht hx.1
          have hexp_nn : 0 ≤ expRatioExp a b t x := by dsimp [expRatioExp]; positivity
          have hexp_le : expRatioExp a b t x ≤ invOneSubExp a b t x := by
            dsimp [expRatioExp, invOneSubExp]
            have hbx : 0 ≤ b * x := mul_nonneg hb.le hx.1
            have hu : 0 ≤ t * (a + b * x) := by nlinarith
            exact mul_le_of_le_one_left (inv_nonneg.mpr hpos.le)
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))
          have h0bd := hCj_bd 0 (Nat.zero_le j) t ht x hx
          have hinv_nn : 0 ≤ invOneSubExp a b t x := inv_nonneg.mpr hpos.le
          rw [iteratedDeriv_zero, pow_zero, mul_one, abs_of_nonneg hinv_nn] at h0bd
          rw [iteratedDeriv_zero, pow_zero, mul_one, abs_of_nonneg hexp_nn]
          exact hexp_le.trans h0bd
        | succ k =>
          have hev_e := eventuallyEq_expRatioExp_invOneSubExp ha hb ht hx
          have hsub_d : iteratedDeriv (k + 1) (expRatioExp a b t) x =
              iteratedDeriv (k + 1) (invOneSubExp a b t) x := by
            rw [hev_e.iteratedDeriv_eq (k + 1), iteratedDeriv_fun_sub
              ((contDiffAt_invOneSubExp_of_mem_Icc ha hb ht hx).of_le le_top) contDiffAt_const]
            simp [iteratedDeriv_const]
          rw [hsub_d]; exact hCj_bd (k + 1) hk t ht x hx
      have hsum_le := abs_leibniz_binom_sum_le hCj_nn (by linarith : 0 ≤ t) j
        (fun r hr ↦ hCj_bd r hr t ht x hx) hexp_bd
      calc (b * t) * |∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) *
            iteratedDeriv r (invOneSubExp a b t) x *
            iteratedDeriv (j - r) (expRatioExp a b t) x|
          ≤ (b * t) * ((2 : ℝ) ^ j * (Cj * Cj) * t ^ j) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (b * (2 : ℝ) ^ j * Cj ^ 2) * t ^ (j + 1) := by rw [pow_succ]; ring
        _ ≤ max Cj (b * (2 : ℝ) ^ j * Cj ^ 2) * t ^ (j + 1) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by linarith) _)

private lemma abs_iteratedDeriv_expRatioExp_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ j : ℕ, ∃ D : ℝ, 0 ≤ D ∧ ∀ i ≤ j, ∀ t : ℝ, 1 ≤ t → ∀ x ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv i (expRatioExp a b t) x| ≤ D * t ^ i * Real.exp (-(a * t)) := by
  intro j
  induction j with
  | zero =>
    have hd0 : 0 < 1 - Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
    refine ⟨(1 - Real.exp (-a))⁻¹, by positivity, fun i hi t ht x hx ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    have hpos := invOneSubExp_pos ha hb ht hx.1
    have hbx : 0 ≤ b * x := mul_nonneg hb.le hx.1
    have hle : 1 - Real.exp (-a) ≤ 1 - Real.exp (-(t * (a + b * x))) := by
      have : a ≤ t * (a + b * x) := by nlinarith
      linarith [Real.exp_le_exp.mpr (neg_le_neg this)]
    have hexp_le : Real.exp (-(t * (a + b * x))) ≤ Real.exp (-(a * t)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [iteratedDeriv_zero, pow_zero, mul_one, expRatioExp, abs_of_nonneg (by positivity)]
    calc Real.exp (-(t * (a + b * x))) * (1 - Real.exp (-(t * (a + b * x))))⁻¹
        ≤ Real.exp (-(a * t)) * (1 - Real.exp (-a))⁻¹ :=
          mul_le_mul hexp_le (inv_anti₀ hd0 hle) (inv_nonneg.mpr hpos.le) (Real.exp_pos _).le
      _ = (1 - Real.exp (-a))⁻¹ * Real.exp (-(a * t)) := mul_comm _ _
  | succ j ih =>
    obtain ⟨Dj, hDj_nn, hDj_bd⟩ := ih
    obtain ⟨Cj, hCj_nn, hCj_bd⟩ := abs_iteratedDeriv_invOneSubExp_le ha hb j
    refine ⟨max Dj (b * (2 : ℝ) ^ j * Cj * Dj), le_max_of_le_left hDj_nn,
      fun i hi t ht x hx ↦ ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (Nat.lt_succ_of_le hi)) with hlt | rfl
    · exact (hDj_bd i (Nat.lt_succ_iff.mp hlt) t ht x hx).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (by linarith) i))
          (Real.exp_pos _).le)
    · have hev_e : deriv (expRatioExp a b t) =ᶠ[𝓝 x]
          fun y ↦ -(b * t) * (invOneSubExp a b t y * expRatioExp a b t y) := by
        have hev_i := mem_nhdsSet_iff_forall.mp (deriv_invOneSubExp_eq ha hb ht) x hx
        have hev_eq := eventuallyEq_expRatioExp_invOneSubExp ha hb ht hx
        have hev_d : deriv (expRatioExp a b t) =ᶠ[𝓝 x] deriv (invOneSubExp a b t) := by
          have hsub : deriv (fun y ↦ invOneSubExp a b t y - 1) = deriv (invOneSubExp a b t) := by
            ext y; exact deriv_sub_const 1
          exact hev_eq.deriv.trans (EventuallyEq.of_eq hsub)
        exact hev_d.trans hev_i
      have hcd1 : ContDiffAt ℝ (j : ℕ∞ω) (invOneSubExp a b t) x :=
        (contDiffAt_invOneSubExp_of_mem_Icc ha hb ht hx).of_le le_top
      have hcd2 : ContDiffAt ℝ (j : ℕ∞ω) (expRatioExp a b t) x :=
        (contDiffAt_expRatioExp_of_mem_Icc ha hb ht hx).of_le le_top
      rw [iteratedDeriv_succ', hev_e.iteratedDeriv_eq j, iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_mul hcd1 hcd2, abs_mul, abs_neg,
        abs_of_nonneg (mul_nonneg hb.le (by linarith : 0 ≤ t))]
      have hsum_le := abs_leibniz_binom_sum_le (B := Dj * Real.exp (-(a * t))) hCj_nn
        (by linarith : 0 ≤ t) j (fun r hr ↦ hCj_bd r hr t ht x hx) fun r hr ↦
          (hDj_bd r hr t ht x hx).trans_eq (by ring)
      calc (b * t) * |∑ r ∈ Finset.range (j + 1), (j.choose r : ℝ) *
            iteratedDeriv r (invOneSubExp a b t) x *
            iteratedDeriv (j - r) (expRatioExp a b t) x|
          ≤ (b * t) * ((2 : ℝ) ^ j * (Cj * (Dj * Real.exp (-(a * t)))) * t ^ j) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = (b * (2 : ℝ) ^ j * Cj * Dj) * t ^ (j + 1) * Real.exp (-(a * t)) := by
            rw [pow_succ]; ring
        _ ≤ max Dj (b * (2 : ℝ) ^ j * Cj * Dj) * t ^ (j + 1) * Real.exp (-(a * t)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by linarith) _))
              (Real.exp_pos _).le

private lemma coneKernel_eq_mul_ratios {α β t x : ℝ} (ht : 0 < t)
    (h1x : 0 < 1 + x) (hαβ : 0 < α + β * x) :
    coneKernel α β t x = t ^ 2 * (expRatioExp 1 1 t x * invOneSubExp α β t x) := by
  set u1 : ℝ := t * (1 + x)
  set u2 : ℝ := t * (α + β * x)
  set E1 : ℝ := Real.exp u1
  set E2 : ℝ := Real.exp u2
  have hu1 : u1 ≠ 0 := mul_ne_zero ht.ne' h1x.ne'
  have hu2 : u2 ≠ 0 := mul_ne_zero ht.ne' hαβ.ne'
  have hE1_pos : 0 < E1 := Real.exp_pos u1
  have hE2_pos : 0 < E2 := Real.exp_pos u2
  have hE1_gt : 1 < E1 := Real.one_lt_exp_iff.mpr (mul_pos ht h1x)
  have hE2_gt : 1 < E2 := Real.one_lt_exp_iff.mpr (mul_pos ht hαβ)
  have he1 : E1 - 1 ≠ 0 := (sub_pos.mpr hE1_gt).ne'
  have he2 : E2 - 1 ≠ 0 := (sub_pos.mpr hE2_gt).ne'
  have hn1 : 1 - E1⁻¹ ≠ 0 := by have := inv_lt_one_of_one_lt₀ hE1_gt; linarith
  have hn2 : 1 - E2⁻¹ ≠ 0 := by have := inv_lt_one_of_one_lt₀ hE2_gt; linarith
  have hpm : phiMinus u1 = u1 * expRatioExp 1 1 t x := by
    have h1 : Real.exp (-(t * (1 + 1 * x))) = E1⁻¹ := by
      rw [show t * (1 + 1 * x) = u1 by simp [u1], Real.exp_neg]
    rw [phiMinus_of_ne_zero hu1, expRatioExp, h1]
    change u1 / (E1 - 1) = u1 * (E1⁻¹ * (1 - E1⁻¹)⁻¹)
    field_simp [hE1_pos.ne', he1, hn1]
  have hpp : phiPlus u2 = u2 * invOneSubExp α β t x := by
    rw [phiPlus_def, phiMinus_of_ne_zero hu2, invOneSubExp, Real.exp_neg]
    change u2 / (E2 - 1) + u2 = u2 * (1 - E2⁻¹)⁻¹
    field_simp [hE2_pos.ne', he2, hn2]; ring
  rw [coneKernel, hpm, hpp]
  calc (t * (1 + x) * expRatioExp 1 1 t x) * (t * (α + β * x) * invOneSubExp α β t x) /
        ((1 + x) * (α + β * x))
      = t ^ 2 * (expRatioExp 1 1 t x * invOneSubExp α β t x) *
          (((1 + x) * (α + β * x)) / ((1 + x) * (α + β * x))) := by ring
    _ = t ^ 2 * (expRatioExp 1 1 t x * invOneSubExp α β t x) := by
        rw [div_self (mul_ne_zero h1x.ne' hαβ.ne'), mul_one]

/-- Uniform large-$t$ exponential decay bounds for `coneKernelZero`, `coneKernelDerivZero`, and
`coneKernelRemX` on $[1, \infty) \times [0, 1]$ for arbitrary $x$-Taylor order
$M \in \mathbb{N}$. -/
theorem abs_coneKernel_expDecay {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t → ∀ x ∈ Icc (0 : ℝ) 1,
      |coneKernelZero α t| ≤ C * t ^ (M + 2) * Real.exp (-t) ∧
      (∀ m ≤ M, |coneKernelDerivZero α β m t| ≤ C * t ^ (M + 2) * Real.exp (-t)) ∧
      |coneKernelRemX α β M t x| ≤ C * t ^ (M + 2) * Real.exp (-t) * x ^ M := by
  obtain ⟨D1, hD1_nn, hD1_bd⟩ := abs_iteratedDeriv_expRatioExp_le zero_lt_one zero_lt_one M
  obtain ⟨C2, hC2_nn, hC2_bd⟩ := abs_iteratedDeriv_invOneSubExp_le hα hβ M
  refine ⟨(2 : ℝ) ^ M * D1 * C2, by positivity, fun t ht x hx ↦ ?_⟩
  have hderiv_bd : ∀ m ≤ M, ∀ y ∈ Icc (0 : ℝ) 1,
      |iteratedDeriv m (fun z ↦ coneKernel α β t z) y| ≤
        (2 : ℝ) ^ M * D1 * C2 * t ^ (M + 2) * Real.exp (-t) := by
    intro m hm y hy
    have hev : (fun z ↦ coneKernel α β t z) =ᶠ[𝓝 y]
        fun z ↦ t ^ 2 * (expRatioExp 1 1 t z * invOneSubExp α β t z) := by
      let U : Set ℝ := {z : ℝ | -(min (1 / 2) (α / (2 * β))) < z}
      have hU_open : IsOpen U := isOpen_lt continuous_const continuous_id
      have hyU : y ∈ U := by
        have : 0 < min (1 / 2) (α / (2 * β)) := lt_min (by norm_num) (by positivity)
        change -(min (1 / 2) (α / (2 * β))) < y; linarith [hy.1]
      refine Filter.Eventually.mono (hU_open.mem_nhds hyU) fun z hz ↦ ?_
      have hz' : -(min (1 / 2) (α / (2 * β))) < z := hz
      have h1z : 0 < 1 + z := by linarith [min_le_left (1 / 2) (α / (2 * β))]
      have hαβz : 0 < α + β * z := by
        have hlt : -(α / (2 * β)) < z := by linarith [min_le_right (1 / 2) (α / (2 * β))]
        have hmul := mul_lt_mul_of_pos_left hlt hβ
        linarith [show β * (-(α / (2 * β))) = -(α / 2) by field_simp [hβ.ne']]
      exact coneKernel_eq_mul_ratios (by linarith) h1z hαβz
    have hcd1 : ContDiffAt ℝ (m : ℕ∞ω) (expRatioExp 1 1 t) y :=
      (contDiffAt_expRatioExp_of_mem_Icc zero_lt_one zero_lt_one ht hy).of_le le_top
    have hcd2 : ContDiffAt ℝ (m : ℕ∞ω) (invOneSubExp α β t) y :=
      (contDiffAt_invOneSubExp_of_mem_Icc hα hβ ht hy).of_le le_top
    rw [hev.iteratedDeriv_eq m, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hcd1 hcd2,
      abs_mul, abs_of_nonneg (sq_nonneg t)]
    have hsum_le := abs_leibniz_binom_sum_le
      (mul_nonneg hD1_nn (Real.exp_pos _).le) (by linarith : 0 ≤ t) m
      (fun j hj ↦ (hD1_bd j (hj.trans hm) t ht y hy).trans_eq (by rw [one_mul]; ring))
      (fun j hj ↦ hC2_bd j (hj.trans hm) t ht y hy)
    have h2m : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hm
    have htm : t ^ (m + 2) ≤ t ^ (M + 2) := pow_le_pow_right₀ ht (by omega)
    calc t ^ 2 * |∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
          iteratedDeriv j (expRatioExp 1 1 t) y *
          iteratedDeriv (m - j) (invOneSubExp α β t) y|
        ≤ t ^ 2 * ((2 : ℝ) ^ m * (D1 * Real.exp (-t) * C2) * t ^ m) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg t)
      _ = (2 : ℝ) ^ m * D1 * C2 * t ^ (m + 2) * Real.exp (-t) := by
          rw [add_comm m 2, pow_add]; ring
      _ ≤ (2 : ℝ) ^ M * D1 * C2 * t ^ (M + 2) * Real.exp (-t) := by gcongr
  have h0 : ∀ m ≤ M, |coneKernelDerivZero α β m t| ≤
      (2 : ℝ) ^ M * D1 * C2 * t ^ (M + 2) * Real.exp (-t) := fun m hm ↦
    hderiv_bd m hm 0 ⟨le_rfl, zero_le_one⟩
  have hzero : |coneKernelZero α t| ≤ (2 : ℝ) ^ M * D1 * C2 * t ^ (M + 2) * Real.exp (-t) := by
    simpa only [coneKernelDerivZero_zero] using h0 0 (Nat.zero_le M)
  have hcd_x : ∀ y ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ (M : ℕ∞ω) (fun z ↦ coneKernel α β t z) y := fun y hy ↦ by
    have hK : ContDiffOn ℝ ⊤ (fun z ↦ coneKernel α β t z) (coneCoeffDomain α β) :=
      (contDiffOn_coneKernel_domain α β).comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun z hz ↦ by simpa [coneCoeffDomain] using hz
    exact ((hK.contDiffAt ((isOpen_coneCoeffDomain α β).mem_nhds
      (Icc_subset_coneCoeffDomain hα hβ hy))).of_le le_top)
  have hrem := abs_sub_sum_le_of_iteratedDeriv_bound M hcd_x (by positivity)
    (fun y hy ↦ hderiv_bd M le_rfl y hy) x hx
  exact ⟨hzero, h0, hrem⟩

end PaperLib.NumberTheory
