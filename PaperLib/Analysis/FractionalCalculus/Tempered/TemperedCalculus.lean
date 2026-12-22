module

public import PaperLib.Analysis.FractionalCalculus.Tempered.ImproperScaling
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.Analysis.Fourier.LpSpace

import PaperLib.Analysis.FractionalCalculus.PrabhakarInversion
import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
import PaperLib.Analysis.FractionalCalculus.WeylFourier
import PaperLib.Analysis.Fourier.BochnerPlancherel
import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
import Mathlib.Analysis.Fourier.Convolution
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp

/-!
# Tempered Fractional Calculus Operators on Intervals and $\mathbb{R}$

Develops the Sabzikar–Meerschaert–Chen (2015) / Li–Deng–Xu (2019) tempered fractional calculus
theory on finite intervals and $\mathbb{R}$, supporting general real/Banach-space functions and real
tempering parameter $\lambda \ge 0$ (and $\lambda > 0$ where required for half-line convergence or
Fourier tempering):

1. **Left- and right-sided tempered Riemann–Liouville and Caputo operators** on intervals $[a, b]$
   and half-lines $(x, +\infty)$:
   - `MeasureTheory.temperedIntegralLeft` ($\mathbb{I}_{a+}^{\alpha, \lambda}$),
   - `MeasureTheory.temperedIntegralRight` ($\mathbb{I}_{b-}^{\alpha, \lambda}$),
   - `MeasureTheory.temperedIntegralRightInf` ($\mathbb{I}_{-}^{\alpha, \lambda}$),
   - `MeasureTheory.temperedDerivLeft` ($\mathbb{D}_{a+}^{n, \nu, \lambda}$),
   - `MeasureTheory.temperedDerivRight` ($\mathbb{D}_{b-}^{n, \nu, \lambda}$),
   - `MeasureTheory.temperedDerivRightInf` ($\mathbb{D}_{-}^{n, \nu, \lambda}$),
   - `MeasureTheory.temperedCaputoDerivLeft` (${}^C \mathbb{D}_{a+}^{n, \gamma, \lambda}$),
   - `MeasureTheory.temperedCaputoDerivRight` (${}^C \mathbb{D}_{b-}^{n, \gamma, \lambda}$).
   Includes kernel integral formulas, exponential-conjugation laws, linearity, locality, reflection
   symmetry ($s \mapsto a + b - s$), $\lambda = 0$ reduction, and affine scaling (`0 < c`).
2. **Tempered Leibniz conjugation formulas and Riemann–Liouville / Caputo Taylor defect identities**
   on $[a, b]$ and $\mathbb{R}$, together with left/right boundary vanishing reduction and
   `lambda > 0` / $n \ge 1$ witnesses.
3. **Semigroup laws and tempered left/right fractional inversion** on intervals $[a, b]$ and
   $(x, +\infty)$.
4. **Whole-line tempered fractional operators and Fourier symbols** (`weylTemperedIntegral`,
   `temperedPowerKernel`, `weylTemperedDeriv`) with tempered Fourier multiplier symbols
   $(\lambda + 2\pi i \xi)^{-\alpha}$ and $L^1(\mathbb{R})$ / $H^s(\mathbb{R})$ Sobolev norm
   equivalence (connecting to `PaperLib.RealFracSobolev`), plus non-vacuity and sharpness
   witnesses.

## Main declarations

- `MeasureTheory.temperedIntegralLeft`, `MeasureTheory.temperedIntegralRight`,
  `MeasureTheory.temperedIntegralRightInf`, `MeasureTheory.temperedDerivLeft`,
  `MeasureTheory.temperedDerivRight`, `MeasureTheory.temperedDerivRightInf`,
  `MeasureTheory.temperedCaputoDerivLeft`, `MeasureTheory.temperedCaputoDerivRight`.
- `MeasureTheory.temperedDerivLeft_eq_exp_neg_mul_riemannLiouville`,
  `MeasureTheory.temperedDerivRight_eq_exp_mul_riemannLiouville`,
  `MeasureTheory.temperedDerivRightInf_eq_exp_mul_riemannLiouville`: exponential-conjugation
  theorems reducing tempered operators to untempered Riemann–Liouville operators.
- `MeasureTheory.temperedDerivLeft_eq_temperedCaputoDerivLeft_add_sum`,
  `MeasureTheory.temperedDerivRight_eq_temperedCaputoDerivRight_add_sum`: tempered Taylor
  boundary-defect identities.
- `MeasureTheory.temperedIntegralLeft_comp`, `MeasureTheory.temperedIntegralRight_comp`,
  `MeasureTheory.temperedDerivLeft_temperedIntegralLeft`,
  `MeasureTheory.exists_temperedIntegralLeft_temperedDerivLeft_two`: tempered semigroups and
  inversion.
- `MeasureTheory.weylTemperedIntegral`, `MeasureTheory.weylTemperedDeriv`,
  `MeasureTheory.fourier_weylTemperedIntegral`,
  `MeasureTheory.memSobolev_iff_memLp_tempered_weight_smul_fourier`: whole-line tempered
  fractional operators, Fourier symbols, and Sobolev norm equivalence.

## References

* Sheng Chen, Jie Shen, Li-Lian Wang, *Laguerre Functions and Their Applications to Tempered
  Fractional Differential Equations on Infinite Intervals*, arXiv:1703.04942 (2017) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Convolution ENNReal FourierTransform Real SchwartzMap Topology

namespace MeasureTheory

/-! ### Left- and Right-Sided Tempered Fractional Operators -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided tempered Riemann–Liouville fractional integral on $(a, x)$ with real tempering
parameter $\lambda \in \mathbb{R}$:
$(\mathbb{I}_{a+}^{\alpha, \lambda} f)(x) =
e^{-\lambda x} (I_{a+}^\alpha (t \mapsto e^{\lambda t} f(t)))(x)$. -/
noncomputable def temperedIntegralLeft (α lam a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  Real.exp (-(lam * x)) • riemannLiouvilleIntegral α a (fun t ↦ Real.exp (lam * t) • f t) x

lemma temperedIntegralLeft_def (α lam a : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedIntegralLeft α lam a f x =
      Real.exp (-(lam * x)) • riemannLiouvilleIntegral α a (fun t ↦ Real.exp (lam * t) • f t) x :=
  rfl

/-- Right-sided finite-interval tempered Riemann–Liouville fractional integral on $(x, b)$:
$(\mathbb{I}_{b-}^{\alpha, \lambda} f)(x) =
e^{\lambda x} (I_{b-}^\alpha (t \mapsto e^{-\lambda t} f(t)))(x)$. -/
noncomputable def temperedIntegralRight (α lam b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  Real.exp (lam * x) • riemannLiouvilleIntegralRight α b (fun t ↦ Real.exp (-(lam * t)) • f t) x

lemma temperedIntegralRight_def (α lam b : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedIntegralRight α lam b f x =
      Real.exp (lam * x) •
        riemannLiouvilleIntegralRight α b (fun t ↦ Real.exp (-(lam * t)) • f t) x := rfl

/-- Right-sided improper tempered Riemann–Liouville fractional integral on $(x, +\infty)$:
$(\mathbb{I}_{-}^{\alpha, \lambda} f)(x) =
e^{\lambda x} (I_-^\alpha (t \mapsto e^{-\lambda t} f(t)))(x)$. -/
noncomputable def temperedIntegralRightInf (α lam : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  Real.exp (lam * x) • riemannLiouvilleIntegralRightInf α (fun t ↦ Real.exp (-(lam * t)) • f t) x

lemma temperedIntegralRightInf_def (α lam : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedIntegralRightInf α lam f x =
      Real.exp (lam * x) •
        riemannLiouvilleIntegralRightInf α (fun t ↦ Real.exp (-(lam * t)) • f t) x := rfl

/-- Arbitrary-order left-sided tempered Riemann–Liouville fractional derivative:
$(\mathbb{D}_{a+}^{n, \nu, \lambda} f)(x) =
e^{-\lambda x} (D_{a+}^{n, \nu} (t \mapsto e^{\lambda t} f(t)))(x)$. -/
noncomputable def temperedDerivLeft (n : ℕ) (ν lam a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  Real.exp (-(lam * x)) • riemannLiouvilleDerivOrder n ν a (fun t ↦ Real.exp (lam * t) • f t) x

lemma temperedDerivLeft_def (n : ℕ) (ν lam a : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedDerivLeft n ν lam a f x =
      Real.exp (-(lam * x)) •
        riemannLiouvilleDerivOrder n ν a (fun t ↦ Real.exp (lam * t) • f t) x := rfl

/-- Arbitrary-order right-sided finite-interval tempered Riemann–Liouville fractional derivative:
$(\mathbb{D}_{b-}^{n, \nu, \lambda} f)(x) =
e^{\lambda x} (D_{b-}^{n, \nu} (t \mapsto e^{-\lambda t} f(t)))(x)$. -/
noncomputable def temperedDerivRight (n : ℕ) (ν lam b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  Real.exp (lam * x) •
    riemannLiouvilleDerivRightOrder n ν b (fun t ↦ Real.exp (-(lam * t)) • f t) x

lemma temperedDerivRight_def (n : ℕ) (ν lam b : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedDerivRight n ν lam b f x =
      Real.exp (lam * x) •
        riemannLiouvilleDerivRightOrder n ν b (fun t ↦ Real.exp (-(lam * t)) • f t) x := rfl

/-- Arbitrary-order right-sided improper tempered Riemann–Liouville fractional derivative on
$(x, +\infty)$:
$(\mathbb{D}_{-}^{n, \nu, \lambda} f)(x) =
e^{\lambda x} (D_-^{n, \nu} (t \mapsto e^{-\lambda t} f(t)))(x)$. -/
noncomputable def temperedDerivRightInf (n : ℕ) (ν lam : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  Real.exp (lam * x) •
    riemannLiouvilleDerivRightInfOrder n ν (fun t ↦ Real.exp (-(lam * t)) • f t) x

lemma temperedDerivRightInf_def (n : ℕ) (ν lam : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedDerivRightInf n ν lam f x =
      Real.exp (lam * x) •
        riemannLiouvilleDerivRightInfOrder n ν (fun t ↦ Real.exp (-(lam * t)) • f t) x := rfl

/-- Arbitrary-order left-sided tempered Caputo fractional derivative:
$({}^C \mathbb{D}_{a+}^{n, \gamma, \lambda} f)(x) =
e^{-\lambda x} ({}^C D_{a+}^{n, \gamma} (t \mapsto e^{\lambda t} f(t)))(x)$. -/
noncomputable def temperedCaputoDerivLeft (n : ℕ) (γ lam a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  Real.exp (-(lam * x)) • caputoDerivOrder n γ a (fun t ↦ Real.exp (lam * t) • f t) x

lemma temperedCaputoDerivLeft_def (n : ℕ) (γ lam a : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedCaputoDerivLeft n γ lam a f x =
      Real.exp (-(lam * x)) • caputoDerivOrder n γ a (fun t ↦ Real.exp (lam * t) • f t) x := rfl

/-- Arbitrary-order right-sided finite-interval tempered Caputo fractional derivative:
$({}^C \mathbb{D}_{b-}^{n, \gamma, \lambda} f)(x) =
e^{\lambda x} ({}^C D_{b-}^{n, \gamma} (t \mapsto e^{-\lambda t} f(t)))(x)$. -/
noncomputable def temperedCaputoDerivRight (n : ℕ) (γ lam b : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  Real.exp (lam * x) • caputoDerivRightOrder n γ b (fun t ↦ Real.exp (-(lam * t)) • f t) x

lemma temperedCaputoDerivRight_def (n : ℕ) (γ lam b : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedCaputoDerivRight n γ lam b f x =
      Real.exp (lam * x) •
        caputoDerivRightOrder n γ b (fun t ↦ Real.exp (-(lam * t)) • f t) x := rfl

end Definitions

/-! ### Kernel Integral Representations, Conjugation, Reflection, and Basic API -/

section BasicAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Kernel integral formula for `temperedIntegralLeft`:
$(\mathbb{I}_{a+}^{\alpha, \lambda} f)(x) =
\int_{(a, x)} \frac{(x - t)^{\alpha - 1}}{\Gamma(\alpha)} e^{-\lambda (x - t)} f(t)\,\mathrm{d}t$.
-/
theorem temperedIntegralLeft_eq_integral (α lam a : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedIntegralLeft α lam a f x =
      ∫ t in Ioo a x,
        (((x - t) ^ (α - 1) / Real.Gamma α) * Real.exp (-(lam * (x - t)))) • f t := by
  rw [temperedIntegralLeft_def, riemannLiouvilleIntegral_def, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [smul_smul, smul_smul, mul_sub, neg_sub, Real.exp_sub, div_eq_mul_inv, Real.exp_neg]
  congr 1
  ring

/-- Kernel integral formula for `temperedIntegralRight`:
$(\mathbb{I}_{b-}^{\alpha, \lambda} f)(x) =
\int_{(x, b)} \frac{(t - x)^{\alpha - 1}}{\Gamma(\alpha)} e^{-\lambda (t - x)} f(t)\,\mathrm{d}t$.
-/
theorem temperedIntegralRight_eq_integral (α lam b : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedIntegralRight α lam b f x =
      ∫ t in Ioo x b,
        (((t - x) ^ (α - 1) / Real.Gamma α) * Real.exp (-(lam * (t - x)))) • f t := by
  rw [temperedIntegralRight_def, riemannLiouvilleIntegralRight_def, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [smul_smul, smul_smul, mul_sub, neg_sub, Real.exp_sub, div_eq_mul_inv, Real.exp_neg]
  congr 1
  ring

/-- Kernel integral formula for `temperedIntegralRightInf`:
$(\mathbb{I}_{-}^{\alpha, \lambda} f)(x) =
\int_{(x, \infty)} \frac{(t - x)^{\alpha - 1}}{\Gamma(\alpha)}
e^{-\lambda (t - x)} f(t)\,\mathrm{d}t$. -/
theorem temperedIntegralRightInf_eq_integral (α lam : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedIntegralRightInf α lam f x =
      ∫ t in Ioi x,
        (((t - x) ^ (α - 1) / Real.Gamma α) * Real.exp (-(lam * (t - x)))) • f t := by
  rw [temperedIntegralRightInf_def, riemannLiouvilleIntegralRightInf_def, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [smul_smul, smul_smul, mul_sub, neg_sub, Real.exp_sub, div_eq_mul_inv, Real.exp_neg]
  congr 1
  ring

/-- Reduction at $\lambda = 0$ for all eight tempered operators. -/
@[simp, grind =] theorem temperedIntegralLeft_zero_lam (α a : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedIntegralLeft α 0 a f x = riemannLiouvilleIntegral α a f x := by
  simp [temperedIntegralLeft_def]

@[simp, grind =] theorem temperedIntegralRight_zero_lam (α b : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedIntegralRight α 0 b f x = riemannLiouvilleIntegralRight α b f x := by
  simp [temperedIntegralRight_def]

@[simp, grind =] theorem temperedIntegralRightInf_zero_lam (α : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedIntegralRightInf α 0 f x = riemannLiouvilleIntegralRightInf α f x := by
  simp [temperedIntegralRightInf_def]

@[simp, grind =] theorem temperedDerivLeft_zero_lam (n : ℕ) (ν a : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedDerivLeft n ν 0 a f x = riemannLiouvilleDerivOrder n ν a f x := by
  simp [temperedDerivLeft_def]

@[simp, grind =] theorem temperedDerivRight_zero_lam (n : ℕ) (ν b : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedDerivRight n ν 0 b f x = riemannLiouvilleDerivRightOrder n ν b f x := by
  simp [temperedDerivRight_def]

@[simp, grind =] theorem temperedDerivRightInf_zero_lam (n : ℕ) (ν : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedDerivRightInf n ν 0 f x = riemannLiouvilleDerivRightInfOrder n ν f x := by
  simp [temperedDerivRightInf_def]

@[simp, grind =] theorem temperedCaputoDerivLeft_zero_lam (n : ℕ) (γ a : ℝ) (f : ℝ → E)
    (x : ℝ) :
    temperedCaputoDerivLeft n γ 0 a f x = caputoDerivOrder n γ a f x := by
  simp [temperedCaputoDerivLeft_def]

@[simp, grind =] theorem temperedCaputoDerivRight_zero_lam (n : ℕ) (γ b : ℝ) (f : ℝ → E)
    (x : ℝ) :
    temperedCaputoDerivRight n γ 0 b f x = caputoDerivRightOrder n γ b f x := by
  simp [temperedCaputoDerivRight_def]

/-- Boundary / support vanishing for left- and right-sided tempered integrals. -/
@[grind =] theorem temperedIntegralLeft_of_le {α lam a x : ℝ} (h : x ≤ a) (f : ℝ → E) :
    temperedIntegralLeft α lam a f x = 0 := by
  rw [temperedIntegralLeft_def, riemannLiouvilleIntegral_of_le h, smul_zero]

@[simp, grind =] theorem temperedIntegralLeft_same (α lam a : ℝ) (f : ℝ → E) :
    temperedIntegralLeft α lam a f a = 0 := temperedIntegralLeft_of_le le_rfl f

@[grind =] theorem temperedIntegralRight_of_le {α lam b x : ℝ} (h : b ≤ x) (f : ℝ → E) :
    temperedIntegralRight α lam b f x = 0 := by
  rw [temperedIntegralRight_def, riemannLiouvilleIntegralRight_of_le h, smul_zero]

@[simp, grind =] theorem temperedIntegralRight_same (α lam b : ℝ) (f : ℝ → E) :
    temperedIntegralRight α lam b f b = 0 := temperedIntegralRight_of_le le_rfl f

/-- Zero and scalar-homogeneity rules. -/
@[simp, grind =] theorem temperedIntegralLeft_zero (α lam a x : ℝ) :
    temperedIntegralLeft α lam a (0 : ℝ → E) x = 0 := by
  rw [temperedIntegralLeft_def, show (fun t : ℝ ↦ Real.exp (lam * t) • (0 : ℝ → E) t) = 0 from
    funext fun _ ↦ smul_zero _, riemannLiouvilleIntegral_zero, smul_zero]

@[simp, grind =] theorem temperedIntegralRight_zero (α lam b x : ℝ) :
    temperedIntegralRight α lam b (0 : ℝ → E) x = 0 := by
  rw [temperedIntegralRight_def, show (fun t : ℝ ↦ Real.exp (-(lam * t)) • (0 : ℝ → E) t) = 0 from
    funext fun _ ↦ smul_zero _, riemannLiouvilleIntegralRight_zero, smul_zero]

@[simp, grind =] theorem temperedIntegralRightInf_zero (α lam x : ℝ) :
    temperedIntegralRightInf α lam (0 : ℝ → E) x = 0 := by
  rw [temperedIntegralRightInf_def,
    show (fun t : ℝ ↦ Real.exp (-(lam * t)) • (0 : ℝ → E) t) = 0 from
      funext fun _ ↦ smul_zero _, riemannLiouvilleIntegralRightInf_zero, smul_zero]

@[simp, grind =] theorem temperedDerivLeft_zero (n : ℕ) (ν lam a x : ℝ) :
    temperedDerivLeft n ν lam a (0 : ℝ → E) x = 0 := by
  rw [temperedDerivLeft_def, show (fun t : ℝ ↦ Real.exp (lam * t) • (0 : ℝ → E) t) = 0 from
    funext fun _ ↦ smul_zero _, riemannLiouvilleDerivOrder_zero_fun, smul_zero]

@[simp, grind =] theorem temperedDerivRight_zero (n : ℕ) (ν lam b x : ℝ) :
    temperedDerivRight n ν lam b (0 : ℝ → E) x = 0 := by
  rw [temperedDerivRight_def, show (fun t : ℝ ↦ Real.exp (-(lam * t)) • (0 : ℝ → E) t) = 0 from
    funext fun _ ↦ smul_zero _, riemannLiouvilleDerivRightOrder_zero_fun, smul_zero]

@[simp, grind =] theorem temperedDerivRightInf_zero (n : ℕ) (ν lam x : ℝ) :
    temperedDerivRightInf n ν lam (0 : ℝ → E) x = 0 := by
  rw [temperedDerivRightInf_def,
    show (fun t : ℝ ↦ Real.exp (-(lam * t)) • (0 : ℝ → E) t) = 0 from
      funext fun _ ↦ smul_zero _, riemannLiouvilleDerivRightInfOrder_zero, smul_zero]

@[simp, grind =] theorem temperedCaputoDerivLeft_zero (n : ℕ) (γ lam a x : ℝ) :
    temperedCaputoDerivLeft n γ lam a (0 : ℝ → E) x = 0 := by
  rw [temperedCaputoDerivLeft_def, show (fun t : ℝ ↦ Real.exp (lam * t) • (0 : ℝ → E) t) = 0 from
    funext fun _ ↦ smul_zero _, caputoDerivOrder_zero, smul_zero]

@[simp, grind =] theorem temperedCaputoDerivRight_zero (n : ℕ) (γ lam b x : ℝ) :
    temperedCaputoDerivRight n γ lam b (0 : ℝ → E) x = 0 := by
  rw [temperedCaputoDerivRight_def,
    show (fun t : ℝ ↦ Real.exp (-(lam * t)) • (0 : ℝ → E) t) = 0 from
      funext fun _ ↦ smul_zero _, caputoDerivRightOrder_zero, smul_zero]

@[simp, grind =] theorem temperedIntegralLeft_smul (α lam a c : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedIntegralLeft α lam a (c • f) x = c • temperedIntegralLeft α lam a f x := by
  rw [temperedIntegralLeft_def, temperedIntegralLeft_def,
    show (fun t ↦ Real.exp (lam * t) • (c • f) t) =
      c • fun t ↦ Real.exp (lam * t) • f t from funext fun t ↦ smul_comm _ c _,
    riemannLiouvilleIntegral_const_smul, smul_comm]

@[simp, grind =] theorem temperedIntegralRight_smul (α lam b c : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedIntegralRight α lam b (c • f) x = c • temperedIntegralRight α lam b f x := by
  rw [temperedIntegralRight_def, temperedIntegralRight_def,
    show (fun t ↦ Real.exp (-(lam * t)) • (c • f) t) =
      c • fun t ↦ Real.exp (-(lam * t)) • f t from funext fun t ↦ smul_comm _ c _,
    riemannLiouvilleIntegralRight_smul, smul_comm]

@[simp, grind =] theorem temperedIntegralRightInf_smul (α lam c : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedIntegralRightInf α lam (c • f) x = c • temperedIntegralRightInf α lam f x := by
  rw [temperedIntegralRightInf_def, temperedIntegralRightInf_def,
    show (fun t ↦ Real.exp (-(lam * t)) • (c • f) t) =
      c • fun t ↦ Real.exp (-(lam * t)) • f t from funext fun t ↦ smul_comm _ c _,
    riemannLiouvilleIntegralRightInf_const_smul, smul_comm]

@[simp, grind =] theorem temperedDerivLeft_smul (n : ℕ) (ν lam a c : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedDerivLeft n ν lam a (c • f) x = c • temperedDerivLeft n ν lam a f x := by
  rw [temperedDerivLeft_def, temperedDerivLeft_def,
    show (fun t ↦ Real.exp (lam * t) • (c • f) t) =
      c • fun t ↦ Real.exp (lam * t) • f t from funext fun t ↦ smul_comm _ c _,
    riemannLiouvilleDerivOrder_smul, smul_comm]

@[simp, grind =] theorem temperedDerivRight_smul (n : ℕ) (ν lam b c : ℝ) (f : ℝ → E)
    (x : ℝ) :
    temperedDerivRight n ν lam b (c • f) x = c • temperedDerivRight n ν lam b f x := by
  rw [temperedDerivRight_def, temperedDerivRight_def,
    show (fun t ↦ Real.exp (-(lam * t)) • (c • f) t) =
      c • fun t ↦ Real.exp (-(lam * t)) • f t from funext fun t ↦ smul_comm _ c _,
    riemannLiouvilleDerivRightOrder_smul, smul_comm]

@[simp, grind =] theorem temperedDerivRightInf_smul (n : ℕ) (ν lam c : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedDerivRightInf n ν lam (c • f) x = c • temperedDerivRightInf n ν lam f x := by
  rw [temperedDerivRightInf_def, temperedDerivRightInf_def,
    show (fun t ↦ Real.exp (-(lam * t)) • (c • f) t) =
      c • fun t ↦ Real.exp (-(lam * t)) • f t from funext fun t ↦ smul_comm _ c _,
    riemannLiouvilleDerivRightInfOrder_const_smul, smul_comm]

@[simp, grind =] theorem temperedCaputoDerivLeft_smul (n : ℕ) (γ lam a c : ℝ) (f : ℝ → E)
    (x : ℝ) :
    temperedCaputoDerivLeft n γ lam a (c • f) x = c • temperedCaputoDerivLeft n γ lam a f x := by
  rw [temperedCaputoDerivLeft_def, temperedCaputoDerivLeft_def,
    show (fun t ↦ Real.exp (lam * t) • (c • f) t) =
      c • fun t ↦ Real.exp (lam * t) • f t from funext fun t ↦ smul_comm _ c _,
    caputoDerivOrder_const_smul, smul_comm]

@[simp, grind =] theorem temperedCaputoDerivRight_smul (n : ℕ) (γ lam b c : ℝ) (f : ℝ → E)
    (x : ℝ) :
    temperedCaputoDerivRight n γ lam b (c • f) x = c • temperedCaputoDerivRight n γ lam b f x := by
  rw [temperedCaputoDerivRight_def, temperedCaputoDerivRight_def,
    show (fun t ↦ Real.exp (-(lam * t)) • (c • f) t) =
      c • fun t ↦ Real.exp (-(lam * t)) • f t from funext fun t ↦ smul_comm _ c _,
    caputoDerivRightOrder_smul, smul_comm]

/-- Exponential-conjugation identities linking `tempered*` back to untempered operators. -/
theorem temperedDerivLeft_eq_exp_neg_mul_riemannLiouville (n : ℕ) (ν lam a : ℝ) (f : ℝ → E) :
    (fun x ↦ Real.exp (lam * x) • temperedDerivLeft n ν lam a f x) =
      riemannLiouvilleDerivOrder n ν a (fun t ↦ Real.exp (lam * t) • f t) := by
  ext x
  rw [temperedDerivLeft_def, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem temperedDerivRight_eq_exp_mul_riemannLiouville (n : ℕ) (ν lam b : ℝ) (f : ℝ → E) :
    (fun x ↦ Real.exp (-(lam * x)) • temperedDerivRight n ν lam b f x) =
      riemannLiouvilleDerivRightOrder n ν b (fun t ↦ Real.exp (-(lam * t)) • f t) := by
  ext x
  rw [temperedDerivRight_def, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

theorem temperedDerivRightInf_eq_exp_mul_riemannLiouville (n : ℕ) (ν lam : ℝ) (f : ℝ → E) :
    (fun x ↦ Real.exp (-(lam * x)) • temperedDerivRightInf n ν lam f x) =
      riemannLiouvilleDerivRightInfOrder n ν (fun t ↦ Real.exp (-(lam * t)) • f t) := by
  ext x
  rw [temperedDerivRightInf_def, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

private lemma exp_neg_comp_sub_smul (lam a b : ℝ) (f : ℝ → E) :
    (fun s : ℝ ↦ Real.exp (-(lam * (a + b - s))) • f (a + b - s)) =
      (Real.exp (-(lam * (a + b)))) • fun s : ℝ ↦ Real.exp (lam * s) • f (a + b - s) := by
  ext s
  change Real.exp (-(lam * (a + b - s))) • f (a + b - s) =
    Real.exp (-(lam * (a + b))) • (Real.exp (lam * s) • f (a + b - s))
  rw [smul_smul, ← Real.exp_add]
  congr 2; ring

/-- **Reflection symmetries** via $s \mapsto a + b - s$ on $[a, b]$. -/
theorem temperedIntegralRight_eq_left_comp_sub (α lam a b : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedIntegralRight α lam b f x =
      temperedIntegralLeft α lam a (fun s ↦ f (a + b - s)) (a + b - x) := by
  rw [temperedIntegralRight_def, temperedIntegralLeft_def,
    riemannLiouvilleIntegralRight_eq_left_comp_sub α a b _ x, exp_neg_comp_sub_smul,
    riemannLiouvilleIntegral_const_smul, smul_smul]
  congr 1; rw [← Real.exp_add]; congr 1; ring

theorem temperedDerivRight_eq_left_comp_sub (n : ℕ) (ν lam a b : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedDerivRight n ν lam b f x =
      temperedDerivLeft n ν lam a (fun s ↦ f (a + b - s)) (a + b - x) := by
  rw [temperedDerivRight_def, temperedDerivLeft_def,
    riemannLiouvilleDerivRightOrder_eq_left_comp_sub n ν a b _ x, exp_neg_comp_sub_smul,
    riemannLiouvilleDerivOrder_smul, smul_smul]
  congr 1; rw [← Real.exp_add]; congr 1; ring

theorem temperedCaputoDerivRight_eq_left_comp_sub (n : ℕ) (γ lam a b : ℝ) (f : ℝ → E) (x : ℝ) :
    temperedCaputoDerivRight n γ lam b f x =
      temperedCaputoDerivLeft n γ lam a (fun s ↦ f (a + b - s)) (a + b - x) := by
  rw [temperedCaputoDerivRight_def, temperedCaputoDerivLeft_def,
    caputoDerivRightOrder_eq_left_comp_sub n γ a b _ x, exp_neg_comp_sub_smul,
    caputoDerivOrder_const_smul, smul_smul]
  congr 1; rw [← Real.exp_add]; congr 1; ring

/-- **Tempering–rescaling laws** (`t ↦ f (c * t)`, `c > 0`): rescaling rescales the tempering
parameter from `lam` to `lam / c`. -/
theorem temperedIntegralLeft_comp_mul {α lam a x c : ℝ} (hc : 0 < c) (f : ℝ → E) :
    temperedIntegralLeft α lam a (fun t ↦ f (c * t)) x =
      c ^ (-α) • temperedIntegralLeft α (lam / c) (c * a) f (c * x) := by
  rw [temperedIntegralLeft_def, temperedIntegralLeft_def]
  have heq : (fun t : ℝ ↦ Real.exp (lam * t) • f (c * t)) =
      fun t : ℝ ↦ (fun u ↦ Real.exp ((lam / c) * u) • f u) (c * t) := by
    ext t; dsimp only; rw [show (lam / c) * (c * t) = lam * t by field_simp [hc.ne']]
  rw [heq, riemannLiouvilleIntegral_comp_mul hc (fun u ↦ Real.exp ((lam / c) * u) • f u),
    smul_smul, smul_smul, mul_comm (Real.exp _),
    show lam / c * (c * x) = lam * x by field_simp [hc.ne']]

theorem temperedIntegralRight_comp_mul {α lam b x c : ℝ} (hc : 0 < c) (f : ℝ → E) :
    temperedIntegralRight α lam b (fun t ↦ f (c * t)) x =
      c ^ (-α) • temperedIntegralRight α (lam / c) (c * b) f (c * x) := by
  rw [temperedIntegralRight_def, temperedIntegralRight_def]
  have heq : (fun t : ℝ ↦ Real.exp (-(lam * t)) • f (c * t)) =
      fun t : ℝ ↦ (fun u ↦ Real.exp (-((lam / c) * u)) • f u) (c * t) := by
    ext t; dsimp only; rw [show (lam / c) * (c * t) = lam * t by field_simp [hc.ne']]
  rw [heq, riemannLiouvilleIntegralRight_comp_mul hc (fun u ↦ Real.exp (-((lam / c) * u)) • f u),
    smul_smul, smul_smul, mul_comm (Real.exp _),
    show lam / c * (c * x) = lam * x by field_simp [hc.ne']]

theorem temperedIntegralRightInf_comp_mul {α lam x c : ℝ} (hc : 0 < c) (f : ℝ → E) :
    temperedIntegralRightInf α lam (fun t ↦ f (c * t)) x =
      c ^ (-α) • temperedIntegralRightInf α (lam / c) f (c * x) := by
  rw [temperedIntegralRightInf_def, temperedIntegralRightInf_def]
  have heq : (fun t : ℝ ↦ Real.exp (-(lam * t)) • f (c * t)) =
      fun t : ℝ ↦ (fun u ↦ Real.exp (-((lam / c) * u)) • f u) (c * t) := by
    ext t; dsimp only; rw [show (lam / c) * (c * t) = lam * t by field_simp [hc.ne']]
  rw [heq, riemannLiouvilleIntegralRightInf_comp_mul hc (fun u ↦ Real.exp (-((lam / c) * u)) • f u),
    smul_smul, smul_smul, mul_comm (Real.exp _),
    show lam / c * (c * x) = lam * x by field_simp [hc.ne']]

theorem temperedDerivLeft_comp_mul {n : ℕ} {ν lam a x c : ℝ} (hc : 0 < c) (f : ℝ → E) :
    temperedDerivLeft n ν lam a (fun t ↦ f (c * t)) x =
      c ^ ν • temperedDerivLeft n ν (lam / c) (c * a) f (c * x) := by
  rw [temperedDerivLeft_def, temperedDerivLeft_def]
  have heq : (fun t : ℝ ↦ Real.exp (lam * t) • f (c * t)) =
      fun t : ℝ ↦ (fun u ↦ Real.exp ((lam / c) * u) • f u) (c * t) := by
    ext t; dsimp only; rw [show (lam / c) * (c * t) = lam * t by field_simp [hc.ne']]
  rw [heq, riemannLiouvilleDerivOrder_comp_mul hc (fun u ↦ Real.exp ((lam / c) * u) • f u),
    smul_smul, smul_smul, mul_comm (Real.exp _),
    show lam / c * (c * x) = lam * x by field_simp [hc.ne']]

theorem temperedDerivRight_comp_mul {n : ℕ} {ν lam b x c : ℝ} (hc : 0 < c) (f : ℝ → E) :
    temperedDerivRight n ν lam b (fun t ↦ f (c * t)) x =
      c ^ ν • temperedDerivRight n ν (lam / c) (c * b) f (c * x) := by
  rw [temperedDerivRight_def, temperedDerivRight_def]
  have heq : (fun t : ℝ ↦ Real.exp (-(lam * t)) • f (c * t)) =
      fun t : ℝ ↦ (fun u ↦ Real.exp (-((lam / c) * u)) • f u) (c * t) := by
    ext t; dsimp only; rw [show (lam / c) * (c * t) = lam * t by field_simp [hc.ne']]
  rw [heq, riemannLiouvilleDerivRightOrder_comp_mul hc (fun u ↦ Real.exp (-((lam / c) * u)) • f u),
    smul_smul, smul_smul, mul_comm (Real.exp _),
    show lam / c * (c * x) = lam * x by field_simp [hc.ne']]

theorem temperedCaputoDerivLeft_comp_mul {n : ℕ} {γ lam a x c : ℝ} (hc : 0 < c) (f : ℝ → E) :
    temperedCaputoDerivLeft n γ lam a (fun t ↦ f (c * t)) x =
      c ^ γ • temperedCaputoDerivLeft n γ (lam / c) (c * a) f (c * x) := by
  rw [temperedCaputoDerivLeft_def, temperedCaputoDerivLeft_def]
  have heq : (fun t : ℝ ↦ Real.exp (lam * t) • f (c * t)) =
      fun t : ℝ ↦ (fun u ↦ Real.exp ((lam / c) * u) • f u) (c * t) := by
    ext t; dsimp only; rw [show (lam / c) * (c * t) = lam * t by field_simp [hc.ne']]
  rw [heq, caputoDerivOrder_comp_mul hc (fun u ↦ Real.exp ((lam / c) * u) • f u),
    smul_smul, smul_smul, mul_comm (Real.exp _)]
  congr 2; field_simp [hc.ne']

theorem temperedCaputoDerivRight_comp_mul {n : ℕ} {γ lam b x c : ℝ} (hc : 0 < c) (f : ℝ → E) :
    temperedCaputoDerivRight n γ lam b (fun t ↦ f (c * t)) x =
      c ^ γ • temperedCaputoDerivRight n γ (lam / c) (c * b) f (c * x) := by
  rw [temperedCaputoDerivRight_def, temperedCaputoDerivRight_def]
  have heq : (fun t : ℝ ↦ Real.exp (-(lam * t)) • f (c * t)) =
      fun t : ℝ ↦ (fun u ↦ Real.exp (-((lam / c) * u)) • f u) (c * t) := by
    ext t; dsimp only; rw [show (lam / c) * (c * t) = lam * t by field_simp [hc.ne']]
  rw [heq, caputoDerivRightOrder_comp_mul hc (fun u ↦ Real.exp (-((lam / c) * u)) • f u),
    smul_smul, smul_smul, mul_comm (Real.exp _)]
  congr 2; field_simp [hc.ne']

end BasicAPI

/-! ### Tempered Leibniz Rules and Boundary-Defect Taylor Identities -/

section LeibnizAndBoundaryDefect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasDerivAt_exp_mul_smul {lam : ℝ} {f : ℝ → E} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t) • f t)
      (Real.exp (lam * x) • (deriv f x + lam • f x)) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (lam * t)) (lam * Real.exp (lam * x)) x := by
    simpa [mul_comm, mul_one] using ((hasDerivAt_id' x).const_mul lam).exp
  have hsm := hexp.smul hf.hasDerivAt
  convert hsm using 1
  rw [smul_add, smul_smul, mul_comm (Real.exp _)]

/-- **Exponential Leibniz formula**: for any $n \in \mathbb{N}$ and $f \in C^n$ near $x$,
$\frac{\mathrm{d}^n}{\mathrm{d}x^n}(e^{\lambda t} f(t)) =
e^{\lambda x} \sum_{k = 0}^n \binom{n}{k} \lambda^{n - k} f^{(k)}(x)$. -/
theorem iteratedDeriv_exp_mul_smul (n : ℕ) (lam : ℝ) {f : ℝ → E} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) :
    iteratedDeriv n (fun t ↦ Real.exp (lam * t) • f t) x =
      Real.exp (lam * x) • ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * lam ^ (n - k)) • iteratedDeriv k f x := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hf_ev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (n + 1 : ℕ) f y := by
      simpa using hf.eventually (by simp)
    have hf_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
      hf_ev.mono fun y hy ↦ hy.differentiableAt (by simp)
    have hev : deriv (fun t ↦ Real.exp (lam * t) • f t) =ᶠ[𝓝 x]
        fun t ↦ Real.exp (lam * t) • (deriv f t + lam • f t) :=
      hf_diff.mono fun y hy ↦ (hasDerivAt_exp_mul_smul hy).deriv
    have hd_cd : ContDiffAt ℝ n (fun t ↦ deriv f t + lam • f t) x :=
      (hf.derivWithin (by norm_cast)).add (contDiffAt_const.smul (hf.of_le (by norm_cast; omega)))
    rw [hev.iteratedDeriv_eq n, ih hd_cd]
    congr 1
    have hsum_add :
        (∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * lam ^ (n - k)) • iteratedDeriv k (fun t ↦ deriv f t + lam • f t) x) =
          (∑ k ∈ Finset.range (n + 1),
            ((n.choose k : ℝ) * lam ^ (n - k)) • iteratedDeriv (k + 1) f x) +
          (∑ k ∈ Finset.range (n + 1),
            ((n.choose k : ℝ) * lam ^ (n + 1 - k)) • iteratedDeriv k f x) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkf1 : ContDiffAt ℝ k (deriv f) x :=
        hf.derivWithin (by exact_mod_cast Nat.succ_le_succ hk_le)
      have hkf2 : ContDiffAt ℝ k f x := hf.of_le (by exact_mod_cast hk_le.trans (Nat.le_succ n))
      have hlin : iteratedDeriv k (fun t ↦ deriv f t + lam • f t) x =
          iteratedDeriv (k + 1) f x + lam • iteratedDeriv k f x := by
        have hcd2 : ContDiffAt ℝ k (fun _ : ℝ ↦ lam) x := contDiffAt_const
        have hadd := iteratedDeriv_fun_add hkf1 (hcd2.smul hkf2)
        have hsm : iteratedDeriv k ((fun _ : ℝ ↦ lam) • f) x = lam • iteratedDeriv k f x :=
          iteratedDeriv_const_smul_field lam f
        change iteratedDeriv k (fun i : ℝ ↦ deriv f i + ((fun _ : ℝ ↦ lam) • f) i) x = _
        rw [hadd, ← iteratedDeriv_succ', hsm]
      rw [hlin, smul_add, smul_smul]
      congr 1
      congr 1
      rw [mul_assoc, ← pow_succ, Nat.sub_add_comm hk_le]
    rw [hsum_add]
    have h1 :
        (∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * lam ^ (n - k)) • iteratedDeriv (k + 1) f x) =
        iteratedDeriv (n + 1) f x +
          ∑ k ∈ Finset.range n,
            ((n.choose k : ℝ) * lam ^ (n - k)) • iteratedDeriv (k + 1) f x := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
        one_smul, add_comm]
    have h2 :
        (∑ k ∈ Finset.range (n + 1),
          ((n.choose k : ℝ) * lam ^ (n + 1 - k)) • iteratedDeriv k f x) =
        (lam ^ (n + 1) • f x) +
          ∑ k ∈ Finset.range n,
            ((n.choose (k + 1) : ℝ) * lam ^ (n - k)) • iteratedDeriv (k + 1) f x := by
      rw [Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        iteratedDeriv_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show n + 1 - (k + 1) = n - k by omega]
    have h3 :
        (∑ k ∈ Finset.range (n + 1 + 1),
          (((n + 1).choose k : ℝ) * lam ^ (n + 1 - k)) • iteratedDeriv k f x) =
        (lam ^ (n + 1) • f x) +
          (∑ k ∈ Finset.range n,
            (((n + 1).choose (k + 1) : ℝ) * lam ^ (n - k)) • iteratedDeriv (k + 1) f x) +
          iteratedDeriv (n + 1) f x := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, mul_one,
        one_smul, Finset.sum_range_succ', Nat.choose_zero_right, Nat.cast_one, one_mul,
        Nat.sub_zero, iteratedDeriv_zero]
      have hsub :
          (∑ k ∈ Finset.range n,
            (((n + 1).choose (k + 1) : ℝ) * lam ^ (n + 1 - (k + 1))) • iteratedDeriv (k + 1) f x) =
          ∑ k ∈ Finset.range n,
            (((n + 1).choose (k + 1) : ℝ) * lam ^ (n - k)) • iteratedDeriv (k + 1) f x :=
        Finset.sum_congr rfl fun k _ ↦ by rw [show n + 1 - (k + 1) = n - k by omega]
      rw [hsub, add_comm (∑ k ∈ Finset.range n, _)]
    have hcomb :
        (∑ k ∈ Finset.range n, ((n.choose k : ℝ) * lam ^ (n - k)) • iteratedDeriv (k + 1) f x) +
          ∑ k ∈ Finset.range n,
            ((n.choose (k + 1) : ℝ) * lam ^ (n - k)) • iteratedDeriv (k + 1) f x =
        ∑ k ∈ Finset.range n,
          (((n + 1).choose (k + 1) : ℝ) * lam ^ (n - k)) • iteratedDeriv (k + 1) f x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_smul, ← add_mul, ← Nat.cast_add, Nat.choose_succ_succ', add_comm (n.choose k)]
    rw [h1, h2, h3]
    calc iteratedDeriv (n + 1) f x +
          ∑ k ∈ Finset.range n,
            ((n.choose k : ℝ) * lam ^ (n - k)) • iteratedDeriv (k + 1) f x +
          (lam ^ (n + 1) • f x +
            ∑ k ∈ Finset.range n,
              ((n.choose (k + 1) : ℝ) * lam ^ (n - k)) • iteratedDeriv (k + 1) f x)
        = lam ^ (n + 1) • f x +
            ((∑ k ∈ Finset.range n,
                ((n.choose k : ℝ) * lam ^ (n - k)) • iteratedDeriv (k + 1) f x) +
              ∑ k ∈ Finset.range n,
                ((n.choose (k + 1) : ℝ) * lam ^ (n - k)) • iteratedDeriv (k + 1) f x) +
            iteratedDeriv (n + 1) f x := by abel
      _ = _ := by rw [hcomb]

/-- **Tempered left-sided Riemann–Liouville / Caputo boundary-defect identity on $\mathbb{R}$**:
for $n \ge 1$, $n - 1 < \nu < n$, $a < x$, and $f \in C^n(\mathbb{R}, E)$,
$(\mathbb{D}_{a+}^{n, \nu, \lambda} f)(x) =
({}^C \mathbb{D}_{a+}^{n, \nu, \lambda} f)(x) +
e^{-\lambda(x - a)} \sum_{k = 0}^{n - 1} \frac{(x - a)^{k - \nu}}{\Gamma(k + 1 - \nu)}
\sum_{j = 0}^k \binom{k}{j} \lambda^{k - j} f^{(j)}(a)$. -/
theorem temperedDerivLeft_eq_temperedCaputoDerivLeft_add_sum {n : ℕ} {ν lam a x : ℝ}
    {f : ℝ → E} [CompleteSpace E] (hn : 1 ≤ n) (hν_lo : (n : ℝ) - 1 < ν) (hν_hi : ν < (n : ℝ))
    (hax : a < x) (hf : ContDiff ℝ n f) :
    temperedDerivLeft n ν lam a f x =
      temperedCaputoDerivLeft n ν lam a f x +
        Real.exp (-(lam * (x - a))) •
          ∑ k ∈ Finset.range n,
            ((x - a) ^ ((k : ℝ) - ν) / Real.Gamma ((k : ℝ) + 1 - ν)) •
              ∑ j ∈ Finset.range (k + 1),
                ((k.choose j : ℝ) * lam ^ (k - j)) • iteratedDeriv j f a := by
  have hg : ContDiff ℝ n (fun t ↦ Real.exp (lam * t) • f t) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul hf
  rw [temperedDerivLeft_def, temperedCaputoDerivLeft_def,
    riemannLiouvilleDerivOrder_eq_caputoDerivOrder_add_sum hn hν_lo hν_hi hax hg, smul_add]
  congr 1
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  rw [iteratedDeriv_exp_mul_smul k lam (hf.contDiffAt.of_le (by exact_mod_cast hk_lt.le)),
    smul_smul, smul_smul, smul_smul]
  congr 1
  have hsc : Real.exp (-(lam * x)) * ((x - a) ^ ((k : ℝ) - ν) / Real.Gamma ((k : ℝ) + 1 - ν)) *
      Real.exp (lam * a) =
      Real.exp (-(lam * (x - a))) *
        ((x - a) ^ ((k : ℝ) - ν) / Real.Gamma ((k : ℝ) + 1 - ν)) := by
    rw [mul_comm (Real.exp (-(lam * x))), mul_assoc, ← Real.exp_add,
      show -(lam * x) + lam * a = -(lam * (x - a)) by ring, mul_comm]
  rw [hsc]

/-- **Tempered left-sided boundary coincidence** when $f^{(j)}(a) = 0$ for all $j < n$. -/
theorem temperedDerivLeft_eq_temperedCaputoDerivLeft_of_iteratedDeriv_eq_zero {n : ℕ}
    {ν lam a x : ℝ} {f : ℝ → E} [CompleteSpace E] (hn : 1 ≤ n) (hν_lo : (n : ℝ) - 1 < ν)
    (hν_hi : ν < (n : ℝ)) (hax : a < x) (hf : ContDiff ℝ n f)
    (hzero : ∀ j < n, iteratedDeriv j f a = 0) :
    temperedDerivLeft n ν lam a f x = temperedCaputoDerivLeft n ν lam a f x := by
  rw [temperedDerivLeft_eq_temperedCaputoDerivLeft_add_sum hn hν_lo hν_hi hax hf]
  have hsum : (∑ k ∈ Finset.range n,
      ((x - a) ^ ((k : ℝ) - ν) / Real.Gamma ((k : ℝ) + 1 - ν)) •
        ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * lam ^ (k - j)) • iteratedDeriv j f a) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [Finset.sum_eq_zero fun j hj ↦ by
      rw [hzero j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk_lt), smul_zero], smul_zero]
  rw [hsum, smul_zero, add_zero]

/-- **Tempered right-sided Riemann–Liouville / Caputo boundary-defect identity on $\mathbb{R}$**:
for $n \ge 1$, $n - 1 < \nu < n$, $x < b$, and $f \in C^n(\mathbb{R}, E)$,
$(\mathbb{D}_{b-}^{n, \nu, \lambda} f)(x) =
({}^C \mathbb{D}_{b-}^{n, \nu, \lambda} f)(x) +
e^{-\lambda(b - x)} \sum_{k = 0}^{n - 1} \frac{(-1)^k (b - x)^{k - \nu}}{\Gamma(k + 1 - \nu)}
\sum_{j = 0}^k \binom{k}{j} (-\lambda)^{k - j} f^{(j)}(b)$. -/
theorem temperedDerivRight_eq_temperedCaputoDerivRight_add_sum {n : ℕ} {ν lam b x : ℝ}
    {f : ℝ → E} [CompleteSpace E] (hn : 1 ≤ n) (hν_lo : (n : ℝ) - 1 < ν) (hν_hi : ν < (n : ℝ))
    (hxb : x < b) (hf : ContDiff ℝ n f) :
    temperedDerivRight n ν lam b f x =
      temperedCaputoDerivRight n ν lam b f x +
        Real.exp (-(lam * (b - x))) •
          ∑ k ∈ Finset.range n,
            ((-1 : ℝ) ^ k * (b - x) ^ ((k : ℝ) - ν) / Real.Gamma ((k : ℝ) + 1 - ν)) •
              ∑ j ∈ Finset.range (k + 1),
                ((k.choose j : ℝ) * (-lam) ^ (k - j)) • iteratedDeriv j f b := by
  have hg : ContDiff ℝ n (fun t ↦ Real.exp (-lam * t) • f t) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).smul hf
  have hneg : (fun t : ℝ ↦ Real.exp (-(lam * t)) • f t) = fun t ↦ Real.exp (-lam * t) • f t := by
    ext t; simp [neg_mul]
  rw [temperedDerivRight_def, temperedCaputoDerivRight_def, hneg,
    riemannLiouvilleDerivRightOrder_eq_caputoDerivRightOrder_add_sum hn hν_lo hν_hi hxb hg,
    smul_add]
  congr 1
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < n := Finset.mem_range.mp hk
  rw [iteratedDeriv_exp_mul_smul k (-lam) (hf.contDiffAt.of_le (by exact_mod_cast hk_lt.le)),
    smul_smul, smul_smul, smul_smul]
  congr 1
  have hsc : Real.exp (lam * x) *
      ((-1 : ℝ) ^ k * (b - x) ^ ((k : ℝ) - ν) / Real.Gamma ((k : ℝ) + 1 - ν)) *
      Real.exp (-lam * b) =
      Real.exp (-(lam * (b - x))) *
        ((-1 : ℝ) ^ k * (b - x) ^ ((k : ℝ) - ν) / Real.Gamma ((k : ℝ) + 1 - ν)) := by
    rw [mul_comm (Real.exp (lam * x)), mul_assoc, ← Real.exp_add,
      show lam * x + -lam * b = -(lam * (b - x)) by ring, mul_comm]
  rw [hsc]

/-- **Tempered right-sided boundary coincidence** when $f^{(j)}(b) = 0$ for all $j < n$. -/
theorem temperedDerivRight_eq_temperedCaputoDerivRight_of_iteratedDeriv_eq_zero {n : ℕ}
    {ν lam b x : ℝ} {f : ℝ → E} [CompleteSpace E] (hn : 1 ≤ n) (hν_lo : (n : ℝ) - 1 < ν)
    (hν_hi : ν < (n : ℝ)) (hxb : x < b) (hf : ContDiff ℝ n f)
    (hzero : ∀ j < n, iteratedDeriv j f b = 0) :
    temperedDerivRight n ν lam b f x = temperedCaputoDerivRight n ν lam b f x := by
  rw [temperedDerivRight_eq_temperedCaputoDerivRight_add_sum hn hν_lo hν_hi hxb hf]
  have hsum : (∑ k ∈ Finset.range n,
      ((-1 : ℝ) ^ k * (b - x) ^ ((k : ℝ) - ν) / Real.Gamma ((k : ℝ) + 1 - ν)) •
        ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℝ) * (-lam) ^ (k - j)) • iteratedDeriv j f b) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < n := Finset.mem_range.mp hk
    rw [Finset.sum_eq_zero fun j hj ↦ by
      rw [hzero j (lt_of_lt_of_le (Finset.mem_range.mp hj) hk_lt), smul_zero], smul_zero]
  rw [hsum, smul_zero, add_zero]

end LeibnizAndBoundaryDefect

/-! ### Tempered Semigroups and Fractional Inversion Theorems -/

section SemigroupsAndInversion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Tempered left-sided fractional semigroup law** on $[a, b]$: for $\alpha, \beta > 0$ with
$1 \le \alpha + \beta$ and `IntervalIntegrable f volume a b`,
$\mathbb{I}_{a+}^{\alpha, \lambda} \mathbb{I}_{a+}^{\beta, \lambda} f =
\mathbb{I}_{a+}^{\alpha + \beta, \lambda} f$. -/
theorem temperedIntegralLeft_comp_of_intervalIntegrable {α β lam a b x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hαβ : 1 ≤ α + β) (hf : IntervalIntegrable f volume a b)
    (hx : x ∈ Icc a b) :
    temperedIntegralLeft α lam a (temperedIntegralLeft β lam a f) x =
      temperedIntegralLeft (α + β) lam a f x := by
  rw [temperedIntegralLeft_def, temperedIntegralLeft_def]
  have hfn : (fun t : ℝ ↦ Real.exp (lam * t) • temperedIntegralLeft β lam a f t) =
      riemannLiouvilleIntegral β a (fun s ↦ Real.exp (lam * s) • f s) := by
    ext t
    rw [temperedIntegralLeft_def, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul]
  rw [hfn]
  have hexp_int : IntervalIntegrable (fun s ↦ Real.exp (lam * s) • f s) volume a b := by
    have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (lam * s)) (uIcc a b) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact hf.continuousOn_smul hcont
  have hsemi := prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable
    (ρ := 1) (μ := α) (ν := β) («ω» := 0) (γ := 0) (σ := 0) one_pos hα hβ hαβ hexp_int hx
  have hβ_fn : prabhakarIntegral 1 β 0 0 a (fun s ↦ Real.exp (lam * s) • f s) =
      riemannLiouvilleIntegral β a (fun s ↦ Real.exp (lam * s) • f s) :=
    funext (prabhakarIntegral_zero_gamma 1 β 0 a _)
  rw [add_zero, prabhakarIntegral_zero_gamma, prabhakarIntegral_zero_gamma, hβ_fn] at hsemi
  rw [hsemi]

/-- **Tempered left-sided fractional semigroup law** for continuous $f$ on $[a, b]$ without the
constraint $1 \le \alpha + \beta$. -/
theorem temperedIntegralLeft_comp {α β lam a b x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    temperedIntegralLeft α lam a (temperedIntegralLeft β lam a f) x =
      temperedIntegralLeft (α + β) lam a f x := by
  rw [temperedIntegralLeft_def, temperedIntegralLeft_def]
  have hfn : (fun t : ℝ ↦ Real.exp (lam * t) • temperedIntegralLeft β lam a f t) =
      riemannLiouvilleIntegral β a (fun s ↦ Real.exp (lam * s) • f s) := by
    ext t
    rw [temperedIntegralLeft_def, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul]
  rw [hfn]
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (lam * s) • f s) (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hf
  rw [riemannLiouvilleIntegral_riemannLiouvilleIntegral hα hβ hexp_cont hx]

/-- **Tempered right-sided fractional semigroup law** on $[a, b]$ for continuous $f$ on $[a, b]$.
-/
theorem temperedIntegralRight_comp {α β lam a b x : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hβ : 0 < β) (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    temperedIntegralRight α lam b (temperedIntegralRight β lam b f) x =
      temperedIntegralRight (α + β) lam b f x := by
  rw [temperedIntegralRight_eq_left_comp_sub α lam a b _ x,
    temperedIntegralRight_eq_left_comp_sub (α + β) lam a b f x]
  have hfn : (fun s : ℝ ↦ temperedIntegralRight β lam b f (a + b - s)) =
      temperedIntegralLeft β lam a (fun s ↦ f (a + b - s)) := by
    ext s
    rw [temperedIntegralRight_eq_left_comp_sub β lam a b f (a + b - s)]
    ring_nf
  have hg_cont : ContinuousOn (fun s ↦ f (a + b - s)) (Icc a b) :=
    hf.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [hfn, temperedIntegralLeft_comp hα hβ hg_cont ⟨by linarith [hx.2], by linarith [hx.1]⟩]

/-- **Tempered left-sided fractional left inversion** on $(a, b)$: for $0 < \nu < 1$,
$f \in C((a, b), E) \cap L^1((a, b), E)$, and $x \in (a, b)$,
$(\mathbb{D}_{a+}^{1, \nu, \lambda} \mathbb{I}_{a+}^{\nu, \lambda} f)(x) = f(x)$. -/
theorem temperedDerivLeft_temperedIntegralLeft_one {ν lam a b x : ℝ} {f : ℝ → E}
    (hν0 : 0 < ν) (hν1 : ν < 1) (hf_cont : ContinuousOn f (Ioo a b))
    (hf_int : IntervalIntegrable f volume a b) (hx : x ∈ Ioo a b) :
    temperedDerivLeft 1 ν lam a (temperedIntegralLeft ν lam a f) x = f x := by
  have hab : a < b := hx.1.trans hx.2
  have hfn : (fun t : ℝ ↦ Real.exp (lam * t) • temperedIntegralLeft ν lam a f t) =
      prabhakarIntegral 1 ν 0 0 a (fun s ↦ Real.exp (lam * s) • f s) := by
    ext t
    rw [temperedIntegralLeft_def, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul, prabhakarIntegral_zero_gamma]
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (lam * s) • f s) (Ioo a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hf_cont
  have hexp_int : IntervalIntegrable (fun s ↦ Real.exp (lam * s) • f s) volume a b := by
    have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (lam * s)) (uIcc a b) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact hf_int.continuousOn_smul hcont
  have hinv := prabhakarDeriv_prabhakarIntegral_on_Ioo (E := E) (ρ := 1) (μ := ν) («ω» := 0)
    (γ := 0) one_pos hν0 hexp_cont hexp_int hx
  have hfl : Nat.floor ν + 1 = 1 := by
    rw [Nat.floor_eq_zero.mpr hν1, zero_add]
  rw [temperedDerivLeft_def, riemannLiouvilleDerivOrder_def, hfn]
  have hprabh : prabhakarDeriv 1 ν 0 0 a
      (prabhakarIntegral 1 ν 0 0 a fun s ↦ Real.exp (lam * s) • f s) x =
      iteratedDeriv 1 (riemannLiouvilleIntegral ((1 : ℕ) - ν) a
        (prabhakarIntegral 1 ν 0 0 a fun s ↦ Real.exp (lam * s) • f s)) x := by
    rw [prabhakarDeriv_def, hfl, neg_zero]
    have hfun : prabhakarIntegral 1 (((1 : ℕ) : ℝ) - ν) 0 0 a
        (prabhakarIntegral 1 ν 0 0 a fun s ↦ Real.exp (lam * s) • f s) =
        riemannLiouvilleIntegral ((1 : ℕ) - ν) a
          (prabhakarIntegral 1 ν 0 0 a fun s ↦ Real.exp (lam * s) • f s) :=
      funext (prabhakarIntegral_zero_gamma 1 _ 0 a _)
    rw [hfun]
  rw [← hprabh, hinv, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- **Arbitrary-order tempered left-sided fractional left inversion** on $(a, b)$: for $n \ge 1$,
$\nu > 0$, $n - 1 < \nu < n$, $f \in C((a, b), E) \cap L^1((a, b), E)$, and $x \in (a, b)$,
$(\mathbb{D}_{a+}^{n, \nu, \lambda} \mathbb{I}_{a+}^{\nu, \lambda} f)(x) = f(x)$. -/
theorem temperedDerivLeft_temperedIntegralLeft {n : ℕ} {ν lam a b x : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hν_lo : (n : ℝ) - 1 < ν) (hν_hi : ν < (n : ℝ))
    (hf_cont : ContinuousOn f (Ioo a b)) (hf_int : IntervalIntegrable f volume a b)
    (hx : x ∈ Ioo a b) :
    temperedDerivLeft n ν lam a (temperedIntegralLeft ν lam a f) x = f x := by
  have hν0 : 0 < ν := lt_of_le_of_lt (sub_nonneg.mpr (by exact_mod_cast hn)) hν_lo
  have hfn : (fun t : ℝ ↦ Real.exp (lam * t) • temperedIntegralLeft ν lam a f t) =
      prabhakarIntegral 1 ν 0 0 a (fun s ↦ Real.exp (lam * s) • f s) := by
    ext t
    rw [temperedIntegralLeft_def, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul, prabhakarIntegral_zero_gamma]
  have hexp_cont : ContinuousOn (fun s ↦ Real.exp (lam * s) • f s) (Ioo a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hf_cont
  have hexp_int : IntervalIntegrable (fun s ↦ Real.exp (lam * s) • f s) volume a b := by
    have hcont : ContinuousOn (fun s : ℝ ↦ Real.exp (lam * s)) (uIcc a b) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact hf_int.continuousOn_smul hcont
  have hinv := prabhakarDeriv_prabhakarIntegral_on_Ioo (E := E) (ρ := 1) (μ := ν) («ω» := 0)
    (γ := 0) one_pos hν0 hexp_cont hexp_int hx
  have hfl : Nat.floor ν + 1 = n := by
    have hfl0 : Nat.floor ν = n - 1 := (Nat.floor_eq_iff hν0.le).mpr
      ⟨by rw [Nat.cast_sub hn, Nat.cast_one]; exact hν_lo.le,
       by rw [Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]; exact hν_hi⟩
    omega
  rw [temperedDerivLeft_def, riemannLiouvilleDerivOrder_def, hfn]
  have hprabh : prabhakarDeriv 1 ν 0 0 a
      (prabhakarIntegral 1 ν 0 0 a fun s ↦ Real.exp (lam * s) • f s) x =
      iteratedDeriv n (riemannLiouvilleIntegral ((n : ℝ) - ν) a
        (prabhakarIntegral 1 ν 0 0 a fun s ↦ Real.exp (lam * s) • f s)) x := by
    rw [prabhakarDeriv_def, hfl, neg_zero]
    have hfun : prabhakarIntegral 1 ((n : ℝ) - ν) 0 0 a
        (prabhakarIntegral 1 ν 0 0 a fun s ↦ Real.exp (lam * s) • f s) =
        riemannLiouvilleIntegral ((n : ℝ) - ν) a
          (prabhakarIntegral 1 ν 0 0 a fun s ↦ Real.exp (lam * s) • f s) :=
      funext (prabhakarIntegral_zero_gamma 1 _ 0 a _)
    rw [hfun]
  rw [← hprabh, hinv, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- **Tempered right-sided fractional left inversion** on $(a, b)$: for $n \ge 1$,
$n - 1 < \nu < n$, $f \in C((a, b), E) \cap L^1((a, b), E)$, and $x \in (a, b)$,
$(\mathbb{D}_{b-}^{n, \nu, \lambda} \mathbb{I}_{b-}^{\nu, \lambda} f)(x) = f(x)$. -/
theorem temperedDerivRight_temperedIntegralRight {n : ℕ} {ν lam a b x : ℝ} {f : ℝ → E}
    (hn : 1 ≤ n) (hν_lo : (n : ℝ) - 1 < ν) (hν_hi : ν < (n : ℝ))
    (hf_cont : ContinuousOn f (Ioo a b)) (hf_int : IntervalIntegrable f volume a b)
    (hx : x ∈ Ioo a b) :
    temperedDerivRight n ν lam b (temperedIntegralRight ν lam b f) x = f x := by
  have hab : a < b := hx.1.trans hx.2
  rw [temperedDerivRight_eq_left_comp_sub n ν lam a b _ x]
  have hfn : (fun s : ℝ ↦ temperedIntegralRight ν lam b f (a + b - s)) =
      temperedIntegralLeft ν lam a (fun s ↦ f (a + b - s)) := by
    ext s
    rw [temperedIntegralRight_eq_left_comp_sub ν lam a b f (a + b - s)]
    ring_nf
  have hg_cont : ContinuousOn (fun s ↦ f (a + b - s)) (Ioo a b) :=
    hf_cont.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hg_int : IntervalIntegrable (fun s ↦ f (a + b - s)) volume a b := by
    simpa [add_sub_cancel_right] using (hf_int.comp_sub_left (a + b)).symm
  rw [hfn, temperedDerivLeft_temperedIntegralLeft hn hν_lo hν_hi hg_cont hg_int
    ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  ring_nf

/-- **Tempered left-sided fractional right inversion** on $(a, b)$ for $1 < \nu < 2$:
for $f \in C((a, b), E) \cap L^1((a, b), E)$ with $C^2$ auxiliary integral
$g = I_{a+}^{2 - \nu}(e^{\lambda \cdot} f)$ on $(a, b)$ and integrable tempered derivative,
there exist limit traces $c_0, c_1 \in E$ such that
$(\mathbb{I}_{a+}^{\nu, \lambda} \mathbb{D}_{a+}^{2, \nu, \lambda} f)(x) =
f(x) + e^{-\lambda (x - a)} \left( \frac{(x - a)^{\nu - 1}}{\Gamma(\nu)} c_0 +
\frac{(x - a)^{\nu - 2}}{\Gamma(\nu - 1)} c_1 \right)$. -/
theorem exists_temperedIntegralLeft_temperedDerivLeft_two {ν lam a b : ℝ} {f : ℝ → E}
    (hν_lo : 1 < ν) (hν_hi : ν < 2) (hab : a < b)
    (hf_cont : ContinuousOn f (Ioo a b)) (hf_int : IntervalIntegrable f volume a b)
    (haux_cd : ContDiffOn ℝ 2
      (riemannLiouvilleIntegral (2 - ν) a (fun t ↦ Real.exp (lam * t) • f t)) (Ioo a b))
    (hdf_int : IntervalIntegrable (temperedDerivLeft 2 ν lam a f) volume a b) :
    ∃ c₀ c₁ : E,
      Tendsto (iteratedDeriv 1
        (riemannLiouvilleIntegral (2 - ν) a
          (fun t ↦ Real.exp (lam * t) • f t))) (𝓝[>] a) (𝓝 (-(Real.exp (lam * a) • c₀))) ∧
      Tendsto (riemannLiouvilleIntegral (2 - ν) a
        (fun t ↦ Real.exp (lam * t) • f t)) (𝓝[>] a) (𝓝 (-(Real.exp (lam * a) • c₁))) ∧
      ∀ x ∈ Ioo a b,
        temperedIntegralLeft ν lam a (temperedDerivLeft 2 ν lam a f) x =
          f x +
            Real.exp (-(lam * (x - a))) •
              (((x - a) ^ (ν - 1) / Real.Gamma ν) • c₀ +
                ((x - a) ^ (ν - 2) / Real.Gamma (ν - 1)) • c₁) := by
  have hexp_cont : ContinuousOn (fun t ↦ Real.exp (lam * t) • f t) (Ioo a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hf_cont
  have hexp_int : IntervalIntegrable (fun t ↦ Real.exp (lam * t) • f t) volume a b :=
    hf_int.continuousOn_smul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hfl0 : Nat.floor ν = 1 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hfl : Nat.floor ν + 1 = 2 := by omega
  have hpg_fun : prabhakarIntegral 1 (2 - ν) 0 0 a (fun s ↦ Real.exp (lam * s) • f s) =
      riemannLiouvilleIntegral (2 - ν) a (fun t ↦ Real.exp (lam * t) • f t) :=
    funext (prabhakarIntegral_zero_gamma 1 (2 - ν) 0 a _)
  have hprabh_df :
      (fun t ↦ Real.exp (lam * t) • temperedDerivLeft 2 ν lam a f t) =
        prabhakarDeriv 1 ν 0 0 a (fun t ↦ Real.exp (lam * t) • f t) := by
    ext t
    rw [temperedDerivLeft_def, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul, riemannLiouvilleDerivOrder_def, prabhakarDeriv_def, hfl, neg_zero]
    change iteratedDeriv 2 (riemannLiouvilleIntegral (2 - ν) a _) t =
      iteratedDeriv 2 (prabhakarIntegral 1 ((2 : ℕ) - ν) 0 0 a _) t
    have hpg2' : prabhakarIntegral 1 ((2 : ℕ) - ν) 0 0 a (fun s ↦ Real.exp (lam * s) • f s) =
        riemannLiouvilleIntegral (2 - ν) a (fun t ↦ Real.exp (lam * t) • f t) :=
      funext (prabhakarIntegral_zero_gamma 1 _ 0 a _)
    rw [hpg2']
  have hprabh_int : IntervalIntegrable
      (prabhakarDeriv 1 ν 0 0 a (fun t ↦ Real.exp (lam * t) • f t)) volume a b := by
    rw [← hprabh_df]
    exact hdf_int.continuousOn_smul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have haux_cd' : ContDiffOn ℝ (Nat.floor ν + 1 : ℕ)
      (prabhakarIntegral 1 ((Nat.floor ν + 1 : ℕ) - ν) 0 (-0) a
        (fun t ↦ Real.exp (lam * t) • f t)) (Ioo a b) := by
    rw [hfl, neg_zero]
    have hpg2' : prabhakarIntegral 1 ((2 : ℕ) - ν) 0 0 a (fun s ↦ Real.exp (lam * s) • f s) =
        riemannLiouvilleIntegral (2 - ν) a (fun t ↦ Real.exp (lam * t) • f t) :=
      funext (prabhakarIntegral_zero_gamma 1 _ 0 a _)
    rw [hpg2']
    exact haux_cd
  obtain ⟨c, hctend, hc⟩ :=
    exists_prabhakarIntegral_prabhakarDeriv_eq_fin_sum_tendsto (m := 2) (by decide) one_pos
      (by norm_num; linarith) (by norm_num; linarith) hab hexp_cont hexp_int haux_cd'
      hprabh_int
  have hc0 := hctend 0
  have hc1 := hctend 1
  simp only [hfl0, Fin.val_zero, tsub_zero, Fin.val_one, tsub_self, neg_zero, iteratedDeriv_zero]
    at hc0 hc1
  have hpg2 : prabhakarIntegral 1 (((1 + 1 : ℕ) : ℝ) - ν) 0 0 a
      (fun s ↦ Real.exp (lam * s) • f s) =
      riemannLiouvilleIntegral (2 - ν) a (fun t ↦ Real.exp (lam * t) • f t) := by
    simpa using hpg_fun
  have hc0' : Tendsto (iteratedDeriv 1
      (riemannLiouvilleIntegral (2 - ν) a (fun t ↦ Real.exp (lam * t) • f t)))
      (𝓝[>] a) (𝓝 (-c 0)) := by
    rw [← hpg2]
    exact hc0
  have hc1' : Tendsto
      (riemannLiouvilleIntegral (2 - ν) a (fun t ↦ Real.exp (lam * t) • f t))
      (𝓝[>] a) (𝓝 (-c 1)) := by
    rw [← hpg2]
    exact hc1
  refine ⟨Real.exp (-(lam * a)) • c 0, Real.exp (-(lam * a)) • c 1, ?_, ?_, fun x hx ↦ ?_⟩
  · simpa [smul_smul, ← Real.exp_add] using hc0'
  · simpa [smul_smul, ← Real.exp_add] using hc1'
  · have hx_inv := hc x hx
    have hE : prabhakarIntegral 1 ν 0 0 a
        (prabhakarDeriv 1 ν 0 0 a (fun t ↦ Real.exp (lam * t) • f t)) x =
        Real.exp (lam * x) • temperedIntegralLeft ν lam a (temperedDerivLeft 2 ν lam a f) x := by
      rw [temperedIntegralLeft_def, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        one_smul, hprabh_df, prabhakarIntegral_zero_gamma]
    rw [hE, Fin.sum_univ_two, Fin.val_zero, Nat.cast_zero, sub_zero, Fin.val_one, Nat.cast_one,
      Real.prabhakarKernel_zero_gamma, Real.prabhakarKernel_zero_gamma] at hx_inv
    have hx_inv' := congrArg (fun v : E ↦ Real.exp (-(lam * x)) • v) hx_inv
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, smul_add, smul_add,
      smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at hx_inv'
    rw [hx_inv']
    have hterm0 : Real.exp (-(lam * x)) • (((x - a) ^ (ν - 1) / Real.Gamma ν) • c 0) =
        Real.exp (-(lam * (x - a))) •
          (((x - a) ^ (ν - 1) / Real.Gamma ν) • (Real.exp (-(lam * a)) • c 0)) := by
      rw [smul_smul, smul_smul, smul_smul]
      congr 1
      rw [mul_comm (Real.exp (-(lam * (x - a)))), mul_assoc, ← Real.exp_add,
        show -(lam * (x - a)) + -(lam * a) = -(lam * x) by ring, mul_comm]
    have hterm1 : Real.exp (-(lam * x)) • (((x - a) ^ (ν - 1 - 1) / Real.Gamma (ν - 1)) • c 1) =
        Real.exp (-(lam * (x - a))) •
          (((x - a) ^ (ν - 2) / Real.Gamma (ν - 1)) • (Real.exp (-(lam * a)) • c 1)) := by
      rw [show ν - 1 - 1 = ν - 2 by ring, smul_smul, smul_smul, smul_smul]
      congr 1
      rw [mul_comm (Real.exp (-(lam * (x - a)))), mul_assoc, ← Real.exp_add,
        show -(lam * (x - a)) + -(lam * a) = -(lam * x) by ring, mul_comm]
    rw [hterm0, hterm1, ← smul_add]

/-- **Left-vanishing tempered fractional right inversion** on $[a, b]$ for $1 < \nu < 2$: if $f$
is continuous on $[a, b]$ with $f(a) = 0$, the singular $(x - a)^{\nu - 2}$ term vanishes and
there exists $c_0 \in E$ such that for all $x \in [a, b]$,
$(\mathbb{I}_{a+}^{\nu, \lambda} \mathbb{D}_{a+}^{2, \nu, \lambda} f)(x) =
f(x) + e^{-\lambda (x - a)} \frac{(x - a)^{\nu - 1}}{\Gamma(\nu)} c_0$. -/
theorem exists_temperedIntegralLeft_temperedDerivLeft_two_of_eq_zero_left
    {ν lam a b : ℝ} {f : ℝ → E} (hν_lo : 1 < ν) (hν_hi : ν < 2) (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b)) (hfa : f a = 0)
    (haux_cd : ContDiffOn ℝ 2
      (riemannLiouvilleIntegral (2 - ν) a (fun t ↦ Real.exp (lam * t) • f t)) (Ioo a b))
    (hdf_int : IntervalIntegrable (temperedDerivLeft 2 ν lam a f) volume a b) :
    ∃ c₀ : E, ∀ x ∈ Icc a b,
      temperedIntegralLeft ν lam a (temperedDerivLeft 2 ν lam a f) x =
        f x + Real.exp (-(lam * (x - a))) • (((x - a) ^ (ν - 1) / Real.Gamma ν) • c₀) := by
  have hexp_cont : ContinuousOn (fun t ↦ Real.exp (lam * t) • f t) (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hf_cont
  have hexp_a : Real.exp (lam * a) • f a = 0 := by rw [hfa, smul_zero]
  have hfl0 : Nat.floor ν = 1 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hfl : Nat.floor ν + 1 = 2 := by omega
  have hprabh_df :
      (fun t ↦ Real.exp (lam * t) • temperedDerivLeft 2 ν lam a f t) =
        prabhakarDeriv 1 ν 0 0 a (fun t ↦ Real.exp (lam * t) • f t) := by
    ext t
    rw [temperedDerivLeft_def, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul, riemannLiouvilleDerivOrder_def, prabhakarDeriv_def, hfl, neg_zero]
    have hpg2' : prabhakarIntegral 1 ((2 : ℕ) - ν) 0 0 a (fun s ↦ Real.exp (lam * s) • f s) =
        riemannLiouvilleIntegral (2 - ν) a (fun t ↦ Real.exp (lam * t) • f t) := by
      simpa using funext (prabhakarIntegral_zero_gamma 1 (2 - ν) 0 a _)
    rw [hpg2']
    simp only [Nat.cast_ofNat]
  have hprabh_int : IntervalIntegrable
      (prabhakarDeriv 1 ν 0 0 a (fun t ↦ Real.exp (lam * t) • f t)) volume a b := by
    rw [← hprabh_df]
    exact hdf_int.continuousOn_smul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have haux_cd' : ContDiffOn ℝ (Nat.floor ν + 1 : ℕ)
      (prabhakarIntegral 1 ((Nat.floor ν + 1 : ℕ) - ν) 0 (-0) a
        (fun t ↦ Real.exp (lam * t) • f t)) (Ioo a b) := by
    rw [hfl, neg_zero]
    have hpg2' : prabhakarIntegral 1 ((2 : ℕ) - ν) 0 0 a (fun s ↦ Real.exp (lam * s) • f s) =
        riemannLiouvilleIntegral (2 - ν) a (fun t ↦ Real.exp (lam * t) • f t) := by
      simpa using funext (prabhakarIntegral_zero_gamma 1 (2 - ν) 0 a _)
    rw [hpg2']
    exact haux_cd
  obtain ⟨c₁, hc⟩ := exists_prabhakarIntegral_prabhakarDeriv_two_eq_of_eq_zero_left
    (E := E) (ρ := 1) (μ := ν) («ω» := 0) (γ := 0) one_pos hν_lo hν_hi.le hab hexp_cont hexp_a
    haux_cd' hprabh_int
  refine ⟨Real.exp (-(lam * a)) • c₁, fun x hx ↦ ?_⟩
  have hx_inv := hc x hx
  have hE : prabhakarIntegral 1 ν 0 0 a
      (prabhakarDeriv 1 ν 0 0 a (fun t ↦ Real.exp (lam * t) • f t)) x =
      Real.exp (lam * x) • temperedIntegralLeft ν lam a (temperedDerivLeft 2 ν lam a f) x := by
    rw [temperedIntegralLeft_def, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul, hprabh_df, prabhakarIntegral_zero_gamma]
  rw [hE, Real.prabhakarKernel_zero_gamma] at hx_inv
  have hx_inv' := congrArg (fun v : E ↦ Real.exp (-(lam * x)) • v) hx_inv
  rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul, smul_add, smul_smul,
    ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul] at hx_inv'
  rw [hx_inv', smul_smul, smul_smul, smul_smul]
  congr 2
  rw [mul_comm (Real.exp (-(lam * (x - a)))), mul_assoc, ← Real.exp_add,
    show -(lam * (x - a)) + -(lam * a) = -(lam * x) by ring, mul_comm]

/-- **Right-vanishing right-sided tempered fractional right inversion** on $[a, b]$ for
$1 < \nu < 2$: if $f$ is continuous on $[a, b]$ with $f(b) = 0$, there exists $c_0 \in E$ such
that for all $x \in [a, b]$,
$(\mathbb{I}_{b-}^{\nu, \lambda} \mathbb{D}_{b-}^{2, \nu, \lambda} f)(x) =
f(x) + e^{-\lambda (b - x)} \frac{(b - x)^{\nu - 1}}{\Gamma(\nu)} c_0$. -/
theorem exists_temperedIntegralRight_temperedDerivRight_two_of_eq_zero_right
    {ν lam a b : ℝ} {f : ℝ → E} (hν_lo : 1 < ν) (hν_hi : ν < 2) (hab : a < b)
    (hf_cont : ContinuousOn f (Icc a b)) (hfb : f b = 0)
    (haux_cd : ContDiffOn ℝ 2
      (riemannLiouvilleIntegral (2 - ν) a
        (fun t ↦ Real.exp (lam * t) • f (a + b - t))) (Ioo a b))
    (hdf_int : IntervalIntegrable (temperedDerivRight 2 ν lam b f) volume a b) :
    ∃ c₀ : E, ∀ x ∈ Icc a b,
      temperedIntegralRight ν lam b (temperedDerivRight 2 ν lam b f) x =
        f x + Real.exp (-(lam * (b - x))) • (((b - x) ^ (ν - 1) / Real.Gamma ν) • c₀) := by
  let g : ℝ → E := fun s ↦ f (a + b - s)
  have hg_cont : ContinuousOn g (Icc a b) :=
    hf_cont.comp (continuous_const.sub continuous_id).continuousOn fun s hs ↦
      ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hga : g a = 0 := by dsimp [g]; rw [add_sub_cancel_left, hfb]
  have hdg_eq : temperedDerivLeft 2 ν lam a g =
      fun s ↦ temperedDerivRight 2 ν lam b f (a + b - s) := by
    ext s
    simpa [g] using (temperedDerivRight_eq_left_comp_sub 2 ν lam a b f (a + b - s)).symm
  have hdg_int : IntervalIntegrable (temperedDerivLeft 2 ν lam a g) volume a b := by
    rw [hdg_eq]
    simpa [add_sub_cancel_right] using (hdf_int.comp_sub_left (a + b)).symm
  obtain ⟨c₀, hc⟩ := exists_temperedIntegralLeft_temperedDerivLeft_two_of_eq_zero_left
    hν_lo hν_hi hab hg_cont hga haux_cd hdg_int
  refine ⟨c₀, fun x hx ↦ ?_⟩
  rw [temperedIntegralRight_eq_left_comp_sub ν lam a b (temperedDerivRight 2 ν lam b f) x]
  have hfn : (fun s ↦ temperedDerivRight 2 ν lam b f (a + b - s)) =
      temperedDerivLeft 2 ν lam a g := hdg_eq.symm
  rw [hfn, hc (a + b - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  simp [g, show a + b - x - a = b - x by ring]

end SemigroupsAndInversion

/-! ### Whole-Line Tempered Operators, Fourier Symbols, and Sobolev Estimates -/

section WholeLineFourierSobolev

/-- Whole-line tempered fractional integral on $\mathbb{R}$ for $\alpha > 0$, $\lambda > 0$:
$(\mathbb{I}_{+}^{\alpha, \lambda} f)(x) =
\Gamma(\alpha)^{-1} \int_0^\infty t^{\alpha - 1} e^{-\lambda t} f(x - t)\,\mathrm{d}t$. -/
noncomputable def weylTemperedIntegral (α lam : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (Real.Gamma α : ℂ)⁻¹ *
    ∫ t in Ioi (0 : ℝ), ((t ^ (α - 1) * Real.exp (-(lam * t)) : ℝ) : ℂ) * f (x - t)

lemma weylTemperedIntegral_def (α lam : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    weylTemperedIntegral α lam f x =
      (Real.Gamma α : ℂ)⁻¹ *
        ∫ t in Ioi (0 : ℝ), ((t ^ (α - 1) * Real.exp (-(lam * t)) : ℝ) : ℂ) * f (x - t) := rfl

/-- Kernel-exponent identity: `weylTemperedIntegral α lam f x` equals exponential conjugation of
`weylComplexIntegral (-α)`. -/
theorem weylTemperedIntegral_eq_exp_mul_weylComplexIntegral (α lam : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    weylTemperedIntegral α lam f x =
      Complex.exp (-(lam : ℂ) * (x : ℂ)) *
        weylComplexIntegral (-((α : ℂ))) (fun s ↦ Complex.exp ((lam : ℂ) * (s : ℂ)) * f s) x := by
  rw [weylTemperedIntegral_def, weylComplexIntegral_def, neg_neg, Complex.Gamma_ofReal,
    ← mul_assoc, mul_comm (Complex.exp _), mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.le, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub,
    mul_sub (lam : ℂ), Complex.exp_sub, div_eq_mul_inv]
  have h1 : Complex.exp (-(lam : ℂ) * (x : ℂ)) *
      (Complex.exp ((lam : ℂ) * (x : ℂ)) * (Complex.exp ((lam : ℂ) * (t : ℂ)))⁻¹) =
      Complex.exp (-((lam : ℂ) * (t : ℂ))) := by
    rw [← Complex.exp_neg, ← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel,
      Complex.exp_zero, one_mul]
  calc ((t : ℂ) ^ ((α : ℂ) - 1) * Complex.exp (-((lam : ℂ) * (t : ℂ)))) * f (x - t)
      = (t : ℂ) ^ ((α : ℂ) - 1) *
          (Complex.exp (-((lam : ℂ) * (t : ℂ))) * f (x - t)) := by ring
    _ = (t : ℂ) ^ ((α : ℂ) - 1) *
          ((Complex.exp (-(lam : ℂ) * (x : ℂ)) *
            (Complex.exp ((lam : ℂ) * (x : ℂ)) * (Complex.exp ((lam : ℂ) * (t : ℂ)))⁻¹)) *
            f (x - t)) := by rw [h1]
    _ = Complex.exp (-(lam : ℂ) * (x : ℂ)) *
          ((t : ℂ) ^ ((α : ℂ) - 1) *
            (Complex.exp ((lam : ℂ) * (x : ℂ)) * (Complex.exp ((lam : ℂ) * (t : ℂ)))⁻¹ *
              f (x - t))) := by ring

/-- The damped tempered power kernel $K_{\alpha, \lambda}(t) = \mathbf{1}_{t > 0}
\Gamma(\alpha)^{-1} t^{\alpha - 1} e^{-\lambda t}$. -/
noncomputable def temperedPowerKernel (α lam : ℝ) (t : ℝ) : ℂ :=
  (Ioi (0 : ℝ)).indicator
    (fun s : ℝ ↦ (Real.Gamma α : ℂ)⁻¹ * ((s ^ (α - 1) * Real.exp (-(lam * s)) : ℝ) : ℂ)) t

lemma temperedPowerKernel_def (α lam t : ℝ) :
    temperedPowerKernel α lam t = (Ioi (0 : ℝ)).indicator
      (fun s : ℝ ↦ (Real.Gamma α : ℂ)⁻¹ * ((s ^ (α - 1) * Real.exp (-(lam * s)) : ℝ) : ℂ))
      t := rfl

/-- Integrability of `temperedPowerKernel α lam` on $\mathbb{R}$ for $\alpha > 0, \lambda > 0$. -/
theorem integrable_temperedPowerKernel {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Integrable (temperedPowerKernel α lam) volume := by
  rw [show temperedPowerKernel α lam = (Ioi (0 : ℝ)).indicator
      (fun s : ℝ ↦ (Real.Gamma α : ℂ)⁻¹ *
        (Complex.exp (-(lam : ℂ) * (s : ℂ)) * (s : ℂ) ^ ((α : ℂ) - 1))) from by
    ext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [temperedPowerKernel_def, indicator_of_mem ht]
      rw [Complex.ofReal_mul, Complex.ofReal_cpow (mem_Ioi.mp ht).le, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
      ring_nf
    · simp [temperedPowerKernel_def, ht],
    integrable_indicator_iff measurableSet_Ioi]
  exact (Complex.integrableOn_cexp_neg_mul_cpow_Ioi (μ := (α : ℂ))
    (by simpa using hα) (by simpa using hlam)).const_mul _

/-- Exact Fourier transform of `temperedPowerKernel α lam`:
$\mathcal{F}(K_{\alpha, \lambda})(\xi) = (\lambda + 2\pi i \xi)^{-\alpha}$. -/
theorem fourier_temperedPowerKernel {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (ξ : ℝ) :
    𝓕 (temperedPowerKernel α lam) ξ =
      ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (-(α : ℂ)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have hrew : (fun t : ℝ ↦ Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) •
        temperedPowerKernel α lam t) =
      (Ioi (0 : ℝ)).indicator (fun t : ℝ ↦ (Real.Gamma α : ℂ)⁻¹ *
        (Complex.exp (-((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * (t : ℂ)) *
          (t : ℂ) ^ ((α : ℂ) - 1))) := by
    ext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp only [temperedPowerKernel_def, indicator_of_mem ht, smul_eq_mul]
      have hcpow : ((t ^ (α - 1) : ℝ) : ℂ) = (t : ℂ) ^ ((α : ℂ) - 1) := by
        rw [Complex.ofReal_cpow (mem_Ioi.mp ht).le, Complex.ofReal_sub, Complex.ofReal_one]
      have hker : Complex.ofReal (t ^ (α - 1) * Real.exp (-(lam * t))) =
          (t : ℂ) ^ ((α : ℂ) - 1) * Complex.exp (-((lam : ℂ) * (t : ℂ))) := by
        rw [Complex.ofReal_mul, hcpow, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul]
      have hexp : Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
          Complex.exp (-((lam : ℂ) * (t : ℂ))) =
          Complex.exp (-((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) * (t : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      change Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
          ((Real.Gamma α : ℂ)⁻¹ * Complex.ofReal (t ^ (α - 1) * Real.exp (-(lam * t)))) = _
      rw [hker]
      calc Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
            ((Real.Gamma α : ℂ)⁻¹ *
              ((t : ℂ) ^ ((α : ℂ) - 1) * Complex.exp (-((lam : ℂ) * (t : ℂ)))))
          = (Real.Gamma α : ℂ)⁻¹ *
              ((Complex.exp (↑(-2 * Real.pi * t * ξ) * Complex.I) *
                  Complex.exp (-((lam : ℂ) * (t : ℂ)))) * (t : ℂ) ^ ((α : ℂ) - 1)) := by ring
        _ = _ := by rw [hexp]
    · simp [temperedPowerKernel_def, ht]
  rw [hrew, integral_indicator measurableSet_Ioi, integral_const_mul,
    Complex.integral_cexp_neg_mul_cpow_Ioi (μ := (α : ℂ))
      (s := (lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))
      (by simpa using hα) (by simpa using hlam),
    Complex.Gamma_ofReal]
  have hG : (Real.Gamma α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos hα).ne'
  field_simp [hG]

/-- `weylTemperedIntegral` as the convolution $K_{\alpha, \lambda} \star f$. -/
theorem weylTemperedIntegral_eq_convolution (α lam : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    weylTemperedIntegral α lam f x =
      (temperedPowerKernel α lam ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f) x := by
  rw [weylTemperedIntegral_def, MeasureTheory.convolution_def, ← integral_const_mul,
    ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : 0 < t
  · simp [temperedPowerKernel_def, ht, mul_assoc]
  · simp [temperedPowerKernel_def, ht]

/-- **Fourier multiplier theorem for `weylTemperedIntegral` on $L^1(\mathbb{R})$**: for
$\alpha > 0$, $\lambda > 0$, and $f \in L^1(\mathbb{R})$,
$\mathcal{F}(\mathbb{I}_+^{\alpha, \lambda} f)(\xi) =
(\lambda + 2\pi i \xi)^{-\alpha} (\mathcal{F} f)(\xi)$. -/
theorem fourier_weylTemperedIntegral {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {f : ℝ → ℂ}
    (hf : Integrable f volume) (ξ : ℝ) :
    𝓕 (weylTemperedIntegral α lam f) ξ =
      ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (-(α : ℂ)) * 𝓕 f ξ := by
  have heq : weylTemperedIntegral α lam f =
      temperedPowerKernel α lam ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f :=
    funext (weylTemperedIntegral_eq_convolution α lam f)
  rw [heq, Real.fourier_mul_convolution_eq (integrable_temperedPowerKernel hα hlam) hf ξ,
    fourier_temperedPowerKernel hα hlam ξ]

/-- **Integrability of `weylTemperedIntegral` on $L^1(\mathbb{R})$**: for $\alpha > 0$,
$\lambda > 0$, and $f \in L^1(\mathbb{R})$, $\mathbb{I}_+^{\alpha, \lambda} f \in L^1(\mathbb{R})$.
-/
theorem integrable_weylTemperedIntegral {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) {f : ℝ → ℂ}
    (hf : Integrable f volume) :
    Integrable (weylTemperedIntegral α lam f) volume := by
  have heq : weylTemperedIntegral α lam f =
      temperedPowerKernel α lam ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] f :=
    funext (weylTemperedIntegral_eq_convolution α lam f)
  rw [heq]
  exact (integrable_temperedPowerKernel hα hlam).integrable_convolution
    (ContinuousLinearMap.mul ℂ ℂ) hf

/-- Uniform Fourier multiplier bound: for $\nu \ge 0$ and $\lambda > 0$,
$\|(\lambda + 2\pi i \xi)^{-\nu}\| \le \lambda^{-\nu}$. -/
theorem norm_add_two_pi_I_mul_cpow_neg_le {ν lam : ℝ} (hν : 0 ≤ ν) (hlam : 0 < lam) (ξ : ℝ) :
    ‖((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (-(ν : ℂ))‖ ≤ lam ^ (-ν) := by
  have hre : 0 < ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)).re := by simpa using hlam
  rw [show (-(ν : ℂ)) = ((-ν : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real]
  have hge : lam ≤ ‖(lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖ := by
    calc lam = ((lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)).re := by simp
      _ ≤ ‖(lam : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)‖ := Complex.re_le_norm _
  exact Real.rpow_le_rpow_of_nonpos hlam hge (neg_nonpos.mpr hν)

/-- Whole-line tempered fractional derivative:
$(\mathbb{D}_+^{n, \nu, \lambda} f)(x) =
e^{-\lambda x} \frac{\mathrm{d}^n}{\mathrm{d}x^n}
(e^{\lambda x} (\mathbb{I}_+^{n - \nu, \lambda} f)(x))$. -/
noncomputable def weylTemperedDeriv (n : ℕ) (ν lam : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(lam : ℂ) * (x : ℂ)) *
    iteratedDeriv n (fun y : ℝ ↦ Complex.exp ((lam : ℂ) * (y : ℂ)) *
      weylTemperedIntegral ((n : ℝ) - ν) lam f y) x

lemma weylTemperedDeriv_def (n : ℕ) (ν lam : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    weylTemperedDeriv n ν lam f x =
      Complex.exp (-(lam : ℂ) * (x : ℂ)) *
        iteratedDeriv n (fun y : ℝ ↦ Complex.exp ((lam : ℂ) * (y : ℂ)) *
          weylTemperedIntegral ((n : ℝ) - ν) lam f y) x := rfl

/-- Exponential-conjugation identity between `weylTemperedDeriv` and `weylComplexDifferintegral`
for $\nu \ge 0$, $n = \lfloor \nu \rfloor_+ + 1$:
$(\mathbb{D}_+^{\lfloor \nu \rfloor_+ + 1, \nu, \lambda} f)(x) =
e^{-\lambda x} D_+^\nu (e^{\lambda \cdot} f)(x)$. -/
theorem weylTemperedDeriv_eq_weylComplexDifferintegral {ν : ℝ} (hν : 0 ≤ ν)
    (lam : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    weylTemperedDeriv (⌊ν⌋₊ + 1) ν lam f x =
      Complex.exp (-(lam : ℂ) * (x : ℂ)) *
        weylComplexDifferintegral (ν : ℂ) (fun s ↦ Complex.exp ((lam : ℂ) * (s : ℂ)) * f s) x := by
  have hre : 0 ≤ (ν : ℂ).re := by simpa using hν
  rw [weylTemperedDeriv_def, weylComplexDifferintegral_of_re_nonneg hre]
  congr 2
  ext y
  rw [weylTemperedIntegral_eq_exp_mul_weylComplexIntegral, ← mul_assoc, ← Complex.exp_add,
    neg_mul, add_neg_cancel, Complex.exp_zero, one_mul]
  congr 1; simp [Complex.ofReal_re]

/-- **Tempered Sobolev norm equivalence on `PaperLib.RealFracSobolev ℝ s` (`0 ≤ s`, `lam > 0`)**:
the inhomogeneous tempered Fourier weight $(\lambda^2 + (2\pi|\xi|)^2)^{s/2}$ is two-sidedly
equivalent to the Japanese bracket $(1 + \|\xi\|^2)^{s/2}$, so
`u ∈ H^s(ℝ)` iff $(\lambda^2 + (2\pi|\xi|)^2)^{s/2} \mathcal{F} u(\xi) \in L^2(\mathbb{R})$. -/
theorem memSobolev_iff_memLp_tempered_weight_smul_fourier {s lam : ℝ} (hs : 0 ≤ s) (hlam : 0 < lam)
    (v : Lp ℝ 2 (volume : Measure ℝ)) :
    TemperedDistribution.MemSobolev s 2
      (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp v)) ↔
      MemLp (fun ξ : ℝ ↦ ((lam ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) : ℝ) •
        (𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 (volume : Measure ℝ)) ξ) 2 volume := by
  have hmem_jb :
      TemperedDistribution.MemSobolev s 2
        (Lp.toTemperedDistribution (Complex.ofRealCLM.compLp v)) ↔
        MemLp (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) •
          (𝓕 (Complex.ofRealCLM.compLp v) : Lp ℂ 2 (volume : Measure ℝ)) ξ) 2 volume := by
    set w : ℝ → ℂ := fun ξ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ)
    have hw : w.HasTemperateGrowth := by fun_prop
    set F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (Complex.ofRealCLM.compLp v)
    rw [TemperedDistribution.memSobolev_iff_exists_smulLeftCLM_fourier,
      Lp.fourier_toTemperedDistribution_eq]
    constructor
    · rintro ⟨f', hf'⟩
      have hloc : LocallyIntegrable (fun ξ ↦ w ξ • F ξ) volume :=
        ((Lp.memLp F).locallyIntegrable one_le_two).continuous_smul (by fun_prop)
      have hae : (f' : ℝ → ℂ) =ᵐ[volume] fun ξ ↦ w ξ • F ξ :=
        Lp.ae_eq_of_toTemperedDistribution_apply_eq f' hloc fun φ ↦ by
          rw [← hf', Lp.smulLeftCLM_toTemperedDistribution_apply hw F φ]
      exact (Lp.memLp f').ae_eq hae
    · intro hmem
      refine ⟨hmem.toLp _, ?_⟩
      ext φ
      rw [Lp.smulLeftCLM_toTemperedDistribution_apply hw F φ, Lp.toTemperedDistribution_apply]
      exact integral_congr_ae (hmem.coeFn_toLp.mono fun ξ hξ ↦ by simp only [hξ, w])
  rw [hmem_jb]
  set F : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 (Complex.ofRealCLM.compLp v)
  have hmeas_t : AEStronglyMeasurable
      (fun ξ : ℝ ↦ ((lam ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) : ℝ) • F ξ) volume :=
    ((by fun_prop : Continuous fun ξ : ℝ ↦
      (lam ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2))).aestronglyMeasurable.smul
        (Lp.aestronglyMeasurable F)
  have hmeas_jb : AEStronglyMeasurable
      (fun ξ : ℝ ↦ (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) • F ξ) volume :=
    (Complex.continuous_ofReal.comp
      (by fun_prop : Continuous fun ξ : ℝ ↦ (1 + ‖ξ‖ ^ 2) ^ (s / 2))).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable F)
  set C₁ : ℝ := max (lam ^ 2) ((2 * Real.pi) ^ 2)
  set C₂ : ℝ := max (lam ^ (-2 : ℝ)) ((2 * Real.pi) ^ (-2 : ℝ))
  have hC₁ : 0 < C₁ := lt_max_of_lt_left (sq_pos_of_pos hlam)
  have hC₂ : 0 < C₂ := lt_max_of_lt_left (Real.rpow_pos_of_pos hlam _)
  constructor
  · intro hjb
    refine (hjb.const_smul (C₁ ^ (s / 2) : ℝ)).mono hmeas_t (.of_forall fun ξ ↦ ?_)
    have hle : lam ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2 ≤ C₁ * (1 + ‖ξ‖ ^ 2) := by
      have h1 : lam ^ 2 ≤ C₁ := le_max_left _ _
      have h2 : (2 * Real.pi) ^ 2 ≤ C₁ := le_max_right _ _
      rw [mul_pow, mul_add, mul_one]
      exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    have hrpow : (lam ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) ≤
        C₁ ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
      rw [← Real.mul_rpow hC₁.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hle (by positivity)
    rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hrpow (norm_nonneg _)
  · intro ht
    refine (ht.const_smul (C₂ ^ (s / 2) : ℝ)).mono hmeas_jb (.of_forall fun ξ ↦ ?_)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have h1 : (1 : ℝ) ≤ C₂ * lam ^ 2 := by
      have hle : lam ^ (-2 : ℝ) ≤ C₂ := le_max_left _ _
      calc (1 : ℝ) = lam ^ (-2 : ℝ) * lam ^ 2 := by
            rw [Real.rpow_neg hlam.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              inv_mul_cancel₀ (sq_pos_of_pos hlam).ne']
        _ ≤ C₂ * lam ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have h2 : ‖ξ‖ ^ 2 ≤ C₂ * (2 * Real.pi * ‖ξ‖) ^ 2 := by
      have hle : (2 * Real.pi) ^ (-2 : ℝ) ≤ C₂ := le_max_right _ _
      have hinv : (2 * Real.pi) ^ (-2 : ℝ) * (2 * Real.pi) ^ 2 = 1 := by
        rw [Real.rpow_neg h2pi_pos.le]
        have hsq : (2 * Real.pi) ^ (2 : ℝ) = (2 * Real.pi) ^ 2 := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hsq, inv_mul_cancel₀ (sq_pos_of_pos h2pi_pos).ne']
      calc ‖ξ‖ ^ 2 = ((2 * Real.pi) ^ (-2 : ℝ) * (2 * Real.pi) ^ 2) * ‖ξ‖ ^ 2 := by
            rw [hinv, one_mul]
        _ = (2 * Real.pi) ^ (-2 : ℝ) * (2 * Real.pi * ‖ξ‖) ^ 2 := by rw [mul_pow]; ring
        _ ≤ C₂ * (2 * Real.pi * ‖ξ‖) ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    have hle : 1 + ‖ξ‖ ^ 2 ≤ C₂ * (lam ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2) := by
      rw [mul_add]; exact add_le_add h1 h2
    have hrpow : (1 + ‖ξ‖ ^ 2) ^ (s / 2) ≤
        C₂ ^ (s / 2) * (lam ^ 2 + (2 * Real.pi * ‖ξ‖) ^ 2) ^ (s / 2) := by
      rw [← Real.mul_rpow hC₂.le (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hle (by positivity)
    rw [Pi.smul_apply, norm_smul, norm_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hrpow (norm_nonneg _)

/-- **Non-vacuity witness**: for $\lambda > 0$ and $\alpha > 0$, the damped exponential
$t \mapsto e^{-\lambda t}$ has positive tempered integral on $[a, x]$. -/
theorem temperedIntegralLeft_exp_neg_mul_self {α lam a x : ℝ} (hα : 0 < α) (hax : a ≤ x) :
    temperedIntegralLeft α lam a (fun t : ℝ ↦ Real.exp (-(lam * t))) x =
      Real.exp (-(lam * x)) * ((x - a) ^ α / Real.Gamma (α + 1)) := by
  rw [temperedIntegralLeft_def, smul_eq_mul]
  have hfun : (fun t : ℝ ↦ Real.exp (lam * t) • Real.exp (-(lam * t))) = fun _ ↦ (1 : ℝ) := by
    ext t; simp only [smul_eq_mul]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hfun, riemannLiouvilleIntegral_const hα hax 1, smul_eq_mul, mul_one]

/-- **Sharpness witness**: at $\lambda = 0$ and $\nu > 0$, the untempered Fourier symbol
$(2\pi i \xi)^{-\nu}$ is unbounded near $\xi = 0$. -/
theorem tempered_fourier_symbol_unbounded_at_zero_lam {ν : ℝ} (hν : 0 < ν) :
    ∀ C : ℝ, ∃ ξ : ℝ, ξ ≠ 0 ∧
      C < ‖((0 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (-(ν : ℂ))‖ := by
  intro C
  obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (max C 1)
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set ξ : ℝ := (((n : ℝ) + 1) ^ (ν⁻¹) * (2 * Real.pi))⁻¹
  have hξ_pos : 0 < ξ := by positivity
  refine ⟨ξ, hξ_pos.ne', ?_⟩
  have hnorm : ‖((0 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ (-(ν : ℂ))‖ =
      ((n : ℝ) + 1 : ℝ) := by
    rw [zero_add, show (-(ν : ℂ)) = ((-ν : ℝ) : ℂ) by push_cast; ring, Complex.norm_cpow_real,
      norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      show ‖(2 : ℂ)‖ = (2 : ℝ) by simp, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hξ_pos.le]
    have hval : 2 * Real.pi * ξ = ((n : ℝ) + 1) ^ (-ν⁻¹) := by
      dsimp [ξ]
      rw [mul_inv, mul_comm (((n : ℝ) + 1) ^ ν⁻¹)⁻¹, ← mul_assoc,
        mul_inv_cancel₀ (by positivity), one_mul, Real.rpow_neg hpos.le]
    have hprod : 2 * Real.pi * ξ = ((n : ℝ) + 1) ^ (-ν⁻¹) := hval
    have hmul : (2 : ℝ) * Real.pi * ξ = ((n : ℝ) + 1) ^ (-ν⁻¹) := hprod
    change (2 * Real.pi * ξ) ^ (-ν) = (n : ℝ) + 1
    rw [hmul, ← Real.rpow_mul hpos.le, show -ν⁻¹ * -ν = 1 by field_simp [hν.ne'], Real.rpow_one]
  rw [hnorm]
  have hn1 : max C 1 < (n : ℝ) := hn
  linarith [le_max_left C 1]

end WholeLineFourierSobolev

end MeasureTheory
