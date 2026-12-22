module

public import PaperLib.Analysis.FractionalCalculus.WeylDifferintegral
public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative

import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Right-Sided Half-Line Riemann–Liouville Differintegrals and Affine Scaling Laws

Develops two foundational tools for tempered fractional calculus on intervals and $\mathbb{R}$:

1. **Right-sided improper Riemann–Liouville differintegrals on $(x, +\infty)$**:
   `MeasureTheory.riemannLiouvilleIntegralRightInf` ($I_-^\alpha f(x)$), its integrability predicate
   `MeasureTheory.RiemannLiouvilleIntegrableRightInf`, the arbitrary-order right-sided derivative
   `MeasureTheory.riemannLiouvilleDerivRightInfOrder` ($D_-^{n, \nu} f(x)$), algebraic APIs,
   reflection duality with `MeasureTheory.weylComplexIntegral` and
   `MeasureTheory.weylComplexDifferintegral`, exponential eigenfunctions, and constant-function
   non-integrability witnesses.
2. **Affine scaling laws (`t ↦ f (lam * t)`, `0 < lam`)** for iterated derivatives and for all
   left- and right-sided finite-interval and infinite-interval Riemann–Liouville and Caputo
   fractional operators.

## Main declarations

- `MeasureTheory.riemannLiouvilleIntegralRightInf`,
  `MeasureTheory.RiemannLiouvilleIntegrableRightInf`,
  `MeasureTheory.riemannLiouvilleDerivRightInfOrder`: right-sided $(x, +\infty)$ Riemann–Liouville
  fractional integral, integrability predicate, and arbitrary-order fractional derivative.
- `MeasureTheory.riemannLiouvilleIntegralRightInf_eq_integral_Ioi_zero`,
  `MeasureTheory.riemannLiouvilleIntegralRightInf_comp_neg`,
  `MeasureTheory.riemannLiouvilleDerivRightInfOrder_comp_neg`: shift representation and reflection
  duality with whole-line left-sided Weyl operators.
- `MeasureTheory.riemannLiouvilleIntegralRightInf_exp_neg_mul`,
  `MeasureTheory.riemannLiouvilleDerivRightInfOrder_exp_neg_mul`,
  `MeasureTheory.not_riemannLiouvilleIntegrableRightInf_const`: exponential eigenfunctions and
  non-integrability witness for nonzero constants.
- `MeasureTheory.iteratedDeriv_comp_mul_left`, `MeasureTheory.riemannLiouvilleIntegral_comp_mul`,
  `MeasureTheory.riemannLiouvilleIntegralRight_comp_mul`,
  `MeasureTheory.riemannLiouvilleIntegralRightInf_comp_mul`,
  `MeasureTheory.riemannLiouvilleDerivOrder_comp_mul`,
  `MeasureTheory.riemannLiouvilleDerivRightOrder_comp_mul`,
  `MeasureTheory.caputoDerivOrder_comp_mul`, `MeasureTheory.caputoDerivRightOrder_comp_mul`,
  `MeasureTheory.riemannLiouvilleDerivRightInfOrder_comp_mul`: affine scaling laws (`0 < lam`).

## References

* Sheng Chen, Jie Shen, Li-Lian Wang, *Laguerre Functions and Their Applications to Tempered
  Fractional Differential Equations on Infinite Intervals*, arXiv:1703.04942 (2017) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace MeasureTheory

/-! ### Right-Sided Improper Riemann–Liouville Integral and Derivative on $(x, +\infty)$ -/

section RightInfOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Right-sided improper Riemann–Liouville fractional integral on $(x, +\infty)$:
$(I_-^\alpha f)(x) = \int_x^\infty \frac{(t - x)^{\alpha - 1}}{\Gamma(\alpha)} f(t)\,\mathrm{d}t$.
-/
noncomputable def riemannLiouvilleIntegralRightInf (α : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ∫ t in Ioi x, ((t - x) ^ (α - 1) / Real.Gamma α) • f t

/-- Definitional unfolding of `MeasureTheory.riemannLiouvilleIntegralRightInf`. -/
lemma riemannLiouvilleIntegralRightInf_def (α : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRightInf α f x =
      ∫ t in Ioi x, ((t - x) ^ (α - 1) / Real.Gamma α) • f t := rfl

/-- Shifted $(0, +\infty)$ representation of `riemannLiouvilleIntegralRightInf`:
$(I_-^\alpha f)(x) = \int_0^\infty \frac{s^{\alpha - 1}}{\Gamma(\alpha)} f(x + s)\,\mathrm{d}s$.
-/
theorem riemannLiouvilleIntegralRightInf_eq_integral_Ioi_zero (α : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRightInf α f x =
      ∫ s in Ioi (0 : ℝ), (s ^ (α - 1) / Real.Gamma α) • f (x + s) := by
  rw [riemannLiouvilleIntegralRightInf_def, ← integral_indicator measurableSet_Ioi,
    ← integral_indicator measurableSet_Ioi, ← integral_add_left_eq_self
      (fun t : ℝ ↦ (Ioi x).indicator (fun u ↦ ((u - x) ^ (α - 1) / Real.Gamma α) • f u) t)
      (μ := volume) x]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  by_cases hs : 0 < s
  · simp [hs, add_comm x s]
  · simp [hs, show ¬ x < x + s by linarith]

/-- Integrability predicate for the right-sided improper Riemann–Liouville fractional integral of
order $\alpha$ at $x \in \mathbb{R}$. -/
def RiemannLiouvilleIntegrableRightInf (α : ℝ) (f : ℝ → E) (x : ℝ) : Prop :=
  IntegrableOn (fun t ↦ ((t - x) ^ (α - 1) / Real.Gamma α) • f t) (Ioi x)

/-- Unfolding equivalence for `MeasureTheory.RiemannLiouvilleIntegrableRightInf`. -/
@[simp, grind =] theorem riemannLiouvilleIntegrableRightInf_iff {α : ℝ} {f : ℝ → E} {x : ℝ} :
    RiemannLiouvilleIntegrableRightInf α f x ↔
      IntegrableOn (fun t ↦ ((t - x) ^ (α - 1) / Real.Gamma α) • f t) (Ioi x) := Iff.rfl

/-- Shifted $(0, +\infty)$ characterization of `RiemannLiouvilleIntegrableRightInf`. -/
theorem riemannLiouvilleIntegrableRightInf_iff_Ioi_zero {α : ℝ} {f : ℝ → E} {x : ℝ} :
    RiemannLiouvilleIntegrableRightInf α f x ↔
      IntegrableOn (fun s ↦ (s ^ (α - 1) / Real.Gamma α) • f (x + s)) (Ioi (0 : ℝ)) := by
  rw [riemannLiouvilleIntegrableRightInf_iff, ← integrable_indicator_iff measurableSet_Ioi,
    ← integrable_indicator_iff measurableSet_Ioi]
  have heq : (fun s : ℝ ↦ (Ioi x).indicator
        (fun t ↦ ((t - x) ^ (α - 1) / Real.Gamma α) • f t) (x + s)) =
      (Ioi (0 : ℝ)).indicator (fun s ↦ (s ^ (α - 1) / Real.Gamma α) • f (x + s)) := by
    ext s
    by_cases hs : 0 < s
    · simp [hs, add_comm x s]
    · simp [hs, show ¬ x < x + s by linarith]
  rw [← heq]
  exact ⟨fun h ↦ h.comp_add_left x, fun h ↦ by simpa using h.comp_add_left (-x)⟩

/-- The zero function satisfies `RiemannLiouvilleIntegrableRightInf` everywhere. -/
theorem riemannLiouvilleIntegrableRightInf_zero (α x : ℝ) :
    RiemannLiouvilleIntegrableRightInf α (0 : ℝ → E) x := by
  simp [RiemannLiouvilleIntegrableRightInf]

/-- `RiemannLiouvilleIntegrableRightInf` is closed under negation. -/
theorem RiemannLiouvilleIntegrableRightInf.neg {α x : ℝ} {f : ℝ → E}
    (hf : RiemannLiouvilleIntegrableRightInf α f x) :
    RiemannLiouvilleIntegrableRightInf α (-f) x := by
  rw [riemannLiouvilleIntegrableRightInf_iff] at hf ⊢
  simp_rw [Pi.neg_apply, smul_neg]
  exact hf.neg

/-- `RiemannLiouvilleIntegrableRightInf` is closed under real scalar multiplication. -/
theorem RiemannLiouvilleIntegrableRightInf.smul {α x : ℝ} {f : ℝ → E} (c : ℝ)
    (hf : RiemannLiouvilleIntegrableRightInf α f x) :
    RiemannLiouvilleIntegrableRightInf α (c • f) x := by
  rw [riemannLiouvilleIntegrableRightInf_iff] at hf ⊢
  simp_rw [Pi.smul_apply, smul_comm _ c]
  exact hf.smul c

/-- `RiemannLiouvilleIntegrableRightInf` is closed under addition. -/
theorem RiemannLiouvilleIntegrableRightInf.add {α x : ℝ} {f g : ℝ → E}
    (hf : RiemannLiouvilleIntegrableRightInf α f x)
    (hg : RiemannLiouvilleIntegrableRightInf α g x) :
    RiemannLiouvilleIntegrableRightInf α (f + g) x := by
  rw [riemannLiouvilleIntegrableRightInf_iff] at hf hg ⊢
  simp_rw [Pi.add_apply, smul_add]
  exact hf.add hg

/-- `RiemannLiouvilleIntegrableRightInf` is closed under subtraction. -/
theorem RiemannLiouvilleIntegrableRightInf.sub {α x : ℝ} {f g : ℝ → E}
    (hf : RiemannLiouvilleIntegrableRightInf α f x)
    (hg : RiemannLiouvilleIntegrableRightInf α g x) :
    RiemannLiouvilleIntegrableRightInf α (f - g) x := by
  rw [riemannLiouvilleIntegrableRightInf_iff] at hf hg ⊢
  simp_rw [Pi.sub_apply, smul_sub]
  exact hf.sub hg

/-- `riemannLiouvilleIntegralRightInf α f x` depends only on `f` on `Set.Ioi x`. -/
theorem riemannLiouvilleIntegralRightInf_congr {α x : ℝ} {f g : ℝ → E}
    (h : EqOn f g (Ioi x)) :
    riemannLiouvilleIntegralRightInf α f x = riemannLiouvilleIntegralRightInf α g x :=
  setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [h ht]

/-- `riemannLiouvilleIntegralRightInf` maps `0` to `0`. -/
@[simp, grind =] theorem riemannLiouvilleIntegralRightInf_zero (α x : ℝ) :
    riemannLiouvilleIntegralRightInf α (0 : ℝ → E) x = 0 := by
  simp [riemannLiouvilleIntegralRightInf_def]

/-- `riemannLiouvilleIntegralRightInf` commutes with negation. -/
@[simp, grind =] theorem riemannLiouvilleIntegralRightInf_neg (α : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRightInf α (-f) x = -riemannLiouvilleIntegralRightInf α f x := by
  simp [riemannLiouvilleIntegralRightInf_def, integral_neg]

/-- `riemannLiouvilleIntegralRightInf` commutes with real scalar multiplication. -/
@[simp, grind =] theorem riemannLiouvilleIntegralRightInf_const_smul (α c : ℝ) (f : ℝ → E)
    (x : ℝ) :
    riemannLiouvilleIntegralRightInf α (c • f) x = c • riemannLiouvilleIntegralRightInf α f x := by
  rw [riemannLiouvilleIntegralRightInf_def, riemannLiouvilleIntegralRightInf_def, ← integral_smul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ smul_comm _ c _

/-- Additivity of `riemannLiouvilleIntegralRightInf`. -/
theorem riemannLiouvilleIntegralRightInf_add {α x : ℝ} {f g : ℝ → E}
    (hf : RiemannLiouvilleIntegrableRightInf α f x)
    (hg : RiemannLiouvilleIntegrableRightInf α g x) :
    riemannLiouvilleIntegralRightInf α (f + g) x =
      riemannLiouvilleIntegralRightInf α f x + riemannLiouvilleIntegralRightInf α g x := by
  simp only [riemannLiouvilleIntegralRightInf_def, Pi.add_apply, smul_add]
  exact integral_add hf hg

/-- Subtractivity of `riemannLiouvilleIntegralRightInf`. -/
theorem riemannLiouvilleIntegralRightInf_sub {α x : ℝ} {f g : ℝ → E}
    (hf : RiemannLiouvilleIntegrableRightInf α f x)
    (hg : RiemannLiouvilleIntegrableRightInf α g x) :
    riemannLiouvilleIntegralRightInf α (f - g) x =
      riemannLiouvilleIntegralRightInf α f x - riemannLiouvilleIntegralRightInf α g x := by
  simp only [riemannLiouvilleIntegralRightInf_def, Pi.sub_apply, smul_sub]
  exact integral_sub hf hg

/-- At order $\alpha = 1$, `riemannLiouvilleIntegralRightInf 1 f x` reduces to
$\int_{(x, \infty)} f(t)\,\mathrm{d}t$. -/
@[simp, grind =] theorem riemannLiouvilleIntegralRightInf_one (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRightInf 1 f x = ∫ t in Ioi x, f t := by
  simp [riemannLiouvilleIntegralRightInf_def]

/-- Translation equivariance of `riemannLiouvilleIntegralRightInf`. -/
theorem riemannLiouvilleIntegralRightInf_comp_sub_right (α c : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleIntegralRightInf α (fun t ↦ f (t - c)) (x + c) =
      riemannLiouvilleIntegralRightInf α f x := by
  rw [riemannLiouvilleIntegralRightInf_eq_integral_Ioi_zero,
    riemannLiouvilleIntegralRightInf_eq_integral_Ioi_zero]
  exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
    rw [show x + c + s - c = x + s by ring]

/-- For $\alpha > 0$, `riemannLiouvilleIntegralRightInf` preserves nonnegativity on $(x, \infty)$.
-/
theorem riemannLiouvilleIntegralRightInf_nonneg {α x : ℝ} {f : ℝ → ℝ} (hα : 0 < α)
    (hf : ∀ t ∈ Ioi x, 0 ≤ f t) :
    0 ≤ riemannLiouvilleIntegralRightInf α f x := by
  refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
  have htx : 0 < t - x := sub_pos.mpr ht
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hft : 0 ≤ f t := hf t ht
  rw [smul_eq_mul]
  positivity

/-- Monotonicity of `riemannLiouvilleIntegralRightInf` for real-valued functions ordered pointwise
on $(x, \infty)$. -/
theorem riemannLiouvilleIntegralRightInf_mono_on {α x : ℝ} {f g : ℝ → ℝ} (hα : 0 < α)
    (hf : RiemannLiouvilleIntegrableRightInf α f x)
    (hg : RiemannLiouvilleIntegrableRightInf α g x) (hfg : ∀ t ∈ Ioi x, f t ≤ g t) :
    riemannLiouvilleIntegralRightInf α f x ≤ riemannLiouvilleIntegralRightInf α g x := by
  rw [← sub_nonneg, ← riemannLiouvilleIntegralRightInf_sub hg hf]
  exact riemannLiouvilleIntegralRightInf_nonneg hα fun t ht ↦ sub_nonneg.mpr (hfg t ht)

/-- Arbitrary-order right-sided improper Riemann–Liouville fractional derivative on $(x, +\infty)$:
$(D_-^{n, \nu} f)(x) = (-1)^n \frac{\mathrm{d}^n}{\mathrm{d}x^n} (I_-^{n - \nu} f)(x)$. -/
noncomputable def riemannLiouvilleDerivRightInfOrder (n : ℕ) (ν : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (-1 : ℝ) ^ n • iteratedDeriv n (riemannLiouvilleIntegralRightInf ((n : ℝ) - ν) f) x

/-- Definitional unfolding of `MeasureTheory.riemannLiouvilleDerivRightInfOrder`. -/
lemma riemannLiouvilleDerivRightInfOrder_def (n : ℕ) (ν : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivRightInfOrder n ν f x =
      (-1 : ℝ) ^ n • iteratedDeriv n (riemannLiouvilleIntegralRightInf ((n : ℝ) - ν) f) x := rfl

/-- At $n = 0$, `riemannLiouvilleDerivRightInfOrder 0 ν f x` reduces to
`riemannLiouvilleIntegralRightInf (-ν) f x`. -/
@[simp, grind =] theorem riemannLiouvilleDerivRightInfOrder_zero_nat (ν : ℝ) (f : ℝ → E)
    (x : ℝ) :
    riemannLiouvilleDerivRightInfOrder 0 ν f x = riemannLiouvilleIntegralRightInf (-ν) f x := by
  simp [riemannLiouvilleDerivRightInfOrder_def]

/-- At $n = 1$, `riemannLiouvilleDerivRightInfOrder 1 ν f x` reduces to
$-\frac{\mathrm{d}}{\mathrm{d}x} (I_-^{1 - \nu} f)(x)$. -/
@[simp, grind =] theorem riemannLiouvilleDerivRightInfOrder_one (ν : ℝ) (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivRightInfOrder 1 ν f x =
      -deriv (riemannLiouvilleIntegralRightInf (1 - ν) f) x := by
  simp [riemannLiouvilleDerivRightInfOrder_def]

/-- `riemannLiouvilleDerivRightInfOrder` maps `0` to `0`. -/
@[simp, grind =] theorem riemannLiouvilleDerivRightInfOrder_zero (n : ℕ) (ν x : ℝ) :
    riemannLiouvilleDerivRightInfOrder n ν (0 : ℝ → E) x = 0 := by
  rw [riemannLiouvilleDerivRightInfOrder_def,
    show riemannLiouvilleIntegralRightInf ((n : ℝ) - ν) (0 : ℝ → E) = 0 from
      funext (riemannLiouvilleIntegralRightInf_zero _),
    iteratedDeriv_const_zero, smul_zero]

/-- `riemannLiouvilleDerivRightInfOrder` commutes with negation. -/
@[simp, grind =] theorem riemannLiouvilleDerivRightInfOrder_neg (n : ℕ) (ν : ℝ) (f : ℝ → E)
    (x : ℝ) :
    riemannLiouvilleDerivRightInfOrder n ν (-f) x =
      -riemannLiouvilleDerivRightInfOrder n ν f x := by
  rw [riemannLiouvilleDerivRightInfOrder_def, riemannLiouvilleDerivRightInfOrder_def,
    show riemannLiouvilleIntegralRightInf ((n : ℝ) - ν) (-f) =
      -riemannLiouvilleIntegralRightInf ((n : ℝ) - ν) f from
      funext (riemannLiouvilleIntegralRightInf_neg _ _),
    iteratedDeriv_neg, smul_neg]

/-- `riemannLiouvilleDerivRightInfOrder` commutes with real scalar multiplication. -/
@[simp, grind =] theorem riemannLiouvilleDerivRightInfOrder_const_smul (n : ℕ) (ν c : ℝ)
    (f : ℝ → E) (x : ℝ) :
    riemannLiouvilleDerivRightInfOrder n ν (c • f) x =
      c • riemannLiouvilleDerivRightInfOrder n ν f x := by
  rw [riemannLiouvilleDerivRightInfOrder_def, riemannLiouvilleDerivRightInfOrder_def,
    show riemannLiouvilleIntegralRightInf ((n : ℝ) - ν) (c • f) =
      c • riemannLiouvilleIntegralRightInf ((n : ℝ) - ν) f from
      funext (riemannLiouvilleIntegralRightInf_const_smul _ _ _),
    iteratedDeriv_const_smul_field c _, smul_comm]

/-- Translation equivariance of `riemannLiouvilleDerivRightInfOrder`. -/
theorem riemannLiouvilleDerivRightInfOrder_comp_sub_right (n : ℕ) (ν c : ℝ) (f : ℝ → E)
    (x : ℝ) :
    riemannLiouvilleDerivRightInfOrder n ν (fun t ↦ f (t - c)) (x + c) =
      riemannLiouvilleDerivRightInfOrder n ν f x := by
  rw [riemannLiouvilleDerivRightInfOrder_def, riemannLiouvilleDerivRightInfOrder_def]
  congr 1
  have heq : riemannLiouvilleIntegralRightInf ((n : ℝ) - ν) (fun t ↦ f (t - c)) =
      fun y ↦ riemannLiouvilleIntegralRightInf ((n : ℝ) - ν) f (y - c) := by
    ext y
    simpa [sub_add_cancel] using
      riemannLiouvilleIntegralRightInf_comp_sub_right ((n : ℝ) - ν) c f (y - c)
  rw [heq]
  exact congrFun (iteratedDeriv_comp_sub_const n
    (riemannLiouvilleIntegralRightInf ((n : ℝ) - ν) f) c) (x + c) |>.trans (by
    rw [add_sub_cancel_right])

end RightInfOperators

/-! ### Reflection Duality with Whole-Line Weyl Operators and Exponential Witnesses -/

section RightInfReflectionAndWitnesses

/-- **Reflection duality** between the right-sided improper Riemann–Liouville integral on
$(x, +\infty)$ and the whole-line left-sided Weyl fractional integral on $(-\infty, -x)$:
$(I_-^\alpha (t \mapsto f(-t)))(x) = (D_+^{-\alpha} f)(-x)$. -/
theorem riemannLiouvilleIntegralRightInf_comp_neg (α : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    riemannLiouvilleIntegralRightInf α (fun t ↦ f (-t)) x =
      weylComplexIntegral (-((α : ℂ))) f (-x) := by
  rw [riemannLiouvilleIntegralRightInf_eq_integral_Ioi_zero, weylComplexIntegral_def,
    ← integral_const_mul, neg_neg, Complex.Gamma_ofReal]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  rw [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_cpow hs.le,
    Complex.ofReal_sub, Complex.ofReal_one, show (-x - s : ℝ) = -(x + s) by ring]
  ring

/-- Symmetric reflection duality: $(I_-^\alpha f)(x) = (D_+^{-\alpha}(t \mapsto f(-t)))(-x)$. -/
theorem riemannLiouvilleIntegralRightInf_eq_weylComplexIntegral_comp_neg (α : ℝ) (f : ℝ → ℂ)
    (x : ℝ) :
    riemannLiouvilleIntegralRightInf α f x =
      weylComplexIntegral (-((α : ℂ))) (fun t ↦ f (-t)) (-x) := by
  simpa using (riemannLiouvilleIntegralRightInf_comp_neg α (fun t ↦ f (-t)) x)

/-- **Reflection duality for arbitrary-order right-sided derivatives** when $\nu \ge 0$ and
$n = \lfloor \nu \rfloor_+ + 1$:
$(D_-^{n, \nu}(t \mapsto f(-t)))(x) = (\mathbb{D}_+^\nu f)(-x)$. -/
theorem riemannLiouvilleDerivRightInfOrder_comp_neg_eq_weyl {ν : ℝ} (hν : 0 ≤ ν) (f : ℝ → ℂ)
    (x : ℝ) :
    riemannLiouvilleDerivRightInfOrder (⌊ν⌋₊ + 1) ν (fun t ↦ f (-t)) x =
      weylComplexDifferintegral (ν : ℂ) f (-x) := by
  have hre : 0 ≤ (ν : ℂ).re := by simpa using hν
  rw [riemannLiouvilleDerivRightInfOrder_def, weylComplexDifferintegral_of_re_nonneg hre]
  have heq : riemannLiouvilleIntegralRightInf ((((⌊ν⌋₊ + 1 : ℕ) : ℝ) - ν)) (fun t ↦ f (-t)) =
      fun y ↦ weylComplexIntegral ((ν : ℂ) - ((⌊(ν : ℂ).re⌋₊ + 1 : ℕ) : ℂ)) f (-y) := by
    ext y
    rw [riemannLiouvilleIntegralRightInf_comp_neg]
    congr 2
    simp [Complex.ofReal_re]
  rw [heq]
  have hiter := iteratedDeriv_comp_neg (⌊ν⌋₊ + 1)
    (weylComplexIntegral ((ν : ℂ) - ((⌊(ν : ℂ).re⌋₊ + 1 : ℕ) : ℂ)) f) x
  rw [hiter, Complex.real_smul, Complex.real_smul]
  push_cast
  have hsign : (-1 : ℂ) ^ (⌊ν⌋₊ + 1) * (-1 : ℂ) ^ (⌊ν⌋₊ + 1) = 1 := by
    rw [← mul_pow]; norm_num
  rw [← mul_assoc, hsign, one_mul, Complex.ofReal_re]

/-- **Exponential eigenfunction for `riemannLiouvilleIntegralRightInf`**: on any real Banach space
$E$, for $\alpha > 0$, $c > 0$, $v \in E$, and $x \in \mathbb{R}$,
$(I_-^\alpha (t \mapsto e^{-c t} v))(x) = c^{-\alpha} e^{-c x} v$. -/
theorem riemannLiouvilleIntegralRightInf_exp_neg_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {α c : ℝ} (hα : 0 < α) (hc : 0 < c) (v : E) (x : ℝ) :
    riemannLiouvilleIntegralRightInf α (fun t : ℝ ↦ Real.exp (-(c * t)) • v) x =
      (c ^ (-α) * Real.exp (-(c * x))) • v := by
  rw [riemannLiouvilleIntegralRightInf_eq_integral_Ioi_zero]
  have hrew : (fun s : ℝ ↦ (s ^ (α - 1) / Real.Gamma α) • Real.exp (-(c * (x + s))) • v) =
      fun s : ℝ ↦ ((Real.exp (-(c * x)) / Real.Gamma α) *
        (s ^ (α - 1) * Real.exp (-(c * s)))) • v := by
    ext s
    rw [smul_smul, mul_add, neg_add, Real.exp_add]
    congr 1
    ring
  rw [hrew, integral_smul_const, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi hα hc, one_div, Real.inv_rpow hc.le,
    ← Real.rpow_neg hc.le]
  have hG : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  congr 1
  field_simp [hG]

private lemma iteratedDeriv_exp_neg_mul_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (c : ℝ) (w : E) (x : ℝ) :
    iteratedDeriv n (fun y : ℝ ↦ Real.exp (-(c * y)) • w) x =
      ((-c) ^ n * Real.exp (-(c * x))) • w := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun y : ℝ ↦ Real.exp (-(c * y)) • w) =
        fun y : ℝ ↦ Real.exp (-(c * y)) • ((-c) • w) := by
      ext y
      have hlin : HasDerivAt (fun u : ℝ ↦ -(c * u)) (-c) y := by
        simpa [mul_one] using HasDerivAt.fun_neg ((hasDerivAt_id' y).const_mul c)
      have hd : HasDerivAt (fun u : ℝ ↦ Real.exp (-(c * u)) • w)
          ((Real.exp (-(c * y)) * -c) • w) y := hlin.exp.smul_const w
      rw [hd.deriv, smul_smul, mul_comm]
    rw [hderiv, ih ((-c) • w), smul_smul, pow_succ']
    congr 1
    ring

/-- **Exponential eigenfunction for `riemannLiouvilleDerivRightInfOrder`**: on any real Banach
space $E$, for $n \in \mathbb{N}$, $\nu < n$, $c > 0$, $v \in E$, and $x \in \mathbb{R}$,
$(D_-^{n, \nu} (t \mapsto e^{-c t} v))(x) = c^\nu e^{-c x} v$. -/
theorem riemannLiouvilleDerivRightInfOrder_exp_neg_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (n : ℕ) {ν c : ℝ} (hν : ν < (n : ℝ)) (hc : 0 < c)
    (v : E) (x : ℝ) :
    riemannLiouvilleDerivRightInfOrder n ν (fun t : ℝ ↦ Real.exp (-(c * t)) • v) x =
      (c ^ ν * Real.exp (-(c * x))) • v := by
  rw [riemannLiouvilleDerivRightInfOrder_def]
  have heq : riemannLiouvilleIntegralRightInf ((n : ℝ) - ν)
      (fun t : ℝ ↦ Real.exp (-(c * t)) • v) =
      fun y : ℝ ↦ Real.exp (-(c * y)) • (c ^ (-((n : ℝ) - ν)) • v) := by
    ext y
    rw [riemannLiouvilleIntegralRightInf_exp_neg_mul (sub_pos.mpr hν) hc v y, smul_smul, mul_comm]
  rw [heq, iteratedDeriv_exp_neg_mul_smul, smul_smul, smul_smul]
  congr 1
  have hsign : (-1 : ℝ) ^ n * (-c) ^ n = c ^ n := by
    rw [← mul_pow]
    ring
  rw [← mul_assoc, hsign, ← Real.rpow_natCast c n, mul_right_comm, ← Real.rpow_add hc,
    show (n : ℝ) + -((n : ℝ) - ν) = ν by ring]

/-- **Sharpness / non-integrability witness**: on any real normed space $E$, for
$\alpha > 0$ and $v \ne 0$, the constant function $t \mapsto v$ fails
`RiemannLiouvilleIntegrableRightInf α (fun _ ↦ v) x`. -/
theorem not_riemannLiouvilleIntegrableRightInf_const {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ} (hα : 0 < α) {v : E} (hv : v ≠ 0) (x : ℝ) :
    ¬ RiemannLiouvilleIntegrableRightInf α (fun _ ↦ v) x := by
  intro hint
  rw [riemannLiouvilleIntegrableRightInf_iff_Ioi_zero] at hint
  have hnorm : IntegrableOn (fun s : ℝ ↦ (‖v‖ / Real.Gamma α) * s ^ (α - 1)) (Ioi (0 : ℝ)) := by
    refine IntegrableOn.congr_fun hint.norm (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hs _),
      abs_of_pos hG]
    ring
  have hpow : IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Ioi (0 : ℝ)) := by
    have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
    have hu : IsUnit (‖v‖ / Real.Gamma α) :=
      isUnit_iff_ne_zero.mpr (div_ne_zero (norm_ne_zero_iff.mpr hv) hG.ne')
    exact (integrable_const_mul_iff hu _).mp hnorm
  have hnot : ¬ IntegrableOn (fun s : ℝ ↦ s ^ (α - 1)) (Ioi (1 : ℝ)) := by
    rw [integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 1)]
    linarith
  exact hnot (hpow.mono_set (Ioi_subset_Ioi zero_le_one))

end RightInfReflectionAndWitnesses

/-! ### Affine Scaling Laws (`t ↦ f (λ * t)`, `λ > 0`) -/

section AffineScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unconditional iterated-derivative scaling law for `t ↦ f (c * t)` on any real normed space
$E$: $\frac{\mathrm{d}^n}{\mathrm{d}x^n}(f(c\,\cdot))(x) = c^n f^{(n)}(cx)$. -/
theorem iteratedDeriv_comp_mul_left (n : ℕ) (c : ℝ) (f : ℝ → E) (x : ℝ) :
    iteratedDeriv n (fun t ↦ f (c * t)) x = c ^ n • iteratedDeriv n f (c * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,
      show iteratedDeriv n (fun t ↦ f (c * t)) = fun y ↦ c ^ n • iteratedDeriv n f (c * y) from
        funext ih]
    change deriv ((c ^ n) • fun y ↦ iteratedDeriv n f (c * y)) x = _
    rw [deriv_const_smul_field, deriv_comp_mul_left, ← iteratedDeriv_succ, smul_smul, pow_succ']
    congr 1
    ring

/-- Affine scaling law for left-sided Riemann–Liouville fractional integrals: for $\lambda > 0$,
$(I_{a^+}^\alpha (f(\lambda\,\cdot)))(x) =
\lambda^{-\alpha} (I_{(\lambda a)^+}^\alpha f)(\lambda x)$. -/
theorem riemannLiouvilleIntegral_comp_mul {α a x lam : ℝ} (hlam : 0 < lam) (f : ℝ → E) :
    riemannLiouvilleIntegral α a (fun t ↦ f (lam * t)) x =
      lam ^ (-α) • riemannLiouvilleIntegral α (lam * a) f (lam * x) := by
  rcases le_or_gt x a with hle | hlt
  · rw [riemannLiouvilleIntegral_of_le hle,
      riemannLiouvilleIntegral_of_le (mul_le_mul_of_nonneg_left hle hlam.le), smul_zero]
  · rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
      ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hlt.le,
      ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left hlt.le hlam.le)]
    have hcongr :
        (∫ t in a..x, ((x - t) ^ (α - 1) / Real.Gamma α) • f (lam * t)) =
          ∫ t in a..x,
            (lam ^ (-(α - 1))) •
              (((lam * x - lam * t) ^ (α - 1) / Real.Gamma α) • f (lam * t)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hlt.le] at ht
      rcases eq_or_lt_of_le ht.2 with rfl | htx
      · simp only [sub_self]
        rw [smul_smul, ← mul_div_assoc]
        by_cases hα1 : α - 1 = 0
        · simp [sub_eq_zero.mp hα1]
        · simp [Real.zero_rpow hα1]
      · have hpos : 0 < x - t := sub_pos.mpr htx
        rw [smul_smul, ← mul_div_assoc, ← mul_sub, Real.mul_rpow hlam.le hpos.le, ← mul_assoc,
          ← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero, one_mul]
    have hcongr' :
        (∫ t in a..x, ((x - t) ^ (α - 1) / Real.Gamma α) • f (lam * t)) =
          lam ^ (-(α - 1)) •
            ∫ t in a..x, ((lam * x - lam * t) ^ (α - 1) / Real.Gamma α) • f (lam * t) := by
      rw [hcongr, intervalIntegral.integral_smul]
    rw [hcongr']
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun u ↦ ((lam * x - u) ^ (α - 1) / Real.Gamma α) • f u) (a := a) (b := x) hlam.ne'
    rw [hmul, smul_smul]
    congr 1
    rw [Real.rpow_neg hlam.le, Real.rpow_neg hlam.le, Real.rpow_sub hlam, Real.rpow_one]
    field_simp [hlam.ne']

/-- Affine scaling law for right-sided finite-interval Riemann–Liouville fractional integrals: for
$\lambda > 0$,
$(I_{b^-}^\alpha (f(\lambda\,\cdot)))(x) =
\lambda^{-\alpha} (I_{(\lambda b)^-}^\alpha f)(\lambda x)$. -/
theorem riemannLiouvilleIntegralRight_comp_mul {α b x lam : ℝ} (hlam : 0 < lam) (f : ℝ → E) :
    riemannLiouvilleIntegralRight α b (fun t ↦ f (lam * t)) x =
      lam ^ (-α) • riemannLiouvilleIntegralRight α (lam * b) f (lam * x) := by
  rw [riemannLiouvilleIntegralRight_eq_left_comp_sub α x b (fun t ↦ f (lam * t)) x]
  have heq : (fun s : ℝ ↦ f (lam * (x + b - s))) =
      fun s : ℝ ↦ (fun u ↦ f (lam * x + lam * b - u)) (lam * s) := by
    ext s; congr 1; ring
  have hleft := riemannLiouvilleIntegral_comp_mul (α := α) (a := x) (x := x + b - x) hlam
    (fun u ↦ f (lam * x + lam * b - u))
  rw [heq, hleft]
  have h1 : riemannLiouvilleIntegralRight α (lam * b) f (lam * x) =
      riemannLiouvilleIntegral α (lam * x) (fun u ↦ f (lam * x + lam * b - u)) (lam * b) := by
    simpa [sub_self] using
      riemannLiouvilleIntegralRight_eq_left_comp_sub α (lam * x) (lam * b) f (lam * x)
  rw [h1]
  simp [add_sub_cancel_left]

/-- Affine scaling law for right-sided improper Riemann–Liouville fractional integrals on
$(x, +\infty)$: for $\lambda > 0$,
$(I_-^\alpha (f(\lambda\,\cdot)))(x) = \lambda^{-\alpha} (I_-^\alpha f)(\lambda x)$. -/
theorem riemannLiouvilleIntegralRightInf_comp_mul {α x lam : ℝ} (hlam : 0 < lam) (f : ℝ → E) :
    riemannLiouvilleIntegralRightInf α (fun t ↦ f (lam * t)) x =
      lam ^ (-α) • riemannLiouvilleIntegralRightInf α f (lam * x) := by
  rw [riemannLiouvilleIntegralRightInf_eq_integral_Ioi_zero,
    riemannLiouvilleIntegralRightInf_eq_integral_Ioi_zero]
  have hcongr : (∫ s in Ioi (0 : ℝ), (s ^ (α - 1) / Real.Gamma α) • f (lam * (x + s))) =
      ∫ s in Ioi (0 : ℝ), lam ^ (-(α - 1)) •
        (((lam * s) ^ (α - 1) / Real.Gamma α) • f (lam * x + lam * s)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [smul_smul, ← mul_div_assoc, Real.mul_rpow hlam.le hs.le, ← mul_assoc,
      ← Real.rpow_add hlam, neg_add_cancel, Real.rpow_zero, one_mul, mul_add]
  rw [hcongr, integral_smul, integral_comp_mul_left_Ioi
      (fun u : ℝ ↦ (u ^ (α - 1) / Real.Gamma α) • f (lam * x + u)) 0 hlam,
    mul_zero, smul_smul]
  congr 1
  rw [Real.rpow_neg hlam.le, Real.rpow_neg hlam.le, Real.rpow_sub hlam, Real.rpow_one]
  field_simp [hlam.ne']

/-- Affine scaling law for arbitrary-order left-sided Riemann–Liouville fractional derivatives: for
$\lambda > 0$,
$(D_{a^+}^{n, \nu} (f(\lambda\,\cdot)))(x) =
\lambda^\nu (D_{(\lambda a)^+}^{n, \nu} f)(\lambda x)$. -/
theorem riemannLiouvilleDerivOrder_comp_mul {n : ℕ} {ν a x lam : ℝ} (hlam : 0 < lam)
    (f : ℝ → E) :
    riemannLiouvilleDerivOrder n ν a (fun t ↦ f (lam * t)) x =
      lam ^ ν • riemannLiouvilleDerivOrder n ν (lam * a) f (lam * x) := by
  rw [riemannLiouvilleDerivOrder_def, riemannLiouvilleDerivOrder_def]
  have heq : riemannLiouvilleIntegral ((n : ℝ) - ν) a (fun t ↦ f (lam * t)) =
      (lam ^ (-((n : ℝ) - ν))) •
        fun y ↦ riemannLiouvilleIntegral ((n : ℝ) - ν) (lam * a) f (lam * y) := by
    ext y
    exact riemannLiouvilleIntegral_comp_mul hlam f
  rw [heq, iteratedDeriv_const_smul_field, iteratedDeriv_comp_mul_left, smul_smul]
  congr 1
  rw [mul_comm, ← Real.rpow_natCast lam n, ← Real.rpow_add hlam,
    show (n : ℝ) + -((n : ℝ) - ν) = ν by ring]

/-- Affine scaling law for order-$1$ left-sided Riemann–Liouville fractional derivatives: for
$\lambda > 0$,
$(D_{a^+}^\nu (f(\lambda\,\cdot)))(x) = \lambda^\nu (D_{(\lambda a)^+}^\nu f)(\lambda x)$. -/
theorem riemannLiouvilleDeriv_comp_mul {ν a x lam : ℝ} (hlam : 0 < lam) (f : ℝ → E) :
    riemannLiouvilleDeriv ν a (fun t ↦ f (lam * t)) x =
      lam ^ ν • riemannLiouvilleDeriv ν (lam * a) f (lam * x) := by
  simpa using riemannLiouvilleDerivOrder_comp_mul (n := 1) hlam f

/-- Affine scaling law for arbitrary-order right-sided finite-interval Riemann–Liouville
fractional derivatives: for $\lambda > 0$,
$(D_{b^-}^{n, \nu} (f(\lambda\,\cdot)))(x) =
\lambda^\nu (D_{(\lambda b)^-}^{n, \nu} f)(\lambda x)$. -/
theorem riemannLiouvilleDerivRightOrder_comp_mul {n : ℕ} {ν b x lam : ℝ} (hlam : 0 < lam)
    (f : ℝ → E) :
    riemannLiouvilleDerivRightOrder n ν b (fun t ↦ f (lam * t)) x =
      lam ^ ν • riemannLiouvilleDerivRightOrder n ν (lam * b) f (lam * x) := by
  rw [riemannLiouvilleDerivRightOrder_def, riemannLiouvilleDerivRightOrder_def]
  have heq : riemannLiouvilleIntegralRight ((n : ℝ) - ν) b (fun t ↦ f (lam * t)) =
      (lam ^ (-((n : ℝ) - ν))) •
        fun y ↦ riemannLiouvilleIntegralRight ((n : ℝ) - ν) (lam * b) f (lam * y) := by
    ext y
    exact riemannLiouvilleIntegralRight_comp_mul hlam f
  rw [heq, iteratedDeriv_const_smul_field, iteratedDeriv_comp_mul_left, smul_smul, smul_smul,
    smul_smul]
  congr 1
  rw [mul_assoc, mul_comm (lam ^ (-((n : ℝ) - ν))), ← Real.rpow_natCast lam n,
    ← Real.rpow_add hlam, mul_comm ((-1 : ℝ) ^ n), show (n : ℝ) + -((n : ℝ) - ν) = ν by ring]

/-- Affine scaling law for arbitrary-order left-sided Caputo fractional derivatives: for
$\lambda > 0$,
$({}^C D_{a^+}^{n, \gamma} (f(\lambda\,\cdot)))(x) =
\lambda^\gamma ({}^C D_{(\lambda a)^+}^{n, \gamma} f)(\lambda x)$. -/
theorem caputoDerivOrder_comp_mul {n : ℕ} {γ a x lam : ℝ} (hlam : 0 < lam) (f : ℝ → E) :
    caputoDerivOrder n γ a (fun t ↦ f (lam * t)) x =
      lam ^ γ • caputoDerivOrder n γ (lam * a) f (lam * x) := by
  rw [caputoDerivOrder_def, caputoDerivOrder_def]
  have heq : iteratedDeriv n (fun t ↦ f (lam * t)) =
      (lam ^ n) • fun t ↦ iteratedDeriv n f (lam * t) := by
    ext t
    exact iteratedDeriv_comp_mul_left n lam f t
  rw [heq, riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_comp_mul hlam,
    smul_smul, ← Real.rpow_natCast lam n, ← Real.rpow_add hlam,
    show (n : ℝ) + -((n : ℝ) - γ) = γ by ring]

/-- Affine scaling law for order-$1$ left-sided Caputo fractional derivatives: for $\lambda > 0$,
$({}^C D_{a^+}^\gamma (f(\lambda\,\cdot)))(x) =
\lambda^\gamma ({}^C D_{(\lambda a)^+}^\gamma f)(\lambda x)$. -/
theorem caputoDeriv_comp_mul {γ a x lam : ℝ} (hlam : 0 < lam) (f : ℝ → E) :
    caputoDeriv γ a (fun t ↦ f (lam * t)) x =
      lam ^ γ • caputoDeriv γ (lam * a) f (lam * x) := by
  simpa using caputoDerivOrder_comp_mul (n := 1) hlam f

/-- Affine scaling law for arbitrary-order right-sided finite-interval Caputo fractional
derivatives: for $\lambda > 0$,
$({}^C D_{b^-}^{n, \gamma} (f(\lambda\,\cdot)))(x) =
\lambda^\gamma ({}^C D_{(\lambda b)^-}^{n, \gamma} f)(\lambda x)$. -/
theorem caputoDerivRightOrder_comp_mul {n : ℕ} {γ b x lam : ℝ} (hlam : 0 < lam) (f : ℝ → E) :
    caputoDerivRightOrder n γ b (fun t ↦ f (lam * t)) x =
      lam ^ γ • caputoDerivRightOrder n γ (lam * b) f (lam * x) := by
  rw [caputoDerivRightOrder_def, caputoDerivRightOrder_def]
  have heq : iteratedDeriv n (fun t ↦ f (lam * t)) =
      (lam ^ n) • fun t ↦ iteratedDeriv n f (lam * t) := by
    ext t
    exact iteratedDeriv_comp_mul_left n lam f t
  rw [heq, riemannLiouvilleIntegralRight_smul, riemannLiouvilleIntegralRight_comp_mul hlam,
    smul_smul, smul_smul, smul_smul]
  congr 1
  rw [mul_assoc, ← Real.rpow_natCast lam n, ← Real.rpow_add hlam, mul_comm ((-1 : ℝ) ^ n),
    show (n : ℝ) + -((n : ℝ) - γ) = γ by ring]

/-- Affine scaling law for arbitrary-order right-sided improper Riemann–Liouville fractional
derivatives on $(x, +\infty)$: for $\lambda > 0$,
$(D_-^{n, \nu} (f(\lambda\,\cdot)))(x) = \lambda^\nu (D_-^{n, \nu} f)(\lambda x)$. -/
theorem riemannLiouvilleDerivRightInfOrder_comp_mul {n : ℕ} {ν x lam : ℝ} (hlam : 0 < lam)
    (f : ℝ → E) :
    riemannLiouvilleDerivRightInfOrder n ν (fun t ↦ f (lam * t)) x =
      lam ^ ν • riemannLiouvilleDerivRightInfOrder n ν f (lam * x) := by
  rw [riemannLiouvilleDerivRightInfOrder_def, riemannLiouvilleDerivRightInfOrder_def]
  have heq : riemannLiouvilleIntegralRightInf ((n : ℝ) - ν) (fun t ↦ f (lam * t)) =
      (lam ^ (-((n : ℝ) - ν))) •
        fun y ↦ riemannLiouvilleIntegralRightInf ((n : ℝ) - ν) f (lam * y) := by
    ext y
    exact riemannLiouvilleIntegralRightInf_comp_mul hlam f
  rw [heq, iteratedDeriv_const_smul_field, iteratedDeriv_comp_mul_left, smul_smul, smul_smul,
    smul_smul]
  congr 1
  rw [mul_assoc, mul_comm (lam ^ (-((n : ℝ) - ν))), ← Real.rpow_natCast lam n,
    ← Real.rpow_add hlam, mul_comm ((-1 : ℝ) ^ n), show (n : ℝ) + -((n : ℝ) - ν) = ν by ring]

end AffineScaling

end MeasureTheory
