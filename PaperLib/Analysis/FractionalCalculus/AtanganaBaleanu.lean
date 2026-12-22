module

public import PaperLib.Analysis.FractionalCalculus.PrabhakarOperator
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import PaperLib.Analysis.FractionalCalculus.PrabhakarInversion
import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.RingTheory.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Atangana–Baleanu Fractional Integrals, Derivatives, Inversion, and Lipschitz Regularity

Develops left-sided Atangana–Baleanu fractional integrals and derivatives with nonsingular
Mittag-Leffler memory kernels on real normed and Banach spaces, their Prabhakar kernel action
and sharpness witnesses, and fundamental left/right inversion theorems together with Lipschitz
regularity on `AbsolutelyContinuousOnInterval`.

Scalar integration by parts, extremum principles, the fractional Kato inequality, and the
sub-critical Atangana–Baleanu Grönwall inequality live in
`PaperLib.Analysis.FractionalCalculus.AtanganaBaleanuGronwall`.

## Main declarations

- `MeasureTheory.atanganaBaleanuIntegral`, `MeasureTheory.atanganaBaleanuCaputoDeriv`,
  `MeasureTheory.atanganaBaleanuRLDeriv`: left-sided Atangana–Baleanu fractional integral and
  Caputo / Riemann–Liouville fractional derivatives anchored at `a` with normalization scalar `B`.
- `MeasureTheory.atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral`,
  `MeasureTheory.continuousOn_atanganaBaleanuIntegral`,
  `MeasureTheory.norm_atanganaBaleanuIntegral_le`,
  `MeasureTheory.continuousOn_atanganaBaleanuCaputoDeriv`,
  `MeasureTheory.atanganaBaleanuIntegral_nonneg`,
  `MeasureTheory.atanganaBaleanuIntegral_mono_on`: Prabhakar representation, compact-interval
  continuity, $L^\infty$ norm bound, and scalar positivity/monotonicity.
- `MeasureTheory.atanganaBaleanuRLDeriv_prabhakarKernel_sub`,
  `MeasureTheory.atanganaBaleanuCaputoDeriv_prabhakarKernel_sub`,
  `MeasureTheory.atanganaBaleanuCaputoDeriv_complex_prabhakarKernel_sub`: parameter-shift action
  on real and complex causal Prabhakar kernels, with sharpness witnesses.
- `MeasureTheory.atanganaBaleanuIntegral_atanganaBaleanuCaputoDeriv`,
  `MeasureTheory.absolutelyContinuousOnInterval_atanganaBaleanuIntegral`,
  `MeasureTheory.atanganaBaleanuCaputoDeriv_atanganaBaleanuIntegral`,
  `MeasureTheory.lipschitzOnWith_atanganaBaleanuIntegral`: left and right inversion on
  `AbsolutelyContinuousOnInterval` and compact-interval Lipschitz preservation.

## References

* Kishor D. Kucche, Sagar T. Sutar, *Analysis of Nonlinear Fractional Differential Equations
  Involving Atangana-Baleanu-Caputo Derivative*, arXiv:2007.09132 (2020) (source licensed under
  CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped NNReal Real Topology

namespace MeasureTheory

/-! ### Part 1: Operators, Algebraic API, Continuity, and Monotonicity -/

section OperatorAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Left-sided Atangana–Baleanu fractional integral of order $\alpha \in \mathbb{R}$ anchored at
$a \in \mathbb{R}$ with normalization scalar $B \in \mathbb{R}$:
$({}^{\mathrm{AB}} I_{a^+}^\alpha f)(x) = \frac{1 - \alpha}{B} f(x) + \frac{\alpha}{B}
(I_{a^+}^\alpha f)(x)$. -/
@[expose] noncomputable def atanganaBaleanuIntegral (B α a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  ((1 - α) / B) • f x + (α / B) • riemannLiouvilleIntegral α a f x

/-- Definitional unfolding of `MeasureTheory.atanganaBaleanuIntegral`. -/
lemma atanganaBaleanuIntegral_def (B α a : ℝ) (f : ℝ → E) (x : ℝ) :
    atanganaBaleanuIntegral B α a f x =
      ((1 - α) / B) • f x + (α / B) • riemannLiouvilleIntegral α a f x := rfl

/-- When $x \le a$, `atanganaBaleanuIntegral B α a f x = ((1 - α) / B) • f x`. -/
@[grind =] theorem atanganaBaleanuIntegral_of_le {B α a x : ℝ} (h : x ≤ a) (f : ℝ → E) :
    atanganaBaleanuIntegral B α a f x = ((1 - α) / B) • f x := by
  rw [atanganaBaleanuIntegral_def, riemannLiouvilleIntegral_of_le h, smul_zero, add_zero]

@[simp, grind =] theorem atanganaBaleanuIntegral_same (B α a : ℝ) (f : ℝ → E) :
    atanganaBaleanuIntegral B α a f a = ((1 - α) / B) • f a :=
  atanganaBaleanuIntegral_of_le le_rfl f

@[simp, grind =] theorem atanganaBaleanuIntegral_zero (B α a x : ℝ) :
    atanganaBaleanuIntegral B α a (0 : ℝ → E) x = 0 := by simp [atanganaBaleanuIntegral_def]

@[simp, grind =] theorem atanganaBaleanuIntegral_neg (B α a : ℝ) (f : ℝ → E) (x : ℝ) :
    atanganaBaleanuIntegral B α a (-f) x = -atanganaBaleanuIntegral B α a f x := by
  simp only [atanganaBaleanuIntegral_def, Pi.neg_apply, riemannLiouvilleIntegral_neg, smul_neg]
  abel

@[simp, grind =] theorem atanganaBaleanuIntegral_const_smul (B α a c : ℝ) (f : ℝ → E) (x : ℝ) :
    atanganaBaleanuIntegral B α a (c • f) x = c • atanganaBaleanuIntegral B α a f x := by
  rw [atanganaBaleanuIntegral_def, atanganaBaleanuIntegral_def, Pi.smul_apply,
    riemannLiouvilleIntegral_const_smul, smul_add, smul_comm ((1 - α) / B) c, smul_comm (α / B) c]

/-- At order $\alpha = 1$, `atanganaBaleanuIntegral B 1 a f x = B⁻¹ • ∫ u in Ioo a x, f u`. -/
theorem atanganaBaleanuIntegral_one (B a : ℝ) (f : ℝ → E) (x : ℝ) :
    atanganaBaleanuIntegral B 1 a f x = B⁻¹ • ∫ u in Ioo a x, f u := by
  rw [atanganaBaleanuIntegral_def, sub_self, zero_div, zero_smul, zero_add, one_div,
    riemannLiouvilleIntegral_one]

/-- Additivity of `atanganaBaleanuIntegral` under `RiemannLiouvilleIntegrable`. -/
theorem atanganaBaleanuIntegral_add {B α a x : ℝ} {f g : ℝ → E}
    (hf : RiemannLiouvilleIntegrable α a f x) (hg : RiemannLiouvilleIntegrable α a g x) :
    atanganaBaleanuIntegral B α a (f + g) x =
      atanganaBaleanuIntegral B α a f x + atanganaBaleanuIntegral B α a g x := by
  rw [atanganaBaleanuIntegral_def, atanganaBaleanuIntegral_def, atanganaBaleanuIntegral_def,
    Pi.add_apply, riemannLiouvilleIntegral_add hf hg, smul_add, smul_add]; abel

/-- Subtractivity of `atanganaBaleanuIntegral` under `RiemannLiouvilleIntegrable`. -/
theorem atanganaBaleanuIntegral_sub {B α a x : ℝ} {f g : ℝ → E}
    (hf : RiemannLiouvilleIntegrable α a f x) (hg : RiemannLiouvilleIntegrable α a g x) :
    atanganaBaleanuIntegral B α a (f - g) x =
      atanganaBaleanuIntegral B α a f x - atanganaBaleanuIntegral B α a g x := by
  rw [atanganaBaleanuIntegral_def, atanganaBaleanuIntegral_def, atanganaBaleanuIntegral_def,
    Pi.sub_apply, riemannLiouvilleIntegral_sub hf hg, smul_sub, smul_sub]; abel

/-- Local congruence of `atanganaBaleanuIntegral` from pointwise equality at $x$ and on
$(a, x)$. -/
theorem atanganaBaleanuIntegral_congr {B α a x : ℝ} {f g : ℝ → E}
    (hf_eq : f x = g x) (h : EqOn f g (Ioo a x)) :
    atanganaBaleanuIntegral B α a f x = atanganaBaleanuIntegral B α a g x := by
  rw [atanganaBaleanuIntegral_def, atanganaBaleanuIntegral_def, hf_eq,
    riemannLiouvilleIntegral_congr h]

/-- `atanganaBaleanuIntegral B α a f` on `[a, b]` depends only on `f` on `[a, b]`. -/
theorem atanganaBaleanuIntegral_congr_Icc {B α a b : ℝ} {f g : ℝ → E}
    (h : EqOn f g (Icc a b)) :
    EqOn (atanganaBaleanuIntegral B α a f) (atanganaBaleanuIntegral B α a g) (Icc a b) :=
  fun _ hx ↦ by
    rw [atanganaBaleanuIntegral_def, atanganaBaleanuIntegral_def, h hx,
      riemannLiouvilleIntegral_congr fun _ ht ↦ h ⟨ht.1.le, ht.2.le.trans hx.2⟩]

/-- For $\alpha > 0$, $a \le b$, and $f$ continuous on $[a, b]$,
`atanganaBaleanuIntegral B α a f` is continuous on $[a, b]$. -/
theorem continuousOn_atanganaBaleanuIntegral {B α a b : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (atanganaBaleanuIntegral B α a f) (Icc a b) :=
  (hf.const_smul ((1 - α) / B)).add
    ((continuousOn_riemannLiouvilleIntegral hα hab hf).const_smul (α / B))

/-- Quantitative $L^\infty$ norm bound for `atanganaBaleanuIntegral` on $[a, x]$. -/
theorem norm_atanganaBaleanuIntegral_le {B α a x M : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) (hax : a ≤ x)
    (hM : ∀ s ∈ Icc a x, ‖f s‖ ≤ M) :
    ‖atanganaBaleanuIntegral B α a f x‖ ≤
      ((1 - α) / B + (x - a) ^ α / (B * Real.Gamma α)) * M := by
  have h1 : 0 ≤ (1 - α) / B := div_nonneg (sub_nonneg.mpr hα1) hB.le
  have h2 : 0 ≤ α / B := div_nonneg hα.le hB.le
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hrl := norm_riemannLiouvilleIntegral_le hα hax fun s hs ↦ hM s (Ioo_subset_Icc_self hs)
  have hterm1 : ‖((1 - α) / B) • f x‖ ≤ ((1 - α) / B) * M := by
    rw [norm_smul, Real.norm_of_nonneg h1]; exact mul_le_mul_of_nonneg_left (hM x ⟨hax, le_rfl⟩) h1
  have hterm2 : ‖(α / B) • riemannLiouvilleIntegral α a f x‖ ≤
      ((x - a) ^ α / (B * Real.Gamma α)) * M := by
    rw [norm_smul, Real.norm_of_nonneg h2]; refine (mul_le_mul_of_nonneg_left hrl h2).trans_eq ?_
    rw [Real.Gamma_add_one hα.ne']; field_simp [hα.ne', hB.ne', hG.ne']
  rw [atanganaBaleanuIntegral_def]
  exact (norm_add_le _ _).trans ((add_le_add hterm1 hterm2).trans_eq (by ring))

/-- Left-sided Caputo-type Atangana–Baleanu fractional derivative of order $\alpha \in \mathbb{R}$
anchored at $a \in \mathbb{R}$ with normalization scalar $B \in \mathbb{R}$:
$({}^{\mathrm{ABC}} D_{a^+}^\alpha f)(x) = \frac{B}{1 - \alpha} \int_{(a, x)}
E_\alpha\bigl(-\frac{\alpha}{1 - \alpha}(x - s)^\alpha\bigr) f'(s)\,\mathrm{d}s$. -/
@[expose] noncomputable def atanganaBaleanuCaputoDeriv (B α a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (B / (1 - α)) • ∫ s in Ioo a x,
    Real.mittagLefflerOne α (-(α / (1 - α)) * (x - s) ^ α) • deriv f s

/-- Definitional unfolding of `MeasureTheory.atanganaBaleanuCaputoDeriv`. -/
lemma atanganaBaleanuCaputoDeriv_def (B α a : ℝ) (f : ℝ → E) (x : ℝ) :
    atanganaBaleanuCaputoDeriv B α a f x = (B / (1 - α)) • ∫ s in Ioo a x,
      Real.mittagLefflerOne α (-(α / (1 - α)) * (x - s) ^ α) • deriv f s := rfl

/-- Exact Prabhakar fractional integral bridge for `atanganaBaleanuCaputoDeriv`. -/
theorem atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral (B α a : ℝ) (f : ℝ → E) (x : ℝ) :
    atanganaBaleanuCaputoDeriv B α a f x =
      (B / (1 - α)) • prabhakarIntegral α 1 (-(α / (1 - α))) 1 a (deriv f) x := by
  rw [atanganaBaleanuCaputoDeriv_def, prabhakarIntegral_def]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
  rw [Real.prabhakarKernel_def, sub_self, Real.rpow_zero, one_mul, Real.prabhakar_one_gamma,
    ← Real.mittagLefflerOne_def]

@[grind =] theorem atanganaBaleanuCaputoDeriv_of_le {B α a x : ℝ} (h : x ≤ a) (f : ℝ → E) :
    atanganaBaleanuCaputoDeriv B α a f x = 0 := by
  rw [atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral, prabhakarIntegral_of_le h, smul_zero]

@[simp, grind =] theorem atanganaBaleanuCaputoDeriv_same (B α a : ℝ) (f : ℝ → E) :
    atanganaBaleanuCaputoDeriv B α a f a = 0 := atanganaBaleanuCaputoDeriv_of_le le_rfl f

@[simp, grind =] theorem atanganaBaleanuCaputoDeriv_zero (B α a x : ℝ) :
    atanganaBaleanuCaputoDeriv B α a (0 : ℝ → E) x = 0 := by
  rw [atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
    show deriv (0 : ℝ → E) = 0 from funext fun s ↦ deriv_const s (0 : E),
    prabhakarIntegral_zero, smul_zero]

private lemma deriv_neg_fun (f : ℝ → E) : deriv (-f) = -deriv f := funext fun _ ↦ deriv.neg

private lemma deriv_const_smul_fun (c : ℝ) (f : ℝ → E) : deriv (c • f) = c • deriv f :=
  funext fun s ↦ by
    have h := iteratedDeriv_const_smul_field (F := E) c f (n := 1) (x := s)
    rw [iteratedDeriv_one, iteratedDeriv_one] at h; exact h

@[simp, grind =] theorem atanganaBaleanuCaputoDeriv_neg (B α a : ℝ) (f : ℝ → E) (x : ℝ) :
    atanganaBaleanuCaputoDeriv B α a (-f) x = -atanganaBaleanuCaputoDeriv B α a f x := by
  rw [atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
    atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral, deriv_neg_fun, prabhakarIntegral_neg,
    smul_neg]

@[simp, grind =] theorem atanganaBaleanuCaputoDeriv_const_smul
    (B α a c : ℝ) (f : ℝ → E) (x : ℝ) :
    atanganaBaleanuCaputoDeriv B α a (c • f) x = c • atanganaBaleanuCaputoDeriv B α a f x := by
  rw [atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
    atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral, deriv_const_smul_fun,
    prabhakarIntegral_const_smul, smul_comm]

@[simp] theorem atanganaBaleanuCaputoDeriv_const (B α a : ℝ) (c : E) (x : ℝ) :
    atanganaBaleanuCaputoDeriv B α a (fun _ ↦ c) x = 0 := by
  rw [atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
    show deriv (fun _ : ℝ ↦ c) = 0 from funext fun s ↦ deriv_const s c,
    prabhakarIntegral_zero, smul_zero]

@[simp] theorem atanganaBaleanuCaputoDeriv_add_const (B α a : ℝ) (f : ℝ → E) (c : E) (x : ℝ) :
    atanganaBaleanuCaputoDeriv B α a (fun t ↦ f t + c) x =
      atanganaBaleanuCaputoDeriv B α a f x := by
  rw [atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
    atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
    show deriv (fun t ↦ f t + c) = deriv f from funext fun _ ↦ deriv_add_const c]

@[simp] theorem atanganaBaleanuCaputoDeriv_sub_const (B α a : ℝ) (f : ℝ → E) (c : E) (x : ℝ) :
    atanganaBaleanuCaputoDeriv B α a (fun t ↦ f t - c) x =
      atanganaBaleanuCaputoDeriv B α a f x := by
  rw [atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
    atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
    show deriv (fun t ↦ f t - c) = deriv f from funext fun _ ↦ deriv_sub_const c]

/-- Local congruence of `atanganaBaleanuCaputoDeriv` from equality on $(a, x)$. -/
theorem atanganaBaleanuCaputoDeriv_congr {B α a x : ℝ} {f g : ℝ → E} (h : EqOn f g (Ioo a x)) :
    atanganaBaleanuCaputoDeriv B α a f x = atanganaBaleanuCaputoDeriv B α a g x := by
  rw [atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
    atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral]
  congr 1; exact prabhakarIntegral_congr (h.deriv isOpen_Ioo)

/-- `atanganaBaleanuCaputoDeriv B α a f` on `[a, b]` depends only on `f` on `[a, b]`. -/
theorem atanganaBaleanuCaputoDeriv_congr_Icc {B α a b : ℝ} {f g : ℝ → E}
    (h : EqOn f g (Icc a b)) :
    EqOn (atanganaBaleanuCaputoDeriv B α a f)
      (atanganaBaleanuCaputoDeriv B α a g) (Icc a b) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.1 with rfl | _
  · simp
  · rw [atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
      atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral]
    congr 1; refine prabhakarIntegral_congr fun s hs ↦ Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds hs.1 (hs.2.trans_le hx.2)] with t ht
    exact h (Ioo_subset_Icc_self ht)

/-- Additivity of `atanganaBaleanuCaputoDeriv` from kernel-weighted derivative integrability. -/
theorem atanganaBaleanuCaputoDeriv_add_of_integrableOn {B α a x : ℝ} {f g : ℝ → E}
    (hf_diff : DifferentiableOn ℝ f (Ioo a x)) (hg_diff : DifferentiableOn ℝ g (Ioo a x))
    (hf_int : IntegrableOn
      (fun u ↦ Real.prabhakarKernel α 1 (-(α / (1 - α))) 1 (x - u) • deriv f u) (Ioo a x))
    (hg_int : IntegrableOn
      (fun u ↦ Real.prabhakarKernel α 1 (-(α / (1 - α))) 1 (x - u) • deriv g u) (Ioo a x)) :
    atanganaBaleanuCaputoDeriv B α a (f + g) x =
      atanganaBaleanuCaputoDeriv B α a f x + atanganaBaleanuCaputoDeriv B α a g x := by
  rw [atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
    atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
    atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral, ← smul_add,
    ← prabhakarIntegral_add hf_int hg_int]
  congr 1; exact prabhakarIntegral_congr fun u hu ↦
    deriv_add (hf_diff.differentiableAt (Ioo_mem_nhds hu.1 hu.2))
      (hg_diff.differentiableAt (Ioo_mem_nhds hu.1 hu.2))

/-- Subtractivity of `atanganaBaleanuCaputoDeriv` from kernel-weighted derivative integrability. -/
theorem atanganaBaleanuCaputoDeriv_sub_of_integrableOn {B α a x : ℝ} {f g : ℝ → E}
    (hf_diff : DifferentiableOn ℝ f (Ioo a x)) (hg_diff : DifferentiableOn ℝ g (Ioo a x))
    (hf_int : IntegrableOn
      (fun u ↦ Real.prabhakarKernel α 1 (-(α / (1 - α))) 1 (x - u) • deriv f u) (Ioo a x))
    (hg_int : IntegrableOn
      (fun u ↦ Real.prabhakarKernel α 1 (-(α / (1 - α))) 1 (x - u) • deriv g u) (Ioo a x)) :
    atanganaBaleanuCaputoDeriv B α a (f - g) x =
      atanganaBaleanuCaputoDeriv B α a f x - atanganaBaleanuCaputoDeriv B α a g x := by
  rw [atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
    atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
    atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral, ← smul_sub,
    ← prabhakarIntegral_sub hf_int hg_int]
  congr 1; exact prabhakarIntegral_congr fun u hu ↦
    deriv_sub (hf_diff.differentiableAt (Ioo_mem_nhds hu.1 hu.2))
      (hg_diff.differentiableAt (Ioo_mem_nhds hu.1 hu.2))

/-- Additivity of `atanganaBaleanuCaputoDeriv` for $\alpha > 0$. -/
theorem atanganaBaleanuCaputoDeriv_add {B α a x : ℝ} {f g : ℝ → E} (hα : 0 < α)
    (hf_diff : ∀ᵐ s ∂volume.restrict (Ioo a x), DifferentiableAt ℝ f s)
    (hg_diff : ∀ᵐ s ∂volume.restrict (Ioo a x), DifferentiableAt ℝ g s)
    (hf_int : IntervalIntegrable (deriv f) volume a x)
    (hg_int : IntervalIntegrable (deriv g) volume a x) :
    atanganaBaleanuCaputoDeriv B α a (f + g) x =
      atanganaBaleanuCaputoDeriv B α a f x + atanganaBaleanuCaputoDeriv B α a g x := by
  rcases le_or_gt x a with hle | hax
  · simp [atanganaBaleanuCaputoDeriv_of_le hle]
  · rw [atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
      atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral,
      atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral, ← smul_add,
      ← prabhakarIntegral_add (integrableOn_prabhakarKernel_smul hα le_rfl hax.le hf_int)
        (integrableOn_prabhakarKernel_smul hα le_rfl hax.le hg_int),
      prabhakarIntegral_def, prabhakarIntegral_def]
    congr 1; refine integral_congr_ae ?_
    filter_upwards [hf_diff, hg_diff] with s hfs hgs
    rw [Pi.add_apply, deriv_add hfs hgs]

/-- Subtractivity of `atanganaBaleanuCaputoDeriv` for $\alpha > 0$. -/
theorem atanganaBaleanuCaputoDeriv_sub {B α a x : ℝ} {f g : ℝ → E} (hα : 0 < α)
    (hf_diff : ∀ᵐ s ∂volume.restrict (Ioo a x), DifferentiableAt ℝ f s)
    (hg_diff : ∀ᵐ s ∂volume.restrict (Ioo a x), DifferentiableAt ℝ g s)
    (hf_int : IntervalIntegrable (deriv f) volume a x)
    (hg_int : IntervalIntegrable (deriv g) volume a x) :
    atanganaBaleanuCaputoDeriv B α a (f - g) x =
      atanganaBaleanuCaputoDeriv B α a f x - atanganaBaleanuCaputoDeriv B α a g x := by
  have hg_neg : ∀ᵐ s ∂volume.restrict (Ioo a x), DifferentiableAt ℝ (-g) s := by
    filter_upwards [hg_diff] with s hs using hs.neg
  have hg_neg_int : IntervalIntegrable (deriv (-g)) volume a x := by
    rw [deriv_neg_fun]; exact hg_int.neg
  rw [sub_eq_add_neg, atanganaBaleanuCaputoDeriv_add hα hf_diff hg_neg hf_int hg_neg_int,
    atanganaBaleanuCaputoDeriv_neg, sub_eq_add_neg]

/-- Compact-interval continuity of `atanganaBaleanuCaputoDeriv`. -/
theorem continuousOn_atanganaBaleanuCaputoDeriv {B α a b : ℝ} {f : ℝ → E}
    (hα : 0 < α) (hab : a ≤ b) (hf : IntervalIntegrable (deriv f) volume a b) :
    ContinuousOn (atanganaBaleanuCaputoDeriv B α a f) (Icc a b) := by
  rw [show atanganaBaleanuCaputoDeriv B α a f =
      fun x ↦ (B / (1 - α)) • prabhakarIntegral α 1 (-(α / (1 - α))) 1 a (deriv f) x from
      funext (atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral B α a f)]
  exact (continuousOn_prabhakarIntegral_of_one_le hα le_rfl hab hf).const_smul (B / (1 - α))

/-- Left-sided Riemann–Liouville-type Atangana–Baleanu fractional derivative of order $\alpha$
anchored at $a$ with normalization scalar $B$. -/
@[expose] noncomputable def atanganaBaleanuRLDeriv (B α a : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  (B / (1 - α)) • deriv (prabhakarIntegral α 1 (-(α / (1 - α))) 1 a f) x

/-- Definitional unfolding of `MeasureTheory.atanganaBaleanuRLDeriv`. -/
lemma atanganaBaleanuRLDeriv_def (B α a : ℝ) (f : ℝ → E) (x : ℝ) :
    atanganaBaleanuRLDeriv B α a f x =
      (B / (1 - α)) • deriv (prabhakarIntegral α 1 (-(α / (1 - α))) 1 a f) x := rfl

@[simp, grind =] theorem atanganaBaleanuRLDeriv_zero (B α a x : ℝ) :
    atanganaBaleanuRLDeriv B α a (0 : ℝ → E) x = 0 := by
  rw [atanganaBaleanuRLDeriv_def,
    show prabhakarIntegral α 1 (-(α / (1 - α))) 1 a (0 : ℝ → E) = fun _ ↦ (0 : E) from
      funext (prabhakarIntegral_zero α 1 (-(α / (1 - α))) 1 a), deriv_const x (0 : E), smul_zero]

@[simp, grind =] theorem atanganaBaleanuRLDeriv_neg (B α a : ℝ) (f : ℝ → E) (x : ℝ) :
    atanganaBaleanuRLDeriv B α a (-f) x = -atanganaBaleanuRLDeriv B α a f x := by
  rw [atanganaBaleanuRLDeriv_def, atanganaBaleanuRLDeriv_def,
    show prabhakarIntegral α 1 (-(α / (1 - α))) 1 a (-f) =
      -prabhakarIntegral α 1 (-(α / (1 - α))) 1 a f from
        funext (prabhakarIntegral_neg α 1 (-(α / (1 - α))) 1 a f), deriv.neg, smul_neg]

@[simp, grind =] theorem atanganaBaleanuRLDeriv_const_smul (B α a c : ℝ) (f : ℝ → E) (x : ℝ) :
    atanganaBaleanuRLDeriv B α a (c • f) x = c • atanganaBaleanuRLDeriv B α a f x := by
  rw [atanganaBaleanuRLDeriv_def, atanganaBaleanuRLDeriv_def,
    show prabhakarIntegral α 1 (-(α / (1 - α))) 1 a (c • f) =
      c • prabhakarIntegral α 1 (-(α / (1 - α))) 1 a f from
        funext (prabhakarIntegral_const_smul α 1 (-(α / (1 - α))) 1 a c f),
    deriv_const_smul_fun, Pi.smul_apply, smul_comm]

end OperatorAPI

section FiniteDimOperatorAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Additivity of `atanganaBaleanuCaputoDeriv` on `AbsolutelyContinuousOnInterval` functions. -/
theorem atanganaBaleanuCaputoDeriv_add_of_absolutelyContinuousOnInterval
    {B α a x : ℝ} {f g : ℝ → E} (hα : 0 < α)
    (hf : AbsolutelyContinuousOnInterval f a x) (hg : AbsolutelyContinuousOnInterval g a x) :
    atanganaBaleanuCaputoDeriv B α a (f + g) x =
      atanganaBaleanuCaputoDeriv B α a f x + atanganaBaleanuCaputoDeriv B α a g x := by
  rcases le_or_gt x a with hle | hax
  · simp [atanganaBaleanuCaputoDeriv_of_le hle]
  · have hsub : Ioo a x ⊆ uIcc a x := Ioo_subset_Icc_self.trans (by rw [uIcc_of_le hax.le])
    have hae : ∀ {h : ℝ → E}, AbsolutelyContinuousOnInterval h a x →
        ∀ᵐ s ∂volume.restrict (Ioo a x), DifferentiableAt ℝ h s := fun hh ↦ by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hh.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with s hs hmem
      exact hs (hsub hmem)
    exact atanganaBaleanuCaputoDeriv_add hα (hae hf) (hae hg)
      hf.intervalIntegrable_deriv_of_finiteDimensional
      hg.intervalIntegrable_deriv_of_finiteDimensional

/-- Subtractivity of `atanganaBaleanuCaputoDeriv` on `AbsolutelyContinuousOnInterval`. -/
theorem atanganaBaleanuCaputoDeriv_sub_of_absolutelyContinuousOnInterval
    {B α a x : ℝ} {f g : ℝ → E} (hα : 0 < α)
    (hf : AbsolutelyContinuousOnInterval f a x) (hg : AbsolutelyContinuousOnInterval g a x) :
    atanganaBaleanuCaputoDeriv B α a (f - g) x =
      atanganaBaleanuCaputoDeriv B α a f x - atanganaBaleanuCaputoDeriv B α a g x := by
  rw [sub_eq_add_neg, atanganaBaleanuCaputoDeriv_add_of_absolutelyContinuousOnInterval hα hf hg.neg,
    atanganaBaleanuCaputoDeriv_neg, sub_eq_add_neg]

/-- Compact-interval continuity of `atanganaBaleanuCaputoDeriv` on
`AbsolutelyContinuousOnInterval`. -/
theorem continuousOn_atanganaBaleanuCaputoDeriv_of_absolutelyContinuousOnInterval
    {B α a b : ℝ} {f : ℝ → E} (hα : 0 < α) (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) :
    ContinuousOn (atanganaBaleanuCaputoDeriv B α a f) (Icc a b) :=
  continuousOn_atanganaBaleanuCaputoDeriv hα hab hf.intervalIntegrable_deriv_of_finiteDimensional

end FiniteDimOperatorAPI

section ScalarMonotonicity

/-- Nonnegativity of `atanganaBaleanuIntegral` for $0 < \alpha \le 1$, $B > 0$, and $a \le x$. -/
theorem atanganaBaleanuIntegral_nonneg {B α a x : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) (hax : a ≤ x) (hf : ∀ t ∈ Icc a x, 0 ≤ f t) :
    0 ≤ atanganaBaleanuIntegral B α a f x := by
  rw [atanganaBaleanuIntegral_def]
  have h1 : 0 ≤ (1 - α) / B := div_nonneg (sub_nonneg.mpr hα1) hB.le
  have h2 : 0 ≤ α / B := div_nonneg hα0.le hB.le
  have hfx : 0 ≤ f x := hf x ⟨hax, le_rfl⟩
  have hrl : 0 ≤ riemannLiouvilleIntegral α a f x :=
    riemannLiouvilleIntegral_nonneg hα0 fun t ht ↦ hf t (Ioo_subset_Icc_self ht)
  simp only [smul_eq_mul]; positivity

/-- Monotonicity of `atanganaBaleanuIntegral` on `[a, x]`. -/
theorem atanganaBaleanuIntegral_mono_on {B α a x : ℝ} {f g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) (hax : a ≤ x)
    (hf : RiemannLiouvilleIntegrable α a f x) (hg : RiemannLiouvilleIntegrable α a g x)
    (hfg : ∀ t ∈ Icc a x, f t ≤ g t) :
    atanganaBaleanuIntegral B α a f x ≤ atanganaBaleanuIntegral B α a g x := by
  rw [← sub_nonneg, ← atanganaBaleanuIntegral_sub hg hf]
  exact atanganaBaleanuIntegral_nonneg hα0 hα1 hB hax fun t ht ↦ sub_nonneg.mpr (hfg t ht)

end ScalarMonotonicity

/-! ### Part 2: Prabhakar Kernel Action and Sharpness -/

section PrabhakarKernelAction

/-- Action of `atanganaBaleanuRLDeriv` on a shifted real Prabhakar kernel. -/
theorem atanganaBaleanuRLDeriv_prabhakarKernel_sub {B α β σ a x : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hax : a < x) :
    atanganaBaleanuRLDeriv B α a
      (fun t ↦ Real.prabhakarKernel α β (-(α / (1 - α))) σ (t - a)) x =
      (B / (1 - α)) * Real.prabhakarKernel α β (-(α / (1 - α))) (1 + σ) (x - a) := by
  let w : ℝ := -(α / (1 - α))
  rw [atanganaBaleanuRLDeriv_def, smul_eq_mul]; congr 1
  have hev : prabhakarIntegral α 1 w 1 a (fun t ↦ Real.prabhakarKernel α β w σ (t - a)) =ᶠ[𝓝 x]
      fun y ↦ Real.prabhakarKernel α (1 + β) w (1 + σ) (y - a) := by
    filter_upwards [Ioi_mem_nhds hax] with y hy
    exact prabhakarIntegral_prabhakarKernel_sub hα zero_lt_one hβ hy
  have hd : HasDerivAt (fun y ↦ Real.prabhakarKernel α (1 + β) w (1 + σ) (y - a))
      (Real.prabhakarKernel α β w (1 + σ) (x - a)) x := by
    have h1 := (Real.hasDerivAt_prabhakarKernel_of_pos hα (1 + β) w (1 + σ)
      (sub_pos.mpr hax)).comp x ((hasDerivAt_id' x).sub_const a)
    simpa only [Function.comp_def, add_sub_cancel_left, mul_one] using h1
  exact (hd.congr_of_eventuallyEq hev).deriv

/-- Action of `atanganaBaleanuCaputoDeriv` on a shifted real Prabhakar kernel. -/
theorem atanganaBaleanuCaputoDeriv_prabhakarKernel_sub {B α β σ a x : ℝ}
    (hα : 0 < α) (hβ : 1 < β) (hax : a < x) :
    atanganaBaleanuCaputoDeriv B α a
      (fun t ↦ Real.prabhakarKernel α β (-(α / (1 - α))) σ (t - a)) x =
      (B / (1 - α)) * Real.prabhakarKernel α β (-(α / (1 - α))) (1 + σ) (x - a) := by
  let w : ℝ := -(α / (1 - α))
  rw [atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral, smul_eq_mul]; congr 1
  have hcongr : prabhakarIntegral α 1 w 1 a
      (deriv fun t ↦ Real.prabhakarKernel α β w σ (t - a)) x =
      prabhakarIntegral α 1 w 1 a (fun s ↦ Real.prabhakarKernel α (β - 1) w σ (s - a)) x := by
    refine prabhakarIntegral_congr fun s hs ↦ ?_
    have hd := (Real.hasDerivAt_prabhakarKernel_of_pos hα β w σ (sub_pos.mpr hs.1)).comp s
      ((hasDerivAt_id' s).sub_const a)
    simpa only [Function.comp_def, mul_one] using hd.deriv
  rw [hcongr, prabhakarIntegral_prabhakarKernel_sub hα zero_lt_one (sub_pos.mpr hβ) hax,
    add_sub_cancel]

private lemma multichoose_complex_eq (γ : ℂ) (n : ℕ) :
    Ring.multichoose γ n = (ascPochhammer ℂ n).eval γ / (n.factorial : ℂ) := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer γ n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  rw [← h]; field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]

private lemma multichoose_complex_add (γ σ : ℂ) (k : ℕ) :
    Ring.multichoose (γ + σ) k =
      ∑ ij ∈ Finset.antidiagonal k, Ring.multichoose γ ij.1 * Ring.multichoose σ ij.2 := by
  have h1 := Ring.add_choose_eq (r := -γ) (s := -σ) k (Commute.all _ _)
  rw [show -γ + -σ = -(γ + σ) by ring, Ring.choose_neg',
    show ∑ ij ∈ Finset.antidiagonal k, Ring.choose (-γ) ij.1 * Ring.choose (-σ) ij.2 =
      Int.negOnePow k •
        ∑ ij ∈ Finset.antidiagonal k, Ring.multichoose γ ij.1 * Ring.multichoose σ ij.2 by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun ij hij ↦ by
        rw [Ring.choose_neg', Ring.choose_neg', smul_mul_smul_comm, ← Int.negOnePow_add,
          ← Nat.cast_add, Finset.mem_antidiagonal.mp hij]] at h1
  simpa only [smul_smul, ← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul, one_smul] using
    congrArg (fun z : ℂ ↦ Int.negOnePow k • z) h1

private lemma integrableOn_sub_cpow_mul_cpow_sub_Ioo {p q : ℂ} {a x : ℝ}
    (hp : 0 < p.re) (hq : 0 < q.re) (hax : a < x) :
    IntegrableOn
      (fun u : ℝ ↦ ((x - u : ℝ) : ℂ) ^ (p - 1) * ((u - a : ℝ) : ℂ) ^ (q - 1)) (Ioo a x) := by
  let L : ℝ := x - a; have hL : 0 < L := sub_pos.mpr hax
  have h0L : IntervalIntegrable
      (fun v : ℝ ↦ ((v / L : ℝ) : ℂ) ^ (q - 1) * (1 - ((v / L : ℝ) : ℂ)) ^ (p - 1))
      volume 0 L := by
    simpa [div_eq_mul_inv, hL.ne'] using (Complex.betaIntegral_convergent hq hp).comp_mul_right
      (c := L⁻¹)
  have hsh : IntervalIntegrable (fun u : ℝ ↦ ((L : ℂ) ^ (p + q - 2)) *
      ((((u - a) / L : ℝ) : ℂ) ^ (q - 1) * (1 - (((u - a) / L : ℝ) : ℂ)) ^ (p - 1)))
      volume a x := by simpa [L] using (h0L.comp_sub_right a).const_mul ((L : ℂ) ^ (p + q - 2))
  refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mp hsh).congr_fun
    (fun u _ ↦ ?_) measurableSet_Ioo
  have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have h1 : (1 : ℂ) - (((u - a) / L : ℝ) : ℂ) = (((x - u) / L : ℝ) : ℂ) := by
    have h1r : 1 - (u - a) / L = (x - u) / L := by dsimp [L]; field_simp [hL.ne']; ring
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, h1r]
  have hpq : (L : ℂ) ^ (p + q - 2) = (L : ℂ) ^ (p - 1) * (L : ℂ) ^ (q - 1) := by
    rw [← Complex.cpow_add _ _ hL_ne]; congr 1; ring
  have hpow_q : (L : ℂ) ^ (q - 1) * (((u - a) / L : ℝ) : ℂ) ^ (q - 1) =
      ((u - a : ℝ) : ℂ) ^ (q - 1) := by
    rw [← Complex.ofReal_mul_cpow hL.le, Complex.ofReal_div, mul_div_cancel₀ _ hL_ne]
  have hpow_p : (L : ℂ) ^ (p - 1) * (((x - u) / L : ℝ) : ℂ) ^ (p - 1) =
      ((x - u : ℝ) : ℂ) ^ (p - 1) := by
    rw [← Complex.ofReal_mul_cpow hL.le, Complex.ofReal_div, mul_div_cancel₀ _ hL_ne]
  dsimp only; rw [h1, hpq]
  calc (L : ℂ) ^ (p - 1) * (L : ℂ) ^ (q - 1) *
        ((((u - a) / L : ℝ) : ℂ) ^ (q - 1) * (((x - u) / L : ℝ) : ℂ) ^ (p - 1))
      = ((L : ℂ) ^ (p - 1) * (((x - u) / L : ℝ) : ℂ) ^ (p - 1)) *
          ((L : ℂ) ^ (q - 1) * (((u - a) / L : ℝ) : ℂ) ^ (q - 1)) := by ring
    _ = ((x - u : ℝ) : ℂ) ^ (p - 1) * ((u - a : ℝ) : ℂ) ^ (q - 1) := by rw [hpow_p, hpow_q]

private lemma integral_sub_cpow_mul_cpow_sub_Ioo {p q : ℂ} {a x : ℝ}
    (hp : 0 < p.re) (hq : 0 < q.re) (hax : a < x) :
    (∫ u in Ioo a x, ((x - u : ℝ) : ℂ) ^ (p - 1) * ((u - a : ℝ) : ℂ) ^ (q - 1)) =
      Complex.Gamma p * Complex.Gamma q / Complex.Gamma (p + q) *
        ((x - a : ℝ) : ℂ) ^ (p + q - 1) := by
  let L : ℝ := x - a; have hL : 0 < L := sub_pos.mpr hax
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax.le]
  have hsh := intervalIntegral.integral_comp_sub_right
    (fun v : ℝ ↦ (v : ℂ) ^ (q - 1) * ((L : ℂ) - (v : ℂ)) ^ (p - 1)) a (a := a) (b := x)
  simp only [sub_self] at hsh
  have hcongr : (∫ u in a..x, ((x - u : ℝ) : ℂ) ^ (p - 1) * ((u - a : ℝ) : ℂ) ^ (q - 1)) =
      ∫ u in a..x, ((u - a : ℝ) : ℂ) ^ (q - 1) * ((L : ℂ) - ((u - a : ℝ) : ℂ)) ^ (p - 1) :=
    intervalIntegral.integral_congr fun u _ ↦ by
      rw [mul_comm]; congr 2; dsimp [L]; push_cast; ring
  rw [hcongr, hsh, show x - a = L from rfl, Complex.betaIntegral_scaled q p hL]
  have hbeta := Complex.Gamma_mul_Gamma_eq_betaIntegral hq hp
  have hGne : Complex.Gamma (q + p) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.add_re]; exact add_pos hq hp)
  have hb_eq : Complex.betaIntegral q p =
      Complex.Gamma p * Complex.Gamma q / Complex.Gamma (p + q) := by
    rw [eq_div_iff (by rwa [add_comm p q]), add_comm p q, mul_comm (Complex.Gamma p), mul_comm]
    exact hbeta.symm
  rw [hb_eq, add_comm q p]; ring

private lemma cpow_mul_cpow_pow_of_pos {t ρ : ℝ} {ν : ℂ} (ht : 0 < t) (n : ℕ) :
    (t : ℂ) ^ (ν - 1) * ((t : ℂ) ^ (ρ : ℂ)) ^ n = (t : ℂ) ^ ((ρ : ℂ) * n + ν - 1) := by
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have h1 : ((t : ℂ) ^ (ρ : ℂ)) ^ n = (t : ℂ) ^ ((ρ : ℂ) * (n : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero ht_ne, Complex.cpow_def_of_ne_zero ht_ne,
      ← Complex.exp_natCast_mul]; congr 1; ring
  rw [h1, ← Complex.cpow_add _ _ ht_ne]; congr 1; ring

private lemma prabhakarIntegral_complex_prabhakarKernel_sub
    {ρ μ ω γ a x : ℝ} {ν σ : ℂ}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hν : 0 < ν.re) (hax : a < x) :
    prabhakarIntegral ρ μ ω γ a
      (fun u ↦ Complex.prabhakarKernel (ρ : ℂ) ν (ω : ℂ) σ (u - a)) x =
      Complex.prabhakarKernel (ρ : ℂ) ((μ : ℂ) + ν) (ω : ℂ) ((γ : ℂ) + σ) (x - a) := by
  let L : ℝ := x - a; have hL : 0 < L := sub_pos.mpr hax
  have hρc : 0 < (ρ : ℂ).re := by simpa using hρ
  let c : ℂ → ℕ → ℂ := Ring.multichoose
  let aTerm : ℕ → ℂ := fun i ↦ c (γ : ℂ) i / Complex.Gamma ((ρ : ℂ) * i + (μ : ℂ)) * (ω : ℂ) ^ i
  let bTerm : ℕ → ℂ := fun j ↦ c σ j / Complex.Gamma ((ρ : ℂ) * j + ν) * (ω : ℂ) ^ j
  let term : ℕ → ℕ → ℝ → ℂ := fun i j u ↦ aTerm i * bTerm j *
    (((x - u : ℝ) : ℂ) ^ ((ρ : ℂ) * i + (μ : ℂ) - 1) * ((u - a : ℝ) : ℂ) ^ ((ρ : ℂ) * j + ν - 1))
  let F : ℕ → ℝ → ℂ := fun k u ↦ ∑ ij ∈ Finset.antidiagonal k, term ij.1 ij.2 u
  have hp_re : ∀ i : ℕ, 0 < ((ρ : ℂ) * i + (μ : ℂ)).re := fun i ↦ by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]; positivity
  have hq_re : ∀ j : ℕ, 0 < ((ρ : ℂ) * j + ν).re := fun j ↦ by
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]; positivity
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Ioo a x) := fun k ↦
    integrable_finsetSum _ fun ij _ ↦
      (integrableOn_sub_cpow_mul_cpow_sub_Ioo (hp_re ij.1) (hq_re ij.2) hax).const_mul _
  have hFk_eval : ∀ k : ℕ, (∫ u in Ioo a x, F k u) = (L : ℂ) ^ ((μ : ℂ) + ν - 1) *
      ((ascPochhammer ℂ k).eval ((γ : ℂ) + σ) /
        ((k.factorial : ℂ) * Complex.Gamma ((ρ : ℂ) * k + ((μ : ℂ) + ν))) *
          ((ω : ℂ) * (L : ℂ) ^ (ρ : ℂ)) ^ k) := fun k ↦ by
    change (∫ u in Ioo a x, ∑ ij ∈ Finset.antidiagonal k, term ij.1 ij.2 u) = _
    rw [integral_finsetSum _ fun ij _ ↦
      (integrableOn_sub_cpow_mul_cpow_sub_Ioo (hp_re ij.1) (hq_re ij.2) hax).const_mul _]
    have hsum_eq : (∑ ij ∈ Finset.antidiagonal k, ∫ u in Ioo a x, term ij.1 ij.2 u) =
        ∑ ij ∈ Finset.antidiagonal k, c (γ : ℂ) ij.1 * c σ ij.2 /
          Complex.Gamma ((ρ : ℂ) * k + ((μ : ℂ) + ν)) *
            ((ω : ℂ) * (L : ℂ) ^ (ρ : ℂ)) ^ k * (L : ℂ) ^ ((μ : ℂ) + ν - 1) := by
      refine Finset.sum_congr rfl fun ij hij ↦ ?_
      have hk := Finset.mem_antidiagonal.mp hij
      have hG1 := Complex.Gamma_ne_zero_of_re_pos (hp_re ij.1)
      have hG2 := Complex.Gamma_ne_zero_of_re_pos (hq_re ij.2)
      dsimp only [term, aTerm, bTerm]
      rw [integral_const_mul, integral_sub_cpow_mul_cpow_sub_Ioo (hp_re ij.1) (hq_re ij.2) hax,
        show (ρ : ℂ) * ij.1 + (μ : ℂ) + ((ρ : ℂ) * ij.2 + ν) =
          (ρ : ℂ) * k + ((μ : ℂ) + ν) by rw [← hk]; push_cast; ring,
        show ((x - a : ℝ) : ℂ) = (L : ℂ) from rfl,
        ← cpow_mul_cpow_pow_of_pos hL k, mul_pow, ← hk, pow_add]
      field_simp [hG1, hG2]; ring
    rw [hsum_eq, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_div, ← multichoose_complex_add,
      multichoose_complex_eq, div_div]; ring
  have hbase_int : IntegrableOn
      (fun u : ℝ ↦ (x - u) ^ (μ - 1) * (u - a) ^ (ν.re - 1)) (Ioo a x) := by
    have hb := TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
      (p := a) (q := x) (α := ν.re - 1) (β := μ - 1) (by linarith) (by linarith)
    refine ((intervalIntegrable_iff_integrableOn_Ioo_of_le hax.le).mp hb).congr_fun
      (fun u hu ↦ ?_) measurableSet_Ioo
    dsimp only
    rw [abs_of_pos (sub_pos.mpr hu.1), abs_of_nonpos (sub_nonpos.mpr hu.2.le), neg_sub, mul_comm]
  let B₀ : ℝ := ∫ u in Ioo a x, (x - u) ^ (μ - 1) * (u - a) ^ (ν.re - 1)
  let A_norm : ℕ → ℝ := fun i ↦ ‖aTerm i‖ * (L ^ ρ) ^ i
  let B_norm : ℕ → ℝ := fun j ↦ ‖bTerm j‖ * (L ^ ρ) ^ j
  have hL_pow_norm : ‖((L ^ ρ : ℝ) : ℂ)‖ = L ^ ρ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)]
  have hA_sum : Summable A_norm := by
    refine (Complex.summable_norm_prabhakar_term hρc (μ : ℂ) (γ : ℂ)
      ((ω : ℂ) * ((L ^ ρ : ℝ) : ℂ))).congr fun i ↦ ?_
    dsimp only [A_norm, aTerm, c]
    rw [multichoose_complex_eq, div_div, mul_pow, ← mul_assoc, norm_mul, norm_pow, hL_pow_norm]
  have hB_sum : Summable B_norm := by
    refine (Complex.summable_norm_prabhakar_term hρc ν σ
      ((ω : ℂ) * ((L ^ ρ : ℝ) : ℂ))).congr fun j ↦ ?_
    dsimp only [B_norm, bTerm, c]
    rw [multichoose_complex_eq, div_div, mul_pow, ← mul_assoc, norm_mul, norm_pow, hL_pow_norm]
  have hC_sum : Summable fun k : ℕ ↦
      (∑ ij ∈ Finset.antidiagonal k, A_norm ij.1 * B_norm ij.2) * B₀ :=
    (summable_sum_mul_antidiagonal_of_summable_mul (Summable.mul_of_nonneg hA_sum hB_sum
      (fun _ ↦ by dsimp [A_norm]; positivity) (fun _ ↦ by dsimp [B_norm]; positivity))).mul_right B₀
  have hnorm_le : ∀ k : ℕ, (∫ u in Ioo a x, ‖F k u‖) ≤
      (∑ ij ∈ Finset.antidiagonal k, A_norm ij.1 * B_norm ij.2) * B₀ := fun k ↦ by
    have hpt : ∀ u ∈ Ioo a x, ‖F k u‖ ≤
        (∑ ij ∈ Finset.antidiagonal k, A_norm ij.1 * B_norm ij.2) *
          ((x - u) ^ (μ - 1) * (u - a) ^ (ν.re - 1)) := fun u hu ↦ by
      have hxu : 0 < x - u := sub_pos.mpr hu.2; have hua : 0 < u - a := sub_pos.mpr hu.1
      have hxuL : x - u ≤ L := by dsimp [L]; linarith [hu.1]
      have huaL : u - a ≤ L := by dsimp [L]; linarith [hu.2]
      calc ‖F k u‖ ≤ ∑ ij ∈ Finset.antidiagonal k, ‖term ij.1 ij.2 u‖ := norm_sum_le _ _
        _ ≤ ∑ ij ∈ Finset.antidiagonal k,
              A_norm ij.1 * B_norm ij.2 * ((x - u) ^ (μ - 1) * (u - a) ^ (ν.re - 1)) := by
            refine Finset.sum_le_sum fun ij _ ↦ ?_
            have hpow1 : ‖((x - u : ℝ) : ℂ) ^ ((ρ : ℂ) * ij.1 + (μ : ℂ) - 1)‖ =
                ((x - u) ^ ρ) ^ ij.1 * (x - u) ^ (μ - 1) := by
              rw [Complex.norm_cpow_eq_rpow_re_of_pos hxu]
              have hre1 : ((ρ : ℂ) * ij.1 + (μ : ℂ) - 1).re = ρ * ij.1 + (μ - 1) := by
                simp [sub_eq_add_neg]; ring
              rw [hre1, Real.rpow_add hxu, Real.rpow_mul hxu.le, Real.rpow_natCast]
            have hpow2 : ‖((u - a : ℝ) : ℂ) ^ ((ρ : ℂ) * ij.2 + ν - 1)‖ =
                ((u - a) ^ ρ) ^ ij.2 * (u - a) ^ (ν.re - 1) := by
              rw [Complex.norm_cpow_eq_rpow_re_of_pos hua]
              have hre2 : ((ρ : ℂ) * ij.2 + ν - 1).re = ρ * ij.2 + (ν.re - 1) := by
                simp [sub_eq_add_neg]; ring
              rw [hre2, Real.rpow_add hua, Real.rpow_mul hua.le, Real.rpow_natCast]
            have hp1 : ((x - u) ^ ρ) ^ ij.1 ≤ (L ^ ρ) ^ ij.1 :=
              pow_le_pow_left₀ (Real.rpow_nonneg hxu.le _) (Real.rpow_le_rpow hxu.le hxuL hρ.le) _
            have hp2 : ((u - a) ^ ρ) ^ ij.2 ≤ (L ^ ρ) ^ ij.2 :=
              pow_le_pow_left₀ (Real.rpow_nonneg hua.le _) (Real.rpow_le_rpow hua.le huaL hρ.le) _
            calc ‖term ij.1 ij.2 u‖
                = ‖aTerm ij.1‖ * ‖bTerm ij.2‖ *
                    (‖((x - u : ℝ) : ℂ) ^ ((ρ : ℂ) * ij.1 + (μ : ℂ) - 1)‖ *
                      ‖((u - a : ℝ) : ℂ) ^ ((ρ : ℂ) * ij.2 + ν - 1)‖) := by
                  simp only [term, norm_mul]
              _ = (‖aTerm ij.1‖ * ((x - u) ^ ρ) ^ ij.1) *
                    (‖bTerm ij.2‖ * ((u - a) ^ ρ) ^ ij.2) *
                    ((x - u) ^ (μ - 1) * (u - a) ^ (ν.re - 1)) := by rw [hpow1, hpow2]; ring
              _ ≤ A_norm ij.1 * B_norm ij.2 * ((x - u) ^ (μ - 1) * (u - a) ^ (ν.re - 1)) := by
                  dsimp only [A_norm, B_norm]; gcongr
        _ = (∑ ij ∈ Finset.antidiagonal k, A_norm ij.1 * B_norm ij.2) *
              ((x - u) ^ (μ - 1) * (u - a) ^ (ν.re - 1)) := (Finset.sum_mul _ _ _).symm
    exact (setIntegral_mono_on (hF_int k).norm (hbase_int.const_mul _) measurableSet_Ioo
      hpt).trans_eq (integral_const_mul _ _)
  have htsum := hasSum_integral_of_summable_integral_norm hF_int
    (Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_le hC_sum)
  rw [prabhakarIntegral_def,
    setIntegral_congr_fun measurableSet_Ioo (g := fun u ↦ ∑' k, F k u) fun u hu ↦ by
      have hxu : 0 < x - u := sub_pos.mpr hu.2; have hua : 0 < u - a := sub_pos.mpr hu.1
      rw [Complex.real_smul, Complex.ofReal_prabhakarKernel hxu.le,
        Complex.prabhakarKernel_def, Complex.prabhakarKernel_def]
      have hprod := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
        (Complex.summable_norm_prabhakar_term hρc (μ : ℂ) (γ : ℂ)
          ((ω : ℂ) * ((x - u : ℝ) : ℂ) ^ (ρ : ℂ)))
        (Complex.summable_norm_prabhakar_term hρc ν σ
          ((ω : ℂ) * ((u - a : ℝ) : ℂ) ^ (ρ : ℂ)))
      rw [(Complex.hasSum_prabhakar hρc (μ : ℂ) (γ : ℂ) _).tsum_eq,
        (Complex.hasSum_prabhakar hρc ν σ _).tsum_eq] at hprod
      rw [show ((x - u : ℝ) : ℂ) ^ ((μ : ℂ) - 1) *
            Complex.prabhakar (ρ : ℂ) (μ : ℂ) (γ : ℂ) ((ω : ℂ) * ((x - u : ℝ) : ℂ) ^ (ρ : ℂ)) *
          (((u - a : ℝ) : ℂ) ^ (ν - 1) *
            Complex.prabhakar (ρ : ℂ) ν σ ((ω : ℂ) * ((u - a : ℝ) : ℂ) ^ (ρ : ℂ))) =
          (((x - u : ℝ) : ℂ) ^ ((μ : ℂ) - 1) * ((u - a : ℝ) : ℂ) ^ (ν - 1)) *
            (Complex.prabhakar (ρ : ℂ) (μ : ℂ) (γ : ℂ)
              ((ω : ℂ) * ((x - u : ℝ) : ℂ) ^ (ρ : ℂ)) *
            Complex.prabhakar (ρ : ℂ) ν σ ((ω : ℂ) * ((u - a : ℝ) : ℂ) ^ (ρ : ℂ))) by ring,
        hprod, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by
        dsimp only [F]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ij _ ↦ by
          dsimp only [term, aTerm, bTerm, c]
          rw [multichoose_complex_eq, multichoose_complex_eq, div_div, div_div, mul_pow, mul_pow,
            ← cpow_mul_cpow_pow_of_pos hxu ij.1, ← cpow_mul_cpow_pow_of_pos hua ij.2]; ring,
    Complex.prabhakarKernel_def]
  rw [funext hFk_eval] at htsum
  exact htsum.unique
    ((Complex.hasSum_prabhakar hρc ((μ : ℂ) + ν) ((γ : ℂ) + σ)
      ((ω : ℂ) * (L : ℂ) ^ (ρ : ℂ))).mul_left _)

/-- Action of `atanganaBaleanuCaputoDeriv` on a shifted complex Prabhakar kernel. -/
theorem atanganaBaleanuCaputoDeriv_complex_prabhakarKernel_sub
    {B α a x : ℝ} {β σ : ℂ} (hα : 0 < α) (hβ : 1 < β.re) (hax : a < x) :
    atanganaBaleanuCaputoDeriv B α a
      (fun t ↦ Complex.prabhakarKernel (α : ℂ) β ((-(α / (1 - α)) : ℝ) : ℂ) σ (t - a)) x =
      (B / (1 - α)) •
        Complex.prabhakarKernel (α : ℂ) β ((-(α / (1 - α)) : ℝ) : ℂ) (1 + σ) (x - a) := by
  let w : ℝ := -(α / (1 - α))
  have hαc : 0 < (α : ℂ).re := by simpa using hα
  have hβ1 : 0 < (β - 1).re := by simp only [Complex.sub_re, Complex.one_re]; linarith
  rw [atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral]; congr 1
  have hcongr : prabhakarIntegral α 1 w 1 a
      (deriv fun t ↦ Complex.prabhakarKernel (α : ℂ) β (w : ℂ) σ (t - a)) x =
      prabhakarIntegral α 1 w 1 a
        (fun s ↦ Complex.prabhakarKernel (α : ℂ) (β - 1) (w : ℂ) σ (s - a)) x := by
    refine prabhakarIntegral_congr fun s hs ↦ ?_
    have hd : HasDerivAt (fun t : ℝ ↦ Complex.prabhakarKernel (α : ℂ) β (w : ℂ) σ (t - a))
        (Complex.prabhakarKernel (α : ℂ) (β - 1) (w : ℂ) σ (s - a)) s := by
      have hd0 := Complex.hasDerivAt_prabhakarKernel_of_pos hαc β (w : ℂ) σ (sub_pos.mpr hs.1)
      have h1 := HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℝ) (F := ℂ) s hd0
        ((hasDerivAt_id' s).sub_const a)
      simpa only [Function.comp_def, one_smul] using h1
    exact hd.deriv
  rw [hcongr, prabhakarIntegral_complex_prabhakarKernel_sub hα zero_lt_one hβ1 hax,
    Complex.ofReal_one, add_sub_cancel]

/-- Exact evaluation of `atanganaBaleanuCaputoDeriv` on $t \mapsto t - a$. -/
theorem atanganaBaleanuCaputoDeriv_sub_const_self {B α a x : ℝ} (hα : 0 < α) (hax : a < x) :
    atanganaBaleanuCaputoDeriv B α a (fun t : ℝ ↦ t - a) x =
      (B / (1 - α)) * (x - a) * Real.mittagLeffler α 2 (-(α / (1 - α)) * (x - a) ^ α) := by
  have hker := atanganaBaleanuCaputoDeriv_prabhakarKernel_sub (B := B) (α := α) (β := 2) (σ := 0)
    hα (by norm_num) hax
  have heq : EqOn (fun t : ℝ ↦ t - a)
      (fun t : ℝ ↦ Real.prabhakarKernel α 2 (-(α / (1 - α))) 0 (t - a)) (Icc a x) := by
    intro t _; dsimp only
    rw [Real.prabhakarKernel_zero_gamma, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
      mul_one, div_one]
  rw [atanganaBaleanuCaputoDeriv_congr_Icc heq ⟨hax.le, le_rfl⟩, hker, add_zero,
    Real.prabhakarKernel_def, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    Real.prabhakar_one_gamma]; ring

/-- Sharpness at $(\beta, \sigma) = (1, 0)$ for constant $1$. -/
theorem atanganaBaleanuCaputoDeriv_const_one_ne {B α a x : ℝ} (hB : B ≠ 0) (hα : α ≠ 1) :
    atanganaBaleanuCaputoDeriv B α a (fun _ : ℝ ↦ (1 : ℝ)) x ≠ B / (1 - α) := by
  rw [atanganaBaleanuCaputoDeriv_const]
  exact (div_ne_zero hB (sub_ne_zero.mpr hα.symm)).symm

/-- Sharpness of $\beta > 1$ in `atanganaBaleanuCaputoDeriv_prabhakarKernel_sub`. -/
theorem atanganaBaleanuCaputoDeriv_prabhakarKernel_one_ne {B α a x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : B ≠ 0) (hax : a < x) :
    atanganaBaleanuCaputoDeriv B α a
      (fun t ↦ Real.prabhakarKernel α 1 (-(α / (1 - α))) 0 (t - a)) x ≠
      (B / (1 - α)) * Real.prabhakarKernel α 1 (-(α / (1 - α))) (1 + 0) (x - a) := by
  have heq : (fun t : ℝ ↦ Real.prabhakarKernel α 1 (-(α / (1 - α))) 0 (t - a)) = fun _ ↦ 1 := by
    ext t; rw [Real.prabhakarKernel_zero_gamma, sub_self, Real.rpow_zero, Real.Gamma_one, div_one]
  rw [heq, atanganaBaleanuCaputoDeriv_const, add_zero, Real.prabhakarKernel_def, sub_self,
    Real.rpow_zero, one_mul, Real.prabhakar_one_gamma]
  have hξ : 0 ≤ (α / (1 - α)) * (x - a) ^ α :=
    mul_nonneg (div_nonneg hα0.le (sub_pos.mpr hα1).le) (Real.rpow_nonneg (sub_pos.mpr hax).le _)
  have hml : 0 < Real.mittagLeffler α 1 (-(α / (1 - α)) * (x - a) ^ α) := by
    rw [neg_mul]; exact Real.mittagLeffler_neg_pos hα0 hα1.le hα1.le hξ
  exact (mul_ne_zero (div_ne_zero hB (sub_pos.mpr hα1).ne') hml.ne').symm

/-- Non-trivial memory decay on $t \mapsto t - a$ refuting replacement of
$-\frac{\alpha}{1 - \alpha}$ by $0$. -/
theorem atanganaBaleanuCaputoDeriv_sub_lt_mul {B α a x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hax : a < x) :
    atanganaBaleanuCaputoDeriv B α a (fun t : ℝ ↦ t - a) x < (B / (1 - α)) * (x - a) := by
  rw [atanganaBaleanuCaputoDeriv_sub_const_self hα0 hax]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1; have hxa : 0 < x - a := sub_pos.mpr hax
  let ξ : ℝ := (α / (1 - α)) * (x - a) ^ α
  have hξ : 0 < ξ := mul_pos (div_pos hα0 h1α) (Real.rpow_pos_of_pos hxa _)
  have hrec := Real.mul_mittagLeffler_add_left hα0 2 (-ξ)
  have hG2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [hG2, inv_one] at hrec
  have hpos : 0 < Real.mittagLeffler α (α + 2) (-ξ) :=
    Real.mittagLeffler_neg_pos hα0 hα1.le (by linarith) hξ.le
  have hlt1 : Real.mittagLeffler α 2 (-(α / (1 - α)) * (x - a) ^ α) < 1 := by
    have heq : -(α / (1 - α)) * (x - a) ^ α = -ξ := by dsimp [ξ]; ring
    rw [heq]; nlinarith [mul_pos hξ hpos]
  nlinarith [mul_pos (div_pos hB h1α) hxa]

end PrabhakarKernelAction

/-! ### Part 3: Left and Right Inversion on `AbsolutelyContinuousOnInterval` and Lipschitz API -/

section InversionAndLipschitz

/-- Prabhakar resolvent identity:
$e_{\alpha, 1}^1(\omega; u) - \omega e_{\alpha, \alpha + 1}^1(\omega; u) = 1$. -/
theorem prabhakarKernel_one_sub_mul_add_one {α : ℝ} (hα : 0 < α) (ω u : ℝ) :
    Real.prabhakarKernel α 1 ω 1 u - ω * Real.prabhakarKernel α (α + 1) ω 1 u = 1 := by
  rw [Real.prabhakarKernel_def, Real.prabhakarKernel_def, sub_self, Real.rpow_zero, one_mul,
    add_sub_cancel_right, Real.prabhakar_one_gamma, Real.prabhakar_one_gamma,
    ← mul_assoc ω (u ^ α), Real.mul_mittagLeffler_add_left hα 1 (ω * u ^ α), Real.Gamma_one,
    inv_one]; ring

private lemma prabhakarIntegral_sub_mul_add_one_eq_intervalIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α ω a x : ℝ} {v : ℝ → E} (hα : 0 < α) (hax : a ≤ x) (hv : IntervalIntegrable v volume a x) :
    prabhakarIntegral α 1 ω 1 a v x + (-ω) • prabhakarIntegral α (α + 1) ω 1 a v x =
      ∫ s in a..x, v s := by
  have h1 := integrableOn_prabhakarKernel_smul (ω := ω) (γ := 1) hα le_rfl hax hv
  have h2 := (integrableOn_prabhakarKernel_smul (ω := ω) (γ := 1) (μ := α + 1)
    hα (by linarith) hax hv).smul (-ω)
  rw [prabhakarIntegral_def, prabhakarIntegral_def, ← integral_smul]
  rw [show (∫ u in Ioo a x, Real.prabhakarKernel α 1 ω 1 (x - u) • v u) +
      ∫ u in Ioo a x, (-ω) • (Real.prabhakarKernel α (α + 1) ω 1 (x - u) • v u) =
      ∫ u in Ioo a x, Real.prabhakarKernel α 1 ω 1 (x - u) • v u +
        (-ω) • (Real.prabhakarKernel α (α + 1) ω 1 (x - u) • v u) from
    (integral_add h1 h2).symm]
  rw [setIntegral_congr_fun measurableSet_Ioo (g := v) fun s _ ↦ by
      rw [smul_smul, ← add_smul, neg_mul, ← sub_eq_add_neg,
        prabhakarKernel_one_sub_mul_add_one hα ω (x - s), one_smul],
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hax]

/-- **Atangana–Baleanu left inversion** on `AbsolutelyContinuousOnInterval`. -/
theorem atanganaBaleanuIntegral_atanganaBaleanuCaputoDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B α a x : ℝ} {f : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : B ≠ 0) (hax : a ≤ x)
    (hf : AbsolutelyContinuousOnInterval f a x) :
    atanganaBaleanuIntegral B α a (atanganaBaleanuCaputoDeriv B α a f) x = f x - f a := by
  let w : ℝ := -(α / (1 - α)); have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hv := hf.intervalIntegrable_deriv_of_finiteDimensional
  rw [show atanganaBaleanuCaputoDeriv B α a f =
      (B / (1 - α)) • prabhakarIntegral α 1 w 1 a (deriv f) from
      funext (atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral B α a f),
    atanganaBaleanuIntegral_def, Pi.smul_apply, smul_smul,
    show (1 - α) / B * (B / (1 - α)) = 1 by field_simp [hB, h1α], one_smul,
    riemannLiouvilleIntegral_const_smul, smul_smul,
    show α / B * (B / (1 - α)) = -w by dsimp [w]; field_simp [hB, h1α],
    ← prabhakarIntegral_zero_gamma α α w a _ x,
    prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable hα0 hα0 zero_lt_one
      (by linarith) hv ⟨hax, le_rfl⟩,
    zero_add, prabhakarIntegral_sub_mul_add_one_eq_intervalIntegral hα0 hax hv,
    hf.integral_deriv_eq_sub_of_finiteDimensional]

private lemma riemannLiouvilleIntegral_eq_intervalIntegral_rl_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α a b : ℝ} {g : ℝ → E} (hα : 0 < α) (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b) (hga : g a = 0) {t : ℝ} (ht : t ∈ Icc a b) :
    riemannLiouvilleIntegral α a g t =
      ∫ τ in a..t, riemannLiouvilleIntegral α a (deriv g) τ := by
  have hv := hg.intervalIntegrable_deriv_of_finiteDimensional
  have hg_eq : ∀ s ∈ Icc a b, g s = riemannLiouvilleIntegral 1 a (deriv g) s := fun s hs ↦ by
    have hsub : uIcc a s ⊆ uIcc a b := by
      rw [uIcc_of_le hs.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hs.2
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hs.1,
      (hg.mono hsub).integral_deriv_eq_sub_of_finiteDimensional, hga, sub_zero]
  have h1 := prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable
    (ω := 0) (γ := 0) (σ := 0) zero_lt_one hα zero_lt_one (by linarith) hv ht
  have h2 := prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable
    (ω := 0) (γ := 0) (σ := 0) zero_lt_one zero_lt_one hα (by linarith) hv ht
  rw [add_zero] at h1 h2
  rw [riemannLiouvilleIntegral_congr (g := riemannLiouvilleIntegral 1 a (deriv g))
      fun s hs ↦ hg_eq s ⟨hs.1.le, hs.2.le.trans ht.2⟩,
    ← prabhakarIntegral_zero_gamma 1 α 0 a _ t,
    show riemannLiouvilleIntegral 1 a (deriv g) = prabhakarIntegral 1 1 0 0 a (deriv g) from
      funext fun s ↦ (prabhakarIntegral_zero_gamma 1 1 0 a (deriv g) s).symm,
    h1, add_comm α 1, ← h2, prabhakarIntegral_zero_gamma,
    show prabhakarIntegral 1 α 0 0 a (deriv g) = riemannLiouvilleIntegral α a (deriv g) from
      funext (prabhakarIntegral_zero_gamma 1 α 0 a (deriv g)),
    riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ht.1]

/-- `riemannLiouvilleIntegral α a g` preserves `AbsolutelyContinuousOnInterval` when `g a = 0`. -/
theorem absolutelyContinuousOnInterval_riemannLiouvilleIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {α a b : ℝ} {g : ℝ → E}
    (hα : 0 < α) (hab : a ≤ b) (hg : AbsolutelyContinuousOnInterval g a b) (hga : g a = 0) :
    AbsolutelyContinuousOnInterval (riemannLiouvilleIntegral α a g) a b := by
  have hv_rl : IntervalIntegrable (riemannLiouvilleIntegral α a (deriv g)) volume a b := by
    rw [show riemannLiouvilleIntegral α a (deriv g) = prabhakarIntegral 1 α 0 0 a (deriv g) from
      funext fun s ↦ (prabhakarIntegral_zero_gamma 1 α 0 a (deriv g) s).symm]
    exact intervalIntegrable_prabhakarIntegral_of_intervalIntegrable zero_lt_one hα hab
      hg.intervalIntegrable_deriv_of_finiteDimensional
  refine (hv_rl.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).congr fun t ht ↦ ?_
  rw [uIcc_of_le hab] at ht
  exact (riemannLiouvilleIntegral_eq_intervalIntegral_rl_deriv hα hab hg hga ht).symm

/-- `atanganaBaleanuIntegral B α a g` preserves `AbsolutelyContinuousOnInterval` when `g a = 0`. -/
theorem absolutelyContinuousOnInterval_atanganaBaleanuIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B α a b : ℝ} {g : ℝ → E}
    (hα : 0 < α) (hab : a ≤ b) (hg : AbsolutelyContinuousOnInterval g a b) (hga : g a = 0) :
    AbsolutelyContinuousOnInterval (atanganaBaleanuIntegral B α a g) a b :=
  (hg.const_smul ((1 - α) / B)).add
    ((absolutelyContinuousOnInterval_riemannLiouvilleIntegral hα hab hg hga).const_smul (α / B))

/-- **Atangana–Baleanu right inversion** on `AbsolutelyContinuousOnInterval`. -/
theorem atanganaBaleanuCaputoDeriv_atanganaBaleanuIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B α a b : ℝ} {g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : B ≠ 0) (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b) (hga : g a = 0) (u₀ : E)
    {x : ℝ} (hx : x ∈ Icc a b) :
    atanganaBaleanuCaputoDeriv B α a
      (fun t ↦ u₀ + atanganaBaleanuIntegral B α a g t) x = g x := by
  rw [show (fun t ↦ u₀ + atanganaBaleanuIntegral B α a g t) =
      fun t ↦ atanganaBaleanuIntegral B α a g t + u₀ from funext fun _ ↦ add_comm _ _,
    atanganaBaleanuCaputoDeriv_add_const]
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · simp [hga]
  · let w : ℝ := -(α / (1 - α)); have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
    let v : ℝ → E := deriv g
    have hv := hg.intervalIntegrable_deriv_of_finiteDimensional
    have hv_ax : IntervalIntegrable v volume a x := hv.mono_set (by
      rw [uIcc_of_le hax.le, uIcc_of_le hab]; exact Icc_subset_Icc_right hx.2)
    have hv_rl : IntervalIntegrable (riemannLiouvilleIntegral α a v) volume a b := by
      rw [show riemannLiouvilleIntegral α a v = prabhakarIntegral 1 α 0 0 a v from
        funext fun s ↦ (prabhakarIntegral_zero_gamma 1 α 0 a v s).symm]
      exact intervalIntegrable_prabhakarIntegral_of_intervalIntegrable zero_lt_one hα0 hab hv
    have hv_rl_ax : IntervalIntegrable (riemannLiouvilleIntegral α a v) volume a x :=
      hv_rl.mono_set (by rw [uIcc_of_le hax.le, uIcc_of_le hab]; exact Icc_subset_Icc_right hx.2)
    have hae_deriv : ∀ᵐ s ∂volume.restrict (Ioo a x),
        deriv (atanganaBaleanuIntegral B α a g) s =
          ((1 - α) / B) • v s + (α / B) • riemannLiouvilleIntegral α a v s := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hg.boundedVariationOn.ae_differentiableAt_of_mem_uIcc,
        hv_rl.ae_hasDerivAt_integral] with s hs_diff hs_int hs_mem
      have hs_ab : s ∈ Ioo a b := ⟨hs_mem.1, hs_mem.2.trans_le hx.2⟩
      have hs_uIcc : s ∈ uIcc a b := by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hs_ab
      have hd_rl : HasDerivAt (riemannLiouvilleIntegral α a g)
          (riemannLiouvilleIntegral α a v s) s := by
        refine (hs_int hs_uIcc a left_mem_uIcc).congr_of_eventuallyEq ?_
        filter_upwards [Icc_mem_nhds hs_ab.1 hs_ab.2] with t ht
        exact riemannLiouvilleIntegral_eq_intervalIntegral_rl_deriv hα0 hab hg hga ht
      exact (((hs_diff hs_uIcc).hasDerivAt.const_smul ((1 - α) / B)).add
        (hd_rl.const_smul (α / B))).deriv
    have hcongr_prab : prabhakarIntegral α 1 w 1 a
        (deriv (atanganaBaleanuIntegral B α a g)) x =
        prabhakarIntegral α 1 w 1 a
          ((((1 - α) / B) • v) + ((α / B) • riemannLiouvilleIntegral α a v)) x := by
      rw [prabhakarIntegral_def, prabhakarIntegral_def]
      refine integral_congr_ae ?_; filter_upwards [hae_deriv] with s hs; rw [hs]; rfl
    have hadd_p := prabhakarIntegral_add
      (integrableOn_prabhakarKernel_smul (ω := w) (γ := 1) hα0 le_rfl hax.le
        (hv_ax.smul ((1 - α) / B)))
      (integrableOn_prabhakarKernel_smul (ω := w) (γ := 1) hα0 le_rfl hax.le
        (hv_rl_ax.smul (α / B)))
    have hsub_ax : uIcc a x ⊆ uIcc a b := by
      rw [uIcc_of_le hax.le, uIcc_of_le hab]; exact Icc_subset_Icc_right hx.2
    rw [atanganaBaleanuCaputoDeriv_eq_prabhakarIntegral, hcongr_prab, hadd_p,
      prabhakarIntegral_const_smul, prabhakarIntegral_const_smul, smul_add, smul_smul, smul_smul,
      show (B / (1 - α)) * ((1 - α) / B) = 1 by field_simp [hB, h1α], one_smul,
      show (B / (1 - α)) * (α / B) = -w by dsimp [w]; field_simp [hB, h1α],
      show riemannLiouvilleIntegral α a v = prabhakarIntegral α α w 0 a v from
        funext fun s ↦ (prabhakarIntegral_zero_gamma α α w a v s).symm,
      prabhakarIntegral_prabhakarIntegral_of_intervalIntegrable hα0 zero_lt_one hα0
        (by linarith) hv_ax ⟨hax.le, le_rfl⟩,
      add_zero, add_comm 1 α,
      prabhakarIntegral_sub_mul_add_one_eq_intervalIntegral hα0 hax.le hv_ax,
      (hg.mono hsub_ax).integral_deriv_eq_sub_of_finiteDimensional, hga, sub_zero]

/-- Zero-offset specialization of `atanganaBaleanuCaputoDeriv_atanganaBaleanuIntegral`. -/
theorem atanganaBaleanuCaputoDeriv_atanganaBaleanuIntegral_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {B α a b : ℝ} {g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : B ≠ 0) (hab : a ≤ b)
    (hg : AbsolutelyContinuousOnInterval g a b) (hga : g a = 0) {x : ℝ} (hx : x ∈ Icc a b) :
    atanganaBaleanuCaputoDeriv B α a (atanganaBaleanuIntegral B α a g) x = g x := by
  simpa only [zero_add] using
    atanganaBaleanuCaputoDeriv_atanganaBaleanuIntegral hα0 hα1 hB hab hg hga 0 hx

private lemma intervalIntegrable_rpow_smul_sub_of_continuousOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α a b z : ℝ} {g : ℝ → E} (hα : 0 < α) (hz : z ∈ Icc a b) (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable
      (fun u : ℝ ↦ (u ^ (α - 1) / Real.Gamma α) • g (z - u)) volume 0 (z - a) := by
  have hza : 0 ≤ z - a := sub_nonneg.mpr hz.1
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hza]
  have hcont : ContinuousOn (fun u : ℝ ↦ g (z - u)) (Icc 0 (z - a)) :=
    hg.comp (continuousOn_const.sub continuousOn_id) fun u hu ↦
      ⟨by linarith [hu.2], by linarith [hu.1, hz.2]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hpow : IntegrableOn
      (fun u : ℝ ↦ (M / Real.Gamma α) * u ^ (α - 1)) (Ioo 0 (z - a)) :=
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hza).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ ↦ (u ^ (α - 1) / Real.Gamma α) • g (z - u)) (volume.restrict (Ioo 0 (z - a))) :=
    ((((measurable_id.pow_const (α - 1)).div_const _).aestronglyMeasurable).smul
      ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo))
  refine hpow.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
    abs_of_pos hG]
  calc u ^ (α - 1) / Real.Gamma α * ‖g (z - u)‖
      ≤ u ^ (α - 1) / Real.Gamma α * M :=
        mul_le_mul_of_nonneg_left (hM u (Ioo_subset_Icc_self hu))
          (div_nonneg (Real.rpow_pos_of_pos hu.1 _).le hG.le)
    _ = M / Real.Gamma α * u ^ (α - 1) := by ring

/-- Compact-interval Lipschitz preservation for `riemannLiouvilleIntegral` when `g a = 0`. -/
theorem lipschitzOnWith_riemannLiouvilleIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α a b : ℝ} {K : ℝ≥0} {g : ℝ → E}
    (hα : 0 < α) (hab : a ≤ b) (hg : LipschitzOnWith K g (Icc a b)) (hga : g a = 0) :
    LipschitzOnWith (Real.toNNReal ((b - a) ^ α / Real.Gamma (α + 1)) * K)
      (riemannLiouvilleIntegral α a g) (Icc a b) := by
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hc_nn : 0 ≤ (b - a) ^ α / Real.Gamma (α + 1) :=
    div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _) hG1.le
  have hrl_sub : ∀ {z : ℝ}, a ≤ z → riemannLiouvilleIntegral α a g z =
      ∫ u in (0 : ℝ)..(z - a), (u ^ (α - 1) / Real.Gamma α) • g (z - u) := fun {z} haz ↦ by
    rcases eq_or_lt_of_le haz with rfl | hlt
    · simp
    · have hsh := intervalIntegral.integral_comp_sub_left
        (fun u ↦ (u ^ (α - 1) / Real.Gamma α) • g (z - u)) z (a := a) (b := z)
      simp only [sub_self, sub_sub_cancel] at hsh
      rw [riemannLiouvilleIntegral_def, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hlt.le, hsh]
  have hord : ∀ {x y : ℝ}, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      dist (riemannLiouvilleIntegral α a g x) (riemannLiouvilleIntegral α a g y) ≤
        ((b - a) ^ α / Real.Gamma (α + 1) * (K : ℝ)) * (y - x) := by
    intro x y hx hy hxy
    rw [dist_comm, dist_eq_norm, hrl_sub hy.1, hrl_sub hx.1]
    have hxa : 0 ≤ x - a := sub_nonneg.mpr hx.1
    have hxy_sub : x - a ≤ y - a := sub_le_sub_right hxy a
    have hy_int := intervalIntegrable_rpow_smul_sub_of_continuousOn hα hy hg.continuousOn
    have hx_int := intervalIntegrable_rpow_smul_sub_of_continuousOn hα hx hg.continuousOn
    have hy1 := hy_int.mono_set (by
      rw [uIcc_of_le hxa, uIcc_of_le (hxa.trans hxy_sub)]; exact Icc_subset_Icc_right hxy_sub)
    have hy2 := hy_int.mono_set (by
      rw [uIcc_of_le hxy_sub, uIcc_of_le (hxa.trans hxy_sub)]; exact Icc_subset_Icc_left hxa)
    rw [← intervalIntegral.integral_add_adjacent_intervals hy1 hy2, add_sub_right_comm,
      ← intervalIntegral.integral_sub hy1 hx_int]
    have hcongr1 : (∫ u in (0 : ℝ)..(x - a),
        (u ^ (α - 1) / Real.Gamma α) • g (y - u) -
          (u ^ (α - 1) / Real.Gamma α) • g (x - u)) =
        ∫ u in (0 : ℝ)..(x - a), (u ^ (α - 1) / Real.Gamma α) • (g (y - u) - g (x - u)) :=
      intervalIntegral.integral_congr fun u _ ↦ (smul_sub _ _ _).symm
    rw [hcongr1]
    let c : ℝ := (K : ℝ) * (y - x) / Real.Gamma α
    have hdom : IntervalIntegrable (fun u : ℝ ↦ c * u ^ (α - 1)) volume 0 (y - a) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul c
    have hdom1 := hdom.mono_set (by
      rw [uIcc_of_le hxa, uIcc_of_le (hxa.trans hxy_sub)]; exact Icc_subset_Icc_right hxy_sub)
    have hdom2 := hdom.mono_set (by
      rw [uIcc_of_le hxy_sub, uIcc_of_le (hxa.trans hxy_sub)]; exact Icc_subset_Icc_left hxa)
    have hb1 : ‖∫ u in (0 : ℝ)..(x - a),
        (u ^ (α - 1) / Real.Gamma α) • (g (y - u) - g (x - u))‖ ≤
        ∫ u in (0 : ℝ)..(x - a), c * u ^ (α - 1) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hxa ?_ hdom1
      filter_upwards with u hu
      have hlip := hg.dist_le_mul (y - u) ⟨by linarith [hu.2], by linarith [hu.1, hy.2]⟩
        (x - u) ⟨by linarith [hu.2], by linarith [hu.1, hx.2]⟩
      rw [dist_eq_norm, Real.dist_eq, show y - u - (x - u) = y - x by ring,
        abs_of_nonneg (sub_nonneg.mpr hxy)] at hlip
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hu.1 _),
        abs_of_pos hG]
      calc u ^ (α - 1) / Real.Gamma α * ‖g (y - u) - g (x - u)‖
          ≤ u ^ (α - 1) / Real.Gamma α * ((K : ℝ) * (y - x)) :=
            mul_le_mul_of_nonneg_left hlip (div_nonneg (Real.rpow_pos_of_pos hu.1 _).le hG.le)
        _ = c * u ^ (α - 1) := by dsimp [c]; ring
    have hb2 : ‖∫ u in (x - a)..(y - a), (u ^ (α - 1) / Real.Gamma α) • g (y - u)‖ ≤
        ∫ u in (x - a)..(y - a), c * u ^ (α - 1) := by
      refine intervalIntegral.norm_integral_le_of_norm_le hxy_sub ?_ hdom2
      filter_upwards with u hu
      have hu_pos : 0 < u := lt_of_le_of_lt hxa hu.1
      have hlip := hg.dist_le_mul (y - u) ⟨by linarith [hu.2], by linarith [hu_pos, hy.2]⟩
        a ⟨le_rfl, hab⟩
      rw [hga, dist_zero_right, Real.dist_eq, abs_of_nonneg (by linarith [hu.2])] at hlip
      have hle_yx : ‖g (y - u)‖ ≤ (K : ℝ) * (y - x) := by
        have h1 : y - u - a ≤ y - x := by linarith [hu.1]
        exact hlip.trans (mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg K))
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hu_pos _),
        abs_of_pos hG]
      calc u ^ (α - 1) / Real.Gamma α * ‖g (y - u)‖
          ≤ u ^ (α - 1) / Real.Gamma α * ((K : ℝ) * (y - x)) :=
            mul_le_mul_of_nonneg_left hle_yx (div_nonneg (Real.rpow_pos_of_pos hu_pos _).le hG.le)
        _ = c * u ^ (α - 1) := by dsimp [c]; ring
    calc ‖(∫ u in (0 : ℝ)..(x - a),
            (u ^ (α - 1) / Real.Gamma α) • (g (y - u) - g (x - u))) +
          ∫ u in (x - a)..(y - a), (u ^ (α - 1) / Real.Gamma α) • g (y - u)‖
        ≤ ‖∫ u in (0 : ℝ)..(x - a),
            (u ^ (α - 1) / Real.Gamma α) • (g (y - u) - g (x - u))‖ +
          ‖∫ u in (x - a)..(y - a), (u ^ (α - 1) / Real.Gamma α) • g (y - u)‖ :=
            norm_add_le _ _
      _ ≤ (∫ u in (0 : ℝ)..(x - a), c * u ^ (α - 1)) +
          ∫ u in (x - a)..(y - a), c * u ^ (α - 1) := add_le_add hb1 hb2
      _ = ∫ u in (0 : ℝ)..(y - a), c * u ^ (α - 1) :=
          intervalIntegral.integral_add_adjacent_intervals hdom1 hdom2
      _ = ((y - a) ^ α / Real.Gamma (α + 1) * (K : ℝ)) * (y - x) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
            sub_add_cancel, Real.zero_rpow hα.ne', sub_zero, Real.Gamma_add_one hα.ne']
          dsimp [c]; field_simp [hα.ne', hG.ne']
      _ ≤ ((b - a) ^ α / Real.Gamma (α + 1) * (K : ℝ)) * (y - x) := by
          have hpow_le : (y - a) ^ α ≤ (b - a) ^ α :=
            Real.rpow_le_rpow (sub_nonneg.mpr hy.1) (sub_le_sub_right hy.2 a) hα.le
          have hxy_nn : 0 ≤ y - x := sub_nonneg.mpr hxy
          gcongr
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hc_nn]
  rcases le_total x y with hxy | hyx
  · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]; exact hord hx hy hxy
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)]; exact hord hy hx hyx

/-- **Atangana–Baleanu Lipschitz preservation** on `[a, b]` when `g a = 0`. -/
theorem lipschitzOnWith_atanganaBaleanuIntegral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B α a b : ℝ} {K : ℝ≥0} {g : ℝ → E}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (hab : a ≤ b)
    (hg : LipschitzOnWith K g (Icc a b)) (hga : g a = 0) :
    LipschitzOnWith
      (Real.toNNReal ((1 - α) / B + α * (b - a) ^ α / (B * Real.Gamma (α + 1))) * K)
      (atanganaBaleanuIntegral B α a g) (Icc a b) := by
  have h1 : 0 ≤ (1 - α) / B := div_nonneg (sub_pos.mpr hα1).le hB.le
  have h2 : 0 ≤ α / B := div_nonneg hα0.le hB.le
  have hG1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hc_nn : 0 ≤ (b - a) ^ α / Real.Gamma (α + 1) :=
    div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hab) _) hG1.le
  have htot_nn : 0 ≤ (1 - α) / B + α * (b - a) ^ α / (B * Real.Gamma (α + 1)) := by positivity
  have hrl := lipschitzOnWith_riemannLiouvilleIntegral hα0 hab hg hga
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  rw [NNReal.coe_mul, Real.coe_toNNReal _ htot_nn, atanganaBaleanuIntegral_def,
    atanganaBaleanuIntegral_def]
  have hd1 := hg.dist_le_mul x hx y hy
  have hd2 := hrl.dist_le_mul x hx y hy
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hc_nn] at hd2
  calc dist (((1 - α) / B) • g x + (α / B) • riemannLiouvilleIntegral α a g x)
          (((1 - α) / B) • g y + (α / B) • riemannLiouvilleIntegral α a g y)
      ≤ dist (((1 - α) / B) • g x) (((1 - α) / B) • g y) +
        dist ((α / B) • riemannLiouvilleIntegral α a g x)
          ((α / B) • riemannLiouvilleIntegral α a g y) := dist_add_add_le _ _ _ _
    _ = ((1 - α) / B) * dist (g x) (g y) +
        (α / B) * dist (riemannLiouvilleIntegral α a g x) (riemannLiouvilleIntegral α a g y) := by
          rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
    _ ≤ ((1 - α) / B) * ((K : ℝ) * dist x y) +
        (α / B) * (((b - a) ^ α / Real.Gamma (α + 1) * (K : ℝ)) * dist x y) := by gcongr
    _ = ((1 - α) / B + α * (b - a) ^ α / (B * Real.Gamma (α + 1))) * (K : ℝ) * dist x y := by ring

end InversionAndLipschitz

end MeasureTheory

