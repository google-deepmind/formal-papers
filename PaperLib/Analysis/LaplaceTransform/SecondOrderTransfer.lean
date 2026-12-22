module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Complex Laplace Transforms of Second-Order Damped Linear ODEs and Modal Transfer Functions

This module develops the one-sided complex Laplace transform $\mathcal{L}[f](s) =
\int_0^\infty \mathrm{e}^{-s t} f(t)\,\mathrm{d}t$, improper Laplace integration by parts for
first and second derivatives on $(0, \infty)$ without extra decay assumptions at $\infty$,
frequency-domain solutions of damped second-order linear ordinary differential equations
$q'' + \alpha q' + \lambda q = u$, finite-mode SISO modal transfer functions $H_{\mathcal{N}}(s)$,
and intended-domain exponential witnesses.

## Main declarations

- `LaplaceTransform.complexLaplace`: one-sided complex Laplace transform
  $\mathcal{L}[f](s) = \int_{(0, \infty)} \mathrm{e}^{-s t} f(t)\,\mathrm{d}t$.
- `LaplaceTransform.tendsto_cexp_neg_mul_eq_zero_of_integrableOn`,
  `LaplaceTransform.complexLaplace_deriv_eq`,
  `LaplaceTransform.complexLaplace_second_deriv_eq`,
  `LaplaceTransform.complexLaplace_second_deriv_eq_of_zero_init`: automatic asymptotic vanishing
  of $\mathrm{e}^{-s t} f(t)$ at $+\infty$ and first- and second-derivative Laplace identities.
- `LaplaceTransform.IsDampedSecondOrderTriple`,
  `LaplaceTransform.complexLaplace_dampedSecondOrder_eq`,
  `LaplaceTransform.complexLaplace_dampedSecondOrder_zero_init`,
  `LaplaceTransform.complexLaplace_real_dampedSecondOrder_zero_init`: damped second-order linear
  ODE frequency-domain relations for complex and real trajectories.
- `LaplaceTransform.modalTransferFunction`, `LaplaceTransform.complexLaplace_modal_output_eq`,
  `LaplaceTransform.complexLaplace_modal_output_div_eq`: finite-mode SISO modal transfer function
  and superposition identities.
- `LaplaceTransform.complexLaplace_dampedSecondOrder_zero_init_witness`,
  `LaplaceTransform.complexLaplace_dampedSecondOrder_nonzero_init_witness`: positive zero-initial
  transfer-function witness on $\mathrm{Re}(s) > 0$ and nonzero-initial-condition sharpness witness.

## References

* Alexander Zuyev, Francesco Pellicano, Antonio Zippo, Giovanni Iarriccio, *Dynamic Modelling of
  a Controlled Orthotropic Plate: Analytic and Data-Driven Approaches in the Frequency Domain*,
  arXiv:2406.15116 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LaplaceTransform

open MeasureTheory Set Filter
open scoped Topology

section ComplexLaplaceDefs

/-- One-sided complex Laplace transform
$\mathcal{L}[f](s) = \int_{(0, \infty)} \mathrm{e}^{-s t} f(t)\,\mathrm{d}t$ for
$f : \mathbb{R} \to \mathbb{C}$ and $s \in \mathbb{C}$. -/
noncomputable def complexLaplace (f : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * f t

/-- Definitional unfolding of `LaplaceTransform.complexLaplace`. -/
lemma complexLaplace_def (f : ℝ → ℂ) (s : ℂ) :
    complexLaplace f s = ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * f t :=
  rfl

/-- The complex Laplace transform of the zero function vanishes identically. -/
@[simp, grind =]
lemma complexLaplace_zero (s : ℂ) : complexLaplace 0 s = 0 := by
  simp [complexLaplace_def]

/-- Additivity of `LaplaceTransform.complexLaplace` under half-line Laplace integrability. -/
lemma complexLaplace_add {f g : ℝ → ℂ} {s : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * g t) (Ioi 0)) :
    complexLaplace (f + g) s = complexLaplace f s + complexLaplace g s := by
  simp only [complexLaplace_def, Pi.add_apply, mul_add]
  exact integral_add hf hg

/-- Subtractivity of `LaplaceTransform.complexLaplace` under half-line Laplace integrability. -/
lemma complexLaplace_sub {f g : ℝ → ℂ} {s : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * g t) (Ioi 0)) :
    complexLaplace (f - g) s = complexLaplace f s - complexLaplace g s := by
  simp only [complexLaplace_def, Pi.sub_apply, mul_sub]
  exact integral_sub hf hg

/-- Complex scalar homogeneity of `LaplaceTransform.complexLaplace`. -/
@[simp]
lemma complexLaplace_smul (c : ℂ) (f : ℝ → ℂ) (s : ℂ) :
    complexLaplace (c • f) s = c * complexLaplace f s := by
  simp only [complexLaplace_def, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c]
  exact integral_const_mul c _

/-- Left constant-multiplication homogeneity of `LaplaceTransform.complexLaplace`. -/
@[simp]
lemma complexLaplace_const_mul (c : ℂ) (f : ℝ → ℂ) (s : ℂ) :
    complexLaplace (fun t ↦ c * f t) s = c * complexLaplace f s :=
  complexLaplace_smul c f s

/-- Right constant-multiplication homogeneity of `LaplaceTransform.complexLaplace`. -/
@[simp]
lemma complexLaplace_mul_const (f : ℝ → ℂ) (c : ℂ) (s : ℂ) :
    complexLaplace (fun t ↦ f t * c) s = complexLaplace f s * c := by
  simp only [complexLaplace_def, ← mul_assoc]
  exact integral_mul_const c _

/-- Finite-sum linearity of `LaplaceTransform.complexLaplace` under termwise Laplace
integrability on $(0, \infty)$. -/
lemma complexLaplace_sum {ι : Type*} (N : Finset ι) (f : ι → ℝ → ℂ) {s : ℂ}
    (hf : ∀ n ∈ N, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f n t) (Ioi 0)) :
    complexLaplace (fun t ↦ ∑ n ∈ N, f n t) s = ∑ n ∈ N, complexLaplace (f n) s := by
  simp only [complexLaplace_def, Finset.mul_sum]
  exact integral_finsetSum N hf

/-- Pointwise agreement on $(0, \infty)$ implies equality of `LaplaceTransform.complexLaplace`. -/
lemma complexLaplace_congr_Ioi {f g : ℝ → ℂ} {s : ℂ}
    (h : ∀ t ∈ Ioi (0 : ℝ), f t = g t) :
    complexLaplace f s = complexLaplace g s := by
  simp only [complexLaplace_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [h t ht]

end ComplexLaplaceDefs

section ImproperLaplaceIBP

private lemma hasDerivAt_cexp_neg_mul_apply (s : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (-s * (r : ℂ))) (-s * Complex.exp (-s * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun r : ℝ ↦ -s * (r : ℂ)) (-s) t := by
    have h := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
    refine h.congr_deriv ?_
    simp [Complex.ofRealCLM_apply]
  exact hlin.cexp.congr_deriv (by ring)

/-- If $f : \mathbb{R} \to \mathbb{C}$ has `HasDerivAt f (f' t) t` for all $t > 0$, and both
$t \mapsto \mathrm{e}^{-s t} f(t)$ and $t \mapsto \mathrm{e}^{-s t} f'(t)$ are integrable on
$(0, \infty)$, then $\lim_{t \to +\infty} \mathrm{e}^{-s t} f(t) = 0$. -/
theorem tendsto_cexp_neg_mul_eq_zero_of_integrableOn {f f' : ℝ → ℂ} {s : ℂ}
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) (Ioi 0))
    (hf'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f' t) (Ioi 0)) :
    Tendsto (fun t : ℝ ↦ Complex.exp (-s * t) * f t) atTop (𝓝 0) := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-s * t) * f t
  let g' : ℝ → ℂ := fun t ↦ Complex.exp (-s * t) * f' t - s * (Complex.exp (-s * t) * f t)
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦ by
    have hprod := (hasDerivAt_cexp_neg_mul_apply s t).mul (hderiv t ht)
    refine hprod.congr_deriv ?_
    simp only [g']
    ring
  have hg'_int : IntegrableOn g' (Ioi 0) := hf'_int.sub (hf_int.const_mul s)
  exact tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi hg_deriv hg'_int hf_int

/-- First-derivative improper Laplace integration by parts on $(0, \infty)$: if
$f : \mathbb{R} \to \mathbb{C}$ is continuous on $[0, \infty)$ with `HasDerivAt f (f' t) t` for
all $t > 0$, and both $t \mapsto \mathrm{e}^{-s t} f(t)$ and $t \mapsto \mathrm{e}^{-s t} f'(t)$
are integrable on $(0, \infty)$, then $\mathcal{L}[f'](s) = s\,\mathcal{L}[f](s) - f(0)$. -/
theorem complexLaplace_deriv_eq {f f' : ℝ → ℂ} {s : ℂ}
    (hcont : ContinuousOn f (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) (Ioi 0))
    (hf'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f' t) (Ioi 0)) :
    complexLaplace f' s = s * complexLaplace f s - f 0 := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-s * t) * f t
  let g' : ℝ → ℂ := fun t ↦ Complex.exp (-s * t) * f' t - s * (Complex.exp (-s * t) * f t)
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 :=
    ((Continuous.continuousWithinAt (by fun_prop)).mul (hcont 0 (mem_Ici.mpr le_rfl)))
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (g' t) t := fun t ht ↦ by
    have hprod := (hasDerivAt_cexp_neg_mul_apply s t).mul (hderiv t ht)
    refine hprod.congr_deriv ?_
    simp only [g']
    ring
  have hg'_int : IntegrableOn g' (Ioi 0) := hf'_int.sub (hf_int.const_mul s)
  have hg_tend : Tendsto g atTop (𝓝 0) :=
    tendsto_cexp_neg_mul_eq_zero_of_integrableOn hderiv hf_int hf'_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg'_int hg_tend
  have hg0 : g 0 = f 0 := by simp [g]
  rw [hg0, zero_sub] at hftc
  have hsplit : ∫ t in Ioi (0 : ℝ), g' t =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * f' t) -
        s * ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * f t := by
    rw [integral_sub hf'_int (hf_int.const_mul s), integral_const_mul]
  rw [hsplit] at hftc
  rw [complexLaplace_def, complexLaplace_def]
  linear_combination hftc

/-- Second-derivative improper Laplace integration by parts on $(0, \infty)$: if
$f, f' : \mathbb{R} \to \mathbb{C}$ are continuous on $[0, \infty)$ with `HasDerivAt f (f' t) t`
and `HasDerivAt f' (f'' t) t` for all $t > 0$, and $e^{-st} f, e^{-st} f', e^{-st} f''$ are
integrable on $(0, \infty)$, then
$\mathcal{L}[f''](s) = s^2\,\mathcal{L}[f](s) - s\,f(0) - f'(0)$. -/
theorem complexLaplace_second_deriv_eq {f f' f'' : ℝ → ℂ} {s : ℂ}
    (hcont : ContinuousOn f (Ici 0))
    (hcont' : ContinuousOn f' (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hderiv' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f' (f'' t) t)
    (hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) (Ioi 0))
    (hf'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f' t) (Ioi 0))
    (hf''_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f'' t) (Ioi 0)) :
    complexLaplace f'' s = s ^ 2 * complexLaplace f s - s * f 0 - f' 0 := by
  have h1 := complexLaplace_deriv_eq hcont hderiv hf_int hf'_int
  have h2 := complexLaplace_deriv_eq hcont' hderiv' hf'_int hf''_int
  rw [h2, h1]
  ring

/-- Zero-initial-condition specialization of `LaplaceTransform.complexLaplace_second_deriv_eq`:
if $f(0) = 0$ and $f'(0) = 0$, then $\mathcal{L}[f''](s) = s^2\,\mathcal{L}[f](s)$. -/
theorem complexLaplace_second_deriv_eq_of_zero_init {f f' f'' : ℝ → ℂ} {s : ℂ}
    (hcont : ContinuousOn f (Ici 0))
    (hcont' : ContinuousOn f' (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t)
    (hderiv' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f' (f'' t) t)
    (hf_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f t) (Ioi 0))
    (hf'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f' t) (Ioi 0))
    (hf''_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * f'' t) (Ioi 0))
    (hf0 : f 0 = 0) (hf'0 : f' 0 = 0) :
    complexLaplace f'' s = s ^ 2 * complexLaplace f s := by
  rw [complexLaplace_second_deriv_eq hcont hcont' hderiv hderiv' hf_int hf'_int hf''_int, hf0, hf'0]
  ring

end ImproperLaplaceIBP

section DampedSecondOrderODE

/-- Predicate expressing that $(q, q', q'')$ is a classical $C^2$ solution triple on
$[0, \infty)$ to the damped second-order linear ordinary differential equation
$q''(t) + \alpha q'(t) + \lambda q(t) = u(t)$ on $(0, \infty)$. -/
def IsDampedSecondOrderTriple (α lam : ℂ) (u q q' q'' : ℝ → ℂ) : Prop :=
  ContinuousOn q (Ici 0) ∧ ContinuousOn q' (Ici 0) ∧
    (∀ t ∈ Ioi (0 : ℝ), HasDerivAt q (q' t) t) ∧
    (∀ t ∈ Ioi (0 : ℝ), HasDerivAt q' (q'' t) t) ∧
    (∀ t ∈ Ioi (0 : ℝ), q'' t + α * q' t + lam * q t = u t)

/-- Definitional unfolding of `LaplaceTransform.IsDampedSecondOrderTriple`. -/
lemma isDampedSecondOrderTriple_def (α lam : ℂ) (u q q' q'' : ℝ → ℂ) :
    IsDampedSecondOrderTriple α lam u q q' q'' =
      (ContinuousOn q (Ici 0) ∧ ContinuousOn q' (Ici 0) ∧
        (∀ t ∈ Ioi (0 : ℝ), HasDerivAt q (q' t) t) ∧
        (∀ t ∈ Ioi (0 : ℝ), HasDerivAt q' (q'' t) t) ∧
        (∀ t ∈ Ioi (0 : ℝ), q'' t + α * q' t + lam * q t = u t)) :=
  rfl

/-- Logical equivalence characterizing `LaplaceTransform.IsDampedSecondOrderTriple`. -/
@[simp, grind =]
lemma isDampedSecondOrderTriple_iff {α lam : ℂ} {u q q' q'' : ℝ → ℂ} :
    IsDampedSecondOrderTriple α lam u q q' q'' ↔
      ContinuousOn q (Ici 0) ∧ ContinuousOn q' (Ici 0) ∧
        (∀ t ∈ Ioi (0 : ℝ), HasDerivAt q (q' t) t) ∧
        (∀ t ∈ Ioi (0 : ℝ), HasDerivAt q' (q'' t) t) ∧
        (∀ t ∈ Ioi (0 : ℝ), q'' t + α * q' t + lam * q t = u t) :=
  Iff.rfl

/-- Existential solution predicate for the damped second-order linear ordinary differential
equation $q'' + \alpha q' + \lambda q = u$ on $(0, \infty)$ with continuous position and
velocity on $[0, \infty)$. -/
def IsDampedSecondOrderSol (α lam : ℂ) (u q : ℝ → ℂ) : Prop :=
  ∃ q' q'' : ℝ → ℂ, IsDampedSecondOrderTriple α lam u q q' q''

/-- Definitional unfolding of `LaplaceTransform.IsDampedSecondOrderSol`. -/
lemma isDampedSecondOrderSol_def (α lam : ℂ) (u q : ℝ → ℂ) :
    IsDampedSecondOrderSol α lam u q =
      (∃ q' q'' : ℝ → ℂ, IsDampedSecondOrderTriple α lam u q q' q'') :=
  rfl

/-- Logical equivalence characterizing `LaplaceTransform.IsDampedSecondOrderSol`. -/
@[simp, grind =]
lemma isDampedSecondOrderSol_iff {α lam : ℂ} {u q : ℝ → ℂ} :
    IsDampedSecondOrderSol α lam u q ↔
      ∃ q' q'' : ℝ → ℂ, IsDampedSecondOrderTriple α lam u q q' q'' :=
  Iff.rfl

/-- Frequency-domain equation for a damped second-order linear ODE solution triple
$(q, q', q'')$ solving $q'' + \alpha q' + \lambda q = u$ on $(0, \infty)$:
$(s^2 + \alpha s + \lambda)\,\mathcal{L}[q](s) = \mathcal{L}[u](s) + (s + \alpha) q(0) + q'(0)$. -/
theorem complexLaplace_dampedSecondOrder_eq {α lam s : ℂ} {u q q' q'' : ℝ → ℂ}
    (hsol : IsDampedSecondOrderTriple α lam u q q' q'')
    (hq_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * q t) (Ioi 0))
    (hq'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * q' t) (Ioi 0))
    (hq''_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * q'' t) (Ioi 0)) :
    (s ^ 2 + α * s + lam) * complexLaplace q s =
      complexLaplace u s + (s + α) * q 0 + q' 0 := by
  obtain ⟨hcont, hcont', hderiv, hderiv', hode⟩ := isDampedSecondOrderTriple_iff.mp hsol
  have hL1 := complexLaplace_deriv_eq hcont hderiv hq_int hq'_int
  have hL2 := complexLaplace_second_deriv_eq hcont hcont' hderiv hderiv' hq_int hq'_int hq''_int
  have hu_eq : complexLaplace u s =
      complexLaplace ((q'' + fun t ↦ α * q' t) + fun t ↦ lam * q t) s :=
    complexLaplace_congr_Ioi fun t ht ↦ (hode t ht).symm
  have hα_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (α * q' t)) (Ioi 0) := by
    have heq : (fun t : ℝ ↦ Complex.exp (-s * t) * (α * q' t)) =
        fun t : ℝ ↦ α * (Complex.exp (-s * t) * q' t) := by
      ext t; ring
    rw [heq]
    exact hq'_int.const_mul α
  have hlam_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (lam * q t)) (Ioi 0) := by
    have heq : (fun t : ℝ ↦ Complex.exp (-s * t) * (lam * q t)) =
        fun t : ℝ ↦ lam * (Complex.exp (-s * t) * q t) := by
      ext t; ring
    rw [heq]
    exact hq_int.const_mul lam
  have h2_int :
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (q'' + fun t ↦ α * q' t) t) (Ioi 0) := by
    have hsum : (fun t : ℝ ↦ Complex.exp (-s * t) * (q'' + fun t ↦ α * q' t) t) =
        (fun t : ℝ ↦ Complex.exp (-s * t) * q'' t) +
          fun t : ℝ ↦ Complex.exp (-s * t) * (α * q' t) := by
      ext t
      simp only [Pi.add_apply, mul_add]
    rw [hsum]
    exact hq''_int.add hα_int
  rw [hu_eq, complexLaplace_add h2_int hlam_int, complexLaplace_add hq''_int hα_int,
    complexLaplace_const_mul, complexLaplace_const_mul, hL2, hL1]
  ring

/-- Zero-initial-condition transfer relation for a damped second-order linear ODE solution triple:
when $q(0) = 0$, $q'(0) = 0$, and $s^2 + \alpha s + \lambda \neq 0$,
$\mathcal{L}[q](s) = \frac{1}{s^2 + \alpha s + \lambda} \mathcal{L}[u](s)$. -/
theorem complexLaplace_dampedSecondOrder_zero_init {α lam s : ℂ} {u q q' q'' : ℝ → ℂ}
    (hsol : IsDampedSecondOrderTriple α lam u q q' q'')
    (hq_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * q t) (Ioi 0))
    (hq'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * q' t) (Ioi 0))
    (hq''_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * q'' t) (Ioi 0))
    (hq0 : q 0 = 0) (hq'0 : q' 0 = 0) (hdenom : s ^ 2 + α * s + lam ≠ 0) :
    complexLaplace q s = (1 / (s ^ 2 + α * s + lam)) * complexLaplace u s := by
  have heq := complexLaplace_dampedSecondOrder_eq hsol hq_int hq'_int hq''_int
  rw [hq0, hq'0, mul_zero, add_zero, add_zero] at heq
  rw [← heq, one_div, ← mul_assoc, inv_mul_cancel₀ hdenom, one_mul]

/-- Real-valued wrapper for `LaplaceTransform.complexLaplace_dampedSecondOrder_zero_init`:
lifts real coefficients $\alpha, \lambda \in \mathbb{R}$ and real-valued functions
$u, q, q', q'' : \mathbb{R} \to \mathbb{R}$ via `Complex.ofReal`. -/
theorem complexLaplace_real_dampedSecondOrder_zero_init {α lam : ℝ} {s : ℂ}
    {u q q' q'' : ℝ → ℝ}
    (hcont : ContinuousOn q (Ici 0))
    (hcont' : ContinuousOn q' (Ici 0))
    (hderiv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt q (q' t) t)
    (hderiv' : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt q' (q'' t) t)
    (hode : ∀ t ∈ Ioi (0 : ℝ), q'' t + α * q' t + lam * q t = u t)
    (hq_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (q t : ℂ)) (Ioi 0))
    (hq'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (q' t : ℂ)) (Ioi 0))
    (hq''_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (q'' t : ℂ)) (Ioi 0))
    (hq0 : q 0 = 0) (hq'0 : q' 0 = 0)
    (hdenom : s ^ 2 + (α : ℂ) * s + (lam : ℂ) ≠ 0) :
    complexLaplace (fun t ↦ (q t : ℂ)) s =
      (1 / (s ^ 2 + (α : ℂ) * s + (lam : ℂ))) * complexLaplace (fun t ↦ (u t : ℂ)) s := by
  have htriple : IsDampedSecondOrderTriple (α : ℂ) (lam : ℂ)
      (fun t ↦ (u t : ℂ)) (fun t ↦ (q t : ℂ)) (fun t ↦ (q' t : ℂ)) (fun t ↦ (q'' t : ℂ)) := by
    refine isDampedSecondOrderTriple_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Complex.continuous_ofReal.comp_continuousOn hcont
    · exact Complex.continuous_ofReal.comp_continuousOn hcont'
    · exact fun t ht ↦ (hderiv t ht).ofReal_comp
    · exact fun t ht ↦ (hderiv' t ht).ofReal_comp
    · intro t ht
      exact_mod_cast hode t ht
  exact complexLaplace_dampedSecondOrder_zero_init htriple hq_int hq'_int hq''_int
    (by simp [hq0]) (by simp [hq'0]) hdenom

end DampedSecondOrderODE

section ModalTransferFunction

/-- Finite-mode SISO transfer function
$H_{\mathcal{N}}(s) = \sum_{n \in \mathcal{N}} \frac{c_n b_n}{s^2 + \alpha s + \lambda_n}$. -/
noncomputable def modalTransferFunction {ι : Type*} (N : Finset ι) (α : ℂ)
    (lam b c : ι → ℂ) (s : ℂ) : ℂ :=
  ∑ n ∈ N, (c n * b n) / (s ^ 2 + α * s + lam n)

/-- Definitional unfolding of `LaplaceTransform.modalTransferFunction`. -/
lemma modalTransferFunction_def {ι : Type*} (N : Finset ι) (α : ℂ)
    (lam b c : ι → ℂ) (s : ℂ) :
    modalTransferFunction N α lam b c s = ∑ n ∈ N, (c n * b n) / (s ^ 2 + α * s + lam n) :=
  rfl

/-- The modal transfer function over the empty mode set vanishes. -/
@[simp, grind =]
lemma modalTransferFunction_empty {ι : Type*} (α : ℂ) (lam b c : ι → ℂ) (s : ℂ) :
    modalTransferFunction (∅ : Finset ι) α lam b c s = 0 := by
  simp [modalTransferFunction_def]

/-- The modal transfer function over a singleton mode `{n}`. -/
@[simp, grind =]
lemma modalTransferFunction_singleton {ι : Type*} (n : ι) (α : ℂ) (lam b c : ι → ℂ) (s : ℂ) :
    modalTransferFunction ({n} : Finset ι) α lam b c s =
      (c n * b n) / (s ^ 2 + α * s + lam n) := by
  simp [modalTransferFunction_def]

/-- Insertion formula for `LaplaceTransform.modalTransferFunction`. -/
@[simp]
lemma modalTransferFunction_insert {ι : Type*} [DecidableEq ι] {n : ι} {N : Finset ι}
    (hn : n ∉ N) (α : ℂ) (lam b c : ι → ℂ) (s : ℂ) :
    modalTransferFunction (insert n N) α lam b c s =
      (c n * b n) / (s ^ 2 + α * s + lam n) + modalTransferFunction N α lam b c s := by
  simp [modalTransferFunction_def, Finset.sum_insert hn]

/-- Modal superposition theorem in the frequency domain: if each mode $n \in \mathcal{N}$ solves
$q_n'' + \alpha q_n' + \lambda_n q_n = b_n u$ on $(0, \infty)$ with zero initial conditions
$q_n(0) = q_n'(0) = 0$, Laplace-integrable $q_n, q_n', q_n''$ at $s$, and
$s^2 + \alpha s + \lambda_n \neq 0$, then the synthesized output
$y(t) = \sum_{n \in \mathcal{N}} c_n q_n(t)$ satisfies
$\mathcal{L}[y](s) = H_{\mathcal{N}}(s)\,\mathcal{L}[u](s)$. -/
theorem complexLaplace_modal_output_eq {ι : Type*} (N : Finset ι) (α s : ℂ)
    (lam b c : ι → ℂ) (u : ℝ → ℂ) (q q' q'' : ι → ℝ → ℂ)
    (hsol : ∀ n ∈ N, IsDampedSecondOrderTriple α (lam n) (fun t ↦ b n * u t) (q n) (q' n) (q'' n))
    (hq_int : ∀ n ∈ N, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * q n t) (Ioi 0))
    (hq'_int : ∀ n ∈ N, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * q' n t) (Ioi 0))
    (hq''_int : ∀ n ∈ N, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * q'' n t) (Ioi 0))
    (hq0 : ∀ n ∈ N, q n 0 = 0)
    (hq'0 : ∀ n ∈ N, q' n 0 = 0)
    (hdenom : ∀ n ∈ N, s ^ 2 + α * s + lam n ≠ 0) :
    complexLaplace (fun t ↦ ∑ n ∈ N, c n * q n t) s =
      modalTransferFunction N α lam b c s * complexLaplace u s := by
  have hsum_int : ∀ n ∈ N,
      IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (c n * q n t)) (Ioi 0) := by
    intro n hn
    have heq : (fun t : ℝ ↦ Complex.exp (-s * t) * (c n * q n t)) =
        fun t : ℝ ↦ c n * (Complex.exp (-s * t) * q n t) := by
      ext t; ring
    rw [heq]
    exact (hq_int n hn).const_mul (c n)
  rw [complexLaplace_sum N (fun n t ↦ c n * q n t) hsum_int, modalTransferFunction_def,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hmode := complexLaplace_dampedSecondOrder_zero_init (hsol n hn) (hq_int n hn)
    (hq'_int n hn) (hq''_int n hn) (hq0 n hn) (hq'0 n hn) (hdenom n hn)
  rw [complexLaplace_const_mul] at hmode
  rw [complexLaplace_const_mul, hmode]
  ring

/-- Transfer-function quotient identity for finite-mode SISO superposition: under the hypotheses of
`LaplaceTransform.complexLaplace_modal_output_eq` together with $\mathcal{L}[u](s) \neq 0$,
$\mathcal{L}[y](s) / \mathcal{L}[u](s) = H_{\mathcal{N}}(s)$. -/
theorem complexLaplace_modal_output_div_eq {ι : Type*} (N : Finset ι) (α s : ℂ)
    (lam b c : ι → ℂ) (u : ℝ → ℂ) (q q' q'' : ι → ℝ → ℂ)
    (hsol : ∀ n ∈ N, IsDampedSecondOrderTriple α (lam n) (fun t ↦ b n * u t) (q n) (q' n) (q'' n))
    (hq_int : ∀ n ∈ N, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * q n t) (Ioi 0))
    (hq'_int : ∀ n ∈ N, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * q' n t) (Ioi 0))
    (hq''_int : ∀ n ∈ N, IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * q'' n t) (Ioi 0))
    (hq0 : ∀ n ∈ N, q n 0 = 0)
    (hq'0 : ∀ n ∈ N, q' n 0 = 0)
    (hdenom : ∀ n ∈ N, s ^ 2 + α * s + lam n ≠ 0)
    (hu_ne : complexLaplace u s ≠ 0) :
    complexLaplace (fun t ↦ ∑ n ∈ N, c n * q n t) s / complexLaplace u s =
      modalTransferFunction N α lam b c s := by
  rw [complexLaplace_modal_output_eq N α s lam b c u q q' q'' hsol hq_int hq'_int hq''_int
    hq0 hq'0 hdenom, mul_div_cancel_right₀ _ hu_ne]

end ModalTransferFunction

section Witnesses

private lemma integrableOn_cexp_neg_mul_cexp_neg_real {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * Complex.exp (-(a : ℂ) * (t : ℂ)))
      (Ioi 0) := by
  have heq : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * Complex.exp (-(a : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (-(s + (a : ℂ)) * (t : ℂ)) := by
    ext t
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [heq]
  refine integrableOn_exp_mul_complex_Ioi ?_ 0
  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
  linarith

private lemma integral_cexp_neg_mul_cexp_neg_real {a : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : 0 < s.re) :
    (∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * Complex.exp (-(a : ℂ) * (t : ℂ))) =
      1 / (s + (a : ℂ)) := by
  have heq : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * Complex.exp (-(a : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ Complex.exp (-(s + (a : ℂ)) * (t : ℂ)) := by
    ext t
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [heq, integral_exp_mul_complex_Ioi (a := -(s + (a : ℂ))) (by simp; linarith) 0]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hne : s + (a : ℂ) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith
  field_simp [hne]

private lemma hasDerivAt_cexp_neg_real_mul_const (a : ℝ) (c : ℂ) (t : ℝ) :
    HasDerivAt (fun r : ℝ ↦ c * Complex.exp (-(a : ℂ) * (r : ℂ)))
      ((-((a : ℂ)) * c) * Complex.exp (-(a : ℂ) * (t : ℂ))) t := by
  have h := (hasDerivAt_cexp_neg_mul_apply (a : ℂ) t).const_mul c
  refine h.congr_deriv ?_
  ring

/-- Intended-domain positive witness for `LaplaceTransform.complexLaplace_modal_output_div_eq`:
for $\alpha = 3$, $\lambda = 2$, $b = c = 1$ on the single mode $\{()\}$, trajectory
$q(t) = \mathrm{e}^{-t} - 2\mathrm{e}^{-2t} + \mathrm{e}^{-3t}$, and forcing
$u(t) = 2\mathrm{e}^{-3t}$, every hypothesis holds throughout $\mathrm{Re}(s) > 0$,
$\mathcal{L}[u](s) = 2 / (s + 3) \neq 0$, and
$\mathcal{L}[y](s) / \mathcal{L}[u](s) = H_{\{()\}}(s) = (s^2 + 3 s + 2)^{-1}$. -/
theorem complexLaplace_dampedSecondOrder_zero_init_witness {s : ℂ} (hs : 0 < s.re) :
    let q : ℝ → ℂ := fun t ↦ Complex.exp (-(1 : ℂ) * t) - 2 * Complex.exp (-(2 : ℂ) * t) +
      Complex.exp (-(3 : ℂ) * t)
    let u : ℝ → ℂ := fun t ↦ 2 * Complex.exp (-(3 : ℂ) * t)
    complexLaplace u s = 2 / (s + 3) ∧ complexLaplace u s ≠ 0 ∧
      complexLaplace (fun t ↦ ∑ _n ∈ ({()} : Finset Unit), (1 : ℂ) * q t) s /
        complexLaplace u s =
        modalTransferFunction ({()} : Finset Unit) 3 (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1) s := by
  intro q u
  let q' : ℝ → ℂ := fun t ↦ -Complex.exp (-(1 : ℂ) * t) + 4 * Complex.exp (-(2 : ℂ) * t) -
    3 * Complex.exp (-(3 : ℂ) * t)
  let q'' : ℝ → ℂ := fun t ↦ Complex.exp (-(1 : ℂ) * t) - 8 * Complex.exp (-(2 : ℂ) * t) +
    9 * Complex.exp (-(3 : ℂ) * t)
  have hsol : IsDampedSecondOrderTriple 3 2 (fun t ↦ (1 : ℂ) * u t) q q' q'' := by
    refine isDampedSecondOrderTriple_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (by fun_prop : Continuous q).continuousOn
    · exact (by fun_prop : Continuous q').continuousOn
    · intro t _
      have h1 := hasDerivAt_cexp_neg_real_mul_const 1 1 t
      have h2 := hasDerivAt_cexp_neg_real_mul_const 2 (-2) t
      have h3 := hasDerivAt_cexp_neg_real_mul_const 3 1 t
      have hsum := (h1.add h2).add h3
      have hq_eq : q = fun r : ℝ ↦ 1 * Complex.exp (-(1 : ℂ) * r) +
          (-2) * Complex.exp (-(2 : ℂ) * r) + 1 * Complex.exp (-(3 : ℂ) * r) := by
        ext r; simp only [q]; ring
      rw [hq_eq]
      refine hsum.congr_deriv ?_
      simp only [q']
      push_cast
      ring
    · intro t _
      have h1 := hasDerivAt_cexp_neg_real_mul_const 1 (-1) t
      have h2 := hasDerivAt_cexp_neg_real_mul_const 2 4 t
      have h3 := hasDerivAt_cexp_neg_real_mul_const 3 (-3) t
      have hsum := (h1.add h2).add h3
      have hq'_eq : q' = fun r : ℝ ↦ (-1) * Complex.exp (-(1 : ℂ) * r) +
          4 * Complex.exp (-(2 : ℂ) * r) + (-3) * Complex.exp (-(3 : ℂ) * r) := by
        ext r; simp only [q']; ring
      rw [hq'_eq]
      refine hsum.congr_deriv ?_
      simp only [q'']
      push_cast
      ring
    · intro t _
      simp only [q, q', q'', u]
      ring
  have he1 := integrableOn_cexp_neg_mul_cexp_neg_real (a := 1) one_pos hs
  have he2 := integrableOn_cexp_neg_mul_cexp_neg_real (a := 2) (by norm_num) hs
  have he3 := integrableOn_cexp_neg_mul_cexp_neg_real (a := 3) (by norm_num) hs
  have hq_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * q t) (Ioi 0) := by
    have heq : (fun t : ℝ ↦ Complex.exp (-s * t) * q t) =
        fun t : ℝ ↦ (Complex.exp (-s * t) * Complex.exp (-(1 : ℂ) * t)) -
          2 * (Complex.exp (-s * t) * Complex.exp (-(2 : ℂ) * t)) +
          (Complex.exp (-s * t) * Complex.exp (-(3 : ℂ) * t)) := by
      ext t; simp only [q]; ring
    rw [heq]
    exact (he1.sub (he2.const_mul 2)).add he3
  have hq'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * q' t) (Ioi 0) := by
    have heq : (fun t : ℝ ↦ Complex.exp (-s * t) * q' t) =
        fun t : ℝ ↦ -(Complex.exp (-s * t) * Complex.exp (-(1 : ℂ) * t)) +
          4 * (Complex.exp (-s * t) * Complex.exp (-(2 : ℂ) * t)) -
          3 * (Complex.exp (-s * t) * Complex.exp (-(3 : ℂ) * t)) := by
      ext t; simp only [q']; ring
    rw [heq]
    exact (he1.neg.add (he2.const_mul 4)).sub (he3.const_mul 3)
  have hq''_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * q'' t) (Ioi 0) := by
    have heq : (fun t : ℝ ↦ Complex.exp (-s * t) * q'' t) =
        fun t : ℝ ↦ (Complex.exp (-s * t) * Complex.exp (-(1 : ℂ) * t)) -
          8 * (Complex.exp (-s * t) * Complex.exp (-(2 : ℂ) * t)) +
          9 * (Complex.exp (-s * t) * Complex.exp (-(3 : ℂ) * t)) := by
      ext t; simp only [q'']; ring
    rw [heq]
    exact (he1.sub (he2.const_mul 8)).add (he3.const_mul 9)
  have hq0 : q 0 = 0 := by simp [q]; ring
  have hq'0 : q' 0 = 0 := by simp [q']; ring
  have hdenom : s ^ 2 + 3 * s + 2 ≠ 0 := by
    have hfac : s ^ 2 + 3 * s + 2 = (s + 1) * (s + 2) := by ring
    rw [hfac]
    refine mul_ne_zero ?_ ?_
    · intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
      linarith
    · intro h0
      have hre := congr_arg Complex.re h0
      simp only [Complex.add_re, Complex.zero_re] at hre
      norm_num at hre
      linarith
  have hu_lap : complexLaplace u s = 2 / (s + 3) := by
    have he3_val := integral_cexp_neg_mul_cexp_neg_real (a := 3) (by norm_num) hs
    have hu_eq : u = fun t : ℝ ↦ (2 : ℂ) * Complex.exp (-((3 : ℝ) : ℂ) * (t : ℂ)) := by
      ext t; simp [u]
    rw [hu_eq, complexLaplace_const_mul, complexLaplace_def, he3_val]
    push_cast
    ring
  have hu_ne : complexLaplace u s ≠ 0 := by
    rw [hu_lap]
    refine div_ne_zero (by norm_num) ?_
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.zero_re] at hre
    norm_num at hre
    linarith
  refine ⟨hu_lap, hu_ne, ?_⟩
  exact complexLaplace_modal_output_div_eq ({()} : Finset Unit) 3 s
    (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1) u (fun _ ↦ q) (fun _ ↦ q') (fun _ ↦ q'')
    (fun _ _ ↦ hsol) (fun _ _ ↦ hq_int) (fun _ _ ↦ hq'_int) (fun _ _ ↦ hq''_int)
    (fun _ _ ↦ hq0) (fun _ _ ↦ hq'0) (fun _ _ ↦ hdenom) hu_ne

/-- Nonzero initial-condition sharpness witness for
`LaplaceTransform.complexLaplace_dampedSecondOrder_zero_init`: for $\alpha = 3$, $\lambda = 2$,
$q(t) = \mathrm{e}^{-t}$, and $u(t) = 0$ (so $q(0) = 1$, $q'(0) = -1$), throughout
$\mathrm{Re}(s) > 0$ we have
$(s^2 + 3 s + 2)\,\mathcal{L}[q](s) = s + 2 \neq 0$, demonstrating that the zero initial conditions
$q(0) = q'(0) = 0$ cannot be omitted from the zero-initial transfer identity
$\mathcal{L}[q](s) = (s^2 + \alpha s + \lambda)^{-1}\mathcal{L}[u](s)$. -/
theorem complexLaplace_dampedSecondOrder_nonzero_init_witness {s : ℂ} (hs : 0 < s.re) :
    let q : ℝ → ℂ := fun t ↦ Complex.exp (-(1 : ℂ) * t)
    (s ^ 2 + 3 * s + 2) * complexLaplace q s = s + 2 ∧
      (s ^ 2 + 3 * s + 2) * complexLaplace q s ≠ 0 := by
  intro q
  let q' : ℝ → ℂ := fun t ↦ -Complex.exp (-(1 : ℂ) * t)
  let q'' : ℝ → ℂ := fun t ↦ Complex.exp (-(1 : ℂ) * t)
  have hsol : IsDampedSecondOrderTriple 3 2 (0 : ℝ → ℂ) q q' q'' := by
    refine isDampedSecondOrderTriple_iff.mpr ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact (by fun_prop : Continuous q).continuousOn
    · exact (by fun_prop : Continuous q').continuousOn
    · intro t _
      have h1 := hasDerivAt_cexp_neg_real_mul_const 1 1 t
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp [q])).congr_deriv ?_
      simp [q']
    · intro t _
      have h1 := hasDerivAt_cexp_neg_real_mul_const 1 (-1) t
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by simp [q'])).congr_deriv ?_
      simp [q'']
    · intro t _
      simp only [q, q', q'', Pi.zero_apply]
      ring
  have he1 := integrableOn_cexp_neg_mul_cexp_neg_real (a := 1) one_pos hs
  have hq'_int : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * q' t) (Ioi 0) := by
    have heq : (fun t : ℝ ↦ Complex.exp (-s * t) * q' t) =
        fun t : ℝ ↦ -(Complex.exp (-s * t) * Complex.exp (-(1 : ℂ) * t)) := by
      ext t; simp [q']
    rw [heq]
    exact he1.neg
  have heq_main := complexLaplace_dampedSecondOrder_eq hsol he1 hq'_int he1
  have hq0 : q 0 = 1 := by simp [q]
  have hq'0 : q' 0 = -1 := by simp [q']
  rw [complexLaplace_zero, zero_add, hq0, hq'0] at heq_main
  have hres : (s ^ 2 + 3 * s + 2) * complexLaplace q s = s + 2 := by
    rw [heq_main]
    ring
  refine ⟨hres, ?_⟩
  rw [hres]
  intro h0
  have hre := congr_arg Complex.re h0
  simp only [Complex.add_re, Complex.zero_re] at hre
  norm_num at hre
  linarith

end Witnesses

end LaplaceTransform
