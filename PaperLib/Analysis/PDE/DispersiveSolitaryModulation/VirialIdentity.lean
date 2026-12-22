module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Localized Virial–Morawetz Monotonicity, Second-Moment Convexity, and Glassey Concavity

Localized virial–Morawetz monotonicity identities, pointwise mass and momentum–stress conservation
laws, the Pohozaev virial–energy identity, and Glassey's concave finite-time blow-up obstruction
for $i\,\partial_t u + \partial_x^2 u + \mu\,g(|u|^2) u = 0$.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.PDE.nlsStressDefect`: nonlinear Schrödinger Legendre stress (Pohozaev–virial) defect
  `s * g s - G s`.
- `PaperLib.PDE.nlsMassDensity`, `PaperLib.PDE.nlsMomentumDensity`: pointwise mass density
  `|z|^2` and momentum density `Im(conj z * w)`.
- `PaperLib.PDE.nlsWeightedMass`, `PaperLib.PDE.nlsVirialMomentum`, `PaperLib.PDE.nlsEnergy`:
  localized `φ`-weighted mass, localized virial momentum `I_ψ(f)`, and NLS Hamiltonian energy.
- `PaperLib.PDE.IsNLSSolution`: global classical solution predicate for the 1D NLS equation.
- `PaperLib.PDE.nlsPowerVirialAccel`: Zakharov–Glassey quadratic virial acceleration functional
  for pure-power nonlinearities.
- `PaperLib.PDE.nlsFreeGaussianMoment`, `PaperLib.PDE.nlsConcaveBlowupMoment`,
  `PaperLib.PDE.nlsPlaneWave`: free Gaussian second-moment curve, concave blow-up curve, and
  plane-wave NLS profiles.

## Main results

- `PaperLib.PDE.nlsStressDefect_rpow`, `PaperLib.PDE.abs_nlsMomentumDensity_le`: pure-power stress
  defect identity and pointwise Cauchy–Schwarz bound for the momentum density.
- `PaperLib.PDE.IsNLSSolution.hasDerivAt_time`, `PaperLib.PDE.hasDerivAt_nlsMassDensity`,
  `PaperLib.PDE.nlsMassDensity_continuity_eq_zero`,
  `PaperLib.PDE.two_mul_deriv_nlsMomentumDensity`: pointwise local mass continuity and
  momentum–stress balance conservation laws along classical NLS solutions.
- `PaperLib.PDE.hasDerivAt_nlsWeightedMass`, `PaperLib.PDE.hasDerivAt_nlsVirialMomentum`:
  time derivative of localized weighted mass and the localized virial–Morawetz identity for
  compactly supported `C^4` weights.
- `PaperLib.PDE.abs_nlsVirialMomentum_le_toLp`, `PaperLib.PDE.abs_nlsVirialMomentum_le_sqrt`,
  `PaperLib.PDE.morawetz_dispersion_integral_eq`, `PaperLib.PDE.morawetz_dispersion_integral_le`:
  `L²` Cauchy–Schwarz bounds and time-averaged Morawetz space-time dispersion bounds on `[t₁, t₂]`.
- `PaperLib.PDE.nlsPowerVirialAccel_eq_integral`,
  `PaperLib.PDE.nlsPowerVirialAccel_eq_energy_sub_kinetic`,
  `PaperLib.PDE.nlsPowerVirialAccel_eq_sixteen_energy_add_potential`,
  `PaperLib.PDE.nlsPowerVirialAccel_le_eight_mul_energy`,
  `PaperLib.PDE.nlsPowerVirialAccel_neg_of_energy_neg`: algebraic virial–energy Pohozaev
  identities and negative-energy virial upper bounds in the `p ≥ 2` regime.
- `PaperLib.PDE.glassey_concavity_barrier`, `PaperLib.PDE.glassey_lifespan_le`,
  `PaperLib.PDE.not_glassey_concavity_on_Ici`: Glassey quadratic concavity barrier, explicit
  finite-time lifespan upper bound, and global nonnegativity obstruction on `[t₀, ∞)`.
- `PaperLib.PDE.nlsFreeGaussianMoment_pos`, `PaperLib.PDE.hasDerivAt_nlsFreeGaussianMoment`,
  `PaperLib.PDE.iteratedDeriv_two_nlsFreeGaussianMoment`,
  `PaperLib.PDE.hasDerivAt_nlsConcaveBlowupMoment`,
  `PaperLib.PDE.iteratedDeriv_two_nlsConcaveBlowupMoment`,
  `PaperLib.PDE.nlsConcaveBlowupMoment_two_neg`, `PaperLib.PDE.isNLSSolution_nlsPlaneWave`,
  `PaperLib.PDE.nlsPlaneWave_nonconstant`, `PaperLib.PDE.exists_nonconstant_isNLSSolution`,
  `PaperLib.PDE.not_isNLSSolution_fst`, `PaperLib.PDE.exists_contDiff_not_isNLSSolution`:
  dispersion versus concave blow-up moment curves and plane-wave non-vacuity and non-tautology
  witnesses.

## References

* R. T. Glassey, *On the blowing up of solutions to the Cauchy problem for nonlinear Schrödinger
  equations* (1977), Journal of Mathematical Physics 18(9), 1794–1797, doi:10.1063/1.523491.
* C. S. Morawetz, *Time decay for the nonlinear Klein-Gordon equation* (1968), Proceedings of the
  Royal Society of London. Series A 306, 291–296, doi:10.1098/rspa.1968.0151.
* M. I. Weinstein, *Nonlinear Schrödinger equations and sharp interpolation estimates* (1983),
  Communications in Mathematical Physics 87(4), 567–576, doi:10.1007/bf01208265.
* J. Weidmann, *The virial theorem and its application to the spectral theory of Schrödinger
  operators* (1967), Bulletin of the American Mathematical Society 73(3), 452–456,
  doi:10.1090/s0002-9904-1967-11781-6.
* T. Cazenave, *Semilinear Schrödinger Equations* (2003), American Mathematical Society,
  doi:10.1090/cln/010.
* C. Sulem and P.-L. Sulem, *The Nonlinear Schrödinger Equation: Self-Focusing and Wave Collapse*
  (2004), Springer, doi:10.1007/b98958.
* G. Fibich, *The Nonlinear Schrödinger Equation* (2015), Springer, doi:10.1007/978-3-319-12748-4.
* F. Linares and G. Ponce, *Introduction to Nonlinear Dispersive Equations* (2014), Springer,
  doi:10.1007/978-1-4939-2181-2.
* Kumar Abhinav, Partha Guha, *On Quasi-integrable Deformation Scheme of The KdV System*,
  arXiv:2102.09881 (2021) (source licensed under CC BY 4.0).

## Tags

nonlinear Schrödinger equation, virial identity, Morawetz estimate, Glassey blow-up, Pohozaev
-/

public section
noncomputable section

open MeasureTheory Filter Set
open scoped ContDiff Interval Topology

namespace PaperLib.PDE

/-! ### Nonlinear stress defect, mass-momentum densities, and localized virial functionals -/

/-- Nonlinear Schrödinger Legendre stress (or Pohozaev–virial) defect $P_G(s) = s g(s) - G(s)$. -/
def nlsStressDefect (G g : ℝ → ℝ) (s : ℝ) : ℝ := s * g s - G s

/-- Definitional unfolding of `PaperLib.PDE.nlsStressDefect`. -/
lemma nlsStressDefect_def (G g : ℝ → ℝ) (s : ℝ) : nlsStressDefect G g s = s * g s - G s := by rfl

/-- Evaluation of `PaperLib.PDE.nlsStressDefect` at `s = 0`. -/
@[simp, grind =] lemma nlsStressDefect_zero (G g : ℝ → ℝ) : nlsStressDefect G g 0 = -G 0 := by
  simp [nlsStressDefect_def]

/-- Vanishing of `PaperLib.PDE.nlsStressDefect` at `0` whenever `G 0 = 0`. -/
lemma nlsStressDefect_zero_of_map_zero {G : ℝ → ℝ} (hG : G 0 = 0) (g : ℝ → ℝ) :
    nlsStressDefect G g 0 = 0 := by simp [hG]

/-- Additivity of `PaperLib.PDE.nlsStressDefect` in the nonlinearity pair `(G, g)`. -/
lemma nlsStressDefect_add (G₁ G₂ g₁ g₂ : ℝ → ℝ) (s : ℝ) :
    nlsStressDefect (G₁ + G₂) (g₁ + g₂) s =
      nlsStressDefect G₁ g₁ s + nlsStressDefect G₂ g₂ s := by
  simp only [nlsStressDefect_def, Pi.add_apply]; ring

/-- Scalar homogeneity of `PaperLib.PDE.nlsStressDefect` in the nonlinearity pair `(G, g)`. -/
lemma nlsStressDefect_smul (c : ℝ) (G g : ℝ → ℝ) (s : ℝ) :
    nlsStressDefect (c • G) (c • g) s = c * nlsStressDefect G g s := by
  simp only [nlsStressDefect_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Stress defect $P_{G_p}(s) = \frac{p}{p + 1} s^{p + 1}$ for $s \ge 0$ and $p + 1 \neq 0$. -/
theorem nlsStressDefect_rpow {p s : ℝ} (hp : p + 1 ≠ 0) (hs : 0 ≤ s) :
    nlsStressDefect (fun r ↦ r ^ (p + 1) / (p + 1)) (fun r ↦ r ^ p) s =
      (p / (p + 1)) * s ^ (p + 1) := by
  rw [nlsStressDefect_def]
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [Real.zero_rpow hp]; ring
  · have hpow : s * s ^ p = s ^ (p + 1) := by
      nth_rw 1 [← Real.rpow_one s]; rw [← Real.rpow_add hs_pos, add_comm]
    rw [hpow]; field_simp [hp]; ring

/-- Pointwise Schrödinger mass density $|z|^2 = \|z\|^2$ of $z \in \mathbb{C}$. -/
def nlsMassDensity (z : ℂ) : ℝ := ‖z‖ ^ 2

/-- Definitional unfolding of `PaperLib.PDE.nlsMassDensity`. -/
lemma nlsMassDensity_def (z : ℂ) : nlsMassDensity z = ‖z‖ ^ 2 := by rfl

/-- The Schrödinger mass density vanishes at `0`. -/
@[simp, grind =] lemma nlsMassDensity_zero : nlsMassDensity 0 = 0 := by simp [nlsMassDensity_def]

/-- Nonnegativity of `PaperLib.PDE.nlsMassDensity`. -/
lemma nlsMassDensity_nonneg (z : ℂ) : 0 ≤ nlsMassDensity z := sq_nonneg ‖z‖

/-- Pointwise Schrödinger momentum density $\mathrm{Im}(\bar{z}\,w)$ for $z, w \in \mathbb{C}$. -/
def nlsMomentumDensity (z w : ℂ) : ℝ := (starRingEnd ℂ z * w).im

/-- Definitional unfolding of `PaperLib.PDE.nlsMomentumDensity`. -/
lemma nlsMomentumDensity_def (z w : ℂ) : nlsMomentumDensity z w = (starRingEnd ℂ z * w).im := by rfl

/-- Vanishing of `PaperLib.PDE.nlsMomentumDensity` when its first argument is `0`. -/
@[simp, grind =] lemma nlsMomentumDensity_zero_left (w : ℂ) : nlsMomentumDensity 0 w = 0 := by
  simp [nlsMomentumDensity_def]

/-- Vanishing of `PaperLib.PDE.nlsMomentumDensity` when its second argument is `0`. -/
@[simp, grind =] lemma nlsMomentumDensity_zero_right (z : ℂ) : nlsMomentumDensity z 0 = 0 := by
  simp [nlsMomentumDensity_def]

/-- Diagonal vanishing `PaperLib.PDE.nlsMomentumDensity z z = 0`. -/
@[simp, grind =] lemma nlsMomentumDensity_self (z : ℂ) : nlsMomentumDensity z z = 0 := by
  simp only [nlsMomentumDensity_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

private lemma nlsMomentumDensity_eq_re_mul_im_sub (z w : ℂ) :
    nlsMomentumDensity z w = z.re * w.im - z.im * w.re := by
  simp only [nlsMomentumDensity_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring

/-- Pointwise Cauchy–Schwarz bound $|\mathrm{Im}(\bar{z}\,w)| \le \|z\|\,\|w\|$. -/
theorem abs_nlsMomentumDensity_le (z w : ℂ) : |nlsMomentumDensity z w| ≤ ‖z‖ * ‖w‖ :=
  (Complex.abs_im_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])

/-- The $\phi$-weighted mass $\mathcal{M}_\phi(f) = \int_{\mathbb{R}} \phi(x)\,|f(x)|^2\,dx$. -/
def nlsWeightedMass (φ : ℝ → ℝ) (f : ℝ → ℂ) : ℝ := ∫ x : ℝ, φ x * ‖f x‖ ^ 2

/-- Definitional unfolding of `PaperLib.PDE.nlsWeightedMass`. -/
lemma nlsWeightedMass_def (φ : ℝ → ℝ) (f : ℝ → ℂ) :
    nlsWeightedMass φ f = ∫ x : ℝ, φ x * ‖f x‖ ^ 2 := by rfl

/-- The weighted mass of the zero profile vanishes for every weight. -/
@[simp, grind =] lemma nlsWeightedMass_zero (φ : ℝ → ℝ) : nlsWeightedMass φ 0 = 0 := by
  simp [nlsWeightedMass_def]

/-- The weighted mass with identically zero weight vanishes for every profile. -/
@[simp, grind =] lemma nlsWeightedMass_zero_weight (f : ℝ → ℂ) : nlsWeightedMass 0 f = 0 := by
  simp [nlsWeightedMass_def]

/-- Nonnegativity of `PaperLib.PDE.nlsWeightedMass` for a pointwise nonnegative weight. -/
lemma nlsWeightedMass_nonneg {φ : ℝ → ℝ} (hφ : ∀ x, 0 ≤ φ x) (f : ℝ → ℂ) :
    0 ≤ nlsWeightedMass φ f := integral_nonneg fun x ↦ mul_nonneg (hφ x) (sq_nonneg ‖f x‖)

/-- Localized virial momentum $\mathcal{I}_\psi(f) = 2 \int \psi\,\mathrm{Im}(\bar{f}\,f')$. -/
def nlsVirialMomentum (ψ : ℝ → ℝ) (f : ℝ → ℂ) : ℝ :=
  2 * ∫ x : ℝ, ψ x * (starRingEnd ℂ (f x) * deriv f x).im

/-- Definitional unfolding of `PaperLib.PDE.nlsVirialMomentum`. -/
lemma nlsVirialMomentum_def (ψ : ℝ → ℝ) (f : ℝ → ℂ) :
    nlsVirialMomentum ψ f = 2 * ∫ x : ℝ, ψ x * (starRingEnd ℂ (f x) * deriv f x).im := by rfl

/-- The localized virial momentum of the zero profile vanishes for every weight. -/
@[simp, grind =] lemma nlsVirialMomentum_zero (ψ : ℝ → ℝ) : nlsVirialMomentum ψ 0 = 0 := by
  simp [nlsVirialMomentum_def]

/-- The localized virial momentum with identically zero weight vanishes for every profile. -/
@[simp, grind =] lemma nlsVirialMomentum_zero_weight (f : ℝ → ℂ) : nlsVirialMomentum 0 f = 0 := by
  simp [nlsVirialMomentum_def]

/-- NLS Hamiltonian energy $\mathcal{E}_{\mu, G}(f) = (1/2)\int |f'|^2 - (\mu/2)\int G(|f|^2)$. -/
def nlsEnergy (μ : ℝ) (G : ℝ → ℝ) (f : ℝ → ℂ) : ℝ :=
  (1 / 2) * (∫ x : ℝ, ‖deriv f x‖ ^ 2) - (μ / 2) * ∫ x : ℝ, G (‖f x‖ ^ 2)

/-- Definitional unfolding of `PaperLib.PDE.nlsEnergy`. -/
lemma nlsEnergy_def (μ : ℝ) (G : ℝ → ℝ) (f : ℝ → ℂ) :
    nlsEnergy μ G f = (1 / 2) * (∫ x : ℝ, ‖deriv f x‖ ^ 2) - (μ / 2) * ∫ x : ℝ, G (‖f x‖ ^ 2) := by
  rfl

/-- Vanishing of `PaperLib.PDE.nlsEnergy` on the zero profile whenever `G 0 = 0`. -/
lemma nlsEnergy_zero_of_map_zero (μ : ℝ) {G : ℝ → ℝ} (hG : G 0 = 0) : nlsEnergy μ G 0 = 0 := by
  simp [nlsEnergy_def, hG]

/-! ### Classical NLS solutions and pointwise mass-momentum flux identities -/

/-- Global classical solution of $i\,\partial_t u + \partial_x^2 u + \mu\,g(|u|^2)\,u = 0$ on
$\mathbb{R} \times \mathbb{R}$, with temporal differentiability and spatial $C^2$ regularity. -/
def IsNLSSolution (μ : ℝ) (g : ℝ → ℝ) (u : ℝ → ℝ → ℂ) : Prop :=
  (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧ (∀ t : ℝ, ContDiff ℝ 2 (u t)) ∧
    ∀ t x : ℝ, Complex.I * deriv (fun s ↦ u s x) t + iteratedDeriv 2 (u t) x +
      (μ * g (‖u t x‖ ^ 2) : ℝ) * u t x = 0

/-- Definitional unfolding of `PaperLib.PDE.IsNLSSolution`. -/
lemma isNLSSolution_def (μ : ℝ) (g : ℝ → ℝ) (u : ℝ → ℝ → ℂ) :
    IsNLSSolution μ g u =
      ((∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧ (∀ t : ℝ, ContDiff ℝ 2 (u t)) ∧
        ∀ t x : ℝ, Complex.I * deriv (fun s ↦ u s x) t + iteratedDeriv 2 (u t) x +
          (μ * g (‖u t x‖ ^ 2) : ℝ) * u t x = 0) := by rfl

/-- Equivalence characterization of `PaperLib.PDE.IsNLSSolution`. -/
@[grind =] lemma isNLSSolution_iff {μ : ℝ} {g : ℝ → ℝ} {u : ℝ → ℝ → ℂ} :
    IsNLSSolution μ g u ↔
      (∀ t x : ℝ, DifferentiableAt ℝ (fun s ↦ u s x) t) ∧ (∀ t : ℝ, ContDiff ℝ 2 (u t)) ∧
        ∀ t x : ℝ, Complex.I * deriv (fun s ↦ u s x) t + iteratedDeriv 2 (u t) x +
          (μ * g (‖u t x‖ ^ 2) : ℝ) * u t x = 0 := by rfl

/-- The zero space-time field solves `IsNLSSolution μ g` unconditionally. -/
@[simp] lemma isNLSSolution_zero (μ : ℝ) (g : ℝ → ℝ) : IsNLSSolution μ g 0 := by
  refine isNLSSolution_iff.mpr
    ⟨fun _ _ ↦ differentiableAt_const (0 : ℂ), fun _ ↦ contDiff_const, fun t x ↦ ?_⟩
  rw [Pi.zero_apply, iteratedDeriv_succ']; simp

/-- Pointwise time-derivative formula $\partial_t u = i (\partial_x^2 u + \mu g(|u|^2) u)$ along a
classical NLS solution. -/
theorem IsNLSSolution.hasDerivAt_time {μ : ℝ} {g : ℝ → ℝ} {u : ℝ → ℝ → ℂ}
    (hsol : IsNLSSolution μ g u) (t x : ℝ) :
    HasDerivAt (fun s ↦ u s x)
      (Complex.I * (iteratedDeriv 2 (u t) x + (μ * g (‖u t x‖ ^ 2) : ℝ) * u t x)) t := by
  obtain ⟨hdiff, _, hpde⟩ := isNLSSolution_iff.mp hsol
  have hderiv : deriv (fun s ↦ u s x) t =
      Complex.I * (iteratedDeriv 2 (u t) x + (μ * g (‖u t x‖ ^ 2) : ℝ) * u t x) := by
    have hmul := congrArg (Complex.I * ·) (hpde t x)
    simp only [mul_zero, mul_add, ← mul_assoc, Complex.I_mul_I, neg_one_mul] at hmul
    linear_combination -hmul
  exact hderiv ▸ (hdiff t x).hasDerivAt

private lemma hasDerivAt_re_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y).re) f'.re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_im_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y ↦ (f y).im) f'.im x := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma hasDerivAt_iteratedDeriv_complex {n : WithTop ℕ∞} {k : ℕ} {f : ℝ → ℂ}
    (hf : ContDiff ℝ n f) (hk : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ n) (x : ℝ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv k
    (lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self k) hk) x).hasDerivAt

private lemma contDiff_deriv_uncurry_complex {n : ℕ} {u : ℝ → ℝ → ℂ}
    (hu : ContDiff ℝ (n + 1) (Function.uncurry u)) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ deriv (u p.1) p.2) := by
  have h1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1)
      (fun q : (ℝ × ℝ) × ℝ ↦ Function.uncurry u (q.1.1, q.2)) :=
    (by exact_mod_cast hu : ContDiff ℝ ((n : WithTop ℕ∞) + 1) (Function.uncurry u)).comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have h2 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ fderiv ℝ (u p.1) p.2 1) :=
    (ContDiff.fderiv (f := fun (p : ℝ × ℝ) (y : ℝ) ↦ u p.1 y) h1 contDiff_snd le_rfl).clm_apply
      contDiff_const
  simpa only [fderiv_apply_one_eq_deriv] using h2

private lemma hasDerivAt_norm_sq_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun z ↦ ‖f z‖ ^ 2) (2 * (f x).re * f'.re + 2 * (f x).im * f'.im) x := by
  simp only [Complex.sq_norm, Complex.normSq_apply, ← sq]
  exact (((hasDerivAt_re_comp hf).pow 2).add ((hasDerivAt_im_comp hf).pow 2)).congr_deriv (by ring)

private lemma hasDerivAt_nlsMomentumDensity_comp {f g : ℝ → ℂ} {f' g' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y ↦ nlsMomentumDensity (f y) (g y))
      (f'.re * (g x).im + (f x).re * g'.im - (f'.im * (g x).re + (f x).im * g'.re)) x := by
  simp only [nlsMomentumDensity_eq_re_mul_im_sub]
  exact ((hasDerivAt_re_comp hf).mul (hasDerivAt_im_comp hg)).sub
    ((hasDerivAt_im_comp hf).mul (hasDerivAt_re_comp hg))

/-- **Pointwise local mass continuity identity.** Along any classical solution `u` of the NLS
equation, $\partial_t (|u|^2) = -2\,\partial_x \mathrm{Im}(\bar{u}\,\partial_x u)$ everywhere. -/
theorem hasDerivAt_nlsMassDensity {μ : ℝ} {g : ℝ → ℝ} {u : ℝ → ℝ → ℂ}
    (hsol : IsNLSSolution μ g u) (t x : ℝ) :
    HasDerivAt (fun s ↦ ‖u s x‖ ^ 2)
      (-2 * deriv (fun y ↦ nlsMomentumDensity (u t y) (deriv (u t) y)) x) t := by
  obtain ⟨_, hsmooth, _⟩ := isNLSSolution_iff.mp hsol
  have hd0 : HasDerivAt (u t) (deriv (u t) x) x :=
    ((hsmooth t).differentiable (by norm_num) x).hasDerivAt
  have hd1 : HasDerivAt (deriv (u t)) (iteratedDeriv 2 (u t) x) x := by
    simpa only [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_complex (k := 1) (hsmooth t) (by norm_num) x
  rw [(hasDerivAt_nlsMomentumDensity_comp hd0 hd1).deriv]
  refine (hasDerivAt_norm_sq_comp (hsol.hasDerivAt_time t x)).congr_deriv ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]; ring

/-- Conservation-law form $\partial_t (|u|^2) + 2 \partial_x \mathrm{Im}(\bar{u}\,\partial_x u) = 0$
of the pointwise local mass continuity identity. -/
theorem nlsMassDensity_continuity_eq_zero {μ : ℝ} {g : ℝ → ℝ} {u : ℝ → ℝ → ℂ}
    (hsol : IsNLSSolution μ g u) (t x : ℝ) :
    deriv (fun s ↦ ‖u s x‖ ^ 2) t +
      2 * deriv (fun y ↦ nlsMomentumDensity (u t y) (deriv (u t) y)) x = 0 := by
  rw [(hasDerivAt_nlsMassDensity hsol t x).deriv]; ring

/-- **Pointwise local momentum–stress balance identity.** For any jointly $C^3$ classical NLS
solution `u` and nonlinearity primitive `G` with `HasDerivAt G (g (‖u t x‖ ^ 2)) (‖u t x‖ ^ 2)`
and `DifferentiableAt ℝ g (‖u t x‖ ^ 2)`,
$2\,\partial_t\bigl(\mathrm{Im}(\bar{u}\,\partial_x u)\bigr)
  = \partial_x\bigl(\partial_x^2(|u|^2) - 4\,|\partial_x u|^2 + 2\mu\,P_G(|u|^2)\bigr).$ -/
theorem two_mul_deriv_nlsMomentumDensity {μ : ℝ} {G g : ℝ → ℝ} {u : ℝ → ℝ → ℂ}
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (hsol : IsNLSSolution μ g u) (t x : ℝ)
    (hG : HasDerivAt G (g (‖u t x‖ ^ 2)) (‖u t x‖ ^ 2))
    (hg : DifferentiableAt ℝ g (‖u t x‖ ^ 2)) :
    2 * deriv (fun s ↦ nlsMomentumDensity (u s x) (deriv (u s) x)) t =
      deriv (fun y ↦ iteratedDeriv 2 (fun z ↦ ‖u t z‖ ^ 2) y -
        4 * ‖deriv (u t) y‖ ^ 2 + 2 * μ * nlsStressDefect G g (‖u t y‖ ^ 2)) x := by
  have hut := fun y ↦ hsol.hasDerivAt_time t y
  have hslice : ContDiff ℝ 3 (u t) := hu.comp ((contDiff_const (c := t)).prodMk contDiff_id)
  have hd0 : ∀ y, HasDerivAt (u t) (deriv (u t) y) y := fun y ↦
    (hslice.differentiable (by norm_num) y).hasDerivAt
  have hd1 : ∀ y, HasDerivAt (deriv (u t)) (iteratedDeriv 2 (u t) y) y := fun y ↦ by
    simpa only [iteratedDeriv_one] using
      hasDerivAt_iteratedDeriv_complex (k := 1) hslice (by norm_num) y
  have hd2 := hasDerivAt_iteratedDeriv_complex (k := 2) hslice (by norm_num) x
  have hds := fun y ↦ hasDerivAt_norm_sq_comp (hd0 y)
  have hd2s : ∀ y, HasDerivAt (deriv (fun z ↦ ‖u t z‖ ^ 2))
      (2 * ((deriv (u t) y).re ^ 2 + (deriv (u t) y).im ^ 2 +
        (u t y).re * (iteratedDeriv 2 (u t) y).re +
        (u t y).im * (iteratedDeriv 2 (u t) y).im)) y := fun y ↦ by
    rw [show deriv (fun z ↦ ‖u t z‖ ^ 2) = _ from funext fun z ↦ (hds z).deriv]
    exact (((((hasDerivAt_re_comp (hd0 y)).const_mul 2).mul (hasDerivAt_re_comp (hd1 y))).add
      (((hasDerivAt_im_comp (hd0 y)).const_mul 2).mul (hasDerivAt_im_comp (hd1 y))))).congr_deriv
      (by ring)
  have hd2s_eq : iteratedDeriv 2 (fun z ↦ ‖u t z‖ ^ 2) = _ :=
    funext fun y ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, (hd2s y).deriv]
  have hd3s : HasDerivAt (iteratedDeriv 2 (fun z ↦ ‖u t z‖ ^ 2))
      (2 * (2 * (deriv (u t) x).re * (iteratedDeriv 2 (u t) x).re +
        2 * (deriv (u t) x).im * (iteratedDeriv 2 (u t) x).im +
        ((deriv (u t) x).re * (iteratedDeriv 2 (u t) x).re +
          (u t x).re * (iteratedDeriv 3 (u t) x).re) +
        ((deriv (u t) x).im * (iteratedDeriv 2 (u t) x).im +
          (u t x).im * (iteratedDeriv 3 (u t) x).im))) x := by
    rw [hd2s_eq]
    exact ((((((hasDerivAt_re_comp (hd1 x)).pow 2).add ((hasDerivAt_im_comp (hd1 x)).pow 2)).add
      ((hasDerivAt_re_comp (hd0 x)).mul (hasDerivAt_re_comp hd2))).add
      ((hasDerivAt_im_comp (hd0 x)).mul (hasDerivAt_im_comp hd2))).const_mul 2).congr_deriv
      (by ring)
  have hdg_comp : HasDerivAt (fun y ↦ g (‖u t y‖ ^ 2))
      (deriv g (‖u t x‖ ^ 2) *
        (2 * (u t x).re * (deriv (u t) x).re + 2 * (u t x).im * (deriv (u t) x).im)) x :=
    hg.hasDerivAt.comp x (hds x)
  have hd_stress : HasDerivAt (fun y ↦ 2 * μ * nlsStressDefect G g (‖u t y‖ ^ 2))
      (2 * μ * (‖u t x‖ ^ 2 *
        (deriv g (‖u t x‖ ^ 2) *
          (2 * (u t x).re * (deriv (u t) x).re + 2 * (u t x).im * (deriv (u t) x).im)))) x := by
    simp only [nlsStressDefect_def]
    exact (((((hds x).mul hdg_comp).sub (hG.comp x (hds x))).const_mul (2 * μ))).congr_deriv
      (by ring)
  have hrhs : HasDerivAt
      (fun y ↦ iteratedDeriv 2 (fun z ↦ ‖u t z‖ ^ 2) y -
        4 * ‖deriv (u t) y‖ ^ 2 + 2 * μ * nlsStressDefect G g (‖u t y‖ ^ 2)) _ x :=
    (hd3s.sub ((hasDerivAt_norm_sq_comp (hd1 x)).const_mul 4)).add hd_stress
  have hnonlin : HasDerivAt (fun y ↦ ((μ * g (‖u t y‖ ^ 2) : ℝ) : ℂ) * u t y)
      (((μ * (deriv g (‖u t x‖ ^ 2) *
        (2 * (u t x).re * (deriv (u t) x).re + 2 * (u t x).im * (deriv (u t) x).im)) : ℝ) : ℂ) *
          u t x + ((μ * g (‖u t x‖ ^ 2) : ℝ) : ℂ) * deriv (u t) x) x :=
    (hdg_comp.const_mul μ).ofReal_comp.mul (hd0 x)
  have hv_x : HasDerivAt
      (fun y ↦ Complex.I * (iteratedDeriv 2 (u t) y + (μ * g (‖u t y‖ ^ 2) : ℝ) * u t y)) _ x :=
    (hd2.add hnonlin).const_mul Complex.I
  have hu2 : ContDiff ℝ 2 (Function.uncurry u) := hu.of_le (by norm_num)
  have hcomm : HasDerivAt (fun s ↦ deriv (u s) x)
      (deriv (fun y ↦ deriv (fun s ↦ u s y) t) x) t :=
    deriv_deriv_comm (g := Function.uncurry u) (hu2.contDiffAt.of_le (by simp)) ▸
      hu2.contDiffAt.differentiableAt_deriv_snd.hasDerivAt
  rw [show (fun y ↦ deriv (fun s ↦ u s y) t) = _ from funext fun y ↦ (hut y).deriv,
    hv_x.deriv] at hcomm
  rw [(hasDerivAt_nlsMomentumDensity_comp (hut x) hcomm).deriv, hrhs.deriv]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im]; ring

/-! ### Integrated localized virial–Morawetz identities and $L^2$ dispersion bounds -/

private lemma hasCompactSupport_iteratedDeriv (k : ℕ) {φ : ℝ → ℝ} (hsupp : HasCompactSupport φ) :
    HasCompactSupport (iteratedDeriv k φ) := by
  induction k with
  | zero => simpa using hsupp
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv (𝕜 := ℝ)

private lemma integral_mul_deriv_eq_neg_of_compactSupport {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) (hψ : ContDiff ℝ 1 ψ) :
    (∫ x : ℝ, φ x * deriv ψ x) = -∫ x : ℝ, deriv φ x * ψ x :=
  integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ (hφ.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ (hψ.differentiable one_ne_zero x).hasDerivAt)
    ((hφ.continuous.mul (hψ.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      hsupp.mul_right)
    (((hφ.continuous_deriv le_rfl).mul hψ.continuous).integrable_of_hasCompactSupport
      (hsupp.deriv (𝕜 := ℝ)).mul_right)
    ((hφ.continuous.mul hψ.continuous).integrable_of_hasCompactSupport hsupp.mul_right)

private lemma norm_mul_le_of_tsupport {φ : ℝ → ℝ} {K : ℝ × ℝ → ℝ} {t₀ C s x : ℝ}
    (hC : ∀ p ∈ Metric.closedBall t₀ 1 ×ˢ tsupport φ, ‖K p‖ ≤ C)
    (hs : s ∈ Metric.closedBall t₀ 1) : ‖φ x * K (s, x)‖ ≤ ‖φ x‖ * C := by
  by_cases hx : x ∈ tsupport φ
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC (s, x) ⟨hs, hx⟩) (norm_nonneg _)
  · rw [image_eq_zero_of_notMem_tsupport hx]; simp

private lemma integrable_norm_mul_const_of_compactSupport {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : HasCompactSupport φ) (C : ℝ) : Integrable (fun x ↦ ‖φ x‖ * C) :=
  (hφ.norm.mul continuous_const).integrable_of_hasCompactSupport (hsupp.norm.mul_right)

private lemma continuous_integral_mul_of_compactSupport {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H)) :
    Continuous (fun t ↦ ∫ x : ℝ, φ x * H t x) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ 1).prod hsupp).exists_bound_of_continuousOn
    hH.continuousOn
  refine continuousAt_of_dominated (bound := fun x ↦ ‖φ x‖ * C)
    (Eventually.of_forall fun t ↦
      (hφ.mul (hH.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    ?_ (integrable_norm_mul_const_of_compactSupport hφ hsupp C)
    (ae_of_all _ fun x ↦
      (continuous_const.mul (hH.comp (continuous_id.prodMk continuous_const))).continuousAt)
  filter_upwards [Metric.closedBall_mem_nhds t₀ zero_lt_one] with t ht
  exact ae_of_all _ fun x ↦ norm_mul_le_of_tsupport hC ht

private lemma intervalIntegrable_integral_mul_of_compactSupport {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    {H : ℝ → ℝ → ℝ} (hH : Continuous (Function.uncurry H)) (t₁ t₂ : ℝ) :
    IntervalIntegrable (fun t ↦ ∫ x : ℝ, φ x * H t x) volume t₁ t₂ :=
  (continuous_integral_mul_of_compactSupport hφ hsupp hH).intervalIntegrable t₁ t₂

private lemma hasDerivAt_integral_mul_of_compactSupport {φ : ℝ → ℝ}
    (hφ : Continuous φ) (hsupp : HasCompactSupport φ)
    {F : ℝ → ℝ → ℝ} (hF : ContDiff ℝ 1 (Function.uncurry F)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x : ℝ, φ x * F s x) (∫ x : ℝ, φ x * deriv (fun s ↦ F s x) t) t := by
  have hF' : Continuous fun p : ℝ × ℝ ↦ deriv (fun s ↦ F s p.2) p.1 := by
    have h1 : ContDiff ℝ 1 (fun q : (ℝ × ℝ) × ℝ ↦ Function.uncurry F (q.2, q.1.2)) :=
      hF.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    have h2 : ContDiff ℝ 0 (fun p : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ F s p.2) p.1 1) :=
      (ContDiff.fderiv (f := fun (p : ℝ × ℝ) (s : ℝ) ↦ F s p.2) h1 contDiff_fst le_rfl).clm_apply
        contDiff_const
    simpa only [fderiv_apply_one_eq_deriv] using h2.continuous
  obtain ⟨M, hM⟩ := ((isCompact_closedBall t 1).prod hsupp).exists_bound_of_continuousOn
    hF'.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Metric.closedBall t 1)
    (F := fun s x ↦ φ x * F s x) (F' := fun s x ↦ φ x * deriv (fun r ↦ F r x) s)
    (bound := fun x ↦ ‖φ x‖ * M) (Metric.closedBall_mem_nhds t zero_lt_one)
    (Eventually.of_forall fun s ↦
      (hφ.mul (hF.continuous.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    ((hφ.mul (hF.continuous.comp
      (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport hsupp.mul_right)
    ((hφ.mul (hF'.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
    (ae_of_all _ fun x s hs ↦ norm_mul_le_of_tsupport (K := fun p ↦ deriv (fun r ↦ F r p.2) p.1)
      hM hs)
    (integrable_norm_mul_const_of_compactSupport hφ hsupp M) ?_).2
  refine ae_of_all _ fun x s _ ↦ ?_
  have hd : DifferentiableAt ℝ (fun r ↦ F r x) s := by
    change DifferentiableAt ℝ (Function.uncurry F ∘ fun r ↦ (r, x)) s
    exact (hF.differentiable one_ne_zero (s, x)).comp s
      (differentiableAt_id.prodMk (differentiableAt_const x))
  exact hd.hasDerivAt.const_mul (φ x)

private lemma contDiff_norm_sq_comp {n : WithTop ℕ∞} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → ℂ} (hf : ContDiff ℝ n f) : ContDiff ℝ n (fun x ↦ ‖f x‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, ← sq]
  exact ((Complex.reCLM.contDiff.comp hf).pow 2).add ((Complex.imCLM.contDiff.comp hf).pow 2)

private lemma contDiff_nlsMomentumDensity_comp {n : WithTop ℕ∞} {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f g : X → ℂ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun x ↦ nlsMomentumDensity (f x) (g x)) := by
  simp only [nlsMomentumDensity_eq_re_mul_im_sub]
  exact ((Complex.reCLM.contDiff.comp hf).mul (Complex.imCLM.contDiff.comp hg)).sub
    ((Complex.imCLM.contDiff.comp hf).mul (Complex.reCLM.contDiff.comp hg))

/-- **Time derivative of localized weighted mass.** For any compactly supported $C^1$ weight
$\phi : \mathbb{R} \to \mathbb{R}$ and jointly $C^1$ classical NLS solution $u$,
$\frac{d}{dt} \mathcal{M}_\phi(u(t)) = \mathcal{I}_{\phi'}(u(t))$. -/
theorem hasDerivAt_nlsWeightedMass {μ : ℝ} {g φ : ℝ → ℝ} {u : ℝ → ℝ → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hsol : IsNLSSolution μ g u) (t : ℝ) :
    HasDerivAt (fun s ↦ nlsWeightedMass φ (u s)) (nlsVirialMomentum (deriv φ) (u t)) t := by
  obtain ⟨_, hsmooth2, _⟩ := isNLSSolution_iff.mp hsol
  have hd := hasDerivAt_integral_mul_of_compactSupport hφ.continuous hsupp
    (F := fun s x ↦ ‖u s x‖ ^ 2) (contDiff_norm_sq_comp hu) t
  rw [show (fun s ↦ ∫ x : ℝ, φ x * ‖u s x‖ ^ 2) = fun s ↦ nlsWeightedMass φ (u s) from rfl] at hd
  have hpt : ∀ x, φ x * deriv (fun s ↦ ‖u s x‖ ^ 2) t =
      -2 * (φ x * deriv (fun y ↦ nlsMomentumDensity (u t y) (deriv (u t) y)) x) := fun x ↦ by
    rw [(hasDerivAt_nlsMassDensity hsol t x).deriv]; ring
  have hmom_c1 := contDiff_nlsMomentumDensity_comp ((hsmooth2 t).of_le (by norm_num))
    ((hsmooth2 t).deriv' (n := 1))
  refine hd.congr_deriv ?_
  simp_rw [hpt, integral_const_mul, integral_mul_deriv_eq_neg_of_compactSupport hφ hsupp hmom_c1]
  simp only [nlsVirialMomentum_def, nlsMomentumDensity_def]; ring

/-- **Localized virial–Morawetz identity.** For any compactly supported $C^4$ weight
$\phi : \mathbb{R} \to \mathbb{R}$, jointly $C^3$ classical NLS solution $u$, $C^1$ nonlinearity
$g : \mathbb{R} \to \mathbb{R}$, and primitive $G : \mathbb{R} \to \mathbb{R}$ satisfying
`HasDerivAt G (g s) s` for all $s \in \mathbb{R}$,
$\frac{d}{dt} \mathcal{I}_{\phi'}(u(t)) = 4 \int \phi'' |\partial_x u|^2 - \int \phi^{(4)} |u|^2
- 2\mu \int \phi'' P_G(|u|^2)$. -/
theorem hasDerivAt_nlsVirialMomentum {μ : ℝ} {G g φ : ℝ → ℝ} {u : ℝ → ℝ → ℂ}
    (hφ : ContDiff ℝ 4 φ) (hsupp : HasCompactSupport φ)
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (hsol : IsNLSSolution μ g u)
    (hG : ∀ s : ℝ, HasDerivAt G (g s) s) (hg : ContDiff ℝ 1 g) (t : ℝ) :
    HasDerivAt (fun s ↦ nlsVirialMomentum (deriv φ) (u s))
      (4 * (∫ x : ℝ, iteratedDeriv 2 φ x * ‖deriv (u t) x‖ ^ 2) -
        (∫ x : ℝ, iteratedDeriv 4 φ x * ‖u t x‖ ^ 2) -
        2 * μ * ∫ x : ℝ, iteratedDeriv 2 φ x * nlsStressDefect G g (‖u t x‖ ^ 2)) t := by
  have hφ1 : ContDiff ℝ 3 (deriv φ) := hφ.deriv'
  have hφ2 : ContDiff ℝ 2 (iteratedDeriv 2 φ) := by
    rw [iteratedDeriv_eq_iterate]; exact hφ.iterate_deriv' 2 2
  have hφ3 : ContDiff ℝ 1 (iteratedDeriv 3 φ) := by
    rw [iteratedDeriv_eq_iterate]; exact hφ.iterate_deriv' 1 3
  have hsupp2 := hasCompactSupport_iteratedDeriv 2 hsupp
  have hux_c2 := contDiff_deriv_uncurry_complex (n := 2) (by exact_mod_cast hu)
  have hF : ContDiff ℝ 1
      (Function.uncurry fun s x ↦ nlsMomentumDensity (u s x) (deriv (u s) x)) :=
    contDiff_nlsMomentumDensity_comp (hu.of_le (by norm_num)) (hux_c2.of_le (by norm_num))
  have hd_raw := (hasDerivAt_integral_mul_of_compactSupport hφ1.continuous
    (hsupp.deriv (𝕜 := ℝ)) hF t).const_mul 2
  have hfun : (fun s ↦ 2 * ∫ x : ℝ, deriv φ x * nlsMomentumDensity (u s x) (deriv (u s) x)) =
      fun s ↦ nlsVirialMomentum (deriv φ) (u s) := by
    ext s; simp [nlsVirialMomentum_def, nlsMomentumDensity_def]
  rw [hfun] at hd_raw; refine hd_raw.congr_deriv ?_
  have hslice : ContDiff ℝ 3 (u t) := hu.comp ((contDiff_const (c := t)).prodMk contDiff_id)
  have hs_c3 : ContDiff ℝ 3 (fun z ↦ ‖u t z‖ ^ 2) := contDiff_norm_sq_comp hslice
  have hs2_c1 : ContDiff ℝ 1 (iteratedDeriv 2 (fun z ↦ ‖u t z‖ ^ 2)) := by
    rw [iteratedDeriv_eq_iterate]; exact hs_c3.iterate_deriv' 1 2
  have hs1_c1 : ContDiff ℝ 1 (deriv (fun z ↦ ‖u t z‖ ^ 2)) :=
    (hs_c3.deriv' (n := 2)).of_le (by norm_num)
  have hux_c1 : ContDiff ℝ 1 (fun y ↦ ‖deriv (u t) y‖ ^ 2) :=
    contDiff_norm_sq_comp ((hslice.deriv' (n := 2)).of_le (by norm_num))
  have hG_c1 : ContDiff ℝ 1 G := contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hG s).differentiableAt, (funext fun s ↦ (hG s).deriv) ▸ hg.continuous⟩
  have hst_c1 : ContDiff ℝ 1 (fun y ↦ nlsStressDefect G g (‖u t y‖ ^ 2)) := by
    simp only [nlsStressDefect_def]
    have hs_c1 : ContDiff ℝ 1 (fun y ↦ ‖u t y‖ ^ 2) := hs_c3.of_le (by norm_num)
    exact (hs_c1.mul (hg.comp hs_c1)).sub (hG_c1.comp hs_c1)
  let Q : ℝ → ℝ := fun y ↦ iteratedDeriv 2 (fun z ↦ ‖u t z‖ ^ 2) y -
    4 * ‖deriv (u t) y‖ ^ 2 + 2 * μ * nlsStressDefect G g (‖u t y‖ ^ 2)
  have hQ_c1 : ContDiff ℝ 1 Q :=
    (hs2_c1.sub (contDiff_const.mul hux_c1)).add (contDiff_const.mul hst_c1)
  have hpt : (2 * ∫ x : ℝ, deriv φ x *
        deriv (fun s ↦ nlsMomentumDensity (u s x) (deriv (u s) x)) t) =
      ∫ x : ℝ, deriv φ x * deriv Q x := by
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    have hbal := two_mul_deriv_nlsMomentumDensity hu hsol t x (hG _)
      (hg.differentiable one_ne_zero _)
    dsimp only [Q]; linear_combination deriv φ x * hbal
  have hdφ_eq : deriv (deriv φ) = iteratedDeriv 2 φ := by
    ext x; rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  rw [hpt, integral_mul_deriv_eq_neg_of_compactSupport (hφ1.of_le (by norm_num))
    (hsupp.deriv (𝕜 := ℝ)) hQ_c1, hdφ_eq]
  have hi_s2 : Integrable (fun x ↦ iteratedDeriv 2 φ x * iteratedDeriv 2 (fun z ↦ ‖u t z‖ ^ 2) x) :=
    (hφ2.continuous.mul hs2_c1.continuous).integrable_of_hasCompactSupport hsupp2.mul_right
  have hi_ux : Integrable (fun x ↦ iteratedDeriv 2 φ x * ‖deriv (u t) x‖ ^ 2) :=
    (hφ2.continuous.mul hux_c1.continuous).integrable_of_hasCompactSupport hsupp2.mul_right
  have hi_st : Integrable (fun x ↦ iteratedDeriv 2 φ x * nlsStressDefect G g (‖u t x‖ ^ 2)) :=
    (hφ2.continuous.mul hst_c1.continuous).integrable_of_hasCompactSupport hsupp2.mul_right
  have hsplit : (∫ x : ℝ, iteratedDeriv 2 φ x * Q x) =
      (∫ x : ℝ, iteratedDeriv 2 φ x * iteratedDeriv 2 (fun z ↦ ‖u t z‖ ^ 2) x) -
        4 * (∫ x : ℝ, iteratedDeriv 2 φ x * ‖deriv (u t) x‖ ^ 2) +
        2 * μ * ∫ x : ℝ, iteratedDeriv 2 φ x * nlsStressDefect G g (‖u t x‖ ^ 2) := by
    have h12 : Integrable fun x ↦ iteratedDeriv 2 φ x * iteratedDeriv 2 (fun z ↦ ‖u t z‖ ^ 2) x -
        4 * (iteratedDeriv 2 φ x * ‖deriv (u t) x‖ ^ 2) := hi_s2.sub (hi_ux.const_mul 4)
    calc (∫ x : ℝ, iteratedDeriv 2 φ x * Q x)
        = ∫ x : ℝ, ((iteratedDeriv 2 φ x * iteratedDeriv 2 (fun z ↦ ‖u t z‖ ^ 2) x -
            4 * (iteratedDeriv 2 φ x * ‖deriv (u t) x‖ ^ 2)) +
            2 * μ * (iteratedDeriv 2 φ x * nlsStressDefect G g (‖u t x‖ ^ 2))) :=
          integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only [Q]; ring)
      _ = _ := by
          rw [integral_add h12 (hi_st.const_mul (2 * μ)), integral_sub hi_s2 (hi_ux.const_mul 4),
            integral_const_mul, integral_const_mul]
  have hs2_eq : iteratedDeriv 2 (fun z ↦ ‖u t z‖ ^ 2) = deriv (deriv (fun z ↦ ‖u t z‖ ^ 2)) := by
    ext x; rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  rw [hsplit, hs2_eq,
    integral_mul_deriv_eq_neg_of_compactSupport (hφ2.of_le (by norm_num)) hsupp2 hs1_c1,
    (iteratedDeriv_succ (n := 2)).symm,
    integral_mul_deriv_eq_neg_of_compactSupport hφ3 (hasCompactSupport_iteratedDeriv 3 hsupp)
      (hs_c3.of_le (by norm_num)),
    (iteratedDeriv_succ (n := 3)).symm, neg_neg]
  ring

private lemma inner_toLp_norm_eq {f g : ℝ → ℂ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    inner ℝ (hf.norm.toLp fun x ↦ ‖f x‖) (hg.norm.toLp fun x ↦ ‖g x‖) = ∫ x : ℝ, ‖f x‖ * ‖g x‖ ∧
      ‖hf.norm.toLp fun x ↦ ‖f x‖‖ = ‖hf.toLp f‖ := by
  refine ⟨by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hf.norm.coeFn_toLp, hg.norm.coeFn_toLp] with x hfx hgx
    simp [hfx, hgx, mul_comm], ?_⟩
  rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm f hf.aestronglyMeasurable]

private lemma integral_norm_mul_le_toLp {f g : ℝ → ℂ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    ∫ x : ℝ, ‖f x‖ * ‖g x‖ ≤ ‖hf.toLp f‖ * ‖hg.toLp g‖ := by
  have hcs := real_inner_le_norm (hf.norm.toLp fun x ↦ ‖f x‖) (hg.norm.toLp fun x ↦ ‖g x‖)
  rwa [(inner_toLp_norm_eq hf hg).1, (inner_toLp_norm_eq hf hg).2,
    (inner_toLp_norm_eq hg hf).2] at hcs

private lemma norm_toLp_two_sq {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x : ℝ, ‖f x‖ ^ 2 := by
  have hsq := (real_inner_self_eq_norm_sq (hf.norm.toLp fun x ↦ ‖f x‖)).symm
  rw [(inner_toLp_norm_eq hf hf).1, (inner_toLp_norm_eq hf hf).2] at hsq
  simpa only [sq] using hsq

/-- **$L^2$ Cauchy–Schwarz bound on localized virial momentum** in terms of `Lp` norms:
$|\mathcal{I}_\psi(f)| \le 2 M_1 \|f\|_{L^2} \|f'\|_{L^2}$. -/
theorem abs_nlsVirialMomentum_le_toLp {ψ : ℝ → ℝ} {f : ℝ → ℂ} {M₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hψ : ∀ x, |ψ x| ≤ M₁)
    (hf : MemLp f 2 volume) (hdf : MemLp (deriv f) 2 volume) :
    |nlsVirialMomentum ψ f| ≤ 2 * M₁ * ‖hf.toLp f‖ * ‖hdf.toLp (deriv f)‖ := by
  rw [nlsVirialMomentum_def, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
  by_cases hmeas : AEStronglyMeasurable (fun x ↦ ψ x * (starRingEnd ℂ (f x) * deriv f x).im) volume
  · have hdom : Integrable (fun x ↦ M₁ * (‖f x‖ * ‖deriv f x‖)) volume :=
      (MemLp.integrable_mul hf.norm hdf.norm).const_mul M₁
    have hint_le : ‖∫ x : ℝ, ψ x * (starRingEnd ℂ (f x) * deriv f x).im‖ ≤
        ∫ x : ℝ, M₁ * (‖f x‖ * ‖deriv f x‖) :=
      norm_integral_le_of_norm_le hdom (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hψ x) (abs_nlsMomentumDensity_le (f x) (deriv f x)) (abs_nonneg _) hM₁)
    rw [Real.norm_eq_abs, integral_const_mul] at hint_le
    calc 2 * |∫ x : ℝ, ψ x * (starRingEnd ℂ (f x) * deriv f x).im|
        ≤ 2 * (M₁ * ∫ x : ℝ, ‖f x‖ * ‖deriv f x‖) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ ≤ 2 * (M₁ * (‖hf.toLp f‖ * ‖hdf.toLp (deriv f)‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (integral_norm_mul_le_toLp hf hdf) hM₁) (by positivity)
      _ = 2 * M₁ * ‖hf.toLp f‖ * ‖hdf.toLp (deriv f)‖ := by ring
  · rw [integral_undef fun hi ↦ hmeas hi.aestronglyMeasurable, abs_zero, mul_zero]; positivity

/-- **$L^2$ Cauchy–Schwarz bound on localized virial momentum** in integral square-root form:
$|\mathcal{I}_\psi(f)| \le 2 M_1 \sqrt{\int |f|^2}\,\sqrt{\int |f'|^2}$. -/
theorem abs_nlsVirialMomentum_le_sqrt {ψ : ℝ → ℝ} {f : ℝ → ℂ} {M₁ : ℝ}
    (hM₁ : 0 ≤ M₁) (hψ : ∀ x, |ψ x| ≤ M₁)
    (hf : MemLp f 2 volume) (hdf : MemLp (deriv f) 2 volume) :
    |nlsVirialMomentum ψ f| ≤
      2 * M₁ * Real.sqrt (∫ x : ℝ, ‖f x‖ ^ 2) * Real.sqrt (∫ x : ℝ, ‖deriv f x‖ ^ 2) := by
  rw [← norm_toLp_two_sq hf, ← norm_toLp_two_sq hdf,
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact abs_nlsVirialMomentum_le_toLp hM₁ hψ hf hdf

/-- **Integrated localized Morawetz identity** on $[t_1, t_2]$, expressing the space-time dispersion
integral via boundary virial momenta and the bilaplacian mass error. -/
theorem morawetz_dispersion_integral_eq {μ : ℝ} {G g φ : ℝ → ℝ} {u : ℝ → ℝ → ℂ}
    (hφ : ContDiff ℝ 4 φ) (hsupp : HasCompactSupport φ)
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (hsol : IsNLSSolution μ g u)
    (hG : ∀ s : ℝ, HasDerivAt G (g s) s) (hg : ContDiff ℝ 1 g) (t₁ t₂ : ℝ) :
    (∫ t in t₁..t₂,
        (4 * (∫ x : ℝ, iteratedDeriv 2 φ x * ‖deriv (u t) x‖ ^ 2) -
          2 * μ * ∫ x : ℝ, iteratedDeriv 2 φ x * nlsStressDefect G g (‖u t x‖ ^ 2))) =
      (nlsVirialMomentum (deriv φ) (u t₂) - nlsVirialMomentum (deriv φ) (u t₁)) +
        ∫ t in t₁..t₂, ∫ x : ℝ, iteratedDeriv 4 φ x * ‖u t x‖ ^ 2 := by
  have hφ2_c := hφ.continuous_iteratedDeriv 2 (by norm_num)
  have hφ4_c := hφ.continuous_iteratedDeriv 4 (by norm_num)
  have hsupp2 := hasCompactSupport_iteratedDeriv 2 hsupp
  have hux_c : Continuous (Function.uncurry fun t x ↦ ‖deriv (u t) x‖ ^ 2) :=
    (contDiff_norm_sq_comp (contDiff_deriv_uncurry_complex (n := 2)
      (by exact_mod_cast hu))).continuous
  have hu_sq_c : Continuous (Function.uncurry fun t x ↦ ‖u t x‖ ^ 2) :=
    (contDiff_norm_sq_comp hu).continuous
  have hG_c : Continuous G := (contDiff_one_iff_deriv.mpr
    ⟨fun s ↦ (hG s).differentiableAt, (funext fun s ↦ (hG s).deriv) ▸ hg.continuous⟩).continuous
  have hst_c : Continuous (Function.uncurry fun t x ↦ nlsStressDefect G g (‖u t x‖ ^ 2)) := by
    change Continuous (fun p : ℝ × ℝ ↦ nlsStressDefect G g (‖u p.1 p.2‖ ^ 2))
    simp only [nlsStressDefect_def]
    exact (hu_sq_c.mul (hg.continuous.comp hu_sq_c)).sub (hG_c.comp hu_sq_c)
  have hint_disp :=
    ((intervalIntegrable_integral_mul_of_compactSupport hφ2_c hsupp2 hux_c t₁ t₂).const_mul 4).sub
      ((intervalIntegrable_integral_mul_of_compactSupport hφ2_c hsupp2 hst_c t₁ t₂).const_mul
        (2 * μ))
  have hint_err := intervalIntegrable_integral_mul_of_compactSupport hφ4_c
    (hasCompactSupport_iteratedDeriv 4 hsupp) hu_sq_c t₁ t₂
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_nlsVirialMomentum hφ hsupp hu hsol hG hg t)
    ((hint_disp.sub hint_err).congr fun t _ ↦ by ring)
  have hsub_int := intervalIntegral.integral_sub hint_disp hint_err
  have hcongr : (∫ t in t₁..t₂, (4 * (∫ x : ℝ, iteratedDeriv 2 φ x * ‖deriv (u t) x‖ ^ 2) -
        (∫ x : ℝ, iteratedDeriv 4 φ x * ‖u t x‖ ^ 2) -
        2 * μ * ∫ x : ℝ, iteratedDeriv 2 φ x * nlsStressDefect G g (‖u t x‖ ^ 2))) = _ :=
    (intervalIntegral.integral_congr fun t _ ↦ by ring).trans hsub_int
  linarith

/-- **Time-averaged Morawetz space-time dispersion inequality** on $[t_1, t_2]$ ($t_1 \le t_2$). -/
theorem morawetz_dispersion_integral_le {μ : ℝ} {G g φ : ℝ → ℝ} {u : ℝ → ℝ → ℂ}
    (hφ : ContDiff ℝ 4 φ) (hsupp : HasCompactSupport φ)
    (hu : ContDiff ℝ 3 (Function.uncurry u)) (hsol : IsNLSSolution μ g u)
    (hG : ∀ s : ℝ, HasDerivAt G (g s) s) (hg : ContDiff ℝ 1 g)
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (∫ t in t₁..t₂,
        (4 * (∫ x : ℝ, iteratedDeriv 2 φ x * ‖deriv (u t) x‖ ^ 2) -
          2 * μ * ∫ x : ℝ, iteratedDeriv 2 φ x * nlsStressDefect G g (‖u t x‖ ^ 2))) ≤
      |nlsVirialMomentum (deriv φ) (u t₂) - nlsVirialMomentum (deriv φ) (u t₁)| +
        ∫ t in t₁..t₂, ∫ x : ℝ, |iteratedDeriv 4 φ x| * ‖u t x‖ ^ 2 := by
  rw [morawetz_dispersion_integral_eq hφ hsupp hu hsol hG hg t₁ t₂]
  have hφ4_c := hφ.continuous_iteratedDeriv 4 (by norm_num)
  have hsupp4 := hasCompactSupport_iteratedDeriv 4 hsupp
  have hu_sq_c : Continuous (Function.uncurry fun t x ↦ ‖u t x‖ ^ 2) :=
    (contDiff_norm_sq_comp hu).continuous
  refine add_le_add (le_abs_self _) (intervalIntegral.integral_mono_on ht
    (intervalIntegrable_integral_mul_of_compactSupport hφ4_c hsupp4 hu_sq_c t₁ t₂)
    (intervalIntegrable_integral_mul_of_compactSupport hφ4_c.abs hsupp4.norm hu_sq_c t₁ t₂)
    fun t _ ↦ ?_)
  have hut_c : Continuous (fun x ↦ ‖u t x‖ ^ 2) :=
    hu_sq_c.comp (continuous_const.prodMk continuous_id)
  exact integral_mono ((hφ4_c.mul hut_c).integrable_of_hasCompactSupport hsupp4.mul_right)
    ((hφ4_c.abs.mul hut_c).integrable_of_hasCompactSupport hsupp4.norm.mul_right)
    fun x ↦ mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)

/-! ### Algebraic virial–energy Pohozaev relation and Glassey concavity obstruction -/

/-- Zakharov–Glassey quadratic virial acceleration
$\mathcal{K}_{\mu, p}(f) = 8 \int |f'|^2 - \frac{4 \mu p}{p + 1} \int |f|^{2 p + 2}$
for the pure power nonlinearity $G_p(s) = \frac{1}{p + 1} s^{p + 1}$. -/
def nlsPowerVirialAccel (μ p : ℝ) (f : ℝ → ℂ) : ℝ :=
  8 * (∫ x : ℝ, ‖deriv f x‖ ^ 2) - (4 * μ * p / (p + 1)) * ∫ x : ℝ, ‖f x‖ ^ (2 * p + 2)

/-- Definitional unfolding of `PaperLib.PDE.nlsPowerVirialAccel`. -/
lemma nlsPowerVirialAccel_def (μ p : ℝ) (f : ℝ → ℂ) :
    nlsPowerVirialAccel μ p f =
      8 * (∫ x : ℝ, ‖deriv f x‖ ^ 2) - (4 * μ * p / (p + 1)) * ∫ x : ℝ, ‖f x‖ ^ (2 * p + 2) := by
  rfl

/-- Vanishing of `PaperLib.PDE.nlsPowerVirialAccel` on the zero profile whenever `2 * p + 2 ≠ 0`. -/
lemma nlsPowerVirialAccel_zero (μ : ℝ) {p : ℝ} (hp : 2 * p + 2 ≠ 0) :
    nlsPowerVirialAccel μ p 0 = 0 := by simp [nlsPowerVirialAccel_def, Real.zero_rpow hp]

private lemma nlsEnergy_rpow_eq {μ p : ℝ} (hp1 : p + 1 ≠ 0) {f : ℝ → ℂ} :
    nlsEnergy μ (fun s ↦ s ^ (p + 1) / (p + 1)) f =
      (1 / 2) * (∫ x : ℝ, ‖deriv f x‖ ^ 2) -
        (μ / (2 * (p + 1))) * ∫ x : ℝ, ‖f x‖ ^ (2 * p + 2) := by
  have hpow : ∀ z : ℂ, (‖z‖ ^ 2) ^ (p + 1) = ‖z‖ ^ (2 * p + 2) := fun z ↦ by
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z)]; congr 1; ring
  rw [nlsEnergy_def]
  have heq : (∫ x : ℝ, (‖f x‖ ^ 2) ^ (p + 1) / (p + 1)) =
      (p + 1)⁻¹ * ∫ x : ℝ, ‖f x‖ ^ (2 * p + 2) := by
    simp_rw [hpow, div_eq_inv_mul]; exact integral_const_mul _ _
  rw [heq]; field_simp [hp1]

/-- Single-integral representation of the Zakharov–Glassey quadratic virial acceleration when
both the kinetic density `‖f'‖^2` and potential density `‖f‖^(2p+2)` are integrable on `ℝ`. -/
theorem nlsPowerVirialAccel_eq_integral (μ p : ℝ) {f : ℝ → ℂ}
    (hkin : Integrable (fun x : ℝ ↦ ‖deriv f x‖ ^ 2))
    (hpot : Integrable (fun x : ℝ ↦ ‖f x‖ ^ (2 * p + 2))) :
    nlsPowerVirialAccel μ p f =
      ∫ x : ℝ, (8 * ‖deriv f x‖ ^ 2 - (4 * μ * p / (p + 1)) * ‖f x‖ ^ (2 * p + 2)) := by
  rw [nlsPowerVirialAccel_def, integral_sub (hkin.const_mul 8) (hpot.const_mul _),
    integral_const_mul, integral_const_mul]

/-- **First algebraic virial–energy Pohozaev relation** for $p > 0$:
$\mathcal{K}_{\mu, p}(f) = 8 p\,\mathcal{E}_{\mu, G_p}(f) - 4(p - 2) \int |f'|^2$. -/
theorem nlsPowerVirialAccel_eq_energy_sub_kinetic (μ : ℝ) {p : ℝ} (hp : 0 < p) (f : ℝ → ℂ) :
    nlsPowerVirialAccel μ p f = 8 * p * nlsEnergy μ (fun s ↦ s ^ (p + 1) / (p + 1)) f -
        4 * (p - 2) * ∫ x : ℝ, ‖deriv f x‖ ^ 2 := by
  have hp1 : p + 1 ≠ 0 := by linarith
  rw [nlsPowerVirialAccel_def, nlsEnergy_rpow_eq hp1]; field_simp [hp1]; ring

/-- **Second algebraic virial–energy Pohozaev relation** for $p > 0$:
$\mathcal{K}_{\mu, p}(f) = 16\mathcal{E}_{\mu, G_p}(f) + (4\mu(2 - p)/(p + 1))\int |f|^{2p+2}$. -/
theorem nlsPowerVirialAccel_eq_sixteen_energy_add_potential (μ : ℝ) {p : ℝ} (hp : 0 < p)
    (f : ℝ → ℂ) :
    nlsPowerVirialAccel μ p f = 16 * nlsEnergy μ (fun s ↦ s ^ (p + 1) / (p + 1)) f +
        (4 * μ * (2 - p) / (p + 1)) * ∫ x : ℝ, ‖f x‖ ^ (2 * p + 2) := by
  have hp1 : p + 1 ≠ 0 := by linarith
  rw [nlsPowerVirialAccel_def, nlsEnergy_rpow_eq hp1]; field_simp [hp1]; ring

/-- **Mass-critical and mass-supercritical virial upper bound** ($p \ge 2$). -/
theorem nlsPowerVirialAccel_le_eight_mul_energy (μ : ℝ) {p : ℝ} (hp : 2 ≤ p) (f : ℝ → ℂ) :
    nlsPowerVirialAccel μ p f ≤ 8 * p * nlsEnergy μ (fun s ↦ s ^ (p + 1) / (p + 1)) f := by
  rw [nlsPowerVirialAccel_eq_energy_sub_kinetic μ (by linarith) f]
  have hkin_nonneg : 0 ≤ ∫ x : ℝ, ‖deriv f x‖ ^ 2 := integral_nonneg fun x ↦ sq_nonneg _
  linarith [mul_nonneg (by linarith : 0 ≤ 4 * (p - 2)) hkin_nonneg]

/-- **Strict virial concavity at negative energy** ($p \ge 2$, $\mathcal{E}_{\mu, G_p}(f) < 0$). -/
theorem nlsPowerVirialAccel_neg_of_energy_neg (μ : ℝ) {p : ℝ} (hp : 2 ≤ p) {f : ℝ → ℂ}
    (henergy : nlsEnergy μ (fun s ↦ s ^ (p + 1) / (p + 1)) f < 0) :
    nlsPowerVirialAccel μ p f < 0 :=
  (nlsPowerVirialAccel_le_eight_mul_energy μ hp f).trans_lt
    (mul_neg_of_pos_of_neg (by linarith) henergy)

/-- **Glassey quadratic concavity barrier** on $[t_0, t_0 + T]$ under $V''(t) \le -\alpha$. -/
theorem glassey_concavity_barrier {t₀ T α : ℝ} {V V' V'' : ℝ → ℝ} (hT : 0 < T)
    (hV : ∀ t ∈ Icc t₀ (t₀ + T), HasDerivAt V (V' t) t)
    (hV' : ∀ t ∈ Icc t₀ (t₀ + T), HasDerivAt V' (V'' t) t)
    (hconc : ∀ t ∈ Icc t₀ (t₀ + T), V'' t ≤ -α) :
    (∀ t ∈ Icc t₀ (t₀ + T), V' t ≤ V' t₀ - α * (t - t₀)) ∧
      ∀ t ∈ Icc t₀ (t₀ + T), V t ≤ V t₀ + V' t₀ * (t - t₀) - (α / 2) * (t - t₀) ^ 2 := by
  have hg1_deriv : ∀ t ∈ Icc t₀ (t₀ + T),
      HasDerivAt (fun s ↦ V' s - V' t₀ + α * (s - t₀)) (V'' t + α) t := fun t ht ↦ by
    have hsub : HasDerivAt (fun s ↦ s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    exact (((hV' t ht).sub_const (V' t₀)).add (hsub.const_mul α)).congr_deriv (by ring)
  have hg1_anti : AntitoneOn (fun s ↦ V' s - V' t₀ + α * (s - t₀)) (Icc t₀ (t₀ + T)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ (t₀ + T))
      (fun t ht ↦ (hg1_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg1_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ by linarith [hconc t (interior_subset ht)])
  have hbound1 : ∀ t ∈ Icc t₀ (t₀ + T), V' t ≤ V' t₀ - α * (t - t₀) := fun t ht ↦ by
    have hle : V' t - V' t₀ + α * (t - t₀) ≤ V' t₀ - V' t₀ + α * (t₀ - t₀) :=
      hg1_anti ⟨le_rfl, by linarith⟩ ht ht.1
    linarith
  refine ⟨hbound1, fun t ht ↦ ?_⟩
  have hg2_deriv : ∀ s ∈ Icc t₀ (t₀ + T),
      HasDerivAt (fun r ↦ V r - V t₀ - V' t₀ * (r - t₀) + (α / 2) * (r - t₀) ^ 2)
        (V' s - V' t₀ + α * (s - t₀)) s := fun s hs ↦ by
    have hsub : HasDerivAt (fun r ↦ r - t₀) 1 s := (hasDerivAt_id s).sub_const t₀
    exact ((((hV s hs).sub_const (V t₀)).sub (hsub.const_mul (V' t₀))).add
      ((hsub.pow 2).const_mul (α / 2))).congr_deriv (by ring)
  have hg2_anti : AntitoneOn (fun r ↦ V r - V t₀ - V' t₀ * (r - t₀) + (α / 2) * (r - t₀) ^ 2)
      (Icc t₀ (t₀ + T)) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ (t₀ + T))
      (fun s hs ↦ (hg2_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg2_deriv s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs ↦ by linarith [hbound1 s (interior_subset hs)])
  have hle : V t - V t₀ - V' t₀ * (t - t₀) + (α / 2) * (t - t₀) ^ 2 ≤
      V t₀ - V t₀ - V' t₀ * (t₀ - t₀) + (α / 2) * (t₀ - t₀) ^ 2 :=
    hg2_anti ⟨le_rfl, by linarith⟩ ht ht.1
  linarith

/-- **Glassey explicit finite-time lifespan upper bound** on $[t_0, t_0 + T]$. -/
theorem glassey_lifespan_le {t₀ T α : ℝ} {V V' V'' : ℝ → ℝ} (hT : 0 < T) (hα : 0 < α)
    (hV : ∀ t ∈ Icc t₀ (t₀ + T), HasDerivAt V (V' t) t)
    (hV' : ∀ t ∈ Icc t₀ (t₀ + T), HasDerivAt V' (V'' t) t)
    (hconc : ∀ t ∈ Icc t₀ (t₀ + T), V'' t ≤ -α)
    (hnonneg : ∀ t ∈ Icc t₀ (t₀ + T), 0 ≤ V t) :
    T ≤ (V' t₀ + Real.sqrt (V' t₀ ^ 2 + 2 * α * V t₀)) / α := by
  have hbar := (glassey_concavity_barrier hT hV hV' hconc).2 (t₀ + T) ⟨by linarith, le_rfl⟩
  have hVT : 0 ≤ V (t₀ + T) := hnonneg (t₀ + T) ⟨by linarith, le_rfl⟩
  have hV0 : 0 ≤ V t₀ := hnonneg t₀ ⟨le_rfl, by linarith⟩
  rw [show t₀ + T - t₀ = T by ring] at hbar
  have hsq : (α * T - V' t₀) ^ 2 ≤ V' t₀ ^ 2 + 2 * α * V t₀ := by nlinarith
  have habs : α * T - V' t₀ ≤ Real.sqrt (V' t₀ ^ 2 + 2 * α * V t₀) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  rw [le_div_iff₀ hα]; linarith

/-- **Glassey global nonnegativity obstruction on $[t_0, \infty)$** when $\alpha > 0$. -/
theorem not_glassey_concavity_on_Ici {t₀ α : ℝ} (hα : 0 < α) (V V' V'' : ℝ → ℝ)
    (hV : ∀ t ∈ Ici t₀, HasDerivAt V (V' t) t)
    (hV' : ∀ t ∈ Ici t₀, HasDerivAt V' (V'' t) t)
    (hconc : ∀ t ∈ Ici t₀, V'' t ≤ -α) : ¬ ∀ t ∈ Ici t₀, 0 ≤ V t := by
  intro hnonneg
  let T : ℝ := (|V' t₀| + Real.sqrt (V' t₀ ^ 2 + 2 * α * V t₀)) / α + 1
  have hT : 0 < T := add_pos_of_nonneg_of_pos (div_nonneg (by positivity) hα.le) zero_lt_one
  have hbound := glassey_lifespan_le hT hα
    (fun t ht ↦ hV t ht.1) (fun t ht ↦ hV' t ht.1)
    (fun t ht ↦ hconc t ht.1) (fun t ht ↦ hnonneg t ht.1)
  have hle_abs : (V' t₀ + Real.sqrt (V' t₀ ^ 2 + 2 * α * V t₀)) / α ≤
      (|V' t₀| + Real.sqrt (V' t₀ ^ 2 + 2 * α * V t₀)) / α :=
    div_le_div_of_nonneg_right (add_le_add_left (le_abs_self (V' t₀)) _) hα.le
  dsimp only [T] at hbound; linarith

/-! ### Free Gaussian dispersion witness, concave blow-up witness, and plane-wave solutions -/

/-- Free Gaussian second-moment dispersion curve $V_{\mathrm{free}}(t) = 1 + 4 t^2$. -/
def nlsFreeGaussianMoment (t : ℝ) : ℝ := 1 + 4 * t ^ 2

/-- Definitional unfolding of `PaperLib.PDE.nlsFreeGaussianMoment`. -/
lemma nlsFreeGaussianMoment_def : nlsFreeGaussianMoment = fun t ↦ 1 + 4 * t ^ 2 := by rfl

/-- Pointwise evaluation of `PaperLib.PDE.nlsFreeGaussianMoment`. -/
@[grind =] lemma nlsFreeGaussianMoment_apply (t : ℝ) :
    nlsFreeGaussianMoment t = 1 + 4 * t ^ 2 := by rfl

/-- The free Gaussian second-moment curve is strictly positive everywhere. -/
theorem nlsFreeGaussianMoment_pos (t : ℝ) : 0 < nlsFreeGaussianMoment t := by
  rw [nlsFreeGaussianMoment_apply]; positivity

/-- First derivative $V_{\mathrm{free}}'(t) = 8 t$. -/
theorem hasDerivAt_nlsFreeGaussianMoment (t : ℝ) :
    HasDerivAt nlsFreeGaussianMoment (8 * t) t := by
  rw [nlsFreeGaussianMoment_def]; have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  exact ((hasDerivAt_const t (1 : ℝ)).add ((hid.pow 2).const_mul 4)).congr_deriv (by ring)

private lemma iteratedDeriv_two_of_deriv_linear {f : ℝ → ℝ} (c : ℝ)
    (hf : ∀ s, HasDerivAt f (c * s) s) (t : ℝ) : iteratedDeriv 2 f t = c := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, show deriv f = fun s ↦ c * s from
    funext fun s ↦ (hf s).deriv]
  exact (((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c)).deriv

/-- Second derivative $V_{\mathrm{free}}''(t) = 8 > 0$ for all $t \in \mathbb{R}$. -/
theorem iteratedDeriv_two_nlsFreeGaussianMoment (t : ℝ) :
    iteratedDeriv 2 nlsFreeGaussianMoment t = 8 ∧ 0 < iteratedDeriv 2 nlsFreeGaussianMoment t :=
  let hd := iteratedDeriv_two_of_deriv_linear 8 hasDerivAt_nlsFreeGaussianMoment t
  ⟨hd, hd ▸ by positivity⟩

/-- Concave quadratic virial witness $V_{\mathrm{conc}}(t) = 1 - t^2$. -/
def nlsConcaveBlowupMoment (t : ℝ) : ℝ := 1 - t ^ 2

/-- Definitional unfolding of `PaperLib.PDE.nlsConcaveBlowupMoment`. -/
lemma nlsConcaveBlowupMoment_def : nlsConcaveBlowupMoment = fun t ↦ 1 - t ^ 2 := by rfl

/-- Pointwise evaluation of `PaperLib.PDE.nlsConcaveBlowupMoment`. -/
@[grind =] lemma nlsConcaveBlowupMoment_apply (t : ℝ) :
    nlsConcaveBlowupMoment t = 1 - t ^ 2 := by rfl

/-- First derivative $V_{\mathrm{conc}}'(t) = -2 t$. -/
theorem hasDerivAt_nlsConcaveBlowupMoment (t : ℝ) :
    HasDerivAt nlsConcaveBlowupMoment (-2 * t) t := by
  rw [nlsConcaveBlowupMoment_def]; have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  exact ((hasDerivAt_const t (1 : ℝ)).sub (hid.pow 2)).congr_deriv (by ring)

/-- Second derivative $V_{\mathrm{conc}}''(t) = -2 < 0$ everywhere on $\mathbb{R}$. -/
theorem iteratedDeriv_two_nlsConcaveBlowupMoment (t : ℝ) :
    iteratedDeriv 2 nlsConcaveBlowupMoment t = -2 ∧
      iteratedDeriv 2 nlsConcaveBlowupMoment t < 0 :=
  let hd := iteratedDeriv_two_of_deriv_linear (-2) hasDerivAt_nlsConcaveBlowupMoment t
  ⟨hd, hd ▸ by norm_num⟩

/-- Sign change of `nlsConcaveBlowupMoment` between $t = 0$ and $t = 2$. -/
theorem nlsConcaveBlowupMoment_two_neg :
    nlsConcaveBlowupMoment 0 = 1 ∧
      nlsConcaveBlowupMoment 2 = -3 ∧ nlsConcaveBlowupMoment 2 < 0 := by
  simp only [nlsConcaveBlowupMoment_apply]; norm_num

/-- Plane-wave NLS profile $u(t, x) = \exp(i (k x + (\mu c - k^2) t))$. -/
def nlsPlaneWave (μ c k t x : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((k * x + (μ * c - k ^ 2) * t : ℝ) : ℂ))

/-- Definitional unfolding of `PaperLib.PDE.nlsPlaneWave`. -/
lemma nlsPlaneWave_def (μ c k : ℝ) : nlsPlaneWave μ c k =
    fun t x ↦ Complex.exp (Complex.I * ((k * x + (μ * c - k ^ 2) * t : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `PaperLib.PDE.nlsPlaneWave`. -/
@[grind =] lemma nlsPlaneWave_apply (μ c k t x : ℝ) : nlsPlaneWave μ c k t x =
    Complex.exp (Complex.I * ((k * x + (μ * c - k ^ 2) * t : ℝ) : ℂ)) := by rfl

/-- The plane wave `nlsPlaneWave μ c k` has unit modulus everywhere. -/
@[grind =] lemma norm_nlsPlaneWave (μ c k t x : ℝ) : ‖nlsPlaneWave μ c k t x‖ = 1 := by
  rw [nlsPlaneWave_apply, mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _

/-- `nlsPlaneWave μ c k` is jointly $C^\infty$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem contDiff_nlsPlaneWave (μ c k : ℝ) :
    ContDiff ℝ ⊤ (Function.uncurry (nlsPlaneWave μ c k)) := by
  have hlin : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ k * p.2 + (μ * c - k ^ 2) * p.1) :=
    (contDiff_const.mul contDiff_snd).add (contDiff_const.mul contDiff_fst)
  exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hlin))

private lemma hasDerivAt_cexp_I_affine (a b z : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (Complex.I * ((a * r + b : ℝ) : ℂ)))
      (Complex.I * (a : ℂ) * Complex.exp (Complex.I * ((a * z + b : ℝ) : ℂ))) z :=
  ((Complex.hasDerivAt_exp _).comp z
    (((hasDerivAt_const_mul a).add_const b).ofReal_comp.const_mul Complex.I)).congr_deriv (by ring)

/-- For every nonlinearity $g : \mathbb{R} \to \mathbb{R}$, wave number $k \in \mathbb{R}$, and
coupling $\mu \in \mathbb{R}$, `nlsPlaneWave μ (g 1) k` solves `IsNLSSolution μ g`. -/
theorem isNLSSolution_nlsPlaneWave (μ : ℝ) (g : ℝ → ℝ) (k : ℝ) :
    IsNLSSolution μ g (nlsPlaneWave μ (g 1) k) := by
  let c := g 1
  have hsmooth : ∀ t : ℝ, ContDiff ℝ 2 (nlsPlaneWave μ c k t) := fun t ↦
    ((contDiff_nlsPlaneWave μ c k).of_le le_top).comp ((contDiff_const (c := t)).prodMk contDiff_id)
  have hdt : ∀ t x : ℝ, HasDerivAt (fun s ↦ nlsPlaneWave μ c k s x)
      (Complex.I * ((μ * c - k ^ 2 : ℝ) : ℂ) * nlsPlaneWave μ c k t x) t := fun t x ↦ by
    simpa only [nlsPlaneWave_apply, add_comm (k * x)] using
      hasDerivAt_cexp_I_affine (μ * c - k ^ 2) (k * x) t
  have hdx1 : ∀ t x : ℝ, HasDerivAt (nlsPlaneWave μ c k t)
      (Complex.I * (k : ℂ) * nlsPlaneWave μ c k t x) x := fun t x ↦
    hasDerivAt_cexp_I_affine k ((μ * c - k ^ 2) * t) x
  have hdx2 : ∀ t x : ℝ, iteratedDeriv 2 (nlsPlaneWave μ c k t) x =
      -((k : ℂ) ^ 2) * nlsPlaneWave μ c k t x := fun t x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (nlsPlaneWave μ c k t) = fun y ↦ Complex.I * (k : ℂ) * nlsPlaneWave μ c k t y from
        funext fun y ↦ (hdx1 t y).deriv]
    refine (((hdx1 t x).const_mul (Complex.I * (k : ℂ))).congr_deriv ?_).deriv
    linear_combination (k : ℂ) ^ 2 * nlsPlaneWave μ c k t x * Complex.I_mul_I
  refine isNLSSolution_iff.mpr ⟨fun t x ↦ (hdt t x).differentiableAt, hsmooth, fun t x ↦ ?_⟩
  rw [(hdt t x).deriv, hdx2 t x, norm_nlsPlaneWave, one_pow]
  dsimp only [c]; push_cast
  linear_combination (μ * g 1 - k ^ 2) * nlsPlaneWave μ (g 1) k t x * Complex.I_mul_I

/-- For `k ≠ 0`, `nlsPlaneWave μ (g 1) k` is a spatially non-constant global classical NLS
solution. -/
theorem nlsPlaneWave_nonconstant (μ : ℝ) (g : ℝ → ℝ) {k : ℝ} (hk : k ≠ 0) :
    IsNLSSolution μ g (nlsPlaneWave μ (g 1) k) ∧
      ∀ t : ℝ, ∃ x₁ x₂ : ℝ, nlsPlaneWave μ (g 1) k t x₁ ≠ nlsPlaneWave μ (g 1) k t x₂ := by
  refine ⟨isNLSSolution_nlsPlaneWave μ g k, fun t ↦ ?_⟩
  let x₁ : ℝ := -((μ * g 1 - k ^ 2) * t) / k
  let x₂ : ℝ := (Real.pi - (μ * g 1 - k ^ 2) * t) / k
  refine ⟨x₁, x₂, ?_⟩
  have hx1 : k * x₁ + (μ * g 1 - k ^ 2) * t = 0 := by dsimp only [x₁]; field_simp [hk]; ring
  have hx2 : k * x₂ + (μ * g 1 - k ^ 2) * t = Real.pi := by dsimp only [x₂]; field_simp [hk]; ring
  rw [nlsPlaneWave_apply, nlsPlaneWave_apply, hx1, hx2, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_comm Complex.I, Complex.exp_pi_mul_I]
  norm_num

/-- **Non-vacuity witness for `IsNLSSolution`**: smooth, unit-modulus, non-constant solution. -/
theorem exists_nonconstant_isNLSSolution (μ : ℝ) (g : ℝ → ℝ) :
    ∃ u : ℝ → ℝ → ℂ, ContDiff ℝ ⊤ (Function.uncurry u) ∧ IsNLSSolution μ g u ∧
      (∀ t x : ℝ, ‖u t x‖ = 1) ∧ ∀ t : ℝ, ∃ x₁ x₂ : ℝ, u t x₁ ≠ u t x₂ :=
  ⟨nlsPlaneWave μ (g 1) 1, contDiff_nlsPlaneWave μ (g 1) 1,
    (nlsPlaneWave_nonconstant μ g one_ne_zero).1, norm_nlsPlaneWave μ (g 1) 1,
    (nlsPlaneWave_nonconstant μ g one_ne_zero).2⟩

/-- **Negative witness for `IsNLSSolution`**: `(t, x) ↦ (t : ℂ)` never solves NLS. -/
theorem not_isNLSSolution_fst (μ : ℝ) (g : ℝ → ℝ) :
    ¬ IsNLSSolution μ g (fun t _ ↦ (t : ℂ)) := by
  intro hsol
  have hpde := (isNLSSolution_iff.mp hsol).2.2 0 0
  have hdt : deriv (fun s : ℝ ↦ (s : ℂ)) 0 = 1 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp.deriv
  have hdx2 : iteratedDeriv 2 (fun _ : ℝ ↦ ((0 : ℝ) : ℂ)) 0 = 0 := by
    rw [iteratedDeriv_succ']; simp
  rw [hdt, hdx2] at hpde
  simp only [Complex.ofReal_zero, mul_zero, add_zero, mul_one] at hpde
  exact Complex.I_ne_zero hpde

/-- **Non-tautology witness for `IsNLSSolution`**: smooth field violating `IsNLSSolution μ g`. -/
theorem exists_contDiff_not_isNLSSolution (μ : ℝ) (g : ℝ → ℝ) :
    ∃ u : ℝ → ℝ → ℂ, ContDiff ℝ ⊤ (Function.uncurry u) ∧ ¬ IsNLSSolution μ g u :=
  ⟨fun t _ ↦ (t : ℂ), Complex.ofRealCLM.contDiff.comp contDiff_fst, not_isNLSSolution_fst μ g⟩

end PaperLib.PDE

end
