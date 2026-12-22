/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.RieszTensorReflection
public import PaperLib.Analysis.PDE.HarmonicLiouvilleLp
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.PDE.Ellipticity.Basic
public import TauCeti.Analysis.Sobolev.W1p.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Fourier.RieszTransform.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Analysis.Sobolev.W1p.Zero

/-!
# Meyers Regularity via the Riesz Reflection Operator

This module formalizes the Iwaniec--Sbordone operator-theoretic approach to whole-space Meyers
$L^p$ gradient regularity for linear divergence-form elliptic equations
$\mathrm{div}(M \nabla u) = \mathrm{div}\, F$ on $\mathbb{R}^d$ ($d \ge 2$) with measurable
symmetric uniformly $K$-elliptic coefficient fields
$M \colon \mathbb{R}^d \to \mathbb{R}^{d \times d}$ ($K > 1$).

Main public definitions and results in `namespace EllipticPDE`:

* `EllipticPDE.IsSymmetricUniformlyElliptic`: measurable symmetric $K$-elliptic coefficient field,
  together with `EllipticPDE.IsSymmetricUniformlyElliptic.uniformlyEllipticOn`.
* `EllipticPDE.w1pGradientLp`: whole-space $W^{1,p}(\mathbb{R}^d)$ weak gradient viewed in
  $L^p(\mathbb{R}^d, \mathbb{R}^d)$ with respect to Lebesgue measure `volume`.
* `EllipticPDE.IsWeakDivSolution`: weak formulation
  $\int_{\mathbb{R}^d} \nabla \varphi(x) \cdot M(x) \nabla u(x) \, \mathrm{d}x =
  \int_{\mathbb{R}^d} \langle F(x), \nabla \varphi(x) \rangle \, \mathrm{d}x$ for all
  $\varphi \in \mathcal{D}(\mathbb{R}^d, \mathbb{R})$.
* `EllipticPDE.IsMeyersExponent` and `EllipticPDE.MeyersIntervalConjecture`: uniform $L^p$ a priori
  gradient estimates and $L^2 \to L^p$ higher integrability, together with the conjectural optimal
  Meyers integrability interval $(2K/(K+1), 2K/(K-1))$.
* `EllipticPDE.rieszReflectionLp_gradient_eq_neg` and
  `EllipticPDE.rieszReflectionLp_eq_self_of_weakDivZero`: the Riesz reflection
  $\mathbf{T} = \mathbf{I} + 2(\mathcal{R} \otimes \mathcal{R})$ satisfies
  $\mathbf{T}(\nabla u) = -\nabla u$ on $W^{1,p}(\mathbb{R}^d)$ and $\mathbf{T} B = B$ on weakly
  divergence-free vector fields $B \in L^p(\mathbb{R}^d, \mathbb{R}^d)$.
* `EllipticPDE.isMeyersExponent_of_opNorm_rieszReflectionLp_lt`: if
  $\|\mathbf{T}\|_{L^p \to L^p} < (K + 1)/(K - 1)$, then $p$ is a Meyers exponent for $(d, K)$.
* `EllipticPDE.exists_nontrivial_weakDivSolution`: non-vacuity witness with a genuinely anisotropic
  symmetric $K$-elliptic coefficient matrix and nontrivial $W^{1,p}$ solution.

All results in this module are proved under standard Lean axioms.

## References

* M. A. Perelmuter, *A short note on Meyers' theorem*, arXiv:2608.07030 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Topology TopologicalSpace FourierTransform
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace Distributions Matrix
open scoped Laplacian Gradient SchwartzMap FourierTransform LineDeriv

namespace EllipticPDE

/-! ### Uniformly elliptic symmetric matrix fields and whole-space weak solutions -/

/-- A measurable coefficient field $M \colon \mathbb{R}^d \to \mathbb{R}^{d \times d}$ is
**symmetric uniformly $K$-elliptic** if $M$ is measurable and $M(x)$ is symmetric $K$-elliptic for
every $x \in \mathbb{R}^d$. -/
def IsSymmetricUniformlyElliptic {d : ℕ} (K : ℝ)
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Measurable M ∧ ∀ x, IsSymmetricElliptic K (M x)

/-- Definitional characterization of `IsSymmetricUniformlyElliptic`. -/
theorem isSymmetricUniformlyElliptic_iff {d : ℕ} (K : ℝ)
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) :
    IsSymmetricUniformlyElliptic K M ↔ Measurable M ∧ ∀ x, IsSymmetricElliptic K (M x) := by
  rfl

private theorem norm_mulVec_le_of_isSymmetricElliptic {d : ℕ} {K : ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hK : 1 < K) (hM : IsSymmetricElliptic K M)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖(WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d))‖ ≤ K * ‖ξ‖ := by
  have hsub := hM.norm_mulVec_sub_le hK ξ
  have hKp : 0 < K + 1 := by linarith
  have hcomb : ‖(WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d))‖ - ‖ξ‖ ≤
      ((K - 1) / (K + 1)) *
        (‖(WithLp.toLp 2 (M *ᵥ ξ) : EuclideanSpace ℝ (Fin d))‖ + ‖ξ‖) :=
    (norm_sub_norm_le _ _).trans (hsub.trans (mul_le_mul_of_nonneg_left (norm_add_le _ _)
      (div_nonneg (by linarith) hKp.le)))
  rw [div_mul_eq_mul_div, le_div_iff₀ hKp] at hcomb
  nlinarith

/-- A symmetric uniformly $K$-elliptic coefficient field with $K > 1$ is uniformly elliptic on
$\mathbb{R}^d$ with constants $K^{-1}$ and $K$. -/
theorem IsSymmetricUniformlyElliptic.uniformlyEllipticOn {d : ℕ} {K : ℝ}
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hK : 1 < K) (hM : IsSymmetricUniformlyElliptic K M) :
    TauCeti.PDE.UniformlyEllipticOn (Set.univ : Set (EuclideanSpace ℝ (Fin d))) M K⁻¹ K := by
  have hKpos : 0 < K := by linarith
  refine TauCeti.PDE.UniformlyEllipticOn.of_bounds (inv_pos.2 hKpos)
    ((inv_le_one_of_one_le₀ hK.le).trans hK.le) ?_ ?_
  · intro x _ ξ
    rw [← TauCeti.PDE.matrixBilinearForm_self, TauCeti.PDE.matrixBilinearForm_apply]
    exact (((isSymmetricElliptic_iff K (M x)).1 (hM.2 x)).2.2 ξ).1
  · intro x _ η ξ
    have hdot : η ⬝ᵥ (M x *ᵥ ξ) =
        ⟪(WithLp.toLp 2 (M x *ᵥ ξ) : EuclideanSpace ℝ (Fin d)), η⟫_ℝ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp
    rw [hdot, ← Real.norm_eq_abs]
    calc
      ‖⟪(WithLp.toLp 2 (M x *ᵥ ξ) : EuclideanSpace ℝ (Fin d)), η⟫_ℝ‖
          ≤ ‖(WithLp.toLp 2 (M x *ᵥ ξ) : EuclideanSpace ℝ (Fin d))‖ * ‖η‖ :=
            norm_inner_le_norm _ _
      _ ≤ (K * ‖ξ‖) * ‖η‖ := by
            gcongr; exact norm_mulVec_le_of_isSymmetricElliptic hK (hM.2 x) ξ
      _ = K * ‖η‖ * ‖ξ‖ := by ring

/-- The weak gradient of a whole-space Sobolev function $u \in W^{1,p}(\mathbb{R}^d)$, viewed as
an element of $L^p(\mathbb{R}^d, \mathbb{R}^d)$ with respect to Lebesgue measure `volume`. -/
def w1pGradientLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p) :
    Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  (by
    simpa only [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (TauCeti.W1p.gradient u) :
    MemLp (TauCeti.W1p.gradient u :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume).toLp
    (TauCeti.W1p.gradient u)

/-- Almost-everywhere coincidence of `w1pGradientLp u` with `TauCeti.W1p.gradient u`. -/
theorem w1pGradientLp_ae_eq {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p) :
    (w1pGradientLp u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      TauCeti.W1p.gradient u :=
  MemLp.coeFn_toLp _

/-- Equality of $L^p$ norms between `w1pGradientLp u` and `TauCeti.W1p.gradient u`. -/
@[simp]
theorem norm_w1pGradientLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p) :
    ‖w1pGradientLp u‖ = ‖TauCeti.W1p.gradient u‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  congr 1
  simpa only [Opens.coe_top, Measure.restrict_univ] using eLpNorm_congr_ae (w1pGradientLp_ae_eq u)

private theorem w1pGradientLp_sub {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (u v : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p) :
    w1pGradientLp (u - v) = w1pGradientLp u - w1pGradientLp v := by
  apply Lp.ext
  have hsub : (TauCeti.W1p.gradient (u - v) :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      (TauCeti.W1p.gradient u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) -
        (TauCeti.W1p.gradient v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using TauCeti.W1p.gradient_sub_ae u v
  filter_upwards [w1pGradientLp_ae_eq (u - v), w1pGradientLp_ae_eq u, w1pGradientLp_ae_eq v,
    Lp.coeFn_sub (w1pGradientLp u) (w1pGradientLp v), hsub] with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₄, Pi.sub_apply, h₂, h₃, h₅, Pi.sub_apply]

private theorem continuous_w1pGradientLp {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] :
    Continuous (w1pGradientLp (d := d) (p := p)) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun u v ↦ ?_).continuous
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← w1pGradientLp_sub, norm_w1pGradientLp]
  exact TauCeti.W1p.norm_gradient_le (u - v)

/-- Weak formulation of the whole-space divergence-form equation
$\mathrm{div}(M \nabla u) = \mathrm{div}\, F$ on $\mathbb{R}^d$: for every test function
$\varphi \in \mathcal{D}(\mathbb{R}^d, \mathbb{R})$,
$\int_{\mathbb{R}^d} \nabla \varphi(x) \cdot (M(x) \nabla u(x)) \, \mathrm{d}x =
\int_{\mathbb{R}^d} \langle F(x), \nabla \varphi(x) \rangle \, \mathrm{d}x$. -/
def IsWeakDivSolution {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p) : Prop :=
  ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
    ∫ x : EuclideanSpace ℝ (Fin d),
        (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).ofLp ⬝ᵥ
          (M x *ᵥ (TauCeti.W1p.gradient u x).ofLp) =
      ∫ x : EuclideanSpace ℝ (Fin d), ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ

/-- Definitional expansion of `IsWeakDivSolution`. -/
theorem isWeakDivSolution_def {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p) :
    IsWeakDivSolution M F u ↔
      ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
        ∫ x : EuclideanSpace ℝ (Fin d),
            (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).ofLp ⬝ᵥ
              (M x *ᵥ (TauCeti.W1p.gradient u x).ofLp) =
          ∫ x : EuclideanSpace ℝ (Fin d), ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ := by
  rfl

/-- An exponent $p \ge 1$ is a **Meyers exponent** for dimension $d$ and ellipticity ratio $K$ if
$K \ge 1$ and there exists a uniform constant $C > 0$ yielding both the a priori $L^p$ gradient
estimate for $W^{1,p}$ weak solutions and $L^2 \to L^p$ higher integrability of gradients for
$W^{1,2}$ weak solutions across all measurable symmetric $K$-elliptic coefficient fields $M$. -/
def IsMeyersExponent (d : ℕ) (K : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  1 ≤ K ∧ ∃ C > 0,
    (∀ (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
       (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
       (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
         (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p),
       IsSymmetricUniformlyElliptic K M → IsWeakDivSolution M F u →
         ‖TauCeti.W1p.gradient u‖ ≤ C * ‖F‖) ∧
    (∀ (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
       (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
       (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
         (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2),
       IsSymmetricUniformlyElliptic K M →
       MemLp (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume →
       IsWeakDivSolution M F u →
         MemLp (TauCeti.W1p.gradient u :
           EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume ∧
         (eLpNorm (TauCeti.W1p.gradient u :
           EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume).toReal ≤
           C * (eLpNorm (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
             p volume).toReal)

/-- Definitional characterization of `IsMeyersExponent`. -/
theorem isMeyersExponent_iff (d : ℕ) (K : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsMeyersExponent d K p ↔
      1 ≤ K ∧ ∃ C > 0,
        (∀ (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
           (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
           (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
             (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p),
           IsSymmetricUniformlyElliptic K M → IsWeakDivSolution M F u →
             ‖TauCeti.W1p.gradient u‖ ≤ C * ‖F‖) ∧
        (∀ (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
           (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
           (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
             (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2),
           IsSymmetricUniformlyElliptic K M →
           MemLp (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume →
           IsWeakDivSolution M F u →
             MemLp (TauCeti.W1p.gradient u :
               EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume ∧
             (eLpNorm (TauCeti.W1p.gradient u :
               EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume).toReal ≤
               C * (eLpNorm (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
                 p volume).toReal) := by
  rfl

/-- The **Meyers interval conjecture**: for every dimension $d \ge 2$, ellipticity ratio $K > 1$,
and exponent $1 < p < \infty$, $p$ is a Meyers exponent for $(d, K)$ if and only if
$p \in \bigl(\frac{2K}{K + 1}, \frac{2K}{K - 1}\bigr)$. -/
def MeyersIntervalConjecture : Prop :=
  ∀ (d : ℕ) (_ : 2 ≤ d) (K : ℝ) (_ : 1 < K) (p : ℝ≥0∞) [Fact (1 ≤ p)] (_ : 1 < p) (_ : p ≠ ∞),
    IsMeyersExponent d K p ↔ p.toReal ∈ Set.Ioo (2 * K / (K + 1)) (2 * K / (K - 1))

/-- Definitional expansion of `MeyersIntervalConjecture`. -/
@[simp]
theorem MeyersIntervalConjecture_def :
    MeyersIntervalConjecture ↔
      ∀ (d : ℕ) (_ : 2 ≤ d) (K : ℝ) (_ : 1 < K) (p : ℝ≥0∞) [Fact (1 ≤ p)] (_ : 1 < p) (_ : p ≠ ∞),
        IsMeyersExponent d K p ↔ p.toReal ∈ Set.Ioo (2 * K / (K + 1)) (2 * K / (K - 1)) := by
  rfl

/-! ### Action of the Riesz reflection on gradients and divergence-free fields -/

private theorem neZero_of_two_le {d : ℕ} (hd : 2 ≤ d) : NeZero d := ⟨by omega⟩

private theorem nontrivial_euclideanSpace {d : ℕ} (hd : 2 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin d)) := by
  have : NeZero d := neZero_of_two_le hd; infer_instance

private theorem coeFn_compLpL {α E₁ E₂ 𝕜 : Type*} [MeasurableSpace α] {μ : Measure α}
    [RCLike 𝕜] [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
    [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : E₁ →L[𝕜] E₂) (f : Lp E₁ p μ) :
    (T.compLpL p μ f : α → E₂) =ᵐ[μ] fun x ↦ T (f x) :=
  T.coeFn_compLp f

private def testToSchwartzC {d : ℕ} (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (φ.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp φ.contDiff)

private theorem lineDeriv_testToSchwartzC {d : ℕ}
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (v x : EuclideanSpace ℝ (Fin d)) :
    ∂_{v} (testToSchwartzC φ) x = (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x v : ℂ) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfd : fderiv ℝ (testToSchwartzC φ : EuclideanSpace ℝ (Fin d) → ℂ) x =
      Complex.ofRealCLM.comp (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) :=
    (Complex.ofRealCLM.hasFDerivAt.comp x
      (φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [hfd]; rfl

private theorem gradient_apply_eq_fderiv {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∇ f x) j = fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) := by
  have hinner : ⟪∇ f x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ =
      fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [← hinner, EuclideanSpace.inner_single_right, one_mul]; simp

private theorem lineDeriv_lineDeriv_testToSchwartzC {d : ℕ}
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (v w x : EuclideanSpace ℝ (Fin d)) :
    ∂_{v} (∂_{w} (testToSchwartzC φ)) x =
      (fderiv ℝ (((∂_{w} φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
        EuclideanSpace ℝ (Fin d) → ℝ)) x v : ℂ) := by
  let g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := ∂_{w} (testToSchwartzC φ)
  let ψ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) := ∂_{w} φ
  change ∂_{v} g x = (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x v : ℂ)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hfun : (g : EuclideanSpace ℝ (Fin d) → ℂ) =
      Complex.ofRealCLM ∘ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) := by
    ext y
    change ∂_{w} (testToSchwartzC φ) y = (ψ y : ℂ)
    rw [lineDeriv_testToSchwartzC]
    exact congrArg Complex.ofReal (TestFunction.lineDerivOp_apply_eq_fderiv φ w y).symm
  have hfd : fderiv ℝ (g : EuclideanSpace ℝ (Fin d) → ℂ) x =
      Complex.ofRealCLM.comp (fderiv ℝ (ψ : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
    rw [hfun]
    exact (Complex.ofRealCLM.hasFDerivAt.comp x
      (ψ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [hfd]; rfl

private theorem laplacian_testToSchwartzC {d : ℕ}
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (testToSchwartzC φ) x = (Δ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x : ℂ) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) x :=
    ((φ.contDiff.fderiv_right (m := 1) (by simp)).differentiable (by simp)) x
  rw [SchwartzMap.laplacian_eq_sum b, sum_apply,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hdiff, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lineDeriv_lineDeriv_testToSchwartzC]
  congr 1

private theorem rieszTensorVectorLp_two_grad_testFunction {d : ℕ} (hd : 2 ≤ d)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    MeasureTheory.rieszTensorVectorLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top
      (w1pGradientLp (TauCeti.W1p.ofTestFunctionₗ
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 φ)) =
      -(w1pGradientLp (TauCeti.W1p.ofTestFunctionₗ
        (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 φ)) := by
  have : NeZero d := neZero_of_two_le hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  set E₂ := w1pGradientLp (TauCeti.W1p.ofTestFunctionₗ
    (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 φ)
  let ψc : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := testToSchwartzC φ
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  have hE₂_ae : (E₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    (w1pGradientLp_ae_eq _).trans (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae φ)
  have hproj_eq : ∀ j : Fin d,
      Complex.ofRealCLM.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
        ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2 volume E₂) =
        (∂_{e j} ψc).toLp 2 (volume : Measure _) := by
    intro j; apply Lp.ext
    filter_upwards [coeFn_compLpL 2 Complex.ofRealCLM _,
      coeFn_compLpL 2 (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) E₂,
      hE₂_ae, (∂_{e j} ψc).coeFn_toLp (p := 2) (by norm_num) volume] with x h₁ h₂ h₃ h₄
    rw [h₁, h₂, h₄, Complex.ofRealCLM_apply]
    change ((E₂ x) j : ℂ) = ∂_{e j} ψc x
    rw [h₃, gradient_apply_eq_fderiv, lineDeriv_testToSchwartzC]
  have hcoord : ∀ i : Fin d,
      (fun x ↦ (MeasureTheory.rieszTensorVectorLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top E₂ x) i)
        =ᵐ[volume] fun x ↦ -(E₂ x) i := by
    intro i
    have hL2_complex :
        ∑ j : Fin d, TauCeti.rieszTransform ℂ (e i)
          (TauCeti.rieszTransform ℂ (e j) ((∂_{e j} ψc).toLp 2 (volume : Measure _))) =
          -((∂_{e i} ψc).toLp 2 (volume : Measure _)) := by
      apply (MeasureTheory.Lp.fourierTransformₗᵢ (E := EuclideanSpace ℝ (Fin d)) (F := ℂ)).injective
      rw [map_sum, map_neg]
      apply Lp.ext
      have hterm : ∀ j : Fin d,
          (MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
            (TauCeti.rieszTransform ℂ (e i)
              (TauCeti.rieszTransform ℂ (e j) ((∂_{e j} ψc).toLp 2 (volume : Measure _)))) :
            EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
          fun ξ ↦ TauCeti.rieszSymbol (e i) ξ *
            (TauCeti.rieszSymbol (e j) ξ * 𝓕 (∂_{e j} ψc) ξ) := by
        intro j
        have hfour : MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
            (TauCeti.rieszTransform ℂ (e i)
              (TauCeti.rieszTransform ℂ (e j) ((∂_{e j} ψc).toLp 2 (volume : Measure _)))) =
            (TauCeti.rieszSymbolLp (e i) •
              (TauCeti.rieszSymbolLp (e j) • (𝓕 (∂_{e j} ψc)).toLp 2 (volume : Measure _)) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
          change 𝓕 (TauCeti.rieszTransform ℂ (e i)
            (TauCeti.rieszTransform ℂ (e j) ((∂_{e j} ψc).toLp 2 (volume : Measure _)))) = _
          rw [TauCeti.fourier_rieszTransform, TauCeti.fourier_rieszTransform,
            SchwartzMap.toLp_fourier_eq]
        rw [hfour]
        filter_upwards [Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (e i))
            (TauCeti.rieszSymbolLp (e j) • (𝓕 (∂_{e j} ψc)).toLp 2 (volume : Measure _) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
          Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (e j))
            ((𝓕 (∂_{e j} ψc)).toLp 2 (volume : Measure _)),
          TauCeti.coeFn_rieszSymbolLp (e i), TauCeti.coeFn_rieszSymbolLp (e j),
          (𝓕 (∂_{e j} ψc)).coeFn_toLp (p := 2) (by norm_num) volume] with ξ h₁ h₂ h₃ h₄ h₅
        rw [h₁, Pi.smul_apply', h₂, Pi.smul_apply', h₃, h₄, h₅, smul_eq_mul, smul_eq_mul]
      have hsum_ae :
          ((∑ j : Fin d, MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
            (TauCeti.rieszTransform ℂ (e i)
              (TauCeti.rieszTransform ℂ (e j) ((∂_{e j} ψc).toLp 2 (volume : Measure _)))) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
            EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
          fun ξ ↦ ∑ j : Fin d,
            TauCeti.rieszSymbol (e i) ξ * (TauCeti.rieszSymbol (e j) ξ * 𝓕 (∂_{e j} ψc) ξ) := by
        filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin d))
            (fun j : Fin d ↦ MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
              (TauCeti.rieszTransform ℂ (e i)
                (TauCeti.rieszTransform ℂ (e j)
                  ((∂_{e j} ψc).toLp 2 (volume : Measure _))))),
          ae_all_iff.2 hterm] with ξ h₁ h₂
        rw [h₁]; exact Finset.sum_congr rfl fun j _ ↦ h₂ j
      have hne0 : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), ξ ≠ 0 := by
        rw [ae_iff]; simp [measure_singleton]
      have hrhs_ae :
          ((-(MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
            ((∂_{e i} ψc).toLp 2 (volume : Measure _))) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
            EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
          fun ξ ↦ -(𝓕 (∂_{e i} ψc) ξ) := by
        have hfour : MeasureTheory.Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ
            ((∂_{e i} ψc).toLp 2 (volume : Measure _)) =
            (𝓕 (∂_{e i} ψc)).toLp 2 (volume : Measure _) :=
          SchwartzMap.toLp_fourier_eq (∂_{e i} ψc)
        rw [hfour]
        filter_upwards [Lp.coeFn_neg ((𝓕 (∂_{e i} ψc)).toLp 2 (volume : Measure _)),
          (𝓕 (∂_{e i} ψc)).coeFn_toLp (p := 2) (by norm_num) volume] with ξ h₁ h₂
        rw [h₁, Pi.neg_apply, h₂]
      filter_upwards [hsum_ae, hrhs_ae, hne0] with ξ h₁ h₂ hξ
      rw [h₁, h₂]
      have hnorm_pos : (0 : ℝ) < ‖ξ‖ := norm_pos_iff.2 hξ
      have hnorm_sq : ∑ j : Fin d, (⟪ξ, e j⟫_ℝ) ^ 2 = ‖ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [EuclideanSpace.inner_single_right, one_mul, Real.norm_eq_abs, sq_abs]; simp
      have hsum_calc :
          ∑ j : Fin d,
            TauCeti.rieszSymbol (e i) ξ * (TauCeti.rieszSymbol (e j) ξ * 𝓕 (∂_{e j} ψc) ξ) =
          -(2 * Real.pi * Complex.I) * ((⟪ξ, e i⟫_ℝ : ℂ) *
            (((∑ j : Fin d, (⟪ξ, e j⟫_ℝ) ^ 2 : ℝ) / ‖ξ‖ ^ 2 : ℝ) : ℂ) * 𝓕 ψc ξ) := by
        simp_rw [TauCeti.rieszSymbol_apply, SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul]
        push_cast
        rw [Finset.sum_div, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hI3 : Complex.I ^ 3 = -Complex.I := by simp [pow_succ]
        ring_nf; rw [hI3]; ring
      rw [hsum_calc, hnorm_sq, div_self (pow_ne_zero 2 hnorm_pos.ne'), Complex.ofReal_one,
        mul_one, SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul]; ring
    have hterm_real : ∀ j : Fin d,
        (fun x ↦ ((MeasureTheory.rieszTransformRealLp (e i) 2 (by norm_num) ENNReal.ofNat_ne_top
          (MeasureTheory.rieszTransformRealLp (e j) 2 (by norm_num) ENNReal.ofNat_ne_top
            ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2 volume E₂))
          x : ℝ) : ℂ)) =ᵐ[volume]
        (TauCeti.rieszTransform ℂ (e i)
          (TauCeti.rieszTransform ℂ (e j) ((∂_{e j} ψc).toLp 2 (volume : Measure _))) :
          EuclideanSpace ℝ (Fin d) → ℂ) := by
      intro j
      have h1 := MeasureTheory.ofReal_rieszTransformRealLp_ae (e i) 2 (by norm_num)
        ENNReal.ofNat_ne_top (MeasureTheory.rieszTransformRealLp (e j) 2 (by norm_num)
          ENNReal.ofNat_ne_top
          ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2 volume E₂))
      rw [MeasureTheory.compLpL_ofReal_rieszTransformRealLp, hproj_eq j,
        MeasureTheory.rieszTransformLp_two, MeasureTheory.rieszTransformLp_two] at h1
      exact h1
    have hL2_ae :
        ((∑ j : Fin d, TauCeti.rieszTransform ℂ (e i)
          (TauCeti.rieszTransform ℂ (e j) ((∂_{e j} ψc).toLp 2 (volume : Measure _))) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
          EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] fun x ↦ -((E₂ x) i : ℂ) := by
      rw [hL2_complex, ← hproj_eq i]
      let piE₂ := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2 volume E₂
      filter_upwards [Lp.coeFn_neg (Complex.ofRealCLM.compLpL 2 volume piE₂),
        coeFn_compLpL 2 Complex.ofRealCLM piE₂,
        coeFn_compLpL 2 (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) E₂]
        with x h₁ h₂ h₃
      rw [h₁, Pi.neg_apply, h₂, h₃, Complex.ofRealCLM_apply]; rfl
    filter_upwards [MeasureTheory.rieszTensorVectorLp_coord_ae d hd 2 (by norm_num)
        ENNReal.ofNat_ne_top E₂ i,
      ae_all_iff.2 hterm_real,
      Lp.coeFn_fun_finsetSum (Finset.univ : Finset (Fin d))
        (fun j : Fin d ↦ TauCeti.rieszTransform ℂ (e i)
          (TauCeti.rieszTransform ℂ (e j) ((∂_{e j} ψc).toLp 2 (volume : Measure _)))),
      hL2_ae]
      with x h₁ h₂ h₃ h₄
    apply Complex.ofReal_injective
    rw [h₁, Complex.ofReal_sum]
    calc
      ∑ j : Fin d, ((MeasureTheory.rieszTransformRealLp (e i) 2 (by norm_num) ENNReal.ofNat_ne_top
          (MeasureTheory.rieszTransformRealLp (e j) 2 (by norm_num) ENNReal.ofNat_ne_top
            ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2 volume E₂))
          x : ℝ) : ℂ)
          = ∑ j : Fin d, (TauCeti.rieszTransform ℂ (e i)
              (TauCeti.rieszTransform ℂ (e j) ((∂_{e j} ψc).toLp 2 (volume : Measure _)))) x :=
            Finset.sum_congr rfl fun j _ ↦ h₂ j
      _ = ((∑ j : Fin d, TauCeti.rieszTransform ℂ (e i)
            (TauCeti.rieszTransform ℂ (e j) ((∂_{e j} ψc).toLp 2 (volume : Measure _))) :
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) x := h₃.symm
      _ = -((E₂ x) i : ℂ) := h₄
      _ = ((-(E₂ x) i : ℝ) : ℂ) := by rw [Complex.ofReal_neg]
  apply Lp.ext
  filter_upwards [ae_all_iff.2 hcoord, Lp.coeFn_neg E₂] with x hx hneg
  rw [hneg, Pi.neg_apply]; ext i; exact hx i

/-- The Riesz reflection operator acts as $-\mathrm{id}$ on $L^p$ gradients:
$\mathbf{T}(\nabla u) = -\nabla u$ for every $u \in W^{1,p}(\mathbb{R}^d)$ with $d \ge 2$ and
$1 < p < \infty$. -/
theorem rieszReflectionLp_gradient_eq_neg (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p) :
    MeasureTheory.rieszReflectionLp d hd p hp hp_top (w1pGradientLp u) = -(w1pGradientLp u) := by
  let lhs := fun v : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ p ↦
    MeasureTheory.rieszReflectionLp d hd p hp hp_top (w1pGradientLp v)
  let rhs := fun v : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ p ↦
    -(w1pGradientLp v)
  have heq : lhs = rhs :=
    (TauCeti.W1p.denseRange_ofTestFunctionₗ_top (mu := volume) hp_top).equalizer
      ((MeasureTheory.rieszReflectionLp d hd p hp hp_top).continuous.comp continuous_w1pGradientLp)
      (continuous_neg.comp continuous_w1pGradientLp) (funext fun φ ↦ ?_)
  · exact congrFun heq u
  dsimp only [Function.comp_apply, lhs, rhs]
  set E_p := w1pGradientLp (TauCeti.W1p.ofTestFunctionₗ
    (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ p φ)
  set E₂ := w1pGradientLp (TauCeti.W1p.ofTestFunctionₗ
    (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ 2 φ)
  have hE_ae : (E₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume] E_p :=
    ((w1pGradientLp_ae_eq _).trans (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae φ)).trans
      ((w1pGradientLp_ae_eq _).trans (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae φ)).symm
  have hE₂_memLp : MemLp (E₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume :=
    (Lp.memLp E_p).ae_eq hE_ae.symm
  have hT_ae := MeasureTheory.rieszReflectionLp_apply_of_memLp d hd p hp hp_top E₂ hE₂_memLp
  rw [Lp.ext (hE₂_memLp.coeFn_toLp.trans hE_ae)] at hT_ae
  have hT2 :
      MeasureTheory.rieszReflectionLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top E₂ = -E₂ := by
    rw [MeasureTheory.rieszReflectionLp_def, add_apply, ContinuousLinearMap.id_apply, smul_apply,
      rieszTensorVectorLp_two_grad_testFunction hd φ]
    module
  apply Lp.ext
  filter_upwards [hT_ae, hE_ae, Lp.coeFn_neg E₂, Lp.coeFn_neg E_p] with x h₁ h₂ h₃ h₄
  rw [h₁, hT2, h₃, Pi.neg_apply, h₂, h₄, Pi.neg_apply]

/-- The Riesz reflection operator fixes every weakly divergence-free vector field in
$L^p(\mathbb{R}^d, \mathbb{R}^d)$ for $d \ge 2$ and $1 < p < \infty$. -/
theorem rieszReflectionLp_eq_self_of_weakDivZero (d : ℕ) (hd : 2 ≤ d) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p) (hp_top : p ≠ ∞)
    (B : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hB : ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      ∫ x : EuclideanSpace ℝ (Fin d), ⟪B x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ = 0) :
    MeasureTheory.rieszReflectionLp d hd p hp hp_top B = B := by
  have : NeZero d := neZero_of_two_le hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace hd
  suffices hzero : MeasureTheory.rieszTensorVectorLp d hd p hp hp_top B = 0 by
    rw [MeasureTheory.rieszReflectionLp_def]; simp [hzero]
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  have hq1 : Fact (1 ≤ q) := ⟨hpq.symm.one_le⟩
  have hq_gt : 1 < q := lt_of_le_of_ne hpq.symm.one_le fun h ↦
    hp_top ((ENNReal.HolderConjugate.eq_top_iff_eq_one p q).2 h.symm)
  have hq_top : q ≠ ∞ := fun h ↦
    hp.ne' ((ENNReal.HolderConjugate.eq_top_iff_eq_one q p).1 h)
  let G := MeasureTheory.rieszTensorVectorLp d hd p hp hp_top B
  let e : Fin d → EuclideanSpace ℝ (Fin d) := fun k ↦ EuclideanSpace.single k (1 : ℝ)
  have hcoord_zero : ∀ i : Fin d,
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL p volume G = 0 := by
    intro i
    refine eq_zero_of_integral_mul_laplacian_eq_zero hp hp_top _ fun φ ↦ ?_
    let ψc : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := testToSchwartzC φ
    let Φfun : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun x ↦ EuclideanSpace.single i (Δ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x)
    have hΦ_cont : Continuous Φfun :=
      (((ContinuousLinearMap.id ℝ ℝ).smulRight (e i)).continuous.comp
        ((φ.contDiff.of_le (by simp)).continuous_laplacian)).congr fun x ↦ by
          ext j; simp [Φfun, e, EuclideanSpace.single]
    have hΦ_cpt : HasCompactSupport Φfun :=
      φ.hasCompactSupport.laplacian.comp_left (g := fun r : ℝ ↦ EuclideanSpace.single i r)
        (by ext j; simp [EuclideanSpace.single])
    have hΦ_mem2 : MemLp Φfun 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      hΦ_cont.memLp_of_hasCompactSupport hΦ_cpt
    have hΦ_memq : MemLp Φfun q (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
      hΦ_cont.memLp_of_hasCompactSupport hΦ_cpt
    let Φ₂ := hΦ_mem2.toLp Φfun
    let Φq := hΦ_memq.toLp Φfun
    have hΦ₂_memq : MemLp (Φ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) q volume :=
      hΦ_memq.ae_eq hΦ_mem2.coeFn_toLp.symm
    have hΦq_eq : hΦ₂_memq.toLp Φ₂ = Φq :=
      Lp.ext (hΦ₂_memq.coeFn_toLp.trans (hΦ_mem2.coeFn_toLp.trans hΦ_memq.coeFn_toLp.symm))
    have hint1 :
        ∫ x, ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL p volume G) x *
            Δ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x =
          ∫ x, ⟪G x, Φq x⟫_ℝ := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_compLpL p (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) G,
        hΦ_memq.coeFn_toLp] with x h₁ h₂
      rw [h₁, h₂, EuclideanSpace.inner_single_right]; simp [mul_comm]
    rw [hint1, MeasureTheory.integral_inner_rieszTensorVectorLp d hd hp hp_top hq_gt hq_top B Φq]
    let η : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) := ∂_{e i} φ
    have hRRΦ_ae :
        (MeasureTheory.rieszTensorVectorLp d hd q hq_gt hq_top Φq :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
          fun x ↦ -(∇ (η : EuclideanSpace ℝ (Fin d) → ℝ) x) := by
      have hcompat := MeasureTheory.rieszTensorVectorLp_apply_of_memLp d hd q hq_gt hq_top Φ₂
        hΦ₂_memq
      rw [hΦq_eq] at hcompat
      have hcoord_j : ∀ j : Fin d,
          (fun x ↦ (MeasureTheory.rieszTensorVectorLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top
            Φ₂ x) j) =ᵐ[volume]
          fun x ↦ -(∇ (η : EuclideanSpace ℝ (Fin d) → ℝ) x) j := by
        intro j
        have hproj_k : ∀ k : Fin d,
            Complex.ofRealCLM.compLpL 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
              ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2 volume Φ₂) =
            if k = i then (Δ ψc).toLp 2 (volume : Measure _) else 0 := by
          intro k; apply Lp.ext
          split_ifs with hki
          · subst hki
            filter_upwards [coeFn_compLpL 2 Complex.ofRealCLM _,
              coeFn_compLpL 2 (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) Φ₂,
              hΦ_mem2.coeFn_toLp,
              (Δ ψc).coeFn_toLp (p := 2) (by norm_num) volume] with x h₁ h₂ h₃ h₄
            rw [h₁, h₂, h₄, Complex.ofRealCLM_apply]
            change ((Φ₂ x) k : ℂ) = Δ ψc x
            rw [h₃, laplacian_testToSchwartzC]; simp [Φfun]
          · filter_upwards [coeFn_compLpL 2 Complex.ofRealCLM _,
              coeFn_compLpL 2 (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) Φ₂,
              hΦ_mem2.coeFn_toLp, Lp.coeFn_zero ℂ 2 volume] with x h₁ h₂ h₃ h₄
            rw [h₁, h₂, h₄, Pi.zero_apply, Complex.ofRealCLM_apply]
            change ((Φ₂ x) k : ℂ) = 0
            rw [h₃]; simp [Φfun, EuclideanSpace.single, hki]
        have hterm_k : ∀ k : Fin d,
            (fun x ↦ ((MeasureTheory.rieszTransformRealLp (e j) 2 (by norm_num) ENNReal.ofNat_ne_top
              (MeasureTheory.rieszTransformRealLp (e k) 2 (by norm_num) ENNReal.ofNat_ne_top
                ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2 volume Φ₂))
              x : ℝ) : ℂ)) =ᵐ[volume]
            if k = i then
              ((-(∂_{e j} (∂_{e i} ψc)).toLp 2 (volume : Measure _) :
                Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
                EuclideanSpace ℝ (Fin d) → ℂ)
            else fun _ ↦ (0 : ℂ) := by
          intro k
          have h1 := MeasureTheory.ofReal_rieszTransformRealLp_ae (e j) 2 (by norm_num)
            ENNReal.ofNat_ne_top (MeasureTheory.rieszTransformRealLp (e k) 2 (by norm_num)
              ENNReal.ofNat_ne_top
              ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2 volume Φ₂))
          rw [MeasureTheory.compLpL_ofReal_rieszTransformRealLp, hproj_k k,
            MeasureTheory.rieszTransformLp_two, MeasureTheory.rieszTransformLp_two] at h1
          split_ifs with hki
          · subst hki
            simp only [↓reduceIte] at h1
            have hneg_riesz :
                TauCeti.rieszTransform ℂ (e j)
                  (TauCeti.rieszTransform ℂ (e k) ((Δ ψc).toLp 2 (volume : Measure _))) =
                -((∂_{e j} (∂_{e k} ψc)).toLp 2 (volume : Measure _)) := by
              rw [SchwartzMap.toLp_lineDerivOp_lineDerivOp_eq_neg_rieszTransform ψc (e j) (e k),
                neg_neg]
            simpa only [hneg_riesz] using h1
          · simp only [hki, ↓reduceIte, map_zero] at h1
            exact h1.trans (Lp.coeFn_zero ℂ 2 volume)
        filter_upwards [MeasureTheory.rieszTensorVectorLp_coord_ae d hd 2 (by norm_num)
            ENNReal.ofNat_ne_top Φ₂ j,
          ae_all_iff.2 hterm_k,
          Lp.coeFn_neg ((∂_{e j} (∂_{e i} ψc)).toLp 2 (volume : Measure _)),
          (∂_{e j} (∂_{e i} ψc)).coeFn_toLp (p := 2) (by norm_num) volume] with x h₁ h₂ h₃ h₄
        apply Complex.ofReal_injective
        rw [h₁, Complex.ofReal_sum]
        have hsum :
            ∑ k : Fin d, ((MeasureTheory.rieszTransformRealLp (e j) 2 (by norm_num)
              ENNReal.ofNat_ne_top
              (MeasureTheory.rieszTransformRealLp (e k) 2 (by norm_num) ENNReal.ofNat_ne_top
                ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL 2 volume Φ₂))
              x : ℝ) : ℂ) = -(∂_{e j} (∂_{e i} ψc) x) := by
          rw [Finset.sum_eq_single i]
          · have hi := h₂ i; simp only [↓reduceIte] at hi; rw [hi, h₃, Pi.neg_apply, h₄]
          · intro k _ hki; have hk := h₂ k; simp only [hki, ↓reduceIte] at hk; exact hk
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hsum, lineDeriv_lineDeriv_testToSchwartzC, ← Complex.ofReal_neg]
        congr 1; rw [gradient_apply_eq_fderiv x j]
      filter_upwards [hcompat, ae_all_iff.2 hcoord_j] with x h₁ h₂
      rw [h₁]; ext j; exact h₂ j
    have hint2 :
        ∫ x, ⟪B x, MeasureTheory.rieszTensorVectorLp d hd q hq_gt hq_top Φq x⟫_ℝ =
          -(∫ x, ⟪B x, ∇ (η : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hRRΦ_ae] with x hx; rw [hx, inner_neg_right]
    rw [hint2, hB η, neg_zero]
  apply Lp.ext
  have hproj_ae : ∀ i : Fin d, (fun x ↦ (G x) i) =ᵐ[volume] fun _ ↦ (0 : ℝ) := by
    intro i
    have h0 := hcoord_zero i
    filter_upwards [coeFn_compLpL p (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) G,
      Lp.coeFn_zero ℝ p volume] with x h₁ h₂
    have hx : ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLpL p volume G) x =
        0 := by rw [h0]; exact h₂
    exact h₁.symm.trans hx
  filter_upwards [ae_all_iff.2 hproj_ae, Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) p volume]
    with x hx h0
  rw [h0, Pi.zero_apply]; ext i; exact hx i

/-! ### Pointwise matrix multiplication operators and Banach Neumann series -/

private theorem measurable_toLp_mulVec {d : ℕ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : AEStronglyMeasurable f (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    AEStronglyMeasurable
      (fun x ↦ (WithLp.toLp 2 (A x *ᵥ f x) : EuclideanSpace ℝ (Fin d)))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have heq : (fun x ↦ (WithLp.toLp 2 (A x *ᵥ f x) : EuclideanSpace ℝ (Fin d))) =
      fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        (A x i j * (f x) j) • EuclideanSpace.single i (1 : ℝ) := by
    ext x k
    change (A x *ᵥ (f x).ofLp) k = _
    simp only [Matrix.mulVec, dotProduct]
    symm
    have hsum : (∑ i : Fin d, ∑ j : Fin d,
        (A x i j * (f x) j) • EuclideanSpace.single i (1 : ℝ)) k =
        ∑ i : Fin d, ∑ j : Fin d,
          ((A x i j * (f x) j) • EuclideanSpace.single i (1 : ℝ)) k := by
      change (WithLp.ofLp (∑ i : Fin d, ∑ j : Fin d,
        (A x i j * (f x) j) • EuclideanSpace.single i (1 : ℝ))) k = _
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [WithLp.ofLp_sum, Finset.sum_apply]
    rw [hsum, Finset.sum_eq_single k]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_; simp [EuclideanSpace.single]
    · intro i _ hik
      refine Finset.sum_eq_zero fun j _ ↦ ?_; simp [EuclideanSpace.single, Ne.symm hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [heq]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
  have hproj : Continuous (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous
  exact ((hA.eval_matrix (i := i) (j := j)).aestronglyMeasurable.mul
    (hproj.comp_aestronglyMeasurable hf)).smul_const (EuclideanSpace.single i (1 : ℝ))

private theorem memLp_matrixMul {d : ℕ} {r : ℝ≥0∞}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {C : ℝ} (hA : Measurable A)
    (hbound : ∀ x (ξ : EuclideanSpace ℝ (Fin d)),
      ‖(WithLp.toLp 2 (A x *ᵥ ξ) : EuclideanSpace ℝ (Fin d))‖ ≤ C * ‖ξ‖)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f r (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemLp (fun x ↦ (WithLp.toLp 2 (A x *ᵥ f x) : EuclideanSpace ℝ (Fin d))) r volume := by
  refine (hf.norm.const_mul C).mono' (measurable_toLp_mulVec hA hf.aestronglyMeasurable) ?_
  filter_upwards with x
  exact hbound x (f x)

private theorem eLpNorm_matrixMul_le {d : ℕ} {r : ℝ≥0∞}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {C : ℝ} (hC : 0 ≤ C) (hA : Measurable A)
    (hbound : ∀ x (ξ : EuclideanSpace ℝ (Fin d)),
      ‖(WithLp.toLp 2 (A x *ᵥ ξ) : EuclideanSpace ℝ (Fin d))‖ ≤ C * ‖ξ‖)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : AEStronglyMeasurable f (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    eLpNorm (fun x ↦ (WithLp.toLp 2 (A x *ᵥ f x) : EuclideanSpace ℝ (Fin d))) r volume ≤
      ENNReal.ofReal C * eLpNorm f r volume := by
  have h1 : eLpNorm (fun x ↦ (WithLp.toLp 2 (A x *ᵥ f x) : EuclideanSpace ℝ (Fin d))) r volume ≤
      eLpNorm (C • f) r volume := by
    refine eLpNorm_mono_ae (measurable_toLp_mulVec hA hf) (ae_of_all _ fun x ↦ ?_)
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]; exact hbound x (f x)
  refine h1.trans ?_
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hC]

private def matrixMulLp {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hA : Measurable A)
    (hbound : ∀ x (ξ : EuclideanSpace ℝ (Fin d)),
      ‖(WithLp.toLp 2 (A x *ᵥ ξ) : EuclideanSpace ℝ (Fin d))‖ ≤ C * ‖ξ‖)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    Lp (EuclideanSpace ℝ (Fin d)) r (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) r (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_matrixMul hA hbound (Lp.memLp f)).toLp _
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(memLp_matrixMul hA hbound (Lp.memLp (f + g))).coeFn_toLp,
          (memLp_matrixMul hA hbound (Lp.memLp f)).coeFn_toLp,
          (memLp_matrixMul hA hbound (Lp.memLp g)).coeFn_toLp,
          Lp.coeFn_add f g,
          Lp.coeFn_add ((memLp_matrixMul hA hbound (Lp.memLp f)).toLp _)
            ((memLp_matrixMul hA hbound (Lp.memLp g)).toLp _)]
          with x h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply]; ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_matrixMul hA hbound (Lp.memLp (c • f))).coeFn_toLp,
          (memLp_matrixMul hA hbound (Lp.memLp f)).coeFn_toLp,
          Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_matrixMul hA hbound (Lp.memLp f)).toLp _)]
          with x h₁ h₂ h₃ h₄
        rw [h₁, RingHom.id_apply, h₄, Pi.smul_apply, h₂, h₃, Pi.smul_apply]
        ext i; simp [Matrix.mulVec_smul] }
    C fun f ↦ by
      change ‖(memLp_matrixMul hA hbound (Lp.memLp f)).toLp _‖ ≤ C * ‖f‖
      rw [Lp.norm_def, Lp.norm_def]
      have hle : eLpNorm ((memLp_matrixMul hA hbound (Lp.memLp f)).toLp _) r volume ≤
          ENNReal.ofReal C * eLpNorm f r volume :=
        (eLpNorm_congr_ae (memLp_matrixMul hA hbound (Lp.memLp f)).coeFn_toLp).trans_le
          (eLpNorm_matrixMul_le hC hA hbound (Lp.aestronglyMeasurable f))
      have hreal := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)) hle
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at hreal

private theorem matrixMulLp_coeFn {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hA : Measurable A)
    (hbound : ∀ x (ξ : EuclideanSpace ℝ (Fin d)),
      ‖(WithLp.toLp 2 (A x *ᵥ ξ) : EuclideanSpace ℝ (Fin d))‖ ≤ C * ‖ξ‖)
    (r : ℝ≥0∞) [Fact (1 ≤ r)]
    (f : Lp (EuclideanSpace ℝ (Fin d)) r (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    (matrixMulLp A C hC hA hbound r f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      =ᵐ[volume] fun x ↦ (WithLp.toLp 2 (A x *ᵥ f x) : EuclideanSpace ℝ (Fin d)) :=
  (memLp_matrixMul hA hbound (Lp.memLp f)).coeFn_toLp

private theorem opNorm_matrixMulLp_le {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (C : ℝ) (hC : 0 ≤ C) (hA : Measurable A)
    (hbound : ∀ x (ξ : EuclideanSpace ℝ (Fin d)),
      ‖(WithLp.toLp 2 (A x *ᵥ ξ) : EuclideanSpace ℝ (Fin d))‖ ≤ C * ‖ξ‖)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] :
    ‖matrixMulLp A C hC hA hbound r‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

private theorem clm_pow_zero_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (x : E) : (L ^ 0) x = x := rfl

private theorem clm_pow_succ_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (n : ℕ) (x : E) : (L ^ (n + 1)) x = (L ^ n) (L x) := by
  rw [pow_succ]; rfl

private theorem clm_pow_succ'_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) (n : ℕ) (x : E) : (L ^ (n + 1)) x = L ((L ^ n) x) := by
  rw [pow_succ']; rfl

private theorem norm_clm_pow_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {q : ℝ} (hL : ‖L‖ ≤ q) (n : ℕ) (x : E) :
    ‖(L ^ n) x‖ ≤ q ^ n * ‖x‖ := by
  rcases n with _ | n
  · simp
  · calc
      ‖(L ^ (n + 1)) x‖ ≤ ‖L ^ (n + 1)‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖L‖ ^ (n + 1) * ‖x‖ := by gcongr; exact norm_pow_le' L (Nat.succ_pos n)
      _ ≤ q ^ (n + 1) * ‖x‖ := by gcongr

private theorem tendsto_neumann_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] E) {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k < 1) (hL : ‖L‖ ≤ k)
    {W G : E} (hW : W = L W + G) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (L ^ n) G) atTop (𝓝 W) := by
  have hiter : ∀ N : ℕ, W = (L ^ N) W + ∑ n ∈ Finset.range N, (L ^ n) G := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hstep : (L ^ (N + 1)) W + (L ^ N) G = (L ^ N) W := by
        rw [clm_pow_succ_apply, ← map_add, ← hW]
      rw [Finset.sum_range_succ]
      calc
        W = (L ^ N) W + ∑ n ∈ Finset.range N, (L ^ n) G := ih
        _ = ((L ^ (N + 1)) W + (L ^ N) G) + ∑ n ∈ Finset.range N, (L ^ n) G := by rw [hstep]
        _ = (L ^ (N + 1)) W + ((∑ n ∈ Finset.range N, (L ^ n) G) + (L ^ N) G) := by abel
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hk0 hk1).mul_const ‖W‖)
  have heq : (∑ n ∈ Finset.range N, (L ^ n) G) - W = -((L ^ N) W) :=
    eq_neg_of_add_eq_zero_left (by
      calc
        (∑ n ∈ Finset.range N, (L ^ n) G) - W + (L ^ N) W
            = ((L ^ N) W + ∑ n ∈ Finset.range N, (L ^ n) G) - W := by abel
        _ = W - W := by rw [← hiter N]
        _ = 0 := sub_self _)
  rw [heq, norm_neg]
  exact norm_clm_pow_apply_le L hL N W

private theorem exists_neumann_limit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hL : ‖L‖ ≤ q)
    (G : E) :
    ∃ W : E, Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (L ^ n) G) atTop (𝓝 W) ∧
      ‖W‖ ≤ (1 - q)⁻¹ * ‖G‖ := by
  have hgeom : Summable (fun n : ℕ ↦ q ^ n * ‖G‖) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_right ‖G‖
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖(L ^ n) G‖) :=
    hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_clm_pow_apply_le L hL n G)
  have hsum : Summable (fun n : ℕ ↦ (L ^ n) G) :=
    Summable.of_norm_bounded hgeom (fun n ↦ norm_clm_pow_apply_le L hL n G)
  refine ⟨∑' n : ℕ, (L ^ n) G, hsum.hasSum.tendsto_sum_nat, ?_⟩
  have h1 : ‖∑' n : ℕ, (L ^ n) G‖ ≤ ∑' n : ℕ, q ^ n * ‖G‖ :=
    (norm_tsum_le_tsum_norm hnorm_sum).trans
      (hnorm_sum.tsum_le_tsum (fun n ↦ norm_clm_pow_apply_le L hL n G) hgeom)
  rwa [tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1] at h1

/-! ### Iwaniec--Sbordone Meyers regularity theorem -/

private theorem inv_add_one_mulVec_add_self {d : ℕ} {K : ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hK : 1 < K) (hM : IsSymmetricElliptic K M) (v : EuclideanSpace ℝ (Fin d)) :
    (WithLp.toLp 2 ((M + 1)⁻¹ *ᵥ ((WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℝ (Fin d)) + v)) :
      EuclideanSpace ℝ (Fin d)) = v := by
  ext i
  have hmul : (M + 1)⁻¹ *ᵥ (M *ᵥ v.ofLp + v.ofLp) = v.ofLp := by
    calc
      (M + 1)⁻¹ *ᵥ (M *ᵥ v.ofLp + v.ofLp)
          = (M + 1)⁻¹ *ᵥ ((M + 1) *ᵥ v.ofLp) := by rw [Matrix.add_mulVec, Matrix.one_mulVec]
      _ = ((M + 1)⁻¹ * (M + 1)) *ᵥ v.ofLp := by rw [Matrix.mulVec_mulVec]
      _ = 1 *ᵥ v.ofLp := by
            rw [Matrix.nonsing_inv_mul _
              ((Matrix.isUnit_iff_isUnit_det _).1 (hM.isUnit_add_one hK))]
      _ = v.ofLp := Matrix.one_mulVec _
  exact congrFun hmul i

private theorem cayleyElliptic_mulVec_add_self {d : ℕ} {K : ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hK : 1 < K) (hM : IsSymmetricElliptic K M) (v : EuclideanSpace ℝ (Fin d)) :
    (WithLp.toLp 2 (cayleyElliptic M *ᵥ
        ((WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℝ (Fin d)) + v)) :
      EuclideanSpace ℝ (Fin d)) =
      (WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℝ (Fin d)) - v := by
  ext i
  have hmul : cayleyElliptic M *ᵥ (M *ᵥ v.ofLp + v.ofLp) = M *ᵥ v.ofLp - v.ofLp := by
    calc
      cayleyElliptic M *ᵥ (M *ᵥ v.ofLp + v.ofLp)
          = cayleyElliptic M *ᵥ ((M + 1) *ᵥ v.ofLp) := by rw [Matrix.add_mulVec, Matrix.one_mulVec]
      _ = (cayleyElliptic M * (M + 1)) *ᵥ v.ofLp := by rw [Matrix.mulVec_mulVec]
      _ = (M - 1) *ᵥ v.ofLp := by rw [cayleyElliptic_mul_add_one hK hM]
      _ = M *ᵥ v.ofLp - v.ofLp := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  exact congrFun hmul i

private theorem weakDivZero_of_isWeakDivSolution {d : ℕ} {K : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hK : 1 < K) (hp : 1 < p)
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hM : IsSymmetricUniformlyElliptic K M)
    {F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p}
    (hu : IsWeakDivSolution M F u) :
    ∀ φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ),
      ∫ x : EuclideanSpace ℝ (Fin d),
        ⟪(matrixMulLp M K (by linarith) hM.1
            (fun y ξ ↦ norm_mulVec_le_of_isSymmetricElliptic hK (hM.2 y) ξ) p
            (w1pGradientLp u) - F) x,
          ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ = 0 := by
  intro φ
  let E := w1pGradientLp u
  let ME := matrixMulLp M K (by linarith) hM.1
    (fun y ξ ↦ norm_mulVec_le_of_isSymmetricElliptic hK (hM.2 y) ξ) p E
  let q : ℝ≥0∞ := ENNReal.conjExponent p
  have hpq : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent hp.le
  have hgrad_cont : Continuous (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
    (InnerProductSpace.toDual ℝ _).symm.continuous.comp (φ.contDiff.continuous_fderiv (by simp))
  have hgrad_cpt : HasCompactSupport (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) := by
    refine HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦ ?_
    by_contra hx'
    have hzero : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 x] 0 := by
      have hopen : IsOpen (tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ))ᶜ :=
        (isClosed_tsupport (φ : EuclideanSpace ℝ (Fin d) → ℝ)).isOpen_compl
      filter_upwards [hopen.mem_nhds hx'] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    exact hx (by rw [gradient, hzero.fderiv_eq]; simp)
  have hgrad_memq : MemLp (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) q volume :=
    hgrad_cont.memLp_of_hasCompactSupport hgrad_cpt
  have hint_inner : ∀ G : Lp (EuclideanSpace ℝ (Fin d)) p volume,
      Integrable (fun x ↦ ⟪G x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) volume := by
    intro G; rw [← memLp_one_iff_integrable]
    have h := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (f := (G : _ → _)) (g := ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ))
      (p := p) (q := q) (fun a b : EuclideanSpace ℝ (Fin d) ↦ ⟪a, b⟫_ℝ) 1 continuous_inner
      (ae_of_all _ fun x ↦ by
        rw [NNReal.coe_one, one_mul]
        exact norm_inner_le_norm (𝕜 := ℝ) (G x) (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x))
      zero_lt_one
    simp only [ENNReal.coe_one, one_mul] at h
    exact (memLp_iff_eLpNorm_of_pos zero_lt_one).2
      (h.trans_lt (ENNReal.mul_lt_top (Lp.memLp G).eLpNorm_lt_top hgrad_memq.eLpNorm_lt_top))
  have hME_eq :
      ∫ x : EuclideanSpace ℝ (Fin d), ⟪ME x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ =
        ∫ x : EuclideanSpace ℝ (Fin d),
          (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x).ofLp ⬝ᵥ
            (M x *ᵥ (TauCeti.W1p.gradient u x).ofLp) := by
    refine integral_congr_ae ?_
    filter_upwards [matrixMulLp_coeFn M K (by linarith) hM.1
        (fun y ξ ↦ norm_mulVec_le_of_isSymmetricElliptic hK (hM.2 y) ξ) p E,
      w1pGradientLp_ae_eq u] with x h₁ h₂
    rw [h₁, h₂, EuclideanSpace.inner_eq_star_dotProduct]; simp
  have hsub_ae : (fun x ↦ ⟪(ME - F) x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ) =ᵐ[volume]
      fun x ↦ ⟪ME x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ -
        ⟪F x, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) x⟫_ℝ := by
    filter_upwards [Lp.coeFn_sub ME F] with x hx; rw [hx, Pi.sub_apply, inner_sub_left]
  rw [integral_congr_ae hsub_ae, integral_sub (hint_inner ME) (hint_inner F), hME_eq, hu φ,
    sub_self]

private theorem higherIntegrability_of_opNorm_rieszReflectionLp_lt (d : ℕ) (hd : 2 ≤ d)
    {K : ℝ} (hK : 1 < K) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hT : ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ < (K + 1) / (K - 1))
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (F : Lp (EuclideanSpace ℝ (Fin d)) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2)
    (hM : IsSymmetricUniformlyElliptic K M)
    (hFp : MemLp (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume)
    (hu : IsWeakDivSolution M F u) :
    MemLp (TauCeti.W1p.gradient u :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume ∧
      (eLpNorm (TauCeti.W1p.gradient u :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume).toReal ≤
        (K * (1 + ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖) /
          ((K + 1) - (K - 1) * ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖)) *
          (eLpNorm (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume).toReal := by
  let Tp := MeasureTheory.rieszReflectionLp d hd p hp hp_top
  let T₂ := MeasureTheory.rieszReflectionLp d hd 2 (by norm_num) ENNReal.ofNat_ne_top
  let k : ℝ := (K - 1) / (K + 1)
  have hKpos : 0 < K := by linarith
  have hKm1 : 0 < K - 1 := by linarith
  have hKp1 : 0 < K + 1 := by linarith
  have hk_nn : 0 ≤ k := div_nonneg hKm1.le hKp1.le
  have hk_lt_one : k < 1 := by dsimp only [k]; rw [div_lt_one hKp1]; linarith
  have hq_lt_one : ‖Tp‖ * k < 1 := by
    dsimp only [k]; rw [← mul_div_assoc, div_lt_one hKp1]; exact (lt_div_iff₀ hKm1).1 hT
  have hq_nn : 0 ≤ ‖Tp‖ * k := mul_nonneg (norm_nonneg _) hk_nn
  have hdenom_pos : 0 < (K + 1) - (K - 1) * ‖Tp‖ := by
    have := (lt_div_iff₀ hKm1).1 hT; linarith
  have hC_eq : (K / (K + 1)) * ((1 + ‖Tp‖) / (1 - ‖Tp‖ * k)) =
      K * (1 + ‖Tp‖) / ((K + 1) - (K - 1) * ‖Tp‖) := by
    have h1q : 1 - ‖Tp‖ * k ≠ 0 := by linarith
    dsimp only [k]; field_simp [hKp1.ne', hdenom_pos.ne', h1q]
  let E₂ := w1pGradientLp u
  let ME₂ := matrixMulLp M K hKpos.le hM.1
    (fun x ξ ↦ norm_mulVec_le_of_isSymmetricElliptic hK (hM.2 x) ξ) 2 E₂
  let B₂ := ME₂ - F
  let A₂ := matrixMulLp (fun x ↦ cayleyElliptic (M x)) k hk_nn
    (measurable_cayleyElliptic hM.1)
    (fun x w ↦ (hM.2 x).norm_cayleyElliptic_mulVec_le hK w) 2
  let Ap := matrixMulLp (fun x ↦ cayleyElliptic (M x)) k hk_nn
    (measurable_cayleyElliptic hM.1)
    (fun x w ↦ (hM.2 x).norm_cayleyElliptic_mulVec_le hK w) p
  let W₂ := ME₂ + E₂
  have hA₂W₂ : A₂ W₂ = ME₂ - E₂ := by
    apply Lp.ext
    filter_upwards [matrixMulLp_coeFn (fun x ↦ cayleyElliptic (M x)) k hk_nn
        (measurable_cayleyElliptic hM.1)
        (fun x w ↦ (hM.2 x).norm_cayleyElliptic_mulVec_le hK w) 2 W₂,
      Lp.coeFn_add ME₂ E₂, Lp.coeFn_sub ME₂ E₂,
      matrixMulLp_coeFn M K hKpos.le hM.1
        (fun x ξ ↦ norm_mulVec_le_of_isSymmetricElliptic hK (hM.2 x) ξ) 2 E₂]
      with x h₁ h₂ h₃ h₄
    rw [h₁, h₃, Pi.sub_apply, h₂, Pi.add_apply, h₄]
    exact cayleyElliptic_mulVec_add_self hK (hM.2 x) (E₂ x)
  have hTB₂ : T₂ B₂ = B₂ :=
    rieszReflectionLp_eq_self_of_weakDivZero d hd 2 (by norm_num) ENNReal.ofNat_ne_top B₂
      (weakDivZero_of_isWeakDivSolution hK (by norm_num) hM hu)
  have hTE₂ : T₂ E₂ = -E₂ :=
    rieszReflectionLp_gradient_eq_neg d hd 2 (by norm_num) ENNReal.ofNat_ne_top u
  let L₂ := T₂.comp A₂
  let Lp_op := Tp.comp Ap
  let G₂ := F - T₂ F
  have hW₂_eq : W₂ = L₂ W₂ + G₂ := by
    have h1 : W₂ - F = B₂ + E₂ := by dsimp only [W₂, B₂]; abel
    have h2 : B₂ - E₂ = A₂ W₂ - F := by rw [hA₂W₂]; dsimp only [B₂]; abel
    have h3 : W₂ - F = T₂ (A₂ W₂ - F) := by
      rw [h1, ← h2, map_sub, hTB₂, hTE₂, sub_neg_eq_add]
    rw [map_sub] at h3
    calc
      W₂ = (W₂ - F) + F := by abel
      _ = (T₂ (A₂ W₂) - T₂ F) + F := by rw [h3]
      _ = L₂ W₂ + G₂ := by dsimp only [L₂, G₂, ContinuousLinearMap.comp_apply]; abel
  have hL₂_norm : ‖L₂‖ ≤ k := by
    calc
      ‖L₂‖ ≤ ‖T₂‖ * ‖A₂‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = 1 * ‖A₂‖ := by
            rw [MeasureTheory.opNorm_rieszReflectionLp_two d hd (by norm_num) ENNReal.ofNat_ne_top]
      _ = ‖A₂‖ := one_mul _
      _ ≤ k := opNorm_matrixMulLp_le _ k hk_nn _ _ 2
  have hS₂_tendsto : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (L₂ ^ n) G₂) atTop (𝓝 W₂) :=
    tendsto_neumann_sum L₂ hk_nn hk_lt_one hL₂_norm hW₂_eq
  let Fp := hFp.toLp F
  let Gp := Fp - Tp Fp
  have hLp_norm : ‖Lp_op‖ ≤ ‖Tp‖ * k :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (opNorm_matrixMulLp_le _ k hk_nn _ _ p) (norm_nonneg _))
  obtain ⟨Wp, hSp_tendsto, hWp_le⟩ := exists_neumann_limit Lp_op hq_nn hq_lt_one hLp_norm Gp
  have hWp_norm : ‖Wp‖ ≤ ((1 + ‖Tp‖) / (1 - ‖Tp‖ * k)) * ‖Fp‖ := by
    have hGp : ‖Gp‖ ≤ (1 + ‖Tp‖) * ‖Fp‖ := by
      calc
        ‖Fp - Tp Fp‖ ≤ ‖Fp‖ + ‖Tp Fp‖ := norm_sub_le _ _
        _ ≤ ‖Fp‖ + ‖Tp‖ * ‖Fp‖ := by gcongr; exact ContinuousLinearMap.le_opNorm Tp Fp
        _ = (1 + ‖Tp‖) * ‖Fp‖ := by ring
    calc
      ‖Wp‖ ≤ (1 - ‖Tp‖ * k)⁻¹ * ‖Gp‖ := hWp_le
      _ ≤ (1 - ‖Tp‖ * k)⁻¹ * ((1 + ‖Tp‖) * ‖Fp‖) :=
            mul_le_mul_of_nonneg_left hGp (inv_nonneg.2 (by linarith))
      _ = ((1 + ‖Tp‖) / (1 - ‖Tp‖ * k)) * ‖Fp‖ := by ring
  have hterm_ae : ∀ n : ℕ,
      ((Lp_op ^ n) Gp : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
        (L₂ ^ n) G₂ := by
    intro n
    induction n with
    | zero =>
      rw [clm_pow_zero_apply, clm_pow_zero_apply]
      filter_upwards [Lp.coeFn_sub Fp (Tp Fp), Lp.coeFn_sub F (T₂ F), hFp.coeFn_toLp,
        MeasureTheory.rieszReflectionLp_apply_of_memLp d hd p hp hp_top F hFp]
        with x h₁ h₂ h₃ h₄
      rw [h₁, h₂, Pi.sub_apply, Pi.sub_apply, h₃, h₄]
    | succ n ih =>
      rw [clm_pow_succ'_apply, clm_pow_succ'_apply]
      dsimp only [Lp_op, L₂, ContinuousLinearMap.comp_apply]
      have hA_ae :
          (Ap ((Lp_op ^ n) Gp) : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
            A₂ ((L₂ ^ n) G₂) := by
        filter_upwards [matrixMulLp_coeFn (fun x ↦ cayleyElliptic (M x)) k hk_nn
            (measurable_cayleyElliptic hM.1)
            (fun x w ↦ (hM.2 x).norm_cayleyElliptic_mulVec_le hK w) p ((Lp_op ^ n) Gp),
          matrixMulLp_coeFn (fun x ↦ cayleyElliptic (M x)) k hk_nn
            (measurable_cayleyElliptic hM.1)
            (fun x w ↦ (hM.2 x).norm_cayleyElliptic_mulVec_le hK w) 2 ((L₂ ^ n) G₂), ih]
          with x h₁ h₂ h₃
        rw [h₁, h₂, h₃]
      have hA₂_memp : MemLp (A₂ ((L₂ ^ n) G₂) :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume :=
        (Lp.memLp (Ap ((Lp_op ^ n) Gp))).ae_eq hA_ae
      have hT := MeasureTheory.rieszReflectionLp_apply_of_memLp d hd p hp hp_top
        (A₂ ((L₂ ^ n) G₂)) hA₂_memp
      rwa [Lp.ext (hA₂_memp.coeFn_toLp.trans hA_ae.symm)] at hT
  have hS_ae : ∀ N : ℕ,
      ((∑ n ∈ Finset.range N, (Lp_op ^ n) Gp : Lp (EuclideanSpace ℝ (Fin d)) p volume) :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      (∑ n ∈ Finset.range N, (L₂ ^ n) G₂ : Lp (EuclideanSpace ℝ (Fin d)) 2 volume) := by
    intro N
    filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range N) (fun n ↦ (Lp_op ^ n) Gp),
      Lp.coeFn_fun_finsetSum (Finset.range N) (fun n ↦ (L₂ ^ n) G₂),
      ae_all_iff.2 hterm_ae] with x h₁ h₂ h₃
    rw [h₁, h₂]; exact Finset.sum_congr rfl fun n _ ↦ h₃ n
  have hW₂_eq_Wp : (W₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume] Wp := by
    obtain ⟨φ, hφ_mono, hφ_ae⟩ :=
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp hS₂_tendsto).exists_seq_tendsto_ae
    obtain ⟨ψ, hψ_mono, hψ_ae⟩ :=
      (MeasureTheory.tendstoInMeasure_of_tendsto_Lp
        (hSp_tendsto.comp hφ_mono.tendsto_atTop)).exists_seq_tendsto_ae
    filter_upwards [hφ_ae, hψ_ae, ae_all_iff.2 hS_ae] with x h₁ h₂ h₃
    exact tendsto_nhds_unique (h₁.comp hψ_mono.tendsto_atTop) (h₂.congr fun j ↦ h₃ (φ (ψ j)))
  have hE₂_eq : (TauCeti.W1p.gradient u :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume]
      fun x ↦ (WithLp.toLp 2 ((M x + 1)⁻¹ *ᵥ Wp x) : EuclideanSpace ℝ (Fin d)) := by
    filter_upwards [w1pGradientLp_ae_eq u, hW₂_eq_Wp, Lp.coeFn_add ME₂ E₂,
      matrixMulLp_coeFn M K hKpos.le hM.1
        (fun x ξ ↦ norm_mulVec_le_of_isSymmetricElliptic hK (hM.2 x) ξ) 2 E₂]
      with x h₁ h₂ h₃ h₄
    rw [← h₁, ← h₂, h₃, Pi.add_apply, h₄]
    exact (inv_add_one_mulVec_add_self hK (hM.2 x) (E₂ x)).symm
  refine ⟨(memLp_matrixMul (measurable_inv_add_one hM.1)
    (fun x w ↦ (hM.2 x).norm_inv_add_one_mulVec_le hK w) (Lp.memLp Wp)).ae_eq hE₂_eq.symm, ?_⟩
  have he_le : eLpNorm (TauCeti.W1p.gradient u :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume ≤
      ENNReal.ofReal (K / (K + 1)) * eLpNorm Wp p volume :=
    (eLpNorm_congr_ae hE₂_eq).trans_le
      (eLpNorm_matrixMul_le (div_nonneg hKpos.le hKp1.le) (measurable_inv_add_one hM.1)
        (fun x w ↦ (hM.2 x).norm_inv_add_one_mulVec_le hK w) (Lp.aestronglyMeasurable Wp))
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top Wp)) he_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hKpos.le hKp1.le),
    ← Lp.norm_def] at hreal
  have hFp_norm : ‖Fp‖ = (eLpNorm (F :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hFp.coeFn_toLp]
  calc
    (eLpNorm (TauCeti.W1p.gradient u :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume).toReal
        ≤ (K / (K + 1)) * ‖Wp‖ := hreal
    _ ≤ (K / (K + 1)) * (((1 + ‖Tp‖) / (1 - ‖Tp‖ * k)) * ‖Fp‖) := by gcongr
    _ = (K * (1 + ‖Tp‖) / ((K + 1) - (K - 1) * ‖Tp‖)) * (eLpNorm (F :
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) p volume).toReal := by
          rw [← mul_assoc, hC_eq, hFp_norm]

/-- **Iwaniec--Sbordone Meyers regularity theorem**: for $d \ge 2$, $K > 1$, and $1 < p < \infty$,
if the $L^p$ operator norm of the Riesz reflection satisfies
$\|\mathbf{T}\|_{L^p(\mathbb{R}^d, \mathbb{R}^d)} < \frac{K + 1}{K - 1}$, then $p$ is a Meyers
exponent for $(d, K)$ (both the a priori $L^p$ gradient estimate and $L^2 \to L^p$ higher
integrability hold with a uniform constant). -/
theorem isMeyersExponent_of_opNorm_rieszReflectionLp_lt (d : ℕ) (hd : 2 ≤ d)
    {K : ℝ} (hK : 1 < K) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hp_top : p ≠ ∞)
    (hT : ‖MeasureTheory.rieszReflectionLp d hd p hp hp_top‖ < (K + 1) / (K - 1)) :
    IsMeyersExponent d K p := by
  let Tp := MeasureTheory.rieszReflectionLp d hd p hp hp_top
  let k : ℝ := (K - 1) / (K + 1)
  have hKpos : 0 < K := by linarith
  have hKm1 : 0 < K - 1 := by linarith
  have hKp1 : 0 < K + 1 := by linarith
  have hk_nn : 0 ≤ k := div_nonneg hKm1.le hKp1.le
  have hq_lt_one : ‖Tp‖ * k < 1 := by
    dsimp only [k]; rw [← mul_div_assoc, div_lt_one hKp1]; exact (lt_div_iff₀ hKm1).1 hT
  have hdenom_pos : 0 < (K + 1) - (K - 1) * ‖Tp‖ := by
    have := (lt_div_iff₀ hKm1).1 hT; linarith
  let C : ℝ := K * (1 + ‖Tp‖) / ((K + 1) - (K - 1) * ‖Tp‖)
  have hC_pos : 0 < C :=
    div_pos (mul_pos hKpos (by linarith [norm_nonneg Tp])) hdenom_pos
  have hC_eq : (K / (K + 1)) * ((1 + ‖Tp‖) / (1 - ‖Tp‖ * k)) = C := by
    have h1q : 1 - ‖Tp‖ * k ≠ 0 := by linarith
    dsimp only [C, k]; field_simp [hKp1.ne', hdenom_pos.ne', h1q]
  refine ⟨hK.le, C, hC_pos, ?_, fun M F u hM hFp hu ↦
    higherIntegrability_of_opNorm_rieszReflectionLp_lt d hd hK p hp hp_top hT M F u hM hFp hu⟩
  intro M F u hM hu
  let E := w1pGradientLp u
  let ME := matrixMulLp M K hKpos.le hM.1
    (fun x ξ ↦ norm_mulVec_le_of_isSymmetricElliptic hK (hM.2 x) ξ) p E
  let B := ME - F
  have hT_sub : Tp (B - E) = B + E := by
    rw [map_sub, rieszReflectionLp_eq_self_of_weakDivZero d hd p hp hp_top B
        (weakDivZero_of_isWeakDivSolution hK hp hM hu),
      rieszReflectionLp_gradient_eq_neg d hd p hp hp_top u, sub_neg_eq_add]
  have hME_sub_le : ‖ME - E‖ ≤ k * ‖ME + E‖ := by
    have he : eLpNorm (ME - E) p volume ≤ ENNReal.ofReal k * eLpNorm (ME + E) p volume := by
      refine (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) (g := k • (ME + E : _ → _)) ?_).trans ?_
      · filter_upwards [Lp.coeFn_sub ME E, Lp.coeFn_add ME E,
          matrixMulLp_coeFn M K hKpos.le hM.1
            (fun x ξ ↦ norm_mulVec_le_of_isSymmetricElliptic hK (hM.2 x) ξ) p E]
          with x hsub hadd hME
        rw [hsub, Pi.sub_apply, Pi.smul_apply, hadd, Pi.add_apply, hME, norm_smul,
          Real.norm_of_nonneg hk_nn]
        exact (hM.2 x).norm_mulVec_sub_le hK (E x)
      · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hk_nn]
    rw [Lp.norm_def, Lp.norm_def]
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) he
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hk_nn] at hreal
  have hE_le : ‖E‖ ≤ (K / (K + 1)) * ‖ME + E‖ := by
    have he : eLpNorm E p volume ≤ ENNReal.ofReal (K / (K + 1)) * eLpNorm (ME + E) p volume := by
      refine (eLpNorm_mono_ae (Lp.aestronglyMeasurable _)
        (g := (K / (K + 1)) • (ME + E : _ → _)) ?_).trans ?_
      · filter_upwards [Lp.coeFn_add ME E,
          matrixMulLp_coeFn M K hKpos.le hM.1
            (fun x ξ ↦ norm_mulVec_le_of_isSymmetricElliptic hK (hM.2 x) ξ) p E]
          with x hadd hME
        rw [Pi.smul_apply, hadd, Pi.add_apply, hME, norm_smul,
          Real.norm_of_nonneg (div_nonneg hKpos.le hKp1.le)]
        exact (hM.2 x).norm_le_mul_norm_add hK (E x)
      · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (div_nonneg hKpos.le hKp1.le)]
    rw [Lp.norm_def, Lp.norm_def]
    have hreal := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top _)) he
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg hKpos.le hKp1.le)] at hreal
  have hmain : ‖ME + E‖ - ‖F‖ ≤ ‖Tp‖ * (k * ‖ME + E‖ + ‖F‖) := by
    have hBE_add : B + E = (ME + E) - F := by dsimp only [B]; abel
    have hBE_sub : B - E = (ME - E) - F := by dsimp only [B]; abel
    calc
      ‖ME + E‖ - ‖F‖ ≤ ‖(ME + E) - F‖ := norm_sub_norm_le _ _
      _ = ‖B + E‖ := by rw [hBE_add]
      _ = ‖Tp (B - E)‖ := by rw [hT_sub]
      _ ≤ ‖Tp‖ * ‖B - E‖ := ContinuousLinearMap.le_opNorm Tp _
      _ = ‖Tp‖ * ‖(ME - E) - F‖ := by rw [hBE_sub]
      _ ≤ ‖Tp‖ * (‖ME - E‖ + ‖F‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖Tp‖ * (k * ‖ME + E‖ + ‖F‖) := by gcongr
  have hW_le : ‖ME + E‖ ≤ ((1 + ‖Tp‖) / (1 - ‖Tp‖ * k)) * ‖F‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]; nlinarith
  rw [← norm_w1pGradientLp]
  calc
    ‖E‖ ≤ (K / (K + 1)) * ‖ME + E‖ := hE_le
    _ ≤ (K / (K + 1)) * (((1 + ‖Tp‖) / (1 - ‖Tp‖ * k)) * ‖F‖) := by gcongr
    _ = C * ‖F‖ := by rw [← mul_assoc, hC_eq]

/-! ### Non-vacuity witness -/

/-- **Non-vacuity**: for every dimension $d \ge 2$, ellipticity ratio $K > 1$, and exponent
$1 \le p \le \infty$, there exist a genuinely anisotropic symmetric uniformly $K$-elliptic
coefficient field $M$, a nonzero right-hand side $F \in L^p(\mathbb{R}^d, \mathbb{R}^d)$, and a
weak solution $u \in W^{1,p}(\mathbb{R}^d)$ with $\nabla u \neq 0$ satisfying
`IsWeakDivSolution M F u`. -/
theorem exists_nontrivial_weakDivSolution (d : ℕ) (hd : 2 ≤ d)
    {K : ℝ} (hK : 1 < K) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
      (F : Lp (EuclideanSpace ℝ (Fin d)) p (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (u : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (⊤ : Opens (EuclideanSpace ℝ (Fin d))) p),
      IsSymmetricUniformlyElliptic K M ∧ F ≠ 0 ∧ TauCeti.W1p.gradient u ≠ 0 ∧
        IsWeakDivSolution M F u := by
  have hKpos : 0 < K := by linarith
  have hKinv_le_K : K⁻¹ ≤ K := (inv_le_one_of_one_le₀ hK.le).trans hK.le
  let M₀ : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.diagonal fun i : Fin d ↦ if i.val = 0 then K else K⁻¹
  let M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ := fun _ ↦ M₀
  have hM : IsSymmetricUniformlyElliptic K M := by
    refine ⟨measurable_const, fun _ ↦ (isSymmetricElliptic_iff K M₀).2
      ⟨hK.le, Matrix.isSymm_diagonal _, fun ξ ↦ ?_⟩⟩
    have hquad : ξ ⬝ᵥ (M₀ *ᵥ ξ) =
        ∑ i : Fin d, (if i.val = 0 then K else K⁻¹) * (ξ i) ^ 2 := by
      simp only [M₀, Matrix.mulVec_diagonal, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hnorm : ‖ξ‖ ^ 2 = ∑ i : Fin d, (ξ i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs]
    rw [hquad, hnorm, Finset.mul_sum, Finset.mul_sum]
    constructor
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs
      · exact mul_le_mul_of_nonneg_right hKinv_le_K (sq_nonneg _)
      · exact le_rfl
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      split_ifs
      · exact le_rfl
      · exact mul_le_mul_of_nonneg_right hKinv_le_K (sq_nonneg _)
  let ρ : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) :=
    TestFunction.mk ρ ρ.contDiff ρ.hasCompactSupport (Set.subset_univ _)
  let u := TauCeti.W1p.ofTestFunctionₗ (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ p φ
  let F := matrixMulLp M K hKpos.le hM.1
    (fun x ξ ↦ norm_mulVec_le_of_isSymmetricElliptic hK (hM.2 x) ξ) p (w1pGradientLp u)
  have hgrad_ne : TauCeti.W1p.gradient u ≠ 0 := by
    intro hzero
    have hae0 : (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) =ᵐ[volume] 0 := by
      have h1 := TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := p) φ
      have h0 : (TauCeti.W1p.gradient u :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume] 0 := by
        rw [hzero]
        have hz := Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) p
          (volume.restrict ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) :
            Set (EuclideanSpace ℝ (Fin d))))
        simpa only [Opens.coe_top, Measure.restrict_univ] using hz
      exact h1.symm.trans h0
    have hgrad_cont : Continuous (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ)) :=
      (InnerProductSpace.toDual ℝ _).symm.continuous.comp (φ.contDiff.continuous_fderiv (by simp))
    have hgrad_eq0 : ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) = 0 :=
      (hgrad_cont.ae_eq_iff_eq volume continuous_const).1 hae0
    have hfderiv0 : ∀ x, fderiv ℝ (ρ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := fun x ↦ by
      have hx : ∇ (ρ : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := congrFun hgrad_eq0 x
      rw [gradient] at hx
      exact (InnerProductSpace.toDual ℝ _).symm.injective (by simpa using hx)
    have hconst : ∀ x, (ρ : EuclideanSpace ℝ (Fin d) → ℝ) x = ρ 0 := fun x ↦
      is_const_of_fderiv_eq_zero ((ρ.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp))
        hfderiv0 x 0
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
    have h2e₀ : (ρ : EuclideanSpace ℝ (Fin d) → ℝ) ((2 : ℝ) • e₀) = 0 := by
      refine ρ.zero_of_le_dist ?_
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      simp [ρ, he₀]
    have h01 : (ρ : EuclideanSpace ℝ (Fin d) → ℝ) 0 = 1 := ρ.one_of_mem_closedBall (by simp [ρ])
    have hcontra := hconst ((2 : ℝ) • e₀)
    rw [h2e₀, h01] at hcontra; norm_num at hcontra
  have hF_ne : F ≠ 0 := by
    intro hF0
    have hE0 : w1pGradientLp u = 0 := by
      apply Lp.ext
      have hF_ae : (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[volume] 0 := by
        rw [hF0]; exact Lp.coeFn_zero _ p volume
      filter_upwards [matrixMulLp_coeFn M K hKpos.le hM.1
          (fun x ξ ↦ norm_mulVec_le_of_isSymmetricElliptic hK (hM.2 x) ξ) p (w1pGradientLp u),
        hF_ae, Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) p volume] with x h₁ h₂ h₃
      rw [h₃, Pi.zero_apply]
      have hMx : (WithLp.toLp 2 (M x *ᵥ w1pGradientLp u x) : EuclideanSpace ℝ (Fin d)) = 0 :=
        h₁.symm.trans h₂
      have hquad := (((isSymmetricElliptic_iff K (M x)).1 (hM.2 x)).2.2 (w1pGradientLp u x)).1
      have hdot0 : (w1pGradientLp u x) ⬝ᵥ (M x *ᵥ w1pGradientLp u x) = 0 := by
        have hdot : (w1pGradientLp u x) ⬝ᵥ (M x *ᵥ w1pGradientLp u x) =
            ⟪(WithLp.toLp 2 (M x *ᵥ w1pGradientLp u x) : EuclideanSpace ℝ (Fin d)),
              w1pGradientLp u x⟫_ℝ := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]; simp
        rw [hdot, hMx, inner_zero_left]
      rw [hdot0] at hquad
      have hsq0 : ‖w1pGradientLp u x‖ ^ 2 ≤ 0 := by
        nlinarith [inv_pos.2 hKpos, sq_nonneg ‖w1pGradientLp u x‖]
      exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg (w1pGradientLp u x)])
    exact hgrad_ne (norm_eq_zero.1 (by rw [← norm_w1pGradientLp, hE0, norm_zero]))
  have hsol : IsWeakDivSolution M F u := by
    rw [isWeakDivSolution_def]
    intro ψ
    refine integral_congr_ae ?_
    filter_upwards [matrixMulLp_coeFn M K hKpos.le hM.1
        (fun x ξ ↦ norm_mulVec_le_of_isSymmetricElliptic hK (hM.2 x) ξ) p (w1pGradientLp u),
      w1pGradientLp_ae_eq u] with x h₁ h₂
    rw [h₁, h₂, EuclideanSpace.inner_eq_star_dotProduct]; simp
  exact ⟨M, F, u, hM, hF_ne, hgrad_ne, hsol⟩

end EllipticPDE
