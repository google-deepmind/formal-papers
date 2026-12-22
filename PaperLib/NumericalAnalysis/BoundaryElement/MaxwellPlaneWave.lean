module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Skew-Symmetric Surface Pairing and Time-Harmonic Maxwell Plane Waves

This module develops the complex bilinear dot product on $\mathbb{C}^3$, scalar and vector triple
product identities, the skew-symmetric tangential surface pairing
$\langle g, f \rangle_{\times, \sigma}$ with its linearity and skew-symmetry laws, and
time-harmonic electromagnetic plane-wave solutions of Maxwell's equations together with their
static extractions and uniform low-frequency bounds.

## Main declarations

* `BoundaryElement.dotVec3C`, `BoundaryElement.skewSurfacePairing`,
  `BoundaryElement.dotVec3C_crossVec3C_anticomm`,
  `BoundaryElement.skewSurfacePairing_anticomm`,
  `BoundaryElement.skewSurfacePairing_add_left`,
  `BoundaryElement.skewSurfacePairing_sub_left`,
  `BoundaryElement.skewSurfacePairing_neg_left`,
  `BoundaryElement.skewSurfacePairing_smul_left`,
  `BoundaryElement.skewSurfacePairing_add_right`,
  `BoundaryElement.skewSurfacePairing_sub_right`,
  `BoundaryElement.skewSurfacePairing_smul_right`,
  `BoundaryElement.dotVec3C_crossVec3C_crossVec3C`,
  `BoundaryElement.crossVec3C_crossVec3C_of_orthogonal`.
* `BoundaryElement.waveSpeed`, `BoundaryElement.wavenumber`,
  `BoundaryElement.c_mul_wavenumber`,
  `BoundaryElement.planeWaveE`, `BoundaryElement.planeWaveH`,
  `BoundaryElement.extractedPlaneWaveE`, `BoundaryElement.extractedPlaneWaveH`,
  `BoundaryElement.classicalCurlVec3C_planeWaveE`,
  `BoundaryElement.classicalCurlVec3C_planeWaveH`,
  `BoundaryElement.classicalDivVec3C_planeWaveE`,
  `BoundaryElement.classicalDivVec3C_planeWaveH`,
  `BoundaryElement.linearScalarPotential`,
  `BoundaryElement.classicalGradScalar3C_linearScalarPotential`,
  `BoundaryElement.norm_extractedPlaneWaveE_le`,
  `BoundaryElement.norm_extractedPlaneWaveH_le`,
  `BoundaryElement.isBigO_extractedPlaneWaveE`,
  `BoundaryElement.isBigO_extractedPlaneWaveH`.

## References

* Chien V. Le, Kristof Cools, *Suppressing Low-Frequency Cancellation Errors in Far-Field
  Computation with the MFIE, Müller, and Multitrace Müller Integral Equations*, arXiv:2608.08314
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace BoundaryElement

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### Complex Bilinear Dot Product and Skew-Symmetric Surface Pairing -/

section SurfacePairing

/-- Complex bilinear dot product $u \cdot v = \sum_{j=0}^2 u_j v_j$ on `Vec3C`. -/
def dotVec3C (u v : Vec3C) : ℂ :=
  ∑ j : Fin 3, u j * v j

/-- Definitional sum expansion of `dotVec3C`. -/
lemma dotVec3C_def (u v : Vec3C) : dotVec3C u v = ∑ j : Fin 3, u j * v j := by rfl

/-- Left zero annihilation $0 \cdot v = 0$ for `dotVec3C`. -/
@[simp, grind =]
lemma dotVec3C_zero_left (v : Vec3C) : dotVec3C 0 v = 0 := by
  simp [dotVec3C_def]

/-- Right zero annihilation $u \cdot 0 = 0$ for `dotVec3C`. -/
@[simp, grind =]
lemma dotVec3C_zero_right (u : Vec3C) : dotVec3C u 0 = 0 := by
  simp [dotVec3C_def]

/-- Symmetry $u \cdot v = v \cdot u$ of the complex bilinear dot product. -/
lemma dotVec3C_comm (u v : Vec3C) : dotVec3C u v = dotVec3C v u := by
  simp only [dotVec3C_def, mul_comm]

/-- Left additivity $(u + v) \cdot w = u \cdot w + v \cdot w$ of `dotVec3C`. -/
lemma dotVec3C_add_left (u v w : Vec3C) :
    dotVec3C (u + v) w = dotVec3C u w + dotVec3C v w := by
  simp [dotVec3C_def, add_mul, Finset.sum_add_distrib]

/-- Right additivity $u \cdot (v + w) = u \cdot v + u \cdot w$ of `dotVec3C`. -/
lemma dotVec3C_add_right (u v w : Vec3C) :
    dotVec3C u (v + w) = dotVec3C u v + dotVec3C u w := by
  simp [dotVec3C_def, mul_add, Finset.sum_add_distrib]

/-- Left subtraction linearity $(u - v) \cdot w = u \cdot w - v \cdot w$ of `dotVec3C`. -/
lemma dotVec3C_sub_left (u v w : Vec3C) :
    dotVec3C (u - v) w = dotVec3C u w - dotVec3C v w := by
  simp [dotVec3C_def, sub_mul, Finset.sum_sub_distrib]

/-- Right subtraction linearity $u \cdot (v - w) = u \cdot v - u \cdot w$ of `dotVec3C`. -/
lemma dotVec3C_sub_right (u v w : Vec3C) :
    dotVec3C u (v - w) = dotVec3C u v - dotVec3C u w := by
  simp [dotVec3C_def, mul_sub, Finset.sum_sub_distrib]

/-- Left negation $(-u) \cdot v = -(u \cdot v)$ for `dotVec3C`. -/
@[simp]
lemma dotVec3C_neg_left (u v : Vec3C) : dotVec3C (-u) v = -dotVec3C u v := by
  simp [dotVec3C_def, Finset.sum_neg_distrib]

/-- Right negation $u \cdot (-v) = -(u \cdot v)$ for `dotVec3C`. -/
@[simp]
lemma dotVec3C_neg_right (u v : Vec3C) : dotVec3C u (-v) = -dotVec3C u v := by
  simp [dotVec3C_def, Finset.sum_neg_distrib]

/-- Left scalar linearity $(c u) \cdot v = c (u \cdot v)$ of `dotVec3C`. -/
@[simp]
lemma dotVec3C_smul_left (c : ℂ) (u v : Vec3C) : dotVec3C (c • u) v = c * dotVec3C u v := by
  simp [dotVec3C_def, mul_assoc, Finset.mul_sum]

/-- Right scalar linearity $u \cdot (c v) = c (u \cdot v)$ of `dotVec3C`. -/
@[simp]
lemma dotVec3C_smul_right (c : ℂ) (u v : Vec3C) : dotVec3C u (c • v) = c * dotVec3C u v := by
  rw [dotVec3C_comm, dotVec3C_smul_left, dotVec3C_comm]

/-- Compatibility of `dotVec3C` on real vectors with the real Euclidean inner product. -/
lemma dotVec3C_realToVec3C (a b : Euclid3) :
    dotVec3C (realToVec3C a) (realToVec3C b) = (inner ℝ a b : ℂ) := by
  simp [dotVec3C_def, PiLp.inner_apply, mul_comm]

/-- Self-pairing $n^{\mathbb{C}} \cdot n^{\mathbb{C}} = \|n\|_2^2$ on real vectors. -/
@[simp]
lemma dotVec3C_realToVec3C_self (n : Euclid3) :
    dotVec3C (realToVec3C n) (realToVec3C n) = ((‖n‖ ^ 2 : ℝ) : ℂ) := by
  rw [dotVec3C_realToVec3C, real_inner_self_eq_norm_sq]

/-- Cauchy--Schwarz bound $|u \cdot v| \le \|u\|_2 \|v\|_2$ for the complex bilinear dot
product. -/
lemma norm_dotVec3C_le (u v : Vec3C) : ‖dotVec3C u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hbar : dotVec3C u v = inner ℂ (WithLp.toLp 2 fun j ↦ star (u j)) v := by
    simp [dotVec3C_def, PiLp.inner_apply, mul_comm]
  have hnorm : ‖(WithLp.toLp 2 fun j ↦ star (u j) : Vec3C)‖ = ‖u‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by simp
  rw [hbar, ← hnorm]
  exact norm_inner_le_norm _ _

/-- Alternating symmetry $(w \times u) \cdot v = -(w \times v) \cdot u$ of the complex scalar
triple product. -/
theorem dotVec3C_crossVec3C_anticomm (w u v : Vec3C) :
    dotVec3C (crossVec3C w u) v = -dotVec3C (crossVec3C w v) u := by
  simp only [dotVec3C_def, Fin.sum_univ_three, crossVec3C_apply_zero, crossVec3C_apply_one,
    crossVec3C_apply_two]
  ring

/-- Orthogonality $u \cdot (u \times v) = 0$ of a vector to its cross product. -/
@[simp]
lemma dotVec3C_crossVec3C_self_left (u v : Vec3C) : dotVec3C u (crossVec3C u v) = 0 := by
  simp only [dotVec3C_def, Fin.sum_univ_three, crossVec3C_apply_zero, crossVec3C_apply_one,
    crossVec3C_apply_two]
  ring

/-- Vector Lagrange identity
$(w \times u) \cdot (w \times v) = (w \cdot w)(u \cdot v) - (w \cdot v)(u \cdot w)$ on
`Vec3C`. -/
theorem dotVec3C_crossVec3C_crossVec3C (w u v : Vec3C) :
    dotVec3C (crossVec3C w u) (crossVec3C w v) =
      dotVec3C w w * dotVec3C u v - dotVec3C w v * dotVec3C u w := by
  simp only [dotVec3C_def, Fin.sum_univ_three, crossVec3C_apply_zero, crossVec3C_apply_one,
    crossVec3C_apply_two]
  ring

/-- Tangential preservation $(n \times u) \cdot (n \times v) = u \cdot v$ when $\|n\|_2 = 1$ and
$n \cdot u = 0$. -/
theorem dotVec3C_crossVec3C_crossVec3C_of_orthogonal {n : Euclid3} {u v : Vec3C}
    (hn : ‖n‖ = 1) (hnu : dotVec3C (realToVec3C n) u = 0) :
    dotVec3C (crossVec3C (realToVec3C n) u) (crossVec3C (realToVec3C n) v) = dotVec3C u v := by
  rw [dotVec3C_crossVec3C_crossVec3C, dotVec3C_realToVec3C_self, hn,
    dotVec3C_comm u (realToVec3C n), hnu]
  simp

/-- Vector triple product identity $w \times (w \times u) = (w \cdot u) w - (w \cdot w) u$ on
`Vec3C`. -/
theorem crossVec3C_crossVec3C (w u : Vec3C) :
    crossVec3C w (crossVec3C w u) = dotVec3C w u • w - dotVec3C w w • u := by
  ext j
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, crossVec3C_apply_zero,
      crossVec3C_apply_one, crossVec3C_apply_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      dotVec3C_def, Fin.sum_univ_three] <;>
    ring

/-- Involution identity $n \times (n \times u) = -u$ for a unit normal $\|n\|_2 = 1$ and a
tangential vector $n \cdot u = 0$. -/
theorem crossVec3C_crossVec3C_of_orthogonal {n : Euclid3} {u : Vec3C}
    (hn : ‖n‖ = 1) (hnu : dotVec3C (realToVec3C n) u = 0) :
    crossVec3C (realToVec3C n) (crossVec3C (realToVec3C n) u) = -u := by
  rw [crossVec3C_crossVec3C, hnu, dotVec3C_realToVec3C_self, hn]
  simp

/-- Skew-symmetric tangential surface pairing
$\langle g, f \rangle_{\times, \sigma}
= \int_{\mathbb{R}^3} (n(x) \times g(x)) \cdot f(x)\,\mathrm{d}\sigma(x)$. -/
noncomputable def skewSurfacePairing (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g f : Euclid3 → Vec3C) : ℂ :=
  ∫ x, dotVec3C (crossVec3C (realToVec3C (n x)) (g x)) (f x) ∂σ

/-- Definitional integral representation of `skewSurfacePairing`. -/
lemma skewSurfacePairing_def (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g f : Euclid3 → Vec3C) :
    skewSurfacePairing σ n g f =
      ∫ x, dotVec3C (crossVec3C (realToVec3C (n x)) (g x)) (f x) ∂σ := by
  rfl

/-- Left zero annihilation $\langle 0, f \rangle_{\times, \sigma} = 0$ for
`skewSurfacePairing`. -/
@[simp, grind =]
lemma skewSurfacePairing_zero_left (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (f : Euclid3 → Vec3C) :
    skewSurfacePairing σ n 0 f = 0 := by
  simp [skewSurfacePairing_def]

/-- Right zero annihilation $\langle g, 0 \rangle_{\times, \sigma} = 0$ for
`skewSurfacePairing`. -/
@[simp, grind =]
lemma skewSurfacePairing_zero_right (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g : Euclid3 → Vec3C) :
    skewSurfacePairing σ n g 0 = 0 := by
  simp [skewSurfacePairing_def]

/-- Skew-symmetry
$\langle g, f \rangle_{\times, \sigma} = -\langle f, g \rangle_{\times, \sigma}$
of the tangential surface pairing. -/
theorem skewSurfacePairing_anticomm (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g f : Euclid3 → Vec3C) :
    skewSurfacePairing σ n g f = -skewSurfacePairing σ n f g := by
  simp only [skewSurfacePairing_def]
  rw [← integral_neg]
  congr 1
  ext x
  exact dotVec3C_crossVec3C_anticomm (realToVec3C (n x)) (g x) (f x)

/-- Right additivity
$\langle g, f_1 + f_2 \rangle_{\times, \sigma}
= \langle g, f_1 \rangle_{\times, \sigma} + \langle g, f_2 \rangle_{\times, \sigma}$
under $\sigma$-integrability of the pairing integrands. -/
theorem skewSurfacePairing_add_right {σ : Measure Euclid3} {n : Euclid3 → Euclid3}
    {g f₁ f₂ : Euclid3 → Vec3C}
    (hf₁ : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g x)) (f₁ x)) σ)
    (hf₂ : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g x)) (f₂ x)) σ) :
    skewSurfacePairing σ n g (fun x ↦ f₁ x + f₂ x) =
      skewSurfacePairing σ n g f₁ + skewSurfacePairing σ n g f₂ := by
  simp only [skewSurfacePairing_def, dotVec3C_add_right]
  exact integral_add hf₁ hf₂

/-- Right subtraction linearity
$\langle g, f_1 - f_2 \rangle_{\times, \sigma}
= \langle g, f_1 \rangle_{\times, \sigma} - \langle g, f_2 \rangle_{\times, \sigma}$
under $\sigma$-integrability of the pairing integrands. -/
theorem skewSurfacePairing_sub_right {σ : Measure Euclid3} {n : Euclid3 → Euclid3}
    {g f₁ f₂ : Euclid3 → Vec3C}
    (hf₁ : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g x)) (f₁ x)) σ)
    (hf₂ : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g x)) (f₂ x)) σ) :
    skewSurfacePairing σ n g (fun x ↦ f₁ x - f₂ x) =
      skewSurfacePairing σ n g f₁ - skewSurfacePairing σ n g f₂ := by
  simp only [skewSurfacePairing_def, dotVec3C_sub_right]
  exact integral_sub hf₁ hf₂

/-- Right negation $\langle g, -f \rangle_{\times, \sigma} = -\langle g, f \rangle_{\times, \sigma}$
for `skewSurfacePairing`. -/
theorem skewSurfacePairing_neg_right (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g f : Euclid3 → Vec3C) :
    skewSurfacePairing σ n g (fun x ↦ -f x) = -skewSurfacePairing σ n g f := by
  simp only [skewSurfacePairing_def, dotVec3C_neg_right, integral_neg]

/-- Right complex-scalar homogeneity
$\langle g, c f \rangle_{\times, \sigma} = c \langle g, f \rangle_{\times, \sigma}$
for `skewSurfacePairing`. -/
theorem skewSurfacePairing_smul_right (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g : Euclid3 → Vec3C) (c : ℂ) (f : Euclid3 → Vec3C) :
    skewSurfacePairing σ n g (fun x ↦ c • f x) = c * skewSurfacePairing σ n g f := by
  simp only [skewSurfacePairing_def, dotVec3C_smul_right, integral_const_mul]

/-- Left additivity
$\langle g_1 + g_2, f \rangle_{\times, \sigma}
= \langle g_1, f \rangle_{\times, \sigma} + \langle g_2, f \rangle_{\times, \sigma}$
under $\sigma$-integrability of the pairing integrands. -/
theorem skewSurfacePairing_add_left {σ : Measure Euclid3} {n : Euclid3 → Euclid3}
    {g₁ g₂ f : Euclid3 → Vec3C}
    (hg₁ : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g₁ x)) (f x)) σ)
    (hg₂ : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g₂ x)) (f x)) σ) :
    skewSurfacePairing σ n (fun x ↦ g₁ x + g₂ x) f =
      skewSurfacePairing σ n g₁ f + skewSurfacePairing σ n g₂ f := by
  have hf₁ : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (f x)) (g₁ x)) σ := by
    have hfun : (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (f x)) (g₁ x)) =
        fun x ↦ -dotVec3C (crossVec3C (realToVec3C (n x)) (g₁ x)) (f x) := by
      ext x
      exact dotVec3C_crossVec3C_anticomm (realToVec3C (n x)) (f x) (g₁ x)
    rw [hfun]
    exact hg₁.neg
  have hf₂ : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (f x)) (g₂ x)) σ := by
    have hfun : (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (f x)) (g₂ x)) =
        fun x ↦ -dotVec3C (crossVec3C (realToVec3C (n x)) (g₂ x)) (f x) := by
      ext x
      exact dotVec3C_crossVec3C_anticomm (realToVec3C (n x)) (f x) (g₂ x)
    rw [hfun]
    exact hg₂.neg
  rw [skewSurfacePairing_anticomm σ n (fun x ↦ g₁ x + g₂ x) f,
    skewSurfacePairing_add_right hf₁ hf₂,
    skewSurfacePairing_anticomm σ n g₁ f,
    skewSurfacePairing_anticomm σ n g₂ f]
  ring

/-- Left subtraction linearity
$\langle g_1 - g_2, f \rangle_{\times, \sigma}
= \langle g_1, f \rangle_{\times, \sigma} - \langle g_2, f \rangle_{\times, \sigma}$
under $\sigma$-integrability of the pairing integrands. -/
theorem skewSurfacePairing_sub_left {σ : Measure Euclid3} {n : Euclid3 → Euclid3}
    {g₁ g₂ f : Euclid3 → Vec3C}
    (hg₁ : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g₁ x)) (f x)) σ)
    (hg₂ : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g₂ x)) (f x)) σ) :
    skewSurfacePairing σ n (fun x ↦ g₁ x - g₂ x) f =
      skewSurfacePairing σ n g₁ f - skewSurfacePairing σ n g₂ f := by
  have hf₁ : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (f x)) (g₁ x)) σ := by
    have hfun : (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (f x)) (g₁ x)) =
        fun x ↦ -dotVec3C (crossVec3C (realToVec3C (n x)) (g₁ x)) (f x) := by
      ext x
      exact dotVec3C_crossVec3C_anticomm (realToVec3C (n x)) (f x) (g₁ x)
    rw [hfun]
    exact hg₁.neg
  have hf₂ : Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (f x)) (g₂ x)) σ := by
    have hfun : (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (f x)) (g₂ x)) =
        fun x ↦ -dotVec3C (crossVec3C (realToVec3C (n x)) (g₂ x)) (f x) := by
      ext x
      exact dotVec3C_crossVec3C_anticomm (realToVec3C (n x)) (f x) (g₂ x)
    rw [hfun]
    exact hg₂.neg
  rw [skewSurfacePairing_anticomm σ n (fun x ↦ g₁ x - g₂ x) f,
    skewSurfacePairing_sub_right hf₁ hf₂,
    skewSurfacePairing_anticomm σ n g₁ f,
    skewSurfacePairing_anticomm σ n g₂ f]
  ring

/-- Left negation $\langle -g, f \rangle_{\times, \sigma} = -\langle g, f \rangle_{\times, \sigma}$
for `skewSurfacePairing`. -/
theorem skewSurfacePairing_neg_left (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g f : Euclid3 → Vec3C) :
    skewSurfacePairing σ n (fun x ↦ -g x) f = -skewSurfacePairing σ n g f := by
  rw [skewSurfacePairing_anticomm σ n (fun x ↦ -g x) f, skewSurfacePairing_neg_right,
    skewSurfacePairing_anticomm σ n g f]

/-- Left complex-scalar homogeneity
$\langle c g, f \rangle_{\times, \sigma} = c \langle g, f \rangle_{\times, \sigma}$
for `skewSurfacePairing`. -/
theorem skewSurfacePairing_smul_left (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (c : ℂ) (g f : Euclid3 → Vec3C) :
    skewSurfacePairing σ n (fun x ↦ c • g x) f = c * skewSurfacePairing σ n g f := by
  rw [skewSurfacePairing_anticomm σ n (fun x ↦ c • g x) f, skewSurfacePairing_smul_right,
    skewSurfacePairing_anticomm σ n g f, mul_neg]

end SurfacePairing

/-! ### Time-Harmonic Plane Waves and Maxwell's Equations -/

section PlaneWave

private lemma norm_cexp_neg_I_sub_one_le (z : ℝ) :
    ‖Complex.exp (-Complex.I * (z : ℂ)) - 1‖ ≤ |z| := by
  have heq : -Complex.I * (z : ℂ) = ((-z : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.exp_mul_I, ← sq_le_sq₀ (norm_nonneg _) (abs_nonneg z), sq_abs]
  have hre : (Complex.cos ((-z : ℝ) : ℂ) + Complex.sin ((-z : ℝ) : ℂ) * Complex.I - 1) =
      ((Real.cos (-z) - 1 : ℝ) : ℂ) + ((Real.sin (-z) : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [hre, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have htrig : (Real.cos (-z) - 1) ^ 2 + Real.sin (-z) ^ 2 = 4 * Real.sin (z / 2) ^ 2 := by
    have hcos : Real.cos z = Real.cos (z / 2) ^ 2 - Real.sin (z / 2) ^ 2 := by
      have h2 : z = 2 * (z / 2) := by ring
      conv_lhs => rw [h2]
      exact Real.cos_two_mul' (z / 2)
    have hpyth := Real.sin_sq_add_cos_sq (z / 2)
    have hpythz := Real.sin_sq_add_cos_sq z
    rw [Real.cos_neg, Real.sin_neg, neg_sq]
    linarith
  rw [htrig]
  have hsin : |Real.sin (z / 2)| ≤ |z / 2| := Real.abs_sin_le_abs (x := z / 2)
  have hsq : Real.sin (z / 2) ^ 2 ≤ (z / 2) ^ 2 := by
    simpa only [sq_abs] using sq_le_sq.mpr hsin
  linarith

/-- Electromagnetic wave speed $c_0 = (\mu_0 \varepsilon_0)^{-1/2}$ for permeability $\mu_0$ and
permittivity $\varepsilon_0$. -/
noncomputable def waveSpeed (μ₀ ε₀ : ℝ) : ℝ :=
  (Real.sqrt (μ₀ * ε₀))⁻¹

/-- Definitional expansion of `waveSpeed`. -/
lemma waveSpeed_def (μ₀ ε₀ : ℝ) : waveSpeed μ₀ ε₀ = (Real.sqrt (μ₀ * ε₀))⁻¹ := by rfl

/-- Positivity of the wave speed for positive permeability and permittivity. -/
lemma waveSpeed_pos {μ₀ ε₀ : ℝ} (hμ : 0 < μ₀) (hε : 0 < ε₀) : 0 < waveSpeed μ₀ ε₀ := by
  rw [waveSpeed_def]
  positivity

/-- Real-power representation $c_0 = (\mu_0 \varepsilon_0)^{-1/2}$ for
$\mu_0, \varepsilon_0 \ge 0$. -/
lemma waveSpeed_eq_rpow {μ₀ ε₀ : ℝ} (hμ : 0 ≤ μ₀) (hε : 0 ≤ ε₀) :
    waveSpeed μ₀ ε₀ = (μ₀ * ε₀) ^ (-(1 / 2 : ℝ)) := by
  rw [waveSpeed_def, Real.rpow_neg (mul_nonneg hμ hε), ← Real.sqrt_eq_rpow]

/-- Electromagnetic wavenumber $\kappa_0 = \omega / c_0$. -/
noncomputable def wavenumber (μ₀ ε₀ ω : ℝ) : ℝ :=
  ω / waveSpeed μ₀ ε₀

/-- Definitional expansion of `wavenumber`. -/
lemma wavenumber_def (μ₀ ε₀ ω : ℝ) : wavenumber μ₀ ε₀ ω = ω / waveSpeed μ₀ ε₀ := by rfl

/-- At zero angular frequency, the wavenumber vanishes. -/
@[simp, grind =]
lemma wavenumber_zero (μ₀ ε₀ : ℝ) : wavenumber μ₀ ε₀ 0 = 0 := by
  simp [wavenumber_def]

/-- Equivalent form $\kappa_0 = \omega \sqrt{\mu_0 \varepsilon_0}$ of the wavenumber. -/
lemma wavenumber_eq_mul_sqrt (μ₀ ε₀ ω : ℝ) :
    wavenumber μ₀ ε₀ ω = ω * Real.sqrt (μ₀ * ε₀) := by
  rw [wavenumber_def, waveSpeed_def, div_inv_eq_mul]

/-- Dispersion identity $c_0 \kappa_0 = \omega$ for positive permeability $\mu_0 > 0$ and
permittivity $\varepsilon_0 > 0$. -/
@[simp]
theorem c_mul_wavenumber (μ₀ ε₀ ω : ℝ) (hμ : 0 < μ₀) (hε : 0 < ε₀) :
    waveSpeed μ₀ ε₀ * wavenumber μ₀ ε₀ ω = ω := by
  rw [wavenumber_def]
  exact mul_div_cancel₀ ω (waveSpeed_pos hμ hε).ne'

/-- Incident time-harmonic electric plane wave
$e^{\mathrm{inc}}(x) = p\, e^{-i\kappa_0 \hat{k}\cdot x}$. -/
noncomputable def planeWaveE (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C) (x : Euclid3) : Vec3C :=
  Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) • p

/-- Definitional expansion of `planeWaveE`. -/
lemma planeWaveE_def (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C) (x : Euclid3) :
    planeWaveE μ₀ ε₀ ω kHat p x =
      Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) • p := by
  rfl

/-- Incident time-harmonic magnetic plane wave
$h^{\mathrm{inc}}(x) = \sqrt{\varepsilon_0 / \mu_0} (\hat{k} \times p)
e^{-i\kappa_0 \hat{k}\cdot x}$. -/
noncomputable def planeWaveH (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C) (x : Euclid3) : Vec3C :=
  ((Real.sqrt (ε₀ / μ₀) : ℂ) *
    Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ))) •
    crossVec3C (realToVec3C kHat) p

/-- Definitional expansion of `planeWaveH`. -/
lemma planeWaveH_def (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C) (x : Euclid3) :
    planeWaveH μ₀ ε₀ ω kHat p x =
      ((Real.sqrt (ε₀ / μ₀) : ℂ) *
        Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ))) •
        crossVec3C (realToVec3C kHat) p := by
  rfl

/-- Static-extracted electric plane wave
$e_{\mathrm{ext}}^{\mathrm{inc}}(x) = p\,(e^{-i\kappa_0 \hat{k}\cdot x} - 1)$. -/
noncomputable def extractedPlaneWaveE (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C) (x : Euclid3) :
    Vec3C :=
  (Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) - 1) • p

/-- Definitional expansion of `extractedPlaneWaveE`. -/
lemma extractedPlaneWaveE_def (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C) (x : Euclid3) :
    extractedPlaneWaveE μ₀ ε₀ ω kHat p x =
      (Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) - 1) • p := by
  rfl

/-- Static-extracted magnetic plane wave
$h_{\mathrm{ext}}^{\mathrm{inc}}(x) = \sqrt{\varepsilon_0 / \mu_0}(\hat{k} \times p)
(e^{-i\kappa_0 \hat{k}\cdot x} - 1)$. -/
noncomputable def extractedPlaneWaveH (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C) (x : Euclid3) :
    Vec3C :=
  ((Real.sqrt (ε₀ / μ₀) : ℂ) *
    (Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) - 1)) •
    crossVec3C (realToVec3C kHat) p

/-- Definitional expansion of `extractedPlaneWaveH`. -/
lemma extractedPlaneWaveH_def (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C) (x : Euclid3) :
    extractedPlaneWaveH μ₀ ε₀ ω kHat p x =
      ((Real.sqrt (ε₀ / μ₀) : ℂ) *
        (Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) - 1)) •
        crossVec3C (realToVec3C kHat) p := by
  rfl

/-- At zero frequency, the electric plane wave equals its constant polarization $p$. -/
@[simp, grind =]
lemma planeWaveE_zero (μ₀ ε₀ : ℝ) (kHat : Euclid3) (p : Vec3C) (x : Euclid3) :
    planeWaveE μ₀ ε₀ 0 kHat p x = p := by
  simp [planeWaveE_def]

/-- At zero frequency, the magnetic plane wave equals
$\sqrt{\varepsilon_0 / \mu_0}(\hat{k} \times p)$. -/
@[simp, grind =]
lemma planeWaveH_zero (μ₀ ε₀ : ℝ) (kHat : Euclid3) (p : Vec3C) (x : Euclid3) :
    planeWaveH μ₀ ε₀ 0 kHat p x =
      (Real.sqrt (ε₀ / μ₀) : ℂ) • crossVec3C (realToVec3C kHat) p := by
  simp [planeWaveH_def]

/-- At zero frequency, the static-extracted electric plane wave vanishes. -/
@[simp, grind =]
lemma extractedPlaneWaveE_zero (μ₀ ε₀ : ℝ) (kHat : Euclid3) (p : Vec3C) (x : Euclid3) :
    extractedPlaneWaveE μ₀ ε₀ 0 kHat p x = 0 := by
  simp [extractedPlaneWaveE_def]

/-- At zero frequency, the static-extracted magnetic plane wave vanishes. -/
@[simp, grind =]
lemma extractedPlaneWaveH_zero (μ₀ ε₀ : ℝ) (kHat : Euclid3) (p : Vec3C) (x : Euclid3) :
    extractedPlaneWaveH μ₀ ε₀ 0 kHat p x = 0 := by
  simp [extractedPlaneWaveH_def]

/-- Static extraction identity $e^{\mathrm{inc}}(x) - p = e_{\mathrm{ext}}^{\mathrm{inc}}(x)$. -/
@[simp, grind =]
lemma planeWaveE_sub_static (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C) (x : Euclid3) :
    planeWaveE μ₀ ε₀ ω kHat p x - p = extractedPlaneWaveE μ₀ ε₀ ω kHat p x := by
  rw [planeWaveE_def, extractedPlaneWaveE_def, sub_smul, one_smul]

/-- Static extraction identity
$h^{\mathrm{inc}}(x) - \sqrt{\varepsilon_0 / \mu_0}(\hat{k} \times p)
= h_{\mathrm{ext}}^{\mathrm{inc}}(x)$. -/
@[simp, grind =]
lemma planeWaveH_sub_static (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C) (x : Euclid3) :
    planeWaveH μ₀ ε₀ ω kHat p x -
      Real.sqrt (ε₀ / μ₀) • crossVec3C (realToVec3C kHat) p =
      extractedPlaneWaveH μ₀ ε₀ ω kHat p x := by
  rw [planeWaveH_def, extractedPlaneWaveH_def, ← Complex.coe_smul, ← sub_smul]
  congr 1
  ring

private lemma partialDerivComplex_cexp_inner_mul (a : ℂ) (κ : ℝ) (kHat x : Euclid3)
    (j : Fin 3) :
    partialDerivComplex j
        (fun y ↦ Complex.exp (-Complex.I * (κ : ℂ) * (inner ℝ kHat y : ℂ)) * a) x =
      (-Complex.I * (κ : ℂ) * (kHat j : ℂ)) *
        (Complex.exp (-Complex.I * (κ : ℂ) * (inner ℝ kHat x : ℂ)) * a) := by
  have hinner : HasFDerivAt (fun y : Euclid3 ↦ inner ℝ kHat y) (innerSL ℝ kHat) x :=
    (innerSL ℝ kHat).hasFDerivAt
  have h1d : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (κ : ℂ) * (t : ℂ)) * a)
      ((Complex.exp (-Complex.I * (κ : ℂ) * (inner ℝ kHat x : ℂ)) * (-Complex.I * (κ : ℂ))) * a)
      (inner ℝ kHat x) := by
    have harg : HasDerivAt (fun t : ℝ ↦ -Complex.I * (κ : ℂ) * (t : ℂ))
        (-Complex.I * (κ : ℂ)) (inner ℝ kHat x) := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-Complex.I * (κ : ℂ))
    exact harg.cexp.mul_const a
  have hcomp := h1d.hasFDerivAt.comp x hinner
  rw [partialDerivComplex_apply]
  change fderiv ℝ ((fun t : ℝ ↦ Complex.exp (-Complex.I * (κ : ℂ) * (t : ℂ)) * a) ∘
    fun y : Euclid3 ↦ inner ℝ kHat y) x (EuclideanSpace.single j 1) = _
  rw [hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul,
    starRingEnd_apply, star_trivial, Complex.real_smul]
  ring

/-- Faraday's law $\nabla \times e^{\mathrm{inc}} = -i \omega \mu_0 h^{\mathrm{inc}}$ for a
time-harmonic plane wave in a medium with $\mu_0 > 0$ and $\varepsilon_0 \ge 0$. -/
theorem classicalCurlVec3C_planeWaveE {μ₀ ε₀ : ℝ} (hμ : 0 < μ₀) (hε : 0 ≤ ε₀) (ω : ℝ)
    (kHat : Euclid3) (p : Vec3C) (x : Euclid3) :
    classicalCurlVec3C (planeWaveE μ₀ ε₀ ω kHat p) x =
      (-Complex.I * (ω : ℂ) * (μ₀ : ℂ)) • planeWaveH μ₀ ε₀ ω kHat p x := by
  have hpd (j m : Fin 3) :
      partialDerivComplex j (fun y ↦ planeWaveE μ₀ ε₀ ω kHat p y m) x =
        (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (kHat j : ℂ)) *
          (Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) * p m) :=
    partialDerivComplex_cexp_inner_mul (p m) (wavenumber μ₀ ε₀ ω) kHat x j
  have hscale :
      (wavenumber μ₀ ε₀ ω : ℂ) = (ω : ℂ) * (μ₀ : ℂ) * (Real.sqrt (ε₀ / μ₀) : ℂ) := by
    rw [wavenumber_eq_mul_sqrt]
    norm_cast
    have hsq : Real.sqrt μ₀ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    rw [Real.sqrt_mul hμ.le, Real.sqrt_div hε]
    calc
      ω * (Real.sqrt μ₀ * Real.sqrt ε₀)
          = ω * (Real.sqrt μ₀ * Real.sqrt μ₀) * (Real.sqrt ε₀ / Real.sqrt μ₀) := by
            field_simp [hsq]
      _ = ω * μ₀ * (Real.sqrt ε₀ / Real.sqrt μ₀) := by rw [Real.mul_self_sqrt hμ.le]
  ext m
  fin_cases m <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, classicalCurlVec3C_apply_zero,
      classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, hpd, planeWaveH_def,
      PiLp.smul_apply, smul_eq_mul, crossVec3C_apply_zero, crossVec3C_apply_one,
      crossVec3C_apply_two, realToVec3C_apply, hscale] <;>
    ring

/-- Ampère--Maxwell law $\nabla \times h^{\mathrm{inc}} = i \omega \varepsilon_0 e^{\mathrm{inc}}$
for a transverse plane wave ($\|\hat{k}\|_2 = 1$, $\hat{k} \cdot p = 0$) in a medium with
$\mu_0 > 0$ and $\varepsilon_0 \ge 0$. -/
theorem classicalCurlVec3C_planeWaveH {μ₀ ε₀ : ℝ} (hμ : 0 < μ₀) (hε : 0 ≤ ε₀) (ω : ℝ)
    {kHat : Euclid3} {p : Vec3C} (hk : ‖kHat‖ = 1) (hkp : dotVec3C (realToVec3C kHat) p = 0)
    (x : Euclid3) :
    classicalCurlVec3C (planeWaveH μ₀ ε₀ ω kHat p) x =
      (Complex.I * (ω : ℂ) * (ε₀ : ℂ)) • planeWaveE μ₀ ε₀ ω kHat p x := by
  have hpd (j m : Fin 3) :
      partialDerivComplex j (fun y ↦ planeWaveH μ₀ ε₀ ω kHat p y m) x =
        (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (kHat j : ℂ)) *
          (Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) *
            ((Real.sqrt (ε₀ / μ₀) : ℂ) * crossVec3C (realToVec3C kHat) p m)) := by
    have hfun : (fun y ↦ planeWaveH μ₀ ε₀ ω kHat p y m) =
        fun y ↦ Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat y : ℂ)) *
          ((Real.sqrt (ε₀ / μ₀) : ℂ) * crossVec3C (realToVec3C kHat) p m) := by
      ext y
      simp only [planeWaveH_def, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    exact partialDerivComplex_cexp_inner_mul _ (wavenumber μ₀ ε₀ ω) kHat x j
  have hcurl : classicalCurlVec3C (planeWaveH μ₀ ε₀ ω kHat p) x =
      (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (Real.sqrt (ε₀ / μ₀) : ℂ) *
        Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ))) •
        crossVec3C (realToVec3C kHat) (crossVec3C (realToVec3C kHat) p) := by
    ext m
    fin_cases m <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, classicalCurlVec3C_apply_zero,
        classicalCurlVec3C_apply_one, classicalCurlVec3C_apply_two, hpd, PiLp.smul_apply,
        smul_eq_mul, crossVec3C_apply_zero, crossVec3C_apply_one, crossVec3C_apply_two,
        realToVec3C_apply] <;>
      ring
  have hscale :
      (wavenumber μ₀ ε₀ ω : ℂ) * (Real.sqrt (ε₀ / μ₀) : ℂ) = (ω : ℂ) * (ε₀ : ℂ) := by
    rw [wavenumber_eq_mul_sqrt]
    norm_cast
    rw [Real.sqrt_div hε, Real.sqrt_mul hμ.le, mul_assoc]
    have hsq : Real.sqrt μ₀ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    have hmul : Real.sqrt μ₀ * Real.sqrt ε₀ * (Real.sqrt ε₀ / Real.sqrt μ₀) =
        Real.sqrt ε₀ * Real.sqrt ε₀ := by
      field_simp [hsq]
    rw [hmul, Real.mul_self_sqrt hε]
  rw [hcurl, crossVec3C_crossVec3C_of_orthogonal hk hkp, smul_neg, planeWaveE_def, smul_smul,
    ← neg_smul]
  congr 1
  calc
    -(-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (Real.sqrt (ε₀ / μ₀) : ℂ) *
        Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ))) =
      Complex.I * ((wavenumber μ₀ ε₀ ω : ℂ) * (Real.sqrt (ε₀ / μ₀) : ℂ)) *
        Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) := by ring
    _ = Complex.I * (ω : ℂ) * (ε₀ : ℂ) *
        Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) := by
      rw [hscale]
      ring

/-- Gauss's law $\nabla \cdot e^{\mathrm{inc}} = 0$ for a transverse electric plane wave
($\hat{k} \cdot p = 0$). -/
theorem classicalDivVec3C_planeWaveE (μ₀ ε₀ ω : ℝ) {kHat : Euclid3} {p : Vec3C}
    (hkp : dotVec3C (realToVec3C kHat) p = 0) (x : Euclid3) :
    classicalDivVec3C (planeWaveE μ₀ ε₀ ω kHat p) x = 0 := by
  have hpd (j : Fin 3) :
      partialDerivComplex j (fun y ↦ planeWaveE μ₀ ε₀ ω kHat p y j) x =
        (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (kHat j : ℂ)) *
          (Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) * p j) :=
    partialDerivComplex_cexp_inner_mul (p j) (wavenumber μ₀ ε₀ ω) kHat x j
  rw [classicalDivVec3C_apply]
  have hsum : ∑ j : Fin 3, partialDerivComplex j (fun y ↦ planeWaveE μ₀ ε₀ ω kHat p y j) x =
      (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) *
        Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ))) *
        dotVec3C (realToVec3C kHat) p := by
    simp only [hpd, dotVec3C_def, realToVec3C_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, hkp, mul_zero]

/-- Magnetic Gauss's law $\nabla \cdot h^{\mathrm{inc}} = 0$ for every incident magnetic plane
wave. -/
theorem classicalDivVec3C_planeWaveH (μ₀ ε₀ ω : ℝ) (kHat : Euclid3) (p : Vec3C) (x : Euclid3) :
    classicalDivVec3C (planeWaveH μ₀ ε₀ ω kHat p) x = 0 := by
  have hpd (j : Fin 3) :
      partialDerivComplex j (fun y ↦ planeWaveH μ₀ ε₀ ω kHat p y j) x =
        (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (kHat j : ℂ)) *
          (Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) *
            ((Real.sqrt (ε₀ / μ₀) : ℂ) * crossVec3C (realToVec3C kHat) p j)) := by
    have hfun : (fun y ↦ planeWaveH μ₀ ε₀ ω kHat p y j) =
        fun y ↦ Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat y : ℂ)) *
          ((Real.sqrt (ε₀ / μ₀) : ℂ) * crossVec3C (realToVec3C kHat) p j) := by
      ext y
      simp only [planeWaveH_def, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    exact partialDerivComplex_cexp_inner_mul _ (wavenumber μ₀ ε₀ ω) kHat x j
  rw [classicalDivVec3C_apply]
  have hsum : ∑ j : Fin 3, partialDerivComplex j (fun y ↦ planeWaveH μ₀ ε₀ ω kHat p y j) x =
      (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (Real.sqrt (ε₀ / μ₀) : ℂ) *
        Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ))) *
        dotVec3C (realToVec3C kHat) (crossVec3C (realToVec3C kHat) p) := by
    simp only [hpd, dotVec3C_def, realToVec3C_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum, dotVec3C_crossVec3C_self_left, mul_zero]

/-- Linear scalar potential $\phi_p(x) = p \cdot x$ generating the constant vector field $p$. -/
noncomputable def linearScalarPotential (p : Vec3C) (x : Euclid3) : ℂ :=
  dotVec3C p (realToVec3C x)

/-- Definitional expansion of `linearScalarPotential`. -/
lemma linearScalarPotential_def (p : Vec3C) (x : Euclid3) :
    linearScalarPotential p x = dotVec3C p (realToVec3C x) := by
  rfl

/-- Every constant vector $p \in \mathbb{C}^3$ is the classical gradient of the linear scalar
potential $\phi_p(x) = p \cdot x$. -/
theorem classicalGradScalar3C_linearScalarPotential (p : Vec3C) (x : Euclid3) :
    classicalGradScalar3C (linearScalarPotential p) x = p := by
  let L : Euclid3 →L[ℝ] ℂ :=
    ∑ m : Fin 3, (Complex.ofRealCLM.comp (EuclideanSpace.proj m)).smulRight (p m)
  have hL : linearScalarPotential p = fun y ↦ L y := by
    ext y
    simp only [linearScalarPotential_def, dotVec3C_def, realToVec3C_apply, L,
      FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj, Complex.ofRealCLM_apply,
      smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  ext j
  rw [classicalGradScalar3C_apply, partialDerivComplex_apply, hL, L.hasFDerivAt.fderiv]
  simp only [L, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    EuclideanSpace.coe_proj, PiLp.single_apply, Complex.ofRealCLM_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro m _ hmj
    simp [hmj]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- Uniform low-frequency bound
$\|e_{\mathrm{ext}}^{\mathrm{inc}}(x)\|_2 \le |\kappa_0| \|p\|_2 \|x\|_2$
when $\|\hat{k}\|_2 = 1$. -/
theorem norm_extractedPlaneWaveE_le (μ₀ ε₀ ω : ℝ) {kHat : Euclid3} (hk : ‖kHat‖ = 1)
    (p : Vec3C) (x : Euclid3) :
    ‖extractedPlaneWaveE μ₀ ε₀ ω kHat p x‖ ≤ |wavenumber μ₀ ε₀ ω| * ‖p‖ * ‖x‖ := by
  rw [extractedPlaneWaveE_def, norm_smul]
  have hexp :
      ‖Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) - 1‖ ≤
        |wavenumber μ₀ ε₀ ω * inner ℝ kHat x| := by
    have heq : -Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ) =
        -Complex.I * ((wavenumber μ₀ ε₀ ω * inner ℝ kHat x : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq]
    exact norm_cexp_neg_I_sub_one_le (wavenumber μ₀ ε₀ ω * inner ℝ kHat x)
  have hcs : |inner ℝ kHat x| ≤ ‖x‖ := by
    simpa [hk] using abs_real_inner_le_norm kHat x
  calc
    ‖Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) - 1‖ * ‖p‖
        ≤ |wavenumber μ₀ ε₀ ω * inner ℝ kHat x| * ‖p‖ := by gcongr
    _ = |wavenumber μ₀ ε₀ ω| * |inner ℝ kHat x| * ‖p‖ := by rw [abs_mul]
    _ ≤ |wavenumber μ₀ ε₀ ω| * ‖x‖ * ‖p‖ := by gcongr
    _ = |wavenumber μ₀ ε₀ ω| * ‖p‖ * ‖x‖ := by ring

/-- Uniform low-frequency bound
$\|h_{\mathrm{ext}}^{\mathrm{inc}}(x)\|_2 \le
|\kappa_0| \sqrt{\varepsilon_0 / \mu_0} \|p\|_2 \|x\|_2$
when $\|\hat{k}\|_2 = 1$. -/
theorem norm_extractedPlaneWaveH_le (μ₀ ε₀ ω : ℝ) {kHat : Euclid3} (hk : ‖kHat‖ = 1)
    (p : Vec3C) (x : Euclid3) :
    ‖extractedPlaneWaveH μ₀ ε₀ ω kHat p x‖ ≤
      |wavenumber μ₀ ε₀ ω| * Real.sqrt (ε₀ / μ₀) * ‖p‖ * ‖x‖ := by
  rw [extractedPlaneWaveH_def, norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hexp :
      ‖Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) - 1‖ ≤
        |wavenumber μ₀ ε₀ ω| * ‖x‖ := by
    have heq : -Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ) =
        -Complex.I * ((wavenumber μ₀ ε₀ ω * inner ℝ kHat x : ℝ) : ℂ) := by
      push_cast
      ring
    rw [heq]
    calc
      ‖Complex.exp (-Complex.I * ((wavenumber μ₀ ε₀ ω * inner ℝ kHat x : ℝ) : ℂ)) - 1‖
          ≤ |wavenumber μ₀ ε₀ ω * inner ℝ kHat x| :=
            norm_cexp_neg_I_sub_one_le _
      _ = |wavenumber μ₀ ε₀ ω| * |inner ℝ kHat x| := abs_mul _ _
      _ ≤ |wavenumber μ₀ ε₀ ω| * ‖x‖ := by
            gcongr
            simpa [hk] using abs_real_inner_le_norm kHat x
  have hcross : ‖crossVec3C (realToVec3C kHat) p‖ ≤ ‖p‖ := by
    simpa [norm_realToVec3C, hk] using norm_crossVec3C_le (realToVec3C kHat) p
  calc
    Real.sqrt (ε₀ / μ₀) *
        ‖Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ)) - 1‖ *
        ‖crossVec3C (realToVec3C kHat) p‖
        ≤ Real.sqrt (ε₀ / μ₀) * (|wavenumber μ₀ ε₀ ω| * ‖x‖) * ‖p‖ := by gcongr
    _ = |wavenumber μ₀ ε₀ ω| * Real.sqrt (ε₀ / μ₀) * ‖p‖ * ‖x‖ := by ring

/-- Low-frequency linear scaling $e_{\mathrm{ext}}^{\mathrm{inc}}(x) = \mathcal{O}(\omega)$ as
$\omega \to 0^+$ when $\|\hat{k}\|_2 = 1$. -/
theorem isBigO_extractedPlaneWaveE (μ₀ ε₀ : ℝ) {kHat : Euclid3} (hk : ‖kHat‖ = 1)
    (p : Vec3C) (x : Euclid3) :
    (fun ω : ℝ ↦ extractedPlaneWaveE μ₀ ε₀ ω kHat p x) =O[𝓝[>] (0 : ℝ)] (fun ω : ℝ ↦ ω) := by
  refine Asymptotics.IsBigO.of_bound (Real.sqrt (μ₀ * ε₀) * ‖p‖ * ‖x‖) ?_
  filter_upwards with ω
  have hle := norm_extractedPlaneWaveE_le μ₀ ε₀ ω hk p x
  rw [wavenumber_eq_mul_sqrt, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs] at *
  linarith

/-- Low-frequency linear scaling $h_{\mathrm{ext}}^{\mathrm{inc}}(x) = \mathcal{O}(\omega)$ as
$\omega \to 0^+$ when $\|\hat{k}\|_2 = 1$. -/
theorem isBigO_extractedPlaneWaveH (μ₀ ε₀ : ℝ) {kHat : Euclid3} (hk : ‖kHat‖ = 1)
    (p : Vec3C) (x : Euclid3) :
    (fun ω : ℝ ↦ extractedPlaneWaveH μ₀ ε₀ ω kHat p x) =O[𝓝[>] (0 : ℝ)] (fun ω : ℝ ↦ ω) := by
  refine Asymptotics.IsBigO.of_bound
    (Real.sqrt (μ₀ * ε₀) * Real.sqrt (ε₀ / μ₀) * ‖p‖ * ‖x‖) ?_
  filter_upwards with ω
  have hle := norm_extractedPlaneWaveH_le μ₀ ε₀ ω hk p x
  rw [wavenumber_eq_mul_sqrt, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs] at *
  linarith

end PlaneWave

end BoundaryElement
